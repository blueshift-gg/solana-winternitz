/-!
The one-time signature `solana-winternitz` verifies, from "Hash-Based Multi-Signatures for
Post-Quantum Ethereum" (Drake, Khovratovich, Kudinov, Wagner; IACR ePrint 2025/055,
"DKKW25"). Construction, definition, equation and section numbers refer to that paper.

The scheme has two parameters, as in the crate: a hash `H` with 32-byte output, and an
incomparable encoding (Definition 9). Over `H` the tweakable hash is
`Th(P, T, m) = H(P ‖ T ‖ m)` (§7.2.2, untruncated). The encodings are Construction 6
(target sum `T`, salted) and classical Winternitz with a checksum (RFC 8391 §3.1.5's
digits and checksum, at 4 and 8 bits per digit, unsalted).

One departure from the paper: the target-sum message tweak also carries `T`, so that the
codewords of one target sum are not those of another.

Byte strings are `List UInt8`; the spec is total on every list, and the claims fix the
lengths through the Rust types. Structural recursion only, so the kernel can evaluate it.
-/

namespace Spec.Winternitz

/-- The length of a chain element, leaf or node, in bytes. -/
def elementLen : Nat := 32

/-- A 32-bit integer as four bytes, most significant first. -/
def be32 (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n / 2 ^ 24), UInt8.ofNat (n / 2 ^ 16), UInt8.ofNat (n / 2 ^ 8), UInt8.ofNat n]

/-- A 32-bit integer as four bytes, least significant first. -/
def le32 (n : Nat) : List UInt8 := (be32 n).reverse

/-- A 16-bit integer as two bytes, least significant first. -/
def le16 (n : Nat) : List UInt8 := [UInt8.ofNat n, UInt8.ofNat (n / 2 ^ 8)]

/-- Eq. (17): what is hashed for the step of chain `i` entering position `k`, at leaf
(epoch) `leaf`: `P ‖ 0x00 ‖ leaf ‖ i ‖ k ‖ x`. 57 bytes. -/
def chainInput (p : List UInt8) (leaf i k : Nat) (x : List UInt8) : List UInt8 :=
  p ++ [0] ++ be32 leaf ++ [UInt8.ofNat i, UInt8.ofNat k] ++ x

/-- Eq. (18): what is hashed for the tree node at `level` and `index` over `children`:
`P ‖ 0x01 ‖ level ‖ index ‖ children`. Leaves are level 0; nodes are 88 bytes. -/
def treeInput (p : List UInt8) (level index : Nat) (children : List UInt8) : List UInt8 :=
  p ++ [1, UInt8.ofNat level] ++ be32 index ++ children

/-- Eq. (19), with the target sum added: what is hashed to encode a message under
Construction 6: `ρ ‖ P ‖ 0x02 ‖ leaf ‖ T ‖ m`, the leaf index and `T` least significant
first (the index as hash-sig does). 82 bytes. -/
def messageInput (salt p : List UInt8) (leaf t : Nat) (m : List UInt8) : List UInt8 :=
  salt ++ p ++ [2] ++ le32 leaf ++ le16 t ++ m

/-- The base-`2^w` digit `i` of `bytes`, low digit of each byte first, for `w` dividing 8. -/
def digit (w : Nat) (bytes : List UInt8) (i : Nat) : Nat :=
  (bytes.getD (i / (8 / w)) 0).toNat / 2 ^ (w * (i % (8 / w))) % 2 ^ w

/-- An encoding (DKKW25 Definition 9's shape, with the hash `H` as an argument): `chains`
digits, each at most `top`, from a `saltLen`-byte salt; `none` when the salt gives no
codeword and the signer must draw another. -/
structure Encoding where
  chains : Nat
  top : Nat
  saltLen : Nat
  encode : (H : List UInt8 → List UInt8) → (p : List UInt8) → (leaf : Nat) →
    (salt m : List UInt8) → Option (List Nat)

/-- Construction 6 at target sum `T`: the 36 base-16 digits of the salted message hash,
accepted iff they sum to `T`. -/
def targetSum (T : Nat) : Encoding where
  chains := 36
  top := 15
  saltLen := 25
  encode H p leaf salt m :=
    let x := (List.range 36).map (digit 4 (H (messageInput salt p leaf T m)))
    if x.sum = T then some x else none

/-- Classical Winternitz at `w` bits per digit over a 32-byte digest: its `len₁ = 256 / w`
digits, then the `len₂` digits of `Σ (2^w − 1 − digit)`, low first (RFC 8391 §3.1.5,
in this digit order). Never refuses; no salt, no hash. -/
def checksum (w len₂ : Nat) : Encoding where
  chains := 256 / w + len₂
  top := 2 ^ w - 1
  saltLen := 0
  encode _ _ _ _ m :=
    let x := (List.range (256 / w)).map (digit w m)
    let c := (x.map (2 ^ w - 1 - ·)).sum
    some (x ++ (List.range len₂).map fun j => c / 2 ^ (w * j) % 2 ^ w)

/-- `Checksum<4>`: 64 digits and 3 checksum digits (`64 · 15 < 16³`). -/
def checksum4 : Encoding := checksum 4 3
/-- `Checksum<8>`: 32 digits and 2 checksum digits (`32 · 255 < 256²`). -/
def checksum8 : Encoding := checksum 8 2

/-- Over every hash, every codeword of `E` for a 32-byte message has `E.chains` digits,
each at most `E.top`. -/
def Codewords (E : Encoding) : Prop :=
  ∀ H p leaf salt m x, m.length = 32 → E.encode H p leaf salt m = some x →
    x.length = E.chains ∧ ∀ d ∈ x, d ≤ E.top

/-- Definition 9, for a fixed hash: two different codewords of 32-byte messages each have
a digit strictly below the other's, so neither dominates the other. -/
def Incomparable (E : Encoding) : Prop :=
  ∀ H p leaf salt m p' leaf' salt' m' x y, m.length = 32 → m'.length = 32 →
    E.encode H p leaf salt m = some x → E.encode H p' leaf' salt' m' = some y → x ≠ y →
    (∃ i, i < E.chains ∧ x.getD i 0 < y.getD i 0) ∧ (∃ i, i < E.chains ∧ y.getD i 0 < x.getD i 0)

variable (H : List UInt8 → List UInt8)

/-- Construction 2: `n` chain steps from position `pos`. The step entering position `k`
is tweaked with `k`. -/
def walk (p : List UInt8) (leaf i : Nat) : (pos n : Nat) → List UInt8 → List UInt8
  | _, 0, x => x
  | pos, n + 1, x => walk p leaf i (pos + 1) n (H (chainInput p leaf i (pos + 1) x))

/-- Construction 1, a leaf: the hash of the chain ends, end to end. -/
def leafHash (p : List UInt8) (leaf : Nat) (ends : List (List UInt8)) : List UInt8 :=
  H (treeInput p 0 leaf ends.flatten)

/-- Construction 1, an inner node at `level ≥ 1`. -/
def node (p : List UInt8) (level index : Nat) (left right : List UInt8) : List UInt8 :=
  H (treeInput p level index (left ++ right))

/-- Element `i` of the concatenated chain elements. -/
def element (elements : List UInt8) (i : Nat) : List UInt8 :=
  (elements.drop (elementLen * i)).take elementLen

variable (E : Encoding)

/-- Construction 3, Ver, steps 1–6: the leaf a signature `(ρ, σ)` commits to for `m` —
each `σ_i` walked from position `x_i` to `top`, then hashed — or `none` when the encoding
refuses `ρ`. -/
def leaf (p : List UInt8) (leaf : Nat) (salt elements m : List UInt8) : Option (List UInt8) :=
  (E.encode H p leaf salt m).map fun x =>
    leafHash H p leaf ((List.range E.chains).map fun i =>
      walk H p leaf i (x.getD i 0) (E.top - x.getD i 0) (element elements i))

/-- Construction 3, Ver, for the key `leaf ‖ P` and the signature `ρ ‖ σ` at leaf 0. -/
def verify (pk m sig : List UInt8) : Bool :=
  leaf H E (pk.drop elementLen) 0 (sig.take E.saltLen) (sig.drop E.saltLen) m ==
    some (pk.take elementLen)

/-- Construction 3, Gen: the leaf of the chains that start at `starts`. -/
def publicLeaf (p : List UInt8) (leaf : Nat) (starts : List (List UInt8)) : List UInt8 :=
  leafHash H p leaf ((List.range E.chains).map fun i => walk H p leaf i 0 E.top (starts.getD i []))

/-- Construction 3, Sign, once a salt is chosen: each chain walked from its start to the
signed position `x_i`. `none` when the encoding refuses the salt (the signer retries). -/
def sign (p : List UInt8) (leaf : Nat) (starts : List (List UInt8)) (salt m : List UInt8) :
    Option (List UInt8) :=
  (E.encode H p leaf salt m).map fun x =>
    ((List.range E.chains).map fun i => walk H p leaf i 0 (x.getD i 0) (starts.getD i [])).flatten

end Spec.Winternitz
