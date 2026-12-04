import Spec.Keccak

/-!
The one-time signature `solana-winternitz` verifies: target-sum Winternitz, from
"Hash-Based Multi-Signatures for Post-Quantum Ethereum" (Drake, Khovratovich, Kudinov,
Wagner; IACR ePrint 2025/055, "DKKW25"). Construction, equation and section numbers refer
to that paper.

Instantiation (§7.2.2 style, with Keccak-256): the tweakable hash is
`Th(P, T, m) = Trunc₂₃(Keccak-256(P ‖ T ‖ m))`, the message hash is
`Keccak-256(ρ ‖ P ‖ T ‖ m)`. Parameters: `w = 4`, `v = 36` chains, target sum 388,
18-byte `P`, 25-byte `ρ`, 23-byte hashes, 32-byte messages.

Byte strings are `List UInt8`; the spec is total on every list, and the claims fix the
lengths through the Rust types. Structural recursion only, so the kernel can evaluate it.
-/

namespace Spec.Winternitz

open Spec.Keccak

/-- `v`: the number of chains. -/
def chains : Nat := 36
/-- `2^w − 1`: the last position of a chain. -/
def top : Nat := 15
/-- `T` of Construction 6. -/
def targetSum : Nat := 388
/-- The length of a chain element, leaf or node, in bytes. -/
def elementLen : Nat := 23
/-- The length of the salt `ρ` in bytes. -/
def saltLen : Nat := 25

/-- A 32-bit integer as four bytes, most significant first. -/
def be32 (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n / 2 ^ 24), UInt8.ofNat (n / 2 ^ 16), UInt8.ofNat (n / 2 ^ 8), UInt8.ofNat n]

/-- A 32-bit integer as four bytes, least significant first. -/
def le32 (n : Nat) : List UInt8 := (be32 n).reverse

/-- The tweakable hash's output: the first 23 bytes of Keccak-256. -/
def trunc (input : List UInt8) : List UInt8 := (keccak256 input).take elementLen

/-- Eq. (17): what is hashed for the step of chain `i` entering position `k`, at leaf
(epoch) `leaf`: `P ‖ 0x00 ‖ leaf ‖ i ‖ k ‖ x`. 48 bytes. -/
def chainInput (p : List UInt8) (leaf i k : Nat) (x : List UInt8) : List UInt8 :=
  p ++ [0] ++ be32 leaf ++ [UInt8.ofNat i, UInt8.ofNat k] ++ x

/-- Eq. (18): what is hashed for the tree node at `level` and `index` over `children`:
`P ‖ 0x01 ‖ level ‖ index ‖ children`. Leaves are level 0 (852 bytes); nodes 70 bytes. -/
def treeInput (p : List UInt8) (level index : Nat) (children : List UInt8) : List UInt8 :=
  p ++ [1, UInt8.ofNat level] ++ be32 index ++ children

/-- Eq. (19): what is hashed to encode a message: `ρ ‖ P ‖ 0x02 ‖ leaf ‖ m`, the leaf
index least significant first (as hash-sig does). 80 bytes. -/
def messageInput (salt p : List UInt8) (leaf : Nat) (m : List UInt8) : List UInt8 :=
  salt ++ p ++ [2] ++ le32 leaf ++ m

/-- Construction 2: `n` chain steps from position `pos`. The step entering position `k`
is tweaked with `k`. -/
def walk (p : List UInt8) (leaf i : Nat) : (pos n : Nat) → List UInt8 → List UInt8
  | _, 0, x => x
  | pos, n + 1, x => walk p leaf i (pos + 1) n (trunc (chainInput p leaf i (pos + 1) x))

/-- Construction 6, the digits: 36 base-16 digits of the digest, the low digit of each
byte first. -/
def digits (digest : List UInt8) : List Nat :=
  (List.range chains).map fun i => (digest.getD (i / 2) 0).toNat / 16 ^ (i % 2) % 16

/-- Construction 6: the codeword of `m` under `ρ`, or `none` when its digits do not sum
to `T`. -/
def encode (salt p : List UInt8) (leaf : Nat) (m : List UInt8) : Option (List Nat) :=
  let x := digits (keccak256 (messageInput salt p leaf m))
  if x.sum = targetSum then some x else none

/-- Construction 1, a leaf: the hash of the 36 chain ends. -/
def leafHash (p : List UInt8) (leaf : Nat) (ends : List (List UInt8)) : List UInt8 :=
  trunc (treeInput p 0 leaf ends.flatten)

/-- Construction 1, an inner node at `level ≥ 1`. -/
def node (p : List UInt8) (level index : Nat) (left right : List UInt8) : List UInt8 :=
  trunc (treeInput p level index (left ++ right))

/-- Element `i` of the 36 concatenated chain elements. -/
def element (elements : List UInt8) (i : Nat) : List UInt8 :=
  (elements.drop (elementLen * i)).take elementLen

/-- Construction 3, Ver, steps 1–6: the leaf a signature `(ρ, σ)` commits to for `m` —
each `σ_i` walked from position `x_i` to `2^w − 1`, then hashed — or `none` when `ρ`
misses the target sum. -/
def leaf (p : List UInt8) (leaf : Nat) (salt elements m : List UInt8) : Option (List UInt8) :=
  (encode salt p leaf m).map fun x =>
    leafHash p leaf ((List.range chains).map fun i =>
      walk p leaf i (x.getD i 0) (top - x.getD i 0) (element elements i))

/-- Construction 3, Ver, for the key `leaf ‖ P` and the signature `ρ ‖ σ` at leaf 0. -/
def verify (pk m sig : List UInt8) : Bool :=
  leaf (pk.drop elementLen) 0 (sig.take saltLen) (sig.drop saltLen) m == some (pk.take elementLen)

/-- Construction 3, Gen: the leaf of the chains that start at `starts`. -/
def publicLeaf (p : List UInt8) (leaf : Nat) (starts : List (List UInt8)) : List UInt8 :=
  leafHash p leaf ((List.range chains).map fun i => walk p leaf i 0 top (starts.getD i []))

/-- Construction 3, Sign, once a salt is chosen: each chain walked from its start to the
signed position `x_i`. `none` when the salt misses the target sum (the signer retries). -/
def sign (p : List UInt8) (leaf : Nat) (starts : List (List UInt8)) (salt m : List UInt8) :
    Option (List UInt8) :=
  (encode salt p leaf m).map fun x =>
    ((List.range chains).map fun i => walk p leaf i 0 (x.getD i 0) (starts.getD i [])).flatten

end Spec.Winternitz
