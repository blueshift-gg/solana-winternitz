import Aeneas
import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz

/-!
From the extracted Rust to the spec, for stating claims: byte arrays and slices are octet
strings, a Rust `Hash` implementation is a function on octet strings, and a Rust
`Encoding` implementation is a spec `Encoding`.
-/
namespace Spec.Bridge

open Aeneas.Std solana_winternitz

/-- Rust bytes as octets. -/
def bytes (l : List U8) : List UInt8 := l.map fun b => UInt8.ofBitVec b.bv

/-- A Rust `[u8; N]` as an octet string. -/
def octets {N : Usize} (a : Array U8 N) : List UInt8 := bytes a.val

/-- A Rust `&[&[u8]]` as one octet string: the slices end to end. -/
def concat (data : Slice (Slice U8)) : List UInt8 := data.val.flatMap fun s => bytes s.val

/-- The Rust `Hash` implementation `inst` computes the function `H`: `hashv` never fails
and returns `H` of its slices end to end, and `H` always gives 32 bytes. Every claim about
the code is stated for any `inst` and `H` so related; nothing is claimed about which
function a given implementation (a syscall on chain) computes. -/
structure Models {S : Type} (inst : hash.Hash S) (H : List UInt8 → List UInt8) : Prop where
  length : ∀ x, (H x).length = 32
  hashv : ∀ data, ∃ a, inst.hashv data = Result.ok a ∧ octets a = H (concat data)

/-- The Rust `Encoding` implementation `inst` is the spec encoding `E`: its constants are
`E`'s (`ELEMENTS_LEN` and `SIGNATURE_LEN` as the trait's defaults compute them), it has at
most 256 chains (chain indices are one byte; the Rust asserts it at compile time), its
signature type is `SIGNATURE_LEN` bytes, and over any hash `encode` never fails and gives
`E`'s codeword, `CHAINS` digits long, or refuses exactly when `E` does. -/
structure EncodingModels {Self Cw Sig Err : Type} (inst : encoding.Encoding Self Cw Sig Err)
    (E : Spec.Winternitz.Encoding) : Prop where
  chains : ∃ c, inst.CHAINS = Result.ok c ∧ c.val = E.chains
  chainsLe : E.chains ≤ 256
  top : ∃ t, inst.TOP = Result.ok t ∧ t.val = E.top
  saltLen : ∃ s, inst.SALT_LEN = Result.ok s ∧ s.val = E.saltLen
  elementsLen : ∃ n, inst.ELEMENTS_LEN = Result.ok n ∧ n.val = 32 * E.chains
  signatureLen : ∃ n, inst.SIGNATURE_LEN = Result.ok n ∧ n.val = E.saltLen + 32 * E.chains
  signature : ∀ sig, ∃ s back,
    inst.coreconvertAsMutSelf_SignatureSliceU8Inst.as_mut sig = Result.ok (s, back) ∧
      s.val.length = E.saltLen + 32 * E.chains
  encode : ∀ {S : Type} (h : hash.Hash S) (H : List UInt8 → List UInt8), Models h H →
    ∀ (p : Array U8 18#usize) (leaf : U32) (salt : Slice U8) (m : Array U8 32#usize),
      salt.val.length = E.saltLen →
      ∃ o, inst.encode h p leaf salt m = Result.ok o ∧
        match o with
        | none => E.encode H (octets p) leaf.val (bytes salt.val) (octets m) = none
        | some c => ∃ x, inst.coreconvertAsRefSelf_CodewordSliceU8Inst.as_ref c = Result.ok x ∧
            x.val.length = E.chains ∧
            E.encode H (octets p) leaf.val (bytes salt.val) (octets m) = some (x.val.map (·.val))

/-- The crate's `TargetSum<T>` implementation. -/
abbrev TargetSum (T : U16) :=
  encoding.TargetSum.Insts.Solana_winternitzEncodingEncodingArrayU836Signature1177Error T
/-- The crate's `Checksum<4>` implementation. -/
abbrev Checksum4 :=
  encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867Signature2144Error
/-- The crate's `Checksum<8>` implementation. -/
abbrev Checksum8 :=
  encoding.Checksum8.Insts.Solana_winternitzEncodingEncodingArrayU834Signature1088Error

open Spec.Winternitz in
/-- What the verifier hashes, by purpose, at the lengths the Rust types fix: a chain step,
a leaf over any number of chains, a node, a target-sum message with its target. -/
inductive HashInput where
  | chain (p : Array U8 18#usize) (leaf : U32) (i k : U8) (x : Array U8 32#usize)
  | leaf (p : Array U8 18#usize) (leaf : U32) (ends : List (Array U8 32#usize))
  | node (p : Array U8 18#usize) (level : U8) (index : U32) (left right : Array U8 32#usize)
  | message (salt : Array U8 25#usize) (p : Array U8 18#usize) (leaf : U32) (t : U16)
      (m : Array U8 32#usize)

open Spec.Winternitz in
/-- The bytes hashed for each purpose (DKKW25 eqs. (17)–(19)). -/
def HashInput.bytes : HashInput → List UInt8
  | .chain p l i k x => chainInput (octets p) l.val i.val k.val (octets x)
  | .leaf p l ends => treeInput (octets p) 0 l.val (ends.map octets).flatten
  | .node p level index left right =>
      treeInput (octets p) level.val index.val (octets left ++ octets right)
  | .message salt p l t m => messageInput (octets salt) (octets p) l.val t.val (octets m)

/-- The inputs the code can hash: a node is above level 0 (`primitives::node` refuses
level 0, which belongs to leaves). -/
def HashInput.Valid : HashInput → Prop
  | .node _ level _ _ _ => level.val ≠ 0
  | _ => True

end Spec.Bridge
