import Aeneas
import Spec.Winternitz

/-!
From the extracted Rust's types to the specs' types, for stating claims: byte arrays and
slices are octet strings.
-/
namespace Spec.Bridge

open Aeneas.Std

/-- A Rust `[u8; N]` as an octet string. -/
def octets {N : Usize} (a : Array U8 N) : List UInt8 := a.val.map fun b => UInt8.ofBitVec b.bv

/-- A Rust `[[u8; N]; M]` as a list of octet strings. -/
def octetss {N M : Usize} (a : Array (Array U8 N) M) : List (List UInt8) := a.val.map octets

open Spec.Winternitz in
/-- What the verifier hashes, by purpose, at the lengths the Rust types fix: a chain step,
a leaf, a node, a message. -/
inductive HashInput where
  | chain (p : Array U8 18#usize) (leaf : U32) (i k : U8) (x : Array U8 23#usize)
  | leaf (p : Array U8 18#usize) (leaf : U32) (ends : Array (Array U8 23#usize) 36#usize)
  | node (p : Array U8 18#usize) (level : U8) (index : U32) (left right : Array U8 23#usize)
  | message (salt : Array U8 25#usize) (p : Array U8 18#usize) (leaf : U32) (m : Array U8 32#usize)

open Spec.Winternitz in
/-- The bytes hashed for each purpose (DKKW25 eqs. (17)–(19)). -/
def HashInput.bytes : HashInput → List UInt8
  | .chain p l i k x => chainInput (octets p) l.val i.val k.val (octets x)
  | .leaf p l ends => treeInput (octets p) 0 l.val (octetss ends).flatten
  | .node p level index left right =>
      treeInput (octets p) level.val index.val (octets left ++ octets right)
  | .message salt p l m => messageInput (octets salt) (octets p) l.val (octets m)

end Spec.Bridge
