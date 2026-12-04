import Aeneas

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

end Spec.Bridge
