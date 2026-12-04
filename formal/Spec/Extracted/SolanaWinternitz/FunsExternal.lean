-- Hand-written models of the external functions Aeneas left as axioms
-- (FunsExternal_Template.lean). Trusted: see formal/CLAIM.md, trusted base.
-- Signatures and `rust_fun` names are copied from the template unchanged.
import Aeneas
import Spec.Extracted.SolanaWinternitz.Types
import Spec.Keccak
open Aeneas Aeneas.Std Result ControlFlow Error

namespace solana_winternitz

/-- `PartialEq<[U]> for [T; N]` (core/src/array/equality.rs): equal lengths and equal
elements, compared in order. Rust stops at the first difference; this model compares
every pair, which differs only if an element's `eq` can panic (`u8`'s cannot). -/
@[rust_fun "core::array::equality::{core::cmp::PartialEq<[@T; @N], [@U]>}::eq"]
def Array.Insts.CoreCmpPartialEqSlice.eq
  {T : Type _} {U : Type _} {N : Std.Usize} (cmpPartialEqInst :
  core.cmp.PartialEq T U) :
  Array T N → Slice U → Result Bool :=
  fun a s =>
    if a.val.length ≠ s.val.length then ok false
    else (a.val.zip s.val).foldlM (fun (acc : Bool) (p : T × U) => do
      let b ← cmpPartialEqInst.eq p.1 p.2
      ok (acc && b)) true

/-- `bool::then_some` (core/src/bool.rs). -/
@[rust_fun "core::bool::{bool}::then_some"]
def core.bool.Bool.then_some {T : Type _} : Bool → T → Result (Option T) :=
  fun b t => ok (if b then some t else none)

/-- `Try for Option<T>` (core/src/option.rs): `Some(v)` continues with `v`, `None` breaks. -/
@[rust_fun
  "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
def core.option.Option.Insts.CoreOpsTry_traitTry.branch
  {T : Type _} :
  Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T)
  | some v => ok (.Continue v)
  | none => ok (.Break none)

/-- `FromResidual<Option<!>> for Option<T>` (core/src/option.rs): `None`. -/
@[rust_fun
  "core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<!>>}::from_residual"]
def
  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  (T : Type _) : Option Never → Result (Option T) :=
  fun _ => ok none

/-- `<[T]>::split_first_chunk::<N>` (core/src/slice/mod.rs): the first `N` elements as an
array and the rest, or `None` when the slice is shorter than `N`. -/
@[rust_fun "core::slice::{[@T]}::split_first_chunk"]
def core.slice.Slice.split_first_chunk
  {T : Type _} (N : Std.Usize) :
  Slice T → Result (Option ((Array T N) × (Slice T))) :=
  fun s =>
    if h : (s.val.take N.val).length = N.val then
      ok (some (Array.from (s.val.take N.val) h,
        Slice.from (s.val.drop N.val) (by have := s.property; simp only [List.length_drop]; omega)))
    else ok none

/-- `<[[T; N]]>::as_flattened` (core/src/slice/mod.rs): the arrays end to end. It panics
on length overflow, which only zero-sized `T` can reach. -/
@[rust_fun "core::slice::{[[@T; @N]]}::as_flattened"]
def core.slice.SliceArray.as_flattened
  {T : Type _} {N : Std.Usize} : Slice (Array T N) → Result (Slice T) :=
  fun s =>
    if h : (s.val.flatMap Array.val).length ≤ Usize.max then
      ok (Slice.from (s.val.flatMap Array.val) h)
    else fail .panic

/-- `solana_winternitz::hash::hashv`: Keccak-256 of the concatenated slices. On chain this
is the `sol_keccak256` syscall; off chain the `sha3` crate. Modeled by the FIPS 202 spec.
The failure branch is unreachable (the spec always returns 32 bytes). -/
def hash.hashv : Slice (Slice Std.U8) → Result (Array Std.U8 32#usize) :=
  fun data =>
    let digest := Spec.Keccak.keccak256 (data.val.flatMap fun s => s.val.map (UInt8.ofBitVec ·.bv))
    let out : List Std.U8 := digest.map fun b => ⟨b.toBitVec⟩
    if h : out.length = (32#usize).val then ok (Array.from out h) else fail .panic

end solana_winternitz
