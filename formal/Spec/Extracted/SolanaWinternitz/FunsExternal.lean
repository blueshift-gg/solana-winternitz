-- Hand-written models of the external functions Aeneas left as axioms
-- (FunsExternal_Template.lean). Trusted: see formal/README.md, Trusted.
-- Signatures and `rust_fun` names are copied from the template unchanged.
import Aeneas
import Spec.Extracted.SolanaWinternitz.Types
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

end solana_winternitz
