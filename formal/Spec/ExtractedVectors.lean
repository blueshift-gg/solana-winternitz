import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Vectors

/-!
The extracted Rust (`Spec/Extracted/`), with its hand-written external models, run on the
crate's vectors (`tests/vectors.json`). Compiled evaluation (`#guard`), not a kernel proof:
the kernel cannot unfold an extracted `loop`. A red build here means the extraction or an
external model disagrees with the shipped code's documented output.
-/
namespace Spec.ExtractedVectors

open Aeneas Aeneas.Std solana_winternitz Spec.Vectors

/-- Octets as the extracted `[u8; N]` (test data only; zeros on a wrong length). -/
def arr (N : Usize) (l : List UInt8) : Array Std.U8 N :=
  if h : (l.map fun b => (⟨b.toBitVec⟩ : Std.U8)).length = N.val then Array.from _ h
  else Array.repeat N 0#u8

instance : BEq solana_winternitz.Error := ⟨fun a b => a.ctorIdx == b.ctorIdx⟩
instance : BEq (core.result.Result Unit solana_winternitz.Error) :=
  ⟨fun a b => match a, b with
    | .Ok _, .Ok _ => true
    | .Err x, .Err y => x == y
    | _, _ => false⟩

def run (m s : List UInt8) : Result (core.result.Result Unit solana_winternitz.Error) :=
  VerifyingKey.verify (arr 41#usize publicKey) (arr 32#usize m) (arr 853#usize s)

#guard (run validMessage validSignature).reducesTo (.Ok ())
#guard (run otherMessage otherSignature).reducesTo (.Err .InvalidSignature)
#guard (run missedSumMessage missedSumSignature).reducesTo (.Err .InvalidSignature)
#guard (run overshotMessage overshotSignature).reducesTo (.Err .InvalidSignature)
#guard (run flippedMessage flippedSignature).reducesTo (.Err .InvalidSignature)
-- Negative control: the check can fail.
#guard !(run flippedMessage flippedSignature).reducesTo (.Ok ())

-- `node`: the spec and the extracted code agree, and level 0 fails its assertion.
def nodeP := arr 18#usize (publicKey.drop 23)
def nodeL := arr 23#usize (publicKey.take 23)
def nodeR := arr 23#usize (validSignature.take 23)
#guard (primitives.node nodeP 3#u8 0x01020304#u32 nodeL nodeR).reducesTo
  (arr 23#usize (Spec.Winternitz.node (publicKey.drop 23) 3 0x01020304 (publicKey.take 23)
    (validSignature.take 23)))
#guard match (primitives.node nodeP 0#u8 0#u32 nodeL nodeR).match with
  | .vis (.fail .assertionFailure) _ => true
  | _ => false

-- `leaf` at a non-zero index (see `Spec/Vectors/Winternitz.lean`).
#guard (primitives.leaf nodeP 0x01020304#u32
    (arr 25#usize ([0xff, 0xb6, 0, 0] ++ List.replicate 21 0))
    (arr 828#usize (validSignature.drop 25)) (arr 32#usize validMessage)).reducesTo
  (some (arr 23#usize (hex "f98db2652f8eb726e61326e7133ffe944696cf3eeebd94")))

end Spec.ExtractedVectors
