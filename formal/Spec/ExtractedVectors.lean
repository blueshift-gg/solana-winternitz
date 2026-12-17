import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Keccak
import Spec.Bridge
import Spec.Vectors
import Spec.Vectors.Winternitz

/-!
The extracted Rust (`Spec/Extracted/`), with its hand-written external models, run on the
crate's vectors (`tests/vectors.json`) under a test `Hash` implementation that computes
Keccak-256 by `Spec.Keccak`. Compiled evaluation (`#guard`), not a kernel proof: the kernel
cannot unfold an extracted `loop`. A red build here means the extraction or an external
model disagrees with the shipped code's documented output.
-/
namespace Spec.ExtractedVectors

open Aeneas Aeneas.Std solana_winternitz Spec.Vectors Spec.Bridge

/-- Octets as the extracted `[u8; N]` (test data only; zeros on a wrong length). -/
def arr (N : Usize) (l : List UInt8) : Array Std.U8 N :=
  if h : (l.map fun b => (⟨b.toBitVec⟩ : Std.U8)).length = N.val then Array.from _ h
  else Array.repeat N 0#u8

/-- Keccak-256 as a Rust `Hash` implementation (test data only). -/
def keccak : hash.Hash Unit := ⟨fun data => .ok (arr 32#usize (Spec.Keccak.keccak256 (concat data)))⟩

instance : BEq solana_winternitz.Error := ⟨fun a b => a.ctorIdx == b.ctorIdx⟩
instance : BEq (core.result.Result Unit solana_winternitz.Error) :=
  ⟨fun a b => match a, b with
    | .Ok _, .Ok _ => true
    | .Err x, .Err y => x == y
    | _, _ => false⟩

def key (pk : List UInt8) : generic.VerifyingKey Unit (encoding.TargetSum 388#u16) :=
  (arr 50#usize pk, ())

def run (m s : List UInt8) : Result (core.result.Result Unit solana_winternitz.Error) :=
  generic.VerifyingKey.verify keccak (TargetSum 388#u16) (key publicKey) (arr 32#usize m)
    (arr 1177#usize s).to_slice

#guard (run validMessage validSignature).reducesTo (.Ok ())
#guard (run otherMessage otherSignature).reducesTo (.Err .InvalidSignature)
#guard (run missedSumMessage missedSumSignature).reducesTo (.Err .InvalidSignature)
#guard (run overshotMessage overshotSignature).reducesTo (.Err .InvalidSignature)
#guard (run flippedMessage flippedSignature).reducesTo (.Err .InvalidSignature)
-- Negative control: the check can fail.
#guard !(run flippedMessage flippedSignature).reducesTo (.Ok ())
-- Another target sum is another scheme.
#guard (generic.VerifyingKey.verify keccak (TargetSum 387#u16) (arr 50#usize publicKey, ())
  (arr 32#usize validMessage) (arr 1177#usize validSignature).to_slice).reducesTo
  (.Err .InvalidSignature)
-- A valid signature one byte short or long is refused for its length.
#guard (generic.VerifyingKey.verify keccak (TargetSum 388#u16) (key publicKey)
  (arr 32#usize validMessage) (arr 1176#usize (validSignature.take 1176)).to_slice).reducesTo
  (.Err .InvalidLength)
#guard (generic.VerifyingKey.verify keccak (TargetSum 388#u16) (key publicKey)
  (arr 32#usize validMessage) (arr 1178#usize (validSignature ++ [0])).to_slice).reducesTo
  (.Err .InvalidLength)

-- `node`: the spec and the extracted code agree, and level 0 fails its assertion.
def p := arr 18#usize (publicKey.drop 32)
def l := arr 32#usize (publicKey.take 32)
def r := arr 32#usize (validSignature.take 32)
#guard (primitives.node keccak p 3#u8 0x01020304#u32 l r).reducesTo
  (arr 32#usize (Spec.Winternitz.node Spec.Keccak.keccak256 (publicKey.drop 32) 3 0x01020304
    (publicKey.take 32) (validSignature.take 32)))
#guard match (primitives.node keccak p 0#u8 0#u32 l r).match with
  | .vis (.fail .assertionFailure) _ => true
  | _ => false

-- The classical encodings: the extracted `encode` gives the spec's codewords, and the
-- extracted verifier accepts what the spec signs and refuses another message.
open Spec.Vectors.Winternitz in
def classical {Self Cw : Type} (inst : encoding.Encoding Self Cw) (N : Usize)
    (E : Spec.Winternitz.Encoding) (m : List UInt8) : Bool :=
  let pk := Spec.Winternitz.publicLeaf Spec.Keccak.keccak256 E Spec.Vectors.Winternitz.p 0
    (starts E.chains) ++ Spec.Vectors.Winternitz.p
  match Spec.Winternitz.sign Spec.Keccak.keccak256 E Spec.Vectors.Winternitz.p 0
      (starts E.chains) [] m with
  | some σ =>
    let v (m : List UInt8) := generic.VerifyingKey.verify keccak inst
      ((arr 50#usize pk, ()) : generic.VerifyingKey Unit Self) (arr 32#usize m) (arr N σ).to_slice
    (v m).reducesTo (.Ok ()) && (v otherMessage).reducesTo (.Err .InvalidSignature)
  | none => false

#guard classical encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867 2144#usize
  Spec.Winternitz.checksum4 Spec.Vectors.Winternitz.dense
#guard classical encoding.Checksum8.Insts.Solana_winternitzEncodingEncodingArrayU834 1088#usize
  Spec.Winternitz.checksum8 Spec.Vectors.Winternitz.dense

end Spec.ExtractedVectors
