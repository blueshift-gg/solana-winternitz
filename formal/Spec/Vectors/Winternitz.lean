import Spec.Winternitz
import Spec.Keccak
import Spec.Vectors

/-!
The Winternitz spec on the crate's vectors (`tests/vectors.json`), which the Rust and
TypeScript implementations both verify, at the default scheme: Keccak-256 (`Spec.Keccak`)
and target sum 388. One accepted signature and one rejection per branch (wrong message, a
salt below the target sum, a salt above it, a wrong chain element).

The kernel checks the pieces (the codeword, a chain step, a node, the checksum digits),
with expected values from an independent implementation: a Python script over
`openssl dgst -keccak-256` that also verifies the valid vector from scratch. A whole
verification is over a hundred Keccak calls, too slow for the kernel, so those run
compiled (`#guard`), still on the spec itself.
-/

namespace Spec.Vectors.Winternitz

open Spec.Winternitz Spec.Vectors Spec.Keccak

def p : List UInt8 := publicKey.drop elementLen
def E : Encoding := targetSum 388

/-- The digits of the target-sum message hash, accepted or not. -/
def tsDigits (salt : List UInt8) (leaf : Nat) (m : List UInt8) : List Nat :=
  (List.range 36).map (digit 4 (keccak256 (messageInput salt p leaf 388 m)))

-- Construction 6 accepts the valid salt with these digits.
example : E.encode keccak256 p 0 (validSignature.take 25) validMessage =
    some [15, 15, 14, 5, 10, 14, 11, 3, 9, 14, 14, 6, 8, 0, 14, 14, 6, 10, 9, 15, 7, 7, 10, 7,
      13, 9, 15, 15, 13, 15, 14, 6, 10, 15, 13, 13] := by decide +kernel
-- A digit sum below the target and one above it are both refused.
example : (tsDigits (missedSumSignature.take 25) 0 missedSumMessage).sum = 281 := by
  decide +kernel
example : E.encode keccak256 p 0 (missedSumSignature.take 25) missedSumMessage = none := by
  decide +kernel
example : (tsDigits (overshotSignature.take 25) 0 overshotMessage).sum = 403 := by
  decide +kernel
example : E.encode keccak256 p 0 (overshotSignature.take 25) overshotMessage = none := by
  decide +kernel
-- Chain 2 is signed at position 14: one step, tweaked with position 15, reaches its end.
example : walk keccak256 p 0 2 14 1 (element (validSignature.drop 25) 2) =
    hex "6f39f5d54b38b92612a06ac5574171c1511451f55d572ed802ac19abbb2a3bd6" := by decide +kernel
-- Chains signed at position 15 are already at their end.
example : walk keccak256 p 0 0 15 0 (element (validSignature.drop 25) 0) =
    (validSignature.drop 25).take elementLen := by decide +kernel
-- A node at level 3, index 0x01020304.
example : node keccak256 p 3 0x01020304 (publicKey.take 32) (validSignature.take 32) =
    hex "18f279b4bcaa06d66a3d6ba1cfe9b800e255c2b3d8af389fb23e28c17c3a73f3" := by decide +kernel

/-! A non-zero leaf index, `0x01020304`, tells the message tweak's little-endian index from
the chain and tree tweaks' big-endian one (at leaf 0 they coincide). -/

example : tsDigits (validSignature.take 25) 0x01020304 validMessage =
    [13, 9, 4, 2, 3, 1, 5, 8, 9, 15, 15, 0, 11, 0, 6, 1, 5, 7, 5, 5, 13, 1, 5, 9, 6, 15, 14, 12,
      8, 11, 6, 6, 15, 15, 2, 5] := by decide +kernel
example : walk keccak256 p 0x01020304 5 14 1 (element (validSignature.drop 25) 5) =
    hex "31b32230036dab505bd02761ba5ca30858f4056183246b9a10ae429f13d20393" := by decide +kernel

/-! The classical encodings: no hash, so the kernel checks them on two messages each,
one sparse (most digits zero, the checksum near its maximum) and one dense. -/

def dense : List UInt8 := (validSignature.drop 25).take 32

example : checksum4.encode keccak256 p 0 [] validMessage =
    some [15, 6, 14, 6, 5, 6, 13, 2, 4, 7, 9, 6, 13, 6, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 5, 4, 3] := by decide +kernel
example : checksum4.encode keccak256 p 0 [] dense =
    some [9, 13, 7, 5, 0, 2, 7, 7, 6, 12, 8, 11, 9, 3, 7, 4, 0, 3, 4, 11, 10, 11, 0, 0, 15, 8,
      11, 10, 4, 5, 12, 7, 2, 3, 6, 11, 10, 4, 12, 3, 8, 3, 11, 14, 2, 5, 14, 8, 13, 11, 1, 1,
      14, 5, 2, 15, 2, 5, 4, 1, 1, 12, 3, 8, 13, 0, 2] := by decide +kernel
example : checksum8.encode keccak256 p 0 [] validMessage =
    some [111, 110, 101, 45, 116, 105, 109, 101, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 194, 28] := by decide +kernel
example : checksum8.encode keccak256 p 0 [] dense =
    some [217, 87, 32, 119, 198, 184, 57, 71, 48, 180, 186, 0, 143, 171, 84, 124, 50, 182, 74,
      60, 56, 235, 82, 142, 189, 17, 94, 242, 82, 20, 193, 131, 58, 17] := by decide +kernel

/-! The signer side (Gen and Sign) on the vector's documented chain starts, byte `i` of the
1,152 being `(i mod 251) xor 7`: it derives the vector's key and signature. -/

def chainStarts : List (List UInt8) :=
  (List.range 36).map fun c =>
    (List.range elementLen).map fun j => UInt8.ofNat (((elementLen * c + j) % 251) ^^^ 7)

#guard publicLeaf keccak256 E p 0 chainStarts == publicKey.take elementLen
#guard sign keccak256 E p 0 chainStarts (validSignature.take 25) validMessage ==
  some (validSignature.drop 25)

#guard verify keccak256 E publicKey validMessage validSignature
#guard !verify keccak256 E publicKey otherMessage otherSignature
#guard !verify keccak256 E publicKey missedSumMessage missedSumSignature
#guard !verify keccak256 E publicKey overshotMessage overshotSignature
#guard !verify keccak256 E publicKey flippedMessage flippedSignature
-- The scheme is a parameter: the valid signature fails under another target sum.
#guard !verify keccak256 (targetSum 387) publicKey validMessage validSignature

/-- Whether a signature's elements are `chainStarts` walked to its salt's own digits: then
only the target-sum check stands between it and acceptance. -/
def ownCodeword (sig m : List UInt8) : Bool :=
  let x := tsDigits (sig.take 25) 0 m
  sig.drop 25 ==
    (List.range 36).flatMap fun i => walk keccak256 p 0 i 0 (x.getD i 0) (chainStarts.getD i [])

-- The two off-target vectors are signed for their own codewords, one below the target and
-- one above, so a verifier that accepts either side of 388 accepts one of them.
#guard ownCodeword missedSumSignature missedSumMessage
#guard ownCodeword overshotSignature overshotMessage

/-! Completeness under the classical encodings, on the same chain starts (67 for
`Checksum<4>`, the first 34 for `Checksum<8>`): Sign then Ver accepts, and a flipped
message is refused. -/

def starts (n : Nat) : List (List UInt8) :=
  (List.range n).map fun c =>
    (List.range elementLen).map fun j => UInt8.ofNat (((elementLen * c + j) % 251) ^^^ 7)

def classical (E : Encoding) (m : List UInt8) : Bool :=
  let pk := publicLeaf keccak256 E p 0 (starts E.chains) ++ p
  match sign keccak256 E p 0 (starts E.chains) [] m with
  | some σ => verify keccak256 E pk m σ && !verify keccak256 E pk otherMessage σ
  | none => false

#guard classical checksum4 dense
#guard classical checksum8 dense

end Spec.Vectors.Winternitz
