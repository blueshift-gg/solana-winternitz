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
    some [15, 15, 8, 11, 6, 14, 14, 13, 15, 13, 7, 14, 0, 14, 12, 6, 2, 12, 11, 5, 13, 12, 11, 4,
      15, 14, 11, 13, 8, 13, 10, 11, 14, 9, 8, 15] := by decide +kernel
-- A digit sum below the target and one above it are both refused.
example : (tsDigits (missedSumSignature.take 25) 0 missedSumMessage).sum = 288 := by
  decide +kernel
example : E.encode keccak256 p 0 (missedSumSignature.take 25) missedSumMessage = none := by
  decide +kernel
example : (tsDigits (overshotSignature.take 25) 0 overshotMessage).sum = 389 := by
  decide +kernel
example : E.encode keccak256 p 0 (overshotSignature.take 25) overshotMessage = none := by
  decide +kernel
-- Chain 5 is signed at position 14: one step, tweaked with position 15, reaches its end.
example : walk keccak256 p 0 5 14 1 (element (validSignature.drop 25) 5) =
    hex "2dfd373691e0b16ee730d1743b50e081ca631cf02763f75788ca908790bb48f3" := by decide +kernel
-- Chains signed at position 15 are already at their end.
example : walk keccak256 p 0 0 15 0 (element (validSignature.drop 25) 0) =
    (validSignature.drop 25).take elementLen := by decide +kernel
-- A node at level 3, index 0x01020304.
example : node keccak256 p 3 0x01020304 (publicKey.take 32) (validSignature.take 32) =
    hex "c4e34fbe3f6cb3f647098d477a9eebfd16a10edeed71a3f8b1d773412bd9125f" := by decide +kernel

/-! A non-zero leaf index, `0x01020304`, tells the message tweak's little-endian index from
the chain and tree tweaks' big-endian one (at leaf 0 they coincide). -/

example : tsDigits (validSignature.take 25) 0x01020304 validMessage =
    [8, 8, 13, 7, 2, 8, 13, 8, 10, 12, 3, 12, 5, 8, 0, 2, 4, 13, 12, 15, 2, 3, 12, 13, 6, 6, 11,
      4, 9, 8, 1, 8, 2, 3, 4, 15] := by decide +kernel
example : walk keccak256 p 0x01020304 5 14 1 (element (validSignature.drop 25) 5) =
    hex "1a0b58d2aecd2f4d367f21bd8ec15bb1613813a86c3ef43fd9c59485807b0fc7" := by decide +kernel

/-! The classical encodings: no hash, so the kernel checks them on two messages each,
one sparse (most digits zero, the checksum near its maximum) and one dense. -/

def dense : List UInt8 := (validSignature.drop 25).take 32

example : checksum4.encode keccak256 p 0 [] validMessage =
    some [15, 6, 14, 6, 5, 6, 13, 2, 4, 7, 9, 6, 13, 6, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 5, 4, 3] := by decide +kernel
example : checksum4.encode keccak256 p 0 [] dense =
    some [12, 4, 4, 12, 4, 8, 3, 0, 10, 15, 9, 4, 9, 2, 8, 5, 10, 0, 15, 3, 2, 4, 6, 0, 5, 12, 8,
      8, 8, 12, 8, 15, 15, 11, 8, 13, 11, 1, 8, 5, 1, 15, 4, 5, 9, 8, 12, 11, 4, 12, 14, 15, 2,
      0, 11, 9, 5, 1, 13, 7, 5, 0, 1, 6, 13, 14, 1] := by decide +kernel
example : checksum8.encode keccak256 p 0 [] validMessage =
    some [111, 110, 101, 45, 116, 105, 109, 101, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 194, 28] := by decide +kernel
example : checksum8.encode keccak256 p 0 [] dense =
    some [76, 196, 132, 3, 250, 73, 41, 88, 10, 63, 66, 6, 197, 136, 200, 248, 191, 216, 27, 88,
      241, 84, 137, 188, 196, 254, 2, 155, 21, 125, 5, 97, 252, 16] := by decide +kernel

/-! The signer side (Gen and Sign) on the vector's chain starts, which the Rust derives from
the seed `0x07 ‖ … ‖ 0x07` as chain `i` of leaf 0 at height 0: Keccak-256 of
`seed ‖ "solana-winternitz/derive" ‖ DOMAIN ‖ 0 ‖ be32 0 ‖ i`, with `TargetSum<388>`'s
`DOMAIN = [0, 0x84, 0x01]`. Test data only: key derivation is not claimed. -/

def chainStarts : List (List UInt8) :=
  (List.range 36).map fun c =>
    keccak256 (List.replicate 32 7 ++ ascii "solana-winternitz/derive" ++ [0, 0x84, 0x01, 0] ++
      be32 0 ++ [UInt8.ofNat c])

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

/-! Completeness under the classical encodings, on arbitrary chain starts (byte `i` being
`(i mod 251) xor 7`; 67 for `Checksum<4>`, the first 34 for `Checksum<8>`): Sign then Ver
accepts, and a flipped message is refused. -/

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
