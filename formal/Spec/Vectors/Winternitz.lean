import Spec.Winternitz
import Spec.Vectors

/-!
The Winternitz spec on the crate's vectors (`tests/vectors.json`), which the Rust and
TypeScript implementations both verify: one accepted signature and one rejection per
branch (wrong message, a salt that misses the target sum, a wrong chain element).

The kernel checks the pieces (the codeword, a chain, a node), with expected values from an
independent implementation: a Python script over `openssl dgst -keccak-256` that also
reproduces the vector's public key. A whole verification is 154 Keccak calls, too slow
for the kernel, so those run compiled (`#guard`), still on the spec itself.
-/

namespace Spec.Vectors.Winternitz

open Spec.Winternitz Spec.Vectors

def p : List UInt8 := publicKey.drop elementLen

-- Construction 6 accepts the valid salt with these digits, and refuses the other salt.
example : encode (validSignature.take saltLen) p 0 validMessage =
    some [15, 8, 7, 13, 1, 12, 12, 12, 12, 15, 11, 15, 13, 15, 13, 13, 15, 14, 11, 7, 10, 11, 3,
      5, 7, 11, 13, 13, 13, 15, 3, 12, 4, 10, 12, 12] := by decide +kernel
example : encode (missedSumSignature.take saltLen) p 0 missedSumMessage = none := by
  decide +kernel
-- A digit sum above the target is refused as well as one below it.
example : (digits (Spec.Keccak.keccak256 (messageInput (overshotSignature.take saltLen) p 0
    overshotMessage))).sum = 397 := by decide +kernel
example : encode (overshotSignature.take saltLen) p 0 overshotMessage = none := by
  decide +kernel
-- Chain 17 is signed at position 14: one step, tweaked with position 15, reaches its end.
example : walk p 0 17 14 1 (element (validSignature.drop saltLen) 17) =
    hex "d8adc348450d67201e98f92c077f59dba5f8ad1714ad8d" := by decide +kernel
-- Chains signed at position 15 are already at their end.
example : walk p 0 0 15 0 (element (validSignature.drop saltLen) 0) =
    (validSignature.drop saltLen).take elementLen := by decide +kernel
-- A node at level 3, index 0x01020304.
example : node p 3 0x01020304 (publicKey.take 23) (validSignature.take 23) =
    hex "af424920771ed0d21b3edb45afc8afd2bd66337e166263" := by decide +kernel

/-! A non-zero leaf index, `0x01020304`, tells the message tweak's little-endian index from
the chain and tree tweaks' big-endian one (at leaf 0 they coincide). The salt is the first
accepted counter at that leaf, found with the crate's `encode`; the elements are the valid
signature's, as arbitrary chain values. Expected values from the Python/OpenSSL script. -/

def leafSalt : List UInt8 := [0xff, 0xb6, 0, 0] ++ List.replicate 21 0
def els : List UInt8 := validSignature.drop saltLen

example : encode leafSalt p 0x01020304 validMessage =
    some [12, 7, 10, 11, 5, 14, 8, 8, 13, 6, 13, 15, 14, 12, 12, 14, 14, 13, 11, 10, 15, 9, 15,
      13, 13, 11, 5, 15, 8, 14, 7, 0, 8, 15, 7, 11] := by decide +kernel
example : walk p 0x01020304 5 14 1 (element els 5) =
    hex "2336738c2d10a8dcf4c1179f171adef37b63db1bb2dca7" := by decide +kernel
#guard leaf p 0x01020304 leafSalt els validMessage ==
  some (hex "f98db2652f8eb726e61326e7133ffe944696cf3eeebd94")

/-! The signer side (Gen and Sign) on the vector's documented chain starts, byte `i` of
the 828 being `(i mod 251) xor 7`: it derives the vector's key and signature. -/

def chainStarts : List (List UInt8) :=
  (List.range chains).map fun c =>
    (List.range elementLen).map fun j => UInt8.ofNat (((elementLen * c + j) % 251) ^^^ 7)

#guard publicLeaf p 0 chainStarts == publicKey.take elementLen
#guard sign p 0 chainStarts (validSignature.take saltLen) validMessage == some els

#guard verify publicKey validMessage validSignature
#guard !verify publicKey otherMessage otherSignature
#guard !verify publicKey missedSumMessage missedSumSignature
#guard !verify publicKey overshotMessage overshotSignature
#guard !verify publicKey flippedMessage flippedSignature

/-- The digit sum of a signature's salt, and whether its elements are `chainStarts` walked to
that salt's own digits: then only the target-sum check stands between it and acceptance. -/
def ownCodeword (sig m : List UInt8) : Nat × Bool :=
  let x := digits (Spec.Keccak.keccak256 (messageInput (sig.take saltLen) p 0 m))
  (x.sum, sig.drop saltLen ==
    (List.range chains).flatMap fun i => walk p 0 i 0 (x.getD i 0) (chainStarts.getD i []))

-- The two off-target vectors are signed for their own codewords, one below the target and
-- one above, so a verifier that accepts either side of 388 accepts one of them.
#guard ownCodeword missedSumSignature missedSumMessage == (311, true)
#guard ownCodeword overshotSignature overshotMessage == (397, true)

end Spec.Vectors.Winternitz
