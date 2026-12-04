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
-- Chain 17 is signed at position 14: one step, tweaked with position 15, reaches its end.
example : walk p 0 17 14 1 (element (validSignature.drop saltLen) 17) =
    hex "d8adc348450d67201e98f92c077f59dba5f8ad1714ad8d" := by decide +kernel
-- Chains signed at position 15 are already at their end.
example : walk p 0 0 15 0 (element (validSignature.drop saltLen) 0) =
    (validSignature.drop saltLen).take elementLen := by decide +kernel
-- A node at level 3, index 0x01020304.
example : node p 3 0x01020304 (publicKey.take 23) (validSignature.take 23) =
    hex "af424920771ed0d21b3edb45afc8afd2bd66337e166263" := by decide +kernel

#guard verify publicKey validMessage validSignature
#guard !verify publicKey otherMessage otherSignature
#guard !verify publicKey missedSumMessage missedSumSignature
#guard !verify publicKey flippedMessage flippedSignature

end Spec.Vectors.Winternitz
