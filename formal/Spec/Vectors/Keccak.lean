import Spec.Keccak
import Spec.Vectors

/-!
Keccak-256 on oracle vectors, checked by the kernel. Digests from
`openssl dgst -keccak-256` (OpenSSL 3, an independent implementation). The lengths cover
the padding branches: empty, short, one byte of room (135: the `0x81` pad), a full block
(136: a block of padding only), and three blocks (300).
-/

namespace Spec.Vectors.Keccak

open Spec.Keccak Spec.Vectors

example : keccak256 [] =
    hex "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470" := by decide +kernel
example : keccak256 (ascii "abc") =
    hex "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45" := by decide +kernel
example : keccak256 (List.replicate 135 0x61) =
    hex "34367dc248bbd832f4e3e69dfaac2f92638bd0bbd18f2912ba4ef454919cf446" := by decide +kernel
example : keccak256 (List.replicate 136 0x61) =
    hex "a6c4d403279fe3e0af03729caada8374b5ca54d8065329a3ebcaeb4b60aa386e" := by decide +kernel
example : keccak256 (List.replicate 300 0x61) =
    hex "5b7e0e47a96f32a88b4f14ca177982790807c40e1a105742ba0fc1babe1ef826" := by decide +kernel

end Spec.Vectors.Keccak
