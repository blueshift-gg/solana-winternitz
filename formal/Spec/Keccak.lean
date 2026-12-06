/-!
Keccak-256 (the original Keccak padding, not SHA3-256), transcribed from FIPS 202 (NIST,
August 2015). Section numbers refer to that document. Bytes in, bytes out; structural
recursion only, so the kernel can evaluate it on test vectors.

The round constants and rotation offsets are computed by the document's own algorithms
(§3.2.2 and Algorithm 5), so there is no constant table to mistype.

Keccak-256 differs from SHA3-256 only in the padding byte: `0x01` here (the `pad10*1`
rule of §5.1 on the message itself), `0x06` there (the same rule after the `01` suffix of
§6.1). No claim mentions this function: the claims hold for every `Hash` implementation.
It serves the vectors, where a test `Hash` instance computes it; that the crate's
`Keccak256` (the `sol_keccak256` syscall on chain) computes it is trusted
(`formal/README.md`, Trusted).
-/

namespace Spec.Keccak

/-- §2.4: `ROT` on a 64-bit lane, towards the high bits, by `n mod 64`. -/
def rotl (x : UInt64) (n : Nat) : UInt64 :=
  if n % 64 = 0 then x
  else (x <<< (n % 64).toUInt64) ||| (x >>> (64 - n % 64).toUInt64)

/-- §3.1.2: lane `(x, y)` of a state held as 25 lanes, at index `x + 5y`. -/
def lane (a : List UInt64) (x y : Nat) : UInt64 := a.getD (x % 5 + 5 * (y % 5)) 0

/-- A state from its lanes, row by row. -/
def build (f : Nat → Nat → UInt64) : List UInt64 :=
  (List.range 25).map fun i => f (i % 5) (i / 5)

/-- §3.2.1, θ. -/
def theta (a : List UInt64) : List UInt64 :=
  let c := fun x => lane a x 0 ^^^ lane a x 1 ^^^ lane a x 2 ^^^ lane a x 3 ^^^ lane a x 4
  let d := fun x => c (x + 4) ^^^ rotl (c (x + 1)) 1
  build fun x y => lane a x y ^^^ d x

/-- §3.2.2, step 3: the rotation offsets, as `((x, y), offset)` pairs. Starting at
`(1, 0)`, step `t` gives `(t + 1)(t + 2)/2` and moves to `(y, 2x + 3y mod 5)`. -/
def rhoOffsets : List ((Nat × Nat) × Nat) :=
  ((List.range 24).foldl
    (fun (acc : List ((Nat × Nat) × Nat) × Nat × Nat) t =>
      let (l, x, y) := acc
      (((x, y), (t + 1) * (t + 2) / 2) :: l, y, (2 * x + 3 * y) % 5))
    ([], 1, 0)).1

/-- §3.2.2, ρ: lane `(0, 0)` is unchanged. -/
def rho (a : List UInt64) : List UInt64 :=
  build fun x y => rotl (lane a x y) ((rhoOffsets.lookup (x, y)).getD 0)

/-- §3.2.3, π: `A′[x, y] = A[(x + 3y) mod 5, x]`. -/
def pi (a : List UInt64) : List UInt64 := build fun x y => lane a (x + 3 * y) x

/-- §3.2.4, χ. -/
def chi (a : List UInt64) : List UInt64 :=
  build fun x y => lane a x y ^^^ (~~~lane a (x + 1) y &&& lane a (x + 2) y)

/-- §3.2.5, Algorithm 5, one step of the register as a byte whose bit `i` is `R[i]`:
shift in a zero, then fold `R[8]` into `R[0]`, `R[4]`, `R[5]`, `R[6]`. -/
def lfsrStep (r : Nat) : Nat :=
  let s := r * 2
  if s ≥ 256 then (s - 256) ^^^ 0x71 else s

/-- §3.2.5, Algorithm 5: `rc(t)`, bit `R[0]` after `t mod 255` steps from `R = 10000000`. -/
def rc (t : Nat) : Bool := (Nat.repeat lfsrStep (t % 255) 1) % 2 = 1

/-- §3.2.5, Algorithm 6, steps 2–3: `RC[2^j − 1] = rc(j + 7·ir)` for `j = 0 … 6`. -/
def roundConstant (ir : Nat) : UInt64 :=
  (List.range 7).foldl
    (fun acc j => if rc (j + 7 * ir) then acc ||| ((1 : UInt64) <<< (2 ^ j - 1).toUInt64) else acc)
    0

/-- §3.2.5, ι. -/
def iota (ir : Nat) (a : List UInt64) : List UInt64 :=
  build fun x y => if x = 0 ∧ y = 0 then lane a 0 0 ^^^ roundConstant ir else lane a x y

/-- §3.3: `Rnd(A, ir) = ι(χ(π(ρ(θ(A)))), ir)`. -/
def round (ir : Nat) (a : List UInt64) : List UInt64 := iota ir (chi (pi (rho (theta a))))

/-- §3.3, §3.4: Keccak-f[1600], rounds 0 to 23. -/
def keccakF (a : List UInt64) : List UInt64 := (List.range 24).foldl (fun s ir => round ir s) a

/-- §3.1.2: a lane from eight bytes, least significant first. -/
def laneOfBytes (b : List UInt8) : UInt64 :=
  b.foldr (fun byte acc => acc <<< 8 ||| byte.toUInt64) 0

/-- §3.1.3: a lane as eight bytes, least significant first. -/
def bytesOfLane (l : UInt64) : List UInt8 :=
  (List.range 8).map fun i => (l >>> (8 * i).toUInt64).toUInt8

/-- The rate of Keccak-256 in bytes: `1600 − 2·256` bits (§6.1, capacity `2d`). -/
def rate : Nat := 136

/-- §4, Algorithm 8, step 6: XOR one rate-sized block into the state and permute. -/
def absorbBlock (a : List UInt64) (block : List UInt8) : List UInt64 :=
  keccakF ((List.range 25).map fun i =>
    a.getD i 0 ^^^ (if i < rate / 8 then laneOfBytes ((block.drop (8 * i)).take 8) else 0))

/-- §5.1 `pad10*1` on whole bytes: a `1` bit, zeros, and a final `1` bit, to a multiple
of the rate. With one byte of room the two bits share it (`0x81`). -/
def pad (m : List UInt8) : List UInt8 :=
  let q := rate - m.length % rate
  if q = 1 then m ++ [0x81] else m ++ [0x01] ++ List.replicate (q - 2) 0 ++ [0x80]

/-- Absorb `n` blocks of `rate` bytes. -/
def absorb : Nat → List UInt8 → List UInt64 → List UInt64
  | 0, _, a => a
  | n + 1, m, a => absorb n (m.drop rate) (absorbBlock a (m.take rate))

/-- Keccak-256: `KECCAK[512](M, 256)` of §6.1 without the SHA-3 suffix. 32 bytes. -/
def keccak256 (m : List UInt8) : List UInt8 :=
  let p := pad m
  let a := absorb (p.length / rate) p (List.replicate 25 0)
  ((a.take 4).flatMap bytesOfLane)

end Spec.Keccak
