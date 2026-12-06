import { keccak_256 } from '@noble/hashes/sha3.js';
import { CryptoError, SigningError, signingError, type FillRandom } from './error.js';

/** 36 four-bit digits from an 18-byte hash; ≥ 138 bits, eq. (13). */
export const CHAINS = 36;
export const POSITIONS = 16;
/** `n`, chain elements, leaves and nodes alike: eq. (15) at L = 2^8. */
export const ELEMENT_LENGTH = 32;
/** `ρ`: eq. (14) at L = 2^8, K = 2^25. */
export const SALT_LENGTH = 25;
/** `P`: eq. (16). */
export const PARAMETER_LEN = 18;
export const ELEMENTS_LENGTH = CHAINS * ELEMENT_LENGTH;
/** The largest sum reached in 2^20 expected salts: 152 verifier chain steps (§8 trades signing time for them). Equal-sum vectors are incomparable (Lemma 7). */
export const TARGET_SUM = 388;
/** `K` of Construction 3. Lemma 3 bounds failure by encoding error raised to `K`. */
export const MAX_TRIALS = 1 << 25;
export const ROLE_CHAIN = 0;
export const ROLE_TREE = 1;
export const ROLE_MESSAGE = 2;
/** Application-supplied digest length in bytes (Remark 1). */
export const MESSAGE_LEN = 32;

/** `leaf || P` for a one-time key; `@blueshift-gg/solana-xmss` uses `root || P`. */
export const PUBLIC_KEY_LEN = ELEMENT_LENGTH + PARAMETER_LEN;
/** `(ρ, σ_OTS)` of Construction 3. */
export const SIGNATURE_LEN = SALT_LENGTH + ELEMENTS_LENGTH;

export function concat(...parts: Uint8Array[]): Uint8Array {
  const out = new Uint8Array(parts.reduce((n, p) => n + p.length, 0));
  let offset = 0;
  for (const p of parts) {
    out.set(p, offset);
    offset += p.length;
  }
  return out;
}

export function bytes(value: Uint8Array, length: number, what: string): Uint8Array {
  if (!(value instanceof Uint8Array) || value.length !== length) throw new CryptoError('InvalidLength', `${what}: expected ${length} bytes`);
  return Uint8Array.from(value);
}

export function u32be(n: number): Uint8Array {
  const out = new Uint8Array(4);
  new DataView(out.buffer).setUint32(0, n, false);
  return out;
}

export function u32le(n: number): Uint8Array {
  const out = new Uint8Array(4);
  new DataView(out.buffer).setUint32(0, n, true);
  return out;
}

export function equal(a: Uint8Array, b: Uint8Array): boolean {
  return a.length === b.length && a.every((x, i) => x === b[i]);
}

/** Construction 6: low-first nibbles; the message tweak is the little-endian leaf, then the target sum. */
export function encode(salt: Uint8Array, parameter: Uint8Array, leaf: number, message: Uint8Array): Uint8Array | undefined {
  const digest = keccak_256(concat(salt, parameter, Uint8Array.of(ROLE_MESSAGE), u32le(leaf), Uint8Array.of(TARGET_SUM & 0xff, TARGET_SUM >> 8), message));
  const x = Uint8Array.from({ length: CHAINS }, (_, i) => (digest[i >> 1]! >> (4 * (i & 1))) & 0x0f);
  return x.reduce((a, b) => a + b, 0) === TARGET_SUM ? x : undefined;
}

/** The step entering `k` uses tweak `k`; Lemma 2 permits splitting at the signed position. */
export function walk(parameter: Uint8Array, leaf: number, i: number, from: number, to: number, x: Uint8Array): Uint8Array {
  for (let k = from; k < to; k++) {
    x = keccak_256(concat(parameter, Uint8Array.of(ROLE_CHAIN), u32be(leaf), Uint8Array.of(i, k + 1), x));
  }
  return x;
}

export function treeTweak(level: number, index: number): Uint8Array {
  return concat(Uint8Array.of(ROLE_TREE, level), u32be(index));
}

/** Construction 1 leaf over the 36 chain ends. */
export function leafHash(parameter: Uint8Array, leaf: number, ends: Uint8Array[]): Uint8Array {
  return keccak_256(concat(parameter, treeTweak(0, leaf), ...ends));
}

/** Construction 1 node at level 1 or above; level 0 holds leaves. */
export function node(parameter: Uint8Array, level: number, index: number, left: Uint8Array, right: Uint8Array): Uint8Array {
  if (!Number.isInteger(level) || level < 1 || level > 255) throw new RangeError('level 0 holds leaves');
  return keccak_256(concat(parameter, treeTweak(level, index), left, right));
}

/** The leaf a one-time signature `(salt, elements)` at `leaf` commits to for
 * `message`, or `undefined` if the salted digest misses the target sum. */
export function leaf(parameter: Uint8Array, leaf: number, salt: Uint8Array, elements: Uint8Array, message: Uint8Array): Uint8Array | undefined {
  const x = encode(salt, parameter, leaf, message);
  return x && leafHash(parameter, leaf, endsFromSignature(parameter, leaf, x, elements));
}

export function endsFromSignature(parameter: Uint8Array, leaf: number, x: Uint8Array, elements: Uint8Array): Uint8Array[] {
  return Array.from({ length: CHAINS }, (_, i) =>
    walk(parameter, leaf, i, x[i]!, POSITIONS - 1, elements.subarray(i * ELEMENT_LENGTH, (i + 1) * ELEMENT_LENGTH)),
  );
}

export function sampleSalt(parameter: Uint8Array, leaf: number, message: Uint8Array, fill: FillRandom): Uint8Array {
  const salt = new Uint8Array(SALT_LENGTH);
  for (let trial = 0; trial < MAX_TRIALS; trial++) {
    try { fill(salt); } catch (error) { throw signingError(error, 'Random'); }
    if (encode(salt, parameter, leaf, message)) return salt.slice();
  }
  throw new SigningError('SaltsExhausted', '2^25 salts missed the target sum; the leaf is spent');
}

/** The length of the seed every key is derived from. */
export const SEED_LEN = 32;
/** Prefixes every derivation input after the seed. */
const DERIVE = new TextEncoder().encode('solana-winternitz/derive');
/** Names the encoding in key derivation: target sum `T` is `[0, T lo, T hi]`. */
const DOMAIN = Uint8Array.of(0, TARGET_SUM & 0xff, TARGET_SUM >> 8);

/** The one-time keys of a `2^height`-leaf instance, derived from a seed:
 * `P` from `H(seed ‖ tag ‖ DOMAIN ‖ height)` and chain `i` of leaf `l` from
 * `H(seed ‖ tag ‖ DOMAIN ‖ height ‖ l ‖ i)`. */
export class Leaves {
  readonly #seed: Uint8Array;
  readonly #height: number;
  readonly #parameter: Uint8Array;

  /** Derive the instance's `P`; chain starts are derived as they are used. */
  constructor(seed: Uint8Array, height: number) {
    if (!Number.isInteger(height) || height < 0 || height >= 32) throw new RangeError('leaf indices are u32');
    this.#seed = bytes(seed, SEED_LEN, 'seed');
    this.#height = height;
    this.#parameter = this.#derive(new Uint8Array(0)).slice(0, PARAMETER_LEN);
  }

  /** A copy of the seed; wipe it after use. */
  get seed(): Uint8Array { return this.#seed.slice(); }

  /** The public parameter `P`. */
  get parameter(): Uint8Array { return this.#parameter.slice(); }

  #derive(input: Uint8Array): Uint8Array {
    const preimage = concat(this.#seed, DERIVE, DOMAIN, Uint8Array.of(this.#height), input);
    try { return keccak_256(preimage); } finally { preimage.fill(0); }
  }

  #check(leaf: number): void {
    if (!Number.isInteger(leaf) || leaf < 0 || leaf >= 2 ** this.#height) throw new CryptoError('InvalidEncoding', `leaf: expected 0..${2 ** this.#height}`);
  }

  /** The chains of `leaf`, each walked from its start to `to(i)`. */
  #walk(leaf: number, to: (i: number) => number): Uint8Array[] {
    const input = concat(u32be(leaf), new Uint8Array(1));
    return Array.from({ length: CHAINS }, (_, i) => {
      input[4] = i;
      const start = this.#derive(input);
      const element = walk(this.#parameter, leaf, i, 0, to(i), start);
      if (element !== start) start.fill(0);
      return element;
    });
  }

  /** The public leaf of `leaf`: the hash of its chain ends. */
  leaf(leaf: number): Uint8Array {
    this.#check(leaf);
    return leafHash(this.#parameter, leaf, this.#walk(leaf, () => POSITIONS - 1));
  }

  /** The one-time signature `salt ‖ elements` at `leaf` with an accepted salt. */
  sign(leaf: number, message: Uint8Array, salt: Uint8Array): Uint8Array {
    this.#check(leaf);
    const x = encode(bytes(salt, SALT_LENGTH, 'salt'), this.#parameter, leaf, bytes(message, MESSAGE_LEN, 'message'));
    if (!x) throw new CryptoError('InvalidEncoding', 'salt misses the target sum');
    return concat(salt, ...this.#walk(leaf, (i) => x[i]!));
  }
}
