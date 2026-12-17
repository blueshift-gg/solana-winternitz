/** Raw keys with caller-managed leaf usage, and the pieces
 * `@blueshift-gg/solana-xmss` builds its tree signer from. A raw key signs any
 * leaf as often as asked: the caller must enforce one attempt per leaf and
 * persist it before releasing a signature. Prefer `./signer`.
 *
 * Every key is derived from a 32-byte seed, so the seed alone restores it. The
 * derivation names the encoding and tree height, so one seed's keys under two
 * schemes share no chain. */
import { sampleSalt, bytes, concat, Leaves, MESSAGE_LEN } from './core.js';
import { SigningError, type FillRandom } from './error.js';
import { VerifyingKey } from './verifying-key.js';

export { Leaves, SEED_LEN } from './core.js';
export { SigningError, type SigningErrorCode, type FillRandom } from './error.js';

/** A one-time key: the single leaf of a height-0 instance. */
export class SecretKey {
  static readonly HEIGHT = 0;
  readonly #leaves: Leaves;

  private constructor(leaves: Leaves) {
    this.#leaves = leaves;
  }

  /** Construction 3 Gen from a 32-byte seed. Records no usage state. */
  static fromSeed(seed: Uint8Array): SecretKey {
    return new SecretKey(new Leaves(seed, SecretKey.HEIGHT));
  }

  /** Draw salts from `fill`, which must synchronously fill every byte with
   * fresh CSPRNG output or throw, and sign at the caller-reserved `leaf`.
   * Reserve and persist the leaf first: a failure still spends it. */
  sign(leaf: number, message: Uint8Array, fill: FillRandom): Uint8Array {
    if (!Number.isInteger(leaf) || leaf < 0 || leaf >= 2 ** SecretKey.HEIGHT) throw new SigningError('InvalidLeaf', 'leaf index is outside this instance');
    const digest = bytes(message, MESSAGE_LEN, 'message');
    return this.signWithSalt(leaf, digest, sampleSalt(this.#leaves.parameter, leaf, digest, fill));
  }

  /** A copy of the seed the key was derived from; wipe it after use. */
  get seed(): Uint8Array { return this.#leaves.seed; }

  /** The public parameter `P`. */
  get parameter(): Uint8Array { return this.#leaves.parameter; }

  /** `leaf ‖ P`. */
  verifyingKey(): VerifyingKey {
    return VerifyingKey.fromBytes(concat(this.#leaves.leaf(0), this.#leaves.parameter));
  }

  /** The signature at `leaf` with an accepted salt. Never sign a spent leaf
   * with another message or salt. */
  signWithSalt(leaf: number, message: Uint8Array, salt: Uint8Array): Uint8Array {
    return this.#leaves.sign(leaf, message, salt);
  }
}
