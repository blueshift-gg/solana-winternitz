import { closeSync, fsyncSync, openSync, readFileSync, renameSync, writeFileSync } from 'node:fs';
import { randomFillSync } from 'node:crypto';
import { dirname } from 'node:path';
import { bytes, equal, encode, MESSAGE_LEN, SALT_LENGTH, SEED_LEN, sampleSalt } from './core.js';
import { SigningError, signingError } from './error.js';

function fillRandom(bytes: Uint8Array): Uint8Array {
  try { return randomFillSync(bytes); }
  catch (error) { throw signingError(error, 'Random'); }
}

/** Raw operations without a one-use rule; sign through a key file. */
export interface OneTime<V> {
  verifyingKey(): V;
  /** The public parameter `P`. */
  readonly parameter: Uint8Array;
  /** A copy of the seed. */
  readonly seed: Uint8Array;
  /** Never sign a spent leaf with another message or salt. */
  signWithSalt(leaf: number, message: Uint8Array, salt: Uint8Array): Uint8Array;
}

/** A raw key class: this package's `SecretKey` or `@blueshift-gg/solana-xmss`'s. */
export interface KeyType<V> {
  /** `2^HEIGHT` leaves. */
  readonly HEIGHT: number;
  fromSeed(seed: Uint8Array): OneTime<V>;
}

// v4: version || seed || next leaf BE || message flag || message || accepted salt.
const VERSION = 4;
const SEED = 1;
const NEXT_LEAF = SEED + SEED_LEN;
const HAS_MESSAGE = NEXT_LEAF + 4;
const MESSAGE = HAS_MESSAGE + 1;
const SALT = MESSAGE + MESSAGE_LEN;
const LEN = SALT + SALT_LENGTH;

/** Makes Definition 8 signing state durable in an exclusively locked key file:
 * the seed and the next unused leaf. Requires Bun on macOS or Linux with glibc. */
export class KeyFile<V> {
  readonly #key: OneTime<V>;
  readonly #leaves: number;
  readonly #path: string;
  readonly #lock: number;
  #nextLeaf: number;
  #lastMessage: Uint8Array | undefined;
  #lastSalt: Uint8Array;
  #closed = false;
  #sampling = false;

  private constructor(key: OneTime<V>, leaves: number, path: string, lock: number, nextLeaf: number, lastSalt: Uint8Array, lastMessage?: Uint8Array) {
    this.#key = key;
    this.#leaves = leaves;
    this.#path = path;
    this.#lock = lock;
    this.#nextLeaf = nextLeaf;
    this.#lastMessage = lastMessage;
    this.#lastSalt = lastSalt;
  }

  /** Write a new key file for the key derived from `seed`, starting at
   * `nextLeaf`: 0 for a fresh seed. A seed restored after its file was lost
   * must start after the last leaf the chain accepted, or past every leaf it
   * may have signed. Refuses an existing file. */
  static create<V>(type: KeyType<V>, path: string, seed: Uint8Array, nextLeaf: number): KeyFile<V> {
    const leaves = 2 ** type.HEIGHT;
    if (!Number.isInteger(nextLeaf) || nextLeaf < 0 || nextLeaf > leaves) throw new SigningError('InvalidLeaf', 'leaf index is outside this instance');
    bytes(seed, SEED_LEN, 'seed').fill(0); // Refuse a bad seed before creating the file.
    const lock = acquire(path);
    try {
      let fd: number;
      try { fd = openSync(path, 'wx', 0o600); }
      catch (error) {
        if ((error as NodeJS.ErrnoException).code === 'EEXIST') throw new SigningError('Exists', 'a key file already exists at this path: open it instead');
        throw error;
      }
      let signer: KeyFile<V>;
      try {
        signer = new KeyFile(type.fromSeed(seed), leaves, path, lock, nextLeaf, new Uint8Array(SALT_LENGTH));
        signer.#writeRecord(fd);
        fsyncSync(fd);
      } finally { closeSync(fd); }
      syncDir(path);
      return signer;
    } catch (error) { release(lock); throw signingError(error); }
  }

  /** Open a v4 key file and hold its permanent sidecar lock. */
  static open<V>(type: KeyType<V>, path: string): KeyFile<V> {
    const leaves = 2 ** type.HEIGHT;
    const lock = acquire(path);
    try {
      let record: Buffer;
      try { record = readFileSync(path); }
      catch (error) {
        if ((error as NodeJS.ErrnoException).code === 'ENOENT') throw new SigningError('Missing', 'no key file at this path: usage state is required');
        throw error;
      }
      try {
        const corrupt = new SigningError('Corrupt', 'the key file is not a record of this instance');
        if (record.length !== LEN || record[0] !== VERSION) throw corrupt;
        const key = type.fromSeed(record.subarray(SEED, NEXT_LEAF));
        const nextLeaf = record.readUInt32BE(NEXT_LEAF);
        if (nextLeaf > leaves) throw corrupt;
        const message = Uint8Array.from(record.subarray(MESSAGE, SALT));
        const salt = Uint8Array.from(record.subarray(SALT));
        let lastMessage: Uint8Array | undefined;
        // No retry record: the rest of the record is zero.
        if (record[HAS_MESSAGE] === 0 && record.subarray(MESSAGE).every((b) => b === 0)) lastMessage = undefined;
        // A retry record names an accepted salt at the last spent leaf.
        else if (record[HAS_MESSAGE] === 1 && nextLeaf >= 1 && encode(salt, key.parameter, nextLeaf - 1, message)) lastMessage = message;
        else throw corrupt;
        return new KeyFile(key, leaves, path, lock, nextLeaf, salt, lastMessage);
      } finally { record.fill(0); }
    } catch (error) { release(lock); throw signingError(error); }
  }

  verifyingKey(): V { return this.#key.verifyingKey(); }
  nextLeaf(): number { return this.#nextLeaf; }
  remaining(): number { return this.#leaves - this.#nextLeaf; }

  /** Sample salts from OS randomness and persist the attempt before signing.
   * Retrying the recorded message uses its salt. A new attempt replaces the
   * record; salt exhaustion or randomness failure spends the leaf and clears it. */
  sign(message: Uint8Array): Uint8Array {
    if (this.#closed) throw new SigningError('Unusable', 'the signer is closed');
    if (this.#sampling) throw new SigningError('Unusable', 'a signing attempt is already in progress');
    const bytesOfMessage = bytes(message, MESSAGE_LEN, 'message');
    if (this.#lastMessage && equal(bytesOfMessage, this.#lastMessage)) return this.#key.signWithSalt(this.#nextLeaf - 1, bytesOfMessage, this.#lastSalt);
    if (this.#nextLeaf >= this.#leaves) throw new SigningError('Exhausted', 'leaves exhausted');
    const leaf = this.#nextLeaf;
    let salt: Uint8Array | undefined;
    let failure: unknown;
    this.#sampling = true;
    try { salt = sampleSalt(this.#key.parameter, leaf, bytesOfMessage, fillRandom); }
    catch (error) { failure = signingError(error, 'Random'); }
    finally { this.#sampling = false; }
    // Definition 8 permits one attempt per leaf, including failure.
    this.#nextLeaf = leaf + 1;
    this.#lastMessage = salt ? bytesOfMessage : undefined;
    this.#lastSalt = salt ?? new Uint8Array(SALT_LENGTH);
    try { this.#write(); }
    catch (error) { this.close(); throw signingError(error); }
    if (!salt) throw failure;
    return this.#key.signWithSalt(leaf, bytesOfMessage, salt);
  }

  /** Release the exclusive key-file lock at the end of a `using` scope. */
  [Symbol.dispose](): void { this.close(); }

  close(): void {
    if (this.#sampling) throw new SigningError('Unusable', 'cannot release the lock during a signing attempt');
    if (this.#closed) return;
    this.#closed = true;
    release(this.#lock);
  }

  #writeRecord(fd: number): void {
    const record = Buffer.alloc(LEN);
    record[0] = VERSION;
    const seed = this.#key.seed;
    record.set(seed, SEED);
    seed.fill(0);
    record.writeUInt32BE(this.#nextLeaf, NEXT_LEAF);
    if (this.#lastMessage) {
      record[HAS_MESSAGE] = 1;
      record.set(this.#lastMessage, MESSAGE);
      record.set(this.#lastSalt, SALT);
    }
    try { writeFileSync(fd, record); }
    finally { record.fill(0); }
  }

  #write(): void {
    const tmp = `${this.#path}.tmp`;
    const fd = openSync(tmp, 'w', 0o600);
    try { this.#writeRecord(fd); fsyncSync(fd); }
    finally { closeSync(fd); }
    renameSync(tmp, this.#path);
    syncDir(this.#path);
  }
}

/**
 * Lock a permanent sidecar so replacing the record preserves mutual exclusion.
 * Never unlink it: a new inode would permit a second holder. Uses the same Unix flock as Rust.
 */
function acquire(path: string): number {
  let fd: number;
  try { fd = openSync(`${path}.lock`, 'a', 0o600); }
  catch (error) { throw signingError(error); }
  try {
    if (!flock(fd)) throw new SigningError('Locked', `the key file is held by another signer (${path}.lock)`);
    return fd;
  } catch (error) { closeSync(fd); throw signingError(error); }
}

function release(fd: number): void {
  closeSync(fd);
}

const LOCK_EX = 2;
const LOCK_NB = 4;
let libc: { symbols: { flock: (fd: number, operation: number) => number } } | undefined;

function flock(fd: number): boolean {
  if (typeof Bun === 'undefined' || process.platform === 'win32') {
    throw new Error('a key file needs Bun on a unix host: the key-file lock is flock(2) through bun:ffi');
  }
  if (!libc) {
    const { dlopen, FFIType } = require('bun:ffi') as typeof import('bun:ffi');
    libc = dlopen(process.platform === 'darwin' ? '/usr/lib/libSystem.B.dylib' : 'libc.so.6', {
      flock: { args: [FFIType.i32, FFIType.i32], returns: FFIType.i32 },
    });
  }
  return libc.symbols.flock(fd, LOCK_EX | LOCK_NB) === 0;
}

/** Sync the directory entry after creating or replacing the record. */
function syncDir(path: string): void {
  if (process.platform === 'win32') return;
  const fd = openSync(dirname(path) || '.', 'r');
  try { fsyncSync(fd); } finally { closeSync(fd); }
}
