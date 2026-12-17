import { expect, spyOn, test } from 'bun:test';
import sampled from '../../../tests/sampled.json' with { type: 'json' };
import vectors from '../../../tests/vectors.json' with { type: 'json' };
import { spawn } from 'node:child_process';
import { once } from 'node:events';
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { runInNewContext } from 'node:vm';
import * as crypto from 'node:crypto';
import { type ErrorCode, CryptoError, MESSAGE_LEN, PARAMETER_LEN, PUBLIC_KEY_LEN, SIGNATURE_LEN, VerifyingKey } from '../src/index.js';
import { type SigningErrorCode, SigningError, SigningKey } from '../src/signer.js';
import { SecretKey } from '../src/hazmat.js';
import { node } from '../src/primitives.js';
import { keccak_256 } from '@noble/hashes/sha3.js';

function expectCode(action: () => unknown, code: ErrorCode | SigningErrorCode): void {
  let caught: unknown;
  try { action(); } catch (error) { caught = error; }
  const error = caught;
  expect(error instanceof CryptoError || error instanceof SigningError).toBe(true);
  expect((error as { code: ErrorCode | SigningErrorCode }).code).toBe(code);
}

const hex = (data: Uint8Array) => Array.from(data, (b) => b.toString(16).padStart(2, '0')).join('');
const fromHex = (text: string) => Uint8Array.from(text.match(/../g) ?? [], (b) => parseInt(b, 16));
const seed = (n: number) => new Uint8Array(32).fill(n);

test('the public root bundles and verifies without Node or Bun globals', async () => {
  const result = await Bun.build({
    entrypoints: [new URL('./browser-entry.ts', import.meta.url).pathname],
    target: 'browser',
  });
  expect(result.success).toBe(true);
  runInNewContext(await result.outputs[0]!.text(), { TextEncoder }, { timeout: 1000 });
});

test('using releases the lock on normal and exceptional exit', () => {
  const dir = mkdtempSync(join(tmpdir(), 'solana-winternitz-dispose-'));
  const path = join(dir, 'once.key');
  try {
    {
      using signer = SigningKey.create(path, seed(1), 0);
      expect(signer.remaining()).toBe(1);
      expectCode(() => SigningKey.open(path), 'Locked');
    }
    const failure = new Error('leave the scope');
    try {
      using signer = SigningKey.open(path);
      expect(signer.remaining()).toBe(1);
      throw failure;
    } catch (error) { expect(error).toBe(failure); }
    using signer = SigningKey.open(path);
    expect(signer.remaining()).toBe(1);
  } finally { rmSync(dir, { recursive: true, force: true }); }
});

test('randomness cannot mutate retries, reenter signing, or release the lock', () => {
  const dir = mkdtempSync(join(tmpdir(), 'solana-winternitz-rng-'));
  const path = join(dir, 'once.key');
  const message = new Uint8Array(MESSAGE_LEN).fill(7);
  const original = message.slice();
  const fill = spyOn(crypto, 'randomFillSync');
  try {
    using signer = SigningKey.create(path, seed(1), 0);
    const salt = acceptedSalt(signer.verifyingKey().toBytes().subarray(32), 0, message);
    let retained: Uint8Array | undefined;
    fill.mockImplementation(((out: Uint8Array) => {
      expectCode(() => signer.sign(new Uint8Array(MESSAGE_LEN)), 'Unusable');
      expectCode(() => signer.close(), 'Unusable');
      expectCode(() => SigningKey.open(path), 'Locked');
      message.fill(0);
      out.set(salt);
      retained = out;
      return out;
    }) as typeof crypto.randomFillSync);
    const signature = signer.sign(message);
    retained!.fill(0);
    fill.mockImplementation(() => { throw new Error('retry must not request entropy'); });
    expect(signer.sign(original)).toEqual(signature);
    signer.verifyingKey().verify(original, signature);
    signer.close();
    using reopened = SigningKey.open(path);
    expect(reopened.sign(original)).toEqual(signature);
  } finally { fill.mockRestore(); rmSync(dir, { recursive: true, force: true }); }
});

// The same verify-only known answers the Rust `verify_vectors` test checks.
test('the shared vector file has every case', () => {
  expect(vectors.cases.length).toBe(5);
});
test('the vectors\' key is derived from their seed as in Rust', () => {
  expect(hex(SecretKey.fromSeed(seed(7)).verifyingKey().toBytes())).toBe(vectors.public_key);
});
test.each(vectors.cases)('vector: $name', ({ message, signature, valid }) => {
  const key = VerifyingKey.fromBytes(fromHex(vectors.public_key));
  const sig = fromHex(signature);
  if (valid) expect(() => key.verify(fromHex(message), sig)).not.toThrow();
  else expectCode(() => key.verify(fromHex(message), sig), 'InvalidSignature');
});

// Deliberately non-random public inputs, matching the Rust fixture generator.
function acceptedSalt(parameter: Uint8Array, leaf: number, message: Uint8Array): Uint8Array {
  const input = new Uint8Array(82);
  input.set(parameter, 25);
  input[43] = 2;
  new DataView(input.buffer).setUint32(44, leaf, true);
  new DataView(input.buffer).setUint16(48, 388, true);
  input.set(message, 50);
  for (let counter = 0; ; counter++) {
    new DataView(input.buffer).setUint32(0, counter, true);
    const hash = keccak_256(input);
    let sum = 0;
    for (const b of hash.subarray(0, 18)) sum += (b & 15) + (b >> 4);
    if (sum === 388) return input.slice(0, 25);
  }
}

test('one-bit mutations at each fixture byte are rejected', () => {
  const record = readFileSync(new URL('../../../tests/winternitz.key', import.meta.url));
  const input = record.subarray(38, 70);
  const pk = SecretKey.fromSeed(record.subarray(1, 33)).verifyingKey();
  expect(hex(pk.toBytes())).toBe(sampled.public_key);
  const w = { signature: sampled.one_time_signature, message: hex(input), public_key: sampled.public_key };
  for (let i = 0; i < SIGNATURE_LEN; i++) {
    const bad = fromHex(w.signature);
    bad[i]! ^= 1;
    expectCode(() => (pk).verify(input, bad), 'InvalidSignature');
  }
  for (let i = 0; i < PUBLIC_KEY_LEN; i++) {
    const bad = fromHex(w.public_key);
    bad[i]! ^= 1;
    expectCode(() => (VerifyingKey.fromBytes(bad)).verify(input, fromHex(w.signature)), 'InvalidSignature');
  }
  for (let i = 0; i < MESSAGE_LEN; i++) {
    const bad = fromHex(w.message);
    bad[i]! ^= 1;
    expectCode(() => (pk).verify(bad, fromHex(w.signature)), 'InvalidSignature');
  }

});

test('the one-time signer signs one message', () => {
  const dir = mkdtempSync(join(tmpdir(), 'solana-winternitz-'));
  const path = join(dir, 'once.key');
  const m = (n: number) => new Uint8Array(MESSAGE_LEN).fill(n);
  try {
    const signer = SigningKey.create(path, seed(1), 0);
    expect(signer.remaining()).toBe(1);
    expectCode(() => SigningKey.create(path, seed(1), 0), 'Locked');
    const sig = signer.sign(m(5));
    signer.verifyingKey().verify(m(5), sig);
    expect(signer.sign(m(5))).toEqual(sig);
    expectCode(() => signer.sign(m(6)), 'Exhausted');
    expect(signer.remaining()).toBe(0);
    signer.close();
    expectCode(() => signer.sign(m(5)), 'Unusable');
    expectCode(() => SigningKey.create(path, seed(1), 0), 'Exists');
    expectCode(() => SigningKey.open(join(dir, 'none.key')), 'Missing');
    const again = SigningKey.open(path);
    expect(again.sign(m(5))).toEqual(sig);
    expectCode(() => again.sign(m(6)), 'Exhausted');
    again.close();
    // A truncated record and a self-contradicting one are refused.
    const record = readFileSync(path);
    writeFileSync(path, record.subarray(0, record.length - 1));
    expectCode(() => SigningKey.open(path), 'Corrupt');
    const contradiction = Buffer.from(record);
    contradiction.writeUInt32BE(0, 33);
    writeFileSync(path, contradiction);
    expectCode(() => SigningKey.open(path), 'Corrupt');
    // Restoring a seed past its only leaf is refused.
    expectCode(() => SigningKey.create(join(dir, 'past.key'), seed(1), 2), 'InvalidLeaf');
  } finally { rmSync(dir, { recursive: true, force: true }); }
});

test('leaves and Merkle nodes cannot share a hash domain', () => {
  const p = new Uint8Array(PARAMETER_LEN);
  const child = new Uint8Array(32);
  expect(() => node(p, 0, 0, child, child)).toThrow(RangeError);
  const input = new Uint8Array([...p, 1, 3, 0, 0, 0, 5, ...child.fill(1), ...new Uint8Array(32).fill(2)]);
  expect(node(p, 3, 5, new Uint8Array(32).fill(1), new Uint8Array(32).fill(2))).toEqual(keccak_256(input));
});

test('the lock dies with its holder', async () => {
  const dir = mkdtempSync(join(tmpdir(), 'solana-winternitz-'));
  const path = join(dir, 'once.key');
  SigningKey.create(path, seed(1), 0).close();
  const source = new URL('../src/signer.ts', import.meta.url).pathname;
  const holder = spawn(process.execPath, [
    '-e',
    `const { SigningKey } = await import(${JSON.stringify(source)}); SigningKey.open(${JSON.stringify(path)}); console.log('HOLDING'); await new Promise(() => {});`,
  ]);
  await new Promise<void>((resolve, reject) => {
    holder.stdout.on('data', (chunk: Buffer) => chunk.toString().includes('HOLDING') && resolve());
    holder.on('exit', (code) => reject(new Error(`holder exited with ${code}`)));
  });
  expectCode(() => SigningKey.open(path), 'Locked');
  holder.kill('SIGKILL');
  await once(holder, 'exit');
  SigningKey.open(path).close();
  rmSync(dir, { recursive: true });
}, 30_000);

test('the key file written by the Rust crate opens here', () => {
  const dir = mkdtempSync(join(tmpdir(), 'solana-winternitz-'));
  const path = join(dir, 'once.key');
  writeFileSync(path, readFileSync(new URL('../../../tests/winternitz.key', import.meta.url)));
  const record = readFileSync(path);
  const once = SigningKey.open(path);
  expect(once.remaining()).toBe(0);
  expect(hex(once.sign(record.subarray(38, 70)))).toBe(sampled.one_time_signature);
  expect(readFileSync(path)).toEqual(record);
  once.close();
  rmSync(dir, { recursive: true });
});

test('inputs are range-checked', () => {
  const m = new Uint8Array(MESSAGE_LEN);
  const salt = new Uint8Array(25);
  const key = SecretKey.fromSeed(new Uint8Array(32));
  expectCode(() => key.signWithSalt(0, new Uint8Array(31), salt), 'InvalidLength');
  expectCode(() => key.signWithSalt(1, m, salt), 'InvalidEncoding');
  expectCode(() => key.signWithSalt(0, m, new Uint8Array(20)), 'InvalidLength');
  expectCode(() => (VerifyingKey.fromBytes(new Uint8Array(50))).verify(new Uint8Array(33), new Uint8Array(1177)), 'InvalidLength');
  expectCode(() => SecretKey.fromSeed(new Uint8Array(31)), 'InvalidLength');
  expectCode(() => SecretKey.fromSeed(new Uint8Array(33)), 'InvalidLength');
  expectCode(() => (VerifyingKey.fromBytes(new Uint8Array(50))).verify(m, new Uint8Array(1176)), 'InvalidLength');
  expectCode(() => VerifyingKey.fromBytes(new Uint8Array(40)), 'InvalidLength');
});

test('encoded values own their bytes and failures have stable codes', () => {
  const bytes = new Uint8Array(VerifyingKey.BYTE_LEN).fill(7);
  const key = VerifyingKey.fromBytes(bytes);
  bytes.fill(0); key.toBytes().fill(0);
  expect(key.toBytes()).toEqual(new Uint8Array(50).fill(7));
  const signature = new Uint8Array(SIGNATURE_LEN).fill(9);
  try { key.verify(new Uint8Array(31), signature); throw new Error('accepted'); }
  catch (error) { expect(error).toBeInstanceOf(CryptoError); expect((error as CryptoError).code).toBe('InvalidLength'); }
  try { key.verify(new Uint8Array(32), signature); throw new Error('accepted'); }
  catch (error) { expect(error).toBeInstanceOf(CryptoError); expect((error as CryptoError).code).toBe('InvalidSignature'); }
  const dir = mkdtempSync(join(tmpdir(), 'solana-winternitz-'));
  try {
    try { SigningKey.open(join(dir, 'missing')); throw new Error('accepted'); }
    catch (error) { expect(error).toBeInstanceOf(SigningError); expect((error as SigningError).code).toBe('Missing'); }
  } finally { rmSync(dir, { recursive: true }); }
});
