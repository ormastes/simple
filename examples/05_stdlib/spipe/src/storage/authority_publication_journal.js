import { randomBytes } from "node:crypto";
import {
  closeSync,
  fsyncSync,
  linkSync,
  lstatSync,
  openSync,
  readdirSync,
  readFileSync,
  renameSync,
  unlinkSync,
  writeFileSync
} from "node:fs";
import { dirname, join } from "node:path";

import { canonicalJson, contentHash, freezeDeep, sha256Hex } from "./canonical.js";
import { canonicalRoot, safeNamespace } from "../workspace/paths.js";
import { fsyncDirectory, mkdirDurable } from "./directory_fsync.js";
import { isWorkspaceRegistryV1 } from "../workspace/registry.js";
import { isImmutableSnapshotStoreV1 } from "./snapshot_store.js";
import { unsealP2AuthorityBridgeV1 } from "../core/knowledge_compiler_commit_publisher.js";

const PUBLICATION_SCHEMA = "spipe-authority-publication-v1";
const INVENTORY_SCHEMA = "spipe-target-inventory-v1";
const AUTHORITY_SCHEMA = "spipe-authority-manifest-v1";
const LOCK_RECEIPT_SCHEMA = "spipe-authority-lock-receipt-v1";
const WRITER_LOCK_SCHEMA = "spipe-authority-writer-lock-v1";
const RETIRE_CLAIM_SCHEMA = "spipe-authority-retire-claim-v1";
const GENERATION_SCHEMA = "spipe-lock-generation-v1";

const PUBLICATION_FIELDS = Object.freeze([
  "authority_manifest_digest",
  "authority_snapshot_uid",
  "base_snapshot_uid",
  "commit_id",
  "expected_base_snapshot_uid_or_null",
  "expected_publication_uid_or_null",
  "inventory_manifest_digest",
  "publication_uid",
  "registry_revision_id",
  "replay_envelope_digest",
  "replay_scope_digest",
  "revision_id",
  "schema",
  "schema_version",
  "worktree_uid"
]);

const INVENTORY_FIELDS = Object.freeze([
  "aggregate",
  "base_snapshot_uid",
  "projects",
  "registry_revision_id",
  "schema"
]);

const AUTHORITY_FIELDS = Object.freeze([
  "authority_snapshot_uid",
  "base_snapshot_uid",
  "inventory_manifest_digest",
  "registry_revision_id",
  "schema"
]);

const RECEIPT_FIELDS = Object.freeze([
  "expected_current_digest_or_null",
  "expected_current_uid_or_null",
  "expected_publication_uid_or_null",
  "generation",
  "nonce",
  "pid",
  "schema",
  "target_publication_uid",
  "worktree_uid"
]);

const WRITER_LOCK_FIELDS = Object.freeze([
  "expected_current_digest_or_null",
  "expected_current_uid_or_null",
  "generation",
  "nonce",
  "pid",
  "receipt_digest",
  "schema",
  "target_publication_uid"
]);

const RETIRE_CLAIM_FIELDS = Object.freeze([
  "claim_nonce",
  "claimant_pid",
  "expected_current_uid_or_null",
  "lock_dev",
  "lock_generation",
  "lock_ino",
  "lock_nonce",
  "lock_pid",
  "receipt_digest",
  "schema",
  "target_publication_uid"
]);

const READER_CONTEXT_FIELDS = Object.freeze([
  "registry",
  "snapshotStore",
  "worktreeUid"
]);

function required(value, name) {
  if (typeof value !== "string" || value.length === 0) {
    throw new TypeError(`${name} must be a non-empty string`);
  }
  return value.normalize("NFC");
}

function nullableText(value, name) {
  return value === null ? null : required(value, name);
}

function digest(value, name) {
  const text = required(value, name);
  if (!/^sha256:[0-9a-f]{64}$/.test(text)) {
    throw new TypeError(`${name} must be sha256-prefixed`);
  }
  return text;
}

function nullableDigest(value, name) {
  return value === null ? null : digest(value, name);
}

function positiveInt(value, name) {
  if (!Number.isSafeInteger(value) || value <= 0) {
    throw new TypeError(`${name} must be a positive safe integer`);
  }
  return value;
}

function hexNonce(value, name) {
  const text = required(value, name);
  if (!/^[0-9a-f]{32}$/.test(text)) {
    throw new TypeError(`${name} must be a 32-char lowercase hex nonce`);
  }
  return text;
}

function processIsAlive(pid) {
  if (!Number.isSafeInteger(pid) || pid <= 0) return false;
  try {
    process.kill(pid, 0);
    return true;
  } catch (error) {
    return error?.code === "EPERM";
  }
}

function sleepMs(ms) {
  Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, ms);
}

function closedObject(value, fields, label) {
  if (!value || typeof value !== "object" || Array.isArray(value)) {
    throw new TypeError(`${label} must be an object`);
  }
  const keys = Reflect.ownKeys(value);
  if (keys.some((key) => typeof key !== "string" || !Object.prototype.propertyIsEnumerable.call(value, key))) {
    throw new TypeError(`${label} cannot contain symbols or non-enumerable fields`);
  }
  if (keys.sort().join("\0") !== [...fields].sort().join("\0")) {
    throw new TypeError(`${label} has a closed schema`);
  }
  const copy = Object.create(null);
  for (const key of fields) {
    const descriptor = Object.getOwnPropertyDescriptor(value, key);
    if (!descriptor || !Object.hasOwn(descriptor, "value") || descriptor.get !== undefined || descriptor.set !== undefined) {
      throw new TypeError(`${label} fields must be enumerable data properties`);
    }
    copy[key] = descriptor.value;
  }
  return copy;
}

function canonicalRecord(value) {
  const raw = closedObject(value, PUBLICATION_FIELDS, "AuthorityPublicationRecordV1");
  if (raw.schema !== PUBLICATION_SCHEMA) {
    throw new TypeError("AuthorityPublicationRecordV1 schema is invalid");
  }
  if (raw.schema_version !== 1) {
    throw new TypeError("AuthorityPublicationRecordV1 schema_version is invalid");
  }
  const record = {
    schema: PUBLICATION_SCHEMA,
    schema_version: 1,
    publication_uid: required(raw.publication_uid, "publication_uid"),
    commit_id: required(raw.commit_id, "commit_id"),
    worktree_uid: required(raw.worktree_uid, "worktree_uid"),
    revision_id: required(raw.revision_id, "revision_id"),
    registry_revision_id: digest(raw.registry_revision_id, "registry_revision_id"),
    base_snapshot_uid: required(raw.base_snapshot_uid, "base_snapshot_uid"),
    authority_snapshot_uid: required(raw.authority_snapshot_uid, "authority_snapshot_uid"),
    authority_manifest_digest: digest(raw.authority_manifest_digest, "authority_manifest_digest"),
    inventory_manifest_digest: digest(raw.inventory_manifest_digest, "inventory_manifest_digest"),
    replay_scope_digest: digest(raw.replay_scope_digest, "replay_scope_digest"),
    replay_envelope_digest: digest(raw.replay_envelope_digest, "replay_envelope_digest"),
    expected_publication_uid_or_null: nullableText(raw.expected_publication_uid_or_null, "expected_publication_uid_or_null"),
    expected_base_snapshot_uid_or_null: nullableText(raw.expected_base_snapshot_uid_or_null, "expected_base_snapshot_uid_or_null")
  };
  if ((record.expected_base_snapshot_uid_or_null === null) !== (record.expected_publication_uid_or_null === null)) {
    throw new TypeError("AuthorityPublicationRecordV1 expected IDs mismatch");
  }
  const expectedScope = `sha256:${sha256Hex(canonicalJson({ schema_version: 1, commit_id: record.commit_id }))}`;
  if (record.replay_scope_digest !== expectedScope) {
    throw new TypeError("AuthorityPublicationRecordV1 replay_scope_digest mismatch");
  }
  const expectedUid = `app1-${sha256Hex(canonicalJson({ ...record, publication_uid: "pending" })).slice(0, 32)}`;
  if (record.publication_uid !== expectedUid) {
    throw new TypeError("AuthorityPublicationRecordV1 publication_uid mismatch");
  }
  return freezeDeep(record);
}

function journalLayout(cacheRoot, worktreeUid) {
  const normalizedCacheRoot = canonicalRoot(String(cacheRoot ?? ""));
  const normalizedWorktree = safeNamespace(required(worktreeUid, "worktreeUid"), "worktreeUid");
  const root = join(normalizedCacheRoot, "worktrees", normalizedWorktree, "authority-publications");
  const locksDir = join(root, "locks");
  return freezeDeep({
    cacheRoot: normalizedCacheRoot,
    worktreeUid: normalizedWorktree,
    root,
    recordsRoot: join(root, "records"),
    objectsRoot: join(root, "objects"),
    currentPath: join(root, "current.sdn"),
    locksDir,
    writerLockPath: join(locksDir, "writer.lock"),
    generationPath: join(locksDir, "generation.sdn"),
    receiptsDir: join(locksDir, "receipts"),
    claimsDir: join(locksDir, "claims"),
    activeRetiringPath: join(locksDir, "claims", "active.retiring"),
    quarantineDir: join(locksDir, "quarantine")
  });
}

function ensureLayout(layout) {
  mkdirDurable(layout.recordsRoot);
  mkdirDurable(layout.objectsRoot);
  mkdirDurable(layout.receiptsDir);
  mkdirDurable(layout.claimsDir);
  mkdirDurable(layout.quarantineDir);
}

function writeDurable(path, bytes) {
  mkdirDurable(dirname(path));
  const temporary = `${path}.tmp-${process.pid}-${randomBytes(12).toString("hex")}`;
  let fd = -1;
  try {
    fd = openSync(temporary, "wx", 0o600);
    writeFileSync(fd, bytes);
    fsyncSync(fd);
    closeSync(fd);
    fd = -1;
    renameSync(temporary, path);
  } catch (error) {
    if (fd !== -1) {
      try { closeSync(fd); } catch { /* original error wins */ }
    }
    try { unlinkSync(temporary); } catch { /* temp may already be removed */ }
    throw error;
  }
  fsyncDirectory(dirname(path));
}

function writeExclusiveDurable(path, bytes) {
  mkdirDurable(dirname(path));
  let fd = -1;
  try {
    fd = openSync(path, "wx", 0o600);
    writeFileSync(fd, bytes);
    fsyncSync(fd);
    closeSync(fd);
    fd = -1;
  } catch (error) {
    if (fd !== -1) {
      try { closeSync(fd); } catch { /* original error wins */ }
    }
    throw error;
  }
  fsyncDirectory(dirname(path));
}

function readNoSymlinkFile(path, label) {
  let stat;
  try {
    stat = lstatSync(path, { bigint: true });
  } catch (error) {
    if (error?.code === "ENOENT") return null;
    throw error;
  }
  if (stat.isSymbolicLink() || !stat.isFile()) {
    throw new Error(`SPK803 ${label} is not a regular file`);
  }
  let bytes;
  try {
    bytes = readFileSync(path);
  } catch (error) {
    if (error?.code === "ENOENT") return null;
    throw error;
  }
  return { bytes, stat };
}

function readCanonicalJsonFile(path, label, { allowTrailingNewline = true } = {}) {
  const file = readNoSymlinkFile(path, label);
  if (!file) return null;
  const raw = file.bytes.toString("utf8");
  let value;
  try {
    value = JSON.parse(raw);
  } catch {
    throw new Error(`SPK803 ${label} is unreadable JSON`);
  }
  const expected = allowTrailingNewline ? `${canonicalJson(value)}\n` : canonicalJson(value);
  if (raw !== expected && raw !== canonicalJson(value)) {
    throw new Error(`SPK803 ${label} is not canonical bytes`);
  }
  return {
    value,
    raw,
    bytes: file.bytes,
    stat: file.stat,
    digest: contentHash(file.bytes)
  };
}

function parseReceipt(value) {
  const raw = closedObject(value, RECEIPT_FIELDS, "owner receipt");
  if (raw.schema !== LOCK_RECEIPT_SCHEMA) throw new Error("SPK902 owner receipt schema is invalid");
  return freezeDeep({
    schema: LOCK_RECEIPT_SCHEMA,
    nonce: hexNonce(raw.nonce, "receipt.nonce"),
    pid: positiveInt(raw.pid, "receipt.pid"),
    generation: positiveInt(raw.generation, "receipt.generation"),
    worktree_uid: required(raw.worktree_uid, "receipt.worktree_uid"),
    expected_publication_uid_or_null: nullableText(raw.expected_publication_uid_or_null, "receipt.expected_publication_uid_or_null"),
    expected_current_uid_or_null: nullableText(raw.expected_current_uid_or_null, "receipt.expected_current_uid_or_null"),
    expected_current_digest_or_null: nullableDigest(raw.expected_current_digest_or_null, "receipt.expected_current_digest_or_null"),
    target_publication_uid: required(raw.target_publication_uid, "receipt.target_publication_uid")
  });
}

function parseWriterLock(value) {
  const raw = closedObject(value, WRITER_LOCK_FIELDS, "writer lock");
  if (raw.schema !== WRITER_LOCK_SCHEMA) throw new Error("SPK902 writer lock schema is invalid");
  return freezeDeep({
    schema: WRITER_LOCK_SCHEMA,
    nonce: hexNonce(raw.nonce, "lock.nonce"),
    pid: positiveInt(raw.pid, "lock.pid"),
    generation: positiveInt(raw.generation, "lock.generation"),
    receipt_digest: digest(raw.receipt_digest, "lock.receipt_digest"),
    expected_current_uid_or_null: nullableText(raw.expected_current_uid_or_null, "lock.expected_current_uid_or_null"),
    expected_current_digest_or_null: nullableDigest(raw.expected_current_digest_or_null, "lock.expected_current_digest_or_null"),
    target_publication_uid: required(raw.target_publication_uid, "lock.target_publication_uid")
  });
}

function parseRetireClaim(value) {
  const raw = closedObject(value, RETIRE_CLAIM_FIELDS, "retire claim");
  if (raw.schema !== RETIRE_CLAIM_SCHEMA) throw new Error("SPK902 retire claim schema is invalid");
  const lockDev = required(String(raw.lock_dev ?? ""), "claim.lock_dev");
  const lockIno = required(String(raw.lock_ino ?? ""), "claim.lock_ino");
  if (!/^[0-9]+$/.test(lockDev)) throw new Error("SPK902 retire claim lock_dev invalid");
  if (!/^[0-9]+$/.test(lockIno)) throw new Error("SPK902 retire claim lock_ino invalid");
  return freezeDeep({
    schema: RETIRE_CLAIM_SCHEMA,
    claim_nonce: hexNonce(raw.claim_nonce, "claim.claim_nonce"),
    claimant_pid: positiveInt(raw.claimant_pid, "claim.claimant_pid"),
    lock_nonce: hexNonce(raw.lock_nonce, "claim.lock_nonce"),
    lock_pid: positiveInt(raw.lock_pid, "claim.lock_pid"),
    lock_generation: positiveInt(raw.lock_generation, "claim.lock_generation"),
    lock_dev: lockDev,
    lock_ino: lockIno,
    receipt_digest: digest(raw.receipt_digest, "claim.receipt_digest"),
    expected_current_uid_or_null: nullableText(raw.expected_current_uid_or_null, "claim.expected_current_uid_or_null"),
    target_publication_uid: required(raw.target_publication_uid, "claim.target_publication_uid")
  });
}

function observeClaim(path) {
  const parsed = readCanonicalJsonFile(path, "retire claim", { allowTrailingNewline: true });
  if (!parsed) return null;
  const claim = parseRetireClaim(parsed.value);
  return freezeDeep({
    value: claim,
    claim_digest: parsed.digest,
    dev: String(parsed.stat.dev),
    ino: String(parsed.stat.ino)
  });
}

function observeLockAndReceipt(layout) {
  for (let retry = 0; retry < 8; retry += 1) {
    const lockFile = readCanonicalJsonFile(layout.writerLockPath, "writer lock", { allowTrailingNewline: true });
    if (!lockFile) return null;
    const lock = parseWriterLock(lockFile.value);
    const receiptPath = join(layout.receiptsDir, `${lock.nonce}.receipt.sdn`);
    const receiptFile = readCanonicalJsonFile(receiptPath, "owner receipt", { allowTrailingNewline: true });
    if (!receiptFile) {
      // Owner or a reclaimer may have released or replaced writer.lock between reads.
      const recheck = readCanonicalJsonFile(layout.writerLockPath, "writer lock", { allowTrailingNewline: true });
      if (!recheck) return null;
      const recheckLock = parseWriterLock(recheck.value);
      if (
        String(recheck.stat.dev) !== String(lockFile.stat.dev) ||
        String(recheck.stat.ino) !== String(lockFile.stat.ino) ||
        recheckLock.nonce !== lock.nonce
      ) {
        continue;
      }
      throw new Error("SPK902 writer lock is missing its durable owner receipt");
    }
    const receipt = parseReceipt(receiptFile.value);
    if (
      receiptFile.digest !== lock.receipt_digest ||
      receipt.nonce !== lock.nonce ||
      receipt.pid !== lock.pid ||
      receipt.generation !== lock.generation ||
      receipt.worktree_uid !== layout.worktreeUid ||
      receipt.expected_current_uid_or_null !== lock.expected_current_uid_or_null ||
      receipt.expected_current_digest_or_null !== lock.expected_current_digest_or_null ||
      receipt.target_publication_uid !== lock.target_publication_uid
    ) {
      throw new Error("SPK902 writer lock does not match its owner receipt");
    }
    return freezeDeep({
      lock,
      lockDev: String(lockFile.stat.dev),
      lockIno: String(lockFile.stat.ino),
      lockDigest: lockFile.digest,
      receipt,
      receiptPath,
      receiptDigest: receiptFile.digest
    });
  }
  throw new Error("SPK902 writer lock rotated continuously during observation");
}

function sameLockIdentity(a, b) {
  return Boolean(
    a && b &&
    a.lockDev === b.lockDev &&
    a.lockIno === b.lockIno &&
    a.lock.nonce === b.lock.nonce &&
    a.lock.pid === b.lock.pid &&
    a.lock.generation === b.lock.generation &&
    a.receiptDigest === b.receiptDigest
  );
}

function sameClaimIdentity(a, b) {
  return Boolean(
    a && b &&
    a.dev === b.dev &&
    a.ino === b.ino &&
    a.claim_digest === b.claim_digest &&
    a.value.claim_nonce === b.value.claim_nonce &&
    a.value.lock_nonce === b.value.lock_nonce &&
    a.value.lock_generation === b.value.lock_generation &&
    a.value.receipt_digest === b.value.receipt_digest
  );
}

function readGeneration(layout) {
  const file = readCanonicalJsonFile(layout.generationPath, "lock generation", { allowTrailingNewline: true });
  if (!file) return 0;
  const obj = closedObject(file.value, ["generation", "schema"], "lock generation");
  if (obj.schema !== GENERATION_SCHEMA) throw new Error("SPK902 lock generation schema invalid");
  return positiveInt(obj.generation, "lock generation");
}

function advanceGeneration(layout, minGen) {
  const current = readGeneration(layout);
  if (minGen > current) {
    const bytes = Buffer.from(`${canonicalJson({ schema: GENERATION_SCHEMA, generation: minGen })}\n`, "utf8");
    writeDurable(layout.generationPath, bytes);
  }
}

function donePathFor(layout, lockNonce, lockGeneration) {
  return join(layout.claimsDir, `${safeNamespace(lockNonce, "lock nonce")}.${lockGeneration}.done`);
}

function hasValidDoneFor(layout, lockNonce, lockGeneration, receiptDigest) {
  const path = donePathFor(layout, lockNonce, lockGeneration);
  const done = observeClaim(path);
  return Boolean(
    done &&
    done.value.lock_nonce === lockNonce &&
    done.value.lock_generation === lockGeneration &&
    done.value.receipt_digest === receiptDigest
  );
}

function safeUnlinkDeadReceipt(layout, lockNonce, expectedReceiptDigest) {
  const activeLock = observeLockAndReceipt(layout);
  if (activeLock && activeLock.lock.nonce === lockNonce) return;
  const receiptPath = join(layout.receiptsDir, `${safeNamespace(lockNonce, "lock nonce")}.receipt.sdn`);
  const receiptFile = readCanonicalJsonFile(receiptPath, "owner receipt", { allowTrailingNewline: true });
  if (!receiptFile || receiptFile.digest !== expectedReceiptDigest) return;
  try {
    unlinkSync(receiptPath);
    fsyncDirectory(layout.receiptsDir);
  } catch (error) {
    if (error?.code !== "ENOENT") throw error;
  }
}

/**
 * ABA-safe orphan claim cleanup:
 * Revalidates exact observed claim identity immediately before atomic
 * quarantine rename, revalidates inside cleaner-private quarantine before
 * unlink, and treats ENOENT / identity mismatch / recreated path as lost race.
 */
function quarantineOrphanClaim(layout, observed) {
  const recheck = observeClaim(layout.activeRetiringPath);
  if (!recheck || !sameClaimIdentity(observed, recheck)) {
    return "retry";
  }
  const quarantinePath = join(
    layout.quarantineDir,
    `q-${process.pid}-${randomBytes(8).toString("hex")}-${observed.value.claim_nonce}-${observed.value.lock_generation}.quarantine`
  );
  try {
    renameSync(layout.activeRetiringPath, quarantinePath);
  } catch (error) {
    if (error?.code === "ENOENT") return "retry";
    throw error;
  }
  fsyncDirectory(layout.claimsDir);
  fsyncDirectory(layout.quarantineDir);

  const quarantined = observeClaim(quarantinePath);
  if (
    !quarantined ||
    quarantined.claim_digest !== observed.claim_digest ||
    quarantined.value.claim_nonce !== observed.value.claim_nonce ||
    quarantined.value.lock_generation !== observed.value.lock_generation ||
    quarantined.value.receipt_digest !== observed.value.receipt_digest
  ) {
    throw new Error("SPK902 quarantined orphan claim failed identity revalidation");
  }
  try {
    unlinkSync(quarantinePath);
  } catch (error) {
    if (error?.code !== "ENOENT") throw error;
  }
  fsyncDirectory(layout.quarantineDir);
  safeUnlinkDeadReceipt(layout, observed.value.lock_nonce, observed.value.receipt_digest);
  return "completed";
}

function unlinkExactStaleLock(layout, expectedLock) {
  const current = observeLockAndReceipt(layout);
  if (!current) {
    return "enoent";
  }
  if (!sameLockIdentity(current, expectedLock)) {
    return "changed";
  }
  try {
    unlinkSync(layout.writerLockPath);
  } catch (error) {
    if (error?.code === "ENOENT") return "enoent";
    throw error;
  }
  fsyncDirectory(layout.locksDir);
  return "unlinked";
}

function completeRetiringToDone(layout, observedClaim) {
  const donePath = donePathFor(layout, observedClaim.value.lock_nonce, observedClaim.value.lock_generation);
  const recheck = observeClaim(layout.activeRetiringPath);
  if (!recheck) {
    if (hasValidDoneFor(layout, observedClaim.value.lock_nonce, observedClaim.value.lock_generation, observedClaim.value.receipt_digest)) {
      return "completed";
    }
    return "retry";
  }
  if (!sameClaimIdentity(observedClaim, recheck)) {
    if (hasValidDoneFor(layout, observedClaim.value.lock_nonce, observedClaim.value.lock_generation, observedClaim.value.receipt_digest)) {
      return "completed";
    }
    return "retry";
  }
  try {
    renameSync(layout.activeRetiringPath, donePath);
  } catch (error) {
    if (error?.code === "ENOENT") {
      if (hasValidDoneFor(layout, observedClaim.value.lock_nonce, observedClaim.value.lock_generation, observedClaim.value.receipt_digest)) {
        return "completed";
      }
      return "retry";
    }
    throw error;
  }
  fsyncDirectory(layout.claimsDir);
  advanceGeneration(layout, observedClaim.value.lock_generation);
  safeUnlinkDeadReceipt(layout, observedClaim.value.lock_nonce, observedClaim.value.receipt_digest);
  return "completed";
}

function createOrJoinRetireClaim(layout, staleLock) {
  const claimObj = freezeDeep({
    schema: RETIRE_CLAIM_SCHEMA,
    claim_nonce: randomBytes(16).toString("hex"),
    claimant_pid: process.pid,
    lock_nonce: staleLock.lock.nonce,
    lock_pid: staleLock.lock.pid,
    lock_generation: staleLock.lock.generation,
    lock_dev: staleLock.lockDev,
    lock_ino: staleLock.lockIno,
    receipt_digest: staleLock.receiptDigest,
    expected_current_uid_or_null: staleLock.lock.expected_current_uid_or_null,
    target_publication_uid: staleLock.lock.target_publication_uid
  });
  const stagingClaim = join(layout.claimsDir, `.claim.tmp.${process.pid}.${claimObj.claim_nonce}`);
  const claimBytes = Buffer.from(`${canonicalJson(claimObj)}\n`, "utf8");
  writeExclusiveDurable(stagingClaim, claimBytes);
  try {
    linkSync(stagingClaim, layout.activeRetiringPath);
    fsyncDirectory(layout.claimsDir);
  } catch (error) {
    if (error?.code !== "EEXIST") throw error;
    const existing = observeClaim(layout.activeRetiringPath);
    if (!existing) return { kind: "retry" };
    if (
      existing.value.lock_nonce === staleLock.lock.nonce &&
      existing.value.lock_generation === staleLock.lock.generation &&
      existing.value.receipt_digest === staleLock.receiptDigest
    ) {
      return { kind: "joined", observed: existing };
    }
    if (!processIsAlive(existing.value.claimant_pid)) {
      quarantineOrphanClaim(layout, existing);
    }
    return { kind: "retry" };
  } finally {
    try { unlinkSync(stagingClaim); } catch { /* ignore */ }
  }
  const observed = observeClaim(layout.activeRetiringPath);
  if (!observed) return { kind: "retry" };
  return { kind: "created", observed };
}

function recoverLockAndClaims(layout) {
  // 1. Inspect any active retiring/orphan claim first.
  const observedClaim = observeClaim(layout.activeRetiringPath);
  if (observedClaim) {
    const c = observedClaim.value;
    if (!processIsAlive(c.claimant_pid)) {
      // Orphan claim left by a dead continuer: retire stale lock if it still matches, then ABA-safe quarantine.
      const currentLock = observeLockAndReceipt(layout);
      if (
        currentLock &&
        currentLock.lock.nonce === c.lock_nonce &&
        currentLock.lock.generation === c.lock_generation &&
        currentLock.receiptDigest === c.receipt_digest &&
        !processIsAlive(currentLock.receipt.pid)
      ) {
        unlinkExactStaleLock(layout, currentLock);
      }
      const outcome = quarantineOrphanClaim(layout, observedClaim);
      return outcome;
    }

    // Live claim owner: if it is retiring a dead lock, competing continuers may idempotently help complete it.
    if (!processIsAlive(c.lock_pid)) {
      const currentLock = observeLockAndReceipt(layout);
      if (
        currentLock &&
        currentLock.lock.nonce === c.lock_nonce &&
        currentLock.lock.generation === c.lock_generation &&
        currentLock.receiptDigest === c.receipt_digest
      ) {
        const unlinkOutcome = unlinkExactStaleLock(layout, currentLock);
        if (unlinkOutcome === "enoent") {
          return hasValidDoneFor(layout, c.lock_nonce, c.lock_generation, c.receipt_digest)
            ? "completed"
            : "retry";
        } else if (unlinkOutcome === "changed") {
          return "retry";
        }
      }
      return completeRetiringToDone(layout, observedClaim);
    }
    return "live_writer";
  }

  // 2. Inspect writer.lock if present.
  const staleLock = observeLockAndReceipt(layout);
  if (!staleLock) return "none";
  if (processIsAlive(staleLock.receipt.pid)) {
    return "live_writer";
  }

  // Dead writer lock: check if already marked .done.
  if (hasValidDoneFor(layout, staleLock.lock.nonce, staleLock.lock.generation, staleLock.receiptDigest)) {
    const unlinkOutcome = unlinkExactStaleLock(layout, staleLock);
    if (unlinkOutcome === "changed") return "retry";
    advanceGeneration(layout, staleLock.lock.generation);
    safeUnlinkDeadReceipt(layout, staleLock.lock.nonce, staleLock.receiptDigest);
    return "completed";
  }

  // Claim retirement, unlink stale lock (handling post-validation ENOENT), then rename .retiring -> .done.
  const claimStep = createOrJoinRetireClaim(layout, staleLock);
  if (claimStep.kind === "retry") return "retry";

  const unlinkOutcome = unlinkExactStaleLock(layout, staleLock);
  if (unlinkOutcome === "changed") {
    return "retry";
  }
  if (unlinkOutcome === "enoent") {
    if (hasValidDoneFor(layout, staleLock.lock.nonce, staleLock.lock.generation, staleLock.receiptDigest)) {
      return "completed";
    }
    const afterClaim = observeClaim(layout.activeRetiringPath);
    if (!afterClaim || !sameClaimIdentity(afterClaim, claimStep.observed)) {
      return hasValidDoneFor(layout, staleLock.lock.nonce, staleLock.lock.generation, staleLock.receiptDigest)
        ? "completed"
        : "retry";
    }
    return "retry";
  }

  return completeRetiringToDone(layout, claimStep.observed);
}

function cleanupDeadStagingTemps(dir) {
  let entries;
  try {
    entries = readdirSync(dir);
  } catch (error) {
    if (error?.code === "ENOENT") return;
    throw error;
  }
  let removed = false;
  for (const name of entries) {
    const match = /\.tmp-(\d+)-[0-9a-f]+$/.exec(name);
    if (!match) continue;
    const pid = Number(match[1]);
    if (!processIsAlive(pid)) {
      try {
        unlinkSync(join(dir, name));
        removed = true;
      } catch (error) {
        if (error?.code !== "ENOENT") throw error;
      }
    }
  }
  if (removed) fsyncDirectory(dir);
}

function readImmutableObject(layout, expectedDigest) {
  const expected = digest(expectedDigest, "expectedDigest");
  const path = join(layout.objectsRoot, expected.slice(7));
  const file = readNoSymlinkFile(path, "immutable authority object");
  if (!file) throw new Error("SPK803 published authority object is missing");
  if (contentHash(file.bytes) !== expected) {
    throw new Error("SPK803 published authority object digest mismatch");
  }
  let parsed;
  try {
    parsed = JSON.parse(file.bytes.toString("utf8"));
  } catch {
    throw new Error("SPK803 published authority object is unreadable JSON");
  }
  if (file.bytes.toString("utf8") !== `${canonicalJson(parsed)}\n`) {
    throw new Error("SPK803 published authority object is not canonical bytes");
  }
  return freezeDeep(parsed);
}

function verifyManifestObjects(layout, record) {
  const inventoryRaw = readImmutableObject(layout, record.inventory_manifest_digest);
  const inventory = closedObject(inventoryRaw, INVENTORY_FIELDS, "TargetInventoryManifestV1");
  if (
    inventory.schema !== INVENTORY_SCHEMA ||
    inventory.base_snapshot_uid !== record.base_snapshot_uid ||
    inventory.registry_revision_id !== record.registry_revision_id ||
    !Array.isArray(inventory.projects) ||
    !inventory.aggregate || typeof inventory.aggregate !== "object"
  ) {
    throw new Error("SPK803 published inventory manifest does not bind the current record");
  }

  const authorityRaw = readImmutableObject(layout, record.authority_manifest_digest);
  const authority = closedObject(authorityRaw, AUTHORITY_FIELDS, "AuthorityManifestV1");
  const expectedAuthorityUid = `spka1-${sha256Hex(canonicalJson({
    base_snapshot_uid: record.base_snapshot_uid,
    registry_revision_id: record.registry_revision_id,
    worktree_uid: record.worktree_uid
  }))}`;
  if (
    authority.schema !== AUTHORITY_SCHEMA ||
    authority.base_snapshot_uid !== record.base_snapshot_uid ||
    authority.authority_snapshot_uid !== record.authority_snapshot_uid ||
    authority.authority_snapshot_uid !== expectedAuthorityUid ||
    authority.registry_revision_id !== record.registry_revision_id ||
    authority.inventory_manifest_digest !== record.inventory_manifest_digest
  ) {
    throw new Error("SPK803 published authority manifests do not bind the current record");
  }

  return freezeDeep({ inventory: inventoryRaw, authority: authorityRaw });
}

function readAndVerifyCurrent(layout) {
  const currentFile = readCanonicalJsonFile(layout.currentPath, "current authority publication");
  if (!currentFile) return null;
  const record = canonicalRecord(currentFile.value);
  if (record.worktree_uid !== layout.worktreeUid) {
    throw new Error("SPK803 current authority publication worktree mismatch");
  }
  const recordPath = join(layout.recordsRoot, `${safeNamespace(record.publication_uid, "publication uid")}.sdn`);
  const recordFile = readNoSymlinkFile(recordPath, "published authority record");
  if (!recordFile || !recordFile.bytes.equals(currentFile.bytes)) {
    throw new Error("SPK803 current authority publication is incomplete");
  }
  const manifests = verifyManifestObjects(layout, record);
  return freezeDeep({
    record,
    inventory: manifests.inventory,
    authority: manifests.authority,
    digest: currentFile.digest
  });
}

function putImmutableObject(layout, bytes, expectedDigest) {
  const expected = digest(expectedDigest, "expectedDigest");
  const value = Buffer.isBuffer(bytes) ? bytes : Buffer.from(bytes);
  if (contentHash(value) !== expected) {
    throw new Error("SPK803 immutable authority object digest mismatch");
  }
  const path = join(layout.objectsRoot, expected.slice(7));
  const existing = readNoSymlinkFile(path, "immutable authority object");
  if (existing) {
    if (!existing.bytes.equals(value)) {
      throw new Error("SPK803 immutable authority object collision");
    }
    return expected;
  }
  writeDurable(path, value);
  return expected;
}

function acquireOwnerLock(layout, { expectedCurrentUid, expectedCurrentDigest, expectedPublicationUid, targetPublicationUid }) {
  let observedMaxGen = readGeneration(layout);
  for (let attempt = 0; attempt < 1_000; attempt += 1) {
    const activeClaim = observeClaim(layout.activeRetiringPath);
    if (activeClaim) {
      if (!processIsAlive(activeClaim.value.claimant_pid)) {
        recoverLockAndClaims(layout);
        continue;
      }
      sleepMs(5);
      continue;
    }

    observedMaxGen = Math.max(observedMaxGen, readGeneration(layout));
    const currentObserved = observeLockAndReceipt(layout);
    if (currentObserved) {
      observedMaxGen = Math.max(observedMaxGen, currentObserved.lock.generation);
      if (!processIsAlive(currentObserved.receipt.pid)) {
        recoverLockAndClaims(layout);
        continue;
      }
      sleepMs(5);
      continue;
    }

    const generation = observedMaxGen + 1;
    const nonce = randomBytes(16).toString("hex");
    const receipt = freezeDeep({
      schema: LOCK_RECEIPT_SCHEMA,
      nonce,
      pid: process.pid,
      generation,
      worktree_uid: layout.worktreeUid,
      expected_publication_uid_or_null: expectedPublicationUid ?? null,
      expected_current_uid_or_null: expectedCurrentUid ?? null,
      expected_current_digest_or_null: expectedCurrentDigest ?? null,
      target_publication_uid: targetPublicationUid
    });
    const receiptBytes = Buffer.from(`${canonicalJson(receipt)}\n`, "utf8");
    const receiptDigest = contentHash(receiptBytes);
    const receiptPath = join(layout.receiptsDir, `${nonce}.receipt.sdn`);
    writeExclusiveDurable(receiptPath, receiptBytes);

    const lockPayload = freezeDeep({
      schema: WRITER_LOCK_SCHEMA,
      nonce,
      pid: process.pid,
      generation,
      receipt_digest: receiptDigest,
      expected_current_uid_or_null: expectedCurrentUid ?? null,
      expected_current_digest_or_null: expectedCurrentDigest ?? null,
      target_publication_uid: targetPublicationUid
    });
    const stagingLock = join(layout.locksDir, `.writer.lock.tmp.${process.pid}.${nonce}`);
    try {
      writeExclusiveDurable(stagingLock, Buffer.from(`${canonicalJson(lockPayload)}\n`, "utf8"));
      linkSync(stagingLock, layout.writerLockPath);
      const lockStat = lstatSync(layout.writerLockPath, { bigint: true });
      fsyncDirectory(layout.locksDir);
      const handle = freezeDeep({
        nonce,
        pid: process.pid,
        generation,
        receiptPath,
        receiptDigest,
        expectedCurrentUid: expectedCurrentUid ?? null,
        expectedCurrentDigest: expectedCurrentDigest ?? null,
        targetPublicationUid,
        lockDev: String(lockStat.dev),
        lockIno: String(lockStat.ino)
      });
      advanceGeneration(layout, generation);
      verifyLockStillOwned(layout, handle);
      return handle;
    } catch (error) {
      try { unlinkSync(receiptPath); } catch { /* ignore */ }
      if (error?.code !== "EEXIST") throw error;
      const winner = observeLockAndReceipt(layout);
      if (winner) {
        observedMaxGen = Math.max(observedMaxGen, winner.lock.generation);
        if (!processIsAlive(winner.receipt.pid)) {
          recoverLockAndClaims(layout);
          continue;
        }
      }
      sleepMs(5);
    } finally {
      try { unlinkSync(stagingLock); } catch { /* ignore */ }
    }
  }
  throw new Error("SPK901 authority publication writer is busy");
}

function verifyLockStillOwned(layout, handle) {
  const observed = observeLockAndReceipt(layout);
  if (
    !observed ||
    observed.lockDev !== handle.lockDev ||
    observed.lockIno !== handle.lockIno ||
    observed.lock.nonce !== handle.nonce ||
    observed.lock.pid !== handle.pid ||
    observed.lock.generation !== handle.generation ||
    observed.receiptDigest !== handle.receiptDigest ||
    observed.receipt.expected_current_uid_or_null !== handle.expectedCurrentUid ||
    observed.receipt.expected_current_digest_or_null !== handle.expectedCurrentDigest ||
    observed.receipt.target_publication_uid !== handle.targetPublicationUid
  ) {
    throw new Error("SPK901 authority publication lock ownership lost");
  }
}

function releaseOwnerLock(layout, handle) {
  const observed = observeLockAndReceipt(layout);
  if (
    observed &&
    observed.lockDev === handle.lockDev &&
    observed.lockIno === handle.lockIno &&
    observed.lock.nonce === handle.nonce &&
    observed.lock.pid === handle.pid &&
    observed.lock.generation === handle.generation &&
    observed.receiptDigest === handle.receiptDigest
  ) {
    try {
      unlinkSync(layout.writerLockPath);
      fsyncDirectory(layout.locksDir);
    } catch (error) {
      if (error?.code !== "ENOENT") throw error;
    }
    try {
      unlinkSync(handle.receiptPath);
      fsyncDirectory(layout.receiptsDir);
    } catch (error) {
      if (error?.code !== "ENOENT") throw error;
    }
  } else {
    safeUnlinkDeadReceipt(layout, handle.nonce, handle.receiptDigest);
  }
}

function resolveReaderLayout(target) {
  if (!target || typeof target !== "object" || Array.isArray(target)) {
    throw new TypeError("reader context must be a branded P2 handle or registry/snapshotStore context");
  }
  // Allow either a sealed P2 bridge or a closed branded { registry, snapshotStore, worktreeUid } tuple.
  try {
    const sealed = unsealP2AuthorityBridgeV1(target);
    return journalLayout(sealed.cacheRoot, sealed.worktreeUid);
  } catch {
    const ctx = closedObject(target, READER_CONTEXT_FIELDS, "AuthorityReaderContextV1");
    if (!isWorkspaceRegistryV1(ctx.registry)) {
      throw new TypeError("registry must be a composition-root branded WorkspaceRegistryV1");
    }
    if (!isImmutableSnapshotStoreV1(ctx.snapshotStore)) {
      throw new TypeError("snapshotStore must be a composition-root branded ImmutableSnapshotStoreV1");
    }
    const worktreeUid = required(ctx.worktreeUid, "worktreeUid");
    const wt = ctx.registry.worktree(worktreeUid);
    if (!wt) {
      throw new Error("worktree is not registered in WorkspaceRegistryV1");
    }
    return journalLayout(ctx.snapshotStore.cacheRoot, worktreeUid);
  }
}

/**
 * Sole P3 staging and atomic publication entry point.
 * Accepts ONLY one lexical-private closure-branded P2->P3 authority bridge.
 */
export function stageAndPublishV1(bridge) {
  if (arguments.length !== 1) {
    throw new TypeError("stageAndPublishV1 accepts only one sealed P2 authority bridge");
  }
  const sealed = unsealP2AuthorityBridgeV1(bridge);
  const record = canonicalRecord(sealed.record);
  if (
    record.worktree_uid !== sealed.worktreeUid ||
    record.replay_scope_digest !== sealed.replayScopeDigest ||
    record.replay_envelope_digest !== sealed.replayEnvelopeDigest ||
    record.expected_publication_uid_or_null !== sealed.expectedPublicationUidOrNull ||
    record.expected_base_snapshot_uid_or_null !== sealed.expectedBaseSnapshotUidOrNull
  ) {
    throw new Error("SPK803 sealed bridge payload consistency failed");
  }

  const layout = journalLayout(sealed.cacheRoot, sealed.worktreeUid);
  ensureLayout(layout);

  // Pre-read current outside lock to bind expected current-pointer identity into the durable owner receipt;
  // revalidated inside lock before staging and again immediately before pointer CAS.
  const preCurrent = readAndVerifyCurrent(layout);
  const handle = acquireOwnerLock(layout, {
    expectedCurrentUid: preCurrent?.record.publication_uid ?? null,
    expectedCurrentDigest: preCurrent?.digest ?? null,
    expectedPublicationUid: sealed.expectedPublicationUidOrNull,
    targetPublicationUid: record.publication_uid
  });

  try {
    const current = readAndVerifyCurrent(layout);
    const currentUid = current?.record.publication_uid ?? null;
    const currentDigest = current?.digest ?? null;

    if (current && current.record.replay_scope_digest === record.replay_scope_digest) {
      if (
        current.record.replay_envelope_digest !== record.replay_envelope_digest ||
        current.record.publication_uid !== record.publication_uid ||
        current.record.worktree_uid !== record.worktree_uid ||
        current.record.revision_id !== record.revision_id ||
        current.record.registry_revision_id !== record.registry_revision_id ||
        current.record.base_snapshot_uid !== record.base_snapshot_uid ||
        current.record.authority_snapshot_uid !== record.authority_snapshot_uid ||
        current.record.authority_manifest_digest !== record.authority_manifest_digest ||
        current.record.inventory_manifest_digest !== record.inventory_manifest_digest ||
        current.record.expected_publication_uid_or_null !== record.expected_publication_uid_or_null ||
        current.record.expected_base_snapshot_uid_or_null !== record.expected_base_snapshot_uid_or_null
      ) {
        throw new Error("SPK901 authority publication replay conflict: altered scope, revision, or canonical input");
      }
      return freezeDeep({
        status: "replayed",
        previous_publication_uid: current.record.publication_uid,
        record: current.record
      });
    }

    if (currentUid !== handle.expectedCurrentUid || currentDigest !== handle.expectedCurrentDigest) {
      throw new Error("SPK901 authority publication compare-and-swap conflict");
    }

    if (currentUid !== (sealed.expectedPublicationUidOrNull ?? null)) {
      throw new Error("SPK901 authority publication compare-and-swap conflict");
    }
    if (
      sealed.expectedBaseSnapshotUidOrNull !== null &&
      current?.record.base_snapshot_uid !== sealed.expectedBaseSnapshotUidOrNull
    ) {
      throw new Error("SPK901 authority publication compare-and-swap conflict");
    }

    // Stage immutable objects privately before closed record.
    const inventoryBytes = Buffer.from(sealed.inventoryText, "utf8");
    const authorityBytes = Buffer.from(sealed.authorityText, "utf8");
    const recordBytes = Buffer.from(sealed.recordText, "utf8");
    putImmutableObject(layout, inventoryBytes, record.inventory_manifest_digest);
    putImmutableObject(layout, authorityBytes, record.authority_manifest_digest);

    // Verify canonical record bytes match sealed record.
    if (!Buffer.from(`${canonicalJson(record)}\n`, "utf8").equals(recordBytes)) {
      throw new Error("SPK803 sealed record bytes mismatch");
    }
    const recordPath = join(layout.recordsRoot, `${safeNamespace(record.publication_uid, "publication uid")}.sdn`);
    const existingRecord = readNoSymlinkFile(recordPath, "published authority record");
    if (existingRecord) {
      if (!existingRecord.bytes.equals(recordBytes)) {
        throw new Error("SPK803 immutable authority publication collision");
      }
    } else {
      writeDurable(recordPath, recordBytes);
    }

    // Preflight all referenced objects and cross-bindings before visibility CAS.
    verifyManifestObjects(layout, record);

    // Authorize pointer advance only while exact owner receipt + lock remain live
    // and current pointer still matches expected identity.
    verifyLockStillOwned(layout, handle);
    const preCasCurrent = readCanonicalJsonFile(layout.currentPath, "current authority publication");
    if ((preCasCurrent?.digest ?? null) !== handle.expectedCurrentDigest) {
      throw new Error("SPK901 authority publication compare-and-swap conflict");
    }

    writeDurable(layout.currentPath, recordBytes);
    return freezeDeep({
      status: "published",
      previous_publication_uid: currentUid,
      record
    });
  } finally {
    releaseOwnerLock(layout, handle);
  }
}

/**
 * Open the currently published, fully verified authority inventory for a
 * branded P2 handle or branded { registry, snapshotStore, worktreeUid } context.
 */
export function openPublishedAuthorityInventoryV1(context) {
  if (arguments.length !== 1) {
    throw new TypeError("openPublishedAuthorityInventoryV1 accepts exactly one branded context");
  }
  const layout = resolveReaderLayout(context);
  const current = readAndVerifyCurrent(layout);
  if (!current) return null;
  return freezeDeep({
    record: current.record,
    authority: current.authority,
    inventory: current.inventory
  });
}

/**
 * Idempotent recovery of stale locks, orphan claims, and interrupted private
 * staging; exposes only a complete verified head or null.
 */
export function recoverAuthorityPublicationV1(context) {
  if (arguments.length !== 1) {
    throw new TypeError("recoverAuthorityPublicationV1 accepts exactly one branded context");
  }
  const layout = resolveReaderLayout(context);
  ensureLayout(layout);

  const retirementStatus = recoverLockAndClaims(layout);

  if (retirementStatus !== "live_writer" && retirementStatus !== "retry") {
    cleanupDeadStagingTemps(layout.objectsRoot);
    cleanupDeadStagingTemps(layout.recordsRoot);
    cleanupDeadStagingTemps(layout.root);
  }

  const verified = readAndVerifyCurrent(layout);
  return freezeDeep({
    status: "recovered",
    retirement_status: retirementStatus,
    record: verified ? verified.record : null
  });
}
