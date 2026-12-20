import assert from "node:assert/strict";
import { createHash, randomBytes } from "node:crypto";
import { spawn } from "node:child_process";
import fs, {
  closeSync,
  existsSync,
  fsyncSync,
  lstatSync,
  mkdirSync,
  mkdtempSync,
  openSync,
  readdirSync,
  readFileSync,
  realpathSync,
  rmSync,
  symlinkSync,
  unlinkSync,
  writeFileSync
} from "node:fs";
import { syncBuiltinESMExports } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { pathToFileURL } from "node:url";

import { WorkspaceRegistry } from "../../src/workspace/registry.js";
import { ImmutableSnapshotStore } from "../../src/storage/snapshot_store.js";
import {
  openPublishedAuthorityInventoryV1,
  recoverAuthorityPublicationV1,
  stageAndPublishV1
} from "../../src/storage/authority_publication_journal.js";
import { KnowledgeCompilerCommitPublisherV1 } from "../../src/core/knowledge_compiler_commit_publisher.js";
import { canonicalJson, contentHash } from "../../src/storage/canonical.js";

const JOURNAL_URL = pathToFileURL(join(import.meta.dirname, "../../src/storage/authority_publication_journal.js")).href;
const PUBLISHER_URL = pathToFileURL(join(import.meta.dirname, "../../src/core/knowledge_compiler_commit_publisher.js")).href;
const REGISTRY_URL = pathToFileURL(join(import.meta.dirname, "../../src/workspace/registry.js")).href;
const SNAPSHOTS_URL = pathToFileURL(join(import.meta.dirname, "../../src/storage/snapshot_store.js")).href;
const CANONICAL_URL = pathToFileURL(join(import.meta.dirname, "../../src/storage/canonical.js")).href;
const FSYNC_URL = pathToFileURL(join(import.meta.dirname, "../../src/storage/directory_fsync.js")).href;

const ID = "01K3R8G3N70ZMT43W6QJ7YHX4P";
const W = `W-${ID}`;
const WT = W;
const P1 = `P-${ID}`;
const P2 = "P-01K3R8G3N70ZMT43W6QJ7YHX4Q";

function createFixture(dir) {
  const canonicalDir = realpathSync(dir);
  const registry = new WorkspaceRegistry({ workspaceUid: W, root: canonicalDir });
  registry.registerProject({ projectUid: P1, key: "one", root: canonicalDir, revision: "rev-1" });
  registry.registerProject({ projectUid: P2, key: "two", root: canonicalDir, revision: "rev-1" });
  registry.registerWorktree({ worktree_uid: WT, project_uid: P1, root: canonicalDir, revision_id: "rev-1" });
  const snapshotStore = new ImmutableSnapshotStore({ cacheRoot: canonicalDir, repositoryId: "p3-test" });
  const publisher = new KnowledgeCompilerCommitPublisherV1({ registry, snapshotStore });
  const reader = { registry, snapshotStore, worktreeUid: WT };
  const journalRoot = join(canonicalDir, "worktrees", WT, "authority-publications");
  return { dir: canonicalDir, registry, snapshotStore, publisher, reader, journalRoot };
}

function makeInput(registry, {
  commitId = "commit-1",
  prior = null,
  deltaText = "# One\n\n## A\n",
  revisionId = "rev-1"
} = {}) {
  return {
    commitId,
    workspaceUid: W,
    projectUidOrNull: P1,
    worktreeUid: WT,
    revisionId,
    expectedRegistryRevisionId: contentHash(canonicalJson(registry.toRecord())),
    expectedBaseSnapshotUidOrNull: prior ? prior.base_snapshot_uid : null,
    expectedPublicationUidOrNull: prior ? prior.publication_uid : null,
    inputDeltas: [
      { project_uid: P1, path: "doc/one.md", content: deltaText },
      { project_uid: P2, path: "doc/two.md", content: "# Two\n\n## B\n" }
    ]
  };
}

function runChild(source, env = {}, { timeoutMs = 15_000, tracker = null } = {}) {
  return new Promise((resolve) => {
    const child = spawn(process.execPath, ["--input-type=module", "--eval", source], {
      env: { ...process.env, ...env },
      stdio: ["ignore", "pipe", "pipe"]
    });
    if (tracker) tracker.active.add(child);
    let stdout = "";
    let stderr = "";
    let settled = false;
    const timer = setTimeout(() => {
      if (!settled) {
        try { child.kill("SIGKILL"); } catch { /* ignore */ }
      }
    }, timeoutMs);
    child.stdout.on("data", (d) => { stdout += d; });
    child.stderr.on("data", (d) => { stderr += d; });
    child.on("exit", (code, signal) => {
      settled = true;
      clearTimeout(timer);
      if (tracker) tracker.active.delete(child);
      resolve({ code, signal, stdout, stderr });
    });
  });
}

function createChildTracker() {
  const active = new Set();
  return {
    active,
    killAll() {
      for (const child of active) {
        try { child.kill("SIGKILL"); } catch { /* ignore */ }
      }
      active.clear();
    }
  };
}

async function waitForFile(path, timeoutMs = 15_000) {
  const deadline = Date.now() + timeoutMs;
  while (!existsSync(path)) {
    if (Date.now() >= deadline) throw new Error(`Timed out waiting for ${path}`);
    await new Promise((r) => setTimeout(r, 10));
  }
}

function durableWriteRaw(path, value) {
  const text = typeof value === "string" ? value : `${canonicalJson(value)}\n`;
  writeFileSync(path, text, "utf8");
}

function childBootstrapSnippet() {
  return `
    import { WorkspaceRegistry } from ${JSON.stringify(REGISTRY_URL)};
    import { ImmutableSnapshotStore } from ${JSON.stringify(SNAPSHOTS_URL)};
    import { KnowledgeCompilerCommitPublisherV1 } from ${JSON.stringify(PUBLISHER_URL)};
    import { canonicalJson, contentHash } from ${JSON.stringify(CANONICAL_URL)};
    function openFixture(dir) {
      const registry = new WorkspaceRegistry({ workspaceUid: ${JSON.stringify(W)}, root: dir });
      registry.registerProject({ projectUid: ${JSON.stringify(P1)}, key: "one", root: dir, revision: "rev-1" });
      registry.registerProject({ projectUid: ${JSON.stringify(P2)}, key: "two", root: dir, revision: "rev-1" });
      registry.registerWorktree({ worktree_uid: ${JSON.stringify(WT)}, project_uid: ${JSON.stringify(P1)}, root: dir, revision_id: "rev-1" });
      const snapshotStore = new ImmutableSnapshotStore({ cacheRoot: dir, repositoryId: "p3-test" });
      const publisher = new KnowledgeCompilerCommitPublisherV1({ registry, snapshotStore });
      const reader = { registry, snapshotStore, worktreeUid: ${JSON.stringify(WT)} };
      return { registry, snapshotStore, publisher, reader };
    }
    function buildInput(registry, commitId = "commit-1", prior = null, deltaText = "# One\\n\\n## A\\n") {
      return {
        commitId,
        workspaceUid: ${JSON.stringify(W)},
        projectUidOrNull: ${JSON.stringify(P1)},
        worktreeUid: ${JSON.stringify(WT)},
        revisionId: "rev-1",
        expectedRegistryRevisionId: contentHash(canonicalJson(registry.toRecord())),
        expectedBaseSnapshotUidOrNull: prior ? prior.base_snapshot_uid : null,
        expectedPublicationUidOrNull: prior ? prior.publication_uid : null,
        inputDeltas: [
          { project_uid: ${JSON.stringify(P1)}, path: "doc/one.md", content: deltaText },
          { project_uid: ${JSON.stringify(P2)}, path: "doc/two.md", content: "# Two\\n\\n## B\\n" }
        ]
      };
    }
  `;
}

// ---------------------------------------------------------------------------
// Case 1: Unforgeable P2->P3 bridge and closed P3 public ABI
// ---------------------------------------------------------------------------
test("Case 1: P3 exports only the 3 public ABI functions and rejects forged/cloned/serialized bridges or overrides", async () => {
  const mod = await import(JOURNAL_URL);
  assert.deepEqual(Object.keys(mod).sort(), [
    "openPublishedAuthorityInventoryV1",
    "recoverAuthorityPublicationV1",
    "stageAndPublishV1"
  ]);

  const dir = mkdtempSync(join(tmpdir(), "spkc-p3-c1-"));
  try {
    const f = createFixture(dir);
    const bridge = f.publisher.prepareAuthorityBridgeV1(makeInput(f.registry));

    // Duck-typed, cloned, prototype-inherited, structuredClone, JSON round-trip bridges must fail.
    for (const forged of [
      null,
      undefined,
      "spkb1-fake",
      {},
      { schema_version: 1, bridge_uid: bridge.bridge_uid },
      { ...bridge },
      Object.assign({}, bridge),
      Object.create(bridge),
      structuredClone(bridge),
      JSON.parse(JSON.stringify(bridge)),
      { registry: f.registry, snapshotStore: f.snapshotStore, worktreeUid: WT }
    ]) {
      assert.throws(() => stageAndPublishV1(forged), /bridge|unbranded/);
    }

    // Public arguments purporting to override root, scope, expected publication, or canonical input must fail.
    for (const override of [
      { root: join(dir, "evil") },
      { cacheRoot: join(dir, "evil") },
      { replayScope: "sha256:" + "0".repeat(64) },
      { expectedPublicationUid: "app1-override" },
      { canonicalInput: makeInput(f.registry, { commitId: "evil" }) }
    ]) {
      assert.throws(() => stageAndPublishV1(bridge, override), /only one sealed P2 authority bridge/);
    }

    // openPublishedAuthorityInventoryV1 and recoverAuthorityPublicationV1 reject raw paths, duck-typed registries, and overrides.
    const fakeRegistry = Object.create(WorkspaceRegistry.prototype);
    fakeRegistry.workspace_uid = W;
    const fakeStore = Object.create(ImmutableSnapshotStore.prototype);
    fakeStore.cacheRoot = f.dir;
    for (const fn of [openPublishedAuthorityInventoryV1, recoverAuthorityPublicationV1]) {
      assert.throws(() => fn({ cacheRoot: f.dir, worktreeUid: WT }), /closed schema|branded/);
      assert.throws(() => fn({ root: f.dir, worktreeUid: WT }), /closed schema|branded/);
      assert.throws(() => fn({ registry: fakeRegistry, snapshotStore: f.snapshotStore, worktreeUid: WT }), /branded/);
      assert.throws(() => fn({ registry: f.registry, snapshotStore: fakeStore, worktreeUid: WT }), /branded/);
      assert.throws(() => fn({ registry: f.registry, snapshotStore: f.snapshotStore, worktreeUid: "W-UNREGISTERED00000000000000" }), /not registered/);
      assert.throws(() => fn({ registry: f.registry, snapshotStore: f.snapshotStore, worktreeUid: WT, cacheRoot: "/tmp/evil" }), /closed schema/);
      assert.throws(() => fn(f.reader, { replayScope: "evil" }), /exactly one/);
    }

    // KnowledgeCompilerCommitPublisherV1 rejects injected journal/root overrides.
    assert.throws(() => new KnowledgeCompilerCommitPublisherV1({ registry: f.registry, snapshotStore: f.snapshotStore, journal: {} }), /registry and snapshotStore/);
    assert.throws(() => new KnowledgeCompilerCommitPublisherV1({ registry: f.registry, snapshotStore: f.snapshotStore, cacheRoot: dir }), /registry and snapshotStore/);

    // Genuine sealed bridge publishes cleanly and derives root/scope/input solely from bridge.
    const published = stageAndPublishV1(bridge);
    assert.equal(published.status, "published");
    assert.equal(published.record.commit_id, "commit-1");
    const opened = openPublishedAuthorityInventoryV1(f.reader);
    assert.equal(opened.record.publication_uid, published.record.publication_uid);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

// ---------------------------------------------------------------------------
// Case 2: First publish creates immutable objects, closed record, durable pointer;
//         fault injection at every stage exposes only complete old or no head
// ---------------------------------------------------------------------------
test("Case 2: fault injection at every first-publish and second-publish stage leaves only complete old or new head", () => {
  const boundaries = [
    "object-stage", "object-write", "object-file-fsync", "object-rename",
    "publication-record-stage", "publication-record-write", "publication-record-file-fsync", "publication-record-rename",
    "lock-receipt-write", "lock-receipt-fsync", "lock-link",
    "current-pointer-stage", "current-pointer-write", "current-pointer-file-fsync", "current-pointer-rename"
  ];
  const origOpenSync = fs.openSync;
  const origWriteFileSync = fs.writeFileSync;
  const origFsyncSync = fs.fsyncSync;
  const origRenameSync = fs.renameSync;
  const origLinkSync = fs.linkSync;

  const classify = (p) => {
    const s = String(p).replaceAll("\\", "/");
    if (s.includes("/objects/") && s.includes(".tmp-")) return "object";
    if (s.includes("/records/") && s.includes(".tmp-")) return "publication-record";
    if (s.includes("/current.sdn.tmp-")) return "current-pointer";
    if (s.includes("/locks/receipts/") && s.endsWith(".receipt.sdn")) return "lock-receipt";
    return null;
  };

  for (const firstPublishMode of [true, false]) {
    for (const boundary of boundaries) {
      const dir = mkdtempSync(join(tmpdir(), "spkc-p3-c2-"));
      try {
        const f = createFixture(dir);
        let oldRecord = null;
        if (!firstPublishMode) {
          oldRecord = f.publisher.commit(makeInput(f.registry, { commitId: "commit-1" })).record;
        }
        const observedUids = [];
        const fdKinds = new Map();
        let armed = true;

        const onBoundary = (at) => {
          if (!armed) return;
          const opened = openPublishedAuthorityInventoryV1(f.reader);
          observedUids.push(opened ? opened.record.publication_uid : null);
          if (at === boundary) {
            armed = false;
            throw new Error(`fault:${boundary}`);
          }
        };

        fs.openSync = function (path, flags, mode) {
          const kind = classify(path);
          if (kind && kind !== "lock-receipt") onBoundary(`${kind}-stage`);
          const fd = origOpenSync.call(this, path, flags, mode);
          if (kind) fdKinds.set(fd, kind);
          return fd;
        };
        fs.writeFileSync = function (target, ...args) {
          const kind = typeof target === "number" ? fdKinds.get(target) : null;
          if (kind) onBoundary(`${kind}-write`);
          return origWriteFileSync.call(this, target, ...args);
        };
        fs.fsyncSync = function (fd) {
          const kind = fdKinds.get(fd);
          if (kind) onBoundary(`${kind}-file-fsync`);
          if (kind === "lock-receipt") onBoundary("lock-receipt-fsync");
          return origFsyncSync.call(this, fd);
        };
        fs.linkSync = function (src, dst) {
          if (String(dst).replaceAll("\\", "/").endsWith("/locks/writer.lock")) {
            onBoundary("lock-link");
          }
          return origLinkSync.call(this, src, dst);
        };
        fs.renameSync = function (src, dst) {
          const kind = classify(src);
          if (kind) onBoundary(`${kind}-rename`);
          return origRenameSync.call(this, src, dst);
        };
        syncBuiltinESMExports();

        const nextReq = makeInput(f.registry, {
          commitId: firstPublishMode ? "commit-1" : "commit-2",
          prior: oldRecord,
          deltaText: firstPublishMode ? "# One\n\n## A\n" : "# One v2\n\n## A\n"
        });
        assert.throws(() => f.publisher.commit(nextReq), new RegExp(`fault:${boundary}`));

        armed = false;
        fs.openSync = origOpenSync;
        fs.writeFileSync = origWriteFileSync;
        fs.fsyncSync = origFsyncSync;
        fs.renameSync = origRenameSync;
        fs.linkSync = origLinkSync;
        syncBuiltinESMExports();

        const after = openPublishedAuthorityInventoryV1(f.reader);
        const expectedOldUid = oldRecord ? oldRecord.publication_uid : null;
        assert.equal(after ? after.record.publication_uid : null, expectedOldUid);
        assert.ok(observedUids.every((u) => u === expectedOldUid));

        // Clean publish succeeds afterwards with no stray staging temps.
        const completed = f.publisher.commit(nextReq);
        assert.equal(completed.status, "published");
        assert.equal(existsSync(join(f.journalRoot, "locks", "writer.lock")), false);
        assert.equal(readdirSync(f.journalRoot).some((n) => n.includes(".tmp-")), false);
      } finally {
        fs.openSync = origOpenSync;
        fs.writeFileSync = origWriteFileSync;
        fs.fsyncSync = origFsyncSync;
        fs.renameSync = origRenameSync;
        fs.linkSync = origLinkSync;
        syncBuiltinESMExports();
        rmSync(dir, { recursive: true, force: true });
      }
    }
  }
});

// ---------------------------------------------------------------------------
// Case 3: Real independent-process crash & restart recovery across stages
// ---------------------------------------------------------------------------
test("Case 3: independent process restart after crash at each stage recovers only complete old or new head", async () => {
  const crashStages = [
    "object-write",
    "publication-record-write",
    "lock-link",
    "current-pointer-write",
    "current-pointer-rename-after"
  ];
  for (const stage of crashStages) {
    const dir = mkdtempSync(join(tmpdir(), "spkc-p3-c3-"));
    try {
      const f = createFixture(dir);
      const old = f.publisher.commit(makeInput(f.registry, { commitId: "commit-1" })).record;

      const crashSource = `
        import fs from "node:fs";
        import { syncBuiltinESMExports } from "node:module";
        ${childBootstrapSnippet()}
        const origWrite = fs.writeFileSync;
        const origLink = fs.linkSync;
        const origRename = fs.renameSync;
        const fdKinds = new Map();
        const origOpen = fs.openSync;
        const classify = (p) => {
          const s = String(p).replaceAll("\\\\", "/");
          if (s.includes("/objects/") && s.includes(".tmp-")) return "object";
          if (s.includes("/records/") && s.includes(".tmp-")) return "publication-record";
          if (s.includes("/current.sdn.tmp-")) return "current-pointer";
          return null;
        };
        fs.openSync = function (p, flags, mode) {
          const fd = origOpen.call(this, p, flags, mode);
          const k = classify(p);
          if (k) fdKinds.set(fd, k);
          return fd;
        };
        fs.writeFileSync = function (target, ...args) {
          const res = origWrite.call(this, target, ...args);
          const k = typeof target === "number" ? fdKinds.get(target) : null;
          if (k && process.env.CRASH_AT === k + "-write") process.exit(42);
          return res;
        };
        fs.linkSync = function (src, dst) {
          const res = origLink.call(this, src, dst);
          if (process.env.CRASH_AT === "lock-link" && String(dst).replaceAll("\\\\", "/").endsWith("/locks/writer.lock")) {
            process.exit(42);
          }
          return res;
        };
        fs.renameSync = function (src, dst) {
          const res = origRename.call(this, src, dst);
          if (process.env.CRASH_AT === "current-pointer-rename-after" && String(dst).replaceAll("\\\\", "/").endsWith("/current.sdn")) {
            process.exit(42);
          }
          return res;
        };
        syncBuiltinESMExports();
        const fx = openFixture(process.env.TEST_DIR);
        const prior = ${JSON.stringify(old)};
        fx.publisher.commit(buildInput(fx.registry, "commit-2", prior, "# One v2\\n\\n## A\\n"));
      `;
      const crashed = await runChild(crashSource, { TEST_DIR: f.dir, CRASH_AT: stage });
      assert.equal(crashed.code, 42, `expected crash exit 42 for ${stage}, got ${crashed.code}: ${crashed.stderr}`);

      const recoverSource = `
        import { recoverAuthorityPublicationV1, openPublishedAuthorityInventoryV1 } from ${JSON.stringify(JOURNAL_URL)};
        ${childBootstrapSnippet()}
        const fx = openFixture(process.env.TEST_DIR);
        const rec = recoverAuthorityPublicationV1(fx.reader);
        const opened = openPublishedAuthorityInventoryV1(fx.reader);
        process.stdout.write(JSON.stringify({ rec: rec.record, opened: opened?.record ?? null }));
      `;
      const restarted = await runChild(recoverSource, { TEST_DIR: f.dir });
      assert.equal(restarted.code, 0, restarted.stderr);
      const parsed = JSON.parse(restarted.stdout);
      assert.deepEqual(parsed.rec, parsed.opened);
      if (stage === "current-pointer-rename-after") {
        assert.equal(parsed.rec.commit_id, "commit-2");
      } else {
        assert.equal(parsed.rec.publication_uid, old.publication_uid);
      }

      // Subsequent publish/replay after restart succeeds cleanly.
      const finalRes = f.publisher.commit(makeInput(f.registry, { commitId: "commit-2", prior: old, deltaText: "# One v2\n\n## A\n" }));
      assert.ok(["published", "replayed"].includes(finalRes.status));
      assert.equal(openPublishedAuthorityInventoryV1(f.reader).record.commit_id, "commit-2");
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }
});

// ---------------------------------------------------------------------------
// Case 4: Concurrent independent-process readers during pointer advance
// ---------------------------------------------------------------------------
test("Case 4: concurrent independent readers during pointer advance observe only complete publications", async () => {
  const dir = mkdtempSync(join(tmpdir(), "spkc-p3-c4-"));
  const tracker = createChildTracker();
  try {
    const f = createFixture(dir);
    const stopFlag = join(f.dir, "stop.flag");
    const readerReadyPrefix = join(f.dir, "reader-ready-");

    const readerSource = `
      import { existsSync, writeFileSync } from "node:fs";
      import { openPublishedAuthorityInventoryV1, recoverAuthorityPublicationV1 } from ${JSON.stringify(JOURNAL_URL)};
      ${childBootstrapSnippet()}
      const fx = openFixture(process.env.TEST_DIR);
      writeFileSync(process.env.READY_FILE, "ready");
      const seen = new Set();
      while (!existsSync(process.env.STOP_FLAG)) {
        const opened = openPublishedAuthorityInventoryV1(fx.reader);
        if (opened === null) {
          seen.add("null");
        } else {
          if (opened.inventory.schema !== "spipe-target-inventory-v1") throw new Error("bad inventory schema");
          if (opened.authority.schema !== "spipe-authority-manifest-v1") throw new Error("bad authority schema");
          if (opened.authority.inventory_manifest_digest !== opened.record.inventory_manifest_digest) throw new Error("mixed digest");
          seen.add(opened.record.commit_id + ":" + opened.record.publication_uid);
        }
        const rec = recoverAuthorityPublicationV1(fx.reader);
        if (rec.record !== null && !seen.has(rec.record.commit_id + ":" + rec.record.publication_uid)) {
          seen.add(rec.record.commit_id + ":" + rec.record.publication_uid);
        }
      }
      process.stdout.write(JSON.stringify([...seen]));
    `;

    const readers = [];
    for (let i = 0; i < 3; i += 1) {
      readers.push(runChild(readerSource, {
        TEST_DIR: f.dir,
        STOP_FLAG: stopFlag,
        READY_FILE: `${readerReadyPrefix}${i}`
      }, { tracker }));
    }
    for (let i = 0; i < 3; i += 1) await waitForFile(`${readerReadyPrefix}${i}`);

    const writerSource = `
      ${childBootstrapSnippet()}
      const fx = openFixture(process.env.TEST_DIR);
      const r1 = fx.publisher.commit(buildInput(fx.registry, "commit-1", null, "# v1\\n")).record;
      const r2 = fx.publisher.commit(buildInput(fx.registry, "commit-2", r1, "# v2\\n")).record;
      const r3 = fx.publisher.commit(buildInput(fx.registry, "commit-3", r2, "# v3\\n")).record;
      process.stdout.write(JSON.stringify([r1, r2, r3]));
    `;
    const writer = await runChild(writerSource, { TEST_DIR: f.dir }, { tracker });
    assert.equal(writer.code, 0, writer.stderr);
    const committed = JSON.parse(writer.stdout);
    const validTokens = new Set(["null", ...committed.map((r) => `${r.commit_id}:${r.publication_uid}`)]);

    writeFileSync(stopFlag, "stop");
    const readerResults = await Promise.all(readers);
    for (const r of readerResults) {
      assert.equal(r.code, 0, `reader failed: ${r.stderr}`);
      const seen = JSON.parse(r.stdout);
      assert.ok(seen.length > 0);
      for (const token of seen) {
        assert.equal(validTokens.has(token), true, `unexpected observed state: ${token}`);
      }
    }
  } finally {
    tracker.killAll();
    rmSync(dir, { recursive: true, force: true });
  }
});

// ---------------------------------------------------------------------------
// Case 5: Equal replay validates current pointer + record + objects;
//         corrupt, absent, redirected, or mismatched pointer state denies
// ---------------------------------------------------------------------------
test("Case 5: equal replay validates persisted pointer/record/objects and rejects corrupt/absent/redirected/mismatched state", () => {
  const dir = mkdtempSync(join(tmpdir(), "spkc-p3-c5-"));
  try {
    const f = createFixture(dir);
    const req1 = makeInput(f.registry, { commitId: "commit-1" });
    const pub1 = f.publisher.commit(req1);
    assert.equal(pub1.status, "published");
    assert.equal(f.publisher.commit(req1).status, "replayed");

    const currentPath = join(f.journalRoot, "current.sdn");
    const origCurrentBytes = readFileSync(currentPath);

    // 1. Corrupt current.sdn JSON
    writeFileSync(currentPath, "{corrupt");
    assert.throws(() => f.publisher.commit(req1), /SPK803/);
    assert.throws(() => openPublishedAuthorityInventoryV1(f.reader), /SPK803/);

    // 2. Non-canonical formatting on current.sdn
    writeFileSync(currentPath, JSON.stringify(pub1.record, null, 2));
    assert.throws(() => f.publisher.commit(req1), /SPK803|not canonical/);

    // Restore valid current.sdn
    writeFileSync(currentPath, origCurrentBytes);
    assert.equal(f.publisher.commit(req1).status, "replayed");

    // 3. Corrupt record file
    const recordPath = join(f.journalRoot, "records", `${pub1.record.publication_uid}.sdn`);
    const origRecordBytes = readFileSync(recordPath);
    writeFileSync(recordPath, "{tampered}\n");
    assert.throws(() => f.publisher.commit(req1), /SPK803/);
    writeFileSync(recordPath, origRecordBytes);

    // 4. Missing object file
    const invObjPath = join(f.journalRoot, "objects", pub1.record.inventory_manifest_digest.slice(7));
    const origInvBytes = readFileSync(invObjPath);
    unlinkSync(invObjPath);
    assert.throws(() => f.publisher.commit(req1), /SPK803/);
    writeFileSync(invObjPath, origInvBytes);

    // 5. Redirected current.sdn pointing to another worktree's record
    const otherDir = mkdtempSync(join(tmpdir(), "spkc-p3-c5-other-"));
    try {
      const otherWt = "W-01K3R8G3N70ZMT43W6QJ7YHX99";
      const otherReg = new WorkspaceRegistry({ workspaceUid: W, root: realpathSync(otherDir) });
      otherReg.registerProject({ projectUid: P1, key: "one", root: realpathSync(otherDir), revision: "rev-1" });
      otherReg.registerProject({ projectUid: P2, key: "two", root: realpathSync(otherDir), revision: "rev-1" });
      otherReg.registerWorktree({ worktree_uid: otherWt, project_uid: P1, root: realpathSync(otherDir), revision_id: "rev-1" });
      const otherStore = new ImmutableSnapshotStore({ cacheRoot: realpathSync(otherDir), repositoryId: "p3-test" });
      const otherPub = new KnowledgeCompilerCommitPublisherV1({ registry: otherReg, snapshotStore: otherStore });
      const reqOther = { ...makeInput(otherReg, { commitId: "commit-other" }), worktreeUid: otherWt };
      const pubOther = otherPub.commit(reqOther);
      const otherCurrentPath = join(realpathSync(otherDir), "worktrees", otherWt, "authority-publications", "current.sdn");
      writeFileSync(currentPath, readFileSync(otherCurrentPath));
      assert.throws(() => f.publisher.commit(req1), /SPK803|worktree mismatch/);
      assert.throws(() => openPublishedAuthorityInventoryV1(f.reader), /SPK803|worktree mismatch/);

      // Optional symlink redirection check (skip if host forbids unprivileged symlinks)
      unlinkSync(currentPath);
      try {
        symlinkSync(otherCurrentPath, currentPath);
        assert.throws(() => f.publisher.commit(req1), /SPK803|not a regular file/);
        unlinkSync(currentPath);
      } catch (err) {
        if (err?.code !== "EPERM") throw err;
      }

      // 6. Absent current.sdn when non-null expected publication UID is requested
      assert.throws(
        () => f.publisher.commit(makeInput(f.registry, { commitId: "commit-2", prior: pub1.record })),
        /SPK901|compare-and-swap/
      );

      // 7. Mismatched current.sdn (head is commit-1, caller expects pubOther)
      writeFileSync(currentPath, origCurrentBytes);
      assert.throws(
        () => f.publisher.commit(makeInput(f.registry, { commitId: "commit-2", prior: pubOther.record })),
        /SPK901|compare-and-swap/
      );
    } finally {
      rmSync(otherDir, { recursive: true, force: true });
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

// ---------------------------------------------------------------------------
// Case 6: Altered record scope, publicationUid, schema/version, extra field,
//         or canonical input bytes rejected before projection or pointer advance
// ---------------------------------------------------------------------------
test("Case 6: altered scope, publicationUid, schema/version, extra field, or canonical input bytes rejected", () => {
  const dir = mkdtempSync(join(tmpdir(), "spkc-p3-c6-"));
  try {
    const f = createFixture(dir);
    const req1 = makeInput(f.registry, { commitId: "commit-1" });
    const pub1 = f.publisher.commit(req1).record;
    const currentPath = join(f.journalRoot, "current.sdn");
    const recordPath = join(f.journalRoot, "records", `${pub1.publication_uid}.sdn`);
    const origBytes = readFileSync(currentPath);

    // Tampered persisted bytes must fail closed before projection.
    const tamperCases = [
      { ...pub1, replay_scope_digest: "sha256:" + "f".repeat(64) },
      { ...pub1, publication_uid: "app1-" + "f".repeat(32) },
      { ...pub1, schema: "spipe-wrong-schema" },
      { ...pub1, schema_version: 2 },
      { ...pub1, extra_field: "tamper" },
      { ...pub1, replay_envelope_digest: "sha256:" + "e".repeat(64) }
    ];
    for (const bad of tamperCases) {
      const badBytes = Buffer.from(`${canonicalJson(bad)}\n`, "utf8");
      writeFileSync(currentPath, badBytes);
      writeFileSync(recordPath, badBytes);
      assert.throws(() => openPublishedAuthorityInventoryV1(f.reader), /SPK803|schema|mismatch|closed/);
      assert.throws(() => recoverAuthorityPublicationV1(f.reader), /SPK803|schema|mismatch|closed/);
    }

    // Restore valid head.
    writeFileSync(currentPath, origBytes);
    writeFileSync(recordPath, origBytes);
    assert.equal(openPublishedAuthorityInventoryV1(f.reader).record.publication_uid, pub1.publication_uid);

    // Altered canonical input, revision, or expected publication identity under same commitId denied before pointer advance.
    assert.throws(() => f.publisher.commit(makeInput(f.registry, { commitId: "commit-1", deltaText: "# Altered\n" })), /SPK901|replay conflict/);
    assert.throws(() => f.publisher.commit(makeInput(f.registry, { commitId: "commit-1", revisionId: "rev-altered" })), /stale/);
    assert.throws(() => f.publisher.commit(makeInput(f.registry, { commitId: "commit-1", prior: pub1 })), /SPK901|replay conflict/);
    assert.equal(openPublishedAuthorityInventoryV1(f.reader).record.publication_uid, pub1.publication_uid);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

// ---------------------------------------------------------------------------
// Case 7: Two independent publishers contend for CAS; stale reclaimer cannot
//         delete replacement receipt/lock; SIGKILL owner reclaimed safely
// ---------------------------------------------------------------------------
test("Case 7: concurrent CAS contention, replacement-safe stale reclaimer, and SIGKILL owner recovery", async () => {
  // Part A: Two independent publisher processes contend for CAS from commit-1
  const dirA = mkdtempSync(join(tmpdir(), "spkc-p3-c7a-"));
  const trackerA = createChildTracker();
  try {
    const f = createFixture(dirA);
    const base = f.publisher.commit(makeInput(f.registry, { commitId: "commit-1" })).record;
    const barrier = join(f.dir, "cas-barrier");
    mkdirSync(barrier);

    const contenderSource = `
      import { existsSync, writeFileSync } from "node:fs";
      ${childBootstrapSnippet()}
      const fx = openFixture(process.env.TEST_DIR);
      const prior = ${JSON.stringify(base)};
      const bridge = fx.publisher.prepareAuthorityBridgeV1(buildInput(fx.registry, process.env.COMMIT_ID, prior, process.env.DELTA));
      writeFileSync(process.env.BARRIER + "/" + process.env.NAME + ".ready", "1");
      while (!existsSync(process.env.BARRIER + "/go")) {
        Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 2);
      }
      const { stageAndPublishV1 } = await import(${JSON.stringify(JOURNAL_URL)});
      try {
        const res = stageAndPublishV1(bridge);
        process.stdout.write(JSON.stringify({ ok: true, status: res.status, uid: res.record.publication_uid }));
      } catch (err) {
        process.stdout.write(JSON.stringify({ ok: false, msg: err.message }));
      }
    `;

    const pLeft = runChild(contenderSource, { TEST_DIR: f.dir, BARRIER: barrier, NAME: "left", COMMIT_ID: "commit-2a", DELTA: "# Left\n" }, { tracker: trackerA });
    const pRight = runChild(contenderSource, { TEST_DIR: f.dir, BARRIER: barrier, NAME: "right", COMMIT_ID: "commit-2b", DELTA: "# Right\n" }, { tracker: trackerA });
    await waitForFile(join(barrier, "left.ready"));
    await waitForFile(join(barrier, "right.ready"));
    writeFileSync(join(barrier, "go"), "go");

    const [resL, resR] = await Promise.all([pLeft, pRight]);
    assert.equal(resL.code, 0, resL.stderr);
    assert.equal(resR.code, 0, resR.stderr);
    const left = JSON.parse(resL.stdout);
    const right = JSON.parse(resR.stdout);
    assert.equal(Number(left.ok) + Number(right.ok), 1, "exactly one contender must win CAS");
    const loser = left.ok ? right : left;
    const winner = left.ok ? left : right;
    assert.match(loser.msg, /SPK901|compare-and-swap/);
    assert.equal(openPublishedAuthorityInventoryV1(f.reader).record.publication_uid, winner.uid);
    assert.equal(existsSync(join(f.journalRoot, "locks", "writer.lock")), false);
  } finally {
    trackerA.killAll();
    rmSync(dirA, { recursive: true, force: true });
  }

  // Part B: Stale reclaimer paused after validating Lock 1 cannot delete replacement Lock 2 / Receipt 2
  const dirB = mkdtempSync(join(tmpdir(), "spkc-p3-c7b-"));
  const trackerB = createChildTracker();
  try {
    const f = createFixture(dirB);
    const base = f.publisher.commit(makeInput(f.registry, { commitId: "commit-1" })).record;
    const locksDir = join(f.journalRoot, "locks");
    const receiptsDir = join(locksDir, "receipts");
    const deadNonce = "a".repeat(32);
    const deadReceipt = {
      schema: "spipe-authority-lock-receipt-v1",
      nonce: deadNonce,
      pid: 999_999,
      generation: 10,
      worktree_uid: WT,
      expected_publication_uid_or_null: base.publication_uid,
      expected_current_uid_or_null: base.publication_uid,
      expected_current_digest_or_null: contentHash(Buffer.from(`${canonicalJson(base)}\n`, "utf8")),
      target_publication_uid: "app1-" + "1".repeat(32)
    };
    const deadReceiptText = `${canonicalJson(deadReceipt)}\n`;
    const deadReceiptDigest = contentHash(Buffer.from(deadReceiptText, "utf8"));
    durableWriteRaw(join(receiptsDir, `${deadNonce}.receipt.sdn`), deadReceiptText);
    durableWriteRaw(join(locksDir, "writer.lock"), {
      schema: "spipe-authority-writer-lock-v1",
      nonce: deadNonce,
      pid: 999_999,
      generation: 10,
      receipt_digest: deadReceiptDigest,
      expected_current_uid_or_null: base.publication_uid,
      expected_current_digest_or_null: deadReceipt.expected_current_digest_or_null,
      target_publication_uid: deadReceipt.target_publication_uid
    });

    const barrier = join(f.dir, "replace-barrier");
    mkdirSync(barrier);

    // Delayed reclaimer pauses right after observing writer.lock, before unlink/reclaim proceeds.
    const delayedReclaimerSource = `
      import fs from "node:fs";
      import { syncBuiltinESMExports } from "node:module";
      const origRead = fs.readFileSync;
      let pausedOnce = false;
      fs.readFileSync = function (path, ...args) {
        const res = origRead.call(this, path, ...args);
        if (!pausedOnce && String(path).replaceAll("\\\\", "/").endsWith("/locks/writer.lock")) {
          pausedOnce = true;
          fs.writeFileSync(process.env.BARRIER + "/reclaimer.ready", "1");
          while (!fs.existsSync(process.env.BARRIER + "/reclaimer.go")) {
            Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 2);
          }
        }
        return res;
      };
      syncBuiltinESMExports();
      const { recoverAuthorityPublicationV1 } = await import(${JSON.stringify(JOURNAL_URL)});
      ${childBootstrapSnippet()}
      const fx = openFixture(process.env.TEST_DIR);
      const out = recoverAuthorityPublicationV1(fx.reader);
      process.stdout.write(JSON.stringify(out));
    `;

    const reclaimerProc = runChild(delayedReclaimerSource, { TEST_DIR: f.dir, BARRIER: barrier }, { tracker: trackerB });
    await waitForFile(join(barrier, "reclaimer.ready"));

    // While delayed reclaimer is paused, another process reclaims Lock 1 and holds Lock 2 live during publish.
    const replacementSource = `
      import fs from "node:fs";
      import { syncBuiltinESMExports } from "node:module";
      const origRename = fs.renameSync;
      let held = false;
      fs.renameSync = function (src, dst) {
        if (!held && String(dst).replaceAll("\\\\", "/").endsWith("/current.sdn")) {
          held = true;
          fs.writeFileSync(process.env.BARRIER + "/owner2.holding", "1");
          while (!fs.existsSync(process.env.BARRIER + "/owner2.release")) {
            Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 2);
          }
        }
        return origRename.call(this, src, dst);
      };
      syncBuiltinESMExports();
      ${childBootstrapSnippet()}
      const fx = openFixture(process.env.TEST_DIR);
      const prior = ${JSON.stringify(base)};
      const res = fx.publisher.commit(buildInput(fx.registry, "commit-2", prior, "# Replacement owner\\n"));
      process.stdout.write(JSON.stringify(res));
    `;
    const owner2Proc = runChild(replacementSource, { TEST_DIR: f.dir, BARRIER: barrier }, { tracker: trackerB });
    await waitForFile(join(barrier, "owner2.holding"));

    // Verify Lock 2 belongs to Owner 2 and let delayed reclaimer resume!
    const lock2Before = JSON.parse(readFileSync(join(locksDir, "writer.lock"), "utf8"));
    assert.notEqual(lock2Before.nonce, deadNonce);
    assert.ok(lock2Before.generation > 10);

    writeFileSync(join(barrier, "reclaimer.go"), "go");
    const reclaimerOut = await reclaimerProc;
    assert.equal(reclaimerOut.code, 0, reclaimerOut.stderr);
    const reclaimerJson = JSON.parse(reclaimerOut.stdout);
    assert.ok(["retry", "completed", "live_writer"].includes(reclaimerJson.retirement_status));

    // Lock 2 and Receipt 2 MUST still be intact!
    assert.equal(existsSync(join(locksDir, "writer.lock")), true);
    assert.equal(JSON.parse(readFileSync(join(locksDir, "writer.lock"), "utf8")).nonce, lock2Before.nonce);
    assert.equal(existsSync(join(receiptsDir, `${lock2Before.nonce}.receipt.sdn`)), true);

    // Let Owner 2 finish publishing.
    writeFileSync(join(barrier, "owner2.release"), "go");
    const owner2Out = await owner2Proc;
    assert.equal(owner2Out.code, 0, owner2Out.stderr);
    assert.equal(JSON.parse(owner2Out.stdout).status, "published");
    assert.equal(openPublishedAuthorityInventoryV1(f.reader).record.commit_id, "commit-2");
  } finally {
    trackerB.killAll();
    rmSync(dirB, { recursive: true, force: true });
  }

  // Part C: Real SIGKILL owner recovery in fresh process
  const dirC = mkdtempSync(join(tmpdir(), "spkc-p3-c7c-"));
  let childC = null;
  try {
    const f = createFixture(dirC);
    const base = f.publisher.commit(makeInput(f.registry, { commitId: "commit-1" })).record;
    const readyFile = join(f.dir, "owner-holding.ready");

    const sigkillOwnerSource = `
      import fs from "node:fs";
      import { syncBuiltinESMExports } from "node:module";
      const origRename = fs.renameSync;
      fs.renameSync = function (src, dst) {
        if (String(dst).replaceAll("\\\\", "/").endsWith("/current.sdn")) {
          fs.writeFileSync(process.env.READY_FILE, "holding");
          setInterval(() => {}, 1_000);
          Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 60_000);
        }
        return origRename.call(this, src, dst);
      };
      syncBuiltinESMExports();
      ${childBootstrapSnippet()}
      const fx = openFixture(process.env.TEST_DIR);
      fx.publisher.commit(buildInput(fx.registry, "commit-2", ${JSON.stringify(base)}, "# Before kill\\n"));
    `;

    childC = spawn(process.execPath, ["--input-type=module", "--eval", sigkillOwnerSource], {
      env: { ...process.env, TEST_DIR: f.dir, READY_FILE: readyFile },
      stdio: ["ignore", "pipe", "pipe"]
    });
    await waitForFile(readyFile);

    const lockPath = join(f.journalRoot, "locks", "writer.lock");
    const lockBeforeKill = JSON.parse(readFileSync(lockPath, "utf8"));
    const receiptPath = join(f.journalRoot, "locks", "receipts", `${lockBeforeKill.nonce}.receipt.sdn`);
    assert.equal(existsSync(receiptPath), true);
    const receiptBeforeKill = JSON.parse(readFileSync(receiptPath, "utf8"));
    assert.equal(receiptBeforeKill.pid, childC.pid);
    assert.equal(receiptBeforeKill.expected_current_uid_or_null, base.publication_uid);
    assert.ok(receiptBeforeKill.generation >= 1);

    childC.kill("SIGKILL");
    await new Promise((r) => childC.once("exit", r));
    childC = null;

    // Fresh process verifies stale receipt, recovers, and completes commit-2.
    const freshSource = `
      import { recoverAuthorityPublicationV1 } from ${JSON.stringify(JOURNAL_URL)};
      ${childBootstrapSnippet()}
      const fx = openFixture(process.env.TEST_DIR);
      const rec = recoverAuthorityPublicationV1(fx.reader);
      const pub = fx.publisher.commit(buildInput(fx.registry, "commit-2", ${JSON.stringify(base)}, "# Recovered\\n"));
      process.stdout.write(JSON.stringify({ rec, pub }));
    `;
    const fresh = await runChild(freshSource, { TEST_DIR: f.dir });
    assert.equal(fresh.code, 0, fresh.stderr);
    const out = JSON.parse(fresh.stdout);
    assert.equal(out.rec.retirement_status, "completed");
    assert.equal(out.rec.record.publication_uid, base.publication_uid);
    assert.equal(out.pub.status, "published");
    assert.equal(existsSync(lockPath), false);
    assert.equal(existsSync(receiptPath), false);
  } finally {
    if (childC) {
      try { childC.kill("SIGKILL"); } catch { /* ignore */ }
    }
    rmSync(dirC, { recursive: true, force: true });
  }
});

// ---------------------------------------------------------------------------
// Case 8: Deterministic independent-process barriers for competing stale-lock continuers
//         (a) after stale validation & before lock unlink
//         (b) after claim validation & before .retiring -> .done rename
// ---------------------------------------------------------------------------
test("Case 8a: competing stale-lock continuers paused before lock unlink return completed/retry without error", async () => {
  const dir = mkdtempSync(join(tmpdir(), "spkc-p3-c8a-"));
  const tracker = createChildTracker();
  try {
    const f = createFixture(dir);
    const base = f.publisher.commit(makeInput(f.registry, { commitId: "commit-1" })).record;
    const locksDir = join(f.journalRoot, "locks");
    const deadNonce = "b".repeat(32);
    const deadReceipt = {
      schema: "spipe-authority-lock-receipt-v1",
      nonce: deadNonce,
      pid: 999_998,
      generation: 3,
      worktree_uid: WT,
      expected_publication_uid_or_null: base.publication_uid,
      expected_current_uid_or_null: base.publication_uid,
      expected_current_digest_or_null: contentHash(Buffer.from(`${canonicalJson(base)}\n`, "utf8")),
      target_publication_uid: "app1-" + "2".repeat(32)
    };
    const deadReceiptText = `${canonicalJson(deadReceipt)}\n`;
    const deadReceiptDigest = contentHash(Buffer.from(deadReceiptText, "utf8"));
    durableWriteRaw(join(locksDir, "receipts", `${deadNonce}.receipt.sdn`), deadReceiptText);
    durableWriteRaw(join(locksDir, "writer.lock"), {
      schema: "spipe-authority-writer-lock-v1",
      nonce: deadNonce,
      pid: 999_998,
      generation: 3,
      receipt_digest: deadReceiptDigest,
      expected_current_uid_or_null: base.publication_uid,
      expected_current_digest_or_null: deadReceipt.expected_current_digest_or_null,
      target_publication_uid: deadReceipt.target_publication_uid
    });

    const barrier = join(f.dir, "c8a-barrier");
    mkdirSync(barrier);

    const continuerSource = `
      import fs from "node:fs";
      import { syncBuiltinESMExports } from "node:module";
      const origUnlink = fs.unlinkSync;
      let paused = false;
      fs.unlinkSync = function (path) {
        if (!paused && String(path).replaceAll("\\\\", "/").endsWith("/locks/writer.lock")) {
          paused = true;
          fs.writeFileSync(process.env.BARRIER + "/" + process.env.NAME + ".ready", "1");
          while (!fs.existsSync(process.env.BARRIER + "/" + process.env.NAME + ".go")) {
            Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 2);
          }
        }
        return origUnlink.call(this, path);
      };
      syncBuiltinESMExports();
      const { recoverAuthorityPublicationV1 } = await import(${JSON.stringify(JOURNAL_URL)});
      ${childBootstrapSnippet()}
      const fx = openFixture(process.env.TEST_DIR);
      const res = recoverAuthorityPublicationV1(fx.reader);
      process.stdout.write(JSON.stringify(res));
    `;

    const c1 = runChild(continuerSource, { TEST_DIR: f.dir, BARRIER: barrier, NAME: "c1" }, { tracker });
    const c2 = runChild(continuerSource, { TEST_DIR: f.dir, BARRIER: barrier, NAME: "c2" }, { tracker });
    await waitForFile(join(barrier, "c1.ready"));
    await waitForFile(join(barrier, "c2.ready"));

    writeFileSync(join(barrier, "c1.go"), "go");
    const r1 = await c1;
    assert.equal(r1.code, 0, r1.stderr);
    const out1 = JSON.parse(r1.stdout);
    assert.equal(out1.retirement_status, "completed");

    writeFileSync(join(barrier, "c2.go"), "go");
    const r2 = await c2;
    assert.equal(r2.code, 0, `loser threw unexpectedly: ${r2.stderr}`);
    const out2 = JSON.parse(r2.stdout);
    assert.ok(["completed", "retry"].includes(out2.retirement_status));
    assert.equal(out2.record.publication_uid, base.publication_uid);
    assert.equal(existsSync(join(locksDir, "writer.lock")), false);
    assert.equal(existsSync(join(locksDir, "claims", `${deadNonce}.3.done`)), true);
  } finally {
    tracker.killAll();
    rmSync(dir, { recursive: true, force: true });
  }
});

test("Case 8b: competing stale-lock continuers paused before .retiring -> .done rename return completed/retry", async () => {
  const dir = mkdtempSync(join(tmpdir(), "spkc-p3-c8b-"));
  const tracker = createChildTracker();
  try {
    const f = createFixture(dir);
    const base = f.publisher.commit(makeInput(f.registry, { commitId: "commit-1" })).record;
    const locksDir = join(f.journalRoot, "locks");
    const deadNonce = "c".repeat(32);
    const deadReceipt = {
      schema: "spipe-authority-lock-receipt-v1",
      nonce: deadNonce,
      pid: 999_997,
      generation: 4,
      worktree_uid: WT,
      expected_publication_uid_or_null: base.publication_uid,
      expected_current_uid_or_null: base.publication_uid,
      expected_current_digest_or_null: contentHash(Buffer.from(`${canonicalJson(base)}\n`, "utf8")),
      target_publication_uid: "app1-" + "3".repeat(32)
    };
    const deadReceiptText = `${canonicalJson(deadReceipt)}\n`;
    const deadReceiptDigest = contentHash(Buffer.from(deadReceiptText, "utf8"));
    durableWriteRaw(join(locksDir, "receipts", `${deadNonce}.receipt.sdn`), deadReceiptText);
    durableWriteRaw(join(locksDir, "writer.lock"), {
      schema: "spipe-authority-writer-lock-v1",
      nonce: deadNonce,
      pid: 999_997,
      generation: 4,
      receipt_digest: deadReceiptDigest,
      expected_current_uid_or_null: base.publication_uid,
      expected_current_digest_or_null: deadReceipt.expected_current_digest_or_null,
      target_publication_uid: deadReceipt.target_publication_uid
    });

    const barrier = join(f.dir, "c8b-barrier");
    mkdirSync(barrier);

    const continuerSource = `
      import fs from "node:fs";
      import { syncBuiltinESMExports } from "node:module";
      const origRename = fs.renameSync;
      let paused = false;
      fs.renameSync = function (src, dst) {
        if (
          !paused &&
          String(src).replaceAll("\\\\", "/").endsWith("/claims/active.retiring") &&
          String(dst).replaceAll("\\\\", "/").endsWith(".done")
        ) {
          paused = true;
          fs.writeFileSync(process.env.BARRIER + "/" + process.env.NAME + ".ready", "1");
          while (!fs.existsSync(process.env.BARRIER + "/" + process.env.NAME + ".go")) {
            Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 2);
          }
        }
        return origRename.call(this, src, dst);
      };
      syncBuiltinESMExports();
      const { recoverAuthorityPublicationV1 } = await import(${JSON.stringify(JOURNAL_URL)});
      ${childBootstrapSnippet()}
      const fx = openFixture(process.env.TEST_DIR);
      const res = recoverAuthorityPublicationV1(fx.reader);
      process.stdout.write(JSON.stringify(res));
    `;

    // Start c1 first so it creates active.retiring, unlinks writer.lock, and pauses right before .retiring -> .done.
    const c1 = runChild(continuerSource, { TEST_DIR: f.dir, BARRIER: barrier, NAME: "c1" }, { tracker });
    await waitForFile(join(barrier, "c1.ready"));

    // Start c2: observes active.retiring for the same dead lock and pauses right before .retiring -> .done.
    const c2 = runChild(continuerSource, { TEST_DIR: f.dir, BARRIER: barrier, NAME: "c2" }, { tracker });
    await waitForFile(join(barrier, "c2.ready"));

    writeFileSync(join(barrier, "c1.go"), "go");
    const r1 = await c1;
    assert.equal(r1.code, 0, r1.stderr);
    assert.equal(JSON.parse(r1.stdout).retirement_status, "completed");

    writeFileSync(join(barrier, "c2.go"), "go");
    const r2 = await c2;
    assert.equal(r2.code, 0, `loser threw unexpectedly: ${r2.stderr}`);
    const out2 = JSON.parse(r2.stdout);
    assert.ok(["completed", "retry"].includes(out2.retirement_status));
    assert.equal(out2.record.publication_uid, base.publication_uid);
    assert.equal(existsSync(join(locksDir, "claims", `${deadNonce}.4.done`)), true);
    assert.equal(existsSync(join(locksDir, "claims", "active.retiring")), false);
  } finally {
    tracker.killAll();
    rmSync(dir, { recursive: true, force: true });
  }
});

// ---------------------------------------------------------------------------
// Case 9: Two-cleaner + recreator ABA barrier on orphan claim path
// ---------------------------------------------------------------------------
test("Case 9: ABA-safe orphan-claim cleaner loses cleanly to recreator without mutating recreated claim or receipt", async () => {
  const dir = mkdtempSync(join(tmpdir(), "spkc-p3-c9-"));
  const tracker = createChildTracker();
  try {
    const f = createFixture(dir);
    const base = f.publisher.commit(makeInput(f.registry, { commitId: "commit-1" })).record;
    const locksDir = join(f.journalRoot, "locks");
    const claimsDir = join(locksDir, "claims");
    const receiptsDir = join(locksDir, "receipts");
    const activeClaimPath = join(claimsDir, "active.retiring");

    const nonceA = "d".repeat(32);
    const receiptA = {
      schema: "spipe-authority-lock-receipt-v1",
      nonce: nonceA,
      pid: 999_991,
      generation: 5,
      worktree_uid: WT,
      expected_publication_uid_or_null: base.publication_uid,
      expected_current_uid_or_null: base.publication_uid,
      expected_current_digest_or_null: contentHash(Buffer.from(`${canonicalJson(base)}\n`, "utf8")),
      target_publication_uid: "app1-" + "4".repeat(32)
    };
    const receiptAText = `${canonicalJson(receiptA)}\n`;
    const receiptADigest = contentHash(Buffer.from(receiptAText, "utf8"));
    durableWriteRaw(join(receiptsDir, `${nonceA}.receipt.sdn`), receiptAText);

    const claimA = {
      schema: "spipe-authority-retire-claim-v1",
      claim_nonce: "1".repeat(32),
      claimant_pid: 999_992,
      lock_nonce: nonceA,
      lock_pid: 999_991,
      lock_generation: 5,
      lock_dev: "1",
      lock_ino: "1001",
      receipt_digest: receiptADigest,
      expected_current_uid_or_null: base.publication_uid,
      target_publication_uid: receiptA.target_publication_uid
    };
    durableWriteRaw(activeClaimPath, claimA);

    const barrier = join(f.dir, "c9-barrier");
    mkdirSync(barrier);

    // Each cleaner pauses right after its initial observation of active.retiring,
    // before exact-identity quarantine transition.
    const cleanerSource = `
      import fs from "node:fs";
      import { syncBuiltinESMExports } from "node:module";
      const origRead = fs.readFileSync;
      let paused = false;
      fs.readFileSync = function (path, ...args) {
        const res = origRead.call(this, path, ...args);
        if (!paused && String(path).replaceAll("\\\\", "/").endsWith("/claims/active.retiring")) {
          paused = true;
          fs.writeFileSync(process.env.BARRIER + "/" + process.env.NAME + ".ready", "1");
          while (!fs.existsSync(process.env.BARRIER + "/" + process.env.NAME + ".go")) {
            Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 2);
          }
        }
        return res;
      };
      syncBuiltinESMExports();
      const { recoverAuthorityPublicationV1 } = await import(${JSON.stringify(JOURNAL_URL)});
      ${childBootstrapSnippet()}
      const fx = openFixture(process.env.TEST_DIR);
      const res = recoverAuthorityPublicationV1(fx.reader);
      process.stdout.write(JSON.stringify(res));
    `;

    const cl1 = runChild(cleanerSource, { TEST_DIR: f.dir, BARRIER: barrier, NAME: "cl1" }, { tracker });
    const cl2 = runChild(cleanerSource, { TEST_DIR: f.dir, BARRIER: barrier, NAME: "cl2" }, { tracker });
    await waitForFile(join(barrier, "cl1.ready"));
    await waitForFile(join(barrier, "cl2.ready"));

    // Release Cleaner 1: moves claimA to quarantine, revalidates, unlinks quarantine.
    writeFileSync(join(barrier, "cl1.go"), "go");
    const r1 = await cl1;
    assert.equal(r1.code, 0, r1.stderr);
    assert.equal(JSON.parse(r1.stdout).retirement_status, "completed");
    assert.equal(existsSync(activeClaimPath), false);

    // Before Cleaner 2 resumes, a recreator process installs a new valid claimB + receiptB at active.retiring.
    const nonceB = "e".repeat(32);
    const recreatorSource = `
      import { writeFileSync } from "node:fs";
      import { join } from "node:path";
      import { canonicalJson, contentHash } from ${JSON.stringify(CANONICAL_URL)};
      const base = ${JSON.stringify(base)};
      const receiptB = {
        schema: "spipe-authority-lock-receipt-v1",
        nonce: ${JSON.stringify(nonceB)},
        pid: 999_993,
        generation: 6,
        worktree_uid: ${JSON.stringify(WT)},
        expected_publication_uid_or_null: base.publication_uid,
        expected_current_uid_or_null: base.publication_uid,
        expected_current_digest_or_null: contentHash(Buffer.from(canonicalJson(base) + "\\n", "utf8")),
        target_publication_uid: "app1-" + "5".repeat(32)
      };
      const receiptBText = canonicalJson(receiptB) + "\\n";
      const receiptBDigest = contentHash(Buffer.from(receiptBText, "utf8"));
      writeFileSync(join(process.env.RECEIPTS_DIR, ${JSON.stringify(nonceB)} + ".receipt.sdn"), receiptBText, "utf8");
      const claimB = {
        schema: "spipe-authority-retire-claim-v1",
        claim_nonce: "2".repeat(32),
        claimant_pid: 999_994,
        lock_nonce: ${JSON.stringify(nonceB)},
        lock_pid: 999_993,
        lock_generation: 6,
        lock_dev: "1",
        lock_ino: "2002",
        receipt_digest: receiptBDigest,
        expected_current_uid_or_null: base.publication_uid,
        target_publication_uid: receiptB.target_publication_uid
      };
      writeFileSync(process.env.ACTIVE_CLAIM_PATH, canonicalJson(claimB) + "\\n", "utf8");
      process.stdout.write(JSON.stringify({ receiptBText, claimB }));
    `;
    const recreator = await runChild(recreatorSource, {
      RECEIPTS_DIR: receiptsDir,
      ACTIVE_CLAIM_PATH: activeClaimPath
    }, { tracker });
    assert.equal(recreator.code, 0, recreator.stderr);
    const { receiptBText, claimB } = JSON.parse(recreator.stdout);
    const claimBStatBefore = lstatSync(activeClaimPath);

    // Release delayed Cleaner 2: must observe changed identity, return retry/completed,
    // and NEVER unlink, rename, or mutate claimB or receiptB.
    writeFileSync(join(barrier, "cl2.go"), "go");
    const r2 = await cl2;
    assert.equal(r2.code, 0, `delayed cleaner threw: ${r2.stderr}`);
    const out2 = JSON.parse(r2.stdout);
    assert.ok(["retry", "completed"].includes(out2.retirement_status));
    assert.equal(out2.record.publication_uid, base.publication_uid);

    // Verify recreated claimB and receiptB remain readable, byte-exact, and authority-valid!
    assert.equal(existsSync(activeClaimPath), true);
    const claimBStatAfter = lstatSync(activeClaimPath);
    assert.equal(claimBStatAfter.ino, claimBStatBefore.ino);
    assert.deepEqual(JSON.parse(readFileSync(activeClaimPath, "utf8")), claimB);
    const receiptBPath = join(receiptsDir, `${nonceB}.receipt.sdn`);
    assert.equal(existsSync(receiptBPath), true);
    assert.equal(readFileSync(receiptBPath, "utf8"), receiptBText);
  } finally {
    tracker.killAll();
    rmSync(dir, { recursive: true, force: true });
  }
});
