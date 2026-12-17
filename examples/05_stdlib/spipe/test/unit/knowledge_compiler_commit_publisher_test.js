import assert from "node:assert/strict";
import test from "node:test";
import fs, { mkdtempSync, realpathSync, rmSync } from "node:fs";
import { syncBuiltinESMExports } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { WorkspaceRegistry } from "../../src/workspace/registry.js";
import { ImmutableSnapshotStore } from "../../src/storage/snapshot_store.js";
import {
  openPublishedAuthorityInventoryV1,
  recoverAuthorityPublicationV1,
  stageAndPublishV1
} from "../../src/storage/authority_publication_journal.js";
import { KnowledgeCompilerCommitPublisherV1 } from "../../src/core/knowledge_compiler_commit_publisher.js";
import { canonicalJson, contentHash } from "../../src/storage/canonical.js";

const ID = "01K3R8G3N70ZMT43W6QJ7YHX4P";
const W = `W-${ID}`, WT = W, P1 = `P-${ID}`, P2 = "P-01K3R8G3N70ZMT43W6QJ7YHX4Q";

function root(dir) {
  const canonicalDir = realpathSync(dir);
  const registry = new WorkspaceRegistry({ workspaceUid: W, root: canonicalDir });
  registry.registerProject({ projectUid: P1, key: "one", root: canonicalDir, revision: "rev-1" });
  registry.registerProject({ projectUid: P2, key: "two", root: canonicalDir, revision: "rev-1" });
  registry.registerWorktree({ worktree_uid: WT, project_uid: P1, root: canonicalDir, revision_id: "rev-1" });
  const snapshots = new ImmutableSnapshotStore({ cacheRoot: canonicalDir, repositoryId: "commit-test" });
  const reader = { registry, snapshotStore: snapshots, worktreeUid: WT };
  return {
    registry,
    snapshots,
    reader,
    publisher: new KnowledgeCompilerCommitPublisherV1({ registry, snapshotStore: snapshots })
  };
}

function nextInput(registry, prior) {
  return {
    ...input(registry, [
      { project_uid: P1, path: "doc/one.md", content: "# One revised\n\n## A\n" },
      { project_uid: P2, path: "doc/two.md", content: "# Two\n\n## B\n" }
    ]),
    commitId: "commit-2",
    expectedBaseSnapshotUidOrNull: prior.base_snapshot_uid,
    expectedPublicationUidOrNull: prior.publication_uid
  };
}

function input(registry, changes = null) {
  return {
    commitId: "commit-1",
    workspaceUid: W,
    projectUidOrNull: P1,
    worktreeUid: WT,
    revisionId: "rev-1",
    expectedRegistryRevisionId: contentHash(canonicalJson(registry.toRecord())),
    expectedBaseSnapshotUidOrNull: null,
    expectedPublicationUidOrNull: null,
    inputDeltas: changes ?? [
      { project_uid: P1, path: "doc/one.md", content: "# One\n\n## A\n" },
      { project_uid: P2, path: "doc/two.md", content: "# Two\n\n## B\n" }
    ]
  };
}

test("W5A-25/26 publishes one branded all-and-only dual-snapshot inventory and replays exactly", () => {
  const dir = mkdtempSync(join(tmpdir(), "spkc-publisher-"));
  try {
    const state = root(dir);
    const request = input(state.registry);
    const first = state.publisher.commit(request);
    assert.equal(first.status, "published");
    assert.equal(first.build.projects.length, 2);
    assert.deepEqual(first.build.aggregate.contributors.map((x) => x.project_uid), [P1, P2].sort());
    const opened = openPublishedAuthorityInventoryV1(state.reader);
    assert.equal(opened.record.publication_uid, first.record.publication_uid);
    assert.equal(opened.inventory.schema, "spipe-target-inventory-v1");
    assert.equal(opened.authority.schema, "spipe-authority-manifest-v1");
    assert.equal(state.publisher.commit(request).status, "replayed");
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("W5A-27/29 rejects incomplete contributors (no untrusted carry-forward) and stale or altered replay before publication", () => {
  const dir = mkdtempSync(join(tmpdir(), "spkc-publisher-"));
  try {
    const state = root(dir);
    assert.throws(
      () => state.publisher.commit(input(state.registry, [{ project_uid: P1, path: "x.md", content: "# X" }])),
      /all-and-only/
    );
    const request = input(state.registry);
    const first = state.publisher.commit(request);
    assert.throws(() => state.publisher.commit({ ...request, revisionId: "rev-2" }), /stale|altered|tuple/);
    assert.equal(recoverAuthorityPublicationV1(state.reader).record.publication_uid, first.record.publication_uid);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("W5A-28/30 journal exposes only complete current records and rejects substitution", () => {
  const dir = mkdtempSync(join(tmpdir(), "spkc-publisher-"));
  try {
    const state = root(dir);
    const first = state.publisher.commit(input(state.registry));
    assert.deepEqual(recoverAuthorityPublicationV1(state.reader).record, first.record);
    assert.throws(() => stageAndPublishV1({ ...first.record, revision_id: "substituted" }), /bridge|unbranded/);
    assert.throws(() => state.publisher.commit({ ...input(state.registry), revisionId: "substituted" }), /stale|altered|tuple/);
    assert.deepEqual(openPublishedAuthorityInventoryV1(state.reader).record, first.record);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("W5A-28 fault schedule: every staging/durability/CAS/ack boundary exposes only complete old or new records", () => {
  const boundaries = [
    "object-stage", "object-write", "object-file-fsync", "object-rename",
    "publication-record-stage", "publication-record-write", "publication-record-file-fsync", "publication-record-rename",
    "current-pointer-stage", "current-pointer-write", "current-pointer-file-fsync", "current-pointer-rename"
  ];
  const origOpenSync = fs.openSync;
  const origWriteFileSync = fs.writeFileSync;
  const origFsyncSync = fs.fsyncSync;
  const origRenameSync = fs.renameSync;

  for (const boundary of boundaries) {
    const dir = mkdtempSync(join(tmpdir(), "spkc-publisher-fault-"));
    try {
      const initial = root(dir);
      const old = initial.publisher.commit(input(initial.registry)).record;
      const reads = [];
      const crashing = root(dir);
      const fdKinds = new Map();
      let armed = true;

      const classifyPath = (p) => {
        const s = String(p).replaceAll("\\", "/");
        if (s.includes("/objects/") && s.includes(".tmp-")) return "object";
        if (s.includes("/records/") && s.includes(".tmp-")) return "publication-record";
        if (s.includes("/current.sdn.tmp-")) return "current-pointer";
        return null;
      };

      const check = (at) => {
        if (!armed) return;
        const observed = recoverAuthorityPublicationV1(crashing.reader).record;
        if (observed !== null) reads.push(observed.publication_uid);
        if (at === boundary) {
          armed = false;
          throw new Error(`injected:${boundary}`);
        }
      };

      fs.openSync = function (path, flags, mode) {
        const kind = classifyPath(path);
        if (kind) check(`${kind}-stage`);
        const fd = origOpenSync.call(this, path, flags, mode);
        if (kind) fdKinds.set(fd, kind);
        return fd;
      };
      fs.writeFileSync = function (target, ...args) {
        const kind = typeof target === "number" ? fdKinds.get(target) : null;
        if (kind) check(`${kind}-write`);
        return origWriteFileSync.call(this, target, ...args);
      };
      fs.fsyncSync = function (fd) {
        const kind = fdKinds.get(fd);
        if (kind) check(`${kind}-file-fsync`);
        return origFsyncSync.call(this, fd);
      };
      fs.renameSync = function (src, dst) {
        const kind = classifyPath(src);
        if (kind) check(`${kind}-rename`);
        return origRenameSync.call(this, src, dst);
      };
      syncBuiltinESMExports();

      try {
        const request = nextInput(crashing.registry, old);
        assert.throws(() => crashing.publisher.commit(request), new RegExp(`injected:${boundary}`));
      } finally {
        armed = false;
        fs.openSync = origOpenSync;
        fs.writeFileSync = origWriteFileSync;
        fs.fsyncSync = origFsyncSync;
        fs.renameSync = origRenameSync;
        syncBuiltinESMExports();
      }

      const restarted = root(dir);
      const afterCrash = recoverAuthorityPublicationV1(restarted.reader).record;
      assert.ok(afterCrash === null || afterCrash.publication_uid === old.publication_uid || afterCrash.commit_id === "commit-2");
      const result = restarted.publisher.commit(nextInput(restarted.registry, old));
      const final = recoverAuthorityPublicationV1(restarted.reader).record;
      assert.ok(["published", "replayed"].includes(result.status));
      assert.equal(final.commit_id, "commit-2");
      assert.ok(reads.every((uid) => uid === old.publication_uid || uid === final.publication_uid));
    } finally {
      fs.openSync = origOpenSync;
      fs.writeFileSync = origWriteFileSync;
      fs.fsyncSync = origFsyncSync;
      fs.renameSync = origRenameSync;
      syncBuiltinESMExports();
      rmSync(dir, { recursive: true, force: true });
    }
  }
});
