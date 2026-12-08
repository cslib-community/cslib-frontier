# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Regression, parity, and adversarial hardening tests for `tools/viz/`."""

from __future__ import annotations

import datetime as dt
import io
import json
import os
import random
import re
import subprocess
import sys
import tempfile
import time
import unittest
from collections import Counter
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import build as viz_build  # noqa: E402
import history as h  # noqa: E402
import pages  # noqa: E402
import plots_lean  # noqa: E402
import prs  # noqa: E402
import site_data as sd  # noqa: E402
import streams  # noqa: E402


class _FakeBlobs:
    """Minimal `BlobCache` stand-in supporting `blobs[sha]` and `blobs.data`."""

    def __init__(self, data: dict[str, h.BlobInfo]):
        self.data = data

    def __getitem__(self, sha: str) -> h.BlobInfo:
        return self.data[sha]


def _make_history(commits: list[h.Commit], blobs: dict[str, h.BlobInfo],
                  repo: Path | None = None):
    """Build a lightweight fake `History` with `replay()`/`daily()`/`head()`."""
    obj = type("FakeHistory", (), {})()
    obj.commits = commits
    obj.blobs = _FakeBlobs(blobs)
    obj.repo = repo or Path("/nonexistent")
    obj.replay = h.History.replay.__get__(obj, type(obj))
    obj.daily = h.History.daily.__get__(obj, type(obj))
    obj.head = h.History.head.__get__(obj, type(obj))
    return obj


def _baseline_monotonic_streams_series(H):
    """Reference implementation of the original `streams.series` on monotonic histories."""
    if not H.commits:
        return [], []
    t0, t1 = H.commits[0].time, H.commits[-1].time
    start = t0 - t0 % streams.STEP + streams.STEP
    times = list(range(start, max(t1 + streams.STEP, start + 1), streams.STEP))
    code: dict[str, int] = {}
    sub_total: Counter = Counter()
    rows = []
    ci = 0
    for t in times:
        while ci < len(H.commits) and H.commits[ci].time <= t:
            for p, b in H.commits[ci].changes:
                if not h.is_library(p):
                    continue
                sb = h.subarea_of(p)
                sub_total[sb] -= code.pop(p, 0)
                if b:
                    code[p] = H.blobs[b].code
                    sub_total[sb] += code[p]
            ci += 1
        rows.append(dict(sub_total))
    return [dt.datetime.fromtimestamp(t, dt.timezone.utc) for t in times], rows


def _expected_head_subareas(H) -> dict[str, int]:
    """Replay every commit unconditionally to get exact HEAD sub-area line totals."""
    code: dict[str, int] = {}
    sub_total: Counter = Counter()
    for c in H.commits:
        for p, b in c.changes:
            if not h.is_library(p):
                continue
            sb = h.subarea_of(p)
            sub_total[sb] -= code.pop(p, 0)
            if b:
                code[p] = H.blobs[b].code
                sub_total[sb] += code[p]
    return dict(sub_total)


def _bfs_unused_imports(report: dict) -> dict[str, list[str]]:
    """Naive per-node BFS reference oracle for `plots_lean.unused_imports`."""
    g = report["moduleGraph"]
    names, imports, used = g["names"], g["imports"], g["used"]
    n = len(names)
    adj = [
        [d for d in imports[i] if isinstance(d, int) and not isinstance(d, bool) and 0 <= d < n]
        if i < len(imports)
        else []
        for i in range(n)
    ]
    reach: list[set[int]] = []
    for start in range(n):
        seen = {start}
        stack = [start]
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        reach.append(seen)
    declares = {m: sum(v["kinds"].values()) for m, v in report.get("modules", {}).items()}
    out: dict[str, list[str]] = {}
    for i in range(min(len(used), n, len(imports))):
        if declares.get(names[i], 1) == 0:
            continue
        imps = [
            j for j in dict.fromkeys(adj[i])
            if names[j] != "Init"
        ]
        used_set = {u for u in used[i] if isinstance(u, int) and not isinstance(u, bool) and 0 <= u < n}
        dead = [names[j] for j in imps if reach[j].isdisjoint(used_set)]
        if dead:
            out[names[i]] = dead
    return out


def _legacy_dag_unused_imports(report: dict) -> dict[str, list[str]]:
    """Original single-pass DFS algorithm, used only to verify exact parity on DAGs."""
    g = report["moduleGraph"]
    names, imports, used = g["names"], g["imports"], g["used"]
    n = len(names)
    closure = [0] * n
    state = [0] * n
    for root in range(n):
        if state[root]:
            continue
        stack = [(root, iter(imports[root]))]
        state[root] = 1
        while stack:
            node, it = stack[-1]
            nxt = next(it, None)
            if nxt is None:
                stack.pop()
                bits = 1 << node
                for d in imports[node]:
                    bits |= closure[d]
                closure[node] = bits
                state[node] = 2
            elif not state[nxt]:
                state[nxt] = 1
                stack.append((nxt, iter(imports[nxt])))
    out: dict[str, list[str]] = {}
    for i, imps in plots_lean._candidate_imports(report):
        used_bits = 0
        for u in used[i]:
            used_bits |= 1 << u
        dead = [names[j] for j in imps if not closure[j] & used_bits]
        if dead:
            out[names[i]] = dead
    return out


class StreamsOutOfOrderTests(unittest.TestCase):
    def test_out_of_order_future_commit_never_drops_subsequent_commits_or_head(self):
        t0 = 1795000000
        blobs = {
            "a": h.BlobInfo(12, 10, (), {}),
            "b": h.BlobInfo(24, 20, (), {}),
            "c": h.BlobInfo(36, 30, (), {}),
        }
        # Commit 1 jumps 10 buckets ahead of HEAD (commit 2), which used to stop replay early.
        commits = [
            h.Commit("1" * 40, t0, "x", "c0", [("CslibFrontier/Crypto/A/One.lean", "a")]),
            h.Commit("2" * 40, t0 + 10 * streams.STEP, "x", "c1",
                     [("CslibFrontier/Algorithms/B/Two.lean", "b")]),
            h.Commit("3" * 40, t0 + 2 * streams.STEP, "x", "c2",
                     [("CslibFrontier/Logics/C/Three.lean", "c")]),
        ]
        H = _make_history(commits, blobs)
        dates, rows = streams.series(H)
        self.assertGreater(len(dates), 0)
        self.assertEqual(len(dates), len(rows))
        self.assertEqual(rows[-1], _expected_head_subareas(H))
        self.assertEqual(rows[-1]["Crypto/A"], 10)
        self.assertEqual(rows[-1]["Algorithms/B"], 20)
        self.assertEqual(rows[-1]["Logics/C"], 30)

    def test_descending_and_past_dip_timestamps_preserve_head(self):
        t0 = 1795000000
        blobs = {
            "a": h.BlobInfo(10, 8, (), {}),
            "b": h.BlobInfo(20, 15, (), {}),
            "c": h.BlobInfo(30, 25, (), {}),
        }
        for times in (
            [t0 + 10 * streams.STEP, t0 + 2 * streams.STEP, t0],
            [t0 + 5 * streams.STEP, t0, t0 + 6 * streams.STEP],
            [t0, t0 + 3 * streams.STEP, t0 - 2 * streams.STEP],
        ):
            with self.subTest(times=times):
                commits = [
                    h.Commit("1" * 40, times[0], "x", "c0", [("CslibFrontier/Crypto/A/F.lean", "a")]),
                    h.Commit("2" * 40, times[1], "x", "c1", [("CslibFrontier/Crypto/A/F.lean", "b")]),
                    h.Commit("3" * 40, times[2], "x", "c2", [("CslibFrontier/Logics/B/G.lean", "c")]),
                ]
                H = _make_history(commits, blobs)
                dates, rows = streams.series(H)
                self.assertEqual(len(dates), len(rows))
                self.assertTrue(all(dates[i] < dates[i + 1] for i in range(len(dates) - 1)))
                self.assertEqual(rows[-1], _expected_head_subareas(H))

    def test_differential_fuzz_monotonic_parity_and_out_of_order_completeness(self):
        rng = random.Random(20261208)
        paths = [
            "CslibFrontier/Crypto/A/F1.lean",
            "CslibFrontier/Crypto/B/F2.lean",
            "CslibFrontier/Algorithms/Graph/F3.lean",
            "CslibFrontier/Logics/Core/F4.lean",
            "CslibFrontierTests/Test.lean",
        ]
        blobs = {f"b{i}": h.BlobInfo(i + 1, i, (), {}) for i in range(1, 30)}
        blob_keys = list(blobs)

        for trial in range(100):
            n = rng.randint(1, 20)
            base = 1795000000 + rng.randint(0, streams.STEP * 2)
            mono_times = sorted(base + rng.randint(0, 15 * streams.STEP) for _ in range(n))
            changes_per = [
                [(rng.choice(paths), rng.choice([None, rng.choice(blob_keys)]))
                 for _ in range(rng.randint(1, 3))]
                for _ in range(n)
            ]
            # Monotonic history: exact bit-for-bit parity with baseline.
            mono_commits = [
                h.Commit(f"{i:040x}", mono_times[i], "a", f"c{i}", changes_per[i])
                for i in range(n)
            ]
            H_mono = _make_history(mono_commits, blobs)
            self.assertEqual(streams.series(H_mono), _baseline_monotonic_streams_series(H_mono),
                             f"monotonic parity mismatch on trial {trial}")

            # Shuffled/out-of-order timestamps: HEAD is never dropped, dates strictly increase.
            ooo_times = list(mono_times)
            rng.shuffle(ooo_times)
            ooo_commits = [
                h.Commit(f"{i:040x}", ooo_times[i], "a", f"c{i}", changes_per[i])
                for i in range(n)
            ]
            H_ooo = _make_history(ooo_commits, blobs)
            dates, rows = streams.series(H_ooo)
            self.assertGreaterEqual(len(dates), 1)
            self.assertEqual(len(dates), len(rows))
            self.assertTrue(all(dates[i] < dates[i + 1] for i in range(len(dates) - 1)))
            self.assertEqual(rows[-1], _expected_head_subareas(H_ooo),
                             f"HEAD dropped on out-of-order trial {trial}")


class SiteDataAndPagesHardeningTests(unittest.TestCase):
    def test_empty_history_guards_in_site_data_and_pages(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            repo = root / "repo"
            repo.mkdir()
            out = root / "site"
            H_empty = _make_history([], {}, repo=repo)

            roll = sd.rolling(H_empty)
            self.assertEqual(set(roll), {"0", "1", "7", "commits"})
            self.assertEqual(roll["commits"], {"1": 0, "7": 0})
            self.assertEqual(roll["0"]["lib_code"], 0)
            self.assertEqual(roll["1"], roll["0"])
            self.assertEqual(roll["7"], roll["0"])

            ch = sd.changes(H_empty, 7)
            self.assertEqual(ch["days"], 7)
            self.assertEqual(ch["commits"], 0)
            self.assertEqual(ch["code"], 0)
            self.assertEqual(ch["added"], [])
            self.assertEqual(ch["recent"], [])

            self.assertEqual(sd.audit_daily(H_empty, []), {})
            self.assertEqual(sd.audit_daily(H_empty, ["2026-11-29"]), {})

            written = pages.build(out, H_empty, None, [], ["Growth"], "https://example.invalid/repo")
            self.assertTrue((out / "index.html").is_file())
            self.assertTrue((out / "search-index.json").is_file())
            self.assertGreaterEqual(len(written), 6)

            def _reject_nan(tok: str):
                raise ValueError(f"invalid JSON constant: {tok}")

            for p in written:
                if p.suffix == ".html":
                    m = re.search(r'<script id="data" type="application/json">(.*?)</script>',
                                  p.read_text(), re.S)
                    self.assertIsNotNone(m, p.name)
                    payload = json.loads(m.group(1), parse_constant=_reject_nan)
                    self.assertEqual(payload["meta"]["sha"], "")
                    self.assertEqual(payload["meta"]["time"], 0)
                elif p.suffix == ".json":
                    json.loads(p.read_text(), parse_constant=_reject_nan)

    def test_audit_daily_on_repo_with_audit_commits_but_no_lean_commits(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp) / "repo"
            repo.mkdir()
            env = {
                **os.environ,
                "GIT_AUTHOR_NAME": "t",
                "GIT_AUTHOR_EMAIL": "t@t",
                "GIT_COMMITTER_NAME": "t",
                "GIT_COMMITTER_EMAIL": "t@t",
                "GIT_AUTHOR_DATE": "2026-11-29T12:00:00Z",
                "GIT_COMMITTER_DATE": "2026-11-29T12:00:00Z",
            }
            subprocess.run(["git", "init", "-q"], cwd=repo, check=True, env=env)
            (repo / "results").mkdir()
            (repo / "results/arora-barak-2007.md").write_text(
                "# Arora-Barak\n\n## Chapter 1\n\n"
                "| Item | Status |\n|---|---|\n"
                "| 1.1 | **Covered** (`Cslib.A.b`) |\n"
            )
            subprocess.run(["git", "add", "."], cwd=repo, check=True, env=env)
            subprocess.run(["git", "commit", "-q", "-m", "audit only"], cwd=repo, check=True, env=env)
            H_empty = _make_history([], {}, repo=repo)
            res = sd.audit_daily(H_empty, ["2026-11-29"])
            self.assertEqual(res.get("arora-barak"), [1])
            self.assertEqual(res.get("arora-barak@1"), 0)
            self.assertEqual(res.get("arora-barak@7"), 0)

    def test_tokei_summary_valid_and_malformed_shapes(self):
        valid = {
            "tokei": "12.1.2",
            "head": "abc",
            "categories": [
                {"id": "lib", "label": "Library"},
                {"id": "tests", "label": "Tests"},
            ],
            "snapshots": [
                {"date": "2026-12-01", "commit": "aaa", "categories": {
                    "lib": {"code": 100, "comments": 10, "blanks": 5, "files": 2},
                }},
                {"date": "2026-12-02", "commit": "bbb", "categories": {
                    "lib": {"code": 150, "comments": 12, "blanks": 8, "files": 3},
                    "tests": {"code": 40, "comments": 4, "blanks": 2, "files": 1},
                }},
            ],
        }
        got = sd.tokei_summary(valid)
        self.assertIsNotNone(got)
        self.assertEqual(got["totals"], {"code": 190, "comments": 16, "blanks": 10, "lines": 216, "files": 4})
        self.assertEqual(got["delta_1d"]["code"], 90)
        self.assertEqual([c["id"] for c in got["categories"]], ["lib", "tests"])

        for bad in (
            None,
            [],
            "bad",
            {},
            {"snapshots": None},
            {"snapshots": "not-a-list"},
            {"snapshots": []},
            {"snapshots": [None]},
            {"snapshots": ["bad"]},
            {"snapshots": [{"categories": None}]},
            {"snapshots": [{"categories": []}]},
            {"snapshots": [{"categories": {"lib": "not-a-dict"}}]},
            {"snapshots": [{"categories": {"lib": None}}]},
        ):
            with self.subTest(bad=bad):
                self.assertIsNone(sd.tokei_summary(bad))

        # Malformed optional/nested fields degrade cleanly without crashing.
        degraded = sd.tokei_summary({
            "tokei": None,
            "categories": [{"id": ["unhashable"]}, {"id": "lib", "label": None}, "junk"],
            "snapshots": [
                None,
                {"date": None, "categories": {
                    "lib": {"code": float("nan"), "comments": "bad", "blanks": True, "files": "3"},
                    "broken": None,
                }},
            ],
        })
        self.assertIsNotNone(degraded)
        self.assertEqual(degraded["tokei"], "tokei")
        self.assertEqual(degraded["date"], "")
        self.assertEqual(degraded["totals"], {"code": 0, "comments": 0, "blanks": 0, "lines": 0, "files": 3})
        self.assertEqual(degraded["delta_1d"]["files"], 0)
        self.assertEqual(degraded["categories"][0]["label"], "lib")

        # Non-list top-level `categories` config must not raise TypeError.
        degraded2 = sd.tokei_summary({
            "categories": 123,
            "snapshots": [{"categories": {"lib": {"code": 7}}}],
        })
        self.assertIsNotNone(degraded2)
        self.assertEqual(degraded2["totals"]["code"], 7)

    def test_census_changes_valid_and_malformed_shapes(self):
        entries = [
            {"date": "2026-12-01", "sha": "a1", "by_area": {"Crypto": {"Theorems": 10, "Definitions": 3}},
             "results": ["r1"], "audit": {"ab": {"1.1": "Partial"}}},
            {"date": "2026-12-02", "sha": "b2", "by_area": {"Crypto": {"Theorems": 14, "Definitions": 5}},
             "results": ["r1", "r2"], "audit": {"ab": {"1.1": "Covered"}}},
        ]
        got = sd.census_changes(entries, {"r2": "Result Two"})
        self.assertEqual(got["theorems"], 4)
        self.assertEqual(got["definitions"], 2)
        self.assertEqual(got["results_added"], [["r2", "Result Two"]])
        self.assertEqual(got["results_removed"], [])
        self.assertEqual(got["audit"], [["ab", "1.1", "Partial", "Covered"]])

        for bad in (
            None,
            123,
            {},
            [],
            [entries[0]],
            [None, entries[1]],
            [entries[0], "bad"],
            [{"date": "d"}, {"date": "d2"}],
            [{"by_area": []}, {"by_area": {}}],
            [{"by_area": {}}, {"by_area": None}],
        ):
            with self.subTest(bad=bad):
                self.assertIsNone(sd.census_changes(bad, {}))

        # Partial corruption in nested fields degrades cleanly.
        degraded = sd.census_changes(
            [
                {"by_area": {"Crypto": {"Theorems": None}, "Bad": "oops"},
                 "results": ["r1", ["unhashable"], 7],
                 "audit": {"ab": None}},
                {"by_area": {"Crypto": {"Theorems": "5", "Definitions": float("inf")}},
                 "results": ["r1", "r2", {"bad": 1}],
                 "audit": {"ab": {"1.1": "Covered"}, "bad_book": "oops"}},
            ],
            None,
        )
        self.assertIsNotNone(degraded)
        self.assertEqual(degraded["since"], "")
        self.assertEqual(degraded["sha"], "")
        self.assertEqual(degraded["theorems"], 5)
        self.assertEqual(degraded["definitions"], 0)
        self.assertEqual(degraded["results_added"], [["r2", "r2"]])
        self.assertEqual(degraded["audit"], [["ab", "1.1", None, "Covered"]])

    def test_pages_json_rejects_nonfinite_floats(self):
        for bad in (
            float("nan"),
            float("inf"),
            float("-inf"),
            {"x": [1, 2.5, float("nan")]},
            {"nested": {"v": float("-inf")}},
        ):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                pages._json(bad)
        encoded = pages._json({"v": 3.25, "html": "</script><!--"})
        self.assertNotIn("<", encoded)
        self.assertEqual(json.loads(encoded), {"v": 3.25, "html": "</script><!--"})


class BuildAndPrsHardeningTests(unittest.TestCase):
    def test_load_lean_history_entries_degrades_on_malformed_files(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "lean-history.json"
            self.assertEqual(viz_build._load_lean_history_entries(p), [])

            for content in (
                "{not valid json",
                "[]",
                "{}",
                '{"entries": "not-a-list"}',
                '{"entries": [{"x": NaN}]}',
            ):
                p.write_text(content)
                err = io.StringIO()
                with redirect_stderr(err):
                    self.assertEqual(viz_build._load_lean_history_entries(p), [], content)
                self.assertIn("warning:", err.getvalue())

            p.write_text('{"entries": [{"date": "2026-12-01"}, "bad", null, {"date": "2026-12-02"}]}')
            self.assertEqual(
                viz_build._load_lean_history_entries(p),
                [{"date": "2026-12-01"}, {"date": "2026-12-02"}],
            )

    def test_build_main_rejects_malformed_json_inputs_cleanly(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            repo = root / "repo"
            repo.mkdir()
            H_empty = _make_history([], {}, repo=repo)
            out = root / "out"

            cases = [
                ("--agent-activity-json", "[]"),
                ("--agent-activity-json", "null"),
                ("--agent-activity-json", "{bad"),
                ("--agent-activity-json", '{"metric": "worker_ids", "x": NaN}'),
                ("--agent-activity-json", '{"metric": "wrong"}'),
                ("--prs-json", "{}"),
                ("--prs-json", "{bad"),
                ("--prs-json", "[NaN]"),
                ("--lean-census", "[]"),
                ("--lean-census", "{bad"),
                ("--lean-census", '{"modules": NaN}'),
                ("--stats-json", "{bad"),
                ("--stats-json", '{"snapshots": [NaN]}'),
            ]
            for flag, content in cases:
                with self.subTest(flag=flag, content=content):
                    bad_file = root / "bad.json"
                    bad_file.write_text(content)
                    err = io.StringIO()
                    out_buf = io.StringIO()
                    with patch.object(viz_build.h, "History", return_value=H_empty), \
                         redirect_stderr(err), redirect_stdout(out_buf):
                        with self.assertRaises(SystemExit) as cm:
                            viz_build.main(["--repo", str(repo), "--out", str(out), "--only",
                                            flag, str(bad_file)])
                    self.assertEqual(cm.exception.code, 2, err.getvalue())

    def test_build_main_tolerates_malformed_sibling_lean_history_and_nonlist_stats_snapshots(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            repo = root / "repo"
            repo.mkdir()
            H_empty = _make_history([], {}, repo=repo)
            out = root / "out"
            census_file = root / "lean-census.json"
            census_file.write_text(json.dumps({
                "modules": {}, "unused": [], "cones": {}, "top": [], "generated": 0,
            }))
            (root / "lean-history.json").write_text('{"entries": 123}')
            stats_file = root / "stats.json"
            stats_file.write_text(json.dumps({"snapshots": 42}))
            err = io.StringIO()
            out_buf = io.StringIO()
            with patch.object(viz_build.h, "History", return_value=H_empty), \
                 redirect_stderr(err), redirect_stdout(out_buf):
                rc = viz_build.main([
                    "--repo", str(repo), "--out", str(out), "--only",
                    "--lean-census", str(census_file),
                    "--stats-json", str(stats_file),
                ])
            self.assertEqual(rc, 0)
            self.assertIn("warning: ignoring malformed lean-history", err.getvalue())
            self.assertTrue((out / "index.html").is_file())

    def test_prs_records_degrades_cleanly_on_malformed_inputs(self):
        t0 = 1795000000
        blobs = {"a": h.BlobInfo(12, 10, (), {})}
        H = _make_history(
            [h.Commit("1" * 40, t0, "x", "feat(Crypto): add A (#5)",
                      [("CslibFrontier/Crypto/Primitives/A.lean", "a")])],
            blobs,
        )
        for bad_raw in (None, {}, "bad", 123):
            self.assertEqual(prs.records(H, bad_raw), [])

        mixed = [
            None,
            "not-a-dict",
            {"title": "missing number"},
            {"number": True, "title": "bool number"},
            {
                "number": 5,
                "title": None,
                "state": 99,
                "createdAt": "not-an-iso-timestamp",
                "mergedAt": 12345,
                "closedAt": "",
                "author": "not-a-dict",
                "additions": None,
                "deletions": -7,
                "changedFiles": "oops",
                "reviews": None,
                "commits": {"totalCount": None},
            },
            {
                "number": 6,
                "title": "feat: valid partial",
                "state": "OPEN",
                "createdAt": "2026-12-01T00:00:00Z",
                "author": {"login": None},
                "reviews": "bad",
                "commits": None,
            },
        ]
        recs = prs.records(H, mixed)
        self.assertEqual(len(recs), 2)
        r5, r6 = recs
        self.assertEqual(r5["n"], 5)
        self.assertEqual(r5["title"], "")
        self.assertEqual(r5["kind"], 2)
        self.assertEqual(r5["state"], "")
        self.assertIsNone(r5["created"])
        self.assertIsNone(r5["merged"])
        self.assertIsNone(r5["closed"])
        self.assertEqual(r5["author"], "ghost")
        self.assertEqual((r5["add"], r5["del"], r5["files"]), (0, 0, 0))
        self.assertEqual((r5["reviews"], r5["commits"]), (0, 0))
        self.assertEqual(r5["area"], "Crypto")

        self.assertEqual(r6["n"], 6)
        self.assertEqual(r6["kind"], 0)
        self.assertEqual(r6["author"], "ghost")
        self.assertIsNotNone(r6["created"])
        self.assertEqual((r6["reviews"], r6["commits"]), (0, 0))

        # Downstream chart renderers accept records produced from malformed inputs.
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            self.assertTrue(all(p.exists() for p in prs.waterfall(H, out, recs)))
            self.assertTrue(all(p.exists() for p in prs.growth_vs_cleanup(H, out, recs)))


class PlotsLeanUnusedImportsTests(unittest.TestCase):
    def test_cycle_does_not_produce_false_positive_unused_import(self):
        # A <-> B, A -> C, D -> B; D uses a constant from C (reachable via B -> A -> C).
        report = {
            "modules": {m: {"kinds": {"theorem": 1}} for m in ("A", "B", "C", "D")},
            "moduleGraph": {
                "names": ["A", "B", "C", "D"],
                "imports": [[1, 2], [0], [], [1]],
                "used": [[1, 2], [0], [], [2]],
            },
        }
        self.assertEqual(plots_lean.unused_imports(report), {})
        self.assertEqual(plots_lean.unused_imports(report), _bfs_unused_imports(report))

    def test_self_loop_interlocking_cycles_and_unreachable_cycle(self):
        # 0 -> 1 -> 2 -> 0, 1 -> 3 -> 1, 3 -> 4; 5 -> 5 (self-loop); 6 imports 2 & 5, uses 4.
        report = {
            "modules": {f"M{i}": {"kinds": {"theorem": 1}} for i in range(7)},
            "moduleGraph": {
                "names": [f"M{i}" for i in range(7)],
                "imports": [[1], [2, 3], [0], [1, 4], [], [5], [2, 5]],
                "used": [[4], [4], [4], [4], [], [5], [4]],
            },
        }
        self.assertEqual(plots_lean.unused_imports(report), {"M6": ["M5"]})
        self.assertEqual(plots_lean.unused_imports(report), _bfs_unused_imports(report))

    def test_out_of_bounds_and_mismatched_indices_do_not_crash(self):
        report = {
            "modules": {"Lib.A": {"kinds": {"theorem": 1}}, "Lib.B": {"kinds": {"theorem": 1}}},
            "moduleGraph": {
                "names": ["Lib.A", "Lib.B"],
                "imports": [[1, -1, 99, True], [999]],
                "used": [[1, -5, 10**9, False], [], [0]],  # len(used) > len(names)
            },
        }
        self.assertEqual(plots_lean.checked_imports(report), 1)
        self.assertEqual(plots_lean.unused_imports(report), {})
        self.assertEqual(plots_lean.unused_imports(report), _bfs_unused_imports(report))

        # len(imports) < len(names)
        short_imports = {
            "modules": {"A": {"kinds": {"def": 1}}, "B": {"kinds": {"def": 1}}},
            "moduleGraph": {
                "names": ["A", "B"],
                "imports": [[1]],
                "used": [[], []],
            },
        }
        self.assertEqual(plots_lean.unused_imports(short_imports), {"A": ["B"]})

    def test_differential_fuzz_dags_and_cyclic_graphs(self):
        rng = random.Random(20261209)
        for cyclic in (False, True):
            for trial in range(150):
                n = rng.randint(1, 24)
                names = ["Init" if i == 0 and trial % 3 == 0 else f"M{i}" for i in range(n)]
                imports = []
                for i in range(n):
                    if cyclic:
                        pool = list(range(n))
                    else:
                        pool = list(range(i + 1, n))
                    k = rng.randint(0, min(4, len(pool)))
                    edges = rng.sample(pool, k) if pool else []
                    # Inject occasional duplicate edges.
                    if edges and rng.random() < 0.2:
                        edges.append(edges[0])
                    imports.append(edges)
                used = [rng.sample(range(n), rng.randint(0, min(4, n))) for _ in range(n)]
                modules = {
                    names[i]: {"kinds": {"theorem": 0 if rng.random() < 0.1 else 1}}
                    for i in range(n)
                }
                report = {"modules": modules, "moduleGraph": {"names": names, "imports": imports, "used": used}}
                got = plots_lean.unused_imports(report)
                self.assertEqual(got, _bfs_unused_imports(report),
                                 f"BFS mismatch (cyclic={cyclic}, trial={trial})")
                if not cyclic:
                    self.assertEqual(got, _legacy_dag_unused_imports(report),
                                     f"DAG parity mismatch on trial {trial}")

    def test_exact_parity_on_live_cslib_frontier_import_graph_and_scaling(self):
        lib_dir = REPO / "CslibFrontier"
        if not lib_dir.is_dir():
            self.skipTest("CslibFrontier/ not present")
        # Sample up to 600 live modules deterministically to verify real acyclic import graphs quickly.
        files = sorted(lib_dir.rglob("*.lean"))[:600]
        names = [h.module_of(str(p.relative_to(REPO))) for p in files]
        idx = {m: i for i, m in enumerate(names)}
        imports = []
        for p in files:
            info = h.scan_blob(p.read_bytes())
            imports.append([idx[m] for m in info.imports if m in idx])
        rng = random.Random(42)
        used = [rng.sample(range(len(names)), min(3, len(names))) for _ in names]
        report = {
            "modules": {m: {"kinds": {"theorem": 1}} for m in names},
            "moduleGraph": {"names": names, "imports": imports, "used": used},
        }
        self.assertEqual(plots_lean.unused_imports(report), _legacy_dag_unused_imports(report))

        # Linear scaling check on a 5,000-node graph with cycles + chains.
        n = 5000
        big_names = [f"N{i}" for i in range(n)]
        big_imports = [[(i + 1) % n] if i % 50 == 49 else [min(i + 1, n - 1)] for i in range(n)]
        big_used = [[(i + 7) % n] for i in range(n)]
        big_report = {
            "modules": {m: {"kinds": {"theorem": 1}} for m in big_names},
            "moduleGraph": {"names": big_names, "imports": big_imports, "used": big_used},
        }
        t0 = time.monotonic()
        res = plots_lean.unused_imports(big_report)
        elapsed = time.monotonic() - t0
        self.assertEqual(res, {})
        self.assertLess(elapsed, 2.0, f"unused_imports took {elapsed:.2f}s on {n} nodes")


if __name__ == "__main__":
    unittest.main()
