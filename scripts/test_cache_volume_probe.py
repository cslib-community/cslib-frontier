"""Tests for the report-only cache volume probe (#12122)."""

import concurrent.futures
import io
import json
import os
from pathlib import Path
import tempfile
import unittest
from contextlib import redirect_stdout
from unittest import mock

from scripts.ci import cache_volume_probe as probe

ROOT = Path(__file__).resolve().parents[1]


def env(volume, event, sha, run="1", ref="refs/heads/main"):
    return {"NSC_CACHE_PATH": str(volume), "GITHUB_EVENT_NAME": event, "GITHUB_SHA": sha,
            "GITHUB_RUN_ID": run, "GITHUB_RUN_ATTEMPT": "1", "GITHUB_REF": ref}


class ProbeTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.volume = Path(temporary.name)

    def test_a_main_job_finds_the_marker_of_the_previous_main_job(self):
        first = probe.probe(env(self.volume, "push", "aaa", run="1"), 1000.0)
        self.assertEqual((first["volume"], first["marker"]), (True, None))
        second = probe.probe(env(self.volume, "push", "bbb", run="2"), 1090.0)
        self.assertEqual(second["marker"], {"sha": "aaa", "run": "1-1", "age_s": 90})
        third = probe.probe(env(self.volume, "merge_group", "ccc", run="3",
                                ref="refs/heads/gh-readonly-queue/main/pr-1-bbb"), 1100.0)
        self.assertEqual(third["marker"]["sha"], "bbb")

    def test_a_merge_group_leaves_a_file_and_not_a_marker(self):
        ref = "refs/heads/gh-readonly-queue/main/pr-1-aaa"
        probe.probe(env(self.volume, "merge_group", "aaa", run="7", ref=ref), 1000.0)
        seen = probe.probe(env(self.volume, "push", "bbb"), 1010.0)
        self.assertEqual((seen["marker"], seen["merge_group_files"]), (None, 1))

    def test_other_events_and_branches_write_nothing(self):
        probe.probe(env(self.volume, "push", "aaa", ref="refs/heads/other"), 1000.0)
        probe.probe(env(self.volume, "pull_request", "bbb"), 1000.0)
        self.assertEqual(list(self.volume.iterdir()), [])

    def test_a_missing_volume_or_an_unreadable_marker_is_reported_not_raised(self):
        missing = probe.probe(env(self.volume / "absent", "push", "aaa"), 1000.0)
        self.assertFalse(missing["volume"])
        directory = self.volume / "cslib-frontier-probe"
        directory.mkdir()
        (directory / "main.json").write_text("not json")
        self.assertIsNone(probe.probe(env(self.volume, "merge_group", "aaa"), 1000.0)["marker"])

    def test_main_exits_zero_and_logs_one_line_even_when_the_probe_raises(self):
        output = io.StringIO()
        with mock.patch.object(probe, "probe", side_effect=RuntimeError("boom")), \
                mock.patch.dict("os.environ", {}, clear=True), redirect_stdout(output):
            self.assertEqual(probe.main(), 0)
        line, = output.getvalue().splitlines()
        self.assertIn("boom", json.loads(line.removeprefix("CACHE_VOLUME_PROBE "))["error"])

    def test_the_workflow_step_is_gated_and_cannot_fail_the_job(self):
        workflow = (ROOT / ".github/workflows/lean_action_ci.yml").read_text()
        start = workflow.index("- name: Probe the runner's cache volume")
        step = workflow[start:workflow.index("\n      - ", start + 1)]
        self.assertIn("vars.CACHE_VOLUME_PROBE == '1'", step)
        self.assertIn("continue-on-error: true", step)
        self.assertNotIn("pull_request", step)

    def test_concurrent_main_pushes_atomically_replace_marker_without_tmp_leaks(self):
        with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
            futs = [
                pool.submit(probe.probe, env(self.volume, "push", f"sha-{i}", run=str(i)),
                            1000.0 + i)
                for i in range(40)
            ]
            for fut in futs:
                fut.result()
        directory = self.volume / "cslib-frontier-probe"
        self.assertEqual([p.name for p in directory.iterdir()], ["main.json"])
        found = json.loads((directory / "main.json").read_text(encoding="utf-8"))
        self.assertTrue(found["sha"].startswith("sha-"))

    def test_merge_group_sanitizes_run_name_and_bounds_directory_entries(self):
        ref = "refs/heads/gh-readonly-queue/main/pr-1-aaa"
        for bad_run in ("../../escape", "a/b/c", ".hidden", "..", "x" * 200):
            with self.subTest(bad_run=bad_run):
                probe.probe(env(self.volume, "merge_group", "aaa", run=bad_run, ref=ref), 1000.0)
        self.assertEqual([p.name for p in self.volume.iterdir()], ["cslib-frontier-probe"])
        queue = self.volume / "cslib-frontier-probe" / "merge-group"
        self.assertTrue(all(not p.name.startswith(".") and p.parent == queue
                            for p in queue.iterdir()))

        with mock.patch.object(probe, "MAX_MERGE_GROUP_FILES", 4):
            for idx in range(10):
                probe.probe(env(self.volume, "merge_group", "aaa", run=f"run-{idx}", ref=ref),
                            1000.0 + idx)
                # Touch distinct increasing mtimes so oldest entries prune deterministically.
                target = queue / f"run-{idx}-1"
                os.utime(target, (1000 + idx, 1000 + idx))
        remaining = sorted(p.name for p in queue.iterdir() if not p.name.startswith("."))
        self.assertEqual(len(remaining), 4)
        self.assertIn("run-9-1", remaining)
        seen = probe.probe(env(self.volume, "push", "bbb"), 1020.0)
        self.assertEqual(seen["merge_group_files"], 4)

    def test_malformed_marker_types_and_symlinks_are_ignored_safely(self):
        directory = self.volume / "cslib-frontier-probe"
        directory.mkdir()
        marker = directory / "main.json"
        for bad in ({"sha": "a", "run": "1", "time": True},
                    {"sha": "a", "run": 123, "time": 1000.0},
                    ["not", "a", "dict"]):
            marker.write_text(json.dumps(bad), encoding="utf-8")
            self.assertIsNone(probe.probe(env(self.volume, "merge_group", "aaa"), 1010.0)["marker"])
        marker.unlink()
        outside = self.volume / "secret.json"
        outside.write_text(json.dumps({"sha": "leak", "run": "1-1", "time": 999.0}), encoding="utf-8")
        marker.symlink_to(outside)
        self.assertIsNone(probe.probe(env(self.volume, "merge_group", "aaa"), 1010.0)["marker"])
        queue = directory / "merge-group"
        (queue / ".ignored-tmp").write_text("", encoding="utf-8")
        seen = probe.probe(env(self.volume, "pull_request", "bbb"), 1010.0)
        self.assertEqual(seen["merge_group_files"],
                         sum(1 for p in queue.iterdir() if not p.name.startswith(".")))

    def test_symlinked_probe_directory_is_ignored_on_read_and_write(self):
        with tempfile.TemporaryDirectory() as external_tmp:
            external = Path(external_tmp)
            marker_payload = json.dumps({"sha": "leak", "run": "1-1", "time": 999.0})
            (external / "main.json").write_text(marker_payload, encoding="utf-8")
            (external / "merge-group").mkdir()
            (external / "merge-group" / "prior-1").write_text("", encoding="utf-8")
            (self.volume / "cslib-frontier-probe").symlink_to(external)

            for event in ("pull_request", "push", "merge_group"):
                with self.subTest(event=event):
                    seen = probe.probe(env(self.volume, event, "newsha", run="9"), 1010.0)
                    self.assertTrue(seen["volume"])
                    self.assertIsNone(seen["marker"])
                    self.assertEqual(seen["merge_group_files"], 0)
            self.assertEqual((external / "main.json").read_text(encoding="utf-8"), marker_payload)
            self.assertEqual([p.name for p in (external / "merge-group").iterdir()], ["prior-1"])

    def test_retouching_existing_merge_group_marker_refreshes_mtime(self):
        ref = "refs/heads/gh-readonly-queue/main/pr-1-aaa"
        probe.probe(env(self.volume, "merge_group", "aaa", run="same", ref=ref), 1000.0)
        queue = self.volume / "cslib-frontier-probe" / "merge-group"
        target = queue / "same-1"
        os.utime(target, (1000, 1000))
        self.assertEqual(target.stat().st_mtime, 1000.0)

        # Create another older-than-now marker and re-touch `same-1`; its mtime must refresh.
        other = queue / "older-1"
        other.write_text("", encoding="utf-8")
        os.utime(other, (2000, 2000))
        probe.probe(env(self.volume, "merge_group", "aaa", run="same", ref=ref), 1010.0)
        self.assertGreater(target.stat().st_mtime, 2000.0)

        # When a third marker triggers pruning at limit 2, `older-1` is evicted, not `same-1`.
        with mock.patch.object(probe, "MAX_MERGE_GROUP_FILES", 2):
            probe.probe(env(self.volume, "merge_group", "aaa", run="newest", ref=ref), 1020.0)
        self.assertEqual(sorted(p.name for p in queue.iterdir()), ["newest-1", "same-1"])


if __name__ == "__main__":
    unittest.main()
