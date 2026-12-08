"""Tests for the report-only cache volume probe (#12122)."""

import io
import json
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


if __name__ == "__main__":
    unittest.main()
