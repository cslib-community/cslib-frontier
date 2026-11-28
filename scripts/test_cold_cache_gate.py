"""Regressions for holding Lean builds while `main` builds its first cache on new pins."""

import subprocess
import unittest
from unittest import mock

from scripts.ci import cold_cache_gate as gate

API_ERROR = subprocess.CalledProcessError(1, "gh", stderr="HTTP 502")


def run(*, snapshot=False, pins=False, building=True):
    """Run the gate with each probe's `side_effect` or constant answer; return it and the sleeps."""
    def probe(answer):
        return {"side_effect": answer} if isinstance(answer, list) else {"return_value": answer}
    with mock.patch.object(gate, "snapshot_exists", **probe(snapshot)), \
            mock.patch.object(gate, "changes_pins", **probe(pins)), \
            mock.patch.object(gate, "main_is_building", **probe(building)), \
            mock.patch.object(gate.time, "sleep") as sleep, \
            mock.patch("builtins.print"):
        result = gate.gate("owner/repo", "lake-0-Linux-X64-t-m")
    return result, [call.args[0] for call in sleep.call_args_list]


class GateTests(unittest.TestCase):
    def test_warm_cache_starts_at_once_without_other_probes(self):
        self.assertEqual(run(snapshot=True, pins=[AssertionError], building=[AssertionError]),
                         (("snapshot exists", 0), []))

    def test_the_bump_itself_is_not_held(self):
        self.assertEqual(run(pins=True), (("this commit changes the pins", 0), []))

    def test_nothing_to_wait_for_when_main_is_idle(self):
        self.assertEqual(run(building=False), (("no main build is running", 0), []))

    def test_waits_until_main_saves_the_snapshot(self):
        self.assertEqual(run(snapshot=[False, False, True]),
                         (("snapshot exists", 600), [300, 300]))

    def test_stops_waiting_when_the_main_build_ends_without_a_snapshot(self):
        self.assertEqual(run(building=[True, True, False]),
                         (("no main build is running", 600), [300, 300]))

    def test_maximum_wait(self):
        (why, waited), sleeps = run()
        self.assertEqual((why, waited, set(sleeps)), ("maximum wait reached", gate.MAX_WAIT, {300}))

    def test_a_transient_error_is_retried(self):
        self.assertEqual(run(snapshot=[API_ERROR, API_ERROR, False, True]),
                         (("snapshot exists", 420), [60, 60, 300]))

    def test_repeated_errors_let_the_build_start(self):
        self.assertEqual(run(building=[API_ERROR] * 3), (("repeated errors", 120), [60, 60]))
        self.assertEqual(run(pins=[ValueError("git diff exited 128")] * 3),
                         (("repeated errors", 120), [60, 60]))


if __name__ == "__main__":
    unittest.main()
