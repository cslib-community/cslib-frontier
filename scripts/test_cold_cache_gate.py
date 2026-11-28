"""Regressions for holding Lean builds while `main` builds its first cache on new pins."""

import subprocess
import unittest

from scripts.ci import cold_cache_gate


def run(event="pull_request", prefix="lake-0-Linux-X64-t-m", *, snapshots=(), building=True,
        own_pins=False, max_seconds=3600.0, poll_seconds=300.0):
    """Run the gate; `snapshots` is what successive snapshot probes return (then False)."""
    answers = iter(snapshots)
    sleeps = []
    calls = {"own_pins": 0}

    def pins():
        calls["own_pins"] += 1
        return own_pins() if callable(own_pins) else own_pins

    why, waited = cold_cache_gate.gate(
        event, prefix, max_seconds=max_seconds, poll_seconds=poll_seconds,
        snapshot=lambda: next(answers, False),
        building=building if callable(building) else lambda: building,
        own_pins=pins, sleep=sleeps.append, log=lambda _: None)
    return why, waited, sleeps, calls


class GateTests(unittest.TestCase):
    def test_ungated_events_and_missing_prefix_start_at_once(self):
        for event in ("push", "workflow_dispatch", ""):
            self.assertEqual(run(event)[:3], ("event is not gated", 0.0, []))
        self.assertEqual(run(prefix="")[:3], ("no cache key prefix", 0.0, []))

    def test_warm_cache_starts_at_once_without_other_probes(self):
        def fail():
            raise AssertionError("not needed when the snapshot exists")
        why, waited, sleeps, _ = run("merge_group", snapshots=[True], building=fail,
                                     own_pins=fail)
        self.assertEqual((why, waited, sleeps), ("snapshot exists", 0.0, []))

    def test_the_bump_itself_is_not_held(self):
        self.assertEqual(run(own_pins=True)[:3], ("this commit changes the pins", 0.0, []))

    def test_nothing_to_wait_for_when_main_is_idle(self):
        self.assertEqual(run(building=False)[:3], ("no main build is running", 0.0, []))

    def test_waits_until_main_saves_the_snapshot(self):
        why, waited, sleeps, calls = run("merge_group", snapshots=[False, False, True])
        self.assertEqual((why, waited, sleeps), ("snapshot exists", 600.0, [300.0, 300.0]))
        self.assertEqual(calls["own_pins"], 1)

    def test_stops_waiting_when_the_main_build_ends_without_a_snapshot(self):
        states = iter([True, True, False])
        why, waited, sleeps, _ = run(building=lambda: next(states))
        self.assertEqual((why, waited, sleeps), ("no main build is running", 600.0, [300.0] * 2))

    def test_maximum_wait_is_exact(self):
        why, waited, sleeps, _ = run(max_seconds=700.0)
        self.assertEqual((why, waited, sleeps), ("maximum wait reached", 700.0,
                                                 [300.0, 300.0, 100.0]))
        self.assertEqual(run(max_seconds=0.0)[:3], ("maximum wait reached", 0.0, []))

    def test_errors_let_the_build_start(self):
        def api_error():
            raise subprocess.CalledProcessError(1, "gh", stderr="HTTP 403")
        self.assertEqual(run(building=api_error)[:3], ("error", 0.0, []))
        self.assertEqual(run(own_pins=api_error)[:3], ("error", 0.0, []))
        states = iter([True])

        def later_error():
            try:
                return next(states)
            except StopIteration:
                raise ValueError("bad response") from None
        self.assertEqual(run(building=later_error)[:3], ("error", 300.0, [300.0]))


if __name__ == "__main__":
    unittest.main()
