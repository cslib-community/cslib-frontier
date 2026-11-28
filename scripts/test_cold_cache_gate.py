"""Regressions for holding Lean builds while `main` builds its first cache on new pins."""

import subprocess
import unittest
from unittest import mock

from scripts.ci import cold_cache_gate as gate

API_ERROR = subprocess.CalledProcessError(1, "gh", stderr="HTTP 502")
MAX_WAIT = 150 * 60


def run(*, snapshot=False, pins=False, building=True, costs=(0, 0, 0)):
    """Run the gate on a simulated clock; return its result, the sleeps, and the elapsed time.

    Each probe gives its constant answer, or the next of a list of answers, raising the exceptions
    among them. `costs` are the seconds the snapshot, pins, and main-build probes each take.
    """
    clock = [0]

    def probe(answer, cost):
        answers = iter(answer) if isinstance(answer, list) else None

        def call(*_):
            clock[0] += cost
            value = answer if answers is None else next(answers)
            if isinstance(value, Exception) or value is AssertionError:
                raise value
            return value
        return call

    sleeps = []

    def sleep(seconds):
        sleeps.append(seconds)
        clock[0] += seconds

    with mock.patch.object(gate, "snapshot_exists", probe(snapshot, costs[0])), \
            mock.patch.object(gate, "changes_pins", probe(pins, costs[1])), \
            mock.patch.object(gate, "main_is_building", probe(building, costs[2])), \
            mock.patch.object(gate.time, "sleep", sleep), \
            mock.patch.object(gate.time, "monotonic", lambda: clock[0]), \
            mock.patch("builtins.print"):
        result = gate.gate("owner/repo", "lake-0-Linux-X64-t-m", MAX_WAIT)
    return result, sleeps, clock[0]


class GateTests(unittest.TestCase):
    def test_warm_cache_starts_at_once_without_other_probes(self):
        self.assertEqual(run(snapshot=True, pins=[AssertionError], building=[AssertionError]),
                         (("snapshot exists", 0), [], 0))

    def test_the_bump_itself_is_not_held(self):
        self.assertEqual(run(pins=True), (("this commit changes the pins", 0), [], 0))

    def test_nothing_to_wait_for_when_main_is_idle(self):
        self.assertEqual(run(building=False), (("no main build is running", 0), [], 0))

    def test_waits_until_main_saves_the_snapshot(self):
        self.assertEqual(run(snapshot=[False, False, True]),
                         (("snapshot exists", 600), [300, 300], 600))

    def test_stops_waiting_when_the_main_build_ends_without_a_snapshot(self):
        self.assertEqual(run(building=[True, True, False]),
                         (("no main build is running", 600), [300, 300], 600))

    def test_maximum_wait(self):
        (why, waited), sleeps, elapsed = run()
        self.assertEqual((why, waited, elapsed, set(sleeps)),
                         ("waited the longest allowed, 150 min", MAX_WAIT, MAX_WAIT, {300}))

    def test_slow_probes_count_against_the_maximum_wait(self):
        # Two 50-second API calls and a 1-second Git probe in every round.
        round_cost = 101
        (why, waited), sleeps, elapsed = run(costs=(50, 1, 50))
        self.assertEqual((why, waited), ("waited the longest allowed, 150 min", elapsed))
        # Only the last round of probes runs past the cap, and the last sleep is cut to reach it.
        self.assertEqual(elapsed, MAX_WAIT + round_cost)
        self.assertLess(sleeps[-1], gate.POLL)

    def test_a_transient_error_is_retried(self):
        self.assertEqual(run(snapshot=[API_ERROR, API_ERROR, False, True]),
                         (("snapshot exists", 420), [60, 60, 300], 420))

    def test_repeated_errors_let_the_build_start(self):
        self.assertEqual(run(building=[API_ERROR] * 3), (("repeated errors", 120), [60, 60], 120))
        self.assertEqual(run(pins=[ValueError("git diff exited 128")] * 3),
                         (("repeated errors", 120), [60, 60], 120))


def max_wait(event, rules):
    """`gate.max_wait` in minutes when the rules of `main` are `rules`, or reading them raises."""
    answer = {"side_effect": rules} if isinstance(rules, Exception) else {"return_value": rules}
    with mock.patch.object(gate, "gh", **answer) as gh, mock.patch("builtins.print"):
        return gate.max_wait("owner/repo", event) // 60, gh.call_count


def queue_rule(minutes):
    return [{"type": "deletion"},
            {"type": "merge_queue", "parameters": {"check_response_timeout_minutes": minutes}}]


class MaxWaitTests(unittest.TestCase):
    def test_a_pull_request_has_a_fixed_wait_and_reads_no_rules(self):
        self.assertEqual(max_wait("pull_request", AssertionError()), (300, 0))

    def test_a_merge_group_leaves_time_for_a_cold_build_before_the_queue_timeout(self):
        self.assertEqual(max_wait("merge_group", queue_rule(360)), (200, 1))
        self.assertEqual(max_wait("merge_group", queue_rule(180)), (20, 1))

    def test_a_merge_group_is_not_held_when_the_timeout_is_too_short_or_unknown(self):
        self.assertEqual(max_wait("merge_group", queue_rule(120)), (0, 1))
        self.assertEqual(max_wait("merge_group", [{"type": "deletion"}]), (0, 1))
        self.assertEqual(max_wait("merge_group", API_ERROR), (0, 1))

    def test_no_wait_still_probes_once(self):
        with mock.patch.object(gate, "snapshot_exists", return_value=False), \
                mock.patch.object(gate, "changes_pins", return_value=False), \
                mock.patch.object(gate, "main_is_building", return_value=True), \
                mock.patch.object(gate.time, "sleep", side_effect=AssertionError), \
                mock.patch("builtins.print"):
            why, _ = gate.gate("owner/repo", "lake-0-Linux-X64-t-m", 0)
        self.assertEqual(why, "waited the longest allowed, 0 min")


if __name__ == "__main__":
    unittest.main()
