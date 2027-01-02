"""Tests for the stale-notice scan and its posting rules, from fixtures without the network."""

from __future__ import annotations

import argparse
import contextlib
from datetime import timedelta
import io
import json
from pathlib import Path
import sys
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import stale_notices as sn  # noqa: E402
from test_gh_records import REPO, T0, fake_github, stamp  # noqa: E402

NOW = T0 + timedelta(days=10)
AUTHOR = "author"


def ago(hours: float) -> float:
    """Hours after T0 that are `hours` before NOW, for the fixture builders."""
    return 240 - hours


def pr(number: int, *, draft: bool = False) -> dict:
    return {"number": number, "title": f"PR {number}", "html_url": f"https://x/pull/{number}",
            "created_at": stamp(0), "user": {"login": AUTHOR}, "body": "", "draft": draft}


def comment(body: str, hours: float, login: str = "fleet", author_association: str = "") -> dict:
    return {"event": "commented", "created_at": stamp(hours), "body": body,
            "user": {"login": login}, "html_url": f"https://x/c/{hours}",
            "author_association": author_association}


def commit(hours: float) -> dict:
    return {"event": "committed", "sha": "c" * 40, "committer": {"date": stamp(hours)}}


def notice(hours: float, kind: str = "drafts") -> dict:
    return comment(f"`coord` (agent)\n\nPlease update.\n\n<!-- stale-notice:{kind} -->", hours)


def issue(number: int, body: str = "", comments: int = 1) -> dict:
    return {"number": number, "title": f"Issue {number}", "html_url": f"https://x/issues/{number}",
            "created_at": stamp(0), "user": {"login": "SamuelSchlesinger"}, "body": body,
            "comments": comments}


def args(**overrides) -> argparse.Namespace:
    values = dict(draft_days=7, claim_days=3, marker=sn.MARKER, jobs=1,
                  number=None, identity="`coord` (agent)",
                  kinds=list(sn.KINDS), repo=REPO)
    values.update(overrides)
    return argparse.Namespace(**values)


def timeline_routes(timelines: dict[int, list[dict]]) -> dict:
    return {f"repos/{REPO}/issues/{n}/timeline?per_page=100": events
            for n, events in timelines.items()}


class ScanTests(unittest.TestCase):
    def setUp(self):
        drafts = {
            1: [commit(0)],
            2: [commit(ago(24))],
            3: [notice(ago(10))],
            4: [notice(ago(30))],
            5: [comment("Still working on it.", ago(48), AUTHOR),
                comment("Ping?", ago(1), "someone")],
            6: [notice(ago(200)), commit(ago(180))],
            7: [comment("RELEASED by=agy-7 reason=session stopped", ago(200), AUTHOR)],
            8: [comment("RELEASED by=fake reason=unrelated", ago(200), "unrelated")],
        }
        claims = {
            20: [],
            21: [comment("**Claimed** by worker session `abc12345` (Claude Code).", 1),
                 comment("Progress from abc12345: milestone 1 done.", ago(24))],
            22: [comment("Owner: `w-22`", 1),
                 {"event": "cross-referenced", "created_at": "2026-11-21T00:00:00Z",
                  "source": {"issue": {"number": 99, "state": "open", "pull_request": {}}}}],
            23: [comment("Owner: `w-23`", 1), comment("Released: handing this back.", 2)],
            26: [comment("Claimed by chris-ai1.", 1, "chris-ai1"),
                 comment("Update.", ago(24), "chris-ai1")],
            27: [comment("Owner: `w-27`", 1),
                 notice(ago(30), "claims")],
            29: [comment("Owner: `w-29`", 1),
                 notice(ago(80), "claims"),
                 comment("> <!-- stale-notice:claims -->\n\n`w-29` still active.", ago(24))],
            33: [comment("Owner: `w-33`", 1),
                 comment("RELEASED by=w-33 reason=session stopped", 2)],
        }
        pulls = [pr(n, draft=True) for n in drafts] + [pr(10)]
        issues = ([issue(20, "Plan.\n\nOwner: `worker-a` (session x)", comments=0)]
                  + [issue(n) for n in (21, 22, 23, 26, 27, 29, 33)]
                  + [issue(24, "Owner: none", comments=0), issue(25, "No claim.", comments=0),
                     issue(28, "Template:\n```\nOwner: `example`\n```", comments=0),
                     {**issue(30), "pull_request": {}}])
        self.routes = {f"repos/{REPO}/pulls?state=open&per_page=100": pulls,
                       f"repos/{REPO}/issues?state=open&per_page=100": issues,
                       **timeline_routes({**drafts, **claims})}
        self.found = sn.scan(fake_github(self.routes), set(sn.KINDS), NOW, args())

    def kind(self, kind: str) -> dict[int, dict]:
        return {e["number"]: e for e in self.found if e["kind"] == kind}

    def test_drafts_without_author_activity(self):
        drafts = self.kind("drafts")
        self.assertEqual(sorted(drafts), [1, 3, 4, 6, 8])
        self.assertEqual(drafts[1]["activity"], "2026-11-20T12:00Z")
        self.assertTrue(drafts[3]["skip"])
        self.assertEqual((drafts[4]["skip"], drafts[4]["window_passed"]), (True, True))
        self.assertEqual((drafts[6]["skip"], drafts[6]["window_passed"]), (False, False))

    def test_claims_without_claimant_activity(self):
        claims = self.kind("claims")
        self.assertEqual(sorted(claims), [20, 27])
        self.assertTrue(claims[20]["detail"].startswith("`worker-a`: [Owner: `worker-a`"))
        self.assertTrue(claims[27]["window_passed"])


class ApplyTests(unittest.TestCase):
    def entries(self) -> list[dict]:
        base = dict(title="t", url="u", activity="2026-11-20T12:00Z", idle="10d", detail="d",
                    last_notice="", window_passed=False)
        return [{**base, "kind": "drafts", "number": 1, "skip": False},
                {**base, "kind": "drafts", "number": 3, "skip": True},
                {**base, "kind": "claims", "number": 10, "skip": False}]

    def test_posts_identified_marked_notices(self):
        gh = fake_github({f"POST repos/{REPO}/issues/1/comments": {"id": 1},
                          f"POST repos/{REPO}/issues/10/comments": {"id": 2}})
        entries = self.entries()
        self.assertTrue(sn.apply(gh, entries, args(), sleep=lambda s: None))
        self.assertEqual([e["action"] for e in entries],
                         ["posted", "skipped: noticed within 24 hours", "posted"])
        bodies = [json.loads(body)["body"] for _, _, body in gh._run.writes()]
        self.assertEqual(len(bodies), 2)
        self.assertTrue(bodies[0].startswith("`coord` (agent)\n\n"))
        self.assertTrue(bodies[0].endswith("<!-- stale-notice:drafts -->"))

    def test_a_failed_write_is_recorded_and_the_rest_continue(self):
        gh = fake_github({f"POST repos/{REPO}/issues/10/comments": {"id": 2}})
        entries = self.entries()
        self.assertFalse(sn.apply(gh, entries, args(), sleep=lambda s: None))
        self.assertTrue(entries[0]["action"].startswith("failed:"))
        self.assertEqual(entries[2]["action"], "posted")


class CommandLineTests(unittest.TestCase):
    def test_apply_needs_an_identity_and_kinds_are_checked(self):
        for argv in (["--apply"], ["--only", "drafts,bogus"],
                     ["--marker", "a b"], ["--draft-days", "-1"], ["--claim-days", "-2"]):
            with self.subTest(argv=argv), contextlib.redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit):
                    sn.main(argv)

    def test_events_of_deleted_accounts_and_unreadable_dates_are_not_author_activity(self):
        gh = fake_github({
            f"repos/{REPO}/pulls?state=open&per_page=100": [{**pr(50, draft=True), "user": None}],
            **timeline_routes({50: [
                {"event": "commented", "created_at": stamp(ago(1)), "user": None, "body": "Ghost."},
                {"event": "ready_for_review", "created_at": stamp(ago(1)), "actor": None},
                {"event": "head_ref_force_pushed", "created_at": None},
                {"event": "committed", "sha": "c" * 40, "committer": {"date": "bad-date"}}]}),
        })
        [entry] = sn.scan(gh, {"drafts"}, NOW, args())
        self.assertEqual((entry["number"], entry["detail"]), (50, "author unknown"))

    def test_dry_run_entry_point_posts_nothing(self):
        gh = fake_github({f"repos/{REPO}/pulls?state=open&per_page=100": [pr(10, draft=True)],
                          **timeline_routes({10: []})})
        out = io.StringIO()
        with mock.patch.object(sn.gr, "GitHub", return_value=gh), \
                mock.patch.object(sn.gr, "utcnow", return_value=NOW), \
                contextlib.redirect_stdout(out):
            self.assertEqual(sn.main(["--only", "drafts", "--json"]), 0)
        report = json.loads(out.getvalue())
        self.assertEqual([e["number"] for e in report["items"]], [10])
        self.assertEqual(gh._run.writes(), [])


class ClaimReleaseTests(unittest.TestCase):
    def posts(self, *bodies: str):
        events = [comment(body, float(idx + 1)) for idx, body in enumerate(bodies)]
        return sn.gr.posts(issue(100, "", comments=len(events)), events)

    def test_canonical_uppercase_and_mixed_case_release_lines_clear_claim(self):
        release_bodies = (
            "RELEASED by=worker-1 reason=session stopped",
            "**RELEASED** by=worker-1 reason=handing back",
            "- RELEASED by=worker-1 reason=blocked",
            "  RELEASED by=worker-1 reason=done",
            "Released: handing this back.",
            "Releasing this issue.",
            "RELEASING this issue.",
            "released this claim.",
            "UNCLAIMED",
            "Unclaim",
            "Claim Released.",
            "CLAIM RELEASED by=worker-1",
        )
        for body in release_bodies:
            with self.subTest(body=body):
                items = self.posts("Owner: `worker-1`", body)
                self.assertIsNone(sn.latest_claim(items))

    def test_reclaim_after_canonical_release_is_active(self):
        items = self.posts(
            "Owner: `worker-1`",
            "RELEASED by=worker-1 reason=session stopped",
            "Claimed by `worker-2`.",
        )
        claim = sn.latest_claim(items)
        self.assertIsNotNone(claim)
        self.assertEqual(claim[2], ["worker-2"])

    def test_non_matching_prose_lines_do_not_release_claim(self):
        prose_bodies = (
            "Still working; not released yet.",
            "Will post RELEASED by=worker-1 reason=stopped if I pause.",
            "`RELEASED by=worker-1 reason=example`",
            "> RELEASED by=worker-1 reason=quoted",
            "```\nRELEASED by=worker-1 reason=fenced\n```",
            "Released-v2 tracks the follow-up milestone.",
            "Unclaimed_items remain in the queue.",
            "CLAIM-RELEASED head=abc1234 by=rev reason=done",
            "HOLD-RELEASED by=coord reason=cleared",
        )
        for body in prose_bodies:
            with self.subTest(body=body):
                items = self.posts("Owner: `worker-1`", body)
                claim = sn.latest_claim(items)
                self.assertIsNotNone(claim)
                self.assertEqual(claim[2], ["worker-1"])


if __name__ == "__main__":
    unittest.main()
