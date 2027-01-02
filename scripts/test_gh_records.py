"""Tests for the maintenance reports' GitHub client and record parsers, without the network."""

from __future__ import annotations

from datetime import datetime, timedelta, timezone
import json
from pathlib import Path
import subprocess
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gh_records as gr  # noqa: E402

REPO = "o/r"
HEAD = "a" * 40
OLD = "b" * 40
T0 = datetime(2026, 11, 20, 12, 0, tzinfo=timezone.utc)


def stamp(hours: float = 0) -> str:
    return (T0 + timedelta(hours=hours)).strftime("%Y-%m-%dT%H:%M:%SZ")


def not_found(command) -> subprocess.CalledProcessError:
    return subprocess.CalledProcessError(1, command, stderr="gh: Not Found (HTTP 404)\n")


class Page:
    """A page of a listing that links to the next page's URL."""

    def __init__(self, records, after: str):
        self.records, self.after = records, after


class Seq:
    """Successive answers to the same route; the last one repeats."""

    def __init__(self, *values):
        self.values = list(values)

    def next(self):
        return self.values.pop(0) if len(self.values) > 1 else self.values[0]


class FakeRun:
    """Stands in for `subprocess.run` of `gh api`, answering from `routes`.

    A GET route is keyed by its endpoint or page URL, another method by `"METHOD endpoint"`, and
    GraphQL by `"graphql"`. A value may be JSON data, a `Page`, a callable of the request body, an
    exception, or a `Seq` of these.
    GETs are answered with headers, as `gh api --include` prints them. Unknown routes answer 404.
    """

    def __init__(self, routes: dict):
        self.routes = routes
        self.calls: list[tuple[str, str, str | None]] = []

    def __call__(self, command, **kwargs):
        assert command[:2] == ["gh", "api"], command
        args, method, endpoint, include = command[2:], "GET", None, False
        i = 0
        while i < len(args):
            if args[i] in ("-H", "--input", "-f", "-F"):
                i += 2
            elif args[i] == "--method":
                method, i = args[i + 1], i + 2
            elif args[i] == "--include":
                include, i = True, i + 1
            else:
                endpoint, i = args[i], i + 1
        body = kwargs.get("input")
        if endpoint == "graphql":
            method, body = "POST", " ".join(a for a in args[1:] if a not in ("-f", "-F"))
        self.calls.append((method, endpoint, body))
        key = endpoint if method == "GET" or endpoint == "graphql" else f"{method} {endpoint}"
        if key in self.routes:
            value = self.routes[key]
        else:
            raise not_found(command)
        if isinstance(value, Seq):
            value = value.next()
        if isinstance(value, BaseException):
            raise value
        if callable(value):
            value = value(body)
        headers = "HTTP/2.0 200 OK\nX-Ratelimit-Remaining: 4321\r\n"
        if isinstance(value, Page):
            headers += f'Link: <{value.after}>; rel="next", <x>; rel="last"\r\n'
            value = value.records
        out = "" if value is None else json.dumps(value)
        return subprocess.CompletedProcess(command, 0, headers + "\r\n" + out if include else out,
                                           "")

    def writes(self) -> list[tuple[str, str, str | None]]:
        return [call for call in self.calls if call[0] != "GET"]


def fake_github(routes: dict, remaining: int = 5000) -> gr.GitHub:
    routes.setdefault("rate_limit", {"resources": {"core": {"remaining": remaining,
                                                            "reset": 1795584324}}})
    return gr.GitHub(REPO, run=FakeRun(routes), sleep=lambda seconds: None)


def post(body: str, hours: float = 0, *, seq: int = 0, kind: str = "comment", author: str = "x",
         state: str = "", commit: str = "", author_association: str = "") -> gr.Post:
    return gr.Post(T0 + timedelta(hours=hours), author, body, f"u{seq}", kind, seq, state, commit,
                   author_association)


class ClientTests(unittest.TestCase):
    def test_pagination_follows_next_links_one_call_per_page(self):
        after = "https://api.github.com/repositories/1/pulls?state=open&per_page=100&page=2"
        gh = fake_github({f"repos/{REPO}/pulls?state=open&per_page=100":
                          Page([{"number": 1}, {"number": 2}], after), after: [{"number": 3}]})
        self.assertEqual([p["number"] for p in gh.open_pulls()], [1, 2, 3])
        self.assertEqual((gh.calls, gh.remaining_seen), (2, 4321))

    def test_object_pages_name_their_list(self):
        gh = fake_github({"runs": {"total_count": 1, "check_runs": [{"id": 5}]}})
        self.assertEqual(gh.get_all("runs", "check_runs"), [{"id": 5}])

    def test_rate_limit_backs_off_and_retries(self):
        limited = subprocess.CalledProcessError(
            1, "gh", stderr="gh: API rate limit exceeded for user ID 1. (HTTP 403)")
        sleeps = []
        run = FakeRun({"repos/o/r": Seq(limited, {"ok": True})})
        gh = gr.GitHub(REPO, run=run, sleep=sleeps.append, backoff=30)
        self.assertEqual(gh.get("repos/o/r"), {"ok": True})
        self.assertEqual((sleeps, gh.calls), ([30], 2))

    def test_errors_carry_the_http_status_and_do_not_retry(self):
        gh = fake_github({})
        with self.assertRaises(gr.GitHubError) as caught:
            gh.get("repos/o/r/git/ref/heads/x")
        self.assertEqual((caught.exception.status, gh.calls), (404, 1))

    def test_budget_floor_refuses_before_scanning(self):
        with self.assertRaisesRegex(gr.GitHubError, "12 REST calls left"):
            fake_github({}, remaining=12).require_budget(500)
        gh = fake_github({}, remaining=900)
        gh.require_budget(500)
        self.assertEqual(gh.calls, 0)

    def test_write_sends_a_json_body(self):
        run = FakeRun({f"POST repos/{REPO}/issues/3/comments": lambda body: {"id": 9}})
        gh = gr.GitHub(REPO, run=run, sleep=lambda s: None)
        self.assertEqual(gh.write("POST", f"repos/{REPO}/issues/3/comments", {"body": "hi"}),
                         {"id": 9})
        self.assertEqual(json.loads(run.writes()[0][2]), {"body": "hi"})

    def test_ref_paths_quote_branch_names(self):
        self.assertEqual(gr.GitHub(REPO).ref_path("feat/a#b"),
                         "repos/o/r/git/refs/heads/feat/a%23b")


class TimelineTests(unittest.TestCase):
    def test_posts_orders_body_comments_and_submitted_reviews(self):
        pr = {"created_at": stamp(0), "user": {"login": "author"}, "body": "B", "html_url": "pr"}
        events = [
            {"event": "reviewed", "submitted_at": stamp(2), "state": "approved",
             "commit_id": HEAD, "body": "R", "user": {"login": "rev"}, "html_url": "r"},
            {"event": "commented", "created_at": stamp(1), "body": "C",
             "user": {"login": "c"}, "html_url": "c"},
            {"event": "reviewed", "submitted_at": None, "state": "pending", "body": "P"},
            {"event": "committed", "sha": HEAD},
        ]
        found = gr.posts(pr, events)
        self.assertEqual([(p.kind, p.body, p.seq) for p in found],
                         [("body", "B", 0), ("comment", "C", 1), ("review", "R", 2)])
        self.assertEqual((found[2].state, found[2].commit), ("approved", HEAD))



class FenceTests(unittest.TestCase):
    LIVE = "RELEASED by=rev-1 reason=live"
    QUOTED = "RELEASED by=rev-2 reason=quoted"

    def read(self, body: str) -> list[str]:
        """The record lines that `unfenced_lines` keeps."""
        return [line for _, line in gr.unfenced_lines(body) if "RELEASED" in line]

    def test_inline_spans_and_indented_backticks_open_no_fence(self):
        for prefix in ("```foo``` is clean.", "```lean`", "    ```", "\t```"):
            with self.subTest(prefix=prefix):
                self.assertEqual(self.read(f"{prefix}\n{self.LIVE}\n"), [self.LIVE])

    def test_nested_and_list_item_fences_hide_their_lines(self):
        for body in ("1. Note:\n   - Example:\n     ```text\n"
                     f"     {self.QUOTED}\n     ```\n",
                     f"````markdown\n```\ninner\n```\n{self.QUOTED}\n````\n",
                     f"- ```text\n  {self.QUOTED}\n  ```\n"):
            with self.subTest(body=body):
                self.assertEqual(self.read(body), [])
                self.assertEqual(self.read(body + self.LIVE), [self.LIVE])

    def test_dedenting_past_an_unclosed_list_item_fence_ends_it(self):
        body = f"1. Note:\n   - Example:\n     ```text\n     {self.QUOTED}\n{self.LIVE}\n"
        self.assertEqual(gr.unfenced_lines(body)[-1], (4, self.LIVE))

    def test_thematic_breaks_open_no_list_item(self):
        for rule in ("* * *", "- - -", "***"):
            with self.subTest(rule=rule):
                self.assertEqual(self.read(f"{rule}\n    ```\n{self.LIVE}\n"), [self.LIVE])
        # `- * * *` opens a list item at column 2 and `1. * * *` one at column 3, so a fence is
        # code inside the item up to three columns further and plain text beyond that.
        for opening, fenced, plain in (("- * * *", 4, 6), ("1. * * *", 6, 7)):
            with self.subTest(opening=opening):
                pad = " " * fenced
                self.assertEqual(
                    self.read(f"{opening}\n{pad}```\n{pad}{self.LIVE}\n{pad}```\n"), [])
                self.assertEqual(
                    self.read(f"{opening}\n{' ' * plain}```\n{self.LIVE}\n"), [self.LIVE])

    def test_long_runs_of_list_markers_take_linear_time(self):
        for payload in ("- " * 50_000 + "x", "1. " * 30_000 + "x", "- " * 50_000 + "* * *",
                        "- " * 50_000):
            with self.subTest(payload=payload[:12]):
                self.assertEqual(gr.unfenced_lines(f"{payload}\n{self.LIVE}\n")[-1],
                                 (1, self.LIVE))


class ReleaseTests(unittest.TestCase):
    RELEASED = "RELEASED by=`agy-1` reason=session stopped"

    def released(self, *later: gr.Post) -> gr.Post | None:
        return gr.open_release([post("", -1, kind="body", author="owner"), *later], "owner")

    def test_only_the_author_releases(self):
        mine = post(self.RELEASED, 1, seq=1, author="Owner")
        self.assertEqual(self.released(mine), mine)
        self.assertIsNone(self.released(post(self.RELEASED, 1, author="other",
                                             author_association="COLLABORATOR")))

    def test_a_collaborator_or_the_author_takes_over(self):
        mine = post(self.RELEASED, 1, seq=1, author="owner")
        outsider = post("TAKEOVER by=rand-1", 2, author="outsider", author_association="NONE")
        coordinator = post("**TAKEOVER by=coord-2**", 3, author="coord",
                           author_association="COLLABORATOR")
        returned = post("TAKEOVER by=owner-2", 2, author="owner", author_association="CONTRIBUTOR")
        again = post("RELEASED by=agy-2 reason=stopped again", 4, seq=4, author="owner")
        self.assertEqual(self.released(mine, outsider), mine)
        self.assertIsNone(self.released(mine, outsider, coordinator))
        self.assertIsNone(self.released(mine, returned))
        self.assertEqual(self.released(mine, coordinator, again), again)

    def test_fenced_lines_do_not_count(self):
        self.assertIsNone(self.released(post(f"```\n{self.RELEASED}\n```", 1, author="owner")))


class HelperTests(unittest.TestCase):
    def test_ages(self):
        self.assertEqual(gr.parse_age("14d"), timedelta(days=14))
        self.assertEqual(gr.parse_age("48h"), timedelta(hours=48))
        with self.assertRaises(ValueError):
            gr.parse_age("2w")
        self.assertEqual(gr.fmt_age(T0 + timedelta(hours=50), T0), "2d")
        self.assertEqual(gr.fmt_age(T0 + timedelta(minutes=30), T0), "30m")

    def test_parallel_keeps_order(self):
        self.assertEqual(gr.parallel(lambda n: n * n, range(6), 3), [0, 1, 4, 9, 16, 25])


if __name__ == "__main__":
    unittest.main()
