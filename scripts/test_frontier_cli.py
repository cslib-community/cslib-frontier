# Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Exercise the actual Lean entry point without Lake, GitHub credentials or a network."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


def page(*args, total=1, more=False):
    return {"data": {"repository": {"pullRequests": {
        "totalCount": total, "nodes": list(args), "pageInfo": {"hasNextPage": more},
    }}}}


def item(n=1, **fields):
    return dict(number=n, title="feat(SQL): join", url=f"https://example.org/{n}",
                author=None, isDraft=False, headRefOid="a" * 40, baseRefOid="b" * 40,
                updatedAt="2027-01-01T00:00:00Z") | fields


def paths(*names):
    return {"nodes": [{"path": p} for p in names]}


@unittest.skipUnless(shutil.which("lean"), "needs the pinned Lean toolchain")
class ContributorCLI(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.root = Path(temp.name)
        (cls.root / "scripts").mkdir()
        (cls.root / "roadmap").mkdir()
        for path in ("lean-toolchain", "frontier", "scripts/Frontier.lean"):
            shutil.copy(ROOT / path, cls.root / path)
        (cls.root / "roadmap/sample.md").write_text(
            "### Trees\n- **Matching** ([#23](https://github.com/cslib-community/"
            "cslib-frontier/issues/23)): find a matching.\n- **Flow:** capacities\n"
            "  More on cuts in [#42](https://github.com/cslib-community/cslib-frontier/issues/42).\n")
        # No writes are supported by this stand-in. Fail on any unrecognized request.
        gh = cls.root / "gh"
        gh.write_text("""#!/bin/sh
set -eu
[ "$1 $2 $3 $4 $5" = "api --hostname github.com graphql -f" ]
case "$6" in
  "query=query("*"pullRequest(number:"*) printf '%s' "$FILES" ;;
  "query=query("*) printf '%s' "$RESPONSE" ;;
  *) exit 99 ;;
esac
""")
        gh.chmod(0o755)
        git = cls.root / "git"
        git.write_text("""#!/bin/sh
case "$*" in
  "branch --show-current") echo feat/join ;;
  "rev-parse HEAD") echo 0123456789 ;;
  *) exit 99 ;;
esac
""")
        git.chmod(0o755)

    def cli(self, *args, data=None, files=None, stdin=None, code=0):
        proc = subprocess.run(
            [self.root / "frontier", *args, "--json"], cwd=self.root.parent, timeout=60,
            text=True, input=json.dumps(stdin), capture_output=True,
            env={**os.environ, "PATH": f"{self.root}:{os.environ['PATH']}",
                 "RESPONSE": json.dumps(data), "FILES": json.dumps(files)},
        )
        self.assertEqual(proc.returncode, code, proc.stderr + proc.stdout)
        if code == 2:
            self.assertTrue(proc.stderr)
            self.assertEqual(proc.stdout, "")
            return
        result = json.loads(proc.stdout)
        self.assertEqual(result["schema"], 1)
        self.assertEqual(result["command"], args[0])
        return result["data"]

    def test_read_only_offline_workflow(self):
        rows = self.cli("opportunities", "trees", "MATCH")["items"]
        self.assertEqual([(r["line"], r["issues"]) for r in rows], [(2, [23])])
        more = self.cli("opportunities", "cuts")["items"]
        self.assertEqual([(r["title"], r["line"], r["issues"]) for r in more], [("Flow", 3, [42])])
        for cmd in ("claim", "handoff"):
            draft = self.cli(cmd, "23", "builder", "the matching bound")
            self.assertFalse(draft["posted"])
            self.assertIn("Worker ID: builder\n", draft["draft"])
            self.assertIn("feat/join", draft["draft"])
            self.assertIn("the matching bound", draft["draft"])
        self.assertFalse((self.root / ".lake/packages").exists())

    def test_open_roadmap_excludes_closed_links_and_rejects_partial_results(self):
        issues = {"nodes": [item(42, title="Flow"), item(45, title="Support rotation")],
                  "totalCount": 2, "pageInfo": {"hasNextPage": False}}
        data = [{"data": {"repository": {"issues": issues}}}]
        other = self.cli("issues", "support", data=data)
        self.assertEqual([r["number"] for r in other["items"]], [45])
        live = self.cli("opportunities", "--open", data=data)
        self.assertTrue(live["openOnly"])
        self.assertEqual([(r["title"], r["issues"]) for r in live["items"]], [("Flow", [42])])
        issues["totalCount"] = 3
        self.cli("opportunities", "--open", data=data, code=2)

    def test_status_and_invalid_input(self):
        issue = {"__typename": "Issue", "title": "join", "state": "OPEN", "url": "https://example.org",
                 "bodyText": "SQL", "comments": {"totalCount": 0, "nodes": []},
                 "closedByPullRequestsReferences": {"totalCount": 0, "nodes": []}}
        data = {"data": {"repository": {"issueOrPullRequest": issue}}}
        self.assertEqual(self.cli("status", "1", data=data), issue)
        self.cli("status", "@secret", data=data, code=2)
        self.cli("status", "1", data={"errors": [{}], **data}, code=2)
        self.cli("conflicts", "../file", code=2)
        self.cli("opportunities", "--loop", code=2)
        self.cli("opportunities", "--json", code=2)
        self.cli("claim", "23", "builder", "extra\nline", code=2)

    def test_drafts_and_later_files_are_visible(self):
        a = item(isDraft=True, changedFiles=2, files=paths("SQLX/F.lean"))
        b = item(2, changedFiles=1, files=paths("SQL.lean"))
        data = [page(a, total=2, more=True), page(b, total=2)]
        def chunk(which, head="a"):
            return {"data": {"repository": {"pullRequest": dict(
                a, state="OPEN", headRefOid=head * 40, files=paths(which))}}}
        chunks = [chunk("SQLX/F.lean"), chunk("SQL/F.lean")]
        result = self.cli("conflicts", "./SQL/", data=data, files=chunks)
        self.assertEqual(result["scanned"], 2)
        self.assertEqual([r["matches"] for r in result["items"]], [["SQL/F.lean"]])
        self.assertEqual(self.cli("conflicts", "SQL", data=data, files=chunks[:1],
                                  code=3)["incomplete"], [1])
        self.cli("conflicts", "SQL", data=data, files=[chunk("SQL/F.lean", "c")], code=2)
        self.cli("conflicts", "SQL", data=data[:1], files=chunks, code=2)

    def test_maintenance_and_unknowns(self):
        check = {"commit": {"statusCheckRollup": {"state": "FAILURE"}}}
        a = item(mergeable="CONFLICTING", reviewDecision=None, commits={"nodes": [check]},
                 author={"login": "Example"})
        b = item(2, isDraft=True)
        c = item(3, mergeable="UNKNOWN", reviewDecision=None, commits={"nodes": []})
        d = item(4, mergeable="UNKNOWN", reviewDecision="CHANGES_REQUESTED", commits={"nodes": []})
        data = [page(a, b, c, d, total=4)]
        result = self.cli("maintenance", "sql", data=data)
        self.assertEqual([r["matches"] for r in result["items"]],
                         [["conflict", "checks failed"], ["changes requested"]])
        one = self.cli("maintenance", "--author", "example", "SQL", data=data)
        self.assertEqual([r["number"] for r in one["items"]], [1])
        self.cli("maintenance", data=[page(a, a, total=2)], code=2)

    def test_only_compare_matched_adjudications(self):
        good = {"workflow": "A", "caught": ["bound"], "unnecessary": 0}
        bad = {"workflow": "B", "caught": [], "unnecessary": 1}
        before = {"caseId": "before", "expected": ["bound"], "runs": [good, bad]}
        after = {"caseId": "after", "expected": [], "runs": [bad, dict(good, caught=[])]}
        scores = self.cli("evaluate", stdin=[before, after])["items"]
        self.assertEqual([(s["caught"], s["missed"], s["cleanCasesChallenged"],
                           s["unnecessary"]) for s in scores], [(1, 0, 0, 0), (0, 1, 1, 2)])
        for labels in ([before, before], [before, dict(after, runs=[bad])],
                       [dict(before, expected=[])], [dict(before, runs=[good, good])]):
            self.cli("evaluate", stdin=labels, code=2)
