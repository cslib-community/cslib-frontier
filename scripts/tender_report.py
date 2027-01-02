#!/usr/bin/env python3
"""List every open pull request by who has to act next before it can enter the merge queue.

Usage: python3 scripts/tender_report.py [--pr N ...] [--json] [--repo OWNER/NAME]
       python3 scripts/tender_report.py --share [--days 7] [--ref origin/main] [--json]

Read-only. The report is `scripts/gates.py status` for all open pull requests, oldest first. One
that needs something from its author, or from the pull request it is stacked on, appears only there.
Any other appears under everyone who can act now, so that the review and the source check of one
pull request can run side by side. It also names the tracking issue of a broken `bump/next`.

`--share` instead prints an advisory, title-based per-author proxy for the improvement share
([policy/workflow.md](../policy/workflow.md#improvement-share)) from local Git history, without
REST calls: of the commits on `--ref`'s first-parent history in the last `--days` days, how many
have a `refactor`, `perf` or `style` title prefix. Because squash merges record only the Git author
display name and titles do not verify improvement evidence, a shared account combines its fleets
and the output is strictly advisory (not a gate). Authors with at least ten merges and a proxy
share below one in five are noted. Fetch first; a stale `--ref` gives a stale count.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import bump_next  # noqa: E402
import gates  # noqa: E402
import gh_records as gr  # noqa: E402

# The improvement share of policy/workflow.md#improvement-share.
IMPROVEMENT_TYPES = frozenset({"refactor", "perf", "style"})
SHARE_FLOOR = 5  # at least one improvement in every SHARE_FLOOR merges
SHARE_EXEMPT_BELOW = 10  # merges in the window
TITLE_TYPE = re.compile(r"(\w+)(?:\([^)]*\))?!?:")
BUMP_NEXT_SEARCH = ("search/issues?q=repo:{repo}+is:issue+is:open+in:title+"
                    "%22ci:+bump/next+needs+attention%22&per_page=10")

ACTIONABLE = {"coordinator": "Enqueue", "reviewer": "Review", "source checker": "Check sources",
              "maintainer": "Sign off"}
WAITING = {"CI": "Waiting for CI", "the queue freeze": "Waiting for the queue freeze",
           "another pull request": "Waiting for another pull request",
           "a lower pull request": "Waiting for the pull request below",
           "author": "Waiting for the author"}


@dataclass
class Row:
    pr: gates.PullRequest
    steps: list[gates.Step]

    def groups(self) -> set[str]:
        who = {step.who for step in self.steps} or {"coordinator"}
        for blocker in ("author", "a lower pull request"):
            if blocker in who:
                return {blocker}
        return who

    def text(self, group: str) -> str:
        own = [step.what for step in self.steps if step.who == group]
        return "; ".join(own) or ("ready: "
                                  f"`python3 scripts/gates.py enqueue {self.pr.number} {self.pr.head}`")

    def data(self) -> dict:
        return {"number": self.pr.number, "title": self.pr.title, "url": self.pr.url,
                "author": self.pr.author, "head": self.pr.head, "draft": self.pr.draft,
                "queue_position": self.pr.queue_position,
                "steps": [step._asdict() for step in self.steps]}


def build(gh: gr.GitHub, numbers: list[int] | None) -> tuple[list[Row], list[int]]:
    pulls, freezes = gates.fetch_open(gh)
    return [Row(pr, [] if pr.queue_position is not None else gates.next_steps(gh, pr, freezes))
            for pr in pulls if not numbers or pr.number in numbers], freezes


def bump_next_issue(gh: gr.GitHub) -> dict | None:
    found = gh.get(BUMP_NEXT_SEARCH.format(repo=gh.repo))["items"]
    return next((item for item in found if item["title"] == bump_next.ISSUE_TITLE
                 and bump_next.is_trusted_issue_post(item)), None)


def render(rows: list[Row], freezes: list[int], bump_issue: dict | None) -> str:
    now = gr.utcnow()
    queued = sorted((r for r in rows if r.pr.queue_position is not None),
                    key=lambda r: r.pr.queue_position or 0)
    open_rows = [r for r in rows if r.pr.queue_position is None]
    drafts = [r for r in open_rows if r.pr.draft]
    out = ["# Open pull requests by who acts next", "",
           f"{len(rows)} open, {len(queued)} in the merge queue, {len(drafts)} drafts."]
    if freezes:
        out.append(f"The merge queue is frozen by {', '.join(f'#{n}' for n in freezes)}.")
    if bump_issue:
        age = gr.fmt_age(now, gr.parse_time(bump_issue["created_at"]))
        out.append(f"`bump/next` needs attention: [#{bump_issue['number']}]"
                   f"({bump_issue['html_url']}), open for {age}.")
    for group, heading in {**ACTIONABLE, **WAITING}.items():
        members = [r for r in open_rows if not r.pr.draft and group in r.groups()]
        if not members:
            continue
        out += ["", f"## {heading} ({len(members)})", ""]
        for row in members:
            title = gr.excerpt(row.pr.title, 70)
            out.append(f"- [#{row.pr.number}]({row.pr.url}) {title} (@{row.pr.author}): "
                       f"{row.text(group)}")
    return "\n".join(out)


def improvement_share(log: str) -> list[dict]:
    """Tally `author<TAB>subject` lines into an advisory title-based per-author proxy."""
    counts: dict[str, list[int]] = {}
    for line in log.splitlines():
        author, _, subject = line.partition("\t")
        if not subject:
            continue
        kind = TITLE_TYPE.match(subject)
        tally = counts.setdefault(author, [0, 0])
        tally[0] += 1
        tally[1] += bool(kind and kind.group(1) in IMPROVEMENT_TYPES)
    return sorted(({"author": author, "merged": merged, "improvements": improved,
                    "below": merged >= SHARE_EXEMPT_BELOW and SHARE_FLOOR * improved < merged}
                   for author, (merged, improved) in counts.items()),
                  key=lambda row: (-row["merged"], row["author"]))


def render_share(rows: list[dict], ref: str, days: int) -> str:
    out = [
        f"# Advisory improvement-share proxy on `{ref}` over the last {days} days",
        "",
        "Advisory, title-based per-author proxy only: groups by Git author display name "
        "(combining fleets on a shared account) and counts `refactor`/`perf`/`style` title "
        "prefixes without verifying improvement evidence. Authors with fewer than "
        f"{SHARE_EXEMPT_BELOW} merges are exempt.",
        "",
        "| Author | Merged | Title-matched | Share | Advisory |",
        "|---|---:|---:|---:|---|",
    ]
    out += [f"| {gr.markdown_cell(r['author'])} | {r['merged']} | {r['improvements']} | "
            f"{100 * r['improvements'] // r['merged']}% | "
            f"{'proxy below one in five' if r['below'] else ''} |"
            for r in rows]
    return "\n".join(out)


def _validate_git_ref(ref: str) -> str:
    if not ref or ref.startswith("-") or any(ord(ch) < 0x20 or ord(ch) == 0x7F for ch in ref):
        raise ValueError(f"invalid git ref `{ref}`")
    return ref


def run_share(args: argparse.Namespace) -> int:
    try:
        _validate_git_ref(args.ref)
        log = subprocess.run(
            ["git", "log", "--first-parent", f"--since={args.days} days ago",
             "--format=%an%x09%s", "--end-of-options", args.ref, "--"],
            cwd=Path(__file__).resolve().parents[1], capture_output=True, text=True,
            check=True).stdout
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"tender_report: cannot read `{args.ref}`: {error}", file=sys.stderr)
        return 2
    rows = improvement_share(log)
    if args.json:
        print(json.dumps({"ref": args.ref, "days": args.days, "exempt_below": SHARE_EXEMPT_BELOW,
                          "authors": rows}, indent=2))
    else:
        print(render_share(rows, args.ref, args.days))
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--pr", type=int, action="append", help="only these PRs (repeatable)")
    parser.add_argument("--json", action="store_true", help="print JSON instead of Markdown")
    parser.add_argument("--repo", default=gr.REPO)
    parser.add_argument("--share", action="store_true",
                        help="print an advisory title-based per-author improvement-share proxy "
                             "from local Git history instead")
    parser.add_argument("--days", type=int, default=7, help="window for --share (default 7)")
    parser.add_argument("--ref", default="origin/main", help="history for --share")
    args = parser.parse_args(argv)
    if args.days < 0:
        parser.error("--days must be non-negative")
    if args.share:
        return run_share(args)
    gh = gr.GitHub(args.repo)
    try:
        rows, freezes = build(gh, args.pr)
        bump_issue = None if args.pr else bump_next_issue(gh)
    except gr.GitHubError as error:
        print(f"tender_report: {error}", file=sys.stderr)
        return 2
    if args.json:
        print(json.dumps({"frozen_by": freezes,
                          "bump_next_issue": bump_issue and bump_issue["html_url"],
                          "pulls": [row.data() for row in rows]}, indent=2))
    else:
        print(render(rows, freezes, bump_issue))
    return 0


if __name__ == "__main__":
    sys.exit(main())
