#!/usr/bin/env python3
"""Bounded daily hygiene sweep for stale draft/conflicting PRs and inactive issues.

Usage: python3 -B scripts/ci/stale_hygiene.py [--repo OWNER/NAME] [--apply]
           [--draft-days 7] [--conflicting-pr-days 14]
           [--merged-issue-days 14] [--dormant-issue-days 21]
           [--max-per-run 25]

Dry-run by default; pass `--apply` to execute closures.

Protections (never closed automatically):
- Any PR or issue carrying a label in `PROTECTED_LABELS` (`keep-open`, `pinned`, `queue-freeze`).
- Any PR currently in the merge queue, or updated/committed within the grace window.
- Any issue referenced by `#N` in `ROADMAP.md`, `AGENTS.md`, `CONTRIBUTING.md`, `README.md`,
  `policy/*.md`, or `results/*.md`.
- Any issue cross-referenced by a currently open PR (unless that PR is also closed in the same run),
  or authored by `github-actions` / `github-actions[bot]`.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import re
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
DEFAULT_REPO = "cslib-community/cslib-frontier"
PROTECTED_LABELS: frozenset[str] = frozenset({"keep-open", "pinned", "queue-freeze"})
PROTECTED_ISSUE_AUTHORS: frozenset[str] = frozenset({"github-actions", "github-actions[bot]", "app/github-actions"})
ISSUE_REF_RE = re.compile(r"#(\d{1,6})\b")

STALE_DRAFT_COMMENT = (
    "Closing this inactive conflicting draft PR ({days}+ days without updates) to keep the "
    "open PR queue tidy — feel free to reopen or open a fresh PR anytime when ready to resume."
)
STALE_PR_COMMENT = (
    "Closing this stale conflicting PR ({days}+ days without commits) to keep the open PR "
    "queue tidy — feel free to reopen or open a fresh PR anytime if you resume work on it."
)


def parse_iso(ts: str | None) -> dt.datetime | None:
  if not ts:
    return None
  try:
    return dt.datetime.fromisoformat(ts.replace("Z", "+00:00"))
  except ValueError:
    return None


def collect_doc_referenced_issues(repo_root: Path = ROOT) -> set[int]:
  """Return every `#N` referenced in core docs, policy files, or results audit tables."""
  refs: set[int] = set()
  paths: list[Path] = [
      repo_root / name for name in ("ROADMAP.md", "AGENTS.md", "CONTRIBUTING.md", "README.md")
  ]
  for sub in ("policy", "results"):
    d = repo_root / sub
    if d.is_dir():
      paths.extend(sorted(d.glob("*.md")))
  for p in paths:
    if not p.is_file():
      continue
    txt = p.read_text(encoding="utf-8", errors="ignore")
    for m in ISSUE_REF_RE.finditer(txt):
      refs.add(int(m.group(1)))
  return refs


def select_stale_prs(
    prs: list[dict[str, Any]],
    now: dt.datetime,
    *,
    draft_days: float = 7.0,
    conflicting_pr_days: float = 14.0,
) -> list[dict[str, Any]]:
  """Return PRs eligible for stale closure under conservative conflict + inactivity rules."""
  selected: list[dict[str, Any]] = []
  for p in prs:
    if p.get("isInMergeQueue"):
      continue
    labels = {str(lbl.get("name") or "").lower() for lbl in ((p.get("labels") or {}).get("nodes") or [])}
    if labels & PROTECTED_LABELS:
      continue
    if str(p.get("mergeable") or "").upper() != "CONFLICTING":
      continue
    upd = parse_iso(p.get("updatedAt"))
    if upd is None:
      continue
    upd_days = (now - upd).total_seconds() / 86400.0
    commits = ((p.get("commits") or {}).get("nodes") or [])
    cdate = (commits[-1].get("commit") or {}).get("committedDate") if commits else p.get("createdAt")
    c_dt = parse_iso(cdate) or upd
    commit_days = (now - c_dt).total_seconds() / 86400.0

    is_draft = bool(p.get("isDraft"))
    if is_draft and upd_days >= draft_days and commit_days >= draft_days:
      selected.append({
          "number": int(p["number"]),
          "reason": "stale_conflicting_draft",
          "days": int(min(upd_days, commit_days)),
          "comment": STALE_DRAFT_COMMENT.format(days=int(draft_days)),
      })
    elif (not is_draft) and commit_days >= conflicting_pr_days and upd_days >= 3.0:
      selected.append({
          "number": int(p["number"]),
          "reason": "stale_conflicting_pr",
          "days": int(commit_days),
          "comment": STALE_PR_COMMENT.format(days=int(conflicting_pr_days)),
      })
  selected.sort(key=lambda r: (-r["days"], r["number"]))
  return selected


def select_stale_issues(
    issues: list[dict[str, Any]],
    now: dt.datetime,
    *,
    doc_refs: set[int],
    closing_pr_nums: set[int] | None = None,
    merged_issue_days: float = 14.0,
    dormant_issue_days: float = 21.0,
) -> list[dict[str, Any]]:
  """Return inactive issues eligible for `not_planned` closure."""
  closing_prs = closing_pr_nums or set()
  selected: list[dict[str, Any]] = []
  for it in issues:
    num = int(it["number"])
    if num in doc_refs:
      continue
    author = str(((it.get("author") or {}).get("login")) or "").lower()
    if author in PROTECTED_ISSUE_AUTHORS:
      continue
    labels = {str(lbl.get("name") or "").lower() for lbl in ((it.get("labels") or {}).get("nodes") or [])}
    if labels & PROTECTED_LABELS:
      continue
    upd = parse_iso(it.get("updatedAt"))
    if upd is None:
      continue
    upd_days = (now - upd).total_seconds() / 86400.0
    refs = [
        x.get("source")
        for x in ((it.get("timelineItems") or {}).get("nodes") or [])
        if isinstance(x, dict) and (x.get("source") or {}).get("__typename") == "PullRequest"
    ]
    live_open_prs = [
        p for p in refs if p.get("state") == "OPEN" and int(p["number"]) not in closing_prs
    ]
    if live_open_prs:
      continue
    has_merged = any(p.get("merged") for p in refs)
    if has_merged and upd_days >= merged_issue_days:
      selected.append({
          "number": num,
          "reason": "inactive_merged_milestone",
          "days": int(upd_days),
      })
    elif (not has_merged) and upd_days >= dormant_issue_days:
      selected.append({
          "number": num,
          "reason": "dormant_no_pr",
          "days": int(upd_days),
      })
  selected.sort(key=lambda r: (-r["days"], r["number"]))
  return selected


def _graphql_paginate(owner: str, name: str, query: str, field: str) -> list[dict[str, Any]]:
  items: list[dict[str, Any]] = []
  cursor: str | None = None
  while True:
    cmd = ["gh", "api", "graphql", "-f", f"query={query}", "-f", f"owner={owner}", "-f", f"name={name}"]
    if cursor:
      cmd.extend(["-f", f"cursor={cursor}"])
    out = subprocess.check_output(cmd, text=True)
    block = json.loads(out)["data"]["repository"][field]
    items.extend(block.get("nodes") or [])
    page = block.get("pageInfo") or {}
    if not page.get("hasNextPage"):
      break
    cursor = page.get("endCursor")
  return items


PR_QUERY = """
query($owner: String!, $name: String!, $cursor: String) {
  repository(owner: $owner, name: $name) {
    pullRequests(states: OPEN, first: 40, after: $cursor, orderBy: {field: UPDATED_AT, direction: ASC}) {
      pageInfo { hasNextPage endCursor }
      nodes {
        number isDraft isInMergeQueue mergeable createdAt updatedAt
        labels(first: 10) { nodes { name } }
        commits(last: 1) { nodes { commit { committedDate } } }
      }
    }
  }
}
"""

ISSUE_QUERY = """
query($owner: String!, $name: String!, $cursor: String) {
  repository(owner: $owner, name: $name) {
    issues(states: OPEN, first: 50, after: $cursor, orderBy: {field: UPDATED_AT, direction: ASC}) {
      pageInfo { hasNextPage endCursor }
      nodes {
        number updatedAt
        author { login }
        labels(first: 10) { nodes { name } }
        timelineItems(first: 10, itemTypes: [CROSS_REFERENCED_EVENT]) {
          nodes {
            ... on CrossReferencedEvent {
              source {
                __typename
                ... on PullRequest { number state merged }
              }
            }
          }
        }
      }
    }
  }
}
"""


def main(argv: list[str] | None = None) -> int:
  p = argparse.ArgumentParser(description="Bounded daily stale PR and inactive issue hygiene.")
  p.add_argument("--repo", default=DEFAULT_REPO)
  p.add_argument("--apply", action="store_true", help="Actually close eligible items (default: dry-run).")
  p.add_argument("--draft-days", type=float, default=7.0)
  p.add_argument("--conflicting-pr-days", type=float, default=14.0)
  p.add_argument("--merged-issue-days", type=float, default=14.0)
  p.add_argument("--dormant-issue-days", type=float, default=21.0)
  p.add_argument("--max-per-run", type=int, default=25)
  args = p.parse_args(argv)

  owner, name = args.repo.split("/", 1)
  now = dt.datetime.now(dt.timezone.utc)
  doc_refs = collect_doc_referenced_issues(ROOT)
  prs = _graphql_paginate(owner, name, PR_QUERY, "pullRequests")
  issues = _graphql_paginate(owner, name, ISSUE_QUERY, "issues")

  stale_prs = select_stale_prs(
      prs, now, draft_days=args.draft_days, conflicting_pr_days=args.conflicting_pr_days
  )[: max(0, args.max_per_run)]
  stale_issues = select_stale_issues(
      issues,
      now,
      doc_refs=doc_refs,
      closing_pr_nums={r["number"] for r in stale_prs},
      merged_issue_days=args.merged_issue_days,
      dormant_issue_days=args.dormant_issue_days,
  )[: max(0, args.max_per_run)]

  summary = {
      "repo": args.repo,
      "apply": args.apply,
      "protected_doc_refs": len(doc_refs),
      "open_prs": len(prs),
      "open_issues": len(issues),
      "selected_prs": stale_prs,
      "selected_issues": stale_issues,
  }
  print(json.dumps(summary, indent=2))

  if not args.apply:
    return 0

  for rec in stale_prs:
    num = rec["number"]
    subprocess.run(
        ["gh", "api", "-X", "POST", f"repos/{args.repo}/issues/{num}/comments", "-f", f"body={rec['comment']}"],
        check=False,
    )
    time.sleep(0.5)
    subprocess.run(
        ["gh", "api", "-X", "PATCH", f"repos/{args.repo}/pulls/{num}", "-f", "state=closed"],
        check=True,
    )
    time.sleep(0.8)

  for rec in stale_issues:
    num = rec["number"]
    subprocess.run(
        [
            "gh", "api", "-X", "PATCH", f"repos/{args.repo}/issues/{num}",
            "-f", "state=closed", "-f", "state_reason=not_planned",
        ],
        check=True,
    )
    time.sleep(0.8)

  return 0


if __name__ == "__main__":
  raise SystemExit(main())
