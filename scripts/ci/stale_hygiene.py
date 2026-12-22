#!/usr/bin/env python3
"""Bounded daily hygiene sweep for stale draft/conflicting PRs and inactive issues.

Usage: python3 -B scripts/ci/stale_hygiene.py [--repo OWNER/NAME] [--apply]
           [--draft-days 7] [--conflicting-pr-days 14]
           [--merged-issue-days 14] [--dormant-issue-days 21]
           [--max-per-run 25]

Dry-run by default; pass `--apply` to execute closures.

Protections (never closed automatically):
- Any PR or issue carrying a label in `PROTECTED_LABELS` (`keep-open`, `pinned`, `queue-freeze`),
  or whose GraphQL `labels` list is truncated (`hasNextPage`).
- Any PR currently in the merge queue, or created/pushed/committed/updated within the grace window.
- Any issue referenced by `#N` or full repo `/issues/N` URL in `ROADMAP.md`, `AGENTS.md`,
  `CONTRIBUTING.md`, `README.md`, `roadmap/*.md`, `policy/*.md`, or `results/*.md`.
- Any issue whose GraphQL `timelineItems` cross-reference list is truncated (`hasPreviousPage`),
  cross-referenced by a currently open PR in the target repository (unless that PR is also closed
  in the same run), or authored by `github-actions` / `github-actions[bot]`.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import re
import subprocess
import time
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
DEFAULT_REPO = "cslib-community/cslib-frontier"
PROTECTED_LABELS: frozenset[str] = frozenset({"keep-open", "pinned", "queue-freeze"})
PROTECTED_ISSUE_AUTHORS: frozenset[str] = frozenset(
    {"github-actions", "github-actions[bot]", "app/github-actions"}
)
HASH_ISSUE_REF_RE = re.compile(r"(?<![/\w])#(\d+)\b")
MAX_PER_RUN_CEILING = 100
GH_READ_TIMEOUT_SEC = 60
GH_WRITE_TIMEOUT_SEC = 30

STALE_DRAFT_COMMENT = (
    "Closing this inactive conflicting draft PR ({days}+ days without updates) to keep the "
    "open PR queue tidy — feel free to reopen or open a fresh PR anytime when ready to resume."
)
STALE_PR_COMMENT = (
    "Closing this stale conflicting PR ({days}+ days without commits) to keep the open PR "
    "queue tidy — feel free to reopen or open a fresh PR anytime if you resume work on it."
)


def parse_iso(ts: str | None) -> dt.datetime | None:
  if not ts or not isinstance(ts, str):
    return None
  try:
    parsed = dt.datetime.fromisoformat(ts.replace("Z", "+00:00"))
  except ValueError:
    return None
  if parsed.tzinfo is None:
    return None
  return parsed


def collect_doc_referenced_issues(repo_root: Path = ROOT, repo: str = DEFAULT_REPO) -> set[int]:
  """Return every `#N` and repo `/issues/N` URL referenced in core docs, roadmap, policy, or results."""
  refs: set[int] = set()
  url_re = re.compile(rf"https?://github\.com/{re.escape(repo)}/issues/(\d+)\b", re.IGNORECASE)
  paths: list[Path] = [
      repo_root / name for name in ("ROADMAP.md", "AGENTS.md", "CONTRIBUTING.md", "README.md")
  ]
  for sub in ("policy", "results", "roadmap"):
    d = repo_root / sub
    if d.is_dir():
      paths.extend(sorted(d.rglob("*.md")))
  for p in paths:
    if not p.is_file():
      continue
    txt = p.read_text(encoding="utf-8", errors="ignore")
    for m in HASH_ISSUE_REF_RE.finditer(txt):
      refs.add(int(m.group(1)))
    for m in url_re.finditer(txt):
      refs.add(int(m.group(1)))
  return refs


def _extract_labels(item: dict[str, Any]) -> tuple[set[str], bool]:
  """Return (lowercase label names, truncated_flag)."""
  lbl_conn = item.get("labels") or {}
  page = lbl_conn.get("pageInfo") or {}
  if page.get("hasNextPage"):
    return set(), True
  names: set[str] = set()
  for node in lbl_conn.get("nodes") or []:
    if isinstance(node, dict) and node.get("name"):
      names.add(str(node["name"]).lower())
  return names, False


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
    if not isinstance(p, dict) or p.get("number") is None:
      continue
    if p.get("isInMergeQueue"):
      continue
    labels, labels_truncated = _extract_labels(p)
    if labels_truncated or (labels & PROTECTED_LABELS):
      continue
    if str(p.get("mergeable") or "").upper() != "CONFLICTING":
      continue
    upd = parse_iso(p.get("updatedAt"))
    if upd is None:
      continue
    upd_days = (now - upd).total_seconds() / 86400.0

    # Measure code activity from the newest of createdAt, pushedDate, and committedDate so a
    # freshly opened PR containing an older cherry-picked or locally aged commit is never closed early.
    code_times: list[dt.datetime] = []
    created_dt = parse_iso(p.get("createdAt"))
    if created_dt is not None:
      code_times.append(created_dt)
    commits_nodes = [n for n in ((p.get("commits") or {}).get("nodes") or []) if isinstance(n, dict)]
    if commits_nodes:
      c_obj = commits_nodes[-1].get("commit")
      if isinstance(c_obj, dict):
        for field in ("pushedDate", "committedDate"):
          parsed = parse_iso(c_obj.get(field))
          if parsed is not None:
            code_times.append(parsed)
    latest_code_dt = max(code_times) if code_times else upd
    code_days = (now - latest_code_dt).total_seconds() / 86400.0

    is_draft = bool(p.get("isDraft"))
    if is_draft and upd_days >= draft_days and code_days >= draft_days:
      selected.append({
          "number": int(p["number"]),
          "reason": "stale_conflicting_draft",
          "days": int(min(upd_days, code_days)),
          "comment": STALE_DRAFT_COMMENT.format(days=int(draft_days)),
      })
    elif (not is_draft) and code_days >= conflicting_pr_days and upd_days >= 3.0:
      selected.append({
          "number": int(p["number"]),
          "reason": "stale_conflicting_pr",
          "days": int(code_days),
          "comment": STALE_PR_COMMENT.format(days=int(conflicting_pr_days)),
      })
  selected.sort(key=lambda r: (-r["days"], r["number"]))
  return selected


def select_stale_issues(
    issues: list[dict[str, Any]],
    now: dt.datetime,
    *,
    doc_refs: set[int],
    repo: str = DEFAULT_REPO,
    closing_pr_nums: set[int] | None = None,
    merged_issue_days: float = 14.0,
    dormant_issue_days: float = 21.0,
) -> list[dict[str, Any]]:
  """Return inactive issues eligible for `not_planned` closure."""
  closing_prs = closing_pr_nums or set()
  repo_lower = repo.lower()
  selected: list[dict[str, Any]] = []
  for it in issues:
    if not isinstance(it, dict) or it.get("number") is None:
      continue
    num = int(it["number"])
    if num in doc_refs:
      continue
    author = str(((it.get("author") or {}).get("login")) or "").lower()
    if author in PROTECTED_ISSUE_AUTHORS:
      continue
    labels, labels_truncated = _extract_labels(it)
    if labels_truncated or (labels & PROTECTED_LABELS):
      continue
    upd = parse_iso(it.get("updatedAt"))
    if upd is None:
      continue
    upd_days = (now - upd).total_seconds() / 86400.0

    tl_conn = it.get("timelineItems") or {}
    tl_page = tl_conn.get("pageInfo") or {}
    # Fail safe: if cross-references are truncated, skip rather than risk missing an open PR.
    if tl_page.get("hasPreviousPage") or tl_page.get("hasNextPage"):
      continue

    refs: list[dict[str, Any]] = []
    for x in tl_conn.get("nodes") or []:
      if not isinstance(x, dict):
        continue
      src = x.get("source")
      if not isinstance(src, dict) or src.get("__typename") != "PullRequest":
        continue
      src_repo = str(((src.get("repository") or {}).get("nameWithOwner")) or "").lower()
      if src_repo and src_repo != repo_lower:
        continue
      if src.get("number") is None:
        continue
      refs.append(src)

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


def _graphql_paginate(
    owner: str,
    name: str,
    query: str,
    field: str,
    *,
    runner: Any = subprocess.run,
) -> list[dict[str, Any]]:
  items: list[dict[str, Any]] = []
  cursor: str | None = None
  seen_cursors: set[str] = set()
  while True:
    cmd = ["gh", "api", "graphql", "-f", f"query={query}", "-f", f"owner={owner}", "-f", f"name={name}"]
    if cursor:
      cmd.extend(["-f", f"cursor={cursor}"])
    proc = runner(cmd, capture_output=True, text=True, timeout=GH_READ_TIMEOUT_SEC, check=False)
    if proc.returncode != 0:
      raise RuntimeError(f"gh api graphql failed (rc={proc.returncode}): {(proc.stderr or proc.stdout).strip()[:240]}")
    payload = json.loads(proc.stdout)
    if payload.get("errors"):
      raise RuntimeError(f"GraphQL returned errors (fail-closed): {str(payload['errors'])[:240]}")
    block = (((payload.get("data") or {}).get("repository")) or {}).get(field)
    if not isinstance(block, dict):
      raise RuntimeError(f"GraphQL response missing repository.{field}")
    for node in block.get("nodes") or []:
      if isinstance(node, dict):
        items.append(node)
    page = block.get("pageInfo") or {}
    if not page.get("hasNextPage"):
      break
    next_cursor = page.get("endCursor")
    if not next_cursor or not isinstance(next_cursor, str) or next_cursor in seen_cursors:
      raise RuntimeError(f"GraphQL pagination cursor stalled/repeated for {field}: {next_cursor!r}")
    seen_cursors.add(next_cursor)
    cursor = next_cursor
  return items


PR_QUERY = """
query($owner: String!, $name: String!, $cursor: String) {
  repository(owner: $owner, name: $name) {
    pullRequests(states: OPEN, first: 40, after: $cursor, orderBy: {field: UPDATED_AT, direction: ASC}) {
      pageInfo { hasNextPage endCursor }
      nodes {
        number isDraft isInMergeQueue mergeable createdAt updatedAt
        labels(first: 50) { pageInfo { hasNextPage } nodes { name } }
        commits(last: 1) { nodes { commit { committedDate pushedDate } } }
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
        labels(first: 50) { pageInfo { hasNextPage } nodes { name } }
        timelineItems(last: 100, itemTypes: [CROSS_REFERENCED_EVENT]) {
          pageInfo { hasPreviousPage }
          nodes {
            ... on CrossReferencedEvent {
              source {
                __typename
                ... on PullRequest { number state merged repository { nameWithOwner } }
              }
            }
          }
        }
      }
    }
  }
}
"""


def _validate_args(args: argparse.Namespace) -> None:
  if "/" not in args.repo or len(args.repo.split("/")) != 2 or not all(args.repo.split("/")):
    raise ValueError(f"--repo must be OWNER/NAME, got {args.repo!r}")
  for flag, val in (
      ("--draft-days", args.draft_days),
      ("--conflicting-pr-days", args.conflicting_pr_days),
      ("--merged-issue-days", args.merged_issue_days),
      ("--dormant-issue-days", args.dormant_issue_days),
  ):
    if val < 1.0:
      raise ValueError(f"{flag} must be >= 1, got {val}")
  if not (0 <= args.max_per_run <= MAX_PER_RUN_CEILING):
    raise ValueError(f"--max-per-run must be in [0, {MAX_PER_RUN_CEILING}], got {args.max_per_run}")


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
  _validate_args(args)

  owner, name = args.repo.split("/", 1)
  now = dt.datetime.now(dt.timezone.utc)
  doc_refs = collect_doc_referenced_issues(ROOT, repo=args.repo)
  prs = _graphql_paginate(owner, name, PR_QUERY, "pullRequests")
  issues = _graphql_paginate(owner, name, ISSUE_QUERY, "issues")

  stale_prs = select_stale_prs(
      prs, now, draft_days=args.draft_days, conflicting_pr_days=args.conflicting_pr_days
  )[: args.max_per_run]
  stale_issues = select_stale_issues(
      issues,
      now,
      doc_refs=doc_refs,
      repo=args.repo,
      closing_pr_nums={r["number"] for r in stale_prs},
      merged_issue_days=args.merged_issue_days,
      dormant_issue_days=args.dormant_issue_days,
  )[: args.max_per_run]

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
        timeout=GH_WRITE_TIMEOUT_SEC,
        check=False,
    )
    time.sleep(0.5)
    subprocess.run(
        ["gh", "api", "-X", "PATCH", f"repos/{args.repo}/pulls/{num}", "-f", "state=closed"],
        timeout=GH_WRITE_TIMEOUT_SEC,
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
        timeout=GH_WRITE_TIMEOUT_SEC,
        check=True,
    )
    time.sleep(0.8)

  return 0


if __name__ == "__main__":
  raise SystemExit(main())
