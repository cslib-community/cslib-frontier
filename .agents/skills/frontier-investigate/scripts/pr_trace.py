#!/usr/bin/env python3
"""Read one Frontier PR timeline as evidence, without judging eligibility or retaining post text."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "scripts"))
from gate_rules import GATES  # noqa: E402
import gh_records as gr  # noqa: E402


TRANSITIONS = {
    "ready_for_review", "convert_to_draft", "closed", "reopened", "merged",
    "added_to_merge_queue", "removed_from_merge_queue", "review_dismissed",
    "head_ref_force_pushed", "base_ref_changed",
}


def snapshot(pr: dict) -> dict:
    return {"number": pr["number"], "openedAt": pr["created_at"], "updatedAt": pr["updated_at"],
            "head": pr["head"]["sha"], "state": "merged" if pr["merged_at"] else pr["state"],
            "draft": pr["draft"]}


def trace(github: gr.GitHub, number: int) -> dict:
    endpoint = f"repos/{gr.REPO}/pulls/{number}"
    pr = github.get(endpoint)
    initial = snapshot(pr)
    events = github.timeline(number)
    if initial != snapshot(github.get(endpoint)):
        raise ValueError(f"PR #{number} changed during collection. Retry the lookup.")

    rows = [{"at": event["created_at"], "kind": event["event"]}
            for event in events if event["event"] in TRANSITIONS]
    for post in gr.posts(pr, events):
        if post.kind == "body":
            continue
        row = {"at": post.when.isoformat().replace("+00:00", "Z"),
               "kind": post.kind, "url": post.url}
        if post.kind == "review":
            row.update(state=post.state, commit=post.commit)
        rows.append(row)
    for commit in [event["sha"] for event in events if event["event"] == "committed"]:
        rows += [{"at": status["created_at"], "kind": "gate", "gate": status["context"],
                  "state": status["state"], "commit": commit, "reason": status["description"]}
                 for status in github.get_all(
                     f"repos/{gr.REPO}/commits/{commit}/statuses?per_page=100")
                 if status["context"] in GATES]

    return {"pr": initial, "collectedAt": gr.utcnow().isoformat(),
            "events": sorted(rows, key=lambda row: gr.parse_time(row["at"])),
            "limits": "Public records only. Independence and current applicability are unchecked. "
                      "Gates are read on the commits still in the pull request, not on ones a "
                      "force push removed."}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("number", type=int, help="Frontier pull request number")
    args = parser.parse_args()
    if args.number <= 0:
        parser.error("Use a positive PR number.")
    try:
        result = trace(gr.GitHub(), args.number)
    except (gr.GitHubError, OSError, subprocess.TimeoutExpired, KeyError, TypeError, ValueError) as e:
        parser.exit(1, f"Could not read the PR timeline: {e}\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
