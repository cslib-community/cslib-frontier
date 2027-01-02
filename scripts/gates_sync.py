#!/usr/bin/env python3
"""Keep the gates of every open pull request current, and enqueue the ones that are ready.

Usage: python3 scripts/gates_sync.py

`.github/workflows/gates.yml` runs one sweep at a time from `main`. A sweep reads all open pull
requests and derives everything from their present state, so it does not matter which event started
it or whether an earlier one was missed. For each pull request that is ready for review and not
queued it:

1. posts the advisory scan report of the head, from CI's `lean-advisory-notices` artifact, as the
   check run `advisory-scan` on that commit;
2. copies the decisions made on an earlier commit to the head when `scripts/check_restack.py` finds
   that both make the same change (a merge of `main`, a rebase, a mechanical conflict fix), unless
   the base branch changed in between;
3. marks each remaining gate that the diff needs (`gate_rules.py`) as pending;
4. adds the pull request to the merge queue when nothing blocks it.

Steps 2 and 3 wait until a stacked pull request is based on `main`.

Statuses and check runs use the ambient `gh` login. Enqueueing uses the token in `QUEUE_TOKEN`:
GitHub starts no merge-queue CI for entries that a workflow's own `GITHUB_TOKEN` adds. Without that
token the sweep only names the pull requests that are ready.
"""

from __future__ import annotations

from functools import cache, partial
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gates  # noqa: E402
from gate_rules import GATES  # noqa: E402
from gates import PullRequest, Stamp  # noqa: E402
import gh_records as gr  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
SCAN_ARTIFACT = "lean-advisory-notices"
CHECK_RUN_TEXT_LIMIT = 65_000
CARRIED = re.compile(r"^Carried from [0-9a-f]{12}: ")


@cache
def same_change(approved: str, new: str) -> bool:
    """Whether `new` makes exactly the change that `approved` made (scripts/check_restack.py)."""
    # `new` may contain a `main` newer than the one this sweep checked out.
    subprocess.run(["git", "fetch", "--quiet", "--no-tags", "origin",
                    "+refs/heads/main:refs/remotes/origin/main", approved, new],
                   cwd=ROOT, check=True)
    command = [sys.executable, "scripts/check_restack.py", approved, new]
    compared = subprocess.run(command, cwd=ROOT, check=False)
    if compared.returncode not in (0, 1):
        raise subprocess.CalledProcessError(compared.returncode, command)
    return compared.returncode == 0


def base_changed_since(pr: PullRequest, decision: Stamp) -> bool:
    """Whether the decision covered only the change on top of another pull request.

    Compared with `main`, the approved change then includes that lower pull request, which nobody
    reviewed here.
    """
    return (pr.interruption is not None and pr.interruption[1] == gates.BASE_CHANGED
            and pr.interruption[0] > decision.when)


def newer_decisions(pr: PullRequest) -> dict[str, tuple[str, Stamp]]:
    """The newest decision of each gate on an earlier commit, when the head has no newer status."""
    found: dict[str, tuple[str, Stamp]] = {}
    for sha, stamps in pr.earlier.items():
        for gate, stamp in stamps.items():
            current = found[gate][1] if gate in found else pr.stamps.get(gate)
            if not stamp.is_request and (current is None or stamp.when > current.when):
                found[gate] = (sha, stamp)
    return found


def sync_gates(gh: gr.GitHub, pr: PullRequest) -> None:
    if pr.base != "main":
        return
    earlier = newer_decisions(pr)
    for gate in GATES:
        current, note = pr.stamps.get(gate), ""
        if gate in earlier:
            sha, decision = earlier[gate]
            if not base_changed_since(pr, decision) and same_change(sha, pr.head):
                reason = CARRIED.sub("", decision.description)
                gates.post_status(gh, pr, pr.head, gate, decision.state,
                                  f"Carried from {gr.short(sha)}: {reason}", decision.url)
                continue
            note = f" (changed since {gr.short(sha)})"
        if gate in pr.required and (current is None or note and current.is_request):
            gates.post_status(gh, pr, pr.head, gate, "pending",
                              f"{gates.REQUIRED}{pr.required[gate]}{note}")


def read_scan(repo: str, run_id: int) -> str:
    with tempfile.TemporaryDirectory() as directory:
        subprocess.run(["gh", "run", "download", str(run_id), "--repo", repo,
                        "--name", SCAN_ARTIFACT, "--dir", directory], check=True, timeout=120)
        report = Path(directory, f"{SCAN_ARTIFACT}.md")
        return report.read_text(errors="replace") if report.is_file() else ""


def scan_runs(gh: gr.GitHub) -> dict[str, int]:
    """The CI run that holds the newest scan report of each recently checked commit."""
    listing = gh.get(f"repos/{gh.repo}/actions/artifacts?name={SCAN_ARTIFACT}&per_page=100")
    return {a["workflow_run"]["head_sha"]: a["workflow_run"]["id"]
            for a in reversed(listing["artifacts"]) if not a["expired"]}


def post_scan(gh: gr.GitHub, sha: str, run_id: int) -> None:
    if not (text := read_scan(gh.repo, run_id)):
        return
    gh.write("POST", f"repos/{gh.repo}/check-runs", {
        "name": gates.SCAN_CHECK, "head_sha": sha, "status": "completed", "conclusion": "neutral",
        "output": {"title": "Advisory scan report",
                   "summary": "Possible duplicates, long proofs and similar notices. Reviewers "
                              "read this before they decide.",
                   "text": text[:CHECK_RUN_TEXT_LIMIT]}})


def main() -> int:
    repo = os.environ.get("GITHUB_REPOSITORY", gr.REPO)
    gh = gr.GitHub(repo)
    queue = None
    if token := os.environ.get("QUEUE_TOKEN"):
        queue = gr.GitHub(repo, run=partial(subprocess.run, env={**os.environ, "GH_TOKEN": token}))
    pulls, freezes = gates.fetch_open(gh)
    active = [pr for pr in pulls if not pr.draft and pr.queue_position is None]
    scans = scan_runs(gh)
    failures = 0
    for pr in active:
        try:
            if pr.head in scans and (gates.SCAN_CHECK, gates.ACTIONS_APP) not in pr.checks:
                post_scan(gh, pr.head, scans[pr.head])
            decisions = newer_decisions(pr)
            if decisions or not gates.next_steps(gh, pr, freezes):
                # Compare first, then read again: the sweep may have run for minutes since it read
                # this pull request, and a decision made meanwhile counts.
                if pr.base == "main":
                    for sha, _ in decisions.values():
                        same_change(sha, pr.head)
                swept, (pr, freezes) = pr.head, gates.fetch(gh, pr.number)
                if pr.head != swept or pr.queue_position is not None:
                    continue
            sync_gates(gh, pr)
            if gates.next_steps(gh, pr, freezes):
                continue
            if queue is None:
                print(f"#{pr.number} at {pr.head} is ready for a coordinator to enqueue.")
            else:
                position = gates.enqueue(queue, pr)
                print(f"#{pr.number} at {pr.head} entered the merge queue at position {position}.")
        except (gr.GitHubError, subprocess.SubprocessError) as error:
            failures += 1
            print(f"::warning::#{pr.number}: {error}")
    print(f"{len(pulls)} open pull requests, {gh.calls} GitHub calls, {failures} failures.")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
