#!/usr/bin/env python3
"""Hold a pull-request or merge-group Lean build while `main` builds its first cache on new pins.

The snapshot it waits for is the `.lake/packages` entry of the Actions cache
(scripts/cache/README.md).

After a change of `lean-toolchain` or `lake-manifest.json`, no snapshot matches until the first
`main` build on the new pins has saved one, and a build that starts before then compiles
everything from scratch. `--should-wait` runs as a bounded pre-check in `select-checks` (`id:
cold-cache`), emitting `needed=false` so `cold-cache-gate` skips when the snapshot already exists,
when this commit itself changes the pins, or when no `main` build is running (failing safe to
`needed=true` on missing inputs or probe errors). When `cold-cache-gate` runs, the build starts at
once when the snapshot exists, when this commit itself changes the pins, when no `main` build is
running, or at the deadline for its event (`deadline`). Repeated errors also let it start, and the
script always exits 0. Needs `gh` with `actions: read`.

A build released at the deadline has no snapshot and compiles from scratch. A merge group must
still finish that build before the merge queue's check timeout fails it, so its deadline is that
timeout less COLD_BUILD and MARGIN, counted from the creation of this workflow run. Time the group
spent before the gate started (`select-checks`, waiting for a runner, checkout) therefore shortens
the wait. The timeout is read from the rules of `main`: at 180 minutes a group is held until 20
minutes after its run was created, and at GitHub's maximum of 360 until 200 minutes after, which
is longer than the 183 minutes `main` took to save the first snapshot after #7736.
"""
import os
import subprocess
import sys
import time
from urllib.parse import quote

try:
    from scripts.ci.cancel_stale_merge_groups import (ACTIVE, WORKFLOW, Error, gh, reason,
                                                      timestamp)
except ModuleNotFoundError:
    from cancel_stale_merge_groups import ACTIVE, WORKFLOW, Error, gh, reason, timestamp

# The slowest from-scratch merge-group run after the toolchain bump in #7736, queueing included.
COLD_BUILD = 140 * 60
MARGIN = 20 * 60
# Pull requests have no check timeout. This is under the six-hour limit on a hosted job.
PULL_REQUEST_WAIT = 300 * 60
POLL = 5 * 60
RETRY = 60
MAX_ERRORS = 3
# The longest a round of probes can take: three subprocesses, each with a 60-second timeout.
ROUND = 3 * 60


def snapshot_exists(repository: str, prefix: str) -> bool:
    """Whether `main` has an Actions cache entry whose key starts with `prefix`."""
    return gh(f"repos/{repository}/actions/caches?ref=refs/heads/main&per_page=1"
              f"&key={quote(prefix, safe='')}")["total_count"] > 0


def main_is_building(repository: str) -> bool:
    """Whether a push run of the Lean workflow on `main` is queued or in progress."""
    runs = gh(f"repos/{repository}/actions/workflows/{WORKFLOW}/runs"
              "?branch=main&event=push&per_page=10")["workflow_runs"]
    return any(run["status"] in ACTIVE for run in runs)


def changes_pins() -> bool:
    """Whether HEAD differs from its first parent in the toolchain or the manifest."""
    status = subprocess.run(
        ["git", "diff", "--quiet", "HEAD^1", "HEAD", "--", "lean-toolchain", "lake-manifest.json"],
        capture_output=True, timeout=60).returncode
    if status not in (0, 1):
        raise ValueError(f"git diff exited {status}")
    return status == 1


def queue_timeout(repository: str) -> int:
    """The merge queue's check timeout for `main`, in seconds."""
    for rule in gh(f"repos/{repository}/rules/branches/main"):
        if rule["type"] == "merge_queue":
            return rule["parameters"]["check_response_timeout_minutes"] * 60
    raise ValueError("main has no merge queue rule")


def deadline(repository: str, event: str, run_id: str) -> float:
    """The `time.monotonic()` value by which a build for `event` must start.

    For a merge group it is counted from the creation of the workflow run `run_id`, and it is the
    present when it cannot be established, so that the group is not held. See the module docstring.
    """
    if event != "merge_group":
        return time.monotonic() + PULL_REQUEST_WAIT
    if not run_id or not run_id.isascii() or not run_id.isdigit():
        print(f"Could not establish the merge group's deadline: invalid run id {run_id!r}")
        return time.monotonic()
    try:
        budget = queue_timeout(repository) - COLD_BUILD - MARGIN
        created = timestamp(gh(f"repos/{repository}/actions/runs/{run_id}")["created_at"])
        return time.monotonic() + budget - max(0, time.time() - created.timestamp())
    except Error as error:
        print(f"Could not establish the merge group's deadline: {reason(error)}")
        return time.monotonic()


def gate(repository: str, prefix: str, deadline: float) -> tuple[str, int]:
    """Wait as the module docstring describes; return why the build may start and the wait.

    `deadline` is a `time.monotonic()` value. No round of probes starts less than ROUND before it,
    so the gate returns by the deadline, and without probing when less than ROUND is left.
    """
    start = time.monotonic()
    last_round = deadline - ROUND
    errors = 0
    while time.monotonic() <= last_round:
        try:
            if snapshot_exists(repository, prefix):
                return "snapshot exists", int(time.monotonic() - start)
            if changes_pins():
                return "this commit changes the pins", int(time.monotonic() - start)
            if not main_is_building(repository):
                return "no main build is running", int(time.monotonic() - start)
            errors, step = 0, POLL
        except Error as error:
            errors += 1
            print(f"Probe failed ({errors} of {MAX_ERRORS}): {reason(error)}")
            if errors == MAX_ERRORS:
                return "repeated errors", int(time.monotonic() - start)
            step = RETRY
        now = time.monotonic()
        if now >= last_round:
            break
        print(f"No main snapshot for {prefix} yet; waited {int(now - start) // 60} min.")
        time.sleep(min(step, last_round - now))
    return "no time is left to wait", int(time.monotonic() - start)


def should_wait(repository: str, prefix: str) -> tuple[bool, str]:
    """Return whether `cold-cache-gate` must wait and why."""
    if not repository or not prefix:
        return True, "missing environment variable(s)"
    try:
        if snapshot_exists(repository, prefix):
            return False, "snapshot exists"
        if changes_pins():
            return False, "this commit changes the pins"
        if not main_is_building(repository):
            return False, "no main build is running"
    except Error as error:
        return True, f"probe failed: {reason(error)}"
    return True, "no main snapshot yet and a main build is running"


def main(argv: list[str] | None = None) -> int:
    repository = os.environ.get("GITHUB_REPOSITORY", "").strip()
    prefix = os.environ.get("LAKE_KEY_PREFIX", "").strip()
    if argv == ["--should-wait"]:
        wait, why = should_wait(repository, prefix)
        print(f"Cold-cache gate needed={str(wait).lower()}: {why}", file=sys.stderr)
        print(f"needed={str(wait).lower()}")
        return 0
    if argv:
        raise SystemExit(f"error: unknown arguments: {' '.join(argv)}")
    event = os.environ.get("GITHUB_EVENT_NAME", "").strip()
    run_id = os.environ.get("GITHUB_RUN_ID", "").strip()
    missing = [
        name for name, value in (
            ("GITHUB_REPOSITORY", repository),
            ("LAKE_KEY_PREFIX", prefix),
            ("GITHUB_EVENT_NAME", event),
        )
        if not value
    ]
    if event == "merge_group" and not run_id:
        missing.append("GITHUB_RUN_ID")
    if missing:
        print(
            "Lean build may start: missing environment variable(s) "
            f"{', '.join(missing)} (waited 0 min)."
        )
        return 0
    why, waited = gate(repository, prefix, deadline(repository, event, run_id))
    notice = "::notice title=Cold-cache gate::" if waited >= RETRY else ""
    print(f"{notice}Lean build may start: {why} (waited {waited // 60} min).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
