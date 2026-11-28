#!/usr/bin/env python3
"""Hold a pull-request or merge-group Lean build while `main` builds its first `.lake` snapshot.

After a change of `lean-toolchain` or `lake-manifest.json`, no snapshot matches until the first
`main` build on the new pins has saved one, and a build that starts before then compiles
everything from scratch. The build starts at once when the snapshot exists, when this commit
itself changes the pins, when no `main` build is running, or after the longest wait for its event
(`max_wait`). Repeated errors also let it start, and the script always exits 0. Needs `gh` with
`actions: read`.

A build released by the longest wait has no snapshot and compiles from scratch. A merge group must
still finish that build before the merge queue's check timeout fails it, so its wait is that
timeout less COLD_BUILD and MARGIN. The timeout is read from the rules of `main`: at 180 minutes a
group waits 20 minutes, and at GitHub's maximum of 360 it waits 200, which is longer than the 183
minutes `main` took to save the first snapshot after #7736.
"""
import os
import subprocess
import time

try:
    from scripts.ci.cancel_stale_merge_groups import ACTIVE, WORKFLOW, Error, gh, reason
except ModuleNotFoundError:
    from cancel_stale_merge_groups import ACTIVE, WORKFLOW, Error, gh, reason

# The slowest from-scratch merge-group run after the toolchain bump in #7736, queueing included.
COLD_BUILD = 140 * 60
MARGIN = 20 * 60
# Pull requests have no check timeout. This is under the six-hour limit on a hosted job.
PULL_REQUEST_WAIT = 300 * 60
POLL = 5 * 60
RETRY = 60
MAX_ERRORS = 3


def snapshot_exists(repository: str, prefix: str) -> bool:
    """Whether `main` has an Actions cache entry whose key starts with `prefix`."""
    return gh(f"repos/{repository}/actions/caches?ref=refs/heads/main&per_page=1"
              f"&key={prefix}")["total_count"] > 0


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


def max_wait(repository: str, event: str) -> int:
    """The longest a build for `event` may be held, in seconds; see the module docstring."""
    if event != "merge_group":
        return PULL_REQUEST_WAIT
    try:
        return max(0, queue_timeout(repository) - COLD_BUILD - MARGIN)
    except Error as error:
        print(f"Could not read the merge queue's check timeout: {reason(error)}")
        return 0


def gate(repository: str, prefix: str, max_wait: int) -> tuple[str, int]:
    """Wait as the module docstring describes; return why the build may start and the wait.

    The wait is elapsed time, so slow probes count against `max_wait` as sleeps do. Only the last
    round of probes can run past it.
    """
    start = time.monotonic()
    errors = 0
    while True:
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
        waited = int(time.monotonic() - start)
        if waited >= max_wait:
            return f"waited the longest allowed, {max_wait // 60} min", waited
        print(f"No main snapshot for {prefix} yet; waited {waited // 60} min.")
        time.sleep(min(step, max_wait - waited))


def main() -> int:
    repository = os.environ["GITHUB_REPOSITORY"]
    why, waited = gate(repository, os.environ["LAKE_KEY_PREFIX"],
                       max_wait(repository, os.environ["GITHUB_EVENT_NAME"]))
    notice = "::notice title=Cold-cache gate::" if waited >= RETRY else ""
    print(f"{notice}Lean build may start: {why} (waited {waited // 60} min).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
