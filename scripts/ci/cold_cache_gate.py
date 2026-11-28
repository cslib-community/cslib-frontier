#!/usr/bin/env python3
"""Hold a pull-request or merge-group Lean build while `main` builds its first `.lake` snapshot.

After a change of `lean-toolchain` or `lake-manifest.json`, no snapshot matches until the first
`main` build on the new pins has saved one, and a build that starts before then compiles
everything from scratch. The build starts at once when the snapshot exists, when this commit
itself changes the pins, when no `main` build is running, or after MAX_WAIT. Repeated errors also
let it start, and the script always exits 0. Needs `gh` with `actions: read`.
"""
import os
import subprocess
import time

try:
    from scripts.ci.cancel_stale_merge_groups import ACTIVE, WORKFLOW, Error, gh, reason
except ModuleNotFoundError:
    from cancel_stale_merge_groups import ACTIVE, WORKFLOW, Error, gh, reason

# Leaves room for one build inside the merge queue's 180-minute check timeout.
MAX_WAIT = 150 * 60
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


def gate(repository: str, prefix: str) -> tuple[str, int]:
    """Wait as the module docstring describes; return why the build may start and the wait.

    The wait is elapsed time, so slow probes count against MAX_WAIT as sleeps do. Only the last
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
        if waited >= MAX_WAIT:
            return "maximum wait reached", waited
        print(f"No main snapshot for {prefix} yet; waited {waited // 60} min.")
        time.sleep(min(step, MAX_WAIT - waited))


def main() -> int:
    why, waited = gate(os.environ["GITHUB_REPOSITORY"], os.environ["LAKE_KEY_PREFIX"])
    notice = "::notice title=Cold-cache gate::" if waited >= RETRY else ""
    print(f"{notice}Lean build may start: {why} (waited {waited // 60} min).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
