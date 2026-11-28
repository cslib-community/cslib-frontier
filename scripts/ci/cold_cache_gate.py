#!/usr/bin/env python3
"""Hold a pull-request or merge-group Lean build while `main` is still building its first cache.

Every Lean build starts from the `.lake` snapshot that a push to `main` saves in the Actions cache.
Its key begins with the hashes of `lean-toolchain` and `lake-manifest.json`, so a change of either
(a Lean, cslib or Mathlib bump) leaves no snapshot to restore until the first `main` build on the
new pins has finished. A build that starts in that interval compiles the whole library and its
dependents from scratch, for hours, and so does every other build that starts beside it.

This gate runs on a standard runner before `lean-checks`. It lets the build start at once when

- a `main` snapshot whose key has this checkout's prefix exists (the usual case: one API call);
- the checked-out commit itself changes `lean-toolchain` or `lake-manifest.json` relative to its
  first parent, because that build is the one that has to compile the new pins;
- no push run of the Lean workflow on `main` is queued or in progress, because then nothing is
  going to save a snapshot and waiting would not end;
- the wait has reached `--max-minutes`.

Otherwise it sleeps and asks again. The gate only saves work: every error (API, Git, bad input)
lets the build start, and the script always exits 0. Needs `gh` with `actions: read`.
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import time
from collections.abc import Callable
from urllib.parse import quote

WORKFLOW = "lean_action_ci.yml"
ACTIVE = ("queued", "in_progress", "waiting", "pending", "requested")
GATED_EVENTS = ("pull_request", "merge_group")
PINS = ("lean-toolchain", "lake-manifest.json")

Error = (subprocess.SubprocessError, OSError, ValueError, KeyError, TypeError)


def gh(endpoint: str, jq: str):
    result = subprocess.run(
        ["gh", "api", "-H", "Accept: application/vnd.github+json", endpoint, "--jq", jq],
        check=True, capture_output=True, text=True, timeout=60)
    return json.loads(result.stdout)


def snapshot_exists(repository: str, prefix: str) -> bool:
    """Whether `main` has an Actions cache entry whose key starts with `prefix`."""
    keys = gh(f"repos/{repository}/actions/caches?ref=refs/heads/main&per_page=100"
              f"&key={quote(prefix, safe='')}", "[.actions_caches[].key]")
    return any(key.startswith(prefix) for key in keys)


def main_is_building(repository: str) -> bool:
    """Whether a push run of the Lean workflow on `main` is queued or in progress."""
    statuses = gh(f"repos/{repository}/actions/workflows/{WORKFLOW}/runs"
                  "?branch=main&event=push&per_page=30", "[.workflow_runs[].status]")
    return any(status in ACTIVE for status in statuses)


def changes_pins() -> bool:
    """Whether HEAD differs from its first parent in the toolchain or the manifest."""
    status = subprocess.run(["git", "diff", "--quiet", "HEAD^1", "HEAD", "--", *PINS],
                            capture_output=True, timeout=60).returncode
    if status not in (0, 1):
        raise ValueError(f"git diff exited {status}")
    return status == 1


def reason(error: Exception) -> str:
    stderr = getattr(error, "stderr", None)
    return stderr.strip() if isinstance(stderr, str) and stderr.strip() else str(error)


def gate(event: str, prefix: str, *, max_seconds: float, poll_seconds: float,
         snapshot: Callable[[], bool], building: Callable[[], bool],
         own_pins: Callable[[], bool], sleep: Callable[[float], None] = time.sleep,
         log: Callable[[str], None] = print) -> tuple[str, float]:
    """Wait as the module docstring describes; return why the build may start and the wait."""
    if event not in GATED_EVENTS:
        return "event is not gated", 0.0
    if not prefix:
        return "no cache key prefix", 0.0
    waited = 0.0
    try:
        while True:
            if snapshot():
                return "snapshot exists", waited
            if waited == 0.0 and own_pins():
                return "this commit changes the pins", waited
            if not building():
                return "no main build is running", waited
            if waited >= max_seconds:
                return "maximum wait reached", waited
            step = min(poll_seconds, max_seconds - waited)
            log(f"No main snapshot for {prefix} yet and main is building; "
                f"waited {waited / 60:.0f} min, asking again in {step / 60:.0f} min.")
            sleep(step)
            waited += step
    except Error as error:
        log(f"::warning title=Cold-cache gate skipped::{reason(error)}")
        return "error", waited


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--prefix", default=os.environ.get("LAKE_KEY_PREFIX", ""))
    parser.add_argument("--event", default=os.environ.get("GITHUB_EVENT_NAME", ""))
    parser.add_argument("--repository", default=os.environ.get("GITHUB_REPOSITORY", ""))
    parser.add_argument("--max-minutes", default=os.environ.get("COLD_CACHE_GATE_MAX_MINUTES"))
    parser.add_argument("--poll-minutes", type=float, default=5.0)
    args = parser.parse_args()
    try:
        max_minutes = float(args.max_minutes) if args.max_minutes else 240.0
    except ValueError:
        max_minutes = 240.0
    why, waited = gate(
        args.event, args.prefix, max_seconds=max_minutes * 60,
        poll_seconds=args.poll_minutes * 60,
        snapshot=lambda: snapshot_exists(args.repository, args.prefix),
        building=lambda: main_is_building(args.repository), own_pins=changes_pins)
    minutes = round(waited / 60)
    print(f"Lean build may start: {why} (waited {minutes} min).")
    if waited:
        print(f"::notice title=Cold-cache gate::Waited {minutes} min for the first main build on "
              f"new dependency pins; started because {why}.")
    if output := os.environ.get("GITHUB_OUTPUT"):
        with open(output, "a", encoding="utf-8") as stream:
            stream.write(f"waited-minutes={minutes}\nreason={why}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
