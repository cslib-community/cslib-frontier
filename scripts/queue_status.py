#!/usr/bin/env python3
"""Report whether the remote Lean cache holds the build of a new toolchain or dependency pin.

Usage: python3 scripts/queue_status.py cache-ready REVISION [--wait MINUTES]

Exit status: 0 when the cache of REVISION (the pin bump's commit on `main`), or of a later `main`
commit with the same build inputs, is readable; 1 when it is not; 2 on an error.
"""

from __future__ import annotations

import argparse
from http.client import HTTPException
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from urllib.request import Request, urlopen

import cache_handoff
import check_restack as cr
import gh_records

sys.path.insert(0, str(Path(__file__).resolve().parent / "cache"))
import restore  # noqa: E402


def oid(value: str) -> str:
    if not re.fullmatch(r"[0-9a-f]{40}", value):
        raise ValueError("expected a full lowercase commit SHA")
    return value


def fetch_objects(root: Path, repo: str, commits: list[str]) -> None:
    missing = [sha for sha in dict.fromkeys(commits)
               if cr.git(root, "cat-file", "-e", sha + "^{commit}", ok=(0, 1, 128)).returncode]
    if missing:
        cr.git(root, "fetch", "--no-tags", "--no-write-fetch-head", "--no-auto-maintenance",
               "--recurse-submodules=no", f"https://github.com/{repo}.git", *missing)


def published(url: str) -> bool:
    """Read a bounded prefix of the mapping that publishers install after the archives."""
    request = Request(url, headers={"Range": "bytes=0-1023"})
    with urlopen(request, timeout=10) as response:
        if response.status not in (200, 206) or response.geturl() != url:
            return False
        # Only accept two complete records of the pinned format (tools/cache-origin/format.go).
        # A proxy error page or a row cut at the range boundary cannot signal readiness.
        records = response.read(1024).split(b"\n", 2)
        if len(records) != 3 or records[0] != b'"2026-03-17"':
            return False
        row = rb'\[\s*"[0-9a-f]{16}"\s*,\s*"[0-9a-f]{16}\.ltar"\s*\]'
        return re.fullmatch(row, records[1]) is not None


def published_origin(origins: list[str], toolchain: str, revision: str) -> bool:
    for origin in origins:
        url = f"{origin}/r0/{restore.SCOPE}/tc/{toolchain}/{revision}.jsonl"
        try:
            if published(url):
                print(f"Published mapping for {revision} is readable at {origin}.", flush=True)
                return True
            print(f"{origin}: no readable Lake mapping for {revision}", flush=True)
        except (OSError, HTTPException, ValueError) as error:
            print(f"{origin}: {error}", flush=True)
    return False


def compatible_main_pushes(root: Path, repo: str, revision: str):
    """A coalesced pin bump can first publish from a later main push with the same build inputs."""
    endpoint = (f"repos/{repo}/actions/workflows/lean_action_ci.yml/runs"
                "?branch=main&event=push&status=success&per_page=5")
    runs = cache_handoff.gh_get(endpoint)["workflow_runs"]
    candidates = [oid(run["head_sha"]) for run in runs if run["head_sha"] != revision]
    fetch_objects(root, repo, candidates)
    for candidate in candidates:
        # Following just first parents excludes a pin present only on a side branch. The last
        # commit before the excluded history must have the specified pin as its first parent.
        path = cr.out(root, "rev-list", "--first-parent", "--parents", f"{revision}..{candidate}")
        if path and path.splitlines()[-1].split()[1:2] == [revision] and cr.git(
                root, "diff", "--quiet", "--no-ext-diff", revision, candidate, "--",
                *cache_handoff.INPUTS, ok=(0, 1)).returncode == 0:
            yield candidate


def pin_ready(root: Path, repo: str, revision: str, wait: float) -> bool:
    if restore.disabled(os.environ):
        raise ValueError("remote cache restore is disabled")
    origins = restore.origins(os.environ)
    if not origins:
        raise ValueError("no remote cache origins configured")
    toolchain = cr.out(root, "show", f"{revision}:lean-toolchain").replace("/", "--").replace(":", "---")
    if not re.fullmatch(r"[A-Za-z0-9_.+-]+", toolchain):
        raise ValueError("unsupported toolchain scope")
    deadline = time.monotonic() + wait * 60
    while True:
        if published_origin(origins, toolchain, revision):
            return True
        for candidate in compatible_main_pushes(root, repo, revision):
            if published_origin(origins, toolchain, candidate):
                print(f"Pin {revision} is on this main revision's first-parent chain and its "
                      "build inputs match.", flush=True)
                return True
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            return False
        time.sleep(min(60, remaining))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    commands = parser.add_subparsers(required=True, metavar="COMMAND")
    cache = commands.add_parser("cache-ready", help="whether the cache of a landed pin is published")
    cache.add_argument("revision", help="full SHA of the landed pin bump on main")
    cache.add_argument("--wait", type=float, default=0, metavar="MINUTES")
    args = parser.parse_args(argv)
    if not math.isfinite(args.wait) or args.wait < 0:
        parser.error("--wait must be a finite nonnegative number of minutes")
    try:
        revision = oid(args.revision)
        fetch_objects(cr.ROOT, gh_records.REPO, [revision])
        return 0 if pin_ready(cr.ROOT, gh_records.REPO, revision, args.wait) else 1
    except (KeyError, TypeError, OSError, ValueError, subprocess.SubprocessError,
            cr.GitError) as error:
        print(f"queue_status: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
