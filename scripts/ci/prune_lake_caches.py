#!/usr/bin/env python3
"""Delete the `lake-` entries of `main` in the Actions cache, except PACKAGES_KEY and SNAPSHOT_KEY.

A push to `main` runs this after it has saved its build snapshot (scripts/cache/README.md).
Nothing is deleted unless that snapshot is listed. A failed deletion is reported, the rest are
still tried, and the exit status is then 1. Needs `gh` with `actions: write`.
"""
import os

try:
    from scripts.ci.cancel_stale_merge_groups import Error, gh, reason
except ModuleNotFoundError:
    from cancel_stale_merge_groups import Error, gh, reason

REF = "refs/heads/main"
PREFIX = "lake-"


def main() -> int:
    keep = {}
    for variable, kind in (("PACKAGES_KEY", "packages"), ("SNAPSHOT_KEY", "build")):
        keep[variable] = os.environ[variable]
        if not keep[variable].startswith(f"{PREFIX}{kind}-"):
            raise SystemExit(f"error: {variable} is not a {kind} key: {keep[variable]!r}")
    caches = f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/caches"
    # The query selects by ref and prefix already; a deletion checks again.
    entries = [entry
               for entry in gh(f"{caches}?ref={REF}&key={PREFIX}&per_page=100",
                               items=".actions_caches[]")
               if entry["ref"] == REF and entry["key"].startswith(PREFIX)]
    snapshot = keep["SNAPSHOT_KEY"]
    if all(entry["key"] != snapshot for entry in entries):
        print(f"::warning::{snapshot} is not in the Actions cache; nothing deleted")
        return 1
    status = 0
    for entry in entries:
        key = entry["key"]
        if key in keep.values():
            continue
        try:
            gh(f"{caches}/{entry['id']}", method="DELETE")
            print(f"Deleted {key} ({entry['size_in_bytes'] / 2 ** 20:.0f} MiB)")
        except Error as error:
            status = 1
            print(f"::warning::could not delete {key}: {reason(error)}")
    return status


if __name__ == "__main__":
    raise SystemExit(main())
