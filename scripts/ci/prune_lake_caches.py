#!/usr/bin/env python3
"""Delete the `lake-` entries of `main` in the Actions cache, except the one named by KEEP_KEY.

A push to `main` runs this just before it saves its build snapshot (scripts/cache/README.md).
A failed deletion is reported, the rest are still tried, and the exit status is then 1. Needs
`gh` with `actions: write`.
"""
import os

try:
    from scripts.ci.cancel_stale_merge_groups import Error, gh, reason
except ModuleNotFoundError:
    from cancel_stale_merge_groups import Error, gh, reason

REF = "refs/heads/main"
PREFIX = "lake-"


def main() -> int:
    keep = os.environ["KEEP_KEY"]
    if not keep.startswith(PREFIX + "packages-"):
        raise SystemExit(f"error: KEEP_KEY is not a packages key: {keep!r}")
    caches = f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/caches"
    status = 0
    for entry in gh(f"{caches}?ref={REF}&key={PREFIX}&per_page=100", items=".actions_caches[]"):
        key = entry["key"]
        # The query selects by ref and prefix already; a deletion checks again.
        if entry["ref"] != REF or not key.startswith(PREFIX) or key == keep:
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
