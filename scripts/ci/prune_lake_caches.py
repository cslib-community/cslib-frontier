#!/usr/bin/env python3
"""Delete superseded Actions cache entries of `main`.

Deletes the `lake-` entries of `main` except PACKAGES_KEY and (when non-empty) SNAPSHOT_KEY, and
prunes strictly older entries of `main` for each rolling per-run prefix in ROLLING_PREFIXES
(keeping the newest entry per prefix by `created_at`, breaking ties by `id` descending).

A push to `main` runs this after ensuring `.lake/packages` (and optionally a build snapshot) is in
the Actions cache (scripts/cache/README.md). No `lake-` entry is deleted unless SNAPSHOT_KEY (when
non-empty) or PACKAGES_KEY (when SNAPSHOT_KEY is empty) is listed on `main`. A failed deletion or
unorderable rolling timestamp is reported, the rest are still tried, and the exit status is then 1.
Needs `gh` with `actions: write`.
"""
import os

try:
    from scripts.ci.cancel_stale_merge_groups import Error, gh, reason, timestamp
except ModuleNotFoundError:
    from cancel_stale_merge_groups import Error, gh, reason, timestamp

REF = "refs/heads/main"
PREFIX = "lake-"
ROLLING_PREFIXES = ("docgen-db-v1-", "codebase-viz-v1-", "lean-stats-v1-")


def _rolling_sort_key(entry: dict):
    created_at = entry["created_at"]
    if not isinstance(created_at, str):
        raise TypeError(f"created_at must be a string, got {type(created_at).__name__}")
    return timestamp(created_at), int(entry["id"])


def _size_bytes(entry: dict) -> float:
    size = entry.get("size_in_bytes")
    if isinstance(size, (int, float)) and not isinstance(size, bool):
        return size
    return 0


def select_superseded_rolling(entries: list[dict]) -> tuple[list[dict], list[str]]:
    """Return strictly older `main` entries for each rolling prefix, keeping the newest."""
    stale: list[dict] = []
    warnings: list[str] = []
    for prefix in ROLLING_PREFIXES:
        matches = [
            entry for entry in entries
            if entry.get("ref") == REF
            and isinstance(entry.get("key"), str)
            and entry["key"].startswith(prefix)
        ]
        if len(matches) <= 1:
            continue
        try:
            ordered = sorted(matches, key=_rolling_sort_key, reverse=True)
        except Error as error:
            warnings.append(f"could not order {prefix} entries: {reason(error)}")
            continue
        stale.extend(ordered[1:])
    return stale, warnings


def main() -> int:
    packages = os.environ["PACKAGES_KEY"]
    if not packages.startswith(f"{PREFIX}packages-"):
        raise SystemExit(f"error: PACKAGES_KEY is not a packages key: {packages!r}")
    snapshot = os.environ.get("SNAPSHOT_KEY", "")
    if snapshot and not snapshot.startswith(f"{PREFIX}build-"):
        raise SystemExit(f"error: SNAPSHOT_KEY is not a build key: {snapshot!r}")
    kept = {packages} | ({snapshot} if snapshot else set())
    caches = f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/caches"
    # List `main`'s cache entries once, deduplicating by id across pages; filter by ref again.
    seen: dict[int, dict] = {}
    try:
        for entry in gh(f"{caches}?ref={REF}&per_page=100", items=".actions_caches[]"):
            if isinstance(entry, dict) and entry.get("ref") == REF:
                seen[entry["id"]] = entry
    except Error as error:
        print(f"::warning::could not list Actions caches: {reason(error)}")
        return 1
    entries = list(seen.values())

    status = 0
    to_delete: list[dict] = []
    lake_entries = [
        entry for entry in entries
        if isinstance(entry.get("key"), str) and entry["key"].startswith(PREFIX)
    ]
    required = snapshot or packages
    if all(entry["key"] != required for entry in lake_entries):
        print(f"::warning::{required} is not in the Actions cache; no {PREFIX} entries deleted")
        status = 1
    else:
        to_delete.extend(entry for entry in lake_entries if entry["key"] not in kept)

    rolling_stale, warnings = select_superseded_rolling(entries)
    for message in warnings:
        status = 1
        print(f"::warning::{message}")
    to_delete.extend(rolling_stale)

    for entry in to_delete:
        key = entry["key"]
        try:
            gh(f"{caches}/{entry['id']}", method="DELETE")
        except Error as error:
            status = 1
            print(f"::warning::could not delete {key}: {reason(error)}")
        else:
            print(f"Deleted {key} ({_size_bytes(entry) / 2 ** 20:.0f} MiB)")
    return status


if __name__ == "__main__":
    raise SystemExit(main())
