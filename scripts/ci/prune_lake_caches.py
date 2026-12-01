#!/usr/bin/env python3
"""Delete the `.lake` entries of `main` in the Actions cache that the next save supersedes.

A repository's Actions cache holds 10 GB. Once a save takes it past that, GitHub evicts entries
until it fits, including entries that jobs are reading: on December 1, 2026 the `.lake/packages`
entry was evicted about two hours after it was first saved, while pull requests were restoring
it. Two build snapshots, the packages and the toolchain exceed the limit, so a push to `main`
runs this script just before it saves its build snapshot (lean_action_ci.yml).

It deletes every entry of `refs/heads/main` whose key starts with `lake-`, except the one named
by `KEEP_KEY`, the packages entry for the current toolchain and manifest: the superseded build
snapshots, packages entries for other pins, and the whole-`.lake` snapshots saved before the
entry was split. Entries of other refs and other keys (the toolchain, the documentation
database, the Guide dependencies) are left alone.

Without `--apply` it only lists what it would delete. A failed listing is an error; a failed
deletion is reported and the remaining entries are still tried, and the exit status is then 1.
Needs `gh` with `actions: write`.
"""
import argparse
import os
import sys

try:
    from scripts.ci.cancel_stale_merge_groups import Error, gh
except ModuleNotFoundError:
    from cancel_stale_merge_groups import Error, gh

REF = "refs/heads/main"
PREFIX = "lake-"


def superseded(entries: list[dict], keep: str) -> list[dict]:
    """The entries of `main` under PREFIX other than `keep`, oldest first."""
    chosen = [entry for entry in entries
              if entry.get("ref") == REF and str(entry.get("key", "")).startswith(PREFIX)
              and entry["key"] != keep]
    return sorted(chosen, key=lambda entry: entry.get("created_at", ""))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--apply", action="store_true", help="delete the entries")
    args = parser.parse_args()
    repository, keep = os.environ["GITHUB_REPOSITORY"], os.environ["KEEP_KEY"]
    if not keep.startswith(PREFIX + "packages-"):
        print(f"error: KEEP_KEY is not a packages key: {keep}", file=sys.stderr)
        return 2
    entries = gh(f"repos/{repository}/actions/caches?ref={REF}&key={PREFIX}&per_page=100",
                 items=".actions_caches[]")
    status = 0
    for entry in superseded(entries, keep):
        size = entry.get("size_in_bytes", 0) / 2 ** 20
        if not args.apply:
            print(f"Would delete {entry['key']} ({size:.0f} MiB)")
            continue
        try:
            gh(f"repos/{repository}/actions/caches/{entry['id']}", method="DELETE")
            print(f"Deleted {entry['key']} ({size:.0f} MiB)", flush=True)
        except Error as error:
            status = 1
            print(f"warning: could not delete {entry['key']}: {error}", file=sys.stderr, flush=True)
    return status


if __name__ == "__main__":
    raise SystemExit(main())
