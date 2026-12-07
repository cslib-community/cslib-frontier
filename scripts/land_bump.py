#!/usr/bin/env python3
"""Land an approved pin bump from a local build, without the merge queue's cold builds.

Usage: python3 scripts/land_bump.py PR SHA [--merge] [--tree DIR] [--drain MINUTES]
                                    [--check COMMAND] [--rounds N] [--repo OWNER/NAME]

A pin bump invalidates every build cache, so the ordinary route builds it cold at least twice (its
pull-request check and its merge group), and any push restarts the first. This script replaces
those two builds by one local build of exactly what will land, then merges directly. It is the
recorded exception to "every merge to `main` goes through the merge queue" (policy/review.md,
"Landing a pin bump"), and it refuses unless all of these hold:

1. PR is open, not a draft, based on `main`, with head SHA, and changes a pin file (`PIN_FILES`).
   SHA carries a counting `**APPROVE**` with no hold, foreign claim or uncleared
   `**REQUEST_CHANGES**` (`queue_pr.review_record_check`) and passes the same review-record and
   named-proof checks as `queue_pr.py`. Free-text mentions of a hold are printed, as there.
2. A line `LAND-DIRECT head=SHA by=ID reason=TEXT` is in PR's comments or reviews, posted from
   the maintainer's GitHub account (`queue_pr.MAINTAINER_LOGIN`): the maintainer's explicit
   request, naming the head. The script can check the account and not who typed the line, so an
   agent working under that account never posts it; `by=` is a label, as in every record.
3. PR holds a queue freeze in force (`scripts/queue_freeze.py start`), no other freeze excludes
   it, and the merge queue is empty. `--drain MINUTES` waits that long for it to empty.

It then reads `main`, merges SHA into it in a detached worktree at `--tree` (default
`.worktrees/land-bump-PR` in the primary checkout; a tree this script created is reset and
reused, so a retry builds incrementally), commits the result locally (never pushed) and runs
`--check` there (default `scripts/check.sh --base {base}`, the local form of the required check,
with `{base}` replaced by that commit of `main`). One run at a time may use a tree. A conflict or
a failing check stops the run, and so does a tree that is no longer exactly the prepared commit
afterwards. It then reads everything again: if `main` moved, because an admitted fix landed, it
merges and checks again, up to `--rounds` times; any other change stops the run.

Without `--merge` it stops here and reports that the landing is ready. `--merge` is accepted only
with the default check. It squashes the PR onto `main` with
`gh pr merge --admin --match-head-commit SHA`, which GitHub allows only to an account that may
bypass the rules of `main`.

GitHub's merge pins the PR's head and not the commit of `main` it lands on, so the script cannot
make the merge atomic with the build. It narrows the gap instead: immediately before merging it
checks once more that `main` is the commit it built on and that the merge queue is empty. Under
the freeze nothing new can be queued, and a queued change needs a full group build to land, so
`main` can then move only if someone with bypass rights pushes or merges directly in those
seconds. Afterwards it reads this PR's own merge commit and compares its parent and tree with
what it built. It posts the result on the PR either way, and exits 2 if they differ: the bump has
landed, but on a `main` that was not the one validated.

Merging ends the freeze. `main` then builds the first cache on the new pins; CI holds other Lean
builds until it is saved (scripts/ci/cold_cache_gate.py).

Run it from a trusted checkout of current `main`. Exit status: 0 when the landing is ready or
done and verified, 1 when it is refused or the check fails, 2 on a `gh` or `git` error or when
the landed commit is not what was built.
"""

from __future__ import annotations

import argparse
import contextlib
import datetime
import fcntl
import json
from pathlib import Path
import re
import shlex
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gh_records  # noqa: E402
import queue_freeze  # noqa: E402
import queue_pr  # noqa: E402
from queue_pr import GhError, ReviewPost  # noqa: E402

LAND_LINE = re.compile(r"LAND-DIRECT head=([0-9a-f]{40}) by=(\S+) reason=(.*)")
# A change to any of these makes a PR a pin bump; the direct route is for nothing else.
PIN_FILES = frozenset({"lean-toolchain", "lake-manifest.json", "lakefile.toml", "lakefile.lean"})
# `{base}` is replaced by the commit of `main` that the tree was merged into.
DEFAULT_CHECK = "scripts/check.sh --base {base}"
# A file in a worktree's Git directory that marks the tree as this script's own, so that it never
# resets a tree it did not create.
MARKER = "land-bump"
IDENTITY = ("-c", "user.name=land-bump", "-c", "user.email=land-bump@users.noreply.github.com")
POLL_SECONDS = 30


class Refused(Exception):
    """A precondition does not hold; the message says which."""


def git(*args: str, cwd: Path) -> str:
    result = subprocess.run(["git", *args], cwd=cwd, capture_output=True, text=True)
    if result.returncode != 0:
        raise GhError(f"git {' '.join(args)}: {result.stderr.strip() or result.stdout.strip()}")
    return result.stdout.strip()


def gh_json(*args: str) -> object:
    result = subprocess.run(["gh", "api", *args], capture_output=True, text=True)
    if result.returncode != 0:
        raise GhError(result.stderr.strip() or result.stdout.strip())
    try:
        return json.loads(result.stdout)
    except ValueError as error:
        raise GhError("GitHub returned invalid JSON") from error


def main_sha(owner: str, name: str) -> str:
    data = gh_json(f"repos/{owner}/{name}/git/ref/heads/main")
    sha = data.get("object", {}).get("sha") if isinstance(data, dict) else None
    if not isinstance(sha, str) or not re.fullmatch(r"[0-9a-f]{40}", sha):
        raise GhError("GitHub returned no commit for `main`")
    return sha


def land_request(posts: list[ReviewPost], sha: str) -> ReviewPost | None:
    """The newest post from the maintainer's account with a `LAND-DIRECT head=<sha>` line."""
    for post in reversed(posts):
        if post.author.lower() != queue_pr.MAINTAINER_LOGIN.lower():
            continue
        for _, raw in gh_records.unfenced_lines(post.body):
            match = LAND_LINE.fullmatch(queue_pr._record_line(raw))
            if match and match[1] == sha and queue_pr._has_reason(match[3]):
                return post
    return None


def changed_files(owner: str, name: str, number: int) -> set[str]:
    files = queue_pr.gh_rest_items(f"repos/{owner}/{name}/pulls/{number}/files?per_page=100")
    if any(not isinstance(item, dict) or not isinstance(item.get("filename"), str)
           for item in files):
        raise GhError("GitHub returned a malformed file entry")
    return {path for item in files
            for path in (item["filename"], item.get("previous_filename")) if path}


def preconditions(owner: str, name: str, number: int, sha: str,
                  now: datetime.datetime) -> tuple[ReviewPost, int, list[str]]:
    """Check conditions 1 to 3 of the module docstring, except the empty queue.

    Returns the post with the request, the number of entries in the merge queue and the
    free-text hold advisories. Raises `Refused` naming every condition that fails."""
    pr = queue_pr.fetch_pr(owner, name, number)
    problems = []
    if pr["state"] != "OPEN":
        raise Refused(f"the pull request is {pr['state'].lower()}")
    if pr["headRefOid"] != sha:
        raise Refused(f"its head is {pr['headRefOid']}, not {sha}")
    if pr["isDraft"]:
        problems.append("it is a draft")
    if pr["baseRefName"] != "main":
        problems.append(f"it is based on `{pr['baseRefName']}`, not `main`")
    if pr.get("mergeQueueEntry"):
        problems.append("it is in the merge queue; remove it first")
    files = changed_files(owner, name, number)
    if not files & PIN_FILES:
        problems.append("it changes no pin file (" + ", ".join(sorted(PIN_FILES)) + "); the "
                        "direct route is only for pin bumps")
    posts = queue_pr.fetch_review_posts(owner, name, number)
    commits = pr["commits"]["nodes"]
    since = commits[0]["commit"]["committedDate"] if commits else ""
    refusals, advisories = queue_pr.review_record_check(posts, sha, now=now, since=since)
    problems += refusals
    if not any(post.writer and (verdict := queue_pr._verdict(post)) is not None
               and verdict[0] == "APPROVE" and sha.startswith(verdict[1]) for post in posts):
        problems.append(f"no **APPROVE** at {sha[:12]} from an account with write access")
    elif now.strftime("%Y-%m-%dT%H:%M:%SZ") >= queue_pr.RECORD_REQUIRED_SINCE:
        # The same record and named-proof checks as `queue_pr.main`.
        missing, answers = queue_pr.read_record(posts, sha)
        if answers is not None:
            missing = queue_pr.unnamed_proofs_refusal(owner, name, number, sha, answers)
            if missing is not None:
                problems.append(missing)
        elif missing is not None and queue_pr.changes_library(owner, name, number):
            problems.append(missing)
    request = land_request(posts, sha)
    if request is None:
        problems.append(
            f"no `LAND-DIRECT head={sha} by=<id> reason=<text>` line posted from the "
            f"`{queue_pr.MAINTAINER_LOGIN}` account: a direct merge needs the maintainer's own "
            "request for this head, recorded in the PR")
    freezes = queue_freeze.active_freezes(owner, name, now)
    if not queue_freeze.holds(freezes, number):
        problems.append(f"#{number} does not hold a queue freeze in force; start one with "
                        f"`python3 scripts/queue_freeze.py start {number} ...`")
    elif (excluded := queue_freeze.refusal(freezes, number)) is not None:
        problems.append(excluded)
    if problems:
        raise Refused("; ".join(problems))
    depth = pr.get("queueDepth")
    if not isinstance(depth, int):
        raise GhError("GitHub returned no merge-queue depth")
    return request, depth, advisories


@contextlib.contextmanager
def exclusive(root: Path, tree: Path):
    """Hold the lock of `tree` for the block; a second run on the same tree is refused."""
    locks = Path(git("rev-parse", "--path-format=absolute", "--git-common-dir", cwd=root))
    name = "land-bump-" + "".join(ch if ch.isalnum() else "-" for ch in str(tree)) + ".lock"
    with open(locks / name, "w") as handle:
        try:
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError:
            raise Refused(f"another land_bump run is using {tree}") from None
        yield


def prepare_tree(root: Path, tree: Path, owner: str, name: str, number: int, base: str,
                 sha: str) -> tuple[str, str]:
    """Leave `tree` a detached worktree at a local commit that squashes `sha` onto `base`.

    Returns that commit and its tree, which is the tree a squash merge of `sha` onto `base`
    lands. The commit is never pushed. An existing `tree` is reused only when this function created it."""
    git("fetch", "--quiet", f"https://github.com/{owner}/{name}.git", base,
        f"refs/pull/{number}/head", cwd=root)
    if tree.exists():
        marker = Path(git("rev-parse", "--absolute-git-dir", cwd=tree)) / MARKER
        if not marker.exists():
            raise Refused(f"{tree} exists and was not created by this script; pass another "
                          "`--tree`")
        git("reset", "--quiet", "--hard", cwd=tree)
        git("checkout", "--quiet", "--detach", base, cwd=tree)
    else:
        git("worktree", "add", "--quiet", "--detach", str(tree), base, cwd=root)
        (Path(git("rev-parse", "--absolute-git-dir", cwd=tree)) / MARKER).write_text(
            "created by scripts/land_bump.py\n")
    result = subprocess.run(["git", *IDENTITY, "merge", "--no-commit", "--no-ff", "--quiet", sha],
                            cwd=tree,
                            capture_output=True, text=True)
    if result.returncode != 0:
        conflicts = git("diff", "--name-only", "--diff-filter=U", cwd=tree)
        subprocess.run(["git", "merge", "--abort"], cwd=tree, capture_output=True)
        raise Refused(f"{sha[:12]} does not merge into `main` at {base[:12]}: "
                      + (", ".join(conflicts.split()) or result.stderr.strip())
                      + "; merge `main` into the PR, have the delta reviewed and rerun")
    git(*IDENTITY, "commit", "--quiet", "--allow-empty", "--no-verify", "-m",
        f"land_bump: #{number} at {sha} onto {base}", cwd=tree)
    return git("rev-parse", "HEAD", cwd=tree), git("rev-parse", "HEAD^{tree}", cwd=tree)


def merged_commit(owner: str, name: str, number: int) -> tuple[str, list[str], str]:
    """`(sha, parents, tree)` of the commit that merged pull request `number`."""
    data = gh_json(f"repos/{owner}/{name}/pulls/{number}")
    sha = data.get("merge_commit_sha") if isinstance(data, dict) and data.get("merged") else None
    if not isinstance(sha, str) or not re.fullmatch(r"[0-9a-f]{40}", sha):
        raise GhError(f"GitHub does not report #{number} as merged")
    commit = gh_json(f"repos/{owner}/{name}/git/commits/{sha}")
    try:
        return sha, [parent["sha"] for parent in commit["parents"]], commit["tree"]["sha"]
    except (KeyError, TypeError) as error:
        raise GhError("GitHub returned a malformed merge commit") from error


def run_check(command: str, tree: Path) -> bool:
    print(f"Running `{command}` in {tree} (the first run is the cold build) ...", flush=True)
    return subprocess.run(shlex.split(command), cwd=tree).returncode == 0


def land(owner: str, name: str, number: int, sha: str, *, root: Path, tree: Path, check: str,
         drain: float, rounds: int, merge: bool) -> int:
    request, depth, advisories = preconditions(owner, name, number, sha, queue_pr.utc_now())
    deadline = time.monotonic() + 60 * drain
    while depth:
        if time.monotonic() >= deadline:
            raise Refused(f"the merge queue still has {depth} "
                          f"{'entry' if depth == 1 else 'entries'}; wait for it to empty "
                          "(`--drain MINUTES`)")
        print(f"Waiting for {depth} merge-queue entries to land ...", flush=True)
        time.sleep(POLL_SECONDS)
        request, depth, advisories = preconditions(owner, name, number, sha, queue_pr.utc_now())
    print(f"Request: {request.url} (from `{request.author}`)")
    if advisories:
        print(f"Advisory: comments since the approval of {sha[:12]} mention a hold that is not "
              "a HOLD line; check that none is still in force:")
        for advisory in advisories:
            print(f"  {advisory}")
    with exclusive(root, tree):
        for attempt in range(1, rounds + 1):
            base = main_sha(owner, name)
            print(f"Round {attempt}: building {sha[:12]} merged into `main` at {base[:12]}.")
            prepared, built = prepare_tree(root, tree, owner, name, number, base, sha)
            command = check.replace("{base}", base)
            if not run_check(command, tree):
                raise Refused(f"`{command}` failed on {sha[:12]} merged into `main` at "
                              f"{base[:12]}; the tree is kept at {tree}")
            if (git("rev-parse", "HEAD", cwd=tree) != prepared
                    or git("status", "--porcelain", "--untracked-files=no", cwd=tree)):
                raise Refused(f"{tree} is no longer exactly the prepared commit {prepared[:12]} "
                              f"after `{command}`; what was checked is not what would land")
            _, depth, _ = preconditions(owner, name, number, sha, queue_pr.utc_now())
            if depth:
                raise Refused("the merge queue is no longer empty")
            if main_sha(owner, name) == base:
                break
            print("`main` moved during the build.")
        else:
            raise Refused(f"`main` kept moving for {rounds} rounds; admit fewer changes and "
                          "rerun")
    summary = (f"`{command}` passed locally on the squash of {sha} onto `main` at {base} "
               f"(tree {built}).")
    if not merge:
        print(f"Ready: {summary}\nRerun with --merge to land it (the build is reused).")
        return 0
    result = subprocess.run(
        ["gh", "pr", "merge", str(number), "--repo", f"{owner}/{name}", "--admin", "--squash",
         "--match-head-commit", sha], capture_output=True, text=True)
    if result.returncode != 0:
        raise GhError(f"the merge was refused: {result.stderr.strip() or result.stdout.strip()}")
    landed, parents, landed_tree = merged_commit(owner, name, number)
    exact = parents == [base] and landed_tree == built
    if exact:
        outcome = (f"Its parent is {base} and its tree is {built}, exactly what was built. ")
    else:
        outcome = (f"**It is not what was built**: its parents are {', '.join(parents)} and its "
                   f"tree is {landed_tree}, while the build was of tree {built} on {base}. "
                   "`main` moved between the last check and the merge; treat `main` as "
                   "unvalidated until its own build passes. ")
    body = (f"Landed directly as {landed} by `scripts/land_bump.py`, on the request at "
            f"{request.url}. {summary} {outcome}The merge queue did not build this commit; "
            "`main`'s own build of it is the first hosted one, and CI holds other Lean builds "
            "until its cache is saved.")
    try:
        gh_json("-X", "POST", f"repos/{owner}/{name}/issues/{number}/comments", "-f",
                f"body={body}")
    except GhError as error:
        print(f"land_bump: merged, but the record was not posted ({error}); post it by hand:\n"
              f"{body}", file=sys.stderr)
    if not exact:
        raise GhError(f"#{number} landed as {landed}, but that commit is not the one built "
                      f"(parents {', '.join(parents)}, tree {landed_tree}; built tree {built} "
                      f"on {base})")
    print(f"#{number} landed as {landed}, the commit that was built. The freeze it held has "
          "ended with it.\nQueue held heads once the new cache is published: "
          f"python3 scripts/queue_status.py cache-ready {landed} <PR>@<approved-head> --wait 300")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("pr", type=int, help="the pin-bump pull request")
    parser.add_argument("sha", help="its full approved head commit")
    parser.add_argument("--merge", action="store_true",
                        help="merge after the check passes (default: stop and report)")
    parser.add_argument("--tree", type=Path, metavar="DIR",
                        help="worktree to build in (default .worktrees/land-bump-PR)")
    parser.add_argument("--drain", type=float, default=0, metavar="MINUTES",
                        help="wait this long for the merge queue to empty (default 0)")
    parser.add_argument("--check", default=DEFAULT_CHECK, metavar="COMMAND",
                        help=f"validation to run in the tree (default `{DEFAULT_CHECK}`)")
    parser.add_argument("--rounds", type=int, default=3, metavar="N",
                        help="how many times to rebuild when `main` moves (default 3)")
    parser.add_argument("--repo", default=queue_pr.REPO,
                        help=f"OWNER/NAME (default {queue_pr.REPO})")
    args = parser.parse_args(argv)
    if not re.fullmatch(r"[0-9a-f]{40}", args.sha):
        parser.error("SHA must be the full 40-character commit hash")
    if not re.fullmatch(r"[^/\s]+/[^/\s]+", args.repo):
        parser.error("--repo must be OWNER/NAME")
    if args.rounds < 1 or not shlex.split(args.check):
        parser.error("--rounds must be at least 1 and --check a command")
    if args.merge and args.check != DEFAULT_CHECK:
        parser.error("--merge lands only what the default check validated; use another "
                     "--check for diagnosis, without --merge")
    owner, name = args.repo.split("/", 1)
    try:
        common = Path(git("rev-parse", "--path-format=absolute", "--git-common-dir",
                          cwd=queue_pr.ROOT))
        root = common.parent
        tree = (args.tree or root / ".worktrees" / f"land-bump-{args.pr}").resolve()
        return land(owner, name, args.pr, args.sha, root=root, tree=tree, check=args.check,
                    drain=args.drain, rounds=args.rounds, merge=args.merge)
    except Refused as refused:
        print(f"#{args.pr} not landed: {refused}.")
        return 1
    except GhError as error:
        print(f"land_bump: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
