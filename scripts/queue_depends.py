#!/usr/bin/env python3
"""Read a pull request's `Depends-on:` lines and say whether those pull requests have merged.

Usage: python3 scripts/queue_depends.py PR [--repo OWNER/NAME]

A pull request declares that it must land after others with whole lines of its description,
outside fenced code blocks:

    Depends-on: #123
    Depends-on: #124, #125

Each line names one or more pull requests of the same repository as `#N`, separated by commas,
spaces or the word `and`. A leading list marker and bold markup are tolerated, and `Depends-on` is
matched without regard to case. Fenced code blocks are found as `gh_records.unfenced_lines` finds
them for review records. Only the description counts, not comments: its author removes a dependency
that no longer applies by editing the line out, which the description's edit history shows.

`scripts/queue_pr.py` calls `refusal` at its last gate before the enqueue mutation, after any wait
and queue replay, and does not enqueue until every named pull request has
merged into the same base (policy/review.md, "Declared dependencies"). An open dependency refuses,
whether or not it is in the merge queue: a queued entry can still be ejected, and the dependent
pull request could then land without it. A dependency closed without merging refuses until the
line is edited. A `Depends-on:` line that is anything other than separated `#N` references (prose,
a link, `#4#5`, `#0` or a number too large to be a pull request) also refuses, so that a dependency
written some other way is not silently ignored.

`scripts/tender_report.py` uses `parse` and `waiting` to list open pull requests whose
dependencies have all merged and those still waiting.

Exit status of the command: 0 when the pull request declares no dependency or all have merged,
1 when it must wait or a line is malformed, 2 on a `gh` error.
"""

from __future__ import annotations

import argparse
from pathlib import Path
import re
import sys
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gh_records  # noqa: E402
import queue_pr  # noqa: E402

DEPENDS_LINE = re.compile(
    r"[ \t]*(?:[-*][ \t]+|[0-9]{1,9}\.[ \t]+)?(?:\*\*)?Depends-on(?::\*\*|\*\*:|:)(.*)",
    re.IGNORECASE,
)
# Separator between two `#N` references: a single comma (optionally followed by `and`),
# or horizontal whitespace (optionally followed by `and`).
SEPARATOR = re.compile(
    r"(?:[ \t]*,(?:[ \t]+and[ \t]+|[ \t]*)|[ \t]+(?:and[ \t]+)?)",
    re.IGNORECASE,
)
# One reference. Ten ASCII digits bound the conversion; `MAX_NUMBER` then bounds the value.
REFERENCE = re.compile(r"#([1-9][0-9]{0,9})(?![0-9])")
MAX_NUMBER = 2**31 - 1  # GraphQL `Int`, the type of a pull request number
_MISSING_PR_ERROR = re.compile(
    r"(?:(?:gh|GraphQL):\s*)?"
    r"Could not resolve to (?:an issue or pull request|a PullRequest|an Issue)"
    r"(?: with the number of ([1-9][0-9]{0,9}))?\.?"
    r"(?:\s*\(repository\.d([1-9][0-9]{0,9})\))?",
    re.IGNORECASE,
)

BODY_QUERY = """
query($owner: String!, $name: String!, $number: Int!) {
  repository(owner: $owner, name: $name) {
    pullRequest(number: $number) { body baseRefName }
  }
}"""
STATE_FIELDS = "state baseRefName mergeQueueEntry { position }"


class Declared(NamedTuple):
    """The dependencies a description declares."""
    numbers: tuple[int, ...]  # in order of first mention, without repeats
    malformed: tuple[str, ...]  # `Depends-on:` lines that are not a list of `#N` references


class Dependency(NamedTuple):
    """A named pull request as GitHub reports it."""
    number: int
    state: str  # `MERGED`, `OPEN` or `CLOSED`
    base: str  # the branch it targets, or merged into
    queued: bool = False


def _parse_references(value: str) -> list[int] | None:
    """Parse `#N` references separated by commas, spaces or `and`, with optional trailing `.`."""
    text = value.strip()
    if not text:
        return None
    if text.endswith("."):
        text = text[:-1]
        if not text or text[-1] in " \t":
            return None
    pos, end = 0, len(text)
    found: list[int] = []
    while True:
        ref = REFERENCE.match(text, pos)
        if not ref:
            return None
        number = int(ref[1])
        if number > MAX_NUMBER:
            return None
        found.append(number)
        pos = ref.end()
        if pos == end:
            return found
        sep = SEPARATOR.match(text, pos)
        if not sep or sep.end() == end:
            return None
        pos = sep.end()


def parse(body: str | None) -> Declared:
    """The dependencies that the `Depends-on:` lines of a pull request description declare."""
    numbers: list[int] = []
    seen: set[int] = set()
    malformed: list[str] = []
    for _, raw in gh_records.unfenced_lines(body or ""):
        match = DEPENDS_LINE.fullmatch(raw)
        if not match:
            continue
        found = _parse_references(match[1])
        if found is None:
            malformed.append(raw.strip())
            continue
        for number in found:
            if number not in seen:
                seen.add(number)
                numbers.append(number)
    return Declared(tuple(numbers), tuple(malformed))


def waiting(number: int, declared: Declared, dependencies: dict[int, Dependency | None],
            base: str = "main") -> list[str]:
    """Why pull request `number` may not be queued yet: one reason per malformed line and per
    dependency that has not merged into `base`. `dependencies` maps each declared number to its
    state, or to `None` when it is not a pull request of the repository."""
    reasons = [f"its `Depends-on:` line `{queue_pr._excerpt(line)}` is not a list of `#N` pull "
               "request numbers separated by commas, spaces or `and`; correct the line in the PR "
               "description"
               for line in declared.malformed]
    for dependency in declared.numbers:
        found = dependencies.get(dependency)
        if dependency == number:
            reasons.append(f"its `Depends-on:` line names #{number} itself; correct the line in "
                           "the PR description")
        elif found is None:
            reasons.append(f"`Depends-on:` names #{dependency}, which is not a pull request of "
                           "this repository; correct the line in the PR description")
        elif found.state == "MERGED":
            if found.base != base:
                reasons.append(
                    f"`Depends-on:` #{dependency} merged into `{found.base}`, not `{base}`; wait "
                    f"until that work reaches `{base}` and name the pull request that lands it")
        elif found.state == "OPEN":
            where = ("is in the merge queue and has not landed; wait for it to merge"
                     if found.queued else "is still open; land it first")
            reasons.append(f"`Depends-on:` #{dependency} {where}, then rerun")
        else:
            reasons.append(
                f"`Depends-on:` #{dependency} was closed without merging; if the dependency no "
                "longer applies, its author edits the line out of the PR description, saying why "
                "in a comment")
    return reasons


def fetch_declared(owner: str, name: str, number: int, graphql=None) -> tuple[Declared, str]:
    """The dependencies pull request `number` declares, and the branch it targets."""
    graphql = graphql or queue_pr.gh_graphql
    data = graphql(BODY_QUERY, owner=owner, name=name, number=number)
    pr = (data.get("repository") or {}).get("pullRequest")
    if not isinstance(pr, dict) or not isinstance(pr.get("baseRefName"), str):
        raise queue_pr.GhError(f"pull request #{number} not found in {owner}/{name}")
    return parse(pr.get("body")), pr["baseRefName"]


def _is_missing_issue_or_pr_error(message: str, numbers: tuple[int, ...]) -> bool:
    """Whether every clause of `message` reports a missing issue/PR for one of `numbers`."""
    clauses = [part.strip() for line in message.splitlines() for part in line.split(";")
               if part.strip()]
    if not clauses:
        return False
    allowed = set(numbers)
    for clause in clauses:
        match = _MISSING_PR_ERROR.fullmatch(clause)
        if not match:
            return False
        num_str, alias_str = match[1], match[2]
        if num_str is not None and alias_str is not None and num_str != alias_str:
            return False
        for digits in (num_str, alias_str):
            if digits is not None and int(digits) not in allowed:
                return False
    return True


def fetch_dependencies(owner: str, name: str, numbers: tuple[int, ...],
                       graphql=None) -> dict[int, Dependency | None]:
    """The state of each of `numbers`, in one query; `None` for a number that is an issue or
    does not exist."""
    if not numbers:
        return {}
    graphql = graphql or queue_pr.gh_graphql
    # `issueOrPullRequest` answers null fields for an issue instead of failing the whole query.
    fields = " ".join(
        f"d{number}: issueOrPullRequest(number: {number}) "
        f"{{ __typename ... on PullRequest {{ {STATE_FIELDS} }} }}" for number in numbers)
    query = ("query($owner: String!, $name: String!) { repository(owner: $owner, name: $name) "
             f"{{ {fields} }} }}")
    try:
        data = graphql(query, owner=owner, name=name)
    except queue_pr.GhError as error:
        if not _is_missing_issue_or_pr_error(str(error), numbers):
            raise
        # A number that names nothing fails the batch; ask one at a time to find which.
        if len(numbers) == 1:
            return {numbers[0]: None}
        found: dict[int, Dependency | None] = {}
        for number in numbers:
            found.update(fetch_dependencies(owner, name, (number,), graphql))
        return found
    repository = data.get("repository")
    if not isinstance(repository, dict):
        raise queue_pr.GhError(f"repository {owner}/{name} not found")
    found = {}
    for number in numbers:
        node = repository.get(f"d{number}")
        if not isinstance(node, dict) or node.get("__typename") != "PullRequest":
            found[number] = None
            continue
        state, base = node.get("state"), node.get("baseRefName")
        if state not in {"MERGED", "OPEN", "CLOSED"} or not isinstance(base, str):
            raise queue_pr.GhError(f"GitHub returned no state for pull request #{number}")
        found[number] = Dependency(number, state, base, node.get("mergeQueueEntry") is not None)
    return found


def refusal(owner: str, name: str, number: int, graphql=None) -> str | None:
    """Why pull request `number` may not be queued yet on account of its `Depends-on:` lines, or
    `None` when it declares none or all have merged into its base.

    One GraphQL call when the description has no such line and two when every named number is an
    issue or pull request. When a number names nothing GitHub fails the batch, and each number is
    then asked for separately: `2 + n` calls for `n` distinct numbers."""
    declared, base = fetch_declared(owner, name, number, graphql)
    if not declared.numbers and not declared.malformed:
        return None
    others = tuple(n for n in declared.numbers if n != number)
    reasons = waiting(number, declared, fetch_dependencies(owner, name, others, graphql), base)
    return "; ".join(reasons) if reasons else None


def _pr_number(value: str) -> int:
    if not re.fullmatch(r"[1-9][0-9]{0,9}", value) or int(value) > MAX_NUMBER:
        raise argparse.ArgumentTypeError(f"a positive integer PR number (<= {MAX_NUMBER})")
    return int(value)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("pr", type=_pr_number, help="pull request number")
    parser.add_argument("--repo", default=queue_pr.REPO,
                        help=f"OWNER/NAME (default {queue_pr.REPO})")
    args = parser.parse_args(argv)
    if not re.fullmatch(r"[^/\s]+/[^/\s]+", args.repo):
        parser.error("--repo must be OWNER/NAME")
    owner, name = args.repo.split("/", 1)
    try:
        declared, base = fetch_declared(owner, name, args.pr)
        others = tuple(n for n in declared.numbers if n != args.pr)
        reasons = waiting(args.pr, declared, fetch_dependencies(owner, name, others), base)
    except queue_pr.GhError as error:
        print(f"queue_depends: {error}", file=sys.stderr)
        return 2
    if reasons:
        print(f"#{args.pr} must wait: " + "; ".join(reasons) + ".")
        return 1
    if declared.numbers:
        print(f"#{args.pr}: every `Depends-on:` pull request has merged into `{base}` ("
              + ", ".join(f"#{n}" for n in declared.numbers) + ").")
    else:
        print(f"#{args.pr} declares no `Depends-on:` line.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
