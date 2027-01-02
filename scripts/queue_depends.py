"""The `Depends-on:` lines of a pull request description.

A pull request declares that it must land after others with whole lines of its description,
outside fenced code blocks:

    Depends-on: #123
    Depends-on: #124, #125

Each line names one or more pull requests of the same repository as `#N`, separated by commas,
spaces or the word `and`. A leading list marker and bold markup are tolerated, and `Depends-on` is
matched without regard to case. Comments do not count: the author drops a dependency by editing the
line out. A line that is anything other than separated `#N` references is malformed and keeps the
pull request out of the queue, so that a dependency written some other way is not silently ignored.
"""

from __future__ import annotations

from pathlib import Path
import re
import sys
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gh_records  # noqa: E402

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


class Declared(NamedTuple):
    """The dependencies a description declares."""
    numbers: tuple[int, ...]  # in order of first mention, without repeats
    malformed: tuple[str, ...]  # `Depends-on:` lines that are not a list of `#N` references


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


def unmet(gh: gh_records.GitHub, body: str, base: str) -> list[str]:
    """Why a pull request with description `body` must wait: one reason per malformed line and per
    dependency that has not merged into `base`."""
    declared = parse(body)
    reasons = [f"malformed `Depends-on:` line: {gh_records.excerpt(line)}"
               for line in declared.malformed]
    for number in declared.numbers:
        try:
            pull = gh.get(f"repos/{gh.repo}/pulls/{number}")
        except gh_records.GitHubError as error:
            if error.status != 404:
                raise
            reasons.append(f"`Depends-on:` names #{number}, which is not a pull request")
            continue
        if not pull["merged"]:
            reasons.append(f"waits for #{number}, which is {pull['state']}")
        elif pull["base"]["ref"] != base:
            reasons.append(f"waits for #{number} to reach `{base}`; it merged into "
                           f"`{pull['base']['ref']}`")
    return reasons
