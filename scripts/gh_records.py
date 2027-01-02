#!/usr/bin/env python3
"""GitHub access and discussion parsing shared by the maintenance scripts.

Every call goes through `GitHub`, which wraps `gh api`, counts calls, follows pagination, backs off
and retries on a rate-limit response, and refuses to start a scan when the account's remaining REST
budget is below a floor, so that one report cannot spend what other fleets need.

An issue's or pull request's timeline (`issues/N/timeline`) supplies, in one paginated listing, its
comments and submitted reviews, pushes, base changes and merge-queue events. `posts` turns it into
`Post` records, and `open_release` reads the two lines that hand over a pull request. Each stands
alone outside fenced code blocks; matching is case-sensitive and tolerates leading whitespace and a
leading `**`:

    RELEASED by=<id> reason=<text>
    TAKEOVER by=<id>

A release counts only from the pull request author's login. A later `TAKEOVER` closes it when posted
by a repository collaborator, member or owner (GitHub's `author_association`) or by the returning
author.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from datetime import datetime, timedelta, timezone
import json
import re
import subprocess
import threading
import time
from urllib.parse import quote

REPO = "cslib-community/cslib-frontier"
ACCEPT = "Accept: application/vnd.github+json"
# Refuse to start a scan with fewer REST calls left than this on the shared account.
MIN_REMAINING = 500
# `gh` reports both the primary and the secondary (abuse) limits with these words.
RATE_LIMITED = re.compile(r"rate limit|HTTP 429|abuse detection", re.IGNORECASE)
HTTP_STATUS = re.compile(r"\(HTTP (\d{3})\)")


class GitHubError(RuntimeError):
    """A `gh api` call failed; `status` is the HTTP status when `gh` reported one."""

    def __init__(self, message: str, status: int | None = None):
        super().__init__(message)
        self.status = status


class GitHub:
    """REST calls through `gh api`, one per page, with call counting and rate-limit backoff."""

    def __init__(self, repo: str = REPO, *, run: Callable = subprocess.run,
                 sleep: Callable[[float], None] = time.sleep, retries: int = 4,
                 backoff: float = 45.0):
        self.repo = repo
        self.calls = 0
        self.remaining_seen: int | None = None
        self._run, self._sleep = run, sleep
        self._retries, self._backoff = retries, backoff
        self._lock = threading.Lock()

    def _gh(self, args: list[str], stdin: str | None = None) -> str:
        for attempt in range(self._retries + 1):
            with self._lock:
                self.calls += 1
            try:
                return self._run(["gh", "api", *args], check=True, capture_output=True,
                                 text=True, timeout=120, input=stdin).stdout
            except subprocess.CalledProcessError as error:
                stderr = (error.stderr or "").strip()
                if attempt < self._retries and RATE_LIMITED.search(stderr):
                    self._sleep(self._backoff)
                    continue
                status = HTTP_STATUS.search(stderr)
                raise GitHubError(f"gh api {' '.join(args)}: {stderr}",
                                  int(status.group(1)) if status else None) from error
        raise AssertionError("unreachable")

    def _page(self, url: str) -> tuple[object, str | None]:
        """One GET with its headers: the decoded body and the next page's URL."""
        lines = self._gh(["-H", ACCEPT, "--include", url]).split("\n")
        end = next((i for i, line in enumerate(lines) if i and not line.strip("\r")), len(lines))
        headers = "\n".join(line.rstrip("\r") for line in lines[1:end])
        body = "\n".join(lines[end + 1:])
        if left := re.search(r"^x-ratelimit-remaining:\s*(\d+)", headers, re.I | re.M):
            self.remaining_seen = int(left.group(1))
        link = re.search(r"^link:(.*)$", headers, re.I | re.M)
        after = re.search(r'<([^>]+)>;\s*rel="next"', link.group(1)) if link else None
        return (json.loads(body) if body.strip() else None), (after.group(1) if after else None)

    def get(self, endpoint: str):
        """One GET; the decoded JSON body."""
        return self._page(endpoint)[0]

    def get_all(self, endpoint: str, key: str | None = None) -> list:
        """Every page of a listing; `key` names the list in an object-valued page."""
        records: list = []
        url: str | None = endpoint
        while url:
            page, url = self._page(url)
            records += (page or []) if key is None else (page or {}).get(key, [])
        return records

    def write(self, method: str, endpoint: str, body: dict | None = None):
        """A POST, PATCH or DELETE with a JSON body."""
        args = ["-H", ACCEPT, "--method", method, endpoint]
        if body is not None:
            args += ["--input", "-"]
        out = self._gh(args, None if body is None else json.dumps(body))
        return json.loads(out) if out.strip() else None

    def graphql(self, query: str, **variables: str | int) -> dict:
        args = ["graphql", "-f", f"query={query}"]
        for key, value in variables.items():
            args += ["-F" if isinstance(value, int) else "-f", f"{key}={value}"]
        answer = json.loads(self._gh(args))
        if answer.get("errors"):
            raise GitHubError("; ".join(e.get("message", str(e)) for e in answer["errors"]))
        return answer["data"]

    def remaining(self) -> tuple[int, datetime]:
        """REST calls left on the account and when the budget resets (not itself counted)."""
        core = self.get("rate_limit")["resources"]["core"]
        with self._lock:
            self.calls -= 1
        return core["remaining"], datetime.fromtimestamp(core["reset"], timezone.utc)

    def require_budget(self, floor: int) -> None:
        left, reset = self.remaining()
        if left < floor:
            raise GitHubError(f"the account has {left} REST calls left until "
                              f"{fmt_time(reset)}, below the floor of {floor}; rerun later "
                              "or lower --min-remaining")

    def timeline(self, number: int) -> list[dict]:
        return self.get_all(f"repos/{self.repo}/issues/{number}/timeline?per_page=100")

    def open_pulls(self) -> list[dict]:
        return self.get_all(f"repos/{self.repo}/pulls?state=open&per_page=100")

    def ref_path(self, branch: str) -> str:
        return f"repos/{self.repo}/git/refs/heads/{quote(branch, safe='/')}"


def parallel(function: Callable, items: Iterable, jobs: int) -> list:
    """`function` over `items` with at most `jobs` concurrent calls, in order."""
    items = list(items)
    if jobs <= 1 or len(items) <= 1:
        return [function(item) for item in items]
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        return list(pool.map(function, items))


def utcnow() -> datetime:
    return datetime.now(timezone.utc)


def parse_time(value: str) -> datetime:
    return datetime.fromisoformat(value.replace("Z", "+00:00"))


def fmt_time(value: datetime) -> str:
    return value.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%MZ")


def fmt_age(now: datetime, then: datetime) -> str:
    seconds = (now - then).total_seconds()
    if seconds < 0:
        return "in " + fmt_age(then, now)
    if seconds < 2 * 3600:
        return f"{int(seconds // 60)}m"
    if seconds < 2 * 86400:
        return f"{int(seconds // 3600)}h"
    return f"{int(seconds // 86400)}d"


def parse_age(value: str) -> timedelta:
    """`14d`, `48h` or `90m`."""
    match = re.fullmatch(r"(\d+)([dhm])", value.strip())
    if not match:
        raise ValueError(f"expected an age such as 14d, 48h or 90m, not {value!r}")
    unit = {"d": "days", "h": "hours", "m": "minutes"}[match.group(2)]
    return timedelta(**{unit: int(match.group(1))})


def short(sha: str) -> str:
    return sha[:12]


def excerpt(line: str, limit: int = 160) -> str:
    line = " ".join(line.split())
    return line if len(line) <= limit else line[:limit - 3] + "..."


_LIST_MARKER = re.compile(r"([-*+]|[0-9]{1,9}[.)])([ \t]+|$)")


def _visual_indent(line: str, pos: int = 0, start_col: int = 0) -> tuple[int, int]:
    """`(visual_columns, next_pos)` after ASCII spaces and 4-column tabs starting at `pos`."""
    col, length = start_col, len(line)
    while pos < length:
        ch = line[pos]
        if ch == " ":
            col += 1
        elif ch == "\t":
            col += 4 - (col % 4)
        else:
            break
        pos += 1
    return col, pos


def _parse_fence(line: str, pos: int) -> tuple[str, int, int] | None:
    """`(char, length, after_pos)` when `line[pos:]` begins with at least three backticks or
    tildes."""
    length = len(line)
    if pos >= length or line[pos] not in ("`", "~"):
        return None
    ch = line[pos]
    end = pos
    while end < length and line[end] == ch:
        end += 1
    run = end - pos
    if run < 3:
        return None
    return ch, run, end


def _thematic_break_suffix(line: str) -> tuple[int, int]:
    """`(tb_start, third_from_end)` for the maximal trailing CommonMark thematic-break suffix of
    `line`. A non-whitespace offset `pos` starts a thematic break `line[pos:]` iff
    `tb_start <= pos <= third_from_end`."""
    length = len(line)
    index = length - 1
    while index >= 0 and line[index] in (" ", "\t"):
        index -= 1
    if index < 0 or line[index] not in ("-", "*", "_"):
        return length, -1
    tb_ch = line[index]
    count = 0
    third = -1
    start = index
    while index >= 0:
        ch = line[index]
        if ch == tb_ch:
            count += 1
            if count == 3:
                third = index
            start = index
        elif ch in (" ", "\t"):
            start = index
        else:
            break
        index -= 1
    if count < 3:
        return length, -1
    return start, third


def unfenced_lines(body: str) -> list[tuple[int, str]]:
    """`(line_number, line)` pairs of `body` outside CommonMark fenced code blocks (including
    fenced blocks nested inside list items)."""
    out: list[tuple[int, str]] = []
    fence: tuple[str, int, int] | None = None
    list_indents: list[int] = []
    for index, raw in enumerate(body.splitlines()):
        length = len(raw)
        indent, pos = _visual_indent(raw)
        if fence is not None:
            fence_ch, fence_len, base_col = fence
            if pos == length:
                continue
            if indent >= base_col:
                parsed = _parse_fence(raw, pos) if indent - base_col <= 3 else None
                if (parsed is not None and parsed[0] == fence_ch
                        and parsed[1] >= fence_len and _visual_indent(raw, parsed[2])[1] == length):
                    fence = None
                continue
            # Dedented past the enclosing list item's content column: the list item (and its
            # fenced block) ended, so reprocess this line outside the fence.
            fence = None

        if pos == length:
            out.append((index, raw))
            continue

        while list_indents and list_indents[-1] > indent:
            list_indents.pop()

        cur_col, cur_pos = indent, pos
        tb_bounds: tuple[int, int] | None = None
        while True:
            base_col = list_indents[-1] if list_indents else 0
            if cur_col - base_col > 3:
                break
            match = _LIST_MARKER.match(raw, cur_pos)
            if not match:
                break
            if tb_bounds is None:
                tb_bounds = _thematic_break_suffix(raw)
            if tb_bounds[0] <= cur_pos <= tb_bounds[1]:
                break
            marker_len = len(match.group(1))
            marker_end = cur_col + marker_len
            ws_col, body_pos = _visual_indent(raw, cur_pos + marker_len, marker_end)
            spaces = ws_col - marker_end
            if body_pos == length or spaces >= 5:
                list_indents.append(marker_end + 1)
                cur_col, cur_pos = ws_col, body_pos
                break
            list_indents.append(ws_col)
            cur_col, cur_pos = ws_col, body_pos

        base_col = list_indents[-1] if list_indents else 0
        if cur_col - base_col <= 3:
            parsed = _parse_fence(raw, cur_pos)
            if parsed is not None and (parsed[0] == "~" or raw.find("`", parsed[2]) == -1):
                fence = (parsed[0], parsed[1], base_col)
                continue
        out.append((index, raw))
    return out


@dataclass(frozen=True)
class Post:
    """A PR or issue body, comment or submitted review, in timeline order (`seq`)."""

    when: datetime
    author: str
    body: str
    url: str
    kind: str  # "body", "comment" or "review"
    seq: int = 0
    state: str = ""  # a review's state, lower case
    commit: str = ""  # a review's commit
    author_association: str = ""  # GitHub's author_association, upper case

    def lines(self) -> list[str]:
        return self.body.splitlines()

    def unfenced_lines(self) -> list[tuple[int, str]]:
        return unfenced_lines(self.body)


def _login(user: object) -> str:
    login = user.get("login") if isinstance(user, dict) else None
    return login if isinstance(login, str) else ""


def posts(item: dict, events: list[dict]) -> list[Post]:
    """The body, comments and submitted reviews of a PR or issue, oldest first."""
    found = [Post(parse_time(item["created_at"]), _login(item.get("user")), item.get("body") or "",
                  item.get("html_url", ""), "body",
                  author_association=(item.get("author_association") or "").upper())]
    for event in events:
        kind = event.get("event")
        common = (event.get("body") or "", event.get("html_url", ""))
        association = (event.get("author_association") or "").upper()
        if kind == "commented":
            author = _login(event.get("user") or event.get("actor"))
            found.append(Post(parse_time(event["created_at"]), author, *common, "comment",
                              author_association=association))
        elif kind == "reviewed" and event.get("submitted_at") and event.get("state") != "pending":
            found.append(Post(parse_time(event["submitted_at"]), _login(event.get("user")), *common,
                              "review", state=event.get("state", ""),
                              commit=event.get("commit_id") or "", author_association=association))
    found.sort(key=lambda post: post.when)
    return [replace(post, seq=index) for index, post in enumerate(found)]


PREFIX = r"^[ \t]*(?:\*\*)?"
PR_RELEASE = re.compile(PREFIX + r"RELEASED by=(\S+) reason=(.*)$")
TAKEOVER = re.compile(PREFIX + r"TAKEOVER by=(\S+?)(?:\*\*)?[ \t]*$")
# GitHub `author_association` values that identify a repository maintainer or coordinator.
COORDINATOR_ASSOCIATIONS = frozenset({"OWNER", "MEMBER", "COLLABORATOR"})


def open_release(items: list[Post], author: str) -> Post | None:
    """The author's last `RELEASED` post, unless an authorized `TAKEOVER` followed it."""
    owner = author.strip().lower()
    found: Post | None = None
    for post in items:
        by_owner = bool(owner) and post.author.strip().lower() == owner
        authorized = by_owner or post.author_association.upper() in COORDINATOR_ASSOCIATIONS
        for _, line in post.unfenced_lines():
            if by_owner and PR_RELEASE.match(line):
                found = post
            elif authorized and TAKEOVER.match(line):
                found = None
    return found


def markdown_cell(text: str) -> str:
    return text.replace("|", "\\|").replace("\n", " ")
