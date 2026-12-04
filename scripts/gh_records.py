#!/usr/bin/env python3
"""GitHub access and record parsing shared by the maintenance reports.

`tender_report.py`, `stale_notices.py` and `branch_cleanup.py` read pull requests, issues and
branches through `gh api`. They use the REST API, which has a larger budget on the shared account
than GraphQL; GraphQL is used only where REST has no endpoint (converting a pull request to a
draft). Every call goes through `GitHub`, which counts calls, follows pagination, backs off and
retries on a rate-limit response, and refuses to start a scan when the account's remaining REST
budget is below a floor, so that one report cannot spend what other fleets need.

A pull request's or issue's timeline (`issues/N/timeline`) supplies, in one paginated listing, its
comments, submitted reviews with their bodies and commits, pushes, base changes and merge-queue
events. `posts` turns it into `Post` records, and the parsers below read the machine-readable lines
that reviewers and coordinators write. Each line stands alone outside fenced code blocks in a PR
body, comment or review body; matching is case-sensitive and tolerates leading whitespace and a
leading `**`:

    HOLD owner=<id> until=<YYYY-MM-DDTHH:MMZ> reason=<free text to end of line>
    HOLD-RELEASED by=<id> reason=<text>
    CLAIM review head=<40-hex sha> by=<reviewer-id> until=<YYYY-MM-DDTHH:MMZ>
    CLAIM-RELEASED head=<40-hex sha> by=<reviewer-id> reason=<text>
    RELEASED by=<id> reason=<text>
    TAKEOVER by=<id>

A verdict, hold, claim or their release counts only in a post from a GitHub account with write
access to the repository: an id in a line is a label that anyone can type. `posts` marks each post
with `GitHub.can_write`'s answer for its account (one REST call per account, which GitHub answers
only for a caller with write access), and `ignored_records` lists the lines that did not count.

A hold is released by a later `HOLD-RELEASED` line from its owner (`maintainer` and the
maintainer's login name each other, in a post from the maintainer's own account), by a later one
whose reason starts with `expired` once the hold's `until` has passed, or, for blocking purposes,
when `until` passes. A PR release requires
the PR author's GitHub login; a later `TAKEOVER` closes it only when posted by a repository
collaborator/member/owner (per GitHub's `author_association`) or by the returning PR author, while
any other `TAKEOVER` line is kept as unverified text rather than clearing the release. A verdict is a review or
comment whose first non-empty line begins with `**APPROVE**` or `**REQUEST_CHANGES**` followed by
` at <sha>`; a submitted review without such a line counts by its GitHub state (approved or changes
requested) at the commit it was submitted on. Inline review comments are not read.

Free-text holds written before the line format still bind until a coordinator converts them.
`free_text_holds` finds likely ones by wording, for a person to read; it cannot tell whether one is
still in force.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone
import json
import re
import subprocess
import threading
import time
from urllib.parse import quote

REPO = "cslib-community/cslib-frontier"
MAINTAINER = "SamuelSchlesinger"
ACCEPT = "Accept: application/vnd.github+json"
# Refuse to start a scan with fewer REST calls left than this on the shared account.
MIN_REMAINING = 500
# `gh` reports both the primary and the secondary (abuse) limits with these words.
RATE_LIMITED = re.compile(r"rate limit|HTTP 429|abuse detection", re.IGNORECASE)
HTTP_STATUS = re.compile(r"\(HTTP (\d{3})\)")
# GitHub's base roles for an account on a repository (it reports `maintain` as `write` and
# `triage` as `read`), and those that can push.
PERMISSIONS = frozenset({"admin", "write", "read", "none"})
WRITE_PERMISSIONS = frozenset({"admin", "write"})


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
        self._writers: dict[str, bool] = {}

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

    def graphql(self, query: str, **variables: str) -> dict:
        args = ["graphql", "-f", f"query={query}"]
        for key, value in variables.items():
            args += ["-f", f"{key}={value}"]
        return json.loads(self._gh(args))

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

    def can_write(self, login: str) -> bool:
        """Whether the account `login` has write access to the repository; one GET per account.

        GitHub answers only a caller that has write access itself. Any failure raises, a 404
        included: GitHub answers 404 to a token that may not read the permission as well as for
        a name it does not know, and reading either as "no" would silently drop that account's
        holds and requests for changes. (The posts of a deleted account belong to `ghost`, which
        GitHub answers for like any other account.)
        """
        key = login.lower()
        with self._lock:
            known = self._writers.get(key)
        if known is not None:
            return known
        answer = self.get(f"repos/{self.repo}/collaborators/{quote(login, safe='')}/permission")
        permission = answer.get("permission") if isinstance(answer, dict) else None
        if permission not in PERMISSIONS:
            raise GitHubError(f"GitHub returned no repository permission for `{login}`")
        with self._lock:
            self._writers[key] = permission in WRITE_PERMISSIONS
        return permission in WRITE_PERMISSIONS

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


FENCE = re.compile(r"^(`{3,}|~{3,})")


def unfenced_lines(body: str) -> list[tuple[int, str]]:
    """`(line_number, line)` pairs of `body` outside fenced code blocks."""
    out: list[tuple[int, str]] = []
    fence: str | None = None
    for index, raw in enumerate(body.splitlines()):
        stripped = raw.strip()
        if fence is not None:
            if stripped.startswith(fence) and not stripped.lstrip(fence[0]).strip():
                fence = None
        elif match := FENCE.match(stripped):
            fence = match.group(1)
        else:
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
    writer: bool = False  # whether the author has write access; only then do its records count

    def lines(self) -> list[str]:
        return self.body.splitlines()

    def unfenced_lines(self) -> list[tuple[int, str]]:
        return unfenced_lines(self.body)


def posts(item: dict, events: list[dict],
          can_write: Callable[[str], bool] | None = None) -> list[Post]:
    """The body, comments and submitted reviews of a PR or issue, oldest first.

    `can_write` says whether an account has write access (`GitHub.can_write`), and each post is
    marked with its answer. Without it no post is marked, so no verdict or record in them counts.
    """
    found = [Post(parse_time(item["created_at"]), (item.get("user") or {}).get("login", ""),
                  item.get("body") or "", item.get("html_url", ""), "body",
                  author_association=(item.get("author_association") or "").upper())]
    for event in events:
        kind = event.get("event")
        assoc = (event.get("author_association") or "").upper()
        if kind == "commented":
            found.append(Post(parse_time(event["created_at"]),
                              (event.get("user") or event.get("actor") or {}).get("login", ""),
                              event.get("body") or "", event.get("html_url", ""), "comment",
                              author_association=assoc))
        elif kind == "reviewed" and event.get("submitted_at") and event.get("state") != "pending":
            found.append(Post(parse_time(event["submitted_at"]),
                              (event.get("user") or {}).get("login", ""), event.get("body") or "",
                              event.get("html_url", ""), "review", state=event.get("state", ""),
                              commit=event.get("commit_id") or "", author_association=assoc))
    found.sort(key=lambda post: post.when)
    return [Post(p.when, p.author, p.body, p.url, p.kind, i, p.state, p.commit,
                 p.author_association,
                 bool(p.author) and can_write is not None and can_write(p.author))
            for i, p in enumerate(found)]


# The line formats. `PREFIX` tolerates leading whitespace and a leading `**`.
PREFIX = r"^[ \t]*(?:\*\*)?"
STAMP = r"(\d{4}-\d{2}-\d{2}T\d{2}:\d{2}Z)"
HOLD = re.compile(PREFIX + r"HOLD owner=(\S+) until=" + STAMP + r" reason=(.*)$")
RELEASE = re.compile(PREFIX + r"HOLD-RELEASED by=(\S+) reason=(.*)$")
CLAIM = re.compile(PREFIX + r"CLAIM review head=([0-9a-f]{40}) by=(\S+) until=" + STAMP
                   + r"(?:\*\*)?[ \t]*$")
CLAIM_RELEASE = re.compile(PREFIX + r"CLAIM-RELEASED head=([0-9a-f]{40}) by=(\S+) reason=(.*)$")
PR_RELEASE = re.compile(PREFIX + r"RELEASED by=(\S+) reason=(.*)$")
TAKEOVER = re.compile(PREFIX + r"TAKEOVER by=(\S+?)(?:\*\*)?[ \t]*$")
VERDICT = re.compile(r"[ \t]*\*\*(APPROVE|REQUEST_CHANGES)\*\* at `?([0-9a-f]{7,40})(?![0-9a-f])`?"
                     r"(?: by `?([^\s`]+)`?)?")
CLAIM_LEASE = timedelta(minutes=45)


def clean_id(value: str) -> str:
    return value.strip("`*")


def clean_reviewer_id(value: str) -> str:
    return value.strip("`*").rstrip(".,;:)").strip("`*")


def clean_reason(value: str) -> str:
    return re.sub(r"\s*\*\*\s*$", "", value).strip()


def _record_time(value: str) -> datetime | None:
    try:
        return parse_time(value)
    except ValueError:
        return None


def is_record_line(line: str) -> bool:
    """Whether `line` is a well-formed `HOLD`, `HOLD-RELEASED`, `CLAIM review` or `CLAIM-RELEASED`
    record."""
    if match := HOLD.match(line):
        return _record_time(match.group(2)) is not None
    if RELEASE.match(line):
        return True
    if match := CLAIM.match(line):
        return _record_time(match.group(3)) is not None
    if CLAIM_RELEASE.match(line):
        return True
    return False


def sha_matches(sha: str, full: str) -> bool:
    """Whether `sha` (at least seven hex digits) names the commit `full`."""
    return len(sha) >= 7 and bool(full) and full.startswith(sha)


@dataclass(frozen=True)
class Verdict:
    decision: str  # "APPROVE" or "REQUEST_CHANGES"
    sha: str
    post: Post
    formal: bool  # from the review's GitHub state rather than a verdict line
    reviewer: str = ""


def verdict_of(post: Post) -> Verdict | None:
    """The verdict a post records, if any; none when its account has no write access."""
    if not post.writer:
        return None
    first = next((line for line in post.lines() if line.strip()), "")
    match = VERDICT.match(first)
    if match and (post.kind != "review" or post.state != "dismissed"):
        reviewer = clean_reviewer_id(match.group(3)) if match.group(3) else ""
        return Verdict(match.group(1), match.group(2), post, False, reviewer)
    if post.kind == "review" and post.commit:
        decision = {"approved": "APPROVE", "changes_requested": "REQUEST_CHANGES"}.get(post.state)
        if decision:
            return Verdict(decision, post.commit, post, True, post.author)
    return None


def verdicts(items: list[Post]) -> list[Verdict]:
    return [v for v in map(verdict_of, items) if v]


def current_approval(items: list[Post]) -> Verdict | None:
    """The latest approval, unless a request for changes was posted after it."""
    latest = None
    for verdict in verdicts(items):
        latest = verdict
    return latest if latest and latest.decision == "APPROVE" else None


def releases(owner: str, by: str, account: str, maintainer: str = MAINTAINER) -> bool:
    """Whether `HOLD-RELEASED by=<by>`, posted from `account`, comes from the owner of a hold
    with `owner=<owner>`.

    `maintainer` and the maintainer's login name each other, but only in a post from the
    maintainer's own account: any account can type the word."""
    names = {"maintainer", maintainer}
    if owner in names:
        return by in names and account.lower() == maintainer.lower()
    return owner == by


@dataclass
class Hold:
    owner: str
    until: datetime
    reason: str
    post: Post
    line: int
    released_by: Post | None = None
    other_releases: list[str] = field(default_factory=list)

    def state(self, now: datetime) -> str:
        if self.released_by:
            return "released"
        return "active" if self.until > now else "expired"


def _scan_holds(items: list[Post],
                maintainer: str = MAINTAINER) -> tuple[list[Hold], list[tuple[int, str, str]]]:
    """The formatted holds, and the `(seq, by, account)` of each `HOLD-RELEASED` line posted while
    no formatted hold was open, read only in posts from accounts with write access."""
    found: list[Hold] = []
    unmatched_releases: list[tuple[int, str, str]] = []
    for post in items:
        if not post.writer:
            continue
        for number, line in post.unfenced_lines():
            if match := HOLD.match(line):
                until = _record_time(match.group(2))
                if until is not None:
                    found.append(Hold(clean_id(match.group(1)), until,
                                      clean_reason(match.group(3)), post, number))
            elif match := RELEASE.match(line):
                by, reason = clean_id(match.group(1)), clean_reason(match.group(2))
                had_open = any(not h.released_by for h in found)
                matched = False
                for hold in found:
                    if hold.released_by:
                        continue
                    if (releases(hold.owner, by, post.author, maintainer)
                            or (reason.startswith("expired") and hold.until <= post.when)):
                        hold.released_by = post
                        matched = True
                    else:
                        hold.other_releases.append(by)
                if not matched and not had_open:
                    unmatched_releases.append((post.seq, by, post.author))
    return found, unmatched_releases


def holds(items: list[Post], maintainer: str = MAINTAINER) -> list[Hold]:
    """Every formatted hold outside fenced code blocks, with the release line that released it.

    Holds and releases are read only in posts from accounts with write access."""
    return _scan_holds(items, maintainer)[0]


def ignored_records(items: list[Post]) -> list[tuple[Post, str]]:
    """The verdicts and record lines in posts from accounts without write access, oldest first.

    None of them counts, so each is returned with its post for a person to read."""
    found: list[tuple[Post, str]] = []
    for post in items:
        if post.writer:
            continue
        first = next((line for line in post.lines() if line.strip()), "")
        if VERDICT.match(first):
            found.append((post, excerpt(first)))
        elif post.kind == "review" and post.state in ("approved", "changes_requested"):
            found.append((post, f"a review that {post.state.replace('_', ' ')}"))
        found += [(post, excerpt(line)) for _, line in post.unfenced_lines()
                  if is_record_line(line)]
    return found


# GitHub `author_association` values that identify a repository maintainer or coordinator.
COORDINATOR_ASSOCIATIONS = frozenset({"OWNER", "MEMBER", "COLLABORATOR"})


@dataclass(frozen=True)
class Takeover:
    by: str
    post: Post


@dataclass
class Release:
    by: str
    reason: str
    post: Post
    unverified_takeovers: list[Takeover] = field(default_factory=list)


def open_release(items: list[Post], author: str | None = None) -> Release | None:
    """The last author-posted `RELEASED` line, unless an authorized `TAKEOVER` followed it.

    Only posts from the PR author's GitHub login (`author`, defaulting to the PR body's author)
    can open a release. A `TAKEOVER` closes it only when posted by a repository coordinator
    (`OWNER`, `MEMBER` or `COLLABORATOR` in GitHub's `author_association`) or by the returning PR
    author; any other `TAKEOVER` line is recorded on `unverified_takeovers` instead.
    """
    pr_author = (
        author if author is not None
        else next((p.author for p in items if p.kind == "body" and p.author), "")
    ).strip().lower()
    if not pr_author:
        return None
    found: Release | None = None
    for post in items:
        post_author = post.author.strip().lower()
        is_owner = post_author == pr_author
        authorized_takeover = (
            is_owner or post.author_association.upper() in COORDINATOR_ASSOCIATIONS
        )
        for _, line in post.unfenced_lines():
            if match := PR_RELEASE.match(line):
                if is_owner:
                    found = Release(clean_id(match.group(1)), clean_reason(match.group(2)), post)
            elif match := TAKEOVER.match(line):
                if found is not None:
                    if authorized_takeover:
                        found = None
                    else:
                        found.unverified_takeovers.append(Takeover(clean_id(match.group(1)), post))
    return found


@dataclass
class Claim:
    head: str
    by: str
    until: datetime
    post: Post
    ended_by: Post | None = None

    @property
    def expires(self) -> datetime:
        return min(self.until, self.post.when + CLAIM_LEASE)

    @property
    def lease_too_long(self) -> bool:
        return self.until - self.post.when > timedelta(minutes=45, seconds=59)


def claims(items: list[Post]) -> list[Claim]:
    """Each reviewer's latest review claim per head on the PR, with the post that ended it.

    A verdict or `CLAIM-RELEASED` line ends a claim when posted after it at the claimed head by the
    same reviewer (for a verdict, `by <id>` on its verdict line, or mentioning `<id>` when no other
    reviewer id is on the verdict line). Claims and their releases are read only in posts from
    accounts with write access.
    """
    latest: dict[tuple[str, str], Claim] = {}
    for post in items:
        if not post.writer:
            continue
        for _, line in post.unfenced_lines():
            if match := CLAIM.match(line):
                until = _record_time(match.group(3))
                if until is not None:
                    head, by = match.group(1), clean_id(match.group(2))
                    latest[(by, head)] = Claim(head, by, until, post)
            elif match := CLAIM_RELEASE.match(line):
                head, by = match.group(1), clean_id(match.group(2))
                claim = latest.get((by, head))
                if claim is not None and claim.ended_by is None:
                    claim.ended_by = post
    for verdict in verdicts(items):
        for claim in latest.values():
            if (claim.ended_by is not None or verdict.post.seq <= claim.post.seq
                    or not sha_matches(verdict.sha, claim.head)):
                continue
            mention = re.compile(rf"(?<![\w.-]){re.escape(claim.by)}(?![\w.-])")
            same = (verdict.reviewer == claim.by if (verdict.reviewer and not verdict.formal)
                    else (verdict.reviewer == claim.by or bool(mention.search(verdict.post.body))))
            if same:
                claim.ended_by = verdict.post
    return sorted(latest.values(), key=lambda claim: claim.post.seq)


# Wording that usually marks a free-text hold. STRONG wording (an upper-case `HOLD`, one of the
# phrases, or a request for human review, which AGENTS.md says the queueing reviewer waits for) is
# read across the PR unless an unmatched `HOLD-RELEASED` line later released it; WEAK wording,
# which also appears in ordinary discussion, only in the approval at the current head and the posts
# after it. "Agent review is not human review" matches neither.
STRONG_WORD = re.compile(r"\bHOLD\b")
HUMAN_REVIEW = re.compile(
    r"\b(?:hold|held|wait(?:s|ing)?|awaiting|needs?|requires?|request(?:s|ed|ing)?) (?:for )?"
    r"(?:an? )?human review\b|\bhuman review (?:is |was )?(?:requested|required|pending)\b",
    re.IGNORECASE)
STRONG_PHRASE = re.compile(
    r"\bon hold\b|\b(?:do not|don't) (?:yet )?(?:queue|merge)\b",
    re.IGNORECASE)
WEAK_HOLD = re.compile(
    r"\b(?:held (?:from|until|pending|for|back|off)|(?:queueing|queuing|is|remains|stays) held|"
    r"holds (?:below|above)|see holds|with holds|hold \d|"
    r"hold(?:ing)? (?:queueing|queuing|the queue|from|until|pending|on|for)|"
    r"not (?:yet )?queued)\b", re.IGNORECASE)
# Any mention of queueing, sequencing or waiting on another PR in a post after the approval at the
# head, such as another coordinator's "I'll verify the resulting delta before queueing", is also
# read as a possible hold.
QUEUE_TALK = re.compile(
    r"\bqueu(?:e|es|ed|eing|ing)\b|\bsequenc(?:e|es|ed|ing)\b|"
    r"\bwait(?:s|ing)? (?:for|on|until)\b|\bafter #\d+ (?:lands|merges)\b|"
    r"\bconflict(?:s|ing)? with #\d+", re.IGNORECASE)


def _strong(line: str) -> bool:
    return bool(STRONG_WORD.search(line) or STRONG_PHRASE.search(line) or HUMAN_REVIEW.search(line))


def free_text_holds(items: list[Post], since: Post | None,
                    maintainer: str = MAINTAINER) -> list[tuple[Post, str]]:
    """Lines outside fenced code blocks that look like holds not written in the line format.

    `since` is the approval at the current head; weak wording counts only from it on, and any
    mention of queueing, sequencing or waiting in a later post by a person (not a `[bot]`). An
    earlier free-text hold is cleared only by a later `HOLD-RELEASED` line that was not paired with
    an earlier formatted `HOLD` (and for a human-review request, only from `maintainer`).
    """
    _, unmatched_releases = _scan_holds(items, maintainer)
    found = []
    for post in items:
        weak_ok = since is not None and post.seq >= since.seq
        talk_ok = (since is not None and post.seq > since.seq and post.kind != "body"
                   and not post.author.endswith("[bot]"))
        for _, line in post.unfenced_lines():
            if is_record_line(line):
                continue
            human = bool(HUMAN_REVIEW.search(line))
            if any(seq > post.seq
                   and (not human or releases("maintainer", by, account, maintainer))
                   for seq, by, account in unmatched_releases):
                continue
            if (_strong(line) or (weak_ok and WEAK_HOLD.search(line))
                    or (talk_ok and QUEUE_TALK.search(line))):
                found.append((post, excerpt(line)))
                break
    return found


def queued(events: list[dict]) -> bool:
    """Whether the last merge-queue event in a timeline added the PR to the queue."""
    state = False
    for event in events:
        if event.get("event") == "added_to_merge_queue":
            state = True
        elif event.get("event") == "removed_from_merge_queue":
            state = False
    return state


def base_changes(events: list[dict]) -> list[datetime]:
    """When the PR's base branch was changed, automatically or by hand."""
    return [parse_time(e["created_at"]) for e in events
            if e.get("event") in ("automatic_base_change_succeeded", "base_ref_changed")
            and e.get("created_at")]


def markdown_cell(text: str) -> str:
    return text.replace("|", "\\|").replace("\n", " ")


# Author `Quality pass:` block (Q1–Q5) in a PR body or non-bot PR comment
# (see `.github/pull_request_template.md`).
QUALITY_PASS_KEYS = ("Q1", "Q2", "Q3", "Q4", "Q5")
QUALITY_PASS_STATUSES = frozenset({"changed", "checked", "declined", "n/a"})
QUALITY_PASS_HEADER = re.compile(
    r"^(?:[ \t]*#{1,6}[ \t]+(?:\*\*)?Quality pass(?::\*\*|\*\*:|:)?|"
    r"[ \t]*(?:\*\*)?Quality pass(?::\*\*|\*\*:|:))[ \t]*$",
    re.IGNORECASE,
)
QUALITY_PASS_ITEM = re.compile(
    r"^[ \t]*(?:[-*+]|\d+[.)])?[ \t]*(?:\*\*)?(Q[1-5])\b"
    r"((?:[^:(\n]|\([^)\n]*\)|:=)*?)(?::\*\*|\*\*:|:(?!=))[ \t]*(.*)$",
    re.IGNORECASE,
)
QUALITY_PASS_STATUS = re.compile(
    r"^(?:\*\*|`)?(changed|checked|declined|n/a)(?:\*\*|`)?"
    r"(?:([ \t]*(?:--|—|–|:|-|,|;|(?<!\.)\.(?!\.)[ \t]+)[ \t]*)(.*)|[ \t]+(.*)|(\.?))$",
    re.IGNORECASE,
)
QUALITY_PASS_PLACEHOLDER = re.compile(r"^[ \t]*(?:…+|\.{2,}|[-—–?*]+)?[ \t]*$")
QUALITY_PASS_HEADING_OR_RULE = re.compile(
    r"^[ \t]*(?:#{1,6}(?:[ \t]|$)|(?:[-*_][ \t]*){3,}$)"
)
QUALITY_PASS_HTML_COMMENT = re.compile(r"<!--.*?-->", re.S)
QUALITY_PASS_WORD = re.compile(r"[\w∅]+")
Q3_KEPT = re.compile(r"\bkept\b", re.IGNORECASE)
Q3_NONE_KEPT = re.compile(r"\b(?:no|none|zero|0|nothing)\s+(?:\w+\s+)?kept\b", re.IGNORECASE)
Q3_WITNESS = re.compile(
    r"\b(?:counter-?examples?|witness(?:es)?|fails?|breaks?|"
    r"false\s+(?:at|for|when|with|if|on))\b",
    re.IGNORECASE,
)


@dataclass(frozen=True)
class QualityPass:
    """The newest parsed `Quality pass:` (Q1–Q5) block from a PR body or non-bot comment."""

    source: str  # "PR body" or the comment's URL
    items: dict[str, str]
    parsed: dict[str, tuple[str, str]]
    errors: list[str]
    warnings: list[str]

    @property
    def ok(self) -> bool:
        return not self.errors


def _extract_quality_pass_blocks(body: str) -> list[dict[str, str]]:
    """Every `Quality pass:` block in `body` (outside fences and HTML comments), in order."""
    unfenced = "\n".join(line for _, line in unfenced_lines(body))
    cleaned = QUALITY_PASS_HTML_COMMENT.sub("", unfenced)
    lines = cleaned.splitlines()
    blocks: list[dict[str, str]] = []
    i = 0
    while i < len(lines):
        if not QUALITY_PASS_HEADER.match(lines[i]):
            i += 1
            continue
        items: dict[str, str] = {}
        current: str | None = None
        after_blank = False
        i += 1
        while i < len(lines):
            line = lines[i]
            if QUALITY_PASS_HEADER.match(line) or QUALITY_PASS_HEADING_OR_RULE.match(line):
                break
            if not line.strip():
                after_blank = True
                i += 1
                continue
            if match := QUALITY_PASS_ITEM.match(line):
                key = match.group(1).upper()
                items[key] = match.group(3).strip()
                current = key
                after_blank = False
                i += 1
                continue
            indented = line[:1] in (" ", "\t")
            if current is not None and (
                indented
                or (
                    not after_blank
                    and not re.match(r"^(?:[-*+]|\d+[.)])[ \t]", line)
                    and not re.match(r"^[A-Z][^:\n]{0,40}:[ \t]", line)
                )
            ):
                items[current] = f"{items[current]} {line.strip()}".strip()
                after_blank = False
                i += 1
                continue
            break
        blocks.append(items)
    return blocks


def _validate_quality_pass(source: str, items: dict[str, str]) -> QualityPass:
    parsed: dict[str, tuple[str, str]] = {}
    errors: list[str] = []
    warnings: list[str] = []
    missing = [key for key in QUALITY_PASS_KEYS if key not in items]
    if missing:
        errors.append(f"missing {', '.join(missing)} in `Quality pass:` block ({source})")
    for key in QUALITY_PASS_KEYS:
        if key not in items:
            continue
        raw = items[key].strip()
        if QUALITY_PASS_PLACEHOLDER.fullmatch(raw):
            errors.append(f"{key} is still a placeholder ({source})")
            continue
        match = QUALITY_PASS_STATUS.match(raw)
        if not match:
            errors.append(
                f"{key} must start with one of `changed`, `checked`, `declined`, or `n/a` "
                f"({source})"
            )
            continue
        status = match.group(1).lower()
        has_sep = match.group(2) is not None
        note = (match.group(3) if has_sep else (match.group(4) or "")).strip()
        if status == "n/a":
            if (has_sep or note) and QUALITY_PASS_PLACEHOLDER.fullmatch(note):
                errors.append(f"{key} has a placeholder note after `n/a` ({source})")
                continue
            parsed[key] = (status, note)
            continue
        if QUALITY_PASS_PLACEHOLDER.fullmatch(note):
            errors.append(f"{key} has an empty or placeholder note after `{status}` ({source})")
            continue
        if len(QUALITY_PASS_WORD.findall(note)) < 2:
            errors.append(
                f"{key} needs a brief note (at least two words) after `{status}` ({source})"
            )
            continue
        parsed[key] = (status, note)
        if (
            key == "Q3"
            and status not in ("declined", "n/a")
            and Q3_KEPT.search(note)
            and not Q3_NONE_KEPT.search(note)
            and not Q3_WITNESS.search(note)
        ):
            warnings.append(
                f"Q3 mentions `kept` hypotheses without a counterexample or witness ({source}); "
                "policy/taste.md asks for a concrete counterexample per kept hypothesis"
            )
    return QualityPass(source=source, items=dict(items), parsed=parsed,
                       errors=errors, warnings=warnings)


def find_quality_pass(body: str, posts: Iterable = ()) -> QualityPass | None:
    """Return the newest `Quality pass:` block across the PR `body` and non-bot PR comments.

    Accepts `Post` or `queue_pr.ReviewPost` objects in chronological order (oldest first).
    Submitted reviews and bot accounts (`*[bot]`) are ignored, as are fenced code blocks and
    HTML comments.
    """
    latest: tuple[str, dict[str, str]] | None = None
    if body:
        for block in _extract_quality_pass_blocks(body):
            latest = ("PR body", block)
    for post in posts:
        author = (getattr(post, "author", "") or "").strip()
        if author.lower().endswith("[bot]"):
            continue
        kind = (getattr(post, "kind", "") or "").lower()
        url = getattr(post, "url", "") or ""
        if kind == "review" or "#pullrequestreview-" in url:
            continue
        if kind == "body" and body:
            continue
        source = "PR body" if kind == "body" else (url or "comment")
        for block in _extract_quality_pass_blocks(getattr(post, "body", "") or ""):
            latest = (source, block)
    if latest is None:
        return None
    return _validate_quality_pass(latest[0], latest[1])


def check_quality_pass(body: str, posts: Iterable = ()) -> tuple[list[str], list[str]]:
    """Return `(errors, warnings)` for the newest `Quality pass:` (Q1–Q5) block on a PR."""
    found = find_quality_pass(body, posts)
    if found is None:
        return (
            ["missing `Quality pass:` (Q1–Q5) block in PR body or non-bot comment; "
             "see .github/pull_request_template.md"],
            [],
        )
    return found.errors, found.warnings
