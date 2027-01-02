#!/usr/bin/env python3
"""Read and set the gates that a pull request passes before it enters the merge queue.

Usage:
    python3 scripts/gates.py status PR
    python3 scripts/gates.py scan PR
    python3 scripts/gates.py stamp PR SHA review|source|scope success|failure|pending \\
        --reason TEXT [--comment FILE]
    python3 scripts/gates.py enqueue PR SHA [--jump]

A gate is a GitHub commit status on one commit: `gate/review`, `gate/source` or `gate/scope`. Its
latest state is the decision, and any account with write access may set it. policy/review.md says
who decides each gate. `gate_rules.py` says which gates a diff needs; a gate that someone set to
`failure` or `pending` by hand also blocks.

`status` prints what the pull request still needs. `scan` prints the advisory scan report of its
head. `stamp` sets a gate, first posting FILE (`-` for standard input) as a comment that the status
links to; `failure` and `pending` take a queued pull request out of the merge queue. `enqueue` adds the pull
request to the merge queue at SHA when nothing blocks it; `--jump` puts it at the front.

Exit status: 0 when done (for `status`, when nothing blocks), 1 when something blocks, 2 on a
GitHub error.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, field
from datetime import datetime
from pathlib import Path
import re
import sys
import time
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
from gate_rules import GATES, REVIEW, SCOPE, SOURCE, ChangedFile, required_gates  # noqa: E402
import gh_records as gr  # noqa: E402
import queue_depends  # noqa: E402

DECIDES = {REVIEW: "reviewer", SOURCE: "source checker", SCOPE: "maintainer"}
CI_CHECK, ACTIONS_APP = "ci-checks", 15368
SCAN_CHECK = "advisory-scan"
HOLD_LABEL, FREEZE_LABEL = "hold", "queue-freeze"
# A pending status that automation posts because the diff needs the gate starts with this.
REQUIRED = "Required: "
DESCRIPTION_LIMIT = 140
FAILED = frozenset({"FAILURE", "TIMED_OUT", "STARTUP_FAILURE", "ACTION_REQUIRED"})
BASE_CHANGED = "the base branch changed"
STACK_ERROR = re.compile(r"part of a stack", re.IGNORECASE)

CHECKS = """statusCheckRollup { contexts(first: 100AFTER) {
    pageInfo { endCursor hasNextPage }
    nodes { ... on CheckRun { name status conclusion startedAt
      checkSuite { app { databaseId } } } } } }"""
STAMPS = "status { contexts { context state description targetUrl createdAt } }"
PULL = """
fragment pull on PullRequest {
  id number title url state isDraft baseRefName headRefOid mergeable body author { login }
  labels(first: 50) { nodes { name } }
  files(first: 100) { totalCount nodes { path additions deletions changeType } }
  mergeQueueEntry { position }
  interruptions: timelineItems(last: 1, itemTypes: [REMOVED_FROM_MERGE_QUEUE_EVENT,
      BASE_REF_CHANGED_EVENT, AUTOMATIC_BASE_CHANGE_SUCCEEDED_EVENT]) { nodes {
    ... on RemovedFromMergeQueueEvent { createdAt reason }
    ... on BaseRefChangedEvent { createdAt }
    ... on AutomaticBaseChangeSucceededEvent { createdAt } } }
  forcePushes: timelineItems(last: 5, itemTypes: [HEAD_REF_FORCE_PUSHED_EVENT]) { nodes {
    ... on HeadRefForcePushedEvent { beforeCommit { oid STAMPS } } } }
  commits(last: 20) { nodes { commit { oid STAMPS } } }
  head: commits(last: 1) { nodes { commit { oid CHECKS } } }
}""".replace("STAMPS", STAMPS).replace("CHECKS", CHECKS.replace("AFTER", ""))
MORE_CHECKS = """
query($owner: String!, $name: String!, $sha: GitObjectID!, $after: String!) {
  repository(owner: $owner, name: $name) { object(oid: $sha) { ... on Commit { CHECKS } } }
}""".replace("CHECKS", CHECKS.replace("AFTER", ", after: $after"))
FREEZES = f"""
  frozenIssues: issues(states: OPEN, labels: ["{FREEZE_LABEL}"], first: 10) {{ nodes {{ number }} }}
  frozenPulls: pullRequests(states: OPEN, labels: ["{FREEZE_LABEL}"], first: 10) {{
    nodes {{ number }} }}"""
ONE = f"""
query($owner: String!, $name: String!, $number: Int!) {{
  repository(owner: $owner, name: $name) {{ {FREEZES}
    pullRequest(number: $number) {{ ...pull }} }}
}}{PULL}"""
OPEN = f"""
query($owner: String!, $name: String!, $after: String) {{
  repository(owner: $owner, name: $name) {{ {FREEZES}
    pullRequests(states: OPEN, first: 50, after: $after,
                 orderBy: {{field: CREATED_AT, direction: ASC}}) {{
      nodes {{ ...pull }} pageInfo {{ endCursor hasNextPage }} }} }}
}}{PULL}"""
ENQUEUE = """
mutation($id: ID!, $sha: GitObjectID!) {
  enqueuePullRequest(input: {pullRequestId: $id, expectedHeadOid: $sha, jump: JUMP}) {
    mergeQueueEntry { position } }
}"""
DEQUEUE = """
mutation($id: ID!) { dequeuePullRequest(input: {id: $id}) { mergeQueueEntry { position } } }"""


@dataclass(frozen=True)
class Stamp:
    """The latest status of one gate on one commit."""
    state: str  # "success", "failure", "error" or "pending"
    description: str
    when: datetime
    url: str = ""

    @property
    def is_request(self) -> bool:
        return self.state == "pending" and self.description.startswith(REQUIRED)


class Step(NamedTuple):
    """Something that keeps a pull request out of the merge queue, and who resolves it."""
    who: str
    what: str


@dataclass
class PullRequest:
    id: str
    number: int
    title: str
    url: str
    author: str
    body: str
    state: str
    draft: bool
    base: str
    head: str
    mergeable: str
    labels: frozenset[str]
    files: list[ChangedFile]
    queue_position: int | None
    interruption: tuple[datetime, str] | None  # its last queue removal or base change
    stamps: dict[str, Stamp]
    earlier: dict[str, dict[str, Stamp]]  # the stamps of its earlier commits and heads
    checks: dict[tuple[str, int | None], str]  # by check name and app: a conclusion or "PENDING"
    required: dict[str, str] = field(init=False)

    def __post_init__(self) -> None:
        self.required = required_gates(self.files)


def _stamps(commit: dict) -> dict[str, Stamp]:
    contexts = (commit.get("status") or {}).get("contexts") or []
    return {c["context"]: Stamp(c["state"].lower(), c["description"] or "",
                                gr.parse_time(c["createdAt"]), c["targetUrl"] or "")
            for c in contexts if c["context"] in GATES}


def _check_runs(gh: gr.GitHub, commit: dict) -> list[dict]:
    """Every check run on a GraphQL commit."""
    runs: list[dict] = []
    rollup = commit["statusCheckRollup"]
    while rollup:
        runs += [run for run in rollup["contexts"]["nodes"] if run]
        page = rollup["contexts"]["pageInfo"]
        if not page["hasNextPage"]:
            return runs
        owner, name = gh.repo.split("/")
        rollup = gh.graphql(MORE_CHECKS, owner=owner, name=name, sha=commit["oid"],
                            after=page["endCursor"])["repository"]["object"]["statusCheckRollup"]
    return runs


def check_results(runs: list[dict]) -> dict[tuple[str, int | None], str]:
    """The latest result of each check, by check name and app.

    A failure stands until a rerun completes.
    """
    results: dict[tuple[str, int | None], str] = {}
    # A run without a start time is newer than any that started.
    for run in sorted(runs, key=lambda run: run["startedAt"] or "~"):
        key = (run["name"], (run["checkSuite"]["app"] or {}).get("databaseId"))
        if run["status"] == "COMPLETED":
            results[key] = run["conclusion"]
        elif results.get(key) not in FAILED:
            results[key] = "PENDING"
    return results


def failed_checks(checks: dict[tuple[str, int | None], str]) -> list[str]:
    return sorted({name for (name, _), result in checks.items() if result in FAILED})


def _files(gh: gr.GitHub, node: dict) -> list[ChangedFile]:
    listed = node["files"]
    if (listed and listed["totalCount"] <= len(listed["nodes"])
            and all(f["changeType"] != "RENAMED" for f in listed["nodes"])):
        return [ChangedFile(f["path"], f["additions"], f["deletions"]) for f in listed["nodes"]]
    found = []
    for file in gh.get_all(f"repos/{gh.repo}/pulls/{node['number']}/files?per_page=100"):
        found.append(ChangedFile(file["filename"], file["additions"], file["deletions"]))
        if old := file.get("previous_filename"):
            found.append(ChangedFile(old, 0, 0))
    return found


def _pull(gh: gr.GitHub, node: dict) -> PullRequest:
    commits = [n["commit"] for n in node["commits"]["nodes"]]
    pushed_over = [n["beforeCommit"] for n in node["forcePushes"]["nodes"] if n.get("beforeCommit")]
    stamps = {commit["oid"]: _stamps(commit) for commit in pushed_over + commits}
    head = node["headRefOid"]
    shown = [n["commit"] for n in node["head"]["nodes"] if n["commit"]["oid"] == head]
    last = next((n for n in node["interruptions"]["nodes"] if n), None)
    return PullRequest(
        id=node["id"], number=node["number"], title=node["title"], url=node["url"],
        author=(node["author"] or {}).get("login", ""), body=node["body"], state=node["state"],
        draft=node["isDraft"], base=node["baseRefName"], head=head, mergeable=node["mergeable"],
        labels=frozenset(label["name"] for label in node["labels"]["nodes"]),
        files=_files(gh, node), queue_position=(node["mergeQueueEntry"] or {}).get("position"),
        interruption=last and (gr.parse_time(last["createdAt"]),
                               f"left the merge queue ({last['reason']})" if "reason" in last
                               else BASE_CHANGED),
        stamps=stamps.pop(head, {}), earlier=stamps,
        checks=check_results(_check_runs(gh, shown[0])) if shown else {})


def _freezes(repository: dict) -> list[int]:
    return sorted(n["number"] for key in ("frozenIssues", "frozenPulls")
                  for n in repository[key]["nodes"])


def fetch(gh: gr.GitHub, number: int) -> tuple[PullRequest, list[int]]:
    """A pull request, and the open items whose label freezes the merge queue."""
    owner, name = gh.repo.split("/")
    repository = gh.graphql(ONE, owner=owner, name=name, number=number)["repository"]
    return _pull(gh, repository["pullRequest"]), _freezes(repository)


def fetch_open(gh: gr.GitHub) -> tuple[list[PullRequest], list[int]]:
    """Every open pull request, oldest first, and the items that freeze the merge queue."""
    owner, name = gh.repo.split("/")
    pulls: list[PullRequest] = []
    page: dict[str, str] = {}
    while True:
        repository = gh.graphql(OPEN, owner=owner, name=name, **page)["repository"]
        listing = repository["pullRequests"]
        pulls += [_pull(gh, node) for node in listing["nodes"]]
        if not listing["pageInfo"]["hasNextPage"]:
            return pulls, _freezes(repository)
        page = {"after": listing["pageInfo"]["endCursor"]}


def _blocking(pr: PullRequest, freezes: list[int]) -> list[Step]:
    steps = []
    if pr.state != "OPEN":
        return [Step("nobody", f"the pull request is {pr.state.lower()}")]
    if pr.draft:
        steps.append(Step("author", "draft"))
    if HOLD_LABEL in pr.labels:
        steps.append(Step("author", f"paused by the `{HOLD_LABEL}` label"))
    if pr.mergeable == "CONFLICTING":
        steps.append(Step("author", "conflicts with its base"))
    ci = pr.checks.get((CI_CHECK, ACTIONS_APP), "PENDING")
    if failed := failed_checks(pr.checks):
        steps.append(Step("author", f"failed checks: {', '.join(failed)}"))
    elif ci != "SUCCESS":
        steps.append(Step("CI", f"{CI_CHECK} is {ci.lower()}"))
    for gate in GATES:
        stamp = pr.stamps.get(gate)
        if stamp is None:
            if gate in pr.required:
                steps.append(Step(DECIDES[gate], f"{gate}: {pr.required[gate]}"))
        elif stamp.state in ("failure", "error"):
            steps.append(Step("author", f"{gate} failed: {stamp.description}"))
        elif stamp.state == "pending" and not stamp.is_request:
            age = gr.fmt_age(gr.utcnow(), stamp.when)
            steps.append(Step(DECIDES[gate], f"{gate}: {stamp.description} (set {age} ago)"))
        elif stamp.state == "pending" and gate in pr.required:
            steps.append(Step(DECIDES[gate], f"{gate}: {stamp.description}"))
    if pr.base != "main":
        steps.append(Step("a lower pull request", f"based on `{pr.base}`"))
    if freezes and FREEZE_LABEL not in pr.labels:
        held_by = ", ".join(f"#{n}" for n in freezes)
        steps.append(Step("the queue freeze", f"`{FREEZE_LABEL}` is on {held_by}"))
    return steps


def next_steps(gh: gr.GitHub, pr: PullRequest, freezes: list[int]) -> list[Step]:
    """What keeps the pull request out of the merge queue; empty when automation may add it.

    A removal from the merge queue or a base change after the review leaves the decision to a
    coordinator, who may enqueue the pull request again.
    """
    if steps := _blocking(pr, freezes):
        return steps
    if unmet := queue_depends.unmet(gh, pr.body, pr.base):
        return [Step("another pull request", reason) for reason in unmet]
    if pr.interruption and pr.interruption[0] > pr.stamps[REVIEW].when:
        return [Step("coordinator", f"{pr.interruption[1]} after the review")]
    return []


def post_status(gh: gr.GitHub, pr: PullRequest, sha: str, gate: str, state: str, description: str,
                url: str = "") -> None:
    """Set a gate on a commit, and on `pr` when that commit is its head."""
    description = gr.excerpt(description, DESCRIPTION_LIMIT)
    body = {"context": gate, "state": state, "description": description}
    if url:
        body["target_url"] = url
    gh.write("POST", f"repos/{gh.repo}/statuses/{sha}", body)
    if sha == pr.head:
        pr.stamps[gate] = Stamp(state, description, gr.utcnow(), url)


def enqueue(gh: gr.GitHub, pr: PullRequest, *, jump: bool = False, sleep=time.sleep) -> int:
    """Add the pull request to the merge queue at its head; return its position."""
    try:
        answer = gh.graphql(ENQUEUE.replace("JUMP", str(jump).lower()), id=pr.id, sha=pr.head)
        return answer["enqueuePullRequest"]["mergeQueueEntry"]["position"]
    except gr.GitHubError as error:
        # GraphQL refuses a member of a native stack. This endpoint also enqueues the lower members,
        # but one based on `main` has none; it cannot jump.
        if jump or pr.base != "main" or not STACK_ERROR.search(str(error)):
            raise
    gh.write("PUT", f"repos/{gh.repo}/pulls/{pr.number}/merge-async",
             {"sha": pr.head, "merge_action": "merge_queue"})
    for _ in range(5):
        sleep(2)
        position = fetch(gh, pr.number)[0].queue_position
        if position is not None:
            return position
    raise gr.GitHubError(f"#{pr.number} was sent to the merge queue but is not in it yet; "
                         "check its status before trying again")


def describe(pr: PullRequest, steps: list[Step]) -> str:
    if pr.queue_position is not None:
        return f"#{pr.number} at {pr.head} is in the merge queue at position {pr.queue_position}."
    if not steps:
        return f"#{pr.number} at {pr.head} is ready to enqueue."
    return "\n".join([f"#{pr.number} at {pr.head} waits for:",
                      *(f"- {step.who}: {step.what}" for step in steps)])


def run_status(gh: gr.GitHub, args: argparse.Namespace) -> int:
    pr, freezes = fetch(gh, args.pr)
    steps = next_steps(gh, pr, freezes)
    print(describe(pr, steps))
    return 1 if steps and pr.queue_position is None else 0


def run_scan(gh: gr.GitHub, args: argparse.Namespace) -> int:
    head = gh.get(f"repos/{gh.repo}/pulls/{args.pr}")["head"]["sha"]
    runs = gh.get_all(f"repos/{gh.repo}/commits/{head}/check-runs?check_name={SCAN_CHECK}",
                      "check_runs")
    if not runs:
        print(f"No scan report at {head}. It is posted after the Lean checks of a pull request "
              "that changes Lean files.")
        return 1
    print(f"Advisory scan of #{args.pr} at {head}\n\n{runs[0]['output']['text']}")
    return 0


def run_stamp(gh: gr.GitHub, args: argparse.Namespace) -> int:
    pr, freezes = fetch(gh, args.pr)
    if args.sha != pr.head and args.sha not in pr.earlier:
        print(f"{args.sha} is not a recent commit of #{pr.number}; its head is {pr.head}.")
        return 1
    gate, url = f"gate/{args.gate}", ""
    if args.comment:
        text = sys.stdin.read() if args.comment == "-" else Path(args.comment).read_text()
        url = gh.write("POST", f"repos/{gh.repo}/issues/{pr.number}/comments",
                       {"body": text})["html_url"]
    post_status(gh, pr, args.sha, gate, args.state, args.reason, url)
    print(f"Set {gate} to {args.state} at {args.sha}.")
    if args.sha != pr.head:
        print(f"The head is now {pr.head}. Automation carries the decision there when "
              "scripts/check_restack.py finds the same change; otherwise review the difference.")
        return 0
    if args.state != "success" and pr.queue_position is not None:
        gh.graphql(DEQUEUE, id=pr.id)
        pr.queue_position = None
        print("Removed it from the merge queue.")
    print(describe(pr, next_steps(gh, pr, freezes)))
    return 0


def run_enqueue(gh: gr.GitHub, args: argparse.Namespace) -> int:
    pr, freezes = fetch(gh, args.pr)
    if args.sha != pr.head:
        print(f"The head of #{pr.number} is {pr.head}, not {args.sha}.")
        return 1
    if pr.queue_position is None:
        steps = next_steps(gh, pr, freezes)
        if any(step.who != "coordinator" for step in steps):
            print(describe(pr, steps))
            return 1
        pr.queue_position = enqueue(gh, pr, jump=args.jump)
    print(describe(pr, []))
    return 0


def _sha(value: str) -> str:
    if not re.fullmatch(r"[0-9a-f]{40}", value):
        raise argparse.ArgumentTypeError("expected a full commit SHA")
    return value


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--repo", default=gr.REPO)
    commands = parser.add_subparsers(required=True, metavar="COMMAND")

    def command(name: str, run, about: str) -> argparse.ArgumentParser:
        sub = commands.add_parser(name, help=about, description=about)
        sub.set_defaults(run=run)
        sub.add_argument("pr", type=int, metavar="PR")
        return sub

    command("status", run_status, "print what the pull request still needs")
    command("scan", run_scan, "print the advisory scan report of its head")
    stamp = command("stamp", run_stamp, "set a gate on a commit")
    stamp.add_argument("sha", type=_sha, metavar="SHA")
    stamp.add_argument("gate", choices=[gate.removeprefix("gate/") for gate in GATES])
    stamp.add_argument("state", choices=["success", "failure", "pending"])
    stamp.add_argument("--reason", required=True,
                       help=f"shown with the status, up to {DESCRIPTION_LIMIT} characters")
    stamp.add_argument("--comment", metavar="FILE",
                       help="post this Markdown first and link the status to it; `-` reads stdin")
    add = command("enqueue", run_enqueue, "add it to the merge queue when nothing blocks it")
    add.add_argument("sha", type=_sha, metavar="SHA")
    add.add_argument("--jump", action="store_true", help="put it at the front of the queue")
    args = parser.parse_args(argv)
    try:
        return args.run(gr.GitHub(args.repo), args)
    except gr.GitHubError as error:
        print(f"gates: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
