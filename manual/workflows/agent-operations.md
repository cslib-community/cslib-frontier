# Coordinate implementation and review

This chapter is the codebase coordination reference for participants and reviewers, whether
human or agent. It covers task ownership, isolated work, validation evidence and review handoffs.
The human directing agents should start with the separate
[Agent Operator's Manual](../AGENT_OPERATORS.md) for assignment and intervention procedures.
A short Lean proof can certify an unintended statement; a merged milestone can leave the
original objective unresolved. The [development study](../history/development.md)
supplies historical evidence separately. [cslib-frontier][complexitylib]

## Specify a bounded task and a visible endpoint

Before implementation, record the intended theorem or API, model, encoding, allowed hypotheses,
resource bound, existing source, representative client and owned files. Record the active
contributor or agent/session and branch in the issue or PR; a shared GitHub account does not
distinguish agents. Resolve an unclear contract with the task owner before extending its scope.

A task brief might request a named problem's membership in `NP` under a specified encoding, with a verifier and certificate-length bound. Say whether a reduction or completeness theorem is also required. That keeps a membership proof from silently becoming a report that completeness is done.

Choose parallel tasks with separate mutable files and build outputs. Prioritize fixes and landing existing work when review or integration is the bottleneck. Before taking over work, inspect its issue, PR and activity and notify its owner in the task record. A claim with no open PR and no activity is released 24 hours after that notice, or 6 hours when its owner is an agent session on the same GitHub account; a PR awaiting review is never released by silence, and one whose author has not answered a request for changes for 48 hours is converted to draft. A stacked chain has at most three open unlanded layers ([Stacked chains](../../policy/review.md#stacked-chains)). Follow the [role and ownership rules](../../AGENTS.md#agent-roles-and-task-ownership).

## Isolate work and build outputs

For a new branch based on the primary checkout’s current commit:

```bash
scripts/worktree.sh create feat/manual-example manual-example HEAD
```

The helper creates the worktree under `.worktrees/` and prepares caches. It resolves the shared repository’s primary root before interpreting `HEAD`; pass an explicit commit SHA to branch from another worktree’s revision. Choose a fresh task-specific branch and directory. Existing local and remote branches have different handling; read the helper's usage before takeover. Do not use reset options just to obtain a clean start.

Package sources may be hard-linked by default, while mutable build outputs are copied independently. Do not edit shared package sources. Use `--copy-cslib` or `--copy-packages` when dependencies must change. `--source-only` avoids initial `.lake` seeding when existing pins or artifacts are unsuitable. The [cache/isolation guide](../../scripts/cache/README.md#automatic-restoration) explains these modes.

Coordinate a thread budget on shared machines. `LEAN_NUM_THREADS=2 scripts/check.sh` is an example setting, not a hard process or memory limit: during the cache-restore audit, `scripts/check.sh` launches up to 8 concurrent `lean` processes unless capped by `LEAN_NUM_THREADS` or `CSLIB_FRONTIER_CACHE_AUDIT_JOBS`. On a busy host, the kernel's file-handle table can be exhausted first, so also bound the number of concurrent Lean builds; see [Diagnose "Too many open files in system"](troubleshooting.md#diagnose-too-many-open-files-in-system). Stop only tasks you started, by recorded PID or task ID. Preserve completed artifacts when rescheduling. Ordinary worktrees share a Git object database; history-repair experiments require an independent repository.

Worktrees also share one stash stack, `refs/stash`, so `git stash pop` in your worktree can apply and drop an entry that another session pushed from its own. Do not push, pop, apply or drop stash entries in a shared checkout or its worktrees. To set work aside, stage it with `git add -A`, then either commit it on your own branch (`git reset --soft HEAD~` undoes the commit later) or save `git diff --cached --binary` to a file under your scratch directory, check that the file is non-empty, and clear the work with `git reset --hard`; `git apply --index` restores it. If a pop completed and applied another session's entry, its last line names the dropped commit. Put the entry back with `git stash store -m "$(git log -1 --format=%s <commit>)" <commit>`, restore the files it changed in your worktree, and tell the entry's owner. A pop that stops on a conflict keeps the entry on the stack; restore your files and leave the entry alone.

## Separate implementation and review

Inspect existing definitions before introducing abstractions. Require the exact Lean contract and source-to-statement mapping for a claimed textbook endpoint. During implementation use focused diagnostics and clients; at handoff use the [contribution validation rules](contributing.md).

Assign review by the unanswered question. One non-authoring reviewer may cover correctness and API quality; add another for specific uncovered expertise. Give reviewers the revision, intended endpoint and validation evidence, and require inspection of definitions. Restating the author's summary is not independent source review. A reviewer first claims the head and ends by setting the [gate](../../policy/review.md#gates).

The [semantic-withdrawal cases](../history/case-studies.md) explain why hypotheses, adversary power and realizability need attention after successful Lean checking. They are historical diagnoses, not asserted defects in the reviewed snapshot. The circuit-synthesis case illustrates a concrete API review question: does simplifying construction preserve wire sharing and charge the actual gates?

For experimental dry-run and `--shadow` evaluation across four policy-grounded review angles (emitting non-verdict pilot reports only, never posting or approving), see [Run multi-angle PR review](multi-angle-review.md).

## Queue approved work and keep its approval

A cited headline needs a `register_result` entry and a linked independent source-check comment
before starting `--wait` or queueing. Reviewers locate both in the diff and discussion. An intermediate result
can land as a named step with the cited endpoint tracked as open. See the
[headline policy](../../policy/statements.md#the-cited-result-is-the-unit-of-quality).

Open a PR ready for review instead of holding reviewed work in `--draft` while `lean-checks`
finishes. CI, review and source check run side by side, and each decision is a
[gate](../../policy/review.md#gates) on the exact head. Use the scripts from a trusted checkout of
current `main`, never the PR branch's copy:

```bash
python3 /path/to/trusted-main/scripts/gates.py status <PR>
python3 /path/to/trusted-main/scripts/gates.py scan <PR>
python3 /path/to/trusted-main/scripts/gates.py stamp <PR> <sha> review success \
  --reason "<one line>" --comment review.md
```

`status` names what the PR still needs and who decides it. `scan` prints the advisory report of CI's
`lean-advisory-notices` artifact (possible duplicates, long proofs), which
[`gates.yml`](../../.github/workflows/gates.yml) attaches to the commit as the check run
`advisory-scan` once the Lean checks of a PR that changes Lean files finish. `stamp` posts the
comment and sets the gate; a `failure` also removes the PR from the merge queue.

The same workflow enqueues a PR when nothing blocks it: `ci-checks` passed and no other check
failed, every gate passed, it is based on `main` without conflicts, its
[declared dependencies](../../policy/review.md#declared-dependencies) have merged, and no
[freeze](../../policy/review.md#queue-freeze), draft state or `hold` label stops it. This needs a
private GitHub App of the organization, installed on this repository with write access to contents,
merge queues and pull requests, that trusts `gates.yml` on `main` through workload federation; the
variable `QUEUE_APP_CLIENT_ID` names it. Without it, and for a PR that left the queue or changed
its base after the review, a coordinator runs:

```bash
python3 /path/to/trusted-main/scripts/gates.py enqueue <PR> <sha>
```

### Repair bump/next daily and land weekly

The daily job checks the previous head before starting Lean CI on the new one.
On dispatches and same-repository repair PRs, [the compatibility check](../../scripts/ci/bump_preflight.py)
runs after cache restoration. It builds `NonVacuity` and `ArithmeticRelativeRank` with the
Lean repairs since the latest common ancestor of `main` and `bump/next`, including the PR.
If that comparison is unavailable or covers more than 32 additional modules, it runs the two
tests alone. A failure stops the job, so recheck the complete build after fixing it.
On success the full build reuses the outputs.
The [completion reporter](../../.github/workflows/bump-ci-result.yml) runs on completion.
If GitHub misses that event for a bot dispatch, the reporter checks again at 06:17, 07:17,
08:17 and 12:17 UTC. It skips results over a day old or already covered by a successful
scheduled check. Both paths recheck the live head and latest attempt after collecting
diagnostics. The reporter records failures in the same issue
and can close a CI-only report on success. Pin, push, merge and tag problems stay with the
daily job. Each day one tender checks the result when Lean CI finishes. The
first full `python3 scripts/tender_report.py` sweep after 11:00 UTC is a useful fallback: it names
any open "ci: bump/next needs attention" issue. Compare that issue with the live head.

```bash
gh api repos/cslib-community/cslib-frontier/branches/bump%2Fnext --jq .commit.sha
gh run list -R cslib-community/cslib-frontier -w lean_action_ci.yml --branch bump/next \
  --event workflow_dispatch --limit 5 --json headSha,status,conclusion,url
```

- Match the latest attempt to that SHA. If it is running, return on completion. If the branch
  did not advance or a run is missing, inspect `bump-next.yml` for conflicts, pin or push failures
  and pending documentation tags. If the job finished without starting Lean CI on a changed
  head, dispatch `lean_action_ci.yml` on `bump/next` after confirming no run is pending.
  A green run on the same pins as `main` needs no upgrade PR.
- For a failed build, check existing claims and PRs. Claim one unowned cause in the tracking
  issue or, if none exists yet, in a repair PR. Direct pushes need a claim in the tracking
  issue. If a missing import blocks many modules, repair it first. Search for other callers of
  the changed API and rebuild them to expose errors and warnings hidden by failed imports.
  For Lean-only edits on the failed commit, run `scripts/check.sh --focused --base <failed-sha>`
  in the repair worktree. This checks affected callers without including the pin change against
  `main`. [Exit 3](contributing.md#choose-a-local-check) means the planner could not select a
  focused check. Split independent fixes into small PRs and recheck the combined branch.
  Follow the [branch rules](../../policy/build-and-files.md#the-bumpnext-branch). Only the job
  moves pins. Maintainers and agents working under their accounts can push repairs. Other
  contributors send Lean-only PRs into `bump/next` for a maintainer to read and merge.
  If the failed run saved a [retry artifact](../../scripts/cache/README.md#the-bumpnext-bucket),
  the next dispatch can reuse it for two days when the failed commit is its first parent and
  the pins match. After a repair push, check the new SHA and dispatch any missing run as above.
- A changed Mathlib simp rule can break proofs that never name the lemma. Look for related
  failures in the latest [Mathlib tip canary](https://github.com/cslib-community/cslib-frontier/actions/workflows/mathlib-canary.yml)
  run summary, even when the workflow is green. It can report a failed build or a timeout.
  The “ci: mathlib tip canary” issue lists up to 20 modules. The summary and the
  `Failing modules` section of the log list up to 500.
  The canary tests Mathlib `master`, which can differ from the staging pin. Before editing,
  reproduce the failures together on the staging pins with
  `scripts/build.sh <targets> --wfail --iofail` in a staging worktree. On a contributor
  branch, use [the isolated preview](../../scripts/cache/README.md#preview-an-upgrade)
  with the same targets and check the revision it selected.
- Aim to land a tested upgrade each week and promptly after a Lean release once tags are ready.
  Check early in the week. If blocked, keep repairing daily, check again within 48 hours
  and retry as soon as the blocker clears. Keep the queue open during repairs.

On any day the branch is green, check whether a small CSLib update can land early.
Compare the toolchain and resolved dependencies with current `main`. Yesterday's attempt
may already include an unlanded Mathlib or Lean change. If only CSLib advanced, the
documentation pins are ready and the new build published a readable cache, prepare the
upgrade that day. Follow the same adaptation, maintainer sign-off, review and queue rules.
The [ordinary cache reader](../../scripts/cache/README.md) can reuse unchanged modules
across CSLib revisions. The Actions fallback needs identical pins. [Count Lake unpacks and rebuilds](../../scripts/cache/README.md#the-bumpnext-bucket)
in each completed job to see how much work the cache saved.

Open a same-repo PR into `main` from `bump/next`. If the next daily run could move the head
during review, use a separate branch at the same commit. While the repaired branch builds,
keep the PR in draft and run `python3 scripts/validate_bump.py <PR> <head>` locally. It reports
the commit of `main`, head and tree it checked without changing anything on GitHub.

Before marking the PR ready, check `publish-bump-cache` for the matching pins and try to read
the mapping and a referenced archive as CI would. Report a 403 to a maintainer using the
[cache runbook](../../scripts/cache/README.md#the-bumpnext-bucket). Check the restore step in
the PR and merge group. A cache miss can mean a cold build. All checks still apply.

Follow [Landing a pin bump](../../policy/build-and-files.md#landing-a-pin-bump) in ordinary
queue order, without a freeze or `--jump`. If `main` advances, keep the reviewed head stable.
CI tests the combined tree of each merge group.
If the group fails, [identify the first failing entry](#find-ready-stalled-and-finished-work)
before retrying. If new entries repeatedly prevent a landing, show the failed groups to a
maintainer. Only a maintainer can [authorize a freeze](../../policy/review.md#queue-freeze)
for that landing.

After a dependency upgrade lands, a tender can watch for the cache of the new pins:

```bash
python3 scripts/queue_status.py cache-ready <landed-main-sha> --wait 300
```

The watcher probes the configured Lake origins for the landed revision's published mapping.
If main CI coalesced that push, it also checks the five latest successful main pushes. A later
revision qualifies when its first-parent history includes the pin bump and its toolchain,
manifest and Lake configuration match. The watcher waits up to a minute between rounds. Set
`COMPLEXITYLIB_CACHE_URL` to watch a specific origin. Omit `--wait` for one probe. Exit 0 means the
mapping was readable, 1 means it was unavailable and 2 means the check could not complete.

Merge `main` into an approved PR only when it conflicts, needs a change on `main` to pass CI, or a
lower stacked PR has landed; the merge queue already tests each PR on top of the current `main`.
GitHub declines any push to the branch of a PR still in the merge queue, even when its entry is
unmergeable, so whoever restacks a queued PR first removes it with **Remove from queue** on the PR
page or the `dequeuePullRequest` command in [COMMANDS.md](../COMMANDS.md). Dequeueing merges
nothing.

For [supported conflicts](../../policy/review.md#restacks), `python3 scripts/restack_mechanical.py
<PR> --approved-head <approved head>` verifies the head, merges with the repository drivers and
checks the resulting tree without running the PR's code. It refuses any other conflict, pushes only
with `--push` (and only if the check passes and the branch has not moved), and never queues or
comments. When a hand restack shifts `#L` declaration anchors in maintained `manual/` pages,
`python3 scripts/check_operator_manual.py --fix-anchors` repoints unambiguous
`[Ns.name](File.lean#Ln)` headers before re-checking.

After any restack, `gates.yml` runs `scripts/check_restack.py`, which replays the approved change
onto the new head's `main` and compares the result with the new head. When they match, it copies the
gates to the new head; otherwise the gates are pending again and a reviewer reads the difference.
[Restacks](../../policy/review.md#restacks) covers PRs approved while stacked.

## Record evidence at the level of the claim

During ordinary edits, use MCP diagnostics or targeted
`scripts/build.sh <modules and representative clients> --wfail --iofail`. Use
`scripts/check.sh --focused` at ordinary [local checkpoints](contributing.md#choose-a-local-check).
It lists deferred targets and leaves the unchanged global axiom leaf to CI. Status 3 means
the plan is unsupported. Use targeted checks plus hosted full validation. Run full `scripts/check.sh` only when explicitly requested or hosted coverage
is unavailable, and do not duplicate successful CI covering the final revision. The local
[restored-source audit](troubleshooting.md#diagnose-warnings-that-only-ci-reports) recovers
warning/info logs and streams its count, worker mode, current source and elapsed time. It can repeat
elaboration on unchanged restored sources, so it belongs to validation rather than every edit.

| Outcome | Evidence to retain |
|---|---|
| A client compiles | Revision/diff, command or hosted job, outcome |
| The intended theorem is formalized | Definitions, statement, source mapping and model/nonvacuity review |
| An API is easier to use | Representative before/after client and validation |
| A task is complete | Original acceptance criteria and remaining broader objective |
| A change is ready to integrate | Final revision's validation and independent agent review, every [gate](../../policy/review.md#gates) passed |
| A development step took a given time | Defined endpoints, timestamps and measurement convention |

Check the [open PR limits](../../policy/workflow.md#global-backpressure) before opening a PR.
On shared accounts, count by ownership. If four workers each have 20 open PRs, their coordinator
can open 20 more directly or share those slots with other workers. A coordinator working alone
can use all 100 slots. At capacity, keep small fixes such as unused imports on a private list
and submit them directly when capacity returns.

Use issues to coordinate larger work and track remaining scope. When a fix is as easy as filing an
issue, open only the repair PR and record the fix, evidence and review there. At landing, close the
finished issue with a link to the merged PR and link the tracker for any remaining objective,
following the [dispositions in the workflow policy](../../policy/workflow.md#completion-and-scope)
for duplicates and dropped work. Keep speculative findings, polling and internal coordination out of
public records (in the coordinator's private worklist). A coordinator with authority monitors a
queued PR until it lands or receives a concrete disposition: queued work is not integrated work.

## Find ready, stalled and finished work

In a trusted checkout, start with `./frontier maintenance --author LOGIN` for your own PRs
or `./frontier issues support` for requests from other contributors. These commands need
only read access. Check `./frontier status NUMBER --thread` for comments and submitted reviews,
then read inline threads on GitHub. Before taking a repair, run `./frontier conflicts PATH ...`
against the affected paths. [Interpret incomplete scans](contributing.md#build-your-own-workflow)
before assuming work is clear.

For coordinators, `./frontier tender` from trusted current `main` runs
`python3 scripts/tender_report.py` with the same options and exit status. It lists every open PR
under who has to act next, with the reason: enqueue, review, source check, maintainer sign-off, or
waiting for CI, another PR, a freeze or the author. A PR can appear under several people at once,
because review and source check run side by side. Drafts are only counted. `--pr NUMBER` narrows the
list and `--json` prints it as data. It also names an open "ci: bump/next needs attention" issue.

**Inspect fork CI.** A fork's PR can stay under **Waiting for CI** because its workflow waits for
permission to start. A maintainer with write access should inspect the diff including any workflow
changes, and decide whether it is safe to
[run the workflows](https://docs.github.com/en/actions/how-tos/manage-workflow-runs/approve-runs-from-forks).
Review approval and permission to run CI are separate decisions.

**Cover a contributor support shift.** Volunteer for a UTC date or recurring weekday in the
[rotation thread](https://github.com/cslib-community/cslib-frontier/issues/23161). The first
available volunteer leads. Check for handoffs there before starting. The scheduled Codex
coordinator covers unclaimed days and checks for gaps. This duty grants no additional permissions.

1. Read the help requests and recent proposals alongside the report above. Group related PRs by
   contributor. Look for unanswered proposals, repeated change requests, stalled approvals and
   newly available prerequisites. Verify each lead on the live thread, including ownership.
2. Do the work you can take off the author's plate. For example, offer a small counterexample,
   a source check or a patch on a separate branch. Explain what you tested. Ask before editing
   their branch. Someone who supplies a fix hands approval to an independent reviewer.
3. Follow [reviewer conduct](../../review/rubrics/_conduct.md). Give one useful reply on the
   original thread and ask only for decisions the contributor needs to make. For a maintainer
   decision, bring the maintainer the scope, evidence and revision. Keep routine scans private.
4. Follow the work to landing or a clear next step. Hand off the link, owner, outstanding
   decision and event to check next. A dependency landing is a reason to return to its author.

Start source checks alongside ordinary review once the statement and locator stabilize. Group
access to the same edition, while keeping each result's independent comparison and record.
Recheck affected claims after changes. Supply the evidence for any needed inventory correction.
Surface the meta-directory subtotal and requested scope on the draft so the maintainer can
decide early. Scope authorization and independent review are separate decisions.

After a group failure, compare the failing logs across the queue prefix. Identify the first
entry introducing the failure and check for work already landed. For a repeatable failure,
set `gate/review` to `failure` with the head, base and evidence. Retry a transient failure after checking the live head and
discussion. A later entry may merely inherit an earlier failure.

PRs whose author released them to coordinators carry a `RELEASED by=` comment:

```bash
gh search prs --repo cslib-community/cslib-frontier --state open --match comments "RELEASED by="
```

Check the thread for a later `TAKEOVER by=` before taking one over.

Two maintenance scripts read the repository through the GitHub REST API with an authenticated
`gh`, and refuse to start when fewer than 500 calls remain on the account (`--min-remaining`). Each
prints Markdown, or JSON with `--json`, and exits 2 when GitHub could not be read. They write only
with `--apply`.

```bash
python3 scripts/stale_notices.py
python3 scripts/stale_notices.py --apply --identity '<who is posting, as the first paragraph>'
```

The dry run lists draft PRs with no author push or comment for 7 days (`--draft-days`) and issue
claims (`Owner:` or `Claimed by` lines) whose claimant has been silent for 3 days and that no open
PR references (`--claim-days`), excluding PRs with an open author-posted `RELEASED` line. On the
shared account every agent posts as one login, so another agent's comment there counts as the
author's; read a listed item before acting on it. `--apply` posts one notice per item, ending with
the marker `<!-- stale-notice:KIND -->`; an item already noticed since its last activity (or within
the last 24 hours) is skipped, so a rerun never posts twice for the same stall. The script closes
nothing and takes nothing over: the report says when 24 hours have passed since a notice with no
response, after which [Workers](../../AGENTS.md#workers), item 3, applies. The daily
[hygiene job](../../scripts/ci/stale_hygiene.py) handles change requests unanswered for 48 hours.

```bash
python3 scripts/branch_cleanup.py --delete merged --delete closed --older-than 14d
python3 scripts/branch_cleanup.py --delete merged --apply
python3 scripts/branch_cleanup.py --notice --identity '<who is posting>' --notice-issue <N>
python3 scripts/branch_cleanup.py --delete nopr --notice-issue <N> --apply
```

Every branch is the head of an open PR, the base of an open PR, the head of a merged PR, the head
of a PR closed unmerged, or no PR's head. The default branch, protected and merge-queue branches,
the head or base of any open PR, and a branch pushed to after its PR closed are never deleted.
Closed and no-PR branches are deleted only when their closing date or last commit is older than
`--older-than`. With `--apply` the script writes the plan to a JSON log in the system temporary
directory (`--log` chooses the path), lists the open PRs again, and deletes a branch only if its
ref still points at the planned commit and no open PR uses it. It prints a restore command per
deletion, which works while GitHub still has the commit: a PR's `refs/pull/` ref keeps it, but a
branch with no PR has no such ref, so keep the log (or fetch the commits) before deleting `nopr`
branches.

No-PR branches are announced first. `--notice` writes the notice as one or more Markdown files
(each under GitHub's comment size limit) listing every selected no-PR branch with its last commit
date, author and tip commit, and prints the `gh issue comment` command that posts each; it posts
nothing itself (`--notice-report` prints the Markdown table report to standard output). After the
notice has been up for `--notice-wait` (default 7d), `--delete nopr --notice-issue <N>` selects
only the branches a notice on issue N listed at their current tip and that no later comment there
names; a push changes the tip, so the branch is kept. `--delete nopr --apply` refuses to run
without `--notice-issue`.

## Interpret timing and transcript records

Commit times, provider completion durations, conversation spans, CI runtime and PR elapsed time measure different things. Concurrent sessions overlap; summed duration is not elapsed wall-clock time or human effort. The [timing chapter](../history/timings.md) retains units and denominators. Its selected runs and cases do not estimate an automation success rate or causal speedup.

For new records, retain the initial objective, task/session identities, parent-child links, source revisions, reviews, failed attempts and dispositions. Preserve emitted timestamps and define their event semantics before deriving durations. Retain appropriate excerpts and provenance. The [extraction methods](../history/methods.md) describe deduplication; [study design](../history/study-design.md) identifies evidence needed for comparisons. Desktop conversations remain absent, so this edition's historical corpus is explicitly incomplete.

[complexitylib]: ../sources.md#complexitylib

When using the hierarchy first-noise/payment and completed-preparation clients, keep
structural `Request HP.k` fixed and supply `HP.k_pos` where positivity is required.
Statistical precision indexes estimates and walk lengths independently; specializing
structure to precision does not identify a fixed recursive hierarchy. See
[FirstSignal](../../CslibFrontier/Computability/LogSpaceDerandomization/NormalizedAtomRows/FirstSignal.lean),
[FirstPayment](../../CslibFrontier/Computability/LogSpaceDerandomization/NormalizedAtomRows/FirstPayment.lean)
and [SecondSignal](../../CslibFrontier/Computability/LogSpaceDerandomization/NormalizedAtomRows/SecondSignal.lean)
for the quantitative contracts.

For genuine signed-stage review, inspect the actual normalized index and final structural
dispatch, inherited-terminal usage containment, and the single negative request in
`canonical_residual_bins_mean`. Finite cover/horizon hypotheses remain acceptance limits.
[HierarchySignedMean](../../CslibFrontier/Computability/LogSpaceDerandomization/HierarchySignedMean.lean)
separates this proved stage mean from estimated-child induction and native resource
objectives.

For estimated-child review, inspect `estimated_residual_bins_mean_error` in
[HierarchyEstimatedMean](../../CslibFrontier/Computability/LogSpaceDerandomization/HierarchyEstimatedMean.lean)
and the first-mean bridge in
[FirstMeanError](../../CslibFrontier/Computability/LogSpaceDerandomization/NormalizedAtomRows/FirstMeanError.lean).
Check true-input bounded/canonical routing agreement, the estimated-left/canonical-right
product split, literal importance/midpoint factors and once-negative error accounting.
Finite absolute propagation does not discharge recursive relative budgets or the second
signal's full-terminal-rank maximum.
