# Review, queueing and restacks

This file is part of the project instructions. [AGENTS.md](../AGENTS.md) states the rules in
brief and says when to read this file; the full text here governs the details.

## Review cycle

Coordinators arrange independent review of correctness and API quality (naming, reuse, placement,
documentation and source credit). Agent review is the gate for merging: no change waits for human
review. Humans spot-check merged code, including when it is upstreamed to CSLib, and agent review
is never presented as human review. One non-authoring reviewer may cover both questions; add a
reviewer for a specific uncovered question or needed expertise, not to reach an approval count.

A non-authoring agent may review work from the same coordinator or account. It inspects the source
and evidence in a separate context and reaches its own verdict; an implementation agent's
self-check or a coordinator's summary is not independent review, and nobody who took part in the
implementation or its design can supply it.

Read the actual definitions, statements and proof arguments, and inspect representative clients.
Review adversarially: assume the author (which may share your model family) shares your blind
spots, never defer to fluent docstrings or PR prose over the Lean text, and once you find one
instance of a defect (a redundant hypothesis, a `def ... := by`, a missed shared helper), scan the
whole PR and list every instance in one verdict. Lean acceptance under audited axioms does not
establish that a definition matches its intended mathematics; state the material limits of the
review.

**Check every new or changed headline first**
([Faithful headlines](statements.md#faithful-headlines)). Read the Lean statement without its
docstring and say what it proves; open the games, schemes and predicates it names, since a clean
list of hypotheses can sit on a game that samples ideally or a scheme that is a stand-in. Then
quote the statement (abridged) and compare the name, docstring, PR title and any inventory entry
with it. For a theorem that claims a cited result, classify each hypothesis:

- (i) an assumption the cited source names, stated relative to the problem, sampler or component
  it concerns. In cryptography it is listed in the
  [assumptions inventory](../manual/programs-crypto-and-probability/assumptions.md) with a checked
  locator; when its row says "locator not verified" or "status pending", check the source first.
  For a parametric assumption or vocabulary notion, the instance supplied must be the source's
  ([Security theorems](statements.md#security-theorems));
- (ii) membership of the adversary or input in the admitted class. Unfold the class first: check
  whether it contains a witness for a constructed reduction, whether length caps cover the actual
  game inputs, and what the machine witness charges;
- (iii) a property of a generic component that the source takes as given;
- (iv) anything else: a step of the cited proof, a property of an object the proof builds, a
  caller-supplied object whose existence or efficiency is what the result proves, or unassumed
  idealized behaviour of the construction's own algorithms.

Any vacuous hypothesis blocks approval. When a statement is presented as the cited endpoint, or
advertises a headline property that its premises assume rather than establish, any (iv)
hypothesis, undisclosed deviation, overclaiming name or title, or weaker stand-in blocks approval.
It is never a nit or a follow-up, and "document it as a milestone" is not a fix: prove the faithful
statement, or rename the statement as a step under rule 2. Check that the change removes or demotes
any stand-in it supersedes (rule 4). An unresolved gap the docstring admits is still a finding: it
is tracked by an issue or baseline entry and shows in the name
([taste.md](taste.md#a-stated-limitation-is-tracked)). A source's own hypothesis or a deliberate
model boundary is not a gap. For original mathematics and internal infrastructure, check instead
that the name, docstring and title match the actual hypotheses and scope, that it is non-vacuous
and reusable, and that it does not imply a cited endpoint was proved.

In `Cslib.Crypto`, read what `scripts/check_security_premises.py` and
`scripts/check_reduction_witnesses.py` report for the changed modules: each item is a prompt to open
a statement, a baseline entry does not clear one, and a clean report is not evidence. Use the
[concrete resource checks](../manual/workflows/probabilistic-workflows.md#carry-the-certificate-into-a-security-proof)
for pointwise time bounds. In numerical examples, identify which premises the test instantiates and
which it still assumes.

A headline enters the [results inventory](../results/README.md) only after the separate source
check that [The cited result is the unit of quality](statements.md#the-cited-result-is-the-unit-of-quality)
describes.

**Check statements against the contracts:**
[Structures for domain objects and records](statements.md#structures-for-domain-objects-and-records),
[Encodings in statements](statements.md#encodings-in-statements) and
[Complexity claims](statements.md#complexity-claims). A complexity claim anywhere in the change
(name, docstring, title, description) without a checked theorem in an admissible model is a
blocking finding.

**Name the first real property** of each new definition, construction or transcribed algorithm
([taste.md](taste.md#prove-the-first-real-property-with-the-definition)) and whether this PR
proves it. If not, request it, or have the title, body and module documentation say the change
provides definitions only.

**Automation must pay for itself.** When a change to a tactic, `simp` set, `fun_prop` rule or other
automation is justified by the client code it removes:

- **Count both sides.** Compare what it adds to the automation, its tests and supporting lemmas
  with what it removes from clients, and have the PR description state the split. Net growth is a
  finding unless the PR names another benefit: a class of goals that no longer needs manual
  plumbing, robustness against unfolding, or a measured speedup.
- **Name each branch's callers.** A branch that recognises one definition's shape, one constant or
  one module's hypotheses, and serves only that family of callers, belongs in a lemma those
  callers apply. Ask for the lemma, or for callers outside the family.
- **Finish the migration.** Sibling sites of the pattern are migrated in the same change; a
  migration that neither shortens nor clarifies a proof is left out.

**Read new and changed proofs against their file and nearby modules**, not only the diff: a new copy
of an argument the library already makes is a finding when the
[library quality standard](../CONTRIBUTING.md#library-quality-standard) says a shared lemma pays.
Review private helpers as well as public declarations
([Improving library ergonomics](workflow.md#improving-library-ergonomics)). For a refactor, check
that public signatures are preserved, affected clients build and a client uses the intended API;
for a long-proof refactor, check the author's report
([Targeting long proofs](workflow.md#targeting-long-proofs)) against `python3 -B
scripts/proof_lengths.py --file-totals REF` and the diff: lines must shrink rather than move into
single-use helpers or `def` and `instance` bodies, and elaboration cost must not regress.

**Check the writing** where a change explains itself: the docstring's mapping to the source and the
PR description. When a change alters a procedure, role or registry-backed fact, check the page or
registry it updates ([Maintaining the manuals](../CONTRIBUTING.md#maintaining-the-manuals)); the
manual's frozen reference chapters are not reviewed. For a PR that moves the cslib pin, rerun the
[labelled-PR query](build-and-files.md#upstream-changes-labelled-for-adaptation) and check the
description against it.

Request changes for concrete, avoidable complexity or duplication; mark optional preferences as
nits. Use inline comments for local findings with a concrete change or question, and group related
points. Authors may disagree: discuss the technical reason and settle the point.

A coordinator authorized to edit the branch may fix conflicts and findings directly: check the
head and ownership first, add commits on top or announce a necessary rebase, preserve author
credit, and record the delta and validation.

An approval carries across a *mechanical* delta when the coordinator verifies that it preserves
meaning, exports, attributes, imports and automation, checks affected clients and records that
decision; [Restacks](#restacks) gives a mechanical check for merging `main`. A proof repair,
privatization, changed test coverage or a conflict resolution that changes the PR's own lines is
not automatically mechanical. Changed reasoning, API, source or security claims, and uncertain
cases, need non-author review of the delta, or a
[fresh whole review](#fresh-review-after-substantial-change) when substantial. Before merging,
confirm that the current head is covered and required validation passes.

Every review ends in a verdict for the head it read, written as below: a short approval with the
[review record](#review-record), or a clear request for changes (a request to split is one).
Record the reviewed revision, findings and resolutions once in the PR
([CONTRIBUTING.md](../CONTRIBUTING.md#ai-assistance-and-review)). Say what was not read; while a new
statement or proof is unread, the verdict is not an approval. Read one PR per review context, and
post the claim before reading.

### Review record

Approvals missed duplicates, hand-built constructions, callerless API and overclaims when these
questions went unanswered or a clean scan stood in for an answer. An approval of library changes
therefore records, for the whole PR and in a few lines each, with declaration names:

1. **Callers.** Each new public declaration's library caller, the issue naming its next use, or the
   cited result it states; related declarations and interface lemmas may be grouped with their
   definition. Otherwise ask for it to be removed, made private or landed with its first user. The
   declaring file, its tests and "reusable primitive" are not callers. Check placement too
   ([Placement and reuse](workflow.md#placement-and-reuse)): a general helper about a shared
   abstraction (`PMF`, `Game`, `List`, `WordRAM.Realization`) belongs in its low-fan-out topic
   module with sibling callers migrated, never in an application leaf module.
2. **Nearest results.** For each headline, each hand-built object (machine, program, circuit,
   reduction, invariant) and each new helper lemma, `private` ones included, the closest results in
   the library, CSLib and Mathlib and what they lack. Read the **Parallel-definition**,
   **Duplicate-statement** and **Repeated-proof-block** notices in CI for the reviewed head (locally:
   `python3 -B scripts/parallel_defs.py --base REF`, with and without `--theorems`, and
   `scripts/proof_copies.py --base REF`; `--limit N` expands truncated reports), and search by
   meaning: the conclusion's predicate and object, weaker, stronger and differently encoded forms,
   and private lemmas. Resolve each relevant candidate by reuse or generalization, or name the
   mathematical or API difference that justifies keeping both. For a hand-built object, name the
   closest composition of existing results and the step where it fails; if none fails, request the
   composition. Ask what on `main` the PR can now replace. "None found" names the searches; an empty
   report or a skipped scan is not a search.
3. **Strength.** What the statement adds over those results and who needs the difference. Try to
   meet or break it cheaply: a degenerate witness, an input-ignoring program, boundary junk
   ([taste.md](taste.md#check-lean-junk-values-at-boundaries)); check each hypothesis and the
   generality ([taste.md](taste.md#hypotheses-are-checked-one-at-a-time)). Disclosing a gap does not
   close it.
4. **Proofs.** Name each proof over 60 lines that the PR adds or lengthens (the **Long-proof** CI
   notice, or `python3 -B scripts/proof_lengths.py --base REF`), or the longest new or rewritten
   proof if none is listed, and every refactored proof still over 100 lines. For each, give its idea
   in one sentence and what you looked for to shorten it:
   - *Route:* another argument, representation, invariant or statement; parallel cases merged; a
     higher layer ([causes](workflow.md#targeting-long-proofs)).
   - *Facts:* steps the library, CSLib, Mathlib or another proof already has. Name the searches.
   - *Tactics:* the same steps in fewer lines: one `simp`, `grind`, `omega` or `fun_prop` call for
     a run of `have`, `rw`, `exact` and `simp only`; the library's
     [own tactics](../manual/design-and-assurance/automation.md#find-the-tactic-for-a-goal); `<;>`
     or `all_goals` for cases closed alike; `rintro` and `obtain` patterns; inlining a `have` used
     once.

   A shorter proof is a finding when it elaborates, keeps the main steps visible and is no slower or
   more brittle; joining lines with `;` does not shorten a proof, and single-use helpers with no
   meaning of their own count as part of the proof. Over 100 lines, request changes unless the
   answer says why none of the three helps and why no step is a lemma worth stating, or, for a
   shrinking refactor, confirms that the diagnosed cause was fixed and the PR names the remaining
   cause or API gap.
5. **Removals.** The declarations, files, imports and tests asked to be deleted, merged, moved or
   made private, or that none were found. Remove `private` helpers and imports the change adds or
   leaves unused (registered `simp`, `fun_prop`, `grind` or Aesop lemmas and local instances count
   as used), without pulling unrelated pre-existing helpers into the gate. Flag new `import all` and
   data-bearing `def ... := by` blocks that should be terms. Ask to delete a test that no rule
   requires and that would still pass if its declaration were removed or wrong, that only restates
   a statement, or that repeats what a client or another test exercises. Do not use a zero
   reference count alone to remove expected mathematical API.

The verdict gives its scope and each answer on labelled lines, which may continue below the label:

```text
**APPROVE** at <sha> by <reviewer-id>
Scope: whole
Callers: ...
Nearest results: ...
Strength: ...
Proofs: ...
Removals: ...
```

A whole review that requests changes carries the same lines. A later verdict at a new head says
`Scope: delta from <sha>` or, after a check that [a restack](#restacks) preserves the change,
`Scope: restack of <sha>`, naming a head with such a verdict; a restack names an approved head. A
rollup's verdict is `Scope: whole`, and its answers may link the layers' records, with the names of
the long proofs. For PRs that change library modules, `scripts/queue_pr.py` refuses a head whose
approval does not lead back to a whole verdict with every answer, or whose *Proofs* answers on the
way do not name every listed proof; verdicts posted before 2026-12-07, and for the names before
2026-12-14, are exempt. The script reads labels and names, not the quality of the answers; a short
name counts when it fits only one listed proof.

**Check the author's `Quality pass:` (Q1–Q5)** on library PRs opened after that block landed in
[`.github/pull_request_template.md`](../.github/pull_request_template.md): the newest block by the
author must be complete, current at the head and consistent with the diff. A missing, stale,
placeholder or contradicted claim is a finding.

**Do not ask for tests by default.** Tests that
[criterion 8](../CONTRIBUTING.md#library-quality-standard) requires stay required. Otherwise the
proof checks the statement and a library caller is the best client: request one test only for a
named risk that neither covers (what a definition means at a boundary, what an executable program,
tactic or instance does, or whether clients can use an API no library module uses yet). None is
needed for a refactor, a migrated client, a removed declaration or a certificate that a machine or
bound exists, and the absence of an unrequired test does not block approval.

### Fresh review after substantial change

A change made after a review began is *substantial* when it adds, strengthens, weakens or
otherwise changes a public statement or definition, replaces a construction, or adds or replaces a
proof of more than 30 lines. The next review covers the PR's whole contribution against its actual
base (`main`, or for a stacked layer the verified lower head), by a reviewer who took no part in
earlier rounds or the change, in a context that has not seen them. That reviewer checks the live
head, ownership, claims and holds without reading earlier findings, for example with
`gh api --paginate repos/OWNER/NAME/issues/N/comments --jq '.[].body | split("\n")[] |
select(test("CLAIM|HOLD|RELEASED|TAKEOVER"))'` and the same for `pulls/N/reviews`, drafts the
record, and only then checks that each earlier finding is resolved or no longer applies.

Deletions, privatizations, renames, moves, documentation, tests and shorter proofs of unchanged
statements get a delta review, possibly by the same reviewer, which asks the record's questions of
the new lines. A delta review completes an earlier review and cannot replace one: parts left unread
are read before approval.

To keep rounds finite, a fresh reviewer blocks only on what the policy files or the library quality
standard require, and reports everything in one verdict, marking preferences the author may
decline. If a third whole review would be needed, the coordinator splits or rescopes the PR. A
reviewer says what is wrong and what must hold, and may name an existing result; a reviewer who
supplies the construction, statement or proof has taken part in its design and does not approve it.

### Verdicts, claims and holds

Agents sharing a GitHub account cannot rely on GitHub's review states, so verdicts, claims, holds
and releases are lines in a PR comment or review body. Each line stands alone; matching is
case-sensitive, and leading whitespace and a leading `**` are tolerated. Times are UTC,
`YYYY-MM-DDTHH:MMZ`.

These lines count only when posted from an account with write access to the repository. An id in a
line (` by <id>`, `by=<id>`, `owner=<id>`) is a label anyone can type: check which account posted a
line before relying on it. `scripts/queue_pr.py` looks up each account's permission, prints the
lines it ignored, and refuses while the only `**APPROVE**` at the head is one of them. Among
accounts with write access an id is still only a label, with one exception: a hold with
`owner=maintainer`, or the maintainer's login, is released only from the maintainer's own account.

- **Verdict.** The first non-empty line begins `**APPROVE** at <sha> by <reviewer-id>` or
  `**REQUEST_CHANGES** at <sha> by <reviewer-id>`, naming the head reviewed (full SHA or at least 7
  hex digits). ` by <reviewer-id>` may be omitted only when the posting account is used by that
  reviewer alone; tools read it when present to end claims and match overrides. A reviewer who
  comments without a verdict still owes one. Right before posting `**APPROVE**`, re-read the
  thread: if another reviewer posted `**REQUEST_CHANGES**` at that head, wait for them, or include
  an unfenced `Supersedes: <reviewer-id> — <reason>` line (`-` and `:` also accepted;
  `Supersedes: <reason>` when the earlier verdict had no id) saying why it does not block.
- **Review claim.** Before starting, check for another reviewer's unexpired claim, then post
  `CLAIM review head=<40-hex sha> by=<reviewer-id> until=<time>`, at most 45 minutes ahead, and
  re-read: step back if an earlier unexpired claim exists. While unexpired, nobody else reviews
  that head, except a second reviewer arranged for a named uncovered question. The same reviewer
  may renew it once; the verdict ends it. A reviewer who stops before a verdict posts
  `CLAIM-RELEASED head=<40-hex sha> by=<reviewer-id> reason=<text>`.
- **Hold.** `HOLD owner=<id> until=<time> reason=<text>`, where `owner` can release it and
  `maintainer` means the repository's human maintainer. The owner releases it with
  `HOLD-RELEASED by=<id> reason=<text>`, and it lapses at `until`, which the owner may extend with a
  fresh line. Every hold, including one an approval names, uses this format; free-text holds from
  before it bind until a coordinator converts them. Expiry ends a hold, not the review it waits for.
- **Release.** `RELEASED by=<id> reason=<text>`, from the PR author's account, hands the PR to the
  coordinators: the author will not push or answer review. Any coordinator may then fix, restack,
  rescope, split, close or land it, recording `TAKEOVER by=<id>`. Tools recognize `TAKEOVER` from a
  repository collaborator, member or owner, or from the returning author while no one else has
  taken over. The releasing author still cannot approve, and whoever pushes substantive changes
  needs a different reviewer for them.

Do not queue while a hold is in force, another reviewer's claim on the head is unexpired, checks
have failed, or a `**REQUEST_CHANGES**` at the head is uncleared by a later `**APPROVE**` from its
reviewer or a `Supersedes:` line. Check the thread yourself; `scripts/queue_pr.py` refusing is a
backstop, not the check.

Coordinators sweep these records while tending
([Backpressure and tending](workflow.md#backpressure-and-tending)): post
`HOLD-RELEASED by=<id> reason=expired` on an expired hold after checking its condition or notifying
its owner; treat an expired claim without a verdict as free; take over or arrange an owner for a
released PR without `TAKEOVER`; and arrange a reviewer for a non-draft head 12 hours without a
verdict.

### Approve and queue

Approving a PR's exact current head and queueing it are one step. A non-authoring reviewer with
write access who approves runs `scripts/queue_pr.py` by its path from a trusted checkout of current
`main` (or an isolated copy of a pinned current-main revision; from private scratch pass
`--repo OWNER/NAME`), never the PR branch's copy
([queue command](../manual/workflows/agent-operations.md#queue-approved-work-and-keep-its-approval)).
Do not refresh the approved branch just to obtain the tool. The helper queues exactly the approved
head once its required check passes; `--wait 30` waits up to 30 minutes for a running check. It
refuses another head, a draft, a PR not based on `main`, a conflicting PR and failed checks.
Authors do not queue their own PRs; when the reviewer cannot queue, any other non-author with write
access may, and coordinators sweep for approved heads still waiting.

Approve without queueing, and say why, when the approval names a hold: an unlanded lower PR, a
migration, an upstream dependency, or pending source or advisory-notice review. A request for human
review is not a hold; a maintainer's hold is. Resolve a review hold (inspect the material, record
the resolution) before queueing; a passing check does not release it, and do not start a waiting
helper while running CI will still produce notices that need review. Updating `main` does not
upgrade a running helper: its owner stops an old waiter before replacing it.

**Every merge to `main` goes through the merge queue.** Never call a direct merge endpoint (the REST
merge API, a connector's `merge_pull_request` tool, `gh pr merge --admin`): with admin rights it
lands a combination the queue never built and restarts every queued build. The only exception is a
human maintainer's explicit request for that PR, recorded in the PR.

### Restacks

Merge `main` into a PR only when it conflicts with `main`, needs a change on `main` to pass CI, or a
lower stacked PR has landed: the queue tests every PR on top of current `main`, so refreshing an
approved PR only replaces the approved head. Afterwards regenerate the import aggregates with
`lake exe mk_all` (or let the opt-in
[`leanagg` driver](../CONTRIBUTING.md#proposing-and-contributing-work) merge them, then run
`lake exe mk_all --check`); never trust a `merge=union` result.

GitHub declines pushes to a PR in the merge queue. Whoever restacks a queued PR first removes it
(**Remove from queue**, or the mutation below); dequeueing merges nothing, so the author may do it,
and only a non-author queues the new head.

```bash
gh api graphql -f id="$(gh pr view <PR> --json id --jq .id)" -f query='
  mutation($id: ID!) { dequeuePullRequest(input: {id: $id}) { mergeQueueEntry { state } } }'
```

A restack keeps its approval when `python3 scripts/check_restack.py <approved head> <new head>`,
run after `git fetch origin` from a checkout of current `origin/main` (never the PR branch), passes
and CI passes at the new head. The script passes only when the new head's tree is exactly the
approved change replayed onto the new base, apart from import aggregates that must match
`lake exe mk_all` and entry-wise merges of `references.bib` and `manual/sources.md`; its docstring
gives the details. When the approved head was based on another branch, pass
`--approved-base <that branch's head>` so that the lower branch's unreviewed changes do not carry
the approval. Anyone may post the result line; the non-author who queues reruns the command. When
it reports differences, review them as a delta under the carry-forward rule above.

When the only conflicts with `main` are in the aggregates, `references.bib` or `manual/sources.md`,
`python3 scripts/restack_mechanical.py <PR> --approved-head <approved head>` does the whole restack
without running the PR's code, checking before and after; it is a dry run unless given `--push`,
never queues and never comments. Post its result line and queue the new head once CI passes.

### Stacked chains

A stacked chain has at most three open, unlanded layers: no fourth until the lowest lands. A chain
already over the cap gets no new layer until it is within it.

A layer cannot land while its root cannot (the root is a draft, or its author has not answered a
request for changes for 48 hours). Reviewers then review only the root's fix, and no sweep assigns
reviewers to the layers above.

Approved contiguous layers may land together as a rollup. When the root and the layers directly
above it are each approved at their current heads, each containing the head below, retarget the
topmost to `main` or open a new PR at its head, listing every included PR with its approved head.
Each layer's approval covers its delta, so the rollup needs no new review; the non-author who
queues it checks the list against the approvals and checks that no included PR is held or has a
later request for changes. Check a restack of the rollup with `check_restack.py` without
`--approved-base`. Once it lands, close the included PRs with a link to it.
