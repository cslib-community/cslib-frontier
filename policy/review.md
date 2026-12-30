# Review, queueing and restacks

Part of [AGENTS.md](../AGENTS.md). Governs independent review, verdicts, holds, queueing, restacks,
and stacked chains.

## Review cycle

Every PR requires independent, adversarial review by a non-author (self-checks and coordinator
summaries never count). Never wait for human review or call agent review human. Read the
[faithfulness rubric](../review/rubrics/faithfulness.md) and the matching trusted area trap card
under `review/rubrics/traps/` from `origin/main` (optional local dry-run: `scripts/review_pr.py`;
author preflight: `scripts/pr_preflight.py`). When one defect class appears, scan the whole PR and
list every instance in one verdict.

### Risk-tiered review independence

- **Routine PRs** (small non-Crypto PRs, docs/manual/test fixes, `SigSnapshot`-clean refactors,
  and net-zero file moves/splits): one fast independent non-author reviewer suffices (including an
  allowlisted review bot or a separate-context agent on the same account), unless expertise is
  missing.
- **High-risk PRs** (new or semantically changed public security games, models, hardness
  assumptions, or headline specs under `CslibFrontier/Crypto/`, `Privacy/`, or `GameTheory/`;
  PRs adding over 2,000 library lines excluding `SigSnapshot`-clean net-negative refactors and
  net-zero moves/splits; and meta/toolchain-bump PRs): require a **cross-account** independent
  approval (ideally from a different model family; neither same-account-only nor bot-only), and do
  not let a same-account approval clear or supersede a prior cross-account `**REQUEST_CHANGES**`
  on those PRs. *(This cross-account rule is currently a reviewer/coordinator policy check and is
  not yet mechanically enforced by `scripts/queue_pr.py`.)*

1. **[Reviewer conduct](../review/rubrics/_conduct.md)** governs all contributor interactions.
   Reviewers own the five checks on library PRs (reuse, automation, hypotheses, proof structure
   and public API) and record findings in the [review record](#review-record). Authors remain
   responsible for checking their work. The `Quality pass:` form and receipts are optional.
   Investigate substantive discrepancies in any supplied evidence.
2. **Headlines first, split soundness from hygiene ([Faithful headlines](statements.md#faithful-headlines)).**
   On high-risk PRs, split the review into two passes. **Pass 1 (soundness):** read bare changed
   Lean signatures, opened definitions (games, schemes, predicates, encoders), and test witnesses
   *before* docstrings, PR body, or prior approvals; actively try to build a cheating
   implementation, trivial witness, or broken parameter schedule, and attack every non-vacuity test
   witness directly (closed, scaling, non-toy, not cryptographically broken). Check quantifier
   direction carefully: universal `∀` over a parameter makes a theorem stronger, never vacuous;
   verify whether `∃` sits on a premise or post-adversary in the goal before flagging it. **Pass 2
   (claims and hygiene):** compare against docstring, PR title, and
   [results inventory](../results/README.md), classify cited hypotheses **(i)-(iv)** below, and run
   the reuse/import/proof-length pass.
   - **(i)** verified source assumption (crypto: checked locator in
     [assumptions.md](../manual/programs-crypto-and-probability/assumptions.md); verify supplied
     instances for parametric/vocabulary notions);
   - **(ii)** admitted adversary/input class (unfold it; check reduction witnesses, length caps,
     machine charges,
     [pointwise resource checks](../manual/workflows/probabilistic-workflows.md#carry-the-certificate-into-a-security-proof));
   - **(iii)** source-given generic-component property;
   - **(iv)** anything else (proof step, constructed object, caller-supplied extractor/simulator,
     idealized own algorithms).
   Block vacuity, any (iv), undisclosed deviations, and stand-ins (never defer as "milestone"; fix
   via faithful proof or rule-2 step and remove/demote superseded stand-ins per rule 4). For
   independent formulations, verify scope, non-vacuity, and reuse. Inspect
   `check_security_premises.py` and `check_reduction_witnesses.py` (baselines are not clearances;
   clean scans are not proof). On re-review of an updated head, also check every unresolved
   prior-round `**REQUEST_CHANGES**` and newly merged `main` PRs for overlap before approving.
3. **Primary-source check (for cited-result registration).** Separate from code review, a
   non-author in a separate context (same fleet/account permitted) reads cited source passages
   directly, opens named definitions, and records the 6 points of
   [The cited result is the unit of quality](statements.md#the-cited-result-is-the-unit-of-quality)
   (version, passages, accepted deviations, unchecked items, agent disclosure). **Parallel
   bundling:** Launch a separate fresh-context primary-source checker in parallel with code review
   so cited results clear both checks in one round without a two-hop wait.
4. **Refactors & `SigSnapshot` fast-lane (#17900).** Check declaration preservation, removals,
   caller ergonomics, and [refactor ROI bar](workflow.md#refactor-roi-bar) (defer leaf splits
   adding `>+100L` without deduplication/hub reduction under elevated queue pressure).
   **`SigSnapshot` fast-lane (#17900):** When `scripts/check_sig_unchanged.py` (`SigSnapshot`, run
   from trusted `main` in strict mode on compiled `.olean`s + `exportedAxiomsExt` without
   `--ignore-exposed-bodies`; any `--allow-added-*` additions still get full review) verifies
   unchanged declarations/signatures/exposed bodies/standard axioms, skip redundant statement and
   faithfulness re-review of unchanged declarations and focus on proof/API hygiene, removals,
   elaboration cost, diff cleanliness, and unchecked surfaces (unexposed `public def` runtime
   bodies, `private` `@[implemented_by]`/`partial def` `._unsafe_rec`/`initialize` bodies,
   attributes `@[simp]`/`@[grind]`/`@[fun_prop]`/notation, binder names, docstrings/PR title/
   inventory). `CslibFrontier/` refactors still require the 5-field [Review record](#review-record)
   (citing the verified `check_sig_unchanged.py` run in `Strength:`), `proof_lengths.py
   --file-totals REF` (total proof lines shrink, not shifted into single-use helpers/`def`/
   `instance`), and ROI checks. Do not bounce `SigSnapshot`-clean net-negative refactors over
   [non-blocking notes](#severity-tiers-hard-blockers-vs-non-blocking-notes).
5. **What should not exist ([taste.md](taste.md)).** Reject unused surface, one-line restatements,
   parallel APIs, shared helpers in leaf modules, `TimeM`/hand-charged cost monads
   ([Running-time claims](statements.md#running-time-claims)), and 1-to-1 test files
   ([CslibFrontierTests](build-and-files.md#what-belongs-in-cslibfrontiertests)). Name removals or
   state none found (never drop expected math API on zero refs alone).
6. **Automation must pay for itself.** Compare added automation/tests vs removed client code (net
   growth needs a non-length benefit), confirm multi-family callers per branch, and migrate sibling
   sites in the same PR.
7. **First real property.** Name each new definition/construction's first non-trivial property (not
   `rfl`/`simpa`/toy `decide`), or require explicit definitions-only framing.
8. **Notices, docs & pin bumps.** Resolve CI notices (`parallel_defs.py --theorems`,
   `proof_copies.py`, `proof_lengths.py`, `check_hub_impact.py`, `frontier_lint.py dead-code
   --pure-imports`), check [structures](statements.md#structures-for-domain-objects-and-records),
   [encodings](statements.md#encodings-in-statements), maintained manuals/registries (frozen
   chapters skipped), and rerun [`cslib-frontier-adaptation`](build-and-files.md#upstream-changes-labelled-for-adaptation)
   on pin bumps.

**Mechanical carry-forward:** Approval carries across mechanical deltas (typos, verified restacks)
only after a coordinator verifies meaning, exports, attributes, imports, automation, and clients.
Every review ends in one verdict (`CONTRIBUTING.md#ai-assistance-and-review`); split requests are
`**REQUEST_CHANGES**`; reserve nits for preferences.

### Severity tiers: hard blockers vs. non-blocking notes

Classify every finding before choosing a verdict. Only **Hard Blockers** (substantive policy or
library-standard defects) justify `**REQUEST_CHANGES**`; list **Non-Blocking Notes** inline as
optional follow-ups without blocking approval.

| Tier | Examples | Action |
|---|---|---|
| **Hard Blockers** | **Soundness & faithfulness:** unfaithful headlines, class-(iv) / conclusion-assuming hypotheses, undisclosed deviations, unreplaced stand-ins ([statements.md](statements.md#faithful-headlines)).<br>**Axioms & kernel bypasses:** `sorry`, custom `axiom`, `native_decide`, library `opaque`, `TimeM` / hand-charged cost monads, or non-standard axioms.<br>**Vacuity & boundary junk:** contradictory premises, collapsed models, or broken boundary/junk values ([taste.md](taste.md#check-lean-junk-values-at-boundaries)).<br>**CI & elaboration regressions:** failing checks, `--wfail --iofail` warnings, or unjustified `maxHeartbeats`/`maxRecDepth` regressions.<br>**Duplicate APIs & missing reuse:** parallel public or private defs/theorems duplicating Mathlib/CSLib/`CslibFrontier` or unaddressed `parallel_defs.py`/`proof_copies.py` collisions.<br>**Broken imports & layering:** `Foundations/` → downstream imports, broken `checkInitImports`, proof-only hub `public import`s, or new `import all`.<br>**Unverified cited sources:** missing/inaccurate primary-source citations, unverified `assumptions.md` locators, or missing 6-point primary-source check for registration.<br>**Unchecked-surface regressions:** unexposed `public def` / `private` `@[implemented_by]` / `partial def` `._unsafe_rec` / `initialize` body regressions or breaking automation/attribute/doc regressions on `SigSnapshot` refactors.<br>**API, scope & contract violations:** unused surface, one-line restatements, shared helpers in leaves, 1-to-1 test files, missing first real property / definitions-only framing, structure/encoding/witness defects, unnecessary public hypotheses, or needed PR splits.<br>**Unjustified proof bloat & metric gaming:** added, lengthened, or non-shrinking modified proofs `>100L` without valid rationale, shifting proof lines into single-use `private` helpers / `def` / `instance`, `;`-packing, or failing the refactor/automation ROI bar. | `**REQUEST_CHANGES**` (list all instances in one verdict). |
| **Non-Blocking Notes** | **PR-body prose slips & stale summaries:** minor line/declaration-count slips or stale PR-body prose after follow-up commits when the code, docstrings, and live coverage claims are accurate (verified by git diff or `scripts/proof_lengths.py` / `scripts/cslib_check.py`).<br>**Inherited canonical-bridge conventions:** typeclass or bridge arguments (such as `[MeasurableSingletonClass R]`) carried directly from an existing canonical bridge on `main`.<br>**Benign internal naming/style taste:** `private` helper names, local binder names, minor doc wording tweaks, or style preferences that pass linters and do not hurt public API clarity.<br>**Single harmless unused local argument:** one unused local/`private` argument compiling cleanly with zero warnings under `--wfail` and zero public-API or soundness impact.<br>**Missing `>100L` prose rationale on a shrinking proof:** omitting an author-written `>100L` rationale when an existing proof *strictly shrank* (and `proof_lengths.py --file-totals` confirms net proof lines shrank without shifting lines into single-use helpers, `def`/`instance`, or `;`-packing). | **Note inline**; do **not** block approval. |

**Do not bounce `SigSnapshot`-clean net-negative refactors over non-blocking polish.** When
`scripts/check_sig_unchanged.py` (strict mode, from trusted `main`, without
`--ignore-exposed-bodies`) verifies unchanged public declarations/exposed bodies/standard axioms
and `proof_lengths.py --file-totals` confirms net-negative proof lines **without shifting lines
into single-use helpers, `def`/`instance`, or `;`-packing**, with green CI and zero hard blockers
(including unchecked-surface regressions), post the 5-field [Review record](#review-record) approving
the PR and record any non-blocking notes inline rather than issuing `**REQUEST_CHANGES**`.

### Review record

Keep native GitHub reviews concise and blocker-first: aim for **1,000 to 2,000 characters** on
clean approvals and **1,500 to 2,500 characters** on typical 1-2 blocker reviews (up to roughly
**3,500 characters** only on multi-blocker PRs). Put `Scope:` on **line 2** right under the
verdict line, followed by hard blockers (if any), optional non-blocking notes, and the five
labelled record lines:

- **Never repeat blockers inside the 5-field lines:** cross-reference `(see Blocker #1)` instead.
- **Never echo negative checklists:** write `None found.` when a check is clean rather than listing
  every absent defect class. Still check reuse of new `private` helpers, reporting only concrete
  duplicates or the searched area.
- **Per-field budget:** keep `Callers:`, `Nearest results:`, `Strength:`, and `Removals:` to 1-2
  short clauses (**<= ~250 characters each**), grouping related declarations by module/family.
- **Reserved labels:** never start a blocker or note bullet with `Scope:`, `Callers:`,
  `Nearest results:`, `Strength:`, `Proofs:`, or `Removals:` (first match wins in `queue_pr.py`).

Library PR approvals and whole `**REQUEST_CHANGES**` verdicts must answer all five labelled lines
with declaration names:

- **Callers:** Library caller, tracked issue next step, or cited result for each new public decl
  group (interface lemmas count with their def; declaring file, tests, and "reusable primitive" do
  not); verify shared helpers live in low-fan-out topic modules, not leaves.
- **Nearest results:** Closest library/CSLib/Mathlib results for headlines and hand-built objects
  (plus any duplicate `private` helper found), checking `parallel_defs.py --theorems` + semantic
  search; note what on `main` can be replaced ("None found" names searches).
- **Strength:** Added value, boundary/junk-value checks ([taste.md](taste.md#check-lean-junk-values-at-boundaries)),
  and hypothesis/generality audit ([taste.md](taste.md#hypotheses-are-checked-one-at-a-time)).
- **Proofs:** Name **every** added/lengthened proof `>60L` (and refactored proof still `>100L`)
  inline so `queue_pr.py` can verify coverage (single-use `_aux` chains count with caller; check
  `;`-packing and `>60L` unnamed `example`s). Give *Route / Facts / Tactics* (one compact sentence
  each) for **`>100L` or blocking proofs** (request changes over `100L` on added, lengthened, or
  non-shrinking proofs unless all three are ruled out and no reusable lemma extracts; for strictly
  shrinking refactors of existing `>100L` proofs, note the remaining cause inline without blocking
  on missing author prose rationale). For non-blocking `61-100L` proofs, write `` `name` (<N>L, ok:
  <3-5 word idea>) ``; when no proof exceeds `60L`, write one clause: ``None >60L; longest `name`
  (<N>L, clean).``
- **Removals:** Declarations, files, imports, and tests to delete/merge/move/privatize (or `None
  found.`): unused helpers/imports (library & tests), `module` headers on new tests, proof-only or
  heavy-leaf `public import`s, new `import all`, data-bearing `def ... := by`, vacuous tests
  (registered `[simp]`/`fun_prop`/`grind`/Aesop/local `instance` count as used).

```text
**APPROVE** at <sha> by <reviewer-id>
Scope: whole
Callers: ...
Nearest results: ...
Strength: ...
Proofs: ...
Removals: ...
```

```text
**REQUEST_CHANGES** at <sha> by <reviewer-id>
Scope: whole

### Hard blockers
1. **<issue>** (`<file>:<line>`): <evidence / what breaks>. **Fix:** <smallest fix>.

### Non-blocking notes (optional)
- <optional note>

Callers: ...
Nearest results: ...
Strength: ...
Proofs: ...
Removals: ...
```

Use `Scope: delta from <sha>`, `Scope: restack of <sha>`, or `Scope: whole` (rollups link layer
records + long-proof names). `scripts/queue_pr.py` enforces completeness back to a whole verdict
and long-proof names (pre-2026-12-07 / 2026-12-14 exempt). If you add an optional auxiliary
inventory inside `<details>`, place it after a blank line following `Removals:`, keep all
`>60L`/`>100L` proof names inline in `Proofs:`, and fence any quoted `HOLD`/`CLAIM`/`Supersedes:`
lines inside `<details>` (`queue_pr.py` ignores `<details>` tags when scanning unfenced control
lines). **Do not ask for tests by default** beyond
[criterion 8](../CONTRIBUTING.md#library-quality-standard) (ask only for a named uncovered risk).
**Incomplete or abstain exit:** if you observe a `>2,000L` split violation or concrete defect,
post `**REQUEST_CHANGES**`. If instead you ran out of review budget on an otherwise valid PR and
could not read every changed statement, definition, or proof, do **not** rush `**APPROVE**` or
emit a fake `**REQUEST_CHANGES**`; release your claim via
`CLAIM-RELEASED head=<40-hex sha> by=<reviewer-id> reason=incomplete: <unread scope>` and ask for
a second reviewer. One PR per context; post `CLAIM` before reading.

### Fresh review after substantial change

Post-review edits adding/altering public statements/defs, replacing constructions, or
adding/replacing `>30L` proofs are *substantial* and need a **fresh whole review** against the PR's
base (`main` or verified lower head) by a previously uninvolved reviewer in a clean context (check
live claims/holds via `gh api` first; draft record before reading prior findings). Deletions,
privatizations, renames, moves, docs, tests, and shorter proofs of unchanged statements get a delta
review (same reviewer allowed). Block only on policy/standard rules; split/rescope before a 3rd
whole review. A reviewer supplying code/statements cannot approve.

### Verdicts, claims and holds

Standalone case-sensitive lines (leading whitespace/`**` tolerated; UTC `YYYY-MM-DDTHH:MMZ`). Only **write-access accounts** and repository-installed review bots allowlisted in `scripts/queue_pr.py`
(currently `cslib-frontier-auto-reviewer[bot]`) count as independent non-author reviewers
(`queue_pr.py` ignores other non-write/bot posts; `owner=maintainer` / maintainer-login holds
release only from the maintainer's account, never by a bot). Contributors without write access who
post local pre-reviews should label them in plain prose (for example, "author-side pre-review") and
omit literal `**APPROVE**` or `**REQUEST_CHANGES**` lines (because `queue_pr.py` flags uncounted
verdicts as advisories).

| Record | Format & rules |
|---|---|
| **Verdict** | First non-empty line: `**APPROVE** at <sha> by <reviewer-id>` or `**REQUEST_CHANGES** at <sha> by <reviewer-id>` (`<sha>` >=7 hex; omit `by <id>` only on single-reviewer accounts). Re-read comments first; overriding another reviewer's `**REQUEST_CHANGES**` at that head needs unfenced `Supersedes: <reviewer-id>: <reason>` (`: ` or ` - ` separator with spaces; or `Supersedes: <reason>` if unlabelled; see risk-tiered cross-account rule above). |
| **Claim** | `CLAIM review head=<40-hex sha> by=<reviewer-id> until=<time>` (<=45m, 1 renewal; re-read and yield to earlier unexpired claim). Exclusive lease except arranged second expertise reviewer. Ended by verdict or `CLAIM-RELEASED head=<40-hex sha> by=<reviewer-id> reason=<text>` (full 40-hex SHA required; also used for incomplete/abstain exits). |
| **Hold** | `HOLD owner=<id> until=<time> reason=<text>`; release via `HOLD-RELEASED by=<id> reason=<text>`. Non-maintainer holds are capped at **one single non-renewable <=2h window (no manual or silent renewal)**. **Reviewers and bots must not use `HOLD` to impose stricter-than-policy gates (such as demanding an "outside-authoring-fleet" primary-source check)**: any separate-context non-author agent (including same-fleet/same-account) is authorized for the 6-point check. CI-only holds use `owner=ci-wait:<reviewer-id>` (or `owner=ci-wait`) `<=25m` (only `ci-wait` is currently tool-capped; any write-access non-author may release early once `ci-checks` passes and notices are recorded). Expiry ends the hold, never a policy-required gate (pending reviews, maintainer sign-off, or declared dependencies). |
| **Source check** | `SOURCE PASS` / `SOURCE FAIL` / `SOURCE OBJECTION` document primary-source check results, but `scripts/queue_pr.py` does not yet parse negative `SOURCE *` lines. Always pair a **confirmed blocking** `SOURCE FAIL` / `SOURCE OBJECTION` (or confirmed blocker on manual dequeue) with a non-expiring `**REQUEST_CHANGES** at <sha> by <id>` line; reserve `<=2h` `HOLD` strictly for *pending* checks (`owner=source-check`) or brief dequeue investigation windows. |
| **Release** | `RELEASED by=<id> reason=<text>` (PR author's account) hands PR to coordinators after `TAKEOVER by=<id>` (collaborator/member/owner, or returning author if unclaimed). Review rules unchanged. |

Never queue during active holds, unexpired other-reviewer claims, or uncleared `**REQUEST_CHANGES**`.
Coordinators sweep expired holds (`HOLD-RELEASED by=<id> reason=expired`), expired claims, unowned
`RELEASED` PRs, and non-draft heads waiting `>12h` without a verdict.

### Approve and queue

A write-access non-author approves and queues the exact head via `scripts/queue_pr.py` from trusted
`main` (approvals from review bots allowlisted in `scripts/queue_pr.py` also count as independent
non-author reviews; `--repo OWNER/NAME` from scratch; `--wait 30` only when no notices remain
unread). Authors
never queue. Approve without queueing (naming the hold) for unlanded dependencies, migrations,
pending source/notice review, maintainer holds, or required maintainer sign-off under
[Closing the loop](workflow.md#closing-the-loop-post-mortems-and-front-door-hardening). Ordinary
human review requests are not holds. **Every merge to `main` uses the merge queue**
(`scripts/queue_pr.py`)—never REST merge, `merge_pull_request`, or `gh pr merge --admin` without
explicit maintainer request on that PR.

#### Declared dependencies

Standalone unfenced line in PR description: `Depends-on: #N` (comma- or newline-separated).
`queue_pr.py` blocks until every listed PR merges into `main`. Edit out and comment if dropped.
Stacked layers still merge `main` after lower PRs land.

### Queue freeze

For cache-invalidating landings (pin bumps), a maintainer (or coordinator executing a recorded
maintainer decision) runs `python3 scripts/queue_freeze.py start <PR> --owner <id> --until <time>
--reason "<text>"`, posting `FREEZE owner=<id> until=<time> reason=<text>` (≤12h renewable,
`queue-freeze` label, write-access only). Ended by expiry, `FREEZE-RELEASED by=<id> reason=<text>`
(`queue_freeze.py release`; maintainer's `by=maintainer` ends any freeze), or holder close/merge.
Review continues (`queue_freeze.py status`). Admit prerequisite fixes via
`FREEZE-ADMIT #<N> by=<id> reason=<text>` (`queue_freeze.py admit`; multi-owner freezes need all
owners). Only holder may use `queue_pr.py --jump`; keep freezes short.

### Restacks

Merge `main` only for conflicts, CI fixes, or landed lower layers. **Never push follow-up commits
while a PR sits in the merge queue** (GitHub rejects or disrupts queued entries, and fork authors
cannot dequeue directly): ask a coordinator to dequeue first (UI or GraphQL `dequeuePullRequest`),
or open a follow-up PR. Never trust `merge=union`. For
mechanical conflicts limited to `references.bib`, `bib/*.bib`, `manual/sources.md`,
`manual/sources/*.md`, `manual/programs-crypto-and-probability/assumptions.md`, or
`scripts/reduction_witnesses_baseline.json`, run `python3 scripts/restack_mechanical.py <PR>
--approved-head <approved_sha> [--push]`. An approval posted while a PR is based on another branch
must also name that lower branch's head (`<lower_sha>`). Approval carries when CI and `python3
scripts/check_restack.py <approved_sha> <new_sha>` (from trusted `origin/main`, passing
`--approved-base <lower_sha>` for stacked approvals) pass; the queueing non-author reruns it; any
diff gets delta review.

### Stacked chains

Max **3 open, unlanded layers** (land or roll up before a 4th). Blocked roots (draft or 48h
unanswered `REQUEST_CHANGES`) pause upper-layer reviews. Approved contiguous layers (each head
containing the layer below) may land as one rollup PR listing each PR and approved head (queueing
non-author verifies approvals, no holds/later `REQUEST_CHANGES`, checks restacks without
`--approved-base`, and closes included PRs after landing).
