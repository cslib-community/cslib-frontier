# Review, queueing and restacks

Part of [AGENTS.md](../AGENTS.md). Governs independent review, gates, queueing, restacks, and
stacked chains.

## Review cycle

Every PR requires independent, adversarial review by a non-author (same coordinator/account allowed
in a separate context; self-checks and coordinator summaries never count). One non-author suffices
unless expertise is missing. Never wait for human review or call agent review human. When one
defect class appears, scan the whole PR and list every instance in one review.

1. **[Reviewer conduct](../review/rubrics/_conduct.md)** governs all contributor interactions.
   Reviewers own the five checks on library PRs (reuse, automation, hypotheses, proof structure
   and public API) and record findings in the [review record](#review-record). Authors remain
   responsible for checking their work. The `Quality pass:` form and receipts are optional.
   Investigate substantive discrepancies in any supplied evidence.
2. **Headlines first ([Faithful headlines](statements.md#faithful-headlines)).** Read the Lean
   statement *before* prose and open every named game, scheme, and predicate. Quote the abridged
   statement; compare name, docstring, PR title, and [results inventory](../results/README.md).
   Classify cited hypotheses: **(i)** verified source assumption (crypto: checked locator in
   [assumptions.md](../manual/programs-crypto-and-probability/assumptions.md); verify supplied
   instances for parametric/vocabulary notions); **(ii)** admitted adversary/input class (unfold
   it; check reduction witnesses, length caps, machine charges,
   [pointwise resource checks](../manual/workflows/probabilistic-workflows.md#carry-the-certificate-into-a-security-proof));
   **(iii)** source-given generic-component property; **(iv)** anything else (proof step,
   constructed object, caller-supplied extractor/simulator, idealized own algorithms). Block
   vacuity, any (iv), undisclosed deviations, and stand-ins (never defer as "milestone"; fix via
   faithful proof or rule-2 step and remove/demote superseded stand-ins per rule 4). For independent
   formulations, verify scope, non-vacuity, and reuse. Inspect `check_security_premises.py` and
   `check_reduction_witnesses.py` (baselines are not clearances; clean scans are not proof).
3. **Primary-source check (for cited-result registration).** Separate from code review, a
   non-author in a separate context (same fleet/account permitted) reads cited source passages
   directly, opens named definitions, and records the 6 points of
   [The cited result is the unit of quality](statements.md#the-cited-result-is-the-unit-of-quality)
   (version, passages, accepted deviations, unchecked items, agent disclosure). It may run alongside or
   after code review.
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

Every review ends by setting its [gate](#gates); split requests are `failure`; reserve nits for
preferences.

### Severity tiers: hard blockers vs. non-blocking notes

Classify every finding before deciding. Only **Hard Blockers** (substantive policy or
library-standard defects) justify `failure`; list **Non-Blocking Notes** inline as
optional follow-ups without blocking approval.

| Tier | Examples | Action |
|---|---|---|
| **Hard Blockers** | **Soundness & faithfulness:** unfaithful headlines, class-(iv) / conclusion-assuming hypotheses, undisclosed deviations, unreplaced stand-ins ([statements.md](statements.md#faithful-headlines)).<br>**Axioms & kernel bypasses:** `sorry`, custom `axiom`, `native_decide`, library `opaque`, `TimeM` / hand-charged cost monads, or non-standard axioms.<br>**Vacuity & boundary junk:** contradictory premises, collapsed models, or broken boundary/junk values ([taste.md](taste.md#check-lean-junk-values-at-boundaries)).<br>**CI & elaboration regressions:** failing checks, `--wfail --iofail` warnings, or unjustified `maxHeartbeats`/`maxRecDepth` regressions.<br>**Duplicate APIs & missing reuse:** parallel public or private defs/theorems duplicating Mathlib/CSLib/`CslibFrontier` or unaddressed `parallel_defs.py`/`proof_copies.py` collisions.<br>**Broken imports & layering:** `Foundations/` → downstream imports, broken `checkInitImports`, proof-only hub `public import`s, or new `import all`.<br>**Unverified cited sources:** missing/inaccurate primary-source citations, unverified `assumptions.md` locators, or missing 6-point primary-source check for registration.<br>**Unchecked-surface regressions:** unexposed `public def` / `private` `@[implemented_by]` / `partial def` `._unsafe_rec` / `initialize` body regressions or breaking automation/attribute/doc regressions on `SigSnapshot` refactors.<br>**API, scope & contract violations:** unused surface, one-line restatements, shared helpers in leaves, 1-to-1 test files, missing first real property / definitions-only framing, structure/encoding/witness defects, unnecessary public hypotheses, or needed PR splits.<br>**Unjustified proof bloat & metric gaming:** added, lengthened, or non-shrinking modified proofs `>100L` without valid rationale, shifting proof lines into single-use `private` helpers / `def` / `instance`, `;`-packing, or failing the refactor/automation ROI bar. | `failure` (list all instances in one review). |
| **Non-Blocking Notes** | **PR-body prose count slips:** minor line/declaration-count discrepancies in PR prose when verified by git diff or `scripts/proof_lengths.py` / `scripts/cslib_check.py`.<br>**Benign internal naming/style taste:** `private` helper names, local binder names, or style preferences that pass linters and do not hurt public API clarity.<br>**Single harmless unused local argument:** one unused local/`private` argument compiling cleanly with zero warnings under `--wfail` and zero public-API or soundness impact.<br>**Missing `>100L` prose rationale on a shrinking proof:** omitting an author-written `>100L` rationale when an existing proof *strictly shrank* (and `proof_lengths.py --file-totals` confirms net proof lines shrank without shifting lines into single-use helpers, `def`/`instance`, or `;`-packing). | **Note inline**; do **not** block approval. |

**Do not bounce `SigSnapshot`-clean net-negative refactors over non-blocking polish.** When
`scripts/check_sig_unchanged.py` (strict mode, from trusted `main`, without
`--ignore-exposed-bodies`) verifies unchanged public declarations/exposed bodies/standard axioms
and `proof_lengths.py --file-totals` confirms net-negative proof lines **without shifting lines
into single-use helpers, `def`/`instance`, or `;`-packing**, with green CI and zero hard blockers
(including unchecked-surface regressions), post the 5-field [Review record](#review-record) approving
the PR and record any non-blocking notes inline rather than setting `failure`.

### Review record

The comment behind a library PR's `gate/review` decision must answer all five labelled lines
with declaration names:

- **Callers:** Library caller, tracked issue next step, or cited result for each new public decl
  (interface lemmas count with their def; declaring file, tests, and "reusable primitive" do not);
  verify shared helpers live in low-fan-out topic modules, not leaves.
- **Nearest results:** Closest library/CSLib/Mathlib results for each headline, hand-built object,
  and new helper (incl. `private`), checking `parallel_defs.py --theorems` + semantic search; note
  what on `main` can be replaced ("None found" names searches).
- **Strength:** Added value, boundary/junk-value checks ([taste.md](taste.md#check-lean-junk-values-at-boundaries)),
  and hypothesis/generality audit ([taste.md](taste.md#hypotheses-are-checked-one-at-a-time)).
- **Proofs:** Every added/lengthened proof `>60L` (or longest new/rewritten proof) and refactored
  proof still `>100L`: one-sentence idea + *Route*, *Facts*, *Tactics* (plus `;`-packing and
  `>60L` unnamed `example`s). Over `100L`, request changes on added, lengthened, or non-shrinking
  modified proofs unless all three are ruled out and no reusable lemma extracts; for strictly
  shrinking refactors of existing `>100L` proofs, note the remaining proof and cause inline without
  blocking solely on missing author prose rationale. Single-use `_aux` chains count with caller.
- **Removals:** Declarations, files, imports, and tests to delete/merge/move/privatize (or "none
  found"): unused helpers/imports (library & tests), `module` headers on new tests, proof-only or
  heavy-leaf `public import`s, new `import all`, data-bearing `def ... := by`, vacuous tests
  (registered `[simp]`/`fun_prop`/`grind`/Aesop/local `instance` count as used).

```text
Review of <sha> by <reviewer-id>
Scope: whole
Callers: ...
Nearest results: ...
Strength: ...
Proofs: ...
Removals: ...
```

Use `Scope: delta from <sha>` or `Scope: whole` (rollups link layer records + long-proof names).
**Do not ask for tests by default** beyond [criterion 8](../CONTRIBUTING.md#library-quality-standard)
(ask only for a named uncovered risk). State unread parts (unread statements/proofs block approval).
One PR per context.

### Fresh review after substantial change

Post-review edits adding/altering public statements/defs, replacing constructions, or
adding/replacing `>30L` proofs are *substantial* and need a **fresh whole review** against the PR's
base (`main` or verified lower head) by a previously uninvolved reviewer in a clean context (draft
record before reading prior findings). Deletions,
privatizations, renames, moves, docs, tests, and shorter proofs of unchanged statements get a delta
review (same reviewer allowed). Block only on policy/standard rules; split/rescope before a 3rd
whole review. A reviewer supplying code/statements cannot approve.

### Gates

A *gate* is a GitHub commit status on one exact commit. Its latest state is the decision, and the
comment it links to holds only the reasons. Anyone with write access may set any gate at any time.

| Gate | Needed when | Decided by |
|---|---|---|
| `gate/review` | always | an independent non-author reviewer ([Review cycle](#review-cycle)) |
| `gate/source` | the diff touches `CslibFrontierResults/Entries/` | a non-author [primary-source checker](#review-cycle), separate from the reviewer |
| `gate/scope` | the diff needs [maintainer sign-off](#maintainer-sign-off) | a maintainer, or an agent that a maintainer told to sign this PR |

From trusted `main`:

```bash
python3 scripts/gates.py status PR
python3 scripts/gates.py scan PR
python3 scripts/gates.py stamp PR SHA review success --reason "TEXT" --comment FILE
```

- **Whenever you decide, or change or withdraw a decision, set the gate:** `success` passes,
  `failure` asks the author for changes, `pending` reopens the question.
- **Claim** a review by setting `gate/review` to `pending` with the reason `reviewing by <id>`. A
  claim only warns others; take over one older than 45 minutes.
- **Read the advisory scan** (`scan`) before deciding `gate/review`.
- Before replacing another reviewer's `failure`, resolve its reason and say how in your comment.
- **Authors pause queueing** by converting the PR to a draft or adding the `hold` label.

[`scripts/gates_sync.py`](../scripts/gates_sync.py) marks the gates that the current diff needs as
pending. A need ends when the diff no longer has its cause; a gate that someone set to `failure` or
`pending` blocks until someone decides it.

#### Maintainer sign-off

Sign-off (#13224) authorizes scope only; never label it human diff review unless a human read the
diff. Agents sign only when a maintainer tells them to sign that PR. Automation asks for it when
the diff (exact paths in [`scripts/gate_rules.py`](../scripts/gate_rules.py), test files excluded)

- changes workflows, toolchain or Lake files;
- adds to a baseline or allowlist;
- adds net lines to `policy/`, `AGENTS.md`, `.agents/`, `review/rubrics/`, `CONTRIBUTING.md`,
  `SECURITY.md` or `CODE_OF_CONDUCT.md`;
- adds net lines to the scripts that enforce CI, review, queueing, axiom and soundness gates.

Reviewers set `gate/scope` to `pending` for what paths do not show:

- weakening any CI gate or check, repository permissions, or a rule in the governance files above;
- in `scripts/reduction_witnesses_baseline.json`: adding a `gap` or `via_certified_program` entry;
  reclassifying an entry to `gap`, or from `via_certified_program` or `gap` to `exempt`; changing a
  `via_certified_program` entry's `program`, `certificate`, `equality`, `equality_module`, `module`,
  `headline` or `scope`; or removing or re-tagging its `consumers`.

For a new `exempt` entry there, the reviewer verifies that it is genuinely not a computational
reduction. For any cleanup of the enforcement scripts, the reviewer confirms that it weakens
nothing.

### Approve and queue

**Every merge to `main` uses the merge queue**, never REST merge, `merge_pull_request`, or `gh pr
merge --admin` without explicit maintainer request on that PR. When the gates and checks of a PR
pass, automation adds it. `python3 scripts/gates.py enqueue PR SHA` does the same for a PR that
`./frontier tender` lists as ready, including one that left the queue or changed its base after the
review, which automation leaves to a coordinator. Ordinary human review requests do not block.

#### Declared dependencies

Standalone unfenced line in PR description: `Depends-on: #N` (comma- or newline-separated). The PR
waits until every listed PR merges into `main`. Edit out and comment if dropped. Stacked layers
still merge `main` after lower PRs land.

### Queue freeze

Keep the queue open by default, including for [pin bumps](build-and-files.md#landing-a-pin-bump).
A freeze is an exception. Record the maintainer's explicit decision for this landing and why
ordinary queue order cannot resolve the problem. A cache miss alone does not authorize a freeze.

While any open PR or issue carries the `queue-freeze` label, only PRs with that label enter the
queue. The maintainer or a coordinator carrying out that decision adds it to the landing PR and its
prerequisite fixes, and removes it to end the freeze. Review continues. Only the landing PR may use
`gates.py enqueue --jump`; keep freezes short.

### Restacks

Merge `main` only for conflicts, CI fixes, or landed lower layers; **dequeue before pushing** (UI
or GraphQL `dequeuePullRequest`) — never trust `merge=union`. For mechanical conflicts limited to
`references.bib`, `bib/*.bib`, `manual/sources.md`, `manual/sources/*.md`,
`manual/programs-crypto-and-probability/assumptions.md`, or
`scripts/reduction_witnesses_baseline.json`, run `python3 scripts/restack_mechanical.py <PR>
--approved-head <approved_sha> [--push]`.

When `scripts/check_restack.py` finds that the new head makes exactly the change that was decided,
automation copies every gate to it. Any other difference, including a conflict resolved by hand,
gets a delta review. For decisions made while the PR was based on another branch, run `python3
scripts/check_restack.py <approved_sha> <new_sha> --approved-base <lower_sha>` from trusted
`origin/main`, with that branch's head at the time, and set the gates on the new head.

### Stacked chains

Max **3 open, unlanded layers** (land or roll up before a 4th). Blocked roots (draft or 48h
unanswered requested changes) pause upper-layer reviews. Approved contiguous layers (each head
containing the layer below) may land as one rollup PR listing each PR and approved head (its
reviewer verifies the layers' gates, checks restacks without `--approved-base`, and closes included
PRs after landing).
