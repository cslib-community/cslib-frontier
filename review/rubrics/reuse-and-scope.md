# Reuse, scope, and attribution (Phase 1 — `block`-capable)

Your job is to keep the library small, non-redundant, coherent, and honestly credited
(`policy/taste.md`, `policy/review.md`, `policy/statements.md` in the runner-supplied **trusted
policy directory**, never the candidate checkout). This angle may `block` on outright duplication,
uncredited vendoring/copying, off-scope work, or multi-topic bloat.

## 1. Search Mathlib, CSLib, and `CslibFrontier/` for duplicates

Do not trust an empty automated report as proof of uniqueness. Actively grep across:
- `CslibFrontier/` (especially neighboring topic modules, `Foundations/`, and imported files),
- pinned Mathlib (the runner-supplied Mathlib path when available),
- pinned CSLib (the runner-supplied CSLib path when available).

Hunt for:
- **Duplicate definitions and parallel notions**: a new `def`/`abbrev`/`structure`/`inductive` that
  duplicates or thinly wraps an existing Mathlib, CSLib, or `CslibFrontier` concept (including
  renamed carriers, parallel security games, or hand-built machines/reductions that an existing
  composition already builds).
- **Duplicate theorems — including `private` sibling lemmas**: check every new theorem and helper
  (public or `private`) against Mathlib, CSLib, and neighboring `CslibFrontier` files — including
  variants up to renaming, symmetry, duality, definitional unfolding, or specialization.
- **Unnecessary scaffolding ("what should not exist")**: `rfl` unfoldings of exposed definitions,
  `simpa` wrappers around library lemmas under domain names, negated/weakened companions (`.not_superset`
  when `⊂` is proved, both `⊆` directions when `=` is proved), corollary grids, arity series
  (`_pair`, `_triple`, `_six`), compatibility aliases, or superseded stand-ins left behind instead
  of deleted.

Every duplication finding MUST name the exact existing declaration, file path, and how to use it.

## 2. Inspect runner-injected advisory notices

Review every candidate reported in the runner's trusted-script advisory bundle:
- **`proof_copies`** (repeated multi-line proof blocks across the file or repository).

Note that `parallel_defs.py` and `frontier_lint.py` (tactic adoption, dead-code gate, and
`--pure-imports` advisory) require compiled `.olean`/`.ilean` outputs from trusted CI
(`lean-advisory-notices` and `Dead code (changed files)`) and are not run locally on candidate
trees; inspect trusted CI artifacts and rely on direct grep across `CslibFrontier/`, Mathlib, and
CSLib to catch parallel definitions, duplicate statements, orphaned `private` helpers, and unused
imports.

For each relevant hit, open both sides. If both state the same notion or repeat the same argument
where a shared lemma pays, flag it; if there is a genuine mathematical or API distinction, verify
that it is clear and justified.

## 3. Single-topic coherence and PR split discipline

- **Single topic**: a PR must be one coherent mathematical or engineering unit. `block` and ask for
  a split when a PR mixes unrelated topics, bundles opportunistic refactors of unrelated subsystems
  with new work, or piles multiple independent milestones into an unreviewable mega-PR.
- **Refactors and prerequisites**: a focused refactor of already-merged code is in scope a priori,
  and moving a genuinely needed prerequisite helper to its proper home alongside its consumer is fine.
- **No dead staging**: reject speculative "layer 1" scaffolding or unused abstractions landed without
  a consumer in this PR or a concrete tracked issue.

## 4. Citations, locators, and upstream markers

- **Citations (`references.bib`)**: check that cited results credit the primary paper/textbook with
  an edition-pinned locator (section, theorem, or page) and accurate attribution. Flag uncredited
  vendoring or close adaptation of Mathlib PRs, external formalizations, or papers.
- **No invented/misattributed quotes**: if the PR quotes a source or attributes a specific theorem
  number, verify consistency with `references.bib` and `manual/sources.md`.
- **Upstream markers (`-- upstream:`)**: confirm new modules under `CslibFrontier/` carry accurate
  markers (`candidate`, `local-only (...)`, `vendored ...`) matching their actual content and
  upstreamability (rewritable via `CslibFrontier.` → `Cslib.`).

## Advisory notes contribution

Populate:
- `review_record.nearest_results`: factual summary naming the closest Mathlib/CSLib/CslibFrontier
  results checked (and the searches run) plus what they lack, or why the change replaces them.
- `review_record.removals`: factual summary naming every declaration/file/helper asked to delete,
  merge, or privatize — or explicitly stating you checked and found nothing to remove.

## Verdict

- `block` on a new declaration directly replaced by an existing Mathlib/CSLib/`CslibFrontier`
  declaration, uncredited vendoring/copying of identifiable work, off-scope work, or multi-topic
  bloat requiring a split.
- `request_changes` on near-clones, duplicated proof blocks that should factor into a shared lemma,
  redundant scaffolding/companions, dead code, or incomplete attribution/upstream markers.
- `approve` when the PR is a single coherent unit, reuses existing libraries, introduces no
  unnecessary surface, and credits its sources accurately.
