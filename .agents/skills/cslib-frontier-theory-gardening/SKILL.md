---
name: cslib-frontier-theory-gardening
description: >-
  Run a cslib-frontier theory-gardening and deduplication sweep. Use when asked to do
  theory gardening, deduplicate definitions or proofs, retire Mathlib/CSLib/sibling shadow
  APIs, remove assert_not_exists import-avoidance forks, generalize or collapse parallel
  definitions in place, join a multi-host refactoring coordination issue, or sustain
  continuous refactoring PRs. Do not use for PR-only review and landing sweeps (use
  cslib-frontier-coordinator) or for new feature formalization.
---

# Theory gardening in cslib-frontier

State your role (`worker` or `coordinator`) and unique host/session ID at startup. Read live
`origin/main` copies of [AGENTS.md](../../../AGENTS.md),
[policy/taste.md](../../../policy/taste.md),
[policy/workflow.md](../../../policy/workflow.md),
[policy/build-and-files.md](../../../policy/build-and-files.md), and
[policy/review.md](../../../policy/review.md) on start and on resume. Respect
[Repository isolation](../../../policy/workflow.md#repository-isolation): never edit a dirty
primary checkout or use the shared stash or pattern-based kills.

## 1. Sync coordination state and filter overlaps

Check open issues for an active refactoring coordination issue. If one is active, record:

- **Do-not-churn zones, pinned modules, and peer-host claimed lanes.** Stay strictly disjoint.
- **WIP cap and merge-queue throttle.** When the merge queue exceeds the active drain threshold
  or your open-PR cap is full, stage validated work as local committed branches and release
  1-in-1-out once queue depth and slots clear.
- **Meta-directory fence.** Never bundle unrelated or net-positive edits to
  `{scripts/, tools/, policy/, AGENTS.md, .agents/}` into library refactors (net-zero or
  net-negative pruning or lowering of stale allowlist or baseline entries required by a refactor is
  exempt;
  [policy/workflow.md](../../../policy/workflow.md#closing-the-loop-post-mortems-and-front-door-hardening)).

Check live open-PR overlap across **all pages** before investing in any candidate:

- Enumerate all open PRs without silent truncation via:
  ```bash
  gh api --paginate 'repos/{owner}/{repo}/pulls?state=open&per_page=100' --jq '.[] | {number, draft, title}'
  ```
  Never use `gh pr list --json files` (times out with HTTP 504) or fixed `--limit` caps (silently
  drops PRs when open count exceeds the cap). Then paginate
  `gh api --paginate 'repos/{owner}/{repo}/pulls/<n>/files?per_page=100'` with bounded concurrency
  (4–8 workers) and cache the resulting overlap map per wave so GitHub quota stays healthy. Never
  rely on page-1-only file lists (they silently omit files past #100 in wave PRs).
- Grep every caller across `CslibFrontier/`, `CslibFrontierTests/`, `CslibFrontierResults/`,
  `CslibFrontierKiCadTests/`, `guide/`, `manual/`, `scripts/`, and `tools/`.

## 2. Select targets and run an adversarial skeptic gate

Judge candidates by **structural category and net simplification per review effort** (not an
arbitrary file-percentage cutoff that misses clean localized shadows inside large files):
prioritize retiring Mathlib, CSLib, or sibling shadow APIs, removing import-avoidance forks under
[Replace, do not accumulate](../../../policy/taste.md#replace-do-not-accumulate), collapsing
duplicated engines or parallel definitions in place, and migrating callers while deleting old
names in the same PR. Reject side-by-side bridges, cosmetic micro-golfing, and zero-LOC hub
shuffles.

**Mandatory gate: audit every candidate from a read-only adversarial perspective before editing.**
Use a fresh-context read-only subagent when available (in single-agent clients, complete the same
read-only checklist explicitly before editing). Point the skeptic at `<base-worktree>/.lake/packages/`
after verifying that each checked-out package `HEAD` matches `origin/main`'s `lake-manifest.json`
(never a stale primary checkout or training memory), and instruct it to try to **disprove** the
refactor hypothesis:

1. **Ground-truth pinned lookup.** Cite exact verified declaration names and `file:line` locations
   in pinned Mathlib, CSLib, or sibling modules.
2. **Lean 4 `module` import visibility.** Check transitive `Real`/`Complex` exposure against the
   actual defining modules (e.g., `Mathlib.Basic.Real.Basic`, not deprecated shims). Under Lean 4's
   `module` system, private `import`s do not leak into downstream `module` tests (note: non-`module`
   `allowNonModules` tests do inherit private imports). Never preserve a shadow API solely to keep
   a local `assert_not_exists` guard.
3. **API, computability, and fidelity constraints.** Check test reliance on `decide`/`rfl`,
   `@[expose]`, `#print axioms`, and `CslibFrontierResults/` entries; verify zero headline
   weakening ([policy/statements.md](../../../policy/statements.md#faithful-headlines)).
4. **Honest verdict and net estimate.** Return `GO`, `REDUCED GO` (glue-adjusted net raw and
   proof-body LOC estimates, plus a clean PR split if the diff would hurt reviewability), or
   `KEEP SEPARATE`. Post `KEEP SEPARATE` findings on the active coordination issue so peer hosts
   skip redundant audits.

## 3. Build in isolated worktrees without duplicating `.lake`

Keep disk usage low and avoid accidental from-source Mathlib rebuilds by following the path that
matches your host:

- **Path A — with `lean-fast` (`lean-fast` or `~/go/bin/lean-fast`):**
  - Keep **one** clean `<base-worktree>` on a recent `origin/main` commit, created via
    `git worktree add --detach <base-worktree> origin/main` +
    `scripts/cache/ensure.sh --checkout <base-worktree>` (or on a dedicated untouched branch via
    `scripts/worktree.sh create`). Never switch, reset, or rebuild inside `<base-worktree>` while
    builders read from it.
  - Create each builder worktree source-only (`git worktree add --no-track -b <branch> <path> <base>`,
    no `.lake/`). **Never run bare `lake` commands inside a source-only worktree** (they
    materialize `.lake/packages/` and defeat disk isolation).
  - Iterate with:
    ```bash
    lean-fast check --skip-revdeps --shared-deps <base-worktree> --fail-on-warning --deny-sorry <files...>
    ```
    Include all modified files, direct downstream callers, and paired tests on the final pass.
- **Path B — without `lean-fast`:**
  - Create each builder worktree with `scripts/worktree.sh create <branch> <dir-name> <base>`
    (`<dir-name>` must be a bare child name under `.worktrees/` with no `/`; the script hard-links
    package sources, isolates `.lake`, and runs `scripts/cache/ensure.sh`).
  - Iterate using the Lean MCP server ([policy/build-and-files.md](../../../policy/build-and-files.md))
    and `scripts/build.sh <targets...> --wfail --iofail` (never bare `lake build`), and run
    `scripts/check.sh --quick --no-full-fallback` (or `--focused`) at checkpoints.

Brief every builder with an explicit scope fence (allowed files, forbidden files, skeptic
blueprint, and API-parity expectations). Cap concurrent builders (typically 2–3; respect
`LEAN_NUM_THREADS` and host open-file-handle limits). After a clean commit, immediately remove the
builder worktree (`git worktree remove <path>`), keeping the branch ref, and check `df -h`.

## 4. Strict local validation gate

Fix any failure and re-run the failing check plus the strict build before committing or pushing.

### Blocking checks (must exit 0)

1. **Strict build:** Zero warnings and zero `sorry` on modified files, direct downstream callers,
   and paired tests.
2. **Declaration linting:**
   - Lake-seeded worktree: `python3 -B scripts/quick_check.py --lint-only --no-full-fallback [--base <base>]`
     (exit `3` defers to hosted CI).
   - `lean-fast` source-only worktree: pipe each modified library module with a leading newline and
     `#lint` appended (`{ cat <path>; printf '\n#lint\n'; }`) into
     `lean-fast check --skip-revdeps --shared-deps <base-worktree> --stdin-file <path>` and
     confirm `0 errors`. Every `CslibFrontier/` module imports `CslibFrontier.Init`, which already
     exposes `#lint` with all default linters; only non-library files (e.g., tests/scripts) not
     importing `CslibFrontier.Init` need `import Batteries.Linter` **inserted in the header**
     (never appended at EOF, never deprecated `Batteries.Tactic.Lint`, and never run from a
     separate importing file, which checks 0 declarations).
3. **Docstring and API parity:** `#check` every identifier in `## Main ...` (required because
   `check_changed_files.py --source-only` skips `.ilean` module-doc lint 1). For API-preserving
   refactors, programmatically confirm 0 diffs in public names, universe parameters, elaborated
   types, and `#print axioms` against `<base>`.
4. **Fast source gates:**
   - `python3 -B scripts/check_hygiene.py [--check-metadata] <existing-added-or-modified-files...>`
     (never pass deleted paths; pass `--check-metadata` alongside explicit file paths if editing
     `references.bib`, `ROADMAP.md`, or `roadmap/`; run bare `python3 -B scripts/check_hygiene.py`
     with **no** paths and **no** `--check-metadata` whenever deleting a file or removing/lowering
     `maxHeartbeats` or `maxRecDepth`, because combining `--check-metadata` with no paths skips
     the whole-tree Lean scan and stale-allowlist checks)
   - `python3 -B scripts/check_changed_files.py --base <base> --source-only`
   - `python3 -B scripts/check_dead_code.py --base <base>`
   - `python3 -B scripts/check_operator_manual.py` (pass `--fix-anchors` if line shifts broke
     `manual/` `#L` links)
   - `python3 -B scripts/check_encoding_readability.py --base <base>` (if a refactor reduces
     counts, lower its baseline with `--update-baseline`) and
     `python3 -B scripts/check_projection_chains.py --base <base>` (reports reductions without
     failing; do not edit its baseline for routine reductions)
   - `python3 -B scripts/check_quality_pass.py --file <pr-body> --strict` before opening a PR
     (also inspect stdout for format/status-tag advisories, which exit `0`)
   - **Aggregates** (when `.lean` files are added, deleted, or renamed): in a Lake-seeded checkout
     run `lake exe mk_all` (exits with the updated-file count) and confirm `lake exe mk_all --check`
     exits `0`; in a `lean-fast` source-only worktree update and verify `CslibFrontier.lean`
     (`module  -- shake: keep-all --deprecated_module: ignore`, a blank line, then
     `public import ...`) and `CslibFrontierResults.lean` (plain `import ...`, no header) in
     Python via `scripts/check_restack.py` (`canonical_aggregate`) or `scripts/aggregate_order.py`
     (`import_key`), without invoking `lake exe mk_all`.
   - **Results registry** (when `CslibFrontierResults/` changes):
     `python3 -B scripts/results_registry.py --from-source`.

### Advisory audits (always exit 0 — inspect stdout)

Stage (`git add`) or commit newly added `.lean` files first so `--base` includes them:

- `python3 -B scripts/check_dead_code.py --base <base> --pure-imports` (prune unused imports)
- `python3 -B scripts/proof_lengths.py --base <base>` and, separately,
  `python3 -B scripts/proof_lengths.py --file-totals <base>` (mutually exclusive; inspect all
  notices: added/lengthened proofs > 60 lines, semicolon packing, single-use private splits, and
  long unnamed `example` proofs; record temporary `count_heartbeats in` / `-Dprofiler=true`
  evidence when elaboration cost is material)
- `python3 -B scripts/proof_copies.py --base <base>` (0 newly introduced repeated proof blocks)
- `python3 -B scripts/check_hub_impact.py --base <base>`
- In Lake-seeded checkouts: `python3 -B scripts/parallel_defs.py --base <base>` (and `--theorems`).

## 5. Tend open PRs, release staged branches, and pace multi-host loops

Tending open PRs always outranks opening new ones:

- **Review feedback and CI triage:** Address `**REQUEST_CHANGES**` immediately. On hosted CI
  failure, read the job log before editing approved code to distinguish real errors from runner
  infrastructure failures (such as OOM exit `137` during whole-library `lake lint` fallback after
  strict build succeeded); post a brief diagnostic note and leave approved patches intact while
  infra is handled.
- **Mechanical restacks:** Restack only on conflicts, required CI fixes, or landed lower stack
  layers. **Dequeue first** if the PR is in the merge queue. For generated-file conflicts, prefer
  `python3 -B scripts/restack_mechanical.py <PR> --approved-head <sha> [--approved-base <lower-head>] [--push]`.
  Verify from a trusted `origin/main` checkout with
  `python3 -B scripts/check_restack.py <approved-head> <new-head> [--approved-base <lower-head>]`
  (the non-author who queues reruns it and posts `**APPROVE** at <new-head> by <id>` with
  `Scope: restack of <approved-head>`).
- **Releasing staged branches:** When queue depth and WIP allow, restack the highest-impact
  staged branch onto `origin/main`, re-verify aggregates and strict build, and open the PR with
  `.github/pull_request_template.md` filled in (`Quality pass:` Q1–Q5, `proof_lengths.py --file-totals`,
  representative caller, validation summary, and AI disclosure).
- **Peer reviews, landing, and clean shutdown:** Reciprocate blind reviews strictly under
  [policy/review.md](../../../policy/review.md) (`CLAIM review head=<40-hex> by=<id> until=<UTC>`
  ≤ 45 min + immediate re-read, check holds/`**REQUEST_CHANGES**`/write-access, `Scope: whole` or
  `Scope: delta from <sha>` + 5-line `Review record`, and queue via trusted `origin/main`'s
  `scripts/queue_pr.py`; never self-approve or bypass the queue). In continuous runs, use
  asynchronous wakeups/timers instead of blocking shell `sleep`, post on the coordination issue
  **only on material state changes** (never unchanged polling heartbeats), and keep the session on
  as a worker or post `RELEASED by=<id> reason=<text>` on every open PR before stopping
  ([policy/workflow.md](../../../policy/workflow.md#workers)).
