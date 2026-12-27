---
name: cslib-frontier-author
description: Author, slice, preflight, and locally cold-check a cslib-frontier pull request before submitting it for independent review.
---

# Author a cslib-frontier pull request

State that you are acting as a **worker** (author). At startup and on resume, read `AGENTS.md`,
relevant `policy/*.md` files, and the matching subtree `AGENTS.md` from current `origin/main`.
Check live ownership and open PRs before editing; stop cleanly if a target is blocked, already
owned, or an essentially long proof.

## 1. Scope, slice, and check existing work first

- **Search before adding:** search `CslibFrontier/`, `.lake/packages/cslib/Cslib`, and
  `.lake/packages/mathlib/Mathlib` (plus `python3 -B scripts/parallel_defs.py --theorems`) and
  reuse canonical spines in `manual/canonical-spines.md`.
- **Size and pace PRs:** follow
  [policy/workflow.md](../../../policy/workflow.md#pr-sizing-and-batch-pacing) (`<= 2,000L` per new
  file, ~300-600L target per PR, split past 2,000 added library lines by default, pilot 3-5 PRs
  when introducing a new model/encoding).
- **Avoid shared-file merge-queue churn:** cap concurrent open PRs editing the same shared test
  file, and route new source entries into flat `manual/sources/*.md` shards (`sources_format.py
  --write`, `check_bib_sources.py --check`).
- **Fixed-width cryptography:** follow
  [policy/statements.md](../../../policy/statements.md#security-theorems) (never attach asymptotic
  `IsPPTOn`/`IsOraclePPTOn` hardness to fixed-width/fixed-curve types or `encUnit`).

## 2. Build, preflight, and run one local cold check

1. Use an isolated branch or worktree (`scripts/worktree.sh`); never run `git stash` in a shared
   checkout.
2. Build and validate changed targets (`scripts/build.sh <targets> --wfail --iofail`,
   `scripts/check.sh --focused` or `--quick --no-full-fallback`, plus
   `scripts/check_operator_manual.py` for manual edits).
3. Run deterministic preflight against live `origin/main` (passing `--with-lean` reuses already
   built `.olean` artifacts rather than rebuilding):

   ```bash
   git fetch origin main --quiet
   python3 -B scripts/pr_preflight.py \
     --base origin/main \
     --title "type(scope): concise subject without trailing period" \
     --body-file /tmp/pr_body.md \
     --with-lean
   ```

4. **One local cold check (before opening):** audit your diff in a fresh context (or a dedicated
   cold diff pass if single-slot) against
   [review/rubrics/faithfulness.md](../../../review/rubrics/faithfulness.md) and the matching
   area trap card under `review/rubrics/traps/`. Attack your own statements and non-vacuity test
   witnesses first. If you lack write access and share pre-review notes on GitHub, label them in
   plain prose ("author-side pre-review") and omit literal `**APPROVE**`/`**REQUEST_CHANGES**`
   lines (`queue_pr.py` flags uncounted verdicts as advisories).

## 3. Open, respond, and respect the merge queue

- **Verify `git push` succeeded** before commenting or marking ready.
- **PR description:** lead with problem, central idea, and benefit for a newcomer, followed by
  validation and plain-prose AI disclosure. Use `Closes #N` only when one PR completes the issue's
  full acceptance criteria.
- **Never push while queued:** ask a coordinator to dequeue first, or open a follow-up PR.
- **Never self-approve or self-queue:** fix `REQUEST_CHANGES` first, wait for independent
  non-author review, and post `RELEASED by=<id> reason=<text>` before stopping with open PRs.
