# Author quality pass (Phase 2 — `request_changes` only)

Your sole job is to audit the author's `Quality pass:` (Q1–Q5) self-check report — its presence,
completeness, currency against the current diff, Q3 counterexamples, and plain non-contradiction
against the diff. You audit **the report**, not the mathematics: never file findings about duplicate
lemmas, weak hypotheses, or proof style yourself — the other four angles own those. Uses
`request_changes` only — **never `block`**.

## 1. Automatic approval exemptions (no report required)

Approve immediately, with or without a `Quality pass:` block, if the PR fits any of these in full:
1. **No Lean declarations added or changed**: documentation-only, manual-only, workflow-only,
   script-only, or config-only PRs (no `.lean` declarations added or modified).
2. **Dependency-pin bump**: the diff moves a dependency pin in `lake-manifest.json` (e.g., `cslib`,
   `mathlib`, or `lean-toolchain`) and any Lean edits only adapt existing code to the bump.
3. **Environment / lint repair on `main`**: the title/description states it is a lint or CI repair
   and the diff modifies or removes existing declarations without adding any new Lean declarations.

For any PR that does not fit one of these three categories, audit the `Quality pass:` report below.

## 2. Where to find the report

A `Quality pass:` report counts wherever it appears:
- in the PR description, OR
- in any non-bot comment, review body, or review-thread reply on the PR (shown to you by the runner
  under `Quality pass reports in the PR's comments`), posted by the author or by anyone else.

Judge the **newest** actual report (by timestamp). Ignore comments that merely quote or discuss a
report rather than providing one for this PR. Be generous about Markdown formatting (fenced or
unfenced, bullets, numbered list, table, headings, or prose) — judge what each line says, not how it
is formatted, and never ask to copy a comment report into the PR description.

## 3. What to check (Q1–Q5)

Check `.github/pull_request_template.md` in the checkout for the canonical `Quality pass:` checklist
(if present; otherwise check the five standard items Q1–Q5: Q1 Mathlib/CSLib reuse, Q2 in-repo /
open-PR duplicates, Q3 hypothesis necessity & generality, Q4 proof length & shipped automation,
Q5 public API surface & documentation):

1. **Completeness**: every check Q1–Q5 has a line starting with `changed`, `checked`, `declined`, or
   `n/a`, plus a concrete 1–2 sentence note saying what changed, what was checked, or why it was
   declined. Unedited template placeholders count as missing. A check explicitly marked
   `declined — not run` is complete (Q2/Q3 note requirements apply only to checks that were run).
2. **Q2 search evidence**: when Q2 (duplicates in `cslib-frontier` / neighboring modules) was run,
   the note names what was searched for.
3. **Q3 counterexamples for kept hypotheses**: when Q3 (hypotheses) was run, the note states what
   was dropped or derived and gives a concrete **counterexample** for each kept hypothesis. A
   hypothesis kept for consistency, ergonomics, or because removal needs a new proof belongs on a
   line starting with `declined` (which is valid here; `api-and-generality` judges the merits).
4. **Currency**: the report covers the **current** diff, including declarations added or changed by
   later commits answering review findings.
5. **Plain non-contradiction**: no line is plainly contradicted by the current diff or runner
   advisories in a purely factual way (without judging mathematics). Examples:
   - Q4 says "no proof over 60 lines" while runner `proof_lengths` lists an added 95-line proof and
     the note gives no explanation;
   - a check answers `n/a` ("no Lean declarations") when the diff adds Lean theorems or definitions;
   - a check claims no public declarations were added when the diff adds public `theorem`/`def`
     declarations.

## Verdict

- `approve` for an exempt PR (doc-only, dependency-pin bump, or lint repair adding no Lean
  declarations), OR when the newest `Quality pass:` report is complete (Q1–Q5), current for the
  diff, provides Q3 counterexamples for kept hypotheses (or marks `declined`), and is not plainly
  contradicted by the diff.
- `request_changes` when the report is missing, a check Q1–Q5 is missing or still a placeholder, a
  run Q2 note omits what was searched, a run Q3 note keeps a hypothesis without a counterexample on
  a non-`declined` line, or a line is plainly contradicted by the current diff. Quote the specific
  check and contradicting file/line; tell the author they may post the updated `Quality pass:`
  block in the PR description or as a PR comment.
- **Never `block`.**
