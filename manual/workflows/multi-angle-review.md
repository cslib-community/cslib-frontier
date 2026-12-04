# Run multi-angle PR review

[`scripts/review_pr.py`](../../scripts/review_pr.py) runs a five-angle, two-phase, clean-room
review over a pull request using standalone read-only reviewer sessions. Each angle evaluates the
pull request independently against one focused rubric under [`review/rubrics/`](../../review/rubrics/_common.md),
and the runner aggregates the results into a single Markdown scoreboard that
[`scripts/queue_pr.py`](../../scripts/queue_pr.py) and
[`scripts/gh_records.py`](../../scripts/gh_records.py) read natively.

Automated multi-angle review is agent review, never human review
([`policy/review.md`](../../policy/review.md#review-cycle)).

## Prerequisites

Run commands from the repository root with:

- Python 3 (standard library only; no external packages required).
- `git` and an authenticated `gh` CLI (read access for dry runs and `--shadow`; write access for
  `--post`).
- A supported reviewer CLI on `PATH`: `claude` (Claude Code, default) or `codex` (OpenAI Codex
  CLI), authenticated either via API key (`ANTHROPIC_API_KEY` / `OPENAI_API_KEY`) or local CLI
  subscription login. Use `--reviewer mock` for offline pipeline tests.
- Optional local dependency checkouts at `.lake/packages/mathlib` and `.lake/packages/cslib`
  (or pass `--mathlib-dir` and `--cslib-dir`) so reviewers can grep Mathlib and CSLib directly.

Each reviewer subprocess runs inside a fresh throwaway `HOME` with an allowlisted environment:
GitHub tokens (`GH_TOKEN`, `GITHUB_TOKEN`, `ACTIONS_*`), cloud credentials, cross-provider API
keys, and personal `CLAUDE.md` / `AGENTS.md` / skills are excluded. Claude Code is restricted to
`Read`, `Grep`, and `Glob` (`--tools`, `--allowedTools`, `--disable-slash-commands`, and
`--strict-mcp-config` when no managed MCP policy exists); Codex runs with `-s read-only` and
`shell_environment_policy.inherit=none`.

## Five rubrics and two-phase gating

All angles share the protocol in [`review/rubrics/_common.md`](../../review/rubrics/_common.md)
(untrusted-input framing, adversarial-author assumption, zero backwards-compatibility aliases,
verify-before-assert evidence bar, strict JSON output, and a one-time `CSLIB-VERDICT-<24hex>`
anti-forgery channel).

| Phase | Angle | Rubric | Permitted verdicts | Focus |
|---|---|---|---|---|
| Phase 1 | `faithfulness` | [`faithfulness.md`](../../review/rubrics/faithfulness.md) | `approve`, `request_changes`, `block` | Statement-before-prose audit, opened definitions, hypothesis (i)–(iv) classification, crypto assumptions & reduction witnesses, Word-RAM/TM running-time rules (no `TimeM`), adversarial vacuity/junk-value checks, `audit_packet.py` six-point checks |
| Phase 1 | `reuse-and-scope` | [`reuse-and-scope.md`](../../review/rubrics/reuse-and-scope.md) | `approve`, `request_changes`, `block` | Duplication search across Mathlib, CSLib, and `CslibFrontier/` (including `private` lemmas), `parallel_defs` / `proof_copies` / `check_dead_code` notices, single-topic scope & split discipline, citations (`references.bib`) & `-- upstream:` markers |
| Phase 2 | `proof-and-automation` | [`proof-and-automation.md`](../../review/rubrics/proof-and-automation.md) | `approve`, `request_changes` | `proof_lengths` (>60L Route/Facts/Tactics audit, >100L rationale, file-level deltas), `check_tactic_adoption` notices, shipped tactics (`polytime`, `ppt`, `realize_ppt`, `wram_call`, `wram_fold`, `FramedLoop`, `cast_linarith`, `finset_card`, `pmf_norm`, `pmf_swap`, `relabel_uniform`), mirrored branches, `def ... := by`, uncommented `change`/`show`, brittle `simpa`/AC-`simp` |
| Phase 2 | `api-and-generality` | [`api-and-generality.md`](../../review/rubrics/api-and-generality.md) | `approve`, `request_changes` | Callers and public-vs-private balance (both over- and under-exposure), `import all` audit, `@[ext]` free-data test, `@[simp]`/`@[grind]`/`@[fun_prop]` attributes, Q3 hypothesis necessity and natural generality, `enc_structure` & compound encodings, dot-notation namespaces, honest docstrings |
| Phase 2 | `author-pass` | [`author-pass.md`](../../review/rubrics/author-pass.md) | `approve`, `request_changes` | Audits the author's `Quality pass:` (Q1–Q5) report from the PR description or newest non-bot comment for completeness, currency, Q3 counterexamples, and plain non-contradiction (auto-approves doc-only, pin-bump, and lint-repair PRs; active for PR `#11000` and newer) |

In default `--mode commit`, execution is phased and stateful via the per-PR ledger at
`~/.cache/cslib-frontier-review/store/<PR>/ledger.json` (override with `--store`):

1. **Carry-forward:** Approvals from an earlier commit whose normalized `patch_digest` (invariant
   to rebase hunk offsets and blob SHAs, sensitive to any code or mode change) and rubric
   fingerprint match HEAD are re-pinned to HEAD without invoking an LLM. Blocking verdicts never
   carry forward.
2. **Phase 1 fail-fast:** Blocking or unrun Phase 1 angles run first. If any Phase 1 angle emits
   `block`, execution halts immediately and Phase 2 angles remain `absent`.
3. **Phase 2 re-check and freshness sweep:** If Phase 1 does not block, previously failing Phase 2
   angles re-run. Once no active angle is `block`, `request_changes`, or `error`, any remaining
   `absent` or `stale` angles run to bring every angle to `green` at HEAD.
4. **Fail-closed parsing and crash withholding:** Any missing marker, malformed JSON, non-zero
   exit, or `block` emitted by a Phase 2 angle is recorded as `error`. If an angle errors and no
   angle holds a genuine `request_changes` or `block` at HEAD, publication is withheld and the
   command exits with status `4`.

Claude Code sessions use two-turn NDJSON prompt caching by default (Turn 1 sends the identical
shared protocol, PR metadata, trusted CI status, advisory bundle, and diff across all angles;
Turn 2 sends the angle rubric and marker), falling back automatically to single-turn if the CLI
stops at `READY`. Pass `--single-turn` to force single-turn transport.

## Dry run (default)

By default, `scripts/review_pr.py` runs in dry-run mode: it prints the rendered scoreboard and
findings to stdout, updates the local ledger, and posts nothing to GitHub.

```bash
python3 -B scripts/review_pr.py 11042 --reviewer claude --reviewer-id multi-angle-claude
```

To dry-run against a local branch checkout without querying GitHub:

```bash
python3 -B scripts/review_pr.py --pr 11042 --base origin/main --head HEAD --checkout . --reviewer claude
```

Pass `--mode manual` to force a fresh run of all active angles (bypassing carry-forward and Phase 1
fail-fast halts).

## Shadow evaluation (`--shadow`)

Use `--shadow --label <name>` to evaluate prompts, models, or rubric changes on live PRs without
risk of posting comments or mutating the working ledger:

```bash
python3 -B scripts/review_pr.py 11042 --shadow --label opus-rubrics-v1 --reviewer claude
```

Shadow runs always execute every active angle fresh from an ephemeral state map, archive the full
JSON record under `~/.cache/cslib-frontier-review/shadow/` (override with `--archive-dir`), and
structurally refuse `--post`.

## Publish a review scoreboard (`--post`)

Pass `--post` to publish the scoreboard to the pull request (editing an existing scoreboard comment
in place when one exists, or posting a new comment otherwise):

```bash
python3 -B scripts/review_pr.py 11042 --post --reviewer claude --reviewer-id multi-angle-claude
```

The published scoreboard interoperates directly with [`scripts/queue_pr.py`](../../scripts/queue_pr.py)
and [`scripts/gh_records.py`](../../scripts/gh_records.py):

- When **every** active angle is `green` at HEAD, the first line is
  `**APPROVE** at <head_sha> by <reviewer-id>`, followed by `Scope: whole` and the five required
  `policy/review.md` review-record fields (`Callers:`, `Nearest results:`, `Strength:`, `Proofs:`,
  and `Removals:`) synthesized from the angles and `proof_lengths.py`.
- When any active angle emits `block` or `request_changes`, the first line is
  `**REQUEST_CHANGES** at <head_sha> by <reviewer-id>`, followed by the scoreboard table and
  anchored `file:line` findings.
- When an angle crashes with no genuine adverse finding at HEAD, `--post` withholds publication
  and exits with status `4`.

## Re-run a single angle or answer a contest

To re-run only one angle (for instance after inspecting a specific finding or handling an author
reply):

```bash
python3 -B scripts/review_pr.py 11042 --angle faithfulness --reviewer claude
python3 -B scripts/review_pr.py 11042 --mode reply --angle reuse-and-scope \
  --reply-text "Lemma X handles only undirected graphs; ours covers weighted digraphs." \
  --post --reviewer claude --reviewer-id multi-angle-claude
```

In `--mode reply`, the runner passes the prior finding and the author's reply framed as untrusted
evidence to audit freshly; if clearing that angle removes the last blocker, the runner immediately
executes the freshness sweep over any `stale` or `absent` angles.
