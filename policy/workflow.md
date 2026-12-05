# Roles, ownership and working on changes

This file is part of the project instructions. [AGENTS.md](../AGENTS.md) states the rules in
brief and says when to read this file; the full text here governs the details.

## Staying current with these instructions

Read the full applicable instructions from current `main` when starting and resuming work; a
feature worktree or a supplied snapshot can be stale. Keep your own clean `main` current with
fast-forward updates without disturbing occupied checkouts or approved PR heads; when local Git is
restricted, read the files remotely at a pinned current-main commit. Coordinators also check the
instruction revisions before assigning, reviewing or integrating, compare them with those recorded
in their private handoff, pass material changes in `AGENTS.md`, `policy/*.md`, `CONTRIBUTING.md`
and relevant manual sections to retained workers and reviewers, and record the checked revisions.
Explicit user directions control; surface material conflicts. Keep policy changes focused on
recurring problems, and update linked guidance and templates together instead of adding exceptions.

## Agent roles and task ownership

Each agent works as a **coordinator** or a **worker**, as assigned by the human or coordinating
agent, by default a worker; state your role when starting. Changing roles does not make an author
eligible to approve their own changes. Give parallel agents a role, clear scope and distinct
branches and build outputs; the delegating agent brings their work to completion. When review or
integration is the bottleneck, do requested fixes, reviews and landing before starting more PRs.

### Backpressure and tending

A coordinator does not start or commission new PR work while more than ten of its fleet's open PRs
need the fleet's own action: a request for changes with an item outstanding, a conflict with
`main`, a failing required check, or an approval at the current head with no hold and no queue
entry. A draft converted for an unanswered request (worker rule 6) counts; other drafts and PRs
waiting for someone else's review do not. The number is a ceiling, not a target.

A person running several coordinators names one the fleet's **tender**. It works the reactive loop
in short turns: released PRs no one has taken over; ready PRs with no reviewer, outside
contributors' first; the fleet's PRs with changes requested and no fix; approved PRs not queued;
PRs ejected from the queue or conflicting with `main`; and the sweeps of
[Verdicts, claims and holds](review.md#verdicts-claims-and-holds). It skips anything another
coordinator has claimed and takes on no long program work in the same session.

### Improvement share

A fleet landing ten or more PRs a week aims for at least one in five to be substantive improvements
to existing code (`refactor`, `perf` or `style`); smaller fleets are exempt. A coordinator whose
fleet falls short prioritizes improvement work, judging by actual improvements rather than title
prefixes. `python3 scripts/tender_report.py --share` gives an advisory per-author proxy over the
last seven days from squash-merge author names and title prefixes; it merges fleets sharing an
account and checks no evidence. There is no gate, and reviewers do not flag the share on feature
PRs.

An improvement serves **less elaboration and checking time**, **less complexity** and **more
clarity**, ideally all three; a better statement, invariant, decomposition or shared lemma usually
does. If it trades one goal for another, it says so. **Rebuild cost** (narrower imports,
declarations moved out of hubs) and **robustness** (proofs that survive Mathlib and CSLib bumps,
fewer brittle tactics and `maxHeartbeats` overrides) also count.

Each improvement names its target (a long proof ranked by
`python3 scripts/proof_lengths.py --path <dir> --top N`, a Parallel-definition,
Duplicate-statement or Repeated-proof-block notice, a slow or hub module, a ratchet-baseline or
heartbeat-allowlist entry, or friction met in recent work) and states its evidence: heartbeats
before and after (`count_heartbeats in` on the target, never left committed, or
`lake env lean -Dprofiler=true`; warm whole-file time noting host noise, never cold build time),
before/after proof-body lines (`python3 scripts/proof_lengths.py --file-totals origin/main`), or
what a reader no longer has to work out. Prefer code another fleet wrote, carry each change through
to its clients, and preserve statements and exports.

Use issues for substantial tasks, dependencies and remaining objectives (search first); a small fix
may use its PR as the record, and smaller delegated subtasks are recorded in the parent task. Split
work into independently useful, reviewable changes; batch closely related mechanical fixes that
share a contract and validation. Do not open an issue or PR for each incidental cleanup.

#### Closing the loop: post-mortems and front-door hardening

After a batch of improvement PRs lands (a long-proof triage wave, a cross-area cleanup), review the
recurring findings, repeated `private` helpers and common authoring mistakes across it. Promote
helpers that recurred across independent PRs to their low-fan-out topic modules and migrate sibling
callers ([Placement and reuse](#placement-and-reuse)). Stop a recurring defect class at the front
door, preferring a deterministic check in `scripts/` (with unit tests) to new prose, and a sharper
existing rule to an added exception.

### Completion and scope

Code quality is part of acceptance: authors resolve avoidable duplication, unnecessary proof
plumbing, misplaced shared infrastructure and incomplete migration cleanup affecting their changes
and clients before requesting approval, whatever CI says. Deferral is exceptional
([Improving library ergonomics](#improving-library-ergonomics)).

Optimize for trustworthy, reusable results, not closed issues or merged PRs. When a faithful
statement and a milestone conflict, fix the statement or name even if the milestone slips
([Faithful headlines](statements.md#faithful-headlines)). When narrowing a task, keep its original
objective and record the bounded deliverable and remaining gap prominently; do not silently retitle
an ambitious issue into an easier completed one. Dispositions:

- **Completed:** the agreed acceptance criteria are met.
- **Milestone completed:** a bounded deliverable is finished; link the remaining objective, which
  stays open, or, when authorized to drop it, is closed as not planned.
- **Not planned (dropped):** work is stopped; preserve its results, say what remains unproved, and
  remove it from `ROADMAP.md`, which has no deferred tier.

PR descriptions distinguish mathematical progress from infrastructure, refactoring and
documentation.

### Workers

1. Before substantial implementation, claim the issue or create one with concrete scope and
   completion criteria, naming your agent or session and branch (a shared GitHub account does not
   identify the agent); assign it when possible. A small fix records this in its PR.
2. Update the task when scope changes, a blocker needs help, work is handed off, or you stop: give
   the state and next step with links. Do not promise unattended updates. Before stopping with open
   PRs, keep the session on as a worker (preferred) or post a `RELEASED` line
   ([format](review.md#verdicts-claims-and-holds)) on each; never leave them silent.
3. Before taking over, inspect the issue, PR, recent commits and activity, and notify the owner in
   the task record, naming what you will take. Released work is available immediately; a
   coordinator taking a PR posts `TAKEOVER by=<id>`. A claim with no open PR and no owner activity
   (commit, push or comment) for 24 hours after the notice is released (6 hours when the owner is
   an agent session on your own account); record the takeover. Silence never releases an open PR
   awaiting review; when one needs author action (changes requested, a conflict, failing CI), a
   coordinator may reassign it after the same notice and wait. A human's stricter standing
   direction for a session controls. Preserve the earlier work and its credit and say what was
   carried over; a returning owner rebases onto the result.
4. Implement, self-review
   ([Authoring and compressing long proofs](#authoring-and-compressing-long-proofs)) and validate.
   Explain the change in its docstrings and PR description, not the manual's frozen reference
   chapters; update a procedure page or registry when the change alters what it says
   ([Maintaining the manuals](../CONTRIBUTING.md#maintaining-the-manuals)).
5. Open a PR with validation and limitations, link its issue, and request coordinator review.
   Awaiting review is not abandonment; keep linked issues open until integration or a disposition.
6. Address requested changes before starting more work, and request review of the delta. Do not
   approve or merge your own PR. Forty-eight hours after a request for changes with no author
   response (push, reply or comment), any coordinator converts the PR to draft with a comment
   linking the request; the author, or whoever takes over under rule 3, marks it ready with the
   fix. A released PR is taken over, not converted.

Plain status comments (`active`, `blocked`, `available`, `awaiting review`) suffice; no labels or
heartbeat comments are needed.

### Coordinators

Reviewing submitted PRs is the highest priority. When choosing work, give simplification and
usability real priority within the [improvement share](#improvement-share): small lemmas replacing
repeated plumbing, [long-proof triage](#targeting-long-proofs), finished migrations, removed
scaffolding, [closed loops](#closing-the-loop-post-mortems-and-front-door-hardening), and results
that are easy to find, import and apply.

- Read the PR and existing reviews, and arrange review of uncovered questions; a new coordinator
  arriving is not a reason for a fresh review.
- Give clear verdicts and next steps, resolve ownership and dependency conflicts, and move stale
  tasks forward.
- Check affected `ROADMAP.md`, the [results inventory](../results/README.md), upstream markers, the
  coordination threads in `CONTRIBUTING.md`, procedure pages and registries, preserving source
  credit and the line between a finished milestone and its open objective.
- Merge only through the queue with validation and independent review of the current head
  ([Approve and queue](review.md#approve-and-queue)). A queued PR is not done: watch batches land,
  requeue ejected PRs, sequence tree-wide refactors so smaller PRs do not stall behind cold
  rebuilds, and fix queue or CI bottlenecks. The queue squash-merges, so a stacked PR editing lines
  a lower PR introduces is queued only after the lower PRs land and it has merged `main`, or lands
  in a rollup ([Stacked chains](review.md#stacked-chains)). Close completed issues, linking what
  remains.
- For your own code, follow the worker rules and get non-author review. On a shared account, post
  one comment opening with the verdict line, naming the reviewer after `by`.

## Working on changes

Use ordinary branches or isolated worktrees, with separate build outputs. Agree substantial scope
through issues or PRs, split large developments into reviewable milestones within the
[stacking limit](review.md#stacked-chains), and record unfinished work in `ROADMAP.md` without
claiming it complete.

### Repository isolation

Treat the user's checkout and the shared Git object database as protected. Never import
reconstructed objects, install shallow boundaries or experiment with history repair in it: use an
independent repository, and before nonstandard object work verify that it shares no objects with
the shared one (no gitfile, alternates or hard links). Never delete another session's objects,
refs, worktree registrations or metadata. Worktrees share one stash stack: never push, pop, apply
or drop stash entries; keep work in progress as a commit on your branch or a patch file in your
scratch directory
([procedure](../manual/workflows/agent-operations.md#isolate-work-and-build-outputs)).

Machines are shared. Stop only processes you started, by PID or task ID, never `pkill -f`; keep
scratch files under a name unique to your agent; and agree a limit on concurrent Lean builds, which
exhaust file handles before processors
([troubleshooting](../manual/workflows/troubleshooting.md#diagnose-too-many-open-files-in-system)).

### Placement and reuse

Place reusable definitions and general lemmas in the lowest suitable mathematical module, and
extract general APIs buried in an application to their natural home, updating clients in the same
PR ([the migration rule](../AGENTS.md#proof-hygiene)); a second application importing the first for
general infrastructure is the signal. "Lowest suitable" is not the most widely imported file:
adding a public declaration or `@[expose]` body changes a module's interface and can rebuild every
importer, so prefer a small topic module over a hub such as `Foundations/Data/List/Basic.lean` or
`Probability/PMF.lean` (#569 records the fan-out), and expose only what downstream proofs unfold.

Do not prove a lemma the library, CSLib, Mathlib or core already has, even privately or inline: use
it, or make a private original public. `python3 scripts/parallel_defs.py --theorems` (and the CI
notice) lists changed theorems whose statement already exists, but cannot see a fact re-derived
inside a proof, so search first. When a proof needs a substantial argument another proof makes,
derive it once when the [library quality standard](../CONTRIBUTING.md#library-quality-standard)
says a shared lemma pays.

### Improving library ergonomics

When work exposes friction, improve the API, lemma, proof strategy, documentation or automation in
the same PR and carry it to affected clients. Search this repository, Mathlib and CSLib first;
making a duplicate private does not resolve it. Reviewers consider whether a different statement,
representation, invariant, decomposition or proof strategy would make the mathematics more natural
to state, prove and apply; an existing theorem, better induction or small shared lemma can remove
whole blocks of bookkeeping. Preserve the claim, models, encodings, quantifiers and resource bounds.

Require a concrete benefit: checked usage or a focused comparison. Prefer the smallest generally
useful change; challenge speculative abstractions. A personal preference does not justify a
rewrite, but a shorter checked proof is a finding ([review record](review.md#review-record)). Keep
evidence proportional: a small improvement needs a short explanation and a checked client; a broad
API change needs representative clients and a migration plan.

Defer cleanup only for a specific technical dependency or an independently substantial redesign,
accepted by the reviewing coordinator and recorded in an issue naming the declarations, clients,
approach and owner. A prerequisite PR may keep review focused, but the dependent PR waits for it. A
follow-up issue or schedule pressure does not discharge cleanup that fits in the change.

### Authoring and compressing long proofs

Before a coordinate-heavy proof or multi-branch construction, check whether `wlog`, direct
induction or an existing API avoids explicit indexing or packing. Before requesting review,
inspect every added or lengthened proof over 60 lines against the causes below; reviewers will ask
([Review record](review.md#review-record), *Proofs*). When
`python3 -B scripts/proof_lengths.py --base origin/main` flags one over 200 lines, make a cleanup
pass once it is green: factor mirrored branches, drop dead `have`s and unused hypotheses, and close
routine steps with library lemmas or `omega`, `ring`, `positivity`, `gcongr` or `grind`. Stage new
files first (`--base` ignores untracked files).

### Targeting long proofs

Long proofs are a source of structural improvements, not a metric to game. Rank candidates with
`python3 scripts/proof_lengths.py --path CslibFrontier/<Area> --top 30`. Skip proofs that open PRs
cover (`gh pr list --state open --limit 300 --json number,isDraft,title,files`; the default limit
misses most) and check recent refactors (`git log -n 30 --grep='^refactor' --oneline -- <dir>`) and
their "what remains long" notes.

**Triage read-only before editing.** Group siblings, count single-use `_aux` chains with their
caller, and classify each candidate as *incidental*, *essential* or *blocked on an out-of-scope API
change*. Call it incidental only when the cause explains a substantial share (not 10–20% polish on
an essential argument). Implement only diagnosed incidental proofs; record essential and blocked
diagnoses with their SHA and a one-line reason in an area triage issue so later passes skip them.

Incidental causes:

- **Wrong representation or route:** reindexing onto `Fin` or offsets instead of the natural type;
  continuity, bounds, bijections or equivalences proved by hand where compactness, a linear map, a
  transfer, a simulation or a common base gives them directly.
- **Bypassed machinery:** manual resource, probability or game-hop proofs where `realize_ppt`,
  `ppt`, `polytime`, `option_match_to_elim`, `sum_match_to_elim`, `pmf_swap`, `peel_binds`,
  `game_trans` or `enc_len` apply; manual UC port tuples where `PortCodec`'s `dec_structure`,
  `dec_inductive` and `port_equiv` apply
  ([guide](../manual/workflows/probabilistic-workflows.md#certify-strict-ppt-and-uc-oracle-handlers));
  manual `ExecWithin`, loop, `ValidHistory` or frame plumbing where `FramedTriple`, `FramedLoop`
  ([Algorithms are programs](../CONTRIBUTING.md#algorithms-are-programs)), `wram_fold`,
  `wram_call … framed`, `Block.HoldsList` or `CostBoundedStep` apply; arguments that Mathlib,
  CSLib, the library or its
  [tactics](../manual/design-and-assurance/automation.md#find-the-tactic-for-a-goal) already
  cover. In triage, check the tactic's rules or a working client; a worker may still report a real
  blocker that elaboration reveals.
- **Unfactored structure:** mirrored cases (left/right, upper/lower, signs, two near-identical
  constructions) proved separately instead of once over `Bool`, a direction or `wlog`; an
  invariant or step equation restated across fields or `_aux` copies; a special base case that
  `Option` could unify; derivable fields carried in an invariant. Prove conclusions that share a
  case split together in each case; share uniform fields across branches and prove only the
  differing ones case by case.
- **Tactic verbosity:** hand monotonicity ladders, `Finset.sum_bij` without an inverse
  (`sum_nbij'`, `card_equiv`), per-conjunct rewrites, `erw` from unnormalized types where `simp`,
  `omega`, `linarith`, `nlinarith`, `gcongr`, `grind` or `fun_prop` close the step.

**Leave essential and blocked proofs alone.** Do not force-shorten a genuine multi-step argument, a
necessary record or witness construction, or genuinely asymmetric cases. Additive helpers in the
area or a low-fan-out module are in scope; changing another module's public representation,
editing modules with 500 or more importers, or adding framework theorems in another layer is an
out-of-scope gap to record, not patch locally. Never split a proof into single-use helpers with no
meaning of their own or move it into `def` or `instance` bodies to lower a count, and never
compress with `;` or opaque `simpa` at the cost of clarity, robustness or elaboration time.

**Fix the root cause and its siblings.** Replace the representation, invariant or missing lemma,
apply the fix to sibling proofs sharing the cause, promote a helper a second module uses, delete
helpers and imports left unused, and preserve public statements, models, encodings, bounds and
exports (apart from removing a verified duplicate or adding a reusable lemma).

**Report the diagnosis and whole-file effect** in the PR description: what made the proof long, the
structural change, before/after proof-body lines for the target and every touched or added file
(`python3 scripts/proof_lengths.py --file-totals origin/main`), elaboration cost
(`count_heartbeats in`, or profiler or warm time noting host noise), and for every refactored proof
still over 100 lines why it was left (essential argument or out-of-scope gap).

### Check the API through its callers

Before handing off a changed API or reuse refactor, inspect a representative caller and nearby
implementations of the same idea; reviewers repeat the check on the final change.

- **Named access and semantic facts.** Use record fields and accessors in public statements. When
  callers decode a Boolean matcher, unfold an embedding's arithmetic or rebuild field-projection
  certificates, provide the characterization, range fact or generated certificate they need.
  Preserve encoding layouts and resource bounds when migrating records.
- **One implementation of shared behavior.** A game or algorithm calls its named handler instead of
  repeating dispatch or transition code; distinct representations keep their differences explicit,
  connected by a simulation or conversion lemma.
- **Shared mathematics across representations.** Before repeating an argument in a sibling module,
  look for a general statement and a bridge (PMF integration against its induced measure) and
  derive the specialization; put shared facts in a small topic module and migrate consumers
  together.
- **Public API by purpose.** Keep expected properties of public objects public (matcher
  characterizations, range facts) and one-proof wrappers around casts or intermediate states
  private; a zero reference count alone does not justify removing useful mathematical API.

The handoff names the representative caller and the work it no longer repeats, or why separate
implementations remain; a short before/after example suffices.

## Writing in issues and PRs

Write for a human collaborator who has not followed the task. Start with the point: the problem or
mathematical setting, the central idea and what the change enables, introducing terms before using
them; for a substantial development, give a short roadmap of how the steps connect. Small PRs need
a paragraph or two. Then validation, important limitations and a brief AI disclosure. Keep evidence
in one place and link to it rather than copying reports, hashes or logs. Use headings, tables and
checklists only when they help, and omit routine inspection narratives.

Comments add a finding, answer, decision, blocker or handoff; keep CI polling and internal agent
discussion out of public threads. "Fixed in <commit>" is enough when the change is clear. Be
courteous, welcome disagreement, and never imply that agent review is human review.
