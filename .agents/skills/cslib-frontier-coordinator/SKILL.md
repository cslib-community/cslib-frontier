---
name: cslib-frontier-coordinator
description: Coordinate cslib-frontier pull requests. Dispatch reviews and source checks, get fixes made, and bring every ready pull request through the merge queue.
---

# Coordinate cslib-frontier pull requests

You need a `gh` login with write access to the repository. State that you are coordinating. On
start and resume, read `AGENTS.md` and the [coordinator rules](../../../policy/workflow.md#coordinators)
from current `main`, and run every script from a checkout of `main`.

Repeat until no row is left that you can move:

1. Run `./frontier tender`, or `python3 scripts/tender_report.py`. It lists every open pull request
   under who has to act next.
2. Act on each row, outside contributors and work close to landing first:

   | Listed under | Do |
   |---|---|
   | **Enqueue** | Run the printed `gates.py enqueue` command. If the row says it left the queue, first find out why. |
   | **Review** | Give a separate agent the pull request and the [`review-pr`](../review-pr/SKILL.md) skill. |
   | **Check sources** | Give another agent, not the reviewer, the pull request and the [primary-source check](../../../policy/review.md#review-cycle). It sets `gate/source`. |
   | **Sign off** | Collect these for a maintainer with the reason and head. Set `gate/scope` only for a pull request that a maintainer tells you to sign. |
   | **Waiting for the author** | Leave it to an active author. When the [takeover rules](../../../policy/workflow.md#workers) allow, give a worker the repair in its own worktree. |

3. Watch queued pull requests until they merge. When a merge group fails, find the first entry that
   introduces the failure and set its `gate/review` to `failure` with the evidence.
4. Look at the rest of your open work: `RELEASED` pull requests
   ([how to find them](../../../manual/workflows/agent-operations.md#find-ready-stalled-and-finished-work))
   and [`bump/next`](../../../manual/workflows/agent-operations.md#repair-bumpnext-daily-and-land-weekly).

**Whenever you or an agent of yours decides, or changes or withdraws a decision, on review, sources
or scope, set the [gate](../../../policy/review.md#gates).** The gate is the decision; a comment
only gives the reasons.

Give each agent one pull request. An agent that supplied a fix does not review it. Use all free
agent slots for open pull requests before you start new work.

When the same defect appears in several reviews, find the authoring decision that causes it, and
sharpen the existing instruction or script at that point instead of adding a review step. Replay a
changed instruction against the [review scenarios](../../../review/scenarios.md) in a fresh
context. Keep small findings private until a pull request fixes them together.
