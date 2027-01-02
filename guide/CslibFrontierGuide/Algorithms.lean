/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
import VersoManual
import CslibFrontier.Algorithms.Lean.Query.Sort.Merge.CountBound
import CslibFrontier.Algorithms.Lean.SetCover.Greedy
import CslibFrontier.Algorithms.Lean.StableMatching.Incomplete.Incentives
import CslibFrontier.Algorithms.Lean.StableMatching.RothImpossibility
import CslibFrontier.Algorithms.WordRAM.BinarySearch
import CslibFrontier.Computability.PCP.Approximation.SetCover.ApproxReduction

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 80

#doc (Manual) "Verified Algorithms" =>
%%%
tag := "verified-algorithms"
%%%

An algorithm formalization answers two distinct questions: _what_ does the program compute, and
_how much_ does it cost? `cslib-frontier` keeps those questions cleanly separated across three
models under `CslibFrontier.Algorithms`:

1. *Pure executable functions* (`Algorithms/Lean`) run directly in `#eval` and carry clean
   correctness, optimality and structural theorems with zero machine noise.
2. *Query trees* (`Algorithms/Lean/Query`, built on CSLib's `FreeM`) evaluate against any oracle
   while counting exact comparisons or probes when the theorem itself is an oracle bound.
3. *Word-RAM programs* (`Algorithms/WordRAM`) execute real register-and-memory instructions at an
   explicit word width `w`, proving concrete instruction-count and memory-layout bounds without
   ever trusting author-placed cost annotations.

This chapter walks through Gale–Shapley deferred acceptance and its strategic incentives in the
pure layer, examines greedy Set Cover and approximation-preserving reductions, then follows
binary search across all three layers—pure specification, threshold-probe query complexity, and
certified Word-RAM execution—alongside comparison bounds for merge sort.

```
import CslibFrontier.Algorithms.Lean.StableMatching.Incomplete.Incentives
import CslibFrontier.Algorithms.Lean.StableMatching.RothImpossibility
import CslibFrontier.Algorithms.Lean.Query.Sort.Merge.CountBound
import CslibFrontier.Algorithms.Lean.SetCover.Greedy
import CslibFrontier.Computability.PCP.Approximation.SetCover.ApproxReduction
import CslibFrontier.Algorithms.WordRAM.BinarySearch
```

# Pure Executable Algorithms: Gale–Shapley Stable Matching
%%%
tag := "algorithms-pure"
%%%

In `CslibFrontier.Algorithms.Lean.StableMatching`, a two-sided market
{name}`Cslib.Algorithms.Lean.StableMatching.Instance` `n` gives each proposer `p : Fin n` and each
receiver `r : Fin n` a strict preference list encoded as a permutation `Equiv.Perm (Fin n)` from
most preferred (rank `0`) to least preferred (rank `n - 1`). A matching is a bijection `μ` pairing
proposer `p` with receiver `μ p`, and `(p, r)` blocks `μ` when both prefer each other to their
assigned partners.

Proposer-proposing deferred acceptance
({name}`Cslib.Algorithms.Lean.StableMatching.Instance.deferredAcceptance`) is a total, computable
function that executes directly on concrete markets. In the `3 × 3` market below, proposers and
receivers have cyclically opposing top choices, so proposer-proposing and receiver-proposing
deferred acceptance produce two distinct stable matchings:

```lean (name := gsEval)
open Cslib.Algorithms.Lean.StableMatching in
/-- A 3×3 market with multiple stable matchings. -/
def cyclicMarket : Instance 3 where
  propPref
    | 0 => permOfInjective ![0, 1, 2]
    | 1 => permOfInjective ![1, 2, 0]
    | 2 => permOfInjective ![2, 0, 1]
  recvPref
    | 0 => permOfInjective ![1, 2, 0]
    | 1 => permOfInjective ![2, 0, 1]
    | 2 => permOfInjective ![0, 1, 2]

-- Proposer-proposing gives every proposer its top choice `[0, 1, 2]`.
#eval List.ofFn cyclicMarket.deferredAcceptance
```
```leanOutput gsEval
[0, 1, 2]
```

```lean (name := gsRecvEval)
-- Receiver-proposing gives every receiver its top proposer `[2, 0, 1]`.
#eval List.ofFn cyclicMarket.receiverDeferredAcceptance
```
```leanOutput gsRecvEval
[2, 0, 1]
```

Every market enjoys stability, proposer-optimality (smallest preference rank among all stable
matchings), the tight `n ^ 2 - n + 1` proposal bound, and the Dubins–Freedman–Roth theorem that no
proposer can get a strictly better partner by misreporting its preference list:

```lean
open Cslib.Algorithms.Lean.StableMatching in
section
variable {n : ℕ} (I : Instance n)

example : I.IsStable I.deferredAcceptance :=
  I.isStable_deferredAcceptance

example : I.IsProposerOptimal I.deferredAcceptance :=
  I.isProposerOptimal_deferredAcceptance

example : I.proposals ≤ n ^ 2 - n + 1 :=
  I.proposals_le

/-- Strategyproofness: misreporting `π` never lowers proposer `p`'s rank. -/
example (p : Fin n) (π : Equiv.Perm (Fin n)) :
    I.propRank p (I.deferredAcceptance p) ≤
      I.propRank p ((I.updatePropPref p π).deferredAcceptance p) :=
  I.propRank_deferredAcceptance_le_updatePropPref p π

end
```

Other pure executable families under `Algorithms/Lean` cover Bellman–Ford shortest paths, Dinitz
maximum flow, depth-first search and strongly connected components, CDCL SAT solving, Knuth–Morris–
Pratt and Aho–Corasick string search, Chu–Liu–Edmonds minimum arborescences, Gomory–Hu cut trees,
and approximation algorithms for knapsack, bin packing and maximum cut.

# Stable Matching: Can Both Sides Be Strategy-Proof?
%%%
tag := "stable-matching-incentives"
%%%

With strict complete preference lists, equally many agents on each side and
no payments, the answer depends on the market size. With at most two agents
per side, deferred acceptance can be both stable and strategy-proof for
everyone. With three or more per side, no deterministic matching mechanism
can guarantee all three properties. Allowing incomplete lists changes the
threshold again.

Stability concerns the *reported* preferences: no pair would rather match
with each other than with their assigned partners. Strategy-proofness is
different: at any profile, holding everyone else's report fixed, an agent
cannot obtain a strictly better partner (judged by its true preferences)
by changing its own report. The guarantee is about every possible profile
and every unilateral misreport, not just truthful play on one instance.

## Roth's impossibility: why three agents per side suffice
%%%
tag := "stable-matching-three"
%%%

Frontier's {name}`Cslib.Algorithms.Lean.StableMatching.MatchingMechanism.rothInstance`
has exactly two stable matchings. The following lists give each proposer's
assigned receiver in order `0, 1, 2`:

* `[1, 0, 2]` (the proposer-optimal stable matching).
* `[1, 2, 0]` (the receiver-optimal stable matching).

These are the only choices available to a stable mechanism at this profile.
Lean checks the exhaustive characterization, not just that these two work:

```lean
open Cslib.Algorithms.Lean.StableMatching in
example (μ : Matching 3) :
    MatchingMechanism.rothInstance.IsStable μ ↔
      μ = MatchingMechanism.rothProposerOptimal ∨
      μ = MatchingMechanism.rothReceiverOptimal :=
  MatchingMechanism.rothInstance_isStable_iff μ
```

If the mechanism chooses the first matching, receiver `0` is assigned
proposer `1`. Its true list (best first) is `[2, 1, 0]`. Reporting
`[2, 0, 1]` instead forces every stable outcome of the reported market
to give it a strictly better partner according to that true list.
If the mechanism chooses the second matching, proposer `1` is assigned
receiver `2`. Its true list is `[0, 2, 1]`. Reporting `[0, 1, 2]`
instead forces a strictly better partner. In both cases the gain is from
true rank one to rank zero. The [witness source][stable-incentives] proves
the two gain lemmas by finite decision, so changing which stable outcome
is selected cannot avoid the dilemma. This is a separate concrete witness
for the two-case argument in [Roth (1982), Theorem 3, pp. 622–623][stable-roth],
not a transcription of the preference profile printed there.

For a larger market, add mutually first-choice pairs: every stable
matching must pair each such proposer and receiver together. All the
original agents rank one another above the new agents, preserving the
three-by-three problem; a core agent's misreport can do the same. The next
example covers every market size of at least three, with the mechanism arbitrary:

```lean
open Cslib.Algorithms.Lean.StableMatching in
example {n : ℕ} (hn : 3 ≤ n) (M : MatchingMechanism n) :
    ¬ (M.IsStable ∧ M.IsProposerStrategyProof ∧
      M.IsReceiverStrategyProof) :=
  MatchingMechanism.not_isStable_and_strategyProof_of_le hn M
```

## Why two agents per side are different
%%%
tag := "stable-matching-two"
%%%

For proposer-proposing deferred acceptance a receiver already assigned its
favorite partner cannot gain. In the two-by-two complete-list case, a
receiver assigned its second choice has just one alternative report: swap
its list, ranking the currently assigned proposer first. The old matching
remains stable for the new report. The other proposer must already have
its own first choice (otherwise it and the complaining receiver would
have blocked the old matching). Proposer optimality at the newly reported
profile keeps that other proposer with its first choice, which fixes the
whole matching. The receiver therefore still cannot gain.

The [complete-list proof][stable-threshold] also handles sizes zero and one.
The three guarantees can hold simultaneously at size two:

```lean
open Cslib.Algorithms.Lean.StableMatching in
example :
    (MatchingMechanism.deferredAcceptance (n := 2)).IsStable ∧
    (MatchingMechanism.deferredAcceptance (n := 2)).IsProposerStrategyProof ∧
    (MatchingMechanism.deferredAcceptance (n := 2)).IsReceiverStrategyProof :=
  ⟨MatchingMechanism.isStable_deferredAcceptance,
   MatchingMechanism.isProposerStrategyProof_deferredAcceptance,
   MatchingMechanism.isReceiverStrategyProof_deferredAcceptance_of_le_two
     (by omega)⟩
```

## What if agents can report incomplete preference lists?
%%%
tag := "stable-matching-incomplete"
%%%

Now a participant can declare a partner unacceptable. Matching need not be
perfect. Each agent prefers any acceptable partner to staying unmatched,
and staying unmatched to any unacceptable partner.

Already in Frontier's two-by-two incomplete-list witness, receiver `0`
can benefit by shortening its report from `[1, 0]` to `[1]`.
The checked example reads its partner before and after the report and
compares their ranks on the unchanged profile:

```lean
open Cslib.Algorithms.Lean.StableMatching in
example :
    let I := PartialMatchingMechanism.truncationWitness 2 2
      (by omega) (by omega)
    I.deferredAcceptance.symm 0 = some 0 ∧
    (I.updateRecvPref 0 [1]).deferredAcceptance.symm 0 = some 1 ∧
    I.recvRank 0 (some 1) < I.recvRank 0 (some 0) := by
  decide
```

This example shows a failure of proposer-proposing deferred acceptance.
The stronger [incomplete-list theorem][stable-incomplete] rules out both-side
strategy-proofness for *any* stable mechanism when both sides have at least
two agents:

```lean
open Cslib.Algorithms.Lean.StableMatching in
example {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (M : PartialMatchingMechanism m n) :
    ¬ (M.IsStable ∧ M.IsProposerStrategyProof ∧
      M.IsReceiverStrategyProof) :=
  PartialMatchingMechanism.not_isStable_and_strategyProof hm hn M
```

If either side has at most one agent, deferred acceptance again works for
both. The theorem uses partial matchings and preference scores that
distinguish being unmatched from receiving an unacceptable partner.

These are results about deterministically choosing a matching without
payments, not bounds on the runtime of the algorithm or on coalitional
manipulation. Compare {ref "mechanism-design"}[Truthful Mechanism Design],
which allows payments and uses quasilinear utilities.
The [checked stable-matching tests][stable-tests] and
[threshold tests][stable-incentive-tests] cover the concrete manipulation
and both sides of the size threshold. The examples here apply maintained
theorems or evaluate a maintained witness; the narrative is editorial.

# When is greedy Set Cover not optimal?
%%%
tag := "greedy-set-cover"
%%%

Even when every set costs one, repeatedly choosing the set covering the most
as-yet-uncovered elements can use more sets than necessary. Greedy is not an
exact optimizer. It does, however, have a multiplicative guarantee that depends
on how many elements a comparison set covers.

Suppose six elements, numbered 0 through 5, need to be covered. There are just
three available sets:

* Set 0: 0, 1, 2, 3.
* Set 1: 0, 2, 4.
* Set 2: 1, 3, 5.

Greedy selects set 0 first (four new elements rather than three). Now element 4
requires set 1, and element 5 requires set 2. Thus it uses all three sets, but
sets 1 and 2 alone cover everything. No single set suffices: the optimum is two,
and the actual ratio is 3/2. Reversing the candidate order cannot repair the
first, strictly preferred greedy choice; it only swaps the last two selections.

The following example adapts the maintained [Set Cover tests][set-cover-tests].
`Fin 6` denotes the six elements and `Fin 3` the three set indices. The two
orderings, feasibility of the pair, and lower bound on *every* cover are
finite propositions checked by Lean:

```lean
def greedyCoverSets : Fin 3 → Finset (Fin 6)
  | 0 => {0, 1, 2, 3}
  | 1 => {0, 2, 4}
  | 2 => {1, 3, 5}

open Cslib.Algorithms.Lean.SetCover in
example :
    greedy greedyCoverSets (fun _ => (1 : ℚ)) [0, 1, 2] Finset.univ =
      [0, 1, 2] ∧
    greedy greedyCoverSets (fun _ => (1 : ℚ)) [2, 1, 0] Finset.univ =
      [0, 2, 1] ∧
    (∀ a : Fin 6, ∃ j ∈ ({1, 2} : Finset (Fin 3)),
      a ∈ greedyCoverSets j) ∧
    (∀ C : Finset (Fin 3),
      (∀ a : Fin 6, ∃ j ∈ C, a ∈ greedyCoverSets j) → 2 ≤ C.card) := by
  decide +kernel
```

What if sets have different costs? The same
{name}`Cslib.Algorithms.Lean.SetCover.greedy` function chooses the lowest
*cost per newly covered element*, not the largest set. Change just the cost
of set 0 from one to two. Its initial ratio becomes 2/4, versus 1/3 for sets
1 and 2. With the original candidate order, greedy now chooses 1 and then 2,
and attains the optimal cost of two (at least two sets are needed, and each
costs at least one).

```lean
open Cslib.Algorithms.Lean.SetCover in
example :
    greedy greedyCoverSets (fun j => if j = 0 then (2 : ℚ) else 1)
      [0, 1, 2] Finset.univ = [1, 2] := by
  decide +kernel
```

## Why the harmonic bound holds

For a finite ground set U, assume the candidates cover U and all candidate
weights are nonnegative. Let C be any covering subfamily, of total weight
w(C), whose sets each contain at most d elements of U. Write H(d) for the
harmonic number 1 + 1/2 + ⋯ + 1/d (H(0) = 0).
Then greedy's cost is at most H(d) times w(C). Taking an optimal C gives an
approximation guarantee. Using the maximum size of any candidate set for d
works, but the bound only needs the sizes of sets in C. For our unit-cost
example, C consists of sets 1 and 2, each of size three. The bound is
H(3) · 2 = 11/3, even though candidate 0 has size four.

Here is the concrete specialization of
{name}`Cslib.Algorithms.Lean.SetCover.sum_greedy_le_harmonic_mul`:

```lean
open Cslib.Algorithms.Lean.SetCover in
example :
    ((greedy greedyCoverSets (fun _ => (1 : ℚ))
      [0, 1, 2] Finset.univ).map fun _ => (1 : ℚ)).sum ≤
      (harmonic 3 : ℚ) * ∑ _j ∈ ({1, 2} : Finset (Fin 3)), (1 : ℚ) :=
  sum_greedy_le_harmonic_mul (by decide +kernel) (by decide)
    (fun a _ => by revert a; decide) (by decide)
```

The idea is to charge every newly covered element the chosen set's cost
divided by its number of new elements. Consider a comparison set of weight
w with a > 0 elements still uncovered. While it is available, the cheapest
greedy ratio is at most w/a. If the round covers a - b of those elements,
their charge is bounded by w times (a - b)/a, which is at most
w times (H(a) - H(b)). These differences telescope as the remaining
elements decrease. Summing over the cover accounts for every element's
charge at least once. The proof in
{name}`Cslib.Algorithms.Lean.SetCover.sum_greedy_le_sum_harmonic` goes further:
it sums with nonnegative fractional coefficients whose total on the sets
containing each element is at least one. Its corollary
{name}`Cslib.Algorithms.Lean.SetCover.sum_greedy_le_harmonic_mul_fractional`
therefore also bounds greedy against the cost of a feasible fractional cover,
not just an integral one.

This is the weighted analysis of [Chvátal (1979), pp. 233–234][set-cover-chvatal];
[Williamson and Shmoys (2011), §1.6, Theorems 1.11–1.12][set-cover-textbook]
give the harmonic bounds in terms of ground-set size and maximum candidate
size. For d ≥ 1, H(d) ≤ 1 + ln d; Frontier also proves this logarithmic
cost bound over the reals
({name}`Cslib.Algorithms.Lean.SetCover.sum_greedy_le_one_add_log_mul`).
The fractional theorem combines the charging and dual-bound
steps directly. The pure Lean function has at most |U| selection rounds
({name}`Cslib.Algorithms.Lean.SetCover.length_greedy_le`) and returns a cover
if the input candidates cover U
({name}`Cslib.Algorithms.Lean.SetCover.greedy_covers`). Otherwise it may stop
with elements still uncovered. No machine-level polynomial-time bound for
this greedy implementation is certified by these theorems; see the
[coverage ledger][set-cover-audit].

## How does this connect to NP-completeness?

The {ref "catalogue"}[NP-completeness catalogue] links two encoded decision
problems. Set Cover supplies the ground list explicitly and asks whether
*at most* a binary budget k sets suffice. Karp's Set Covering uses the union
of the listed sets as its ground set. See the [result record][set-cover-karp]
for both statements, reductions, and the independent agent source-check
notes (not human review).

The encoded unweighted optimization problem is itself a special case of the
weighted one: give every set weight one. The candidate positions, feasible
index lists and optimum are preserved. In particular:

```lean
open Cslib.Complexity in
example (S : SetSystem) : S.toWeighted.optCoverWeight = S.optCoverSize :=
  optCoverWeight_toWeighted S
```

{name}`Cslib.Complexity.approxPreservingReducible_setCover_weightedSetCover`
certifies the instance map and identity solution lift in the native
polynomial-time model, with the approximation ratio unchanged on coverable
instances. Consequently a polynomial-time approximation algorithm for
weighted Set Cover with a constant ratio also gives one for unweighted Set
Cover with the same ratio. This is a different guarantee from the pure
greedy cost bound (and from a reduction preserving only yes/no answers).
The assumptions matter: the optimization interface requires coverability,
and the encoded weighted instance uses natural-number weights, whereas the
pure examples above compute with rational numbers. The specialization
{name}`Cslib.Complexity.SetSystem.greedyIndices_length_le_one_add_log`
proves the logarithmic size bound for a coverable system with a nonempty
ground list, using real unit weights; this choice is noncomputable in Lean.

Compare the matching-based algorithm in the
{ref "matching-vertex-cover"}[vertex-cover article], which takes endpoints
of a maximal matching and has a constant
factor-two guarantee. The vertex-cover optimization problem corresponds to
one candidate set of incident edges per vertex, with the graph's edges
as the ground elements. That is a special case of Set Cover, not the same
greedy rule. The
{ref "vertex-cover-gap"}[factor-two gap discussion] explains why approximate
solution quality is not in general a certificate of a decision answer.

# Pure Bisection and a Step-by-Step Correctness Proof
%%%
tag := "algorithms-bisection-pure"
%%%

Before measuring cost, {name}`Cslib.Algorithms.Lean.lowerBound` `t lo hi` writes binary search in
its simplest pure form: given a Boolean test `t : ℕ → Bool` that is `true` on a prefix of
`[lo, hi)` and `false` on the rest, it returns the first index in `[lo, hi)` where `t` turns
`false` (or `hi` if `t` holds everywhere on `[lo, hi)`):

```lean (name := evalSqrt)
-- Integer square root of `50`: last `m` with `m² ≤ 50` is `8 - 1 = 7`.
open Cslib.Algorithms.Lean in
#eval lowerBound (fun m => decide (m * m ≤ 50)) 0 51 - 1
```
```leanOutput evalSqrt
7
```

Let us prove step by step that for any `n : ℕ`, searching `m ↦ decide (m * m ≤ n)` on `[0, n + 2)`
finds the exact transition `k` satisfying `(k - 1) ^ 2 ≤ n < k ^ 2`:

```lean
open Cslib.Algorithms.Lean in
/-- Computing `⌊√n⌋ + 1` via `lowerBound` and verifying both inequalities. -/
theorem isqrt_succ_spec (n : ℕ) :
    let k := lowerBound (fun m => decide (m * m ≤ n)) 0 (n + 2)
    1 ≤ k ∧ (k - 1) * (k - 1) ≤ n ∧ n < k * k := by
  intro k
  -- Step 1: Discharge antitonicity of `m ↦ decide (m * m ≤ n)`.
  have hanti : ∀ m m', 0 ≤ m → m ≤ m' → m' < n + 2 →
      decide (m' * m' ≤ n) = true → decide (m * m ≤ n) = true := by
    intro m m' _ hmm' _ hm'
    simp only [decide_eq_true_eq] at hm' ⊢
    exact (Nat.mul_le_mul hmm' hmm').trans hm'
  -- Step 2: Apply `lowerBound_spec` to get range, left-true and right-false.
  obtain ⟨_, hk_hi, htrue, hfalse⟩ := lowerBound_spec _ hanti
  -- Step 3: Since `0 * 0 ≤ n`, index `0` cannot lie in `[k, n + 2)`.
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hf := hfalse 0 (by omega) (by omega)
    simp at hf
  -- Step 4: Since `(n + 1)² > n`, index `n + 1` cannot be in `[0, k)`.
  have hk_lt : k < n + 2 := by
    by_contra hge
    have ht := htrue (n + 1) (by omega) (by omega)
    simp only [decide_eq_true_eq] at ht
    nlinarith
  -- Step 5: Read `(k - 1)² ≤ n` from `htrue` and `n < k²` from `hfalse`.
  have hlo := htrue (k - 1) (by omega) (by omega)
  have hhi := hfalse k (le_refl k) hk_lt
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_le] at hlo hhi
  exact ⟨hk_pos, hlo, hhi⟩
```

# Exact Query and Comparison Counting with `FreeM`
%%%
tag := "algorithms-query"
%%%

When a theorem is about how many oracle probes or pairwise comparisons an algorithm makes,
`Algorithms/Lean/Query` lifts each probe into the free monad {name}`Cslib.FreeM` `Q`. Pure index
arithmetic uses `pure` and costs nothing; every oracle interaction passes through `FreeM.lift`, so
the interpreter counts the exact probes performed along any execution.

For binary search, {name}`Cslib.Query.ProbeQuery` has one constructor `probe (m : ℕ)`, and
{name}`Cslib.Query.lowerBoundQ` `lo hi : FreeM ProbeQuery ℕ` runs the same bisection as above.
Evaluating it against {name}`Cslib.Query.ProbeQuery.oracleOf` `t` recovers pure
`lowerBound t lo hi` ({name}`Cslib.Query.eval_lowerBoundQ`), while `countQueries` is guaranteed to
be at most `Nat.log 2 (hi - lo) + 1` on every oracle ({name}`Cslib.Query.countQueries_lowerBoundQ_le`):

```lean (name := evalProbes)
open Cslib.Query in
/-- Oracle testing whether `m² ≤ 50`, paired with its exact probe count. -/
def sqOracle : {ι : Type} → ProbeQuery ι → ι :=
  ProbeQuery.oracleOf (fun m => decide (m * m ≤ 50))

open Cslib.Query in
#eval ((lowerBoundQ 0 51).eval sqOracle,
  (lowerBoundQ 0 51).countQueries sqOracle)
```
```leanOutput evalProbes
(8, 6)
```

```lean
open Cslib.Algorithms.Lean Cslib.Query in
section

example (t : ℕ → Bool) (lo hi : ℕ) :
    (lowerBoundQ lo hi).eval (ProbeQuery.oracleOf t) =
      lowerBound t lo hi :=
  eval_lowerBoundQ (ProbeQuery.oracleOf t) lo hi

example (oracle : {ι : Type} → ProbeQuery ι → ι) (lo hi : ℕ) :
    (lowerBoundQ lo hi).countQueries oracle ≤
      Nat.log 2 (hi - lo) + 1 :=
  countQueries_lowerBoundQ_le oracle lo hi

end
```

Comparison-based sorting uses the same mechanism with CSLib's pairwise comparison signature
{name}`Cslib.Query.LEQuery`. Because merging two nonempty lists of lengths `a` and `b` places the
final element without a comparison, {name}`Cslib.Query.mergeSort_countQueries_le_countBound` proves
Knuth's recurrence `C(n) = C(⌈n/2⌉) + C(⌊n/2⌋) + n - 1` ({name}`Cslib.Query.mergeSortCountBound`),
bounded above by `n * ⌈log₂ n⌉`:

```lean
open Cslib.Query in
section

/-- Sorting any 5 elements with merge sort uses at most 8 comparisons. -/
example {α : Type} (oracle : {ι : Type} → LEQuery α ι → ι)
    (xs : List α) (h : xs.length = 5) :
    (mergeSort xs).countQueries oracle ≤ 8 := by
  calc (mergeSort xs).countQueries oracle
      ≤ mergeSortCountBound xs.length :=
        mergeSort_countQueries_le_countBound oracle xs
    _ = mergeSortCountBound 5 := by rw [h]
    _ = 8 := mergeSortCountBound_five

end
```

A `FreeM` bound says nothing about index arithmetic, memory allocation or pointer chasing—and never
pretends to. For machine running time, we move to the Word-RAM.

# Machine-Certified Running Time on the Word-RAM
%%%
tag := "algorithms-wordram"
%%%

In `CslibFrontier.Algorithms.WordRAM`, an algorithm is a finite Word-RAM program operating on
fixed registers and `w`-bit memory words. The word-width predicate {name}`Cslib.WordRAM.Fits` `w n`
states that `n < 2 ^ w`, preventing silent integer overflow, while
{name}`Cslib.WordRAM.ExecWithin` `w code x y T` asserts that executing `code` from machine
state `x` halts in state `y` within at most `T` machine instructions.

For sorted-array binary search,
{name}`Cslib.Algorithms.WordRAM.BinarySearch.LowerBoundInput` packs a search `key : ℕ` and word
array `arr : List ℕ` into initial memory (`mem[0] = |arr| + 1`, `mem[1] = key`, and `arr` across
cells `[2, 2 + |arr|)`). The machine theorem
{name}`Cslib.Algorithms.WordRAM.BinarySearch.lowerBoundCode_exec` connects all three aspects at
once: an exact `13 * (Nat.log 2 |arr| + 1) + 13` instruction bound, agreement of the output cell
with the pure specification `I.result = lowerBound I.ltKey 0 |arr|`, and a frame guarantee
({name}`Cslib.WordRAM.Block.HoldsList`) that the input array in memory is preserved intact:

```lean
open Cslib.WordRAM Cslib.Algorithms.WordRAM.BinarySearch in
example :
    lowerBoundProgram.ComputesListInTime
      (fun _ (I : LowerBoundInput) => I.encode)
      (fun I _ => 13 * (Nat.log 2 I.arr.length + 1) + 14)
      (fun I w => Fits w (I.arr.length + 3))
      (fun I => [I.result]) :=
  lowerBoundProgram_computesListInTime
```

Here is a step-by-step client combining the Word-RAM execution certificate with the pure sortedness
specification {name}`Cslib.Algorithms.WordRAM.BinarySearch.lowerBound_sorted_spec` at word width
`w = 64`:

```lean
open Cslib.WordRAM Cslib.Algorithms.WordRAM.BinarySearch in
/-- End-to-end 64-bit Word-RAM binary search on a sorted array. -/
example (key : ℕ) (arr : List ℕ)
    (hsort : arr.Pairwise (· ≤ ·))
    (hlen : arr.length + 3 < 2 ^ 64) :
    let I : LowerBoundInput := ⟨key, arr⟩
    ∃ y, ExecWithin 64 lowerBoundCode (Data.init I.encode) y
        (13 * (Nat.log 2 arr.length + 1) + 13) ∧
      outputList y.mem (y.regs Reg.out) = [I.result] ∧
      (∀ (i : ℕ) (hi : i < arr.length), I.result ≤ i → key ≤ arr[i]'hi) := by
  intro I
  -- Step 1: Turn the length bound into `Fits 64 (I.arr.length + 3)`.
  have hfit : Fits 64 (I.arr.length + 3) := hlen
  -- Step 2: Run the machine specification to get final state `y` and runtime.
  obtain ⟨y, hexec, hout, _, _, _⟩ := lowerBoundCode_exec I hfit
  -- Step 3: Read the sorted-array postcondition for `I.result`.
  obtain ⟨_, _, hge⟩ := lowerBound_sorted_spec I hsort
  -- Step 4: Assemble the combined machine-and-semantics guarantee.
  exact ⟨y, hexec, hout, hge⟩
```

The same Word-RAM discipline scales across `CslibFrontier.Algorithms.WordRAM` to counting sort,
Kosaraju's strongly connected components, linear-time 2-SAT, Dijkstra's algorithm with binary and
Fibonacci heaps, Aho–Corasick multi-pattern matching, Edmonds–Karp and push-relabel maximum flow,
Hopcroft–Karp bipartite matching, and AKS primality testing—and bridges to Turing-machine
`ComputableInPolyTime` when needed for complexity-class membership.

[stable-roth]: https://web.stanford.edu/~alroth/papers/1982_MOR_EconomicsOfMatching.pdf#page=6
[stable-incentives]: https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontier/Algorithms/Lean/StableMatching/Incentives.lean
[stable-threshold]: https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontier/Algorithms/Lean/StableMatching/RothImpossibility.lean
[stable-incomplete]: https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontier/Algorithms/Lean/StableMatching/Incomplete/Incentives.lean
[stable-tests]: https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontierTests/StableMatching.lean
[stable-incentive-tests]: https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontierTests/StableMatchingIncentivesLattice.lean
[set-cover-tests]: https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontierTests/SetCoverHardness.lean
[set-cover-chvatal]: https://doi.org/10.1287/moor.4.3.233
[set-cover-textbook]: https://designofapproxalgs.com/book.pdf#page=25
[set-cover-audit]: https://github.com/cslib-community/cslib-frontier/blob/main/results/williamson-shmoys-2011.md
[set-cover-karp]: https://www.cslib.io/cslib-frontier/viz/results.html#r=karp-set-cover
