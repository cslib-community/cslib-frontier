/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Log
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Undominated-Strategy Implementation and Iterative Wrapper Mechanisms

This module formalizes Section 12.5 of [Lavi2007] (pp. 321–327, based on Babaioff, Lavi, and
Pavlov 2006): the iterative ascending wrapper mechanism, implementation in undominated strategies,
the known single-minded (`KSM-PROC`) warm-up, and the multi-minded single-value subprocedure
(`1-CA-PROC`).

## Scope and model

We formalize the iterative ascending wrapper framework, proper/improvement/local-approximation
structural lemmas, and game-theoretic core of [Lavi2007] §12.5 over finite player sets `N` and
finite item sets `M` with arbitrary full-history adaptive deterministic strategies:

* **Single-value players** ([Lavi2007], p. 322): a player `(v̄ᵢ, S̄ᵢ)` has scalar value `v̄ᵢ ≥ 1`
  and a nonempty, upward-closed (free-disposal), normalized (`∅ ∉ S̄ᵢ`) collection of desired
  bundles `S̄ᵢ : Set (Finset M)`.
* **Weak dominance and implementation in undominated strategies** (game-theoretic core of
  [Lavi2007], Definition 12.35, p. 321): `WrapperProc.WeaklyDominates` requires both weak
  dominance against every opponent profile and a strict-improvement witness on at least one
  profile (matching `PayoffGame.WeaklyDominatesOn` and `CostGame.IsWeaklyDominatedBy`),
  `WrapperProc.IsUndominated` excludes weakly dominated strategies, and
  `WrapperProc.IsUndominatedImpl` guarantees that every profile of genuinely undominated strategies
  lies in `D` and achieves the `c`-approximation
  (`WrapperProc.IsUndominatedImpl.approx_of_isUndominated`).
  `WrapperProc.VeryWeaklyDominates` and `WrapperProc.IsVeryWeaklyDominatedClassImpl` capture the
  weaker reflexive relation (`∀ σ, u(st) ≤ u(st')`) used in the current intermediate step for
  `1-CA-PROC`.
* **Iterative wrapper & proper procedures** (Definitions 12.36–12.37, Lemma 12.38, pp. 322–323):
  every player starts at bid `vᵢ⁰ = 1` and tentative bundle `sᵢ⁰`; each iteration invokes `PROC`,
  and active nonwinners choose to double (`vᵢ^{j+1} = 2 · vᵢ^j`) or permanently retire
  (`vᵢ^{j+1} = 0`). Under any proper procedure (feasible, Pareto maximal, shrinking-sets), if bids
  never exceed `v_max ≥ 1`, the wrapper terminates in at most `2 ⌊log₂ v_max⌋ + 1` iterations
  (`WrapperProc.termRound_le_of_isProperOn`). Non-terminating profiles (when an out-of-`D` player
  doubles indefinitely) yield the empty zero-payment outcome (`utility = 0`).
* **Local approximation & global reduction** (Definitions 12.39 & 12.42, Claim 12.44, pp. 323–324):
  combining improvement (`∑_{i ∈ W_j} v_i^j ≤ ∑_{i ∈ W_{j+1}} v_i^j`) with `c`-local algorithmic
  approximation and value bounds bounds the optimal welfare of the retired restricted instance `R̄`
  by `2 · J · c · ∑_{i ∈ W_J} v̄ᵢ ≤ 2 · (2 ⌊log₂ v_max⌋ + 1) · c · ∑_{i ∈ W_J} v̄ᵢ`.
* **Known single-minded players (`KSM-PROC`)** (intermediate game-theoretic step toward
  [Lavi2007], Theorem 12.45, pp. 323–324): wrapping any abstract feasible `c`-approximation
  function `alg` for KSM players yields a game-theoretic dominant-strategy implementation
  (`ksmProc_isDominantStrategyImpl_of_alg`) achieving welfare approximation
  `1 + 2 · (2 ⌊log₂ v_max⌋ + 1) · c = O(log(v_max) · c)`.
* **Single-value players (`1-CA-PROC`)** (intermediate step toward [Lavi2007], Theorem 12.51,
  pp. 325–327): `1-CA-PROC` is a `(3 + 2 √m)`-local-approximation (`oneCaProc_isLocalApproxOn`)
  satisfying first-time shrink (`oneCaProc_hasFirstTimeShrinkOn`) with respect to
  `oneCaStrategyClass`, yielding the intermediate very-weak-dominance bound
  `oneCaProc_isVeryWeaklyDominatedClassImpl` with factor
  `1 + 2 · (2 ⌊log₂ v_max⌋ + 1) · (2 ⌊log₂ v_max⌋ + 2) · (3 + 2 √m) = O(log²(v_max) · √m)`.
  This is NOT yet a genuine `IsUndominatedImpl` theorem: with initial bid `vᵢ⁰ = 1`, unit-value
  single-minded players admit the silent strategy as a dominant (hence undominated) strategy
  collapsing social welfare to `1` against `optWelfare = m`
  (`oneCaProc_not_isUndominatedImpl_unit`), and even for `v̄ᵢ > 1`, `oneCaStrategyClass` excludes
  payoff-equivalent strategies on zero-surplus (`v̄ᵢ = 2^k`), unreachable, and forced-loss states.

Both the genuine strict-weak-dominance implementation for `1-CA-PROC` and the machine-model
polynomial running-time and polynomial-time dominance-transition clauses of Definition 12.35
(p. 321) and Theorems 12.45 & 12.51 remain open under issue `#7789`.

## Precision notes on the printed source

1. **Iteration index in Definition 12.42 (p. 324):** The displayed inequality writes
   `OPT(R_j(v^j, S̄)) ≤ c · ∑_{i ∈ W_j} v_i^j`, which vanishes at `j = 0` since `W_0 = ∅`. The proof
   of Lemma 12.47 (p. 325) uses the intended `W_{j+1}` (the winners produced by `PROC` at iteration
   `j`, before players in `R_j` retire); this module uses `W_{j+1}`.
2. **Boundary `v_max = 1` in Claim 12.44 (p. 324) and `1-CA-PROC`:** The printed bound
   `5 · log(v_max) · c` vanishes at `v_max = 1`, whereas `J ≤ 2 ⌊log₂ v_max⌋ + 1` gives the exact
   all-`v_max ≥ 1` factor `2 · (2 ⌊log₂ v_max⌋ + 1) · c` (which is at most `5 · log₂(v_max) · c`
   for `v_max ≥ 4`). However, with initial bid `vᵢ⁰ = 1`, `1-CA-PROC` does NOT implement an
   `O(√m)`-approximation in genuinely undominated strategies when `v̄ᵢ = 1` is allowed
   (`oneCaProc_not_isUndominatedImpl_unit`), because every strategy yields utility `≤ 0` and
   staying silent is a dominant strategy.
3. **Power-of-two ties in Proposition 12.41 (p. 323):** Both "double iff `2 vᵢ^j < v̄ᵢ`"
   (`ksmDominantStrategy`) and "double iff `2 vᵢ^j ≤ v̄ᵢ`" are dominant strategies in `KSM-PROC`
   (yielding utility `0` either way at `2 vᵢ^j = v̄ᵢ`), and both satisfy `v̄ᵢ / 2 ≤ vᵢ^j ≤ v̄ᵢ` upon
   retiring. The biconditional in Proposition 12.41 holds literally for `ksmDominantStrategy`.
4. **Loser-if-silent condition and empty shrinks in `1-CA-PROC` (p. 325):** At `j = 0`, `W_0 = ∅`,
   so a player with `|sᵢ⁰| = m > √m` still loses if silent even though `sᵢ⁰ ∩ (⋃_{k ∈ W_0} s_k) = ∅`
   vacuously. Moreover, a player who already shrank (`|sᵢ^j| ≤ √m`) enters `GREEDY_j` if disjoint
   from `GREEDY_j`. `IsLoserIfSilent` captures the exact condition under which staying silent
   prevents `i` from entering any of `W_cur, M_cur, GREEDY_j`: `v̄ᵢ / 2 ≤ vᵢ^j`,
   `i ∉ W_cur ∪ M_cur ∪ G_cur`, and either `|sᵢ^j| > √m` or `sᵢ^j` intersects all three current
   allocations. Likewise, `1-CA-PROC` requires shrunk bundles to be nonempty (`1 ≤ |b| ≤ √m`),
   ensuring Pareto holds even for out-of-`D` strategies; and `oneCaStrategyClass` requires
   `sᵢ^j ∈ S̄ᵢ` at every iteration (matching p. 327's statement that `sᵢ^J` contains a desired
   bundle, needed in Claim 12.50 when a player first shrinks and retires in the same iteration).
5. **Typo in Theorem 12.51 (p. 327):** The printed theorem writes `O(log²(v_max) · c)` instead of
   `O(log²(v_max) · √m)`; our intermediate step `oneCaProc_isVeryWeaklyDominatedClassImpl` states
   the explicit `O(log²(v_max) · √m)` factor from Lemma 12.47 (`c = 3 + 2 √m`) and Lemma 12.49.

## Main definitions

* `SingleValuePlayer`, `SingleValuePlayer.eval`, `SingleValuePlayer.singleMinded`: single-value
  valuations `(v̄ᵢ, S̄ᵢ)` ([Lavi2007], p. 322).
* `IsFeasibleAlloc`, `welfareOn`, `optWelfareOn`, `optWelfare`: feasible allocations and optimal
  social welfare for single-value instances.
* `WrapperState`, `WrapperProc`, `wrapperState`, `Terminates`, `termRound`, `WrapperProc.alloc`,
  `WrapperProc.payment`, `WrapperProc.utility`, `WrapperProc.socialWelfare`: the iterative wrapper
  (Definition 12.36, p. 322).
* `WrapperProc.WeaklyDominates`, `WrapperProc.IsDominantStrategy`, `WrapperProc.IsUndominated`,
  `WrapperProc.IsUndominatedImpl`, `WrapperProc.IsDominantStrategyImpl`: game-theoretic weak
  dominance (with strict-improvement witness) and implementation in undominated / dominant
  strategies (game-theoretic core of Definition 12.35, p. 321).
* `WrapperProc.VeryWeaklyDominates`, `WrapperProc.IsVeryWeaklyDominatedClassImpl`: reflexive
  very-weak-dominance intermediate-step predicates (not Definition 12.35).
* `WrapperProc.IsProperOn`, `WrapperProc.HasImprovementOn`, `WrapperProc.IsLocalApproxOn`,
  `WrapperProc.HasFirstTimeShrinkOn`: structural wrapper properties (Definitions 12.37, 12.39,
  12.42, 12.48).
* `KsmStrategy`, `ksmProc`, `ksmDominantStrategy`, `ksmDominantSet`: the KSM subprocedure and
  dominant strategy (Definition 12.40, Proposition 12.41, p. 323).
* `OneCaShrinkView`, `OneCaStrategy`, `oneCaProc`, `IsLoserIfSilent`, `oneCaStrategyClass`,
  `dominateOneCaStrategy`: the `1-CA-PROC` subprocedure, canonical strategy set `D`, and
  very-weak-dominance map (Definition 12.46, p. 325).

## Main results

* `WrapperProc.IsDominantStrategy.isUndominated`,
  `WrapperProc.IsUndominatedImpl.mem_of_isUndominated`,
  `WrapperProc.IsUndominatedImpl.approx_of_isUndominated`: soundness of `IsUndominatedImpl` for
  profiles of genuinely undominated strategies.
* `WrapperProc.termRound_le_of_isProperOn`: **Lemma 12.38** ([Lavi2007], p. 323) — `2 ⌊log₂ v_max⌋
  + 1` iteration bound for any proper procedure.
* `WrapperProc.optWelfare_rBar_le`: **Claim 12.44** ([Lavi2007], p. 324) — `2 · J · c` bound on
  `OPT(R̄)` for any `c`-local-approximation.
* `ksmDominantStrategy_isDominant`: **Proposition 12.41** ([Lavi2007], p. 323).
* `ksmProc_isLocalApproxOn`: **Claim 12.43** ([Lavi2007], p. 324).
* `ksmProc_isDominantStrategyImpl_of_alg`: intermediate game-theoretic step toward Theorem 12.45
  ([Lavi2007], p. 324) — dominant-strategy `O(log(v_max) · c)`-approximation for an abstract
  algorithm `alg` (without machine-model polynomial running time; `#7789`).
* `dominateOneCaStrategy_mem`, `dominateOneCaStrategy_veryWeaklyDominates`: intermediate reflexive
  very-weak-dominance step for `oneCaStrategyClass` in `Wrapper + 1-CA-PROC`.
* `oneCaProc_isLocalApproxOn`: **Lemma 12.47** ([Lavi2007], pp. 325–326) — `(3 + 2 √m)`-local
  approximation for `1-CA-PROC` on `oneCaStrategyClass`.
* `WrapperProc.optWelfare_shrunkLosers_le`: **Claim 12.50** ([Lavi2007], p. 326) —
  `OPT(P) ≤ J · OPT(R̄)`.
* `WrapperProc.optWelfare_le_of_firstTimeShrink`: **Lemma 12.49**
  ([Lavi2007], pp. 326–327) — `O(log²(v_max) · c)` global approximation under first-time shrink.
* `oneCaProc_isVeryWeaklyDominatedClassImpl`: intermediate very-weak-dominance step toward
  Theorem 12.51 ([Lavi2007], p. 327) (not genuine `IsUndominatedImpl`; `#7789`).
* `oneCaProc_not_isUndominatedImpl_unit`: impossibility of `c`-approximate `IsUndominatedImpl` for
  `oneCaProc` at `vᵢ = 1` for every `m ≥ 2`, strategy family `D`, and `c < m`.

## References

* [R. Lavi, *Computationally Efficient Approximation Mechanisms*, Chapter 12, §12.5,
  pp. 321–327][Lavi2007]
-/

public section

namespace Cslib.GameTheory.Mechanism.Wrapper

open Finset

/-! ### Single-Value Players and Optimal Social Welfare -/

section SingleValue

/-- A single-value player `(v̄ᵢ, S̄ᵢ)` over item set `M` ([Lavi2007], §12.5, p. 322):
the player assigns value `value ≥ 1` to every bundle in the upward-closed (free-disposal),
normalized (`∅ ∉ desired`), nonempty collection `desired`, and `0` to all other bundles. -/
structure SingleValuePlayer (M : Type*) where
  /-- Scalar value `v̄ᵢ ≥ 1` obtained from any desired bundle. -/
  value : ℝ
  /-- Collection `S̄ᵢ` of desired bundles. -/
  desired : Set (Finset M)
  /-- Value lower bound `v̄ᵢ ≥ 1` ([Lavi2007], p. 322). -/
  one_le_value : 1 ≤ value
  /-- Free disposal / monotonicity: any superset of a desired bundle is desired. -/
  upward_closed : ∀ ⦃s t : Finset M⦄, s ∈ desired → s ⊆ t → t ∈ desired
  /-- Normalization: the empty bundle is not desired (`vᵢ(∅) = 0`). -/
  empty_not_mem : ∅ ∉ desired
  /-- At least one bundle is desired (so `Finset.univ ∈ desired` when `M` is finite). -/
  desired_nonempty : desired.Nonempty

namespace SingleValuePlayer

variable {M : Type*}

private theorem value_pos (p : SingleValuePlayer M) : 0 < p.value :=
  lt_of_lt_of_le zero_lt_one p.one_le_value

theorem nonempty_of_mem {p : SingleValuePlayer M} {s : Finset M} (hs : s ∈ p.desired) :
    s.Nonempty :=
  Finset.ne_empty_iff_nonempty.1 fun h => p.empty_not_mem (h ▸ hs)

theorem univ_mem [Fintype M] (p : SingleValuePlayer M) : Finset.univ ∈ p.desired := by
  obtain ⟨s, hs⟩ := p.desired_nonempty
  exact p.upward_closed hs (Finset.subset_univ s)

/-- Valuation `vᵢ(s) ∈ {0, v̄ᵢ}` induced by a single-value player. -/
@[expose] noncomputable def eval (p : SingleValuePlayer M) (s : Finset M) : ℝ := by
  classical exact if s ∈ p.desired then p.value else 0

theorem eval_of_mem {p : SingleValuePlayer M} {s : Finset M} (hs : s ∈ p.desired) :
    p.eval s = p.value := by
  classical simp only [eval, hs, ↓reduceIte]

theorem eval_of_not_mem {p : SingleValuePlayer M} {s : Finset M} (hs : s ∉ p.desired) :
    p.eval s = 0 := by
  classical simp only [eval, hs, ↓reduceIte]

@[simp]
theorem eval_empty (p : SingleValuePlayer M) : p.eval ∅ = 0 :=
  eval_of_not_mem p.empty_not_mem

theorem eval_nonneg (p : SingleValuePlayer M) (s : Finset M) : 0 ≤ p.eval s := by
  classical simp only [eval]; split_ifs; exacts [p.value_pos.le, le_rfl]

theorem eval_le_value (p : SingleValuePlayer M) (s : Finset M) : p.eval s ≤ p.value := by
  classical simp only [eval]; split_ifs; exacts [le_rfl, p.value_pos.le]

/-- Construct a single-value player representing a single-minded bidder desiring `bundle`
(nonempty) at value `value ≥ 1`. -/
@[expose] def singleMinded (bundle : Finset M) (hbundle : bundle.Nonempty)
    (value : ℝ) (hval : 1 ≤ value) : SingleValuePlayer M where
  value := value
  desired := {s | bundle ⊆ s}
  one_le_value := hval
  upward_closed _ _ hs hst := hs.trans hst
  empty_not_mem h := hbundle.ne_empty (Finset.subset_empty.1 h)
  desired_nonempty := ⟨bundle, Subset.rfl⟩

end SingleValuePlayer

/-- An allocation `alloc : N → Finset M` is feasible if distinct players receive pairwise disjoint
bundles. -/
@[expose] def IsFeasibleAlloc {N M : Type*} (alloc : N → Finset M) : Prop :=
  Pairwise fun i j => Disjoint (alloc i) (alloc j)

/-- Social welfare of allocation `alloc` on player subset `X`, given scalar values `val` and
desired-bundle collections `des`. -/
@[expose] noncomputable def welfareOn {N M : Type*} (X : Finset N) (val : N → ℝ)
    (des : N → Set (Finset M)) (alloc : N → Finset M) : ℝ := by
  classical exact ∑ i ∈ X, if alloc i ∈ des i then val i else 0

private noncomputable def feasibleAllocs (N M : Type*) [Fintype N] [Fintype M] :
    Finset (N → Finset M) := by
  classical exact Finset.univ.filter IsFeasibleAlloc

private theorem feasibleAllocs_nonempty (N M : Type*) [Fintype N] [Fintype M] :
    (feasibleAllocs N M).Nonempty := by
  classical
  refine ⟨fun _ => ∅, Finset.mem_filter.2
    ⟨Finset.mem_univ _, fun _ _ _ => Finset.disjoint_empty_left _⟩⟩

/-- Optimal social welfare `OPT(X, val, des)` over all feasible allocations on player subset `X`
([Lavi2007], §12.5, p. 324). Works uniformly for true players and restricted virtual instances
`R_j(v, S)`. -/
noncomputable def optWelfareOn {N M : Type*} [Fintype N] [Fintype M]
    (X : Finset N) (val : N → ℝ) (des : N → Set (Finset M)) : ℝ :=
  (feasibleAllocs N M).sup' (feasibleAllocs_nonempty N M) (welfareOn X val des)

/-- Optimal social welfare `OPT` for a profile of single-value players. -/
@[expose] noncomputable def optWelfare {N M : Type*} [Fintype N] [Fintype M]
    (players : N → SingleValuePlayer M) : ℝ :=
  optWelfareOn Finset.univ (fun i => (players i).value) (fun i => (players i).desired)

section OptLemmas

variable {N M : Type*} [Fintype N] [Fintype M]

theorem welfareOn_le_optWelfareOn (X : Finset N) (val : N → ℝ) (des : N → Set (Finset M))
    {alloc : N → Finset M} (hfeas : IsFeasibleAlloc alloc) :
    welfareOn X val des alloc ≤ optWelfareOn X val des := by
  classical
  exact Finset.le_sup' (welfareOn X val des)
    (show alloc ∈ feasibleAllocs N M from Finset.mem_filter.2 ⟨Finset.mem_univ alloc, hfeas⟩)

theorem exists_feasibleAlloc_eq_optWelfareOn (X : Finset N) (val : N → ℝ)
    (des : N → Set (Finset M)) :
    ∃ alloc : N → Finset M, IsFeasibleAlloc alloc ∧
      welfareOn X val des alloc = optWelfareOn X val des := by
  classical
  obtain ⟨alloc, halloc, hEq⟩ :=
    Finset.exists_mem_eq_sup' (feasibleAllocs_nonempty N M) (welfareOn X val des)
  exact ⟨alloc, (Finset.mem_filter.1 halloc).2, hEq.symm⟩

private theorem optWelfareOn_le {X : Finset N} {val : N → ℝ} {des : N → Set (Finset M)} {b : ℝ}
    (h : ∀ alloc, IsFeasibleAlloc alloc → welfareOn X val des alloc ≤ b) :
    optWelfareOn X val des ≤ b := by
  classical
  exact Finset.sup'_le _ _ fun alloc halloc => h alloc (Finset.mem_filter.1 halloc).2

private theorem optWelfareOn_mono_val {X : Finset N} {val₁ val₂ : N → ℝ}
    {des : N → Set (Finset M)} (hval : ∀ i ∈ X, val₁ i ≤ val₂ i) :
    optWelfareOn X val₁ des ≤ optWelfareOn X val₂ des :=
  optWelfareOn_le fun alloc hfeas => by
    classical
    exact (Finset.sum_le_sum fun i hi => by split_ifs; exacts [hval i hi, le_rfl]).trans
      (welfareOn_le_optWelfareOn X val₂ des hfeas)

private theorem optWelfareOn_mono_des {X : Finset N} {val : N → ℝ}
    {des₁ des₂ : N → Set (Finset M)} (hval : ∀ i ∈ X, 0 ≤ val i)
    (hdes : ∀ i ∈ X, des₁ i ⊆ des₂ i) :
    optWelfareOn X val des₁ ≤ optWelfareOn X val des₂ :=
  optWelfareOn_le fun alloc hfeas => by
    classical
    refine (Finset.sum_le_sum fun i hi => ?_).trans (welfareOn_le_optWelfareOn X val des₂ hfeas)
    split_ifs with h1 h2
    exacts [le_rfl, (h2 (hdes i hi h1)).elim, hval i hi, le_rfl]

private theorem optWelfareOn_smul {X : Finset N} {val : N → ℝ} {des : N → Set (Finset M)}
    {α : ℝ} (hα : 0 ≤ α) :
    optWelfareOn X (fun i => α * val i) des ≤ α * optWelfareOn X val des :=
  optWelfareOn_le fun alloc hfeas => by
    classical
    have hrew : welfareOn X (fun i => α * val i) des alloc = α * welfareOn X val des alloc := by
      simp only [welfareOn, Finset.mul_sum, mul_ite, mul_zero]
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (welfareOn_le_optWelfareOn X val des hfeas) hα

private theorem optWelfareOn_subset_le {X Y : Finset N} {val : N → ℝ} {des : N → Set (Finset M)}
    (hXY : X ⊆ Y) (hval : ∀ i ∈ Y, 0 ≤ val i) :
    optWelfareOn X val des ≤ optWelfareOn Y val des :=
  optWelfareOn_le fun alloc hfeas => by
    classical
    exact (Finset.sum_le_sum_of_subset_of_nonneg hXY fun i hi _ => by
      split_ifs; exacts [hval i hi, le_rfl]).trans (welfareOn_le_optWelfareOn Y val des hfeas)

private theorem sum_union_le {α β : Type*} [DecidableEq α] [AddCommMonoid β] [PartialOrder β]
    [IsOrderedAddMonoid β] {s t : Finset α} {f : α → β} (hf : ∀ x ∈ s ∪ t, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun x hx => hf x (Finset.mem_union_left _ (Finset.mem_inter.1 hx).1))

private theorem optWelfareOn_union_le [DecidableEq N] {X Y : Finset N} {val : N → ℝ}
    {des : N → Set (Finset M)} (hval : ∀ i ∈ X ∪ Y, 0 ≤ val i) :
    optWelfareOn (X ∪ Y) val des ≤ optWelfareOn X val des + optWelfareOn Y val des :=
  optWelfareOn_le fun alloc hfeas => by
    classical
    exact (sum_union_le fun i hi => by split_ifs; exacts [hval i hi, le_rfl]).trans
      (add_le_add (welfareOn_le_optWelfareOn X val des hfeas)
        (welfareOn_le_optWelfareOn Y val des hfeas))

private theorem optWelfareOn_biUnion_le {ι : Type*} [DecidableEq N] (I : Finset ι)
    (f : ι → Finset N) {val : N → ℝ} {des : N → Set (Finset M)}
    (hval : ∀ t ∈ I, ∀ i ∈ f t, 0 ≤ val i) :
    optWelfareOn (I.biUnion f) val des ≤ ∑ t ∈ I, optWelfareOn (f t) val des := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.biUnion_empty, Finset.sum_empty]
    exact optWelfareOn_le fun _ _ => by simp only [welfareOn, Finset.sum_empty, le_refl]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    refine (optWelfareOn_union_le fun i hi => ?_).trans
      (add_le_add le_rfl (ih fun t ht i hi => hval t (Finset.mem_insert_of_mem ht) i hi))
    rcases Finset.mem_union.1 hi with hfa | hbi
    · exact hval a (Finset.mem_insert_self a s) i hfa
    · obtain ⟨t, ht, hit⟩ := Finset.mem_biUnion.1 hbi
      exact hval t (Finset.mem_insert_of_mem ht) i hit

private theorem optWelfareOn_le_sum {X : Finset N} {val : N → ℝ} {des : N → Set (Finset M)}
    (hval : ∀ i ∈ X, 0 ≤ val i) :
    optWelfareOn X val des ≤ ∑ i ∈ X, val i :=
  optWelfareOn_le fun _ _ => by
    classical exact Finset.sum_le_sum fun i hi => by split_ifs; exacts [le_rfl, hval i hi]

private theorem optWelfareOn_congr_des {X : Finset N} {val : N → ℝ}
    {des₁ des₂ : N → Set (Finset M)} (h : ∀ i ∈ X, des₁ i = des₂ i) :
    optWelfareOn X val des₁ = optWelfareOn X val des₂ := by
  classical
  exact Finset.sup'_congr _ rfl fun _ _ => Finset.sum_congr rfl fun i hi => by rw [h i hi]

end OptLemmas

end SingleValue

/-! ### The Iterative Wrapper and Implementation in Undominated Strategies -/

section WrapperCore

/-- State of the iterative wrapper at iteration `j` ([Lavi2007], Definition 12.36, p. 322).
Bids `val i` are natural numbers (`0` for retired players, powers of `2` for active players). -/
@[ext]
structure WrapperState (N M : Type*) where
  /-- Current bid `v_i^j` (`0` if retired, `2^k` if active). -/
  val : N → ℕ
  /-- Current tentative winning bundle `s_i^j`. -/
  bundle : N → Finset M
  /-- Current tentative winner set `W_j`. -/
  winners : Finset N
  /-- Current permanently retired set `L_j`. -/
  losers : Finset N

/-- A subprocedure plugged into the iterative wrapper ([Lavi2007], Definition 12.36, p. 322),
parameterized by the players' strategy type `Strat`. -/
structure WrapperProc (N M Strat : Type*) where
  /-- Initial tentative bundle `s_i^0` for each player `i`. -/
  initBundle : N → Finset M
  /-- Subprocedure `PROC(v^j, s^j, W_j)`: given the strategy profile `σ`, the list of strictly
  earlier states `past`, and the current state `st`, outputs `(W_{j+1}, s^{j+1})`. -/
  proc : (N → Strat) → List (WrapperState N M) → WrapperState N M → Finset N × (N → Finset M)
  /-- Step-2 doubling decision for player `i` when `i ∉ W_{j+1} ∪ L_j`: `true` doubles `v_i^j`,
  `false` permanently retires `i` (`v_i^{j+1} = 0`). -/
  chooseDouble : Strat → List (WrapperState N M) → WrapperState N M → Finset N →
    (N → Finset M) → Bool

variable {N M Strat : Type*}

/-- Initial wrapper state at `j = 0`: `W_0 = L_0 = ∅`, `v_i^0 = 1`, `s_i^0 = initBundle i`. -/
@[expose] def initState (initBundle : N → Finset M) : WrapperState N M where
  val := fun _ => 1
  bundle := initBundle
  winners := ∅
  losers := ∅

/-- One step of the iterative wrapper (Definition 12.36, p. 322). Once `W_j ∪ L_j = univ`, the
state remains stationary. -/
@[expose] def wrapperNext [Fintype N] [DecidableEq N] (P : WrapperProc N M Strat)
    (σ : N → Strat) (past : List (WrapperState N M)) (st : WrapperState N M) :
    WrapperState N M :=
  if st.winners ∪ st.losers = Finset.univ then st
  else
    let res := P.proc σ past st
    let W' := res.1
    let s' := res.2
    let v' : N → ℕ := fun i =>
      if i ∈ W' ∪ st.losers then st.val i
      else if P.chooseDouble (σ i) past st W' s' then 2 * st.val i else 0
    let L' : Finset N := Finset.univ.filter fun i => v' i = 0
    ⟨v', s', W', L'⟩

/-- Execute `j` iterations of the wrapper, returning `(state_j, past_states)`. -/
@[expose] def wrapperRunHist [Fintype N] [DecidableEq N] (P : WrapperProc N M Strat)
    (σ : N → Strat) : ℕ → WrapperState N M × List (WrapperState N M)
  | 0 => (initState P.initBundle, [])
  | j + 1 =>
    let cur := wrapperRunHist P σ j
    (wrapperNext P σ cur.2 cur.1, cur.1 :: cur.2)

/-- Wrapper state at iteration `j`. -/
@[expose] def wrapperState [Fintype N] [DecidableEq N] (P : WrapperProc N M Strat)
    (σ : N → Strat) (j : ℕ) : WrapperState N M :=
  (wrapperRunHist P σ j).1

/-- The wrapper has terminated by iteration `j`: `W_j ∪ L_j = univ`. -/
@[expose] def TerminatedAt [Fintype N] [DecidableEq N] (P : WrapperProc N M Strat)
    (σ : N → Strat) (j : ℕ) : Prop :=
  (wrapperState P σ j).winners ∪ (wrapperState P σ j).losers = Finset.univ

/-- The wrapper terminates in finitely many iterations under strategy profile `σ`. -/
@[expose] def Terminates [Fintype N] [DecidableEq N] (P : WrapperProc N M Strat)
    (σ : N → Strat) : Prop :=
  ∃ j, TerminatedAt P σ j

/-- The first termination iteration `J` (or `0` if the wrapper does not terminate). -/
@[expose] noncomputable def termRound [Fintype N] [DecidableEq N] (P : WrapperProc N M Strat)
    (σ : N → Strat) : ℕ := by
  classical exact if h : Terminates P σ then Nat.find h else 0

namespace WrapperProc

variable [Fintype N] [DecidableEq N]

/-- Final bundle allocation produced by the wrapper (Definition 12.36, p. 322): winners `i ∈ W_J`
receive `s_i^J`, all others receive `∅`; non-terminating profiles yield `∅`. -/
@[expose] noncomputable def alloc (P : WrapperProc N M Strat) (σ : N → Strat) (i : N) : Finset M :=
  by
    classical
    exact if Terminates P σ then
      let stJ := wrapperState P σ (termRound P σ)
      if i ∈ stJ.winners then stJ.bundle i else ∅
    else ∅

/-- Final payment charged by the wrapper (Definition 12.36, p. 322): winners `i ∈ W_J` pay `v_i^J`,
all others pay `0`; non-terminating profiles charge `0`. -/
@[expose] noncomputable def payment (P : WrapperProc N M Strat) (σ : N → Strat) (i : N) : ℝ :=
  by
    classical
    exact if Terminates P σ then
      let stJ := wrapperState P σ (termRound P σ)
      if i ∈ stJ.winners then (stJ.val i : ℝ) else 0
    else 0

/-- Quasilinear utility of player `i` with true single-value valuation `p` under profile `σ`. -/
@[expose] noncomputable def utility (P : WrapperProc N M Strat) (σ : N → Strat)
    (p : SingleValuePlayer M) (i : N) : ℝ :=
  p.eval (P.alloc σ i) - P.payment σ i

/-- Total realized social welfare `∑ i, v_i(alloc i)` under profile `σ`. -/
@[expose] noncomputable def socialWelfare (P : WrapperProc N M Strat) (σ : N → Strat)
    (players : N → SingleValuePlayer M) : ℝ :=
  ∑ i : N, (players i).eval (P.alloc σ i)

/-- Strategy `st'` *very weakly dominates* `st` for player `i` with true valuation `p`: against
every opponent strategy profile `σ`, `st'` yields at least as much utility as `st`. Unlike
`WeaklyDominates`, this relation is reflexive and does not require a strict-improvement witness,
so it does not rule out payoff-equivalent genuinely undominated strategies. -/
@[expose] def VeryWeaklyDominates (P : WrapperProc N M Strat) (p : SingleValuePlayer M)
    (i : N) (st' st : Strat) : Prop :=
  ∀ σ : N → Strat, P.utility (Function.update σ i st) p i ≤
    P.utility (Function.update σ i st') p i

/-- Strategy `st'` *weakly dominates* `st` for player `i` with true valuation `p`
([Lavi2007], §12.5, p. 321; cf. `PayoffGame.WeaklyDominatesOn` and
`CostGame.IsWeaklyDominatedBy`): against every opponent strategy profile `σ`, `st'` yields at
least as much utility as `st`, and against at least one opponent profile `σ`, `st'` yields
strictly more utility than `st`. -/
@[expose] def WeaklyDominates (P : WrapperProc N M Strat) (p : SingleValuePlayer M)
    (i : N) (st' st : Strat) : Prop :=
  (∀ σ : N → Strat, P.utility (Function.update σ i st) p i ≤
    P.utility (Function.update σ i st') p i) ∧
  (∃ σ : N → Strat, P.utility (Function.update σ i st) p i <
    P.utility (Function.update σ i st') p i)

/-- Strategy `stStar` is a *(weakly) dominant strategy* for player `i` with valuation `p`: against
every alternative strategy `st` and every opponent strategy profile `σ`, `stStar` yields at least
as much utility as `st`. -/
@[expose] def IsDominantStrategy (P : WrapperProc N M Strat) (p : SingleValuePlayer M)
    (i : N) (stStar : Strat) : Prop :=
  ∀ (st : Strat) (σ : N → Strat), P.utility (Function.update σ i st) p i ≤
    P.utility (Function.update σ i stStar) p i

/-- Strategy `st` is *undominated* for player `i` with valuation `p` if no strategy `st'` weakly
dominates `st` (with a strict-improvement witness). -/
@[expose] def IsUndominated (P : WrapperProc N M Strat) (p : SingleValuePlayer M)
    (i : N) (st : Strat) : Prop :=
  ¬ ∃ st' : Strat, P.WeaklyDominates p i st' st

/-- Every dominant strategy is genuinely undominated. -/
theorem IsDominantStrategy.isUndominated {P : WrapperProc N M Strat}
    {p : SingleValuePlayer M} {i : N} {stStar : Strat}
    (hdom : P.IsDominantStrategy p i stStar) : P.IsUndominated p i stStar := by
  rintro ⟨st', _, σ, hlt⟩
  exact (hdom st' σ).not_gt hlt

/-- **Game-theoretic implementation of a `c`-approximation in undominated strategies**
(game-theoretic core of [Lavi2007], Definition 12.35, p. 321): there exists a strategy family `D`
such that (i) every profile in `D` terminates in a feasible allocation attaining a
`c`-approximation to `optWelfare`, and (ii) every strategy `st ∉ D i` of player `i` is weakly
dominated (with a strict-improvement witness) by some strategy `st' ∈ D i`.
Machine-model polynomial running time and polynomial-time dominance transitions are outside this
predicate and tracked under `#7789`. -/
@[expose] def IsUndominatedImpl [Fintype M] (P : WrapperProc N M Strat)
    (players : N → SingleValuePlayer M) (D : N → Set Strat) (c : ℝ) : Prop :=
  (∀ σ : N → Strat, (∀ i, σ i ∈ D i) →
    Terminates P σ ∧ IsFeasibleAlloc (P.alloc σ) ∧
      optWelfare players ≤ c * P.socialWelfare σ players) ∧
  (∀ (i : N) (st : Strat), st ∉ D i →
    ∃ st' ∈ D i, P.WeaklyDominates (players i) i st' st)

/-- Soundness of `IsUndominatedImpl` (membership): every genuinely undominated strategy of player
`i` lies in `D i`. -/
theorem IsUndominatedImpl.mem_of_isUndominated [Fintype M] {P : WrapperProc N M Strat}
    {players : N → SingleValuePlayer M} {D : N → Set Strat} {c : ℝ}
    (himpl : P.IsUndominatedImpl players D c) {i : N} {st : Strat}
    (hund : P.IsUndominated (players i) i st) : st ∈ D i := by
  by_contra hnot
  obtain ⟨st', _, hdom⟩ := himpl.2 i st hnot
  exact hund ⟨st', hdom⟩

/-- Soundness of `IsUndominatedImpl` (approximation): every profile of genuinely undominated
strategies terminates in a feasible allocation attaining a `c`-approximation to `optWelfare`. -/
theorem IsUndominatedImpl.approx_of_isUndominated [Fintype M] {P : WrapperProc N M Strat}
    {players : N → SingleValuePlayer M} {D : N → Set Strat} {c : ℝ}
    (himpl : P.IsUndominatedImpl players D c) {σ : N → Strat}
    (hund : ∀ i, P.IsUndominated (players i) i (σ i)) :
    Terminates P σ ∧ IsFeasibleAlloc (P.alloc σ) ∧
      optWelfare players ≤ c * P.socialWelfare σ players :=
  himpl.1 σ fun i => himpl.mem_of_isUndominated (hund i)

/-- **Intermediate step: approximation on a very-weakly-dominating strategy class** (NOT
[Lavi2007], Definition 12.35): (i) every profile in `D` terminates in a feasible allocation
attaining a `c`-approximation to `optWelfare`, and (ii) every strategy of player `i` is very
weakly dominated (`∀ σ, u(st) ≤ u(st')`, without a strict-improvement witness) by some strategy in
`D i`. Because `VeryWeaklyDominates` is reflexive, this predicate does NOT rule out genuinely
undominated strategies outside `D` or establish welfare approximation on all undominated profiles
(tracked under `#7789`). -/
@[expose] def IsVeryWeaklyDominatedClassImpl [Fintype M] (P : WrapperProc N M Strat)
    (players : N → SingleValuePlayer M) (D : N → Set Strat) (c : ℝ) : Prop :=
  (∀ σ : N → Strat, (∀ i, σ i ∈ D i) →
    Terminates P σ ∧ IsFeasibleAlloc (P.alloc σ) ∧
      optWelfare players ≤ c * P.socialWelfare σ players) ∧
  (∀ (i : N) (st : Strat), ∃ st' ∈ D i, P.VeryWeaklyDominates (players i) i st' st)

/-- **Game-theoretic dominant-strategy implementation of a `c`-approximation** (game-theoretic
core of [Lavi2007], Theorem 12.45, p. 324): `σStar i` is a dominant strategy for every player `i`,
and the profile `σStar` terminates in a feasible allocation attaining a `c`-approximation to
`optWelfare`. Machine-model polynomial running time is outside this predicate and tracked under
`#7789`. -/
@[expose] def IsDominantStrategyImpl [Fintype M] (P : WrapperProc N M Strat)
    (players : N → SingleValuePlayer M) (σStar : N → Strat) (c : ℝ) : Prop :=
  (∀ i, P.IsDominantStrategy (players i) i (σStar i)) ∧
  Terminates P σStar ∧
  IsFeasibleAlloc (P.alloc σStar) ∧
  optWelfare players ≤ c * P.socialWelfare σStar players

/-- **Proper procedure** along strategy profile `σ` ([Lavi2007], Definition 12.37, p. 322):
at every active iteration `j` (`¬ TerminatedAt P σ j`), `PROC` outputs a feasible winner set
`W_{j+1}` disjoint from `L_j` satisfying (1) Pareto maximality and (2) shrinking-sets. -/
@[expose] def IsProperOn (P : WrapperProc N M Strat) (σ : N → Strat) : Prop :=
  ∀ j : ℕ, ¬ TerminatedAt P σ j →
    let cur := wrapperRunHist P σ j
    let res := P.proc σ cur.2 cur.1
    (res.1 : Set N).PairwiseDisjoint res.2 ∧
    Disjoint res.1 cur.1.losers ∧
    (∀ i, i ∉ res.1 ∪ cur.1.losers → ∃ l ∈ res.1, ¬ Disjoint (res.2 i) (res.2 l)) ∧
    (∀ i, res.2 i ⊆ cur.1.bundle i)

/-- **Improvement property** along strategy profile `σ` ([Lavi2007], Definition 12.39, p. 323):
`∑_{i ∈ W_j} v_i^j ≤ ∑_{i ∈ W_{j+1}} v_i^j` at every active iteration `j`. -/
@[expose] def HasImprovementOn (P : WrapperProc N M Strat) (σ : N → Strat) : Prop :=
  ∀ j : ℕ, ¬ TerminatedAt P σ j →
    let cur := wrapperRunHist P σ j
    ∑ i ∈ cur.1.winners, cur.1.val i ≤ ∑ i ∈ (P.proc σ cur.2 cur.1).1, cur.1.val i

/-- **First-time shrink property** along strategy profile `σ` ([Lavi2007], Definition 12.48,
p. 326): any two distinct players who shrink from size `m` to `< m` in the same iteration `j`
have disjoint new bundles `s_{i₁}^{j+1}` and `s_{i₂}^{j+1}`. -/
@[expose] def HasFirstTimeShrinkOn [Fintype M] (P : WrapperProc N M Strat)
    (σ : N → Strat) : Prop :=
  ∀ j : ℕ, ¬ TerminatedAt P σ j →
    ∀ ⦃i₁ i₂ : N⦄, i₁ ≠ i₂ →
      ((wrapperState P σ j).bundle i₁).card = Fintype.card M →
      ((wrapperState P σ (j + 1)).bundle i₁).card < Fintype.card M →
      ((wrapperState P σ j).bundle i₂).card = Fintype.card M →
      ((wrapperState P σ (j + 1)).bundle i₂).card < Fintype.card M →
      Disjoint ((wrapperState P σ (j + 1)).bundle i₁) ((wrapperState P σ (j + 1)).bundle i₂)

end WrapperProc

end WrapperCore

variable {N M Strat : Type*}

/-! ### Basic Wrapper Invariants and Lemma 12.38 -/

section WrapperInvariants

variable [Fintype N] [DecidableEq N]

private theorem wrapperState_zero (P : WrapperProc N M Strat) (σ : N → Strat) :
    wrapperState P σ 0 = initState P.initBundle := rfl

private theorem wrapperState_succ_of_terminatedAt {P : WrapperProc N M Strat} {σ : N → Strat}
    {j : ℕ} (h : TerminatedAt P σ j) :
    wrapperState P σ (j + 1) = wrapperState P σ j := by
  simp only [wrapperState, wrapperRunHist, wrapperNext, TerminatedAt] at h ⊢
  simp only [h, ↓reduceIte]

private theorem wrapperState_succ_winners {P : WrapperProc N M Strat} {σ : N → Strat} {j : ℕ}
    (hnotT : ¬ TerminatedAt P σ j) :
    (wrapperState P σ (j + 1)).winners =
      (P.proc σ (wrapperRunHist P σ j).2 (wrapperRunHist P σ j).1).1 := by
  simp only [wrapperState, wrapperRunHist, wrapperNext, TerminatedAt] at hnotT ⊢
  simp only [hnotT, ↓reduceIte]

private theorem wrapperState_succ_bundle {P : WrapperProc N M Strat} {σ : N → Strat} {j : ℕ}
    (hnotT : ¬ TerminatedAt P σ j) :
    (wrapperState P σ (j + 1)).bundle =
      (P.proc σ (wrapperRunHist P σ j).2 (wrapperRunHist P σ j).1).2 := by
  simp only [wrapperState, wrapperRunHist, wrapperNext, TerminatedAt] at hnotT ⊢
  simp only [hnotT, ↓reduceIte]

private theorem wrapperState_succ_val {P : WrapperProc N M Strat} {σ : N → Strat} {j : ℕ}
    (hnotT : ¬ TerminatedAt P σ j) (i : N) :
    let cur := wrapperRunHist P σ j
    let res := P.proc σ cur.2 cur.1
    (wrapperState P σ (j + 1)).val i =
      if i ∈ res.1 ∪ cur.1.losers then cur.1.val i
      else if P.chooseDouble (σ i) cur.2 cur.1 res.1 res.2 then 2 * cur.1.val i else 0 := by
  simp only [wrapperState, wrapperRunHist, wrapperNext, TerminatedAt] at hnotT ⊢
  simp only [hnotT, ↓reduceIte]

private theorem wrapperState_succ_val_of_mem {P : WrapperProc N M Strat} {σ : N → Strat} {j : ℕ}
    (hnotT : ¬ TerminatedAt P σ j) {i : N}
    (hi : i ∈ (P.proc σ (wrapperRunHist P σ j).2 (wrapperRunHist P σ j).1).1 ∪
      (wrapperState P σ j).losers) :
    (wrapperState P σ (j + 1)).val i = (wrapperState P σ j).val i :=
  (wrapperState_succ_val hnotT i).trans (ite_eq_left hi)

private theorem wrapperState_succ_val_of_notMem {P : WrapperProc N M Strat} {σ : N → Strat}
    {j : ℕ} (hnotT : ¬ TerminatedAt P σ j) {i : N}
    (hi : i ∉ (P.proc σ (wrapperRunHist P σ j).2 (wrapperRunHist P σ j).1).1 ∪
      (wrapperState P σ j).losers) :
    let cur := wrapperRunHist P σ j
    let res := P.proc σ cur.2 cur.1
    (wrapperState P σ (j + 1)).val i =
      if P.chooseDouble (σ i) cur.2 cur.1 res.1 res.2 then 2 * cur.1.val i else 0 :=
  (wrapperState_succ_val hnotT i).trans (ite_eq_right hi)

private theorem wrapperNext_congr {P : WrapperProc N M Strat} {σ₁ σ₂ : N → Strat}
    {past : List (WrapperState N M)} {st : WrapperState N M}
    (hproc : P.proc σ₁ past st = P.proc σ₂ past st)
    (hch : ∀ k, k ∉ (P.proc σ₁ past st).1 ∪ st.losers →
      P.chooseDouble (σ₁ k) past st (P.proc σ₁ past st).1 (P.proc σ₁ past st).2 =
      P.chooseDouble (σ₂ k) past st (P.proc σ₂ past st).1 (P.proc σ₂ past st).2) :
    wrapperNext P σ₁ past st = wrapperNext P σ₂ past st := by
  simp only [wrapperNext]
  split_ifs
  · rfl
  · rw [← hproc] at hch
    simp only [← hproc]
    refine congrArg
      (fun v' => WrapperState.mk v' (P.proc σ₁ past st).2 (P.proc σ₁ past st).1
        (Finset.univ.filter fun i => v' i = 0))
      (funext fun k => ?_)
    by_cases hm : k ∈ (P.proc σ₁ past st).1 ∪ st.losers
    · simp only [hm, ↓reduceIte]
    · simp only [hm, ↓reduceIte, hch k hm]

private theorem wrapperState_eq_of_terminatedAt_le {P : WrapperProc N M Strat} {σ : N → Strat}
    {j k : ℕ} (h : TerminatedAt P σ j) (hjk : j ≤ k) :
    wrapperState P σ k = wrapperState P σ j := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [wrapperState_succ_of_terminatedAt (by simpa only [TerminatedAt, ih] using h), ih]

private theorem terminatedAt_mono {P : WrapperProc N M Strat} {σ : N → Strat} {j k : ℕ}
    (h : TerminatedAt P σ j) (hjk : j ≤ k) : TerminatedAt P σ k := by
  simp only [TerminatedAt, wrapperState_eq_of_terminatedAt_le h hjk]
  exact h

theorem termRound_spec {P : WrapperProc N M Strat} {σ : N → Strat} (h : Terminates P σ) :
    TerminatedAt P σ (termRound P σ) := by
  classical
  simp only [termRound, h, ↓reduceDIte]
  exact Nat.find_spec h

theorem termRound_le_of_terminatedAt {P : WrapperProc N M Strat} {σ : N → Strat} {j : ℕ}
    (h : TerminatedAt P σ j) : termRound P σ ≤ j := by
  classical
  have hT : Terminates P σ := ⟨j, h⟩
  simp only [termRound, hT, ↓reduceDIte]
  exact Nat.find_min' hT h

private theorem not_terminatedAt_of_lt_termRound {P : WrapperProc N M Strat} {σ : N → Strat}
    {j : ℕ} (h : j < termRound P σ) : ¬ TerminatedAt P σ j := fun ht =>
  not_le_of_gt h (termRound_le_of_terminatedAt ht)

theorem wrapperState_termRound_eq {P : WrapperProc N M Strat} {σ : N → Strat} {K : ℕ}
    (h : TerminatedAt P σ K) :
    wrapperState P σ (termRound P σ) = wrapperState P σ K :=
  (wrapperState_eq_of_terminatedAt_le (termRound_spec ⟨K, h⟩)
    (termRound_le_of_terminatedAt h)).symm

private theorem mem_losers_iff_val_eq_zero (P : WrapperProc N M Strat) (σ : N → Strat)
    (j : ℕ) (i : N) :
    i ∈ (wrapperState P σ j).losers ↔ (wrapperState P σ j).val i = 0 := by
  induction j with
  | zero =>
    simp only [wrapperState_zero, initState, Finset.notMem_empty, one_ne_zero]
  | succ j ih =>
    by_cases ht : TerminatedAt P σ j
    · rw [wrapperState_succ_of_terminatedAt ht]
      exact ih
    · simp only [wrapperState, wrapperRunHist, wrapperNext, TerminatedAt] at ht ⊢
      simp only [ht, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Winners chosen by the procedure that avoid the current losers keep their bids, so they also
avoid the next losers. -/
private theorem disjoint_succ_winners_losers {P : WrapperProc N M Strat} {σ : N → Strat} {j : ℕ}
    (hnotT : ¬ TerminatedAt P σ j)
    (hdisj : Disjoint (P.proc σ (wrapperRunHist P σ j).2 (wrapperRunHist P σ j).1).1
      (wrapperState P σ j).losers) :
    Disjoint (wrapperState P σ (j + 1)).winners (wrapperState P σ (j + 1)).losers := by
  rw [wrapperState_succ_winners hnotT, Finset.disjoint_left]
  intro i hiW hiL
  rw [mem_losers_iff_val_eq_zero,
    wrapperState_succ_val_of_mem hnotT (Finset.mem_union_left _ hiW)] at hiL
  exact Finset.disjoint_left.1 hdisj hiW ((mem_losers_iff_val_eq_zero P σ j i).2 hiL)

private theorem losers_subset_succ (P : WrapperProc N M Strat) (σ : N → Strat) (j : ℕ) :
    (wrapperState P σ j).losers ⊆ (wrapperState P σ (j + 1)).losers := by
  intro i hi
  by_cases ht : TerminatedAt P σ j
  · rwa [wrapperState_succ_of_terminatedAt ht]
  · rw [mem_losers_iff_val_eq_zero,
      wrapperState_succ_val_of_mem ht (Finset.mem_union_right _ hi)]
    exact (mem_losers_iff_val_eq_zero P σ j i).1 hi

private theorem losers_mono (P : WrapperProc N M Strat) (σ : N → Strat) {j k : ℕ} (hjk : j ≤ k) :
    (wrapperState P σ j).losers ⊆ (wrapperState P σ k).losers := by
  induction k, hjk using Nat.le_induction with
  | base => exact Subset.rfl
  | succ m _ ih => exact ih.trans (losers_subset_succ P σ m)

private theorem val_mono_of_not_mem_losers (P : WrapperProc N M Strat) (σ : N → Strat)
    {j k : ℕ} (hjk : j ≤ k) {i : N} (hi : i ∉ (wrapperState P σ k).losers) :
    (wrapperState P σ j).val i ≤ (wrapperState P σ k).val i := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    refine (ih fun h => hi (losers_subset_succ P σ m h)).trans ?_
    by_cases ht : TerminatedAt P σ m
    · rw [wrapperState_succ_of_terminatedAt ht]
    · have hnz : (wrapperState P σ (m + 1)).val i ≠ 0 :=
        mt (mem_losers_iff_val_eq_zero P σ (m + 1) i).2 hi
      rw [wrapperState_succ_val ht i] at hnz ⊢
      dsimp only [wrapperState]
      split_ifs at hnz ⊢
      · exact le_rfl
      · omega
      · exact absurd rfl hnz

private theorem bundle_subset_succ_of_isProperOn {P : WrapperProc N M Strat} {σ : N → Strat}
    (hproper : P.IsProperOn σ) (j : ℕ) (i : N) :
    (wrapperState P σ (j + 1)).bundle i ⊆ (wrapperState P σ j).bundle i := by
  by_cases ht : TerminatedAt P σ j
  · rw [wrapperState_succ_of_terminatedAt ht]
  · rw [wrapperState_succ_bundle ht]
    exact (hproper j ht).2.2.2 i

private theorem bundle_subset_of_isProperOn {P : WrapperProc N M Strat} {σ : N → Strat}
    (hproper : P.IsProperOn σ) {j k : ℕ} (hjk : j ≤ k) (i : N) :
    (wrapperState P σ k).bundle i ⊆ (wrapperState P σ j).bundle i := by
  induction k, hjk using Nat.le_induction with
  | base => exact Subset.rfl
  | succ m _ ih => exact (bundle_subset_succ_of_isProperOn hproper m i).trans ih

private theorem disjoint_winners_losers_of_isProperOn {P : WrapperProc N M Strat} {σ : N → Strat}
    (hproper : P.IsProperOn σ) (j : ℕ) :
    Disjoint (wrapperState P σ j).winners (wrapperState P σ j).losers := by
  induction j with
  | zero => exact Finset.disjoint_empty_left _
  | succ j ih =>
    by_cases ht : TerminatedAt P σ j
    · rwa [wrapperState_succ_of_terminatedAt ht]
    · exact disjoint_succ_winners_losers ht (hproper j ht).2.1

private theorem winners_pairwiseDisjoint_of_isProperOn {P : WrapperProc N M Strat} {σ : N → Strat}
    (hproper : P.IsProperOn σ) (j : ℕ) :
    ((wrapperState P σ j).winners : Set N).PairwiseDisjoint (wrapperState P σ j).bundle := by
  induction j with
  | zero => simp only [wrapperState_zero, initState, Finset.coe_empty, Set.pairwiseDisjoint_empty]
  | succ j ih =>
    by_cases ht : TerminatedAt P σ j
    · rwa [wrapperState_succ_of_terminatedAt ht]
    · rw [wrapperState_succ_winners ht, wrapperState_succ_bundle ht]
      exact (hproper j ht).1

theorem WrapperProc.isFeasibleAlloc_of_isProperOn {P : WrapperProc N M Strat} {σ : N → Strat}
    (hproper : P.IsProperOn σ) : IsFeasibleAlloc (P.alloc σ) := by
  classical
  intro i₁ i₂ hne
  simp only [WrapperProc.alloc]
  split_ifs with hT h1 h2
  · exact winners_pairwiseDisjoint_of_isProperOn hproper (termRound P σ) h1 h2 hne
  all_goals simp only [Finset.disjoint_empty_left, Finset.disjoint_empty_right]

/-- If player `i`'s doubling rule never doubles strictly above `v` (`1 ≤ v`), then player `i`'s
wrapper bid stays at most `v` at every iteration. -/
private theorem val_le_of_not_double_above {P : WrapperProc N M Strat} {σ : N → Strat}
    {i : N} {v : ℝ} (hv : 1 ≤ v)
    (hno : ∀ past st W' s',
      v < 2 * (st.val i : ℝ) → P.chooseDouble (σ i) past st W' s' = false) (j : ℕ) :
    ((wrapperState P σ j).val i : ℝ) ≤ v := by
  induction j with
  | zero => simpa only [wrapperState_zero, initState, Nat.cast_one] using hv
  | succ j ih =>
    by_cases ht : TerminatedAt P σ j
    · rwa [wrapperState_succ_of_terminatedAt ht]
    · rw [wrapperState_succ_val ht i]
      split_ifs with h1 h2
      · exact ih
      · by_contra hgt
        exact Bool.false_ne_true
          ((hno _ _ _ _ (by push_cast at hgt; linarith)).symm.trans h2)
      · simp only [Nat.cast_zero]; linarith

/-- If player `i` always keeps a desired bundle and never bids above `p.value`, her wrapper
utility is nonnegative. -/
private theorem utility_nonneg_of_desired_of_val_le {P : WrapperProc N M Strat} {σ : N → Strat}
    (p : SingleValuePlayer M) {i : N}
    (hdes : ∀ j, (wrapperState P σ j).bundle i ∈ p.desired)
    (hval : ∀ j, ((wrapperState P σ j).val i : ℝ) ≤ p.value) :
    0 ≤ P.utility σ p i := by
  classical
  simp only [WrapperProc.utility, WrapperProc.alloc, WrapperProc.payment]
  split_ifs with hT hW
  · rw [p.eval_of_mem (hdes (termRound P σ))]
    linarith [hval (termRound P σ)]
  all_goals simp only [SingleValuePlayer.eval_empty, sub_zero, le_refl]

/-- Two strategy profiles producing identical wrapper histories yield identical utility for every
player. -/
private theorem utility_eq_of_wrapperRunHist_eq {P : WrapperProc N M Strat} {σ₁ σ₂ : N → Strat}
    (p : SingleValuePlayer M) (i : N) (heq : ∀ j, wrapperRunHist P σ₁ j = wrapperRunHist P σ₂ j) :
    P.utility σ₁ p i = P.utility σ₂ p i := by
  have hst : ∀ j, wrapperState P σ₁ j = wrapperState P σ₂ j := fun j => congrArg Prod.fst (heq j)
  have hTeq : Terminates P σ₁ ↔ Terminates P σ₂ := by simp only [Terminates, TerminatedAt, hst]
  have hreq : termRound P σ₁ = termRound P σ₂ := by
    classical
    simp only [termRound, hTeq]
    split_ifs with hT
    · exact le_antisymm
        (Nat.find_min' (hTeq.2 hT) (by simpa only [TerminatedAt, hst] using Nat.find_spec hT))
        (Nat.find_min' hT (by simpa only [TerminatedAt, ← hst] using Nat.find_spec (hTeq.2 hT)))
    · rfl
  classical
  simp only [WrapperProc.utility, WrapperProc.alloc, WrapperProc.payment, hTeq, hreq, hst]

/-- If two strategy profiles have different wrapper histories, there is a first iteration `j` where
they agree at `j` (not yet terminated) and diverge at `j + 1`. -/
private theorem exists_first_wrapperRunHist_ne {P : WrapperProc N M Strat} {σ₁ σ₂ : N → Strat}
    (hne : ¬ ∀ j, wrapperRunHist P σ₁ j = wrapperRunHist P σ₂ j) :
    ∃ j, wrapperRunHist P σ₁ j = wrapperRunHist P σ₂ j ∧
      wrapperRunHist P σ₁ (j + 1) ≠ wrapperRunHist P σ₂ (j + 1) ∧
      ¬ TerminatedAt P σ₁ j ∧ ¬ TerminatedAt P σ₂ j := by
  classical
  push Not at hne
  cases hm : Nat.find hne with
  | zero => exact absurd rfl (hm ▸ Nat.find_spec hne)
  | succ j =>
    have hm_ne : wrapperRunHist P σ₁ (j + 1) ≠ wrapperRunHist P σ₂ (j + 1) :=
      hm ▸ Nat.find_spec hne
    have hj_eq : wrapperRunHist P σ₁ j = wrapperRunHist P σ₂ j :=
      by_contra fun h => Nat.find_min hne (hm ▸ Nat.lt_succ_self j) h
    have hnotT₁ : ¬ TerminatedAt P σ₁ j := fun ht => by
      have ht₂ : TerminatedAt P σ₂ j := by simpa only [TerminatedAt, wrapperState, hj_eq] using ht
      apply hm_ne
      simp only [wrapperRunHist, wrapperNext, TerminatedAt, wrapperState] at ht₂ ⊢
      simp only [hj_eq, ht₂, ↓reduceIte]
    exact ⟨j, hj_eq, hm_ne, hnotT₁, by simpa only [TerminatedAt, wrapperState, hj_eq] using hnotT₁⟩

/-- If two profiles differing only at player `i` agree at iteration `j`, produce the same `P.proc`
output at `j`, and diverge at `j + 1`, then `i` is an active nonwinner at `j` and `st₁`, `st₂`
disagree on `chooseDouble`. -/
private theorem step_divergence_of_proc_eq {P : WrapperProc N M Strat} {σ : N → Strat}
    {i : N} {st₁ st₂ : Strat} {j : ℕ}
    (hj_eq : wrapperRunHist P (Function.update σ i st₁) j =
      wrapperRunHist P (Function.update σ i st₂) j)
    (hm_ne : wrapperRunHist P (Function.update σ i st₁) (j + 1) ≠
      wrapperRunHist P (Function.update σ i st₂) (j + 1))
    (hproc : P.proc (Function.update σ i st₁)
        (wrapperRunHist P (Function.update σ i st₁) j).2
        (wrapperRunHist P (Function.update σ i st₁) j).1 =
      P.proc (Function.update σ i st₂)
        (wrapperRunHist P (Function.update σ i st₁) j).2
        (wrapperRunHist P (Function.update σ i st₁) j).1) :
    let cur := wrapperRunHist P (Function.update σ i st₁) j
    let res := P.proc (Function.update σ i st₁) cur.2 cur.1
    i ∉ res.1 ∪ cur.1.losers ∧
      P.chooseDouble st₁ cur.2 cur.1 res.1 res.2 ≠
        P.chooseDouble st₂ cur.2 cur.1 res.1 res.2 := by
  set σ₁ := Function.update σ i st₁
  set σ₂ := Function.update σ i st₂
  set cur := wrapperRunHist P σ₁ j
  set res := P.proc σ₁ cur.2 cur.1
  have hne_ch : ∃ k, k ∉ res.1 ∪ cur.1.losers ∧
      P.chooseDouble (σ₁ k) cur.2 cur.1 res.1 res.2 ≠
      P.chooseDouble (σ₂ k) cur.2 cur.1 res.1 res.2 := by
    by_contra hall
    push Not at hall
    apply hm_ne
    simp only [wrapperRunHist]
    refine Prod.ext ?_ (by rw [← hj_eq])
    rw [← hj_eq]
    exact wrapperNext_congr hproc fun k hk => by rw [← hproc]; exact hall k hk
  obtain ⟨k, hk_not, hk_ne⟩ := hne_ch
  obtain rfl : k = i := by_contra fun h => hk_ne (by simp only [σ₁, σ₂, Function.update_of_ne h])
  exact ⟨hk_not, by simpa only [σ₁, σ₂, Function.update_self] using hk_ne⟩

private theorem succ_le_termRound_of_not_terminatedAt {P : WrapperProc N M Strat} {σ : N → Strat}
    {j : ℕ} (hT : Terminates P σ) (hnotT : ¬ TerminatedAt P σ j) : j + 1 ≤ termRound P σ :=
  Nat.succ_le_of_lt <| lt_of_not_ge fun hle => hnotT (terminatedAt_mono (termRound_spec hT) hle)

private theorem utility_le_zero_of_winner {P : WrapperProc N M Strat} {σ : N → Strat}
    {p : SingleValuePlayer M} {i : N}
    (h : Terminates P σ → i ∈ (wrapperState P σ (termRound P σ)).winners →
      p.eval ((wrapperState P σ (termRound P σ)).bundle i) ≤
        ((wrapperState P σ (termRound P σ)).val i : ℝ)) :
    P.utility σ p i ≤ 0 := by
  classical
  simp only [WrapperProc.utility, WrapperProc.alloc, WrapperProc.payment]
  split_ifs with hT hW
  · linarith [h hT hW]
  all_goals simp only [SingleValuePlayer.eval_empty, sub_zero, le_refl]

/-- Under a proper procedure, if an active nonwinner `i` at running iteration `j` either retires
or doubles to at least `p.value`, her wrapper utility is at most `0`. -/
private theorem utility_le_zero_of_active_nonwinner {P : WrapperProc N M Strat} {σ : N → Strat}
    (hproper : P.IsProperOn σ) (p : SingleValuePlayer M) {i : N} {j : ℕ}
    (hnotT : ¬ TerminatedAt P σ j)
    (hnotMem : i ∉ (P.proc σ (wrapperRunHist P σ j).2 (wrapperRunHist P σ j).1).1 ∪
      (wrapperState P σ j).losers)
    (hge : P.chooseDouble (σ i) (wrapperRunHist P σ j).2 (wrapperRunHist P σ j).1
        (P.proc σ (wrapperRunHist P σ j).2 (wrapperRunHist P σ j).1).1
        (P.proc σ (wrapperRunHist P σ j).2 (wrapperRunHist P σ j).1).2 = true →
      p.value ≤ 2 * ((wrapperState P σ j).val i : ℝ)) :
    P.utility σ p i ≤ 0 :=
  utility_le_zero_of_winner fun hT hW => by
    have hJ_ge := succ_le_termRound_of_not_terminatedAt hT hnotT
    have hiNotL : i ∉ (wrapperState P σ (termRound P σ)).losers :=
      Finset.disjoint_left.1 (disjoint_winners_losers_of_isProperOn hproper _) hW
    have hval := wrapperState_succ_val_of_notMem hnotT hnotMem
    cases hch : P.chooseDouble (σ i) (wrapperRunHist P σ j).2 (wrapperRunHist P σ j).1
        (P.proc σ (wrapperRunHist P σ j).2 (wrapperRunHist P σ j).1).1
        (P.proc σ (wrapperRunHist P σ j).2 (wrapperRunHist P σ j).1).2
    · exfalso
      exact hiNotL (losers_mono P σ hJ_ge ((mem_losers_iff_val_eq_zero P σ (j + 1) i).2
        (hval.trans (by simp only [hch, Bool.false_eq_true, ↓reduceIte]))))
    · have hmono := val_mono_of_not_mem_losers P σ hJ_ge hiNotL
      rw [hval, hch] at hmono
      simp only [↓reduceIte] at hmono
      have hge' := hge hch
      dsimp only [wrapperState] at hge'
      cast_linarith [hge', hmono, p.eval_le_value ((wrapperState P σ (termRound P σ)).bundle i)]

/-- Whether player `i` doubled in iteration `j` (active nonwinner choosing `true`). -/
private def doubledAt (P : WrapperProc N M Strat) (σ : N → Strat) (i : N) (j : ℕ) : Bool :=
  let cur := wrapperRunHist P σ j
  if cur.1.winners ∪ cur.1.losers = Finset.univ then false
  else
    let res := P.proc σ cur.2 cur.1
    if i ∈ res.1 ∪ cur.1.losers then false
    else P.chooseDouble (σ i) cur.2 cur.1 res.1 res.2

private theorem doubledAt_of_notMem {P : WrapperProc N M Strat} {σ : N → Strat} {j : ℕ}
    (hnotT : ¬ TerminatedAt P σ j) {i : N}
    (hi : i ∉ (P.proc σ (wrapperRunHist P σ j).2 (wrapperRunHist P σ j).1).1 ∪
      (wrapperState P σ j).losers) :
    let cur := wrapperRunHist P σ j
    let res := P.proc σ cur.2 cur.1
    doubledAt P σ i j = P.chooseDouble (σ i) cur.2 cur.1 res.1 res.2 :=
  (ite_eq_right hnotT).trans (ite_eq_right hi)

/-- A player that doubled in iteration `j` was an active nonwinner of a running iteration. -/
private theorem notMem_of_doubledAt {P : WrapperProc N M Strat} {σ : N → Strat} {j : ℕ} {i : N}
    (hd : doubledAt P σ i j = true) :
    ¬ TerminatedAt P σ j ∧ i ∉ (P.proc σ (wrapperRunHist P σ j).2 (wrapperRunHist P σ j).1).1 ∪
      (wrapperState P σ j).losers := by
  dsimp only [doubledAt] at hd
  split_ifs at hd with h1 h2
  exact ⟨h1, h2⟩

/-- The next bid of an active nonwinner: `2 v` if she doubled, `0` if she retired. -/
private theorem wrapperState_succ_val_of_doubledAt {P : WrapperProc N M Strat} {σ : N → Strat}
    {j : ℕ} (hnotT : ¬ TerminatedAt P σ j) {i : N}
    (hi : i ∉ (P.proc σ (wrapperRunHist P σ j).2 (wrapperRunHist P σ j).1).1 ∪
      (wrapperState P σ j).losers) :
    (wrapperState P σ (j + 1)).val i =
      if doubledAt P σ i j then 2 * (wrapperState P σ j).val i else 0 := by
  rw [doubledAt_of_notMem hnotT hi]
  exact wrapperState_succ_val_of_notMem hnotT hi

/-- An active nonwinner that does not lose in iteration `j` doubled. -/
private theorem doubledAt_of_notMem_losers {P : WrapperProc N M Strat} {σ : N → Strat} {j : ℕ}
    (hnotT : ¬ TerminatedAt P σ j) {i : N}
    (hi : i ∉ (P.proc σ (wrapperRunHist P σ j).2 (wrapperRunHist P σ j).1).1 ∪
      (wrapperState P σ j).losers)
    (hiL : i ∉ (wrapperState P σ (j + 1)).losers) : doubledAt P σ i j = true := by
  rw [mem_losers_iff_val_eq_zero, wrapperState_succ_val_of_doubledAt hnotT hi] at hiL
  by_contra h
  exact hiL (ite_eq_right h)

/-- Total number of times player `i` doubled before iteration `j`. -/
private def doublingCount (P : WrapperProc N M Strat) (σ : N → Strat) (i : N) (j : ℕ) : ℕ :=
  ((Finset.range j).filter fun t => doubledAt P σ i t = true).card

private theorem doublingCount_succ (P : WrapperProc N M Strat) (σ : N → Strat) (i : N) (j : ℕ) :
    doublingCount P σ i (j + 1) =
      doublingCount P σ i j + if doubledAt P σ i j = true then 1 else 0 := by
  simp only [doublingCount, Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem]; simp
  · simp

private theorem val_eq_two_pow_doublingCount (P : WrapperProc N M Strat) (σ : N → Strat)
    (j : ℕ) {i : N} (hi : i ∉ (wrapperState P σ j).losers) :
    (wrapperState P σ j).val i = 2 ^ doublingCount P σ i j := by
  induction j with
  | zero =>
    simp only [wrapperState_zero, initState, doublingCount, Finset.range_zero,
      Finset.filter_empty, Finset.card_empty, pow_zero]
  | succ j ih =>
    have hprev := ih fun h => hi (losers_subset_succ P σ j h)
    rw [doublingCount_succ]
    by_cases hd : doubledAt P σ i j = true
    · obtain ⟨ht, hmem⟩ := notMem_of_doubledAt hd
      rw [wrapperState_succ_val_of_doubledAt ht hmem]
      simp only [hd, ↓reduceIte, hprev, pow_succ, mul_comm]
    · rw [ite_eq_right hd, add_zero, ← hprev]
      by_cases ht : TerminatedAt P σ j
      · rw [wrapperState_succ_of_terminatedAt ht]
      by_cases hmem : i ∈ (P.proc σ (wrapperRunHist P σ j).2 (wrapperRunHist P σ j).1).1 ∪
          (wrapperState P σ j).losers
      · exact wrapperState_succ_val_of_mem ht hmem
      · exact absurd (doubledAt_of_notMem_losers ht hmem hi) hd

private theorem doublingCount_le_of_val_lt {P : WrapperProc N M Strat} {σ : N → Strat} {B : ℕ}
    (hbound : ∀ j i, (wrapperState P σ j).val i < 2 ^ (B + 1)) (i : N) (j : ℕ) :
    doublingCount P σ i j ≤ B := by
  induction j with
  | zero => simp only [doublingCount, Finset.range_zero, Finset.filter_empty, Finset.card_empty,
      Nat.zero_le]
  | succ j ih =>
    by_cases hd : doubledAt P σ i j = true
    · have hnotL : i ∉ (wrapperState P σ (j + 1)).losers := by
        obtain ⟨hnotT, hnotMem⟩ := notMem_of_doubledAt hd
        have hnz : (wrapperState P σ j).val i ≠ 0 :=
          mt (mem_losers_iff_val_eq_zero P σ j i).2 fun h => hnotMem (Finset.mem_union_right _ h)
        rw [mem_losers_iff_val_eq_zero, wrapperState_succ_val_of_doubledAt hnotT hnotMem,
          ite_eq_left hd]
        exact mul_ne_zero two_ne_zero hnz
      have hpow : 2 ^ doublingCount P σ i (j + 1) < 2 ^ (B + 1) :=
        (val_eq_two_pow_doublingCount P σ (j + 1) hnotL) ▸ hbound (j + 1) i
      exact Nat.lt_succ_iff.1 ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 hpow)
    · rw [doublingCount_succ, ite_eq_right hd, add_zero]
      exact ih

/-- **Lemma 12.38** ([Lavi2007], §12.5, p. 323): if `P` is proper along `σ` and every player's bid
never exceeds `v_max`, then the iterative wrapper terminates in at most
`2 * Nat.log 2 ⌊v_max⌋₊ + 1` iterations. -/
theorem WrapperProc.termRound_le_of_isProperOn {P : WrapperProc N M Strat} {σ : N → Strat}
    {v_max : ℝ} (hproper : P.IsProperOn σ)
    (hbound : ∀ j i, ((wrapperState P σ j).val i : ℝ) ≤ v_max) :
    Terminates P σ ∧ termRound P σ ≤ 2 * Nat.log 2 ⌊v_max⌋₊ + 1 := by
  set B := Nat.log 2 ⌊v_max⌋₊
  have hlt_pow : ∀ j i, (wrapperState P σ j).val i < 2 ^ (B + 1) := fun j i => by
    have h1 : ⌊v_max⌋₊ < 2 ^ (B + 1) := Nat.lt_pow_succ_log_self (by decide) _
    have h2 : v_max < ((2 ^ (B + 1) : ℕ) : ℝ) := by
      cast_linarith [h1, Nat.lt_floor_add_one v_max]
    exact_mod_cast (hbound j i).trans_lt h2
  have hterm : TerminatedAt P σ (2 * B + 1) := by
    by_contra hnotT
    have hnotT_prev : ¬ TerminatedAt P σ (2 * B) := fun h =>
      hnotT (terminatedAt_mono h (Nat.le_succ _))
    have hex : ∃ i₁ : N, i₁ ∉ (wrapperState P σ (2 * B + 1)).winners ∪
        (wrapperState P σ (2 * B + 1)).losers := by
      simpa only [TerminatedAt, Finset.eq_univ_iff_forall, not_forall] using hnotT
    obtain ⟨i₁, hi₁⟩ := hex
    obtain ⟨hi₁W, hi₁L⟩ := Finset.notMem_union.1 hi₁
    have hi₁_not_mem : i₁ ∉ (P.proc σ (wrapperRunHist P σ (2 * B)).2
        (wrapperRunHist P σ (2 * B)).1).1 ∪ (wrapperState P σ (2 * B)).losers :=
      Finset.notMem_union.2 ⟨wrapperState_succ_winners hnotT_prev ▸ hi₁W,
        fun h => hi₁L (losers_subset_succ P σ (2 * B) h)⟩
    have hi₁_doubled : doubledAt P σ i₁ (2 * B) = true :=
      doubledAt_of_notMem_losers hnotT_prev hi₁_not_mem hi₁L
    obtain ⟨i₂, hi₂W, hnotDisj⟩ := (hproper (2 * B) hnotT_prev).2.2.1 i₁ hi₁_not_mem
    have hne12 : i₁ ≠ i₂ := fun h => hi₁_not_mem (Finset.mem_union_left _ (h ▸ hi₂W))
    have hi₂L : i₂ ∉ (wrapperState P σ (2 * B + 1)).losers :=
      Finset.disjoint_left.1 (disjoint_winners_losers_of_isProperOn hproper _)
        (wrapperState_succ_winners hnotT_prev ▸ hi₂W)
    have hnotDisj' : ¬ Disjoint ((wrapperState P σ (2 * B + 1)).bundle i₁)
        ((wrapperState P σ (2 * B + 1)).bundle i₂) := by
      rwa [wrapperState_succ_bundle hnotT_prev]
    -- At every earlier iteration `t < 2 * B`, at least one of `{i₁, i₂}` doubled.
    have hsub : Finset.range (2 * B) ⊆
        ((Finset.range (2 * B)).filter fun t => doubledAt P σ i₁ t = true) ∪
        ((Finset.range (2 * B)).filter fun t => doubledAt P σ i₂ t = true) := fun t ht => by
      have ht' : t < 2 * B := Finset.mem_range.1 ht
      have hnotTt : ¬ TerminatedAt P σ t := fun h => hnotT_prev (terminatedAt_mono h ht'.le)
      have hnotBothW : ¬ (i₁ ∈ (wrapperState P σ (t + 1)).winners ∧
          i₂ ∈ (wrapperState P σ (t + 1)).winners) := fun ⟨h1, h2⟩ =>
        hnotDisj' ((winners_pairwiseDisjoint_of_isProperOn hproper (t + 1) h1 h2 hne12).mono
          (bundle_subset_of_isProperOn hproper (Nat.succ_le_succ ht'.le) i₁)
          (bundle_subset_of_isProperOn hproper (Nat.succ_le_succ ht'.le) i₂))
      have doubled_of_notW : ∀ k, k ∉ (wrapperState P σ (t + 1)).winners →
          k ∉ (wrapperState P σ (2 * B + 1)).losers → doubledAt P σ k t = true := fun k hkW hkL =>
        have hkLt1 : k ∉ (wrapperState P σ (t + 1)).losers := fun h =>
          hkL (losers_mono P σ (Nat.succ_le_succ ht'.le) h)
        doubledAt_of_notMem_losers hnotTt (Finset.notMem_union.2
          ⟨wrapperState_succ_winners hnotTt ▸ hkW, fun h => hkLt1 (losers_subset_succ P σ t h)⟩)
          hkLt1
      by_cases h1 : i₁ ∈ (wrapperState P σ (t + 1)).winners
      · exact Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨ht, doubled_of_notW i₂ (fun h2 => hnotBothW ⟨h1, h2⟩) hi₂L⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ht, doubled_of_notW i₁ h1 hi₁L⟩)
    have hsum_prev : 2 * B ≤ doublingCount P σ i₁ (2 * B) + doublingCount P σ i₂ (2 * B) :=
      (Finset.card_range _).symm.trans_le
        ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
    have hstep1 := doublingCount_succ P σ i₁ (2 * B)
    have hstep2 := doublingCount_succ P σ i₂ (2 * B)
    have hle1 := doublingCount_le_of_val_lt hlt_pow i₁ (2 * B + 1)
    have hle2 := doublingCount_le_of_val_lt hlt_pow i₂ (2 * B + 1)
    simp only [hi₁_doubled, ↓reduceIte] at hstep1
    omega
  exact ⟨⟨2 * B + 1, hterm⟩, termRound_le_of_terminatedAt hterm⟩

end WrapperInvariants

/-! ### Local Approximation and Claim 12.44 -/

section LocalApprox

variable [Fintype N] [DecidableEq N]

/-- Players who retire at iteration `j`: `L_{j+1} \ L_j`. -/
@[expose] def retiredAt (P : WrapperProc N M Strat) (σ : N → Strat) (j : ℕ) : Finset N :=
  (wrapperState P σ (j + 1)).losers \ (wrapperState P σ j).losers

/-- If player `i`'s doubling rule always doubles strictly below `v / 2`, then whenever player `i`
retires at iteration `j`, her bid satisfies `v / 2 ≤ v_i^j`. -/
private theorem half_le_val_of_retiredAt {P : WrapperProc N M Strat} {σ : N → Strat}
    {i : N} {v : ℝ}
    (hdouble : ∀ past st W' s',
      2 * (st.val i : ℝ) < v → P.chooseDouble (σ i) past st W' s' = true)
    {j : ℕ} (hi : i ∈ retiredAt P σ j) :
    v / 2 ≤ ((wrapperState P σ j).val i : ℝ) := by
  obtain ⟨hi1, hi0⟩ := Finset.mem_sdiff.1 hi
  have hnotT : ¬ TerminatedAt P σ j := fun ht =>
    hi0 (by rwa [wrapperState_succ_of_terminatedAt ht] at hi1)
  have hnz : (wrapperState P σ j).val i ≠ 0 := mt (mem_losers_iff_val_eq_zero P σ j i).2 hi0
  rw [mem_losers_iff_val_eq_zero, wrapperState_succ_val hnotT i] at hi1
  by_contra hlt
  dsimp only [wrapperState] at hlt
  rw [hdouble _ _ _ _ (by linarith)] at hi1
  simp only [↓reduceIte] at hi1
  split_ifs at hi1
  · exact hnz hi1
  · exact mul_ne_zero two_ne_zero hnz hi1

/-- Desired bundles of player `i` restricted to subsets of `s i` ([Lavi2007], eq. (12.14),
p. 323): `S_i|_{s_i} = {b ∈ S_i | b ⊆ s_i}`. -/
@[expose] def restrictedDesired (des : N → Set (Finset M)) (s : N → Finset M) (i : N) :
    Set (Finset M) :=
  {b ∈ des i | b ⊆ s i}

/-- The iteration at which player `i` retires (or `0` if `i` never retires). -/
@[expose] noncomputable def retireRound (P : WrapperProc N M Strat) (σ : N → Strat) (i : N) : ℕ :=
  by
    classical
    exact if h : ∃ j, i ∈ (wrapperState P σ (j + 1)).losers then Nat.find h else 0

/-- Desired-bundle collection of the union retired virtual instance `R̄ = ⋃_{j < J} R_j(v̄, S̄)`
([Lavi2007], p. 324): each retired player `i` keeps desired bundles contained in `s_i^{r_i}`
where `r_i` is the iteration at which `i` retired. -/
@[expose] noncomputable def rBarDesired (P : WrapperProc N M Strat) (σ : N → Strat)
    (players : N → SingleValuePlayer M) (i : N) : Set (Finset M) :=
  restrictedDesired (fun k => (players k).desired)
    (wrapperState P σ (retireRound P σ i)).bundle i

private theorem retireRound_eq_of_mem_retiredAt {P : WrapperProc N M Strat} {σ : N → Strat}
    {j : ℕ} {i : N} (hi : i ∈ retiredAt P σ j) : retireRound P σ i = j := by
  classical
  rw [retiredAt, Finset.mem_sdiff] at hi
  have hex : ∃ k, i ∈ (wrapperState P σ (k + 1)).losers := ⟨j, hi.1⟩
  simp only [retireRound, hex, ↓reduceDIte]
  refine le_antisymm (Nat.find_min' hex hi.1) ?_
  by_contra hlt
  push Not at hlt
  exact hi.2 (losers_mono P σ (Nat.succ_le_of_lt hlt) (Nat.find_spec hex))

private theorem biUnion_retiredAt_eq_losers (P : WrapperProc N M Strat) (σ : N → Strat) (J : ℕ) :
    (Finset.range J).biUnion (retiredAt P σ) = (wrapperState P σ J).losers := by
  induction J with
  | zero =>
    simp only [Finset.range_zero, Finset.biUnion_empty, wrapperState_zero, initState]
  | succ J ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih, retiredAt,
      Finset.sdiff_union_of_subset (losers_subset_succ P σ J)]

private theorem mem_retiredAt_retireRound {P : WrapperProc N M Strat} {σ : N → Strat} {J : ℕ}
    {i : N} (hi : i ∈ (wrapperState P σ J).losers) :
    retireRound P σ i < J ∧ i ∈ retiredAt P σ (retireRound P σ i) := by
  rw [← biUnion_retiredAt_eq_losers P σ J, Finset.mem_biUnion] at hi
  obtain ⟨j, hj, hij⟩ := hi
  rw [Finset.mem_range] at hj
  rw [retireRound_eq_of_mem_retiredAt hij]
  exact ⟨hj, hij⟩

/-- **Local approximation** ([Lavi2007], Definition 12.42, p. 324, with the winner index `W_{j+1}`
matching Lemma 12.47, p. 325): `P` is a `c`-local-approximation w.r.t. strategy family `D` if for
every profile `σ` in `D`, `P` is proper, satisfies improvement, achieves `c`-algorithmic
approximation on each `R_j(v^j, S̄)` against `∑_{i ∈ W_{j+1}} v_i^j`, and maintains the value
bounds (`s_i^j ∈ S̄_i`, `v_i^j ≤ v̄_i`, and `v̄_i / 2 ≤ v_i^j` upon retirement). -/
@[expose] def WrapperProc.IsLocalApproxOn [Fintype M] (P : WrapperProc N M Strat)
    (players : N → SingleValuePlayer M) (D : N → Set Strat) (c : ℝ) : Prop :=
  ∀ σ : N → Strat, (∀ i, σ i ∈ D i) →
    P.IsProperOn σ ∧
    P.HasImprovementOn σ ∧
    (∀ j : ℕ, ¬ TerminatedAt P σ j →
      optWelfareOn (retiredAt P σ j)
        (fun i => ((wrapperState P σ j).val i : ℝ))
        (restrictedDesired (fun i => (players i).desired) (wrapperState P σ j).bundle) ≤
      c * ∑ i ∈ (wrapperState P σ (j + 1)).winners, ((wrapperState P σ j).val i : ℝ)) ∧
    (∀ j i, (wrapperState P σ j).bundle i ∈ (players i).desired) ∧
    (∀ j i, ((wrapperState P σ j).val i : ℝ) ≤ (players i).value) ∧
    (∀ j i, i ∈ retiredAt P σ j → (players i).value / 2 ≤ ((wrapperState P σ j).val i : ℝ))

private theorem sum_winners_val_succ_eq {P : WrapperProc N M Strat} {σ : N → Strat} {j : ℕ}
    (hnotT : ¬ TerminatedAt P σ j) :
    ∑ i ∈ (wrapperState P σ (j + 1)).winners, ((wrapperState P σ j).val i : ℝ) =
      ∑ i ∈ (wrapperState P σ (j + 1)).winners, ((wrapperState P σ (j + 1)).val i : ℝ) :=
  Finset.sum_congr rfl fun _ hi => by
    rw [wrapperState_succ_val_of_mem hnotT
      (Finset.mem_union_left _ (wrapperState_succ_winners hnotT ▸ hi))]

private theorem sum_winners_val_mono {P : WrapperProc N M Strat} {σ : N → Strat}
    (himp : P.HasImprovementOn σ) {j k : ℕ} (hjk : j ≤ k) :
    ∑ i ∈ (wrapperState P σ j).winners, ((wrapperState P σ j).val i : ℝ) ≤
      ∑ i ∈ (wrapperState P σ k).winners, ((wrapperState P σ k).val i : ℝ) := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    refine ih.trans ?_
    by_cases ht : TerminatedAt P σ m
    · rw [wrapperState_succ_of_terminatedAt ht]
    · rw [← sum_winners_val_succ_eq ht, wrapperState_succ_winners ht]
      exact_mod_cast himp m ht

private theorem socialWelfare_eq_sum_winners {P : WrapperProc N M Strat} {σ : N → Strat}
    {players : N → SingleValuePlayer M} (hT : Terminates P σ)
    (hdes : ∀ i ∈ (wrapperState P σ (termRound P σ)).winners,
      (wrapperState P σ (termRound P σ)).bundle i ∈ (players i).desired) :
    P.socialWelfare σ players =
      ∑ i ∈ (wrapperState P σ (termRound P σ)).winners, (players i).value := by
  classical
  simp only [WrapperProc.socialWelfare, WrapperProc.alloc, hT, ↓reduceIte]
  rw [← Finset.sum_subset (Finset.subset_univ (wrapperState P σ (termRound P σ)).winners)]
  · exact Finset.sum_congr rfl fun i hi => by
      simp only [hi, ↓reduceIte, SingleValuePlayer.eval_of_mem (hdes i hi)]
  · intro i _ hi
    simp only [hi, ↓reduceIte, SingleValuePlayer.eval_empty]

private theorem optWelfare_le_socialWelfare_add_losers [Fintype M] {P : WrapperProc N M Strat}
    {σ : N → Strat} {players : N → SingleValuePlayer M} (hT : Terminates P σ)
    (hdes : ∀ i ∈ (wrapperState P σ (termRound P σ)).winners,
      (wrapperState P σ (termRound P σ)).bundle i ∈ (players i).desired) :
    optWelfare players ≤ P.socialWelfare σ players +
      optWelfareOn (wrapperState P σ (termRound P σ)).losers
        (fun i => (players i).value) (fun i => (players i).desired) := by
  calc optWelfare players
    _ ≤ optWelfareOn (wrapperState P σ (termRound P σ)).winners
          (fun i => (players i).value) (fun i => (players i).desired) +
        optWelfareOn (wrapperState P σ (termRound P σ)).losers
          (fun i => (players i).value) (fun i => (players i).desired) := by
        rw [optWelfare, ← termRound_spec hT]
        exact optWelfareOn_union_le fun i _ => (players i).value_pos.le
    _ ≤ _ := by
        rw [socialWelfare_eq_sum_winners hT hdes]
        gcongr
        exact optWelfareOn_le_sum fun i _ => (players i).value_pos.le

/-- **Claim 12.44** ([Lavi2007], §12.5, p. 324): under any `c`-local-approximation with `0 ≤ c`
and `1 ≤ v_max` bounding all player values, the optimal welfare of the retired restricted instance
`R̄` satisfies both the exact `termRound` bound `2 * J * c * SW` and the explicit all-`v_max ≥ 1`
bound `2 * (2 * Nat.log 2 ⌊v_max⌋₊ + 1) * c * SW`. -/
theorem WrapperProc.optWelfare_rBar_le [Fintype M] {P : WrapperProc N M Strat}
    {players : N → SingleValuePlayer M} {D : N → Set Strat} {c v_max : ℝ} {σ : N → Strat}
    (hloc : P.IsLocalApproxOn players D c) (hc : 0 ≤ c)
    (hval_le : ∀ i, (players i).value ≤ v_max) (hσ : ∀ i, σ i ∈ D i) :
    let J := termRound P σ
    Terminates P σ ∧
    J ≤ 2 * Nat.log 2 ⌊v_max⌋₊ + 1 ∧
    optWelfareOn (wrapperState P σ J).losers (fun i => (players i).value)
        (rBarDesired P σ players) ≤
      2 * (J : ℝ) * c * P.socialWelfare σ players ∧
    optWelfareOn (wrapperState P σ J).losers (fun i => (players i).value)
        (rBarDesired P σ players) ≤
      2 * (2 * (Nat.log 2 ⌊v_max⌋₊ : ℝ) + 1) * c * P.socialWelfare σ players := by
  obtain ⟨hproper, himp, halg, hdes, hvalB, hretB⟩ := hloc σ hσ
  obtain ⟨hT, hJle⟩ := P.termRound_le_of_isProperOn hproper fun j i =>
    (hvalB j i).trans (hval_le i)
  set J := termRound P σ
  have hSW : P.socialWelfare σ players = ∑ i ∈ (wrapperState P σ J).winners, (players i).value :=
    socialWelfare_eq_sum_winners hT fun i _ => hdes J i
  have hSW_nonneg : 0 ≤ P.socialWelfare σ players :=
    hSW ▸ Finset.sum_nonneg fun i _ => (players i).value_pos.le
  have hper_round : ∀ j ∈ Finset.range J,
      optWelfareOn (retiredAt P σ j) (fun i => (players i).value) (rBarDesired P σ players) ≤
        2 * c * P.socialWelfare σ players := fun j hj => by
    have hj' : j < J := Finset.mem_range.1 hj
    have hnotT := not_terminatedAt_of_lt_termRound hj'
    rw [optWelfareOn_congr_des
      (des₂ := restrictedDesired (fun k => (players k).desired) (wrapperState P σ j).bundle)
      fun i hi => by simp only [rBarDesired, retireRound_eq_of_mem_retiredAt hi]]
    calc _ ≤ optWelfareOn (retiredAt P σ j) (fun i => 2 * ((wrapperState P σ j).val i : ℝ)) _ :=
            optWelfareOn_mono_val fun i hi => by linarith [hretB j i hi]
      _ ≤ 2 * optWelfareOn (retiredAt P σ j) (fun i => ((wrapperState P σ j).val i : ℝ)) _ :=
            optWelfareOn_smul (by norm_num)
      _ ≤ 2 * (c * ∑ i ∈ (wrapperState P σ (j + 1)).winners, ((wrapperState P σ j).val i : ℝ)) := by
            gcongr; exact halg j hnotT
      _ = 2 * c * ∑ i ∈ (wrapperState P σ (j + 1)).winners,
            ((wrapperState P σ (j + 1)).val i : ℝ) := by
            rw [sum_winners_val_succ_eq hnotT, mul_assoc]
      _ ≤ 2 * c * P.socialWelfare σ players := by
            rw [hSW]
            gcongr
            exact (sum_winners_val_mono himp (Nat.succ_le_of_lt hj')).trans
              (Finset.sum_le_sum fun i _ => hvalB J i)
  have hboundJ : optWelfareOn (wrapperState P σ J).losers (fun i => (players i).value)
      (rBarDesired P σ players) ≤ 2 * (J : ℝ) * c * P.socialWelfare σ players := by
    rw [← biUnion_retiredAt_eq_losers P σ J]
    calc optWelfareOn ((Finset.range J).biUnion (retiredAt P σ)) (fun i => (players i).value)
          (rBarDesired P σ players)
      _ ≤ ∑ j ∈ Finset.range J, optWelfareOn (retiredAt P σ j) (fun i => (players i).value)
            (rBarDesired P σ players) :=
          optWelfareOn_biUnion_le _ _ fun _ _ i _ => (players i).value_pos.le
      _ ≤ ∑ _j ∈ Finset.range J, (2 * c * P.socialWelfare σ players) :=
          Finset.sum_le_sum hper_round
      _ = 2 * (J : ℝ) * c * P.socialWelfare σ players := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  refine ⟨hT, hJle, hboundJ, hboundJ.trans ?_⟩
  cast_nlinarith [hJle, mul_nonneg hc hSW_nonneg]

end LocalApprox

/-! ### Known Single-Minded Players (`KSM-PROC`, game-theoretic step toward Theorem 12.45) -/

section KsmProc

variable [Fintype N] [LinearOrder N] [DecidableEq M]

/-- Full-history strategy for the KSM wrapper: given past states, current state, and round output
`(W_{j+1}, s^{j+1})`, returns `true` to double or `false` to permanently retire. -/
abbrev KsmStrategy (N M : Type*) :=
  List (WrapperState N M) → WrapperState N M → Finset N → (N → Finset M) → Bool

/-- Greedy Pareto-maximizing extension for KSM players ([Lavi2007], p. 323): visits all players in
deterministic linear order and inserts each active player whose bundle is disjoint from the
current winner set. -/
@[expose] def ksmExtendPareto (bundle : N → Finset M) (L W : Finset N) : Finset N :=
  (Finset.univ.sort (· ≤ ·)).foldl
    (fun acc i =>
      if i ∉ L ∧ i ∉ acc ∧ ∀ k ∈ acc, Disjoint (bundle i) (bundle k) then insert i acc else acc)
    W

private theorem ksmExtendPareto_props (bundle : N → Finset M) (L W : Finset N)
    (hdisj : Disjoint W L) (hpw : (W : Set N).PairwiseDisjoint bundle) :
    W ⊆ ksmExtendPareto bundle L W ∧
    Disjoint (ksmExtendPareto bundle L W) L ∧
    ((ksmExtendPareto bundle L W : Set N).PairwiseDisjoint bundle) ∧
    (∀ i, i ∉ ksmExtendPareto bundle L W ∪ L →
      ∃ l ∈ ksmExtendPareto bundle L W, ¬ Disjoint (bundle i) (bundle l)) := by
  let step : Finset N → N → Finset N := fun acc i =>
    if i ∉ L ∧ i ∉ acc ∧ ∀ k ∈ acc, Disjoint (bundle i) (bundle k) then insert i acc else acc
  have hfold : ∀ (xs : List N) (acc : Finset N),
      Disjoint acc L → (acc : Set N).PairwiseDisjoint bundle →
      acc ⊆ xs.foldl step acc ∧
      Disjoint (xs.foldl step acc) L ∧
      (((xs.foldl step acc : Finset N) : Set N).PairwiseDisjoint bundle) ∧
      (∀ i ∈ xs, i ∉ xs.foldl step acc ∪ L →
        ∃ l ∈ xs.foldl step acc, ¬ Disjoint (bundle i) (bundle l)) := fun xs => by
    induction xs with
    | nil => exact fun _ hd hp => ⟨Subset.rfl, hd, hp, fun _ h => absurd h List.not_mem_nil⟩
    | cons a tl ih =>
      intro acc hd hp
      by_cases hc : a ∉ L ∧ a ∉ acc ∧ ∀ k ∈ acc, Disjoint (bundle a) (bundle k)
      · have hstep : step acc a = insert a acc := ite_eq_left hc
        obtain ⟨hsub_tl, hd_tl, hp_tl, hpar_tl⟩ := ih (insert a acc)
          (Finset.disjoint_insert_left.2 ⟨hc.1, hd⟩)
          (by rw [Finset.coe_insert]; exact hp.insert fun k hk _ => hc.2.2 k hk)
        rw [List.foldl_cons, hstep]
        refine ⟨(Finset.subset_insert a acc).trans hsub_tl, hd_tl, hp_tl, fun i hi hnot => ?_⟩
        rcases List.mem_cons.1 hi with rfl | htl
        · exact absurd (Finset.mem_union_left _ (hsub_tl (Finset.mem_insert_self i acc))) hnot
        · exact hpar_tl i htl hnot
      · have hstep : step acc a = acc := ite_eq_right hc
        obtain ⟨hsub_tl, hd_tl, hp_tl, hpar_tl⟩ := ih acc hd hp
        rw [List.foldl_cons, hstep]
        refine ⟨hsub_tl, hd_tl, hp_tl, fun i hi hnot => ?_⟩
        rcases List.mem_cons.1 hi with rfl | htl
        · obtain ⟨hiF, hiL⟩ := Finset.notMem_union.1 hnot
          push Not at hc
          obtain ⟨k, hk, hnd⟩ := hc hiL fun h => hiF (hsub_tl h)
          exact ⟨k, hsub_tl hk, hnd⟩
        · exact hpar_tl i htl hnot
  obtain ⟨h1, h2, h3, h4⟩ := hfold (Finset.univ.sort (· ≤ ·)) W hdisj hpw
  exact ⟨h1, h2, h3, fun i hi => h4 i ((Finset.mem_sort (· ≤ ·)).2 (Finset.mem_univ i)) hi⟩

/-- **The `KSM-PROC` subprocedure** ([Lavi2007], Definition 12.40, p. 323): given public desired
bundles `bundle` and a KSM approximation algorithm `alg : (N → ℝ) → Finset N`, invokes `alg` on
current bids `v^j`, enforces Improvement against `W_j`, and greedily extends the winner set to
satisfy Pareto maximality while keeping `s^{j+1} = s^j = bundle`. -/
@[expose] def ksmProc (bundle : N → Finset M) (alg : (N → ℝ) → Finset N) :
    WrapperProc N M (KsmStrategy N M) where
  initBundle := bundle
  proc _ _ st :=
    let wAlg := (alg fun i => (st.val i : ℝ)).filter fun i => 0 < st.val i
    let wBase := if ∑ i ∈ st.winners, st.val i ≤ ∑ i ∈ wAlg, st.val i then wAlg else st.winners
    (ksmExtendPareto bundle st.losers wBase, st.bundle)
  chooseDouble s past st W' s' := s past st W' s'

/-- Canonical dominant strategy for a KSM player with true value `v` ([Lavi2007], Proposition
12.41, p. 323): double iff `2 * v_i^j < v`, else permanently retire. -/
@[expose] noncomputable def ksmDominantStrategy (i : N) (v : ℝ) : KsmStrategy N M :=
  fun _ st _ _ => by classical exact decide (2 * (st.val i : ℝ) < v)

/-- Value-respecting KSM strategies for player `i` with value `v`: never double above `v` and
never retire strictly below `v / 2`. Contains both `2 v_i^j < v` and `2 v_i^j ≤ v`. -/
@[expose] def ksmDominantSet (i : N) (v : ℝ) : Set (KsmStrategy N M) :=
  {s | ∀ past st W' s',
    (v < 2 * (st.val i : ℝ) → s past st W' s' = false) ∧
    (2 * (st.val i : ℝ) < v → s past st W' s' = true)}

omit [Fintype N] [LinearOrder N] [DecidableEq M] in
theorem ksmDominantStrategy_mem (i : N) (v : ℝ) :
    ksmDominantStrategy (M := M) i v ∈ ksmDominantSet i v := by
  intro past st W' s'
  classical
  simp only [ksmDominantStrategy, decide_eq_false_iff_not, decide_eq_true_eq]
  exact ⟨fun h => not_lt.2 h.le, fun h => h⟩

private theorem ksmProc_bundle_eq (bundle : N → Finset M) (alg : (N → ℝ) → Finset N)
    (σ : N → KsmStrategy N M) (j : ℕ) :
    (wrapperState (ksmProc bundle alg) σ j).bundle = bundle := by
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases ht : TerminatedAt (ksmProc bundle alg) σ j
    · rw [wrapperState_succ_of_terminatedAt ht, ih]
    · rw [wrapperState_succ_bundle ht]; exact ih

private theorem ksmProc_step_props (bundle : N → Finset M) {alg : (N → ℝ) → Finset N}
    (halg_feas : ∀ v : N → ℝ, (∀ i, 0 ≤ v i) → (alg v : Set N).PairwiseDisjoint bundle)
    {σ : N → KsmStrategy N M} {j : ℕ}
    (hdisj : Disjoint (wrapperState (ksmProc bundle alg) σ j).winners
      (wrapperState (ksmProc bundle alg) σ j).losers)
    (hpw : ((wrapperState (ksmProc bundle alg) σ j).winners : Set N).PairwiseDisjoint bundle) :
    let st := wrapperState (ksmProc bundle alg) σ j
    let W' := ((ksmProc bundle alg).proc σ (wrapperRunHist (ksmProc bundle alg) σ j).2 st).1
    Disjoint W' st.losers ∧
    (W' : Set N).PairwiseDisjoint bundle ∧
    (∀ i, i ∉ W' ∪ st.losers → ∃ l ∈ W', ¬ Disjoint (bundle i) (bundle l)) ∧
    ∑ i ∈ st.winners, st.val i ≤ ∑ i ∈ W', st.val i ∧
    ∑ i ∈ (alg fun i => (st.val i : ℝ)).filter (fun i => 0 < st.val i), st.val i ≤
      ∑ i ∈ W', st.val i := by
  set st := wrapperState (ksmProc bundle alg) σ j
  let wAlg := (alg fun i => (st.val i : ℝ)).filter fun i => 0 < st.val i
  have hwAlg_disj : Disjoint wAlg st.losers := Finset.disjoint_left.2 fun i hi hiL =>
    (Finset.mem_filter.1 hi).2.ne' ((mem_losers_iff_val_eq_zero _ σ j i).1 hiL)
  have hwAlg_pw : (wAlg : Set N).PairwiseDisjoint bundle :=
    (halg_feas _ fun _ => Nat.cast_nonneg _).subset (by exact_mod_cast Finset.filter_subset _ _)
  let wBase := if ∑ i ∈ st.winners, st.val i ≤ ∑ i ∈ wAlg, st.val i then wAlg else st.winners
  obtain ⟨hsub, hd, hp, hpar⟩ := ksmExtendPareto_props bundle st.losers wBase
    (by simp only [wBase]; split_ifs <;> assumption)
    (by simp only [wBase]; split_ifs <;> assumption)
  have hleW : ∑ i ∈ st.winners, st.val i ≤ ∑ i ∈ wBase, st.val i := by
    simp only [wBase]; split_ifs <;> omega
  have hleAlg : ∑ i ∈ wAlg, st.val i ≤ ∑ i ∈ wBase, st.val i := by
    simp only [wBase]; split_ifs <;> omega
  exact ⟨hd, hp, hpar, hleW.trans (Finset.sum_le_sum_of_subset hsub),
    hleAlg.trans (Finset.sum_le_sum_of_subset hsub)⟩

private theorem ksmProc_isProperOn_and_hasImprovementOn (bundle : N → Finset M)
    {alg : (N → ℝ) → Finset N}
    (halg_feas : ∀ v : N → ℝ, (∀ i, 0 ≤ v i) → (alg v : Set N).PairwiseDisjoint bundle)
    (σ : N → KsmStrategy N M) :
    (ksmProc bundle alg).IsProperOn σ ∧ (ksmProc bundle alg).HasImprovementOn σ := by
  set P := ksmProc bundle alg
  have hinv : ∀ j : ℕ,
      Disjoint (wrapperState P σ j).winners (wrapperState P σ j).losers ∧
      ((wrapperState P σ j).winners : Set N).PairwiseDisjoint bundle := fun j => by
    induction j with
    | zero =>
      simp only [wrapperState_zero, initState, Finset.disjoint_empty_left, Finset.coe_empty,
        Set.pairwiseDisjoint_empty, and_self]
    | succ j ih =>
      by_cases ht : TerminatedAt P σ j
      · rwa [wrapperState_succ_of_terminatedAt ht]
      · obtain ⟨hd, hp, _⟩ := ksmProc_step_props bundle halg_feas ih.1 ih.2
        exact ⟨disjoint_succ_winners_losers ht hd, wrapperState_succ_winners ht ▸ hp⟩
  refine ⟨fun j _ => ?_, fun j _ =>
    (ksmProc_step_props bundle halg_feas (hinv j).1 (hinv j).2).2.2.2.1⟩
  obtain ⟨hd, hp, hpar, _⟩ := ksmProc_step_props bundle halg_feas (hinv j).1 (hinv j).2
  have hbun : (P.proc σ (wrapperRunHist P σ j).2 (wrapperRunHist P σ j).1).2 = bundle :=
    ksmProc_bundle_eq bundle alg σ j
  dsimp only
  rw [hbun]
  exact ⟨hp, hd, hpar, fun _ => (congrFun (ksmProc_bundle_eq bundle alg σ j) _).symm.subset⟩

omit [Fintype N] [LinearOrder N] [DecidableEq M] in
/-- **Proposition 12.41 (retirement threshold)** ([Lavi2007], §12.5, p. 323): under the canonical
dominant strategy `ksmDominantStrategy i v`, at any non-overbidding bid `v_i^j ≤ v`, player `i`
chooses to retire (`false`) iff `v / 2 ≤ v_i^j ≤ v`. -/
theorem ksmDominantStrategy_retire_iff (i : N) {v : ℝ} (past : List (WrapperState N M))
    (st : WrapperState N M) (W' : Finset N) (s' : N → Finset M)
    (hle : (st.val i : ℝ) ≤ v) :
    ksmDominantStrategy i v past st W' s' = false ↔
      v / 2 ≤ (st.val i : ℝ) ∧ (st.val i : ℝ) ≤ v := by
  classical
  simp only [ksmDominantStrategy, decide_eq_false_iff_not, not_lt]
  exact ⟨fun h => ⟨by linarith, hle⟩, fun ⟨h, _⟩ => by linarith⟩

/-- **Proposition 12.41 (dominant strategy)** ([Lavi2007], §12.5, p. 323): for any player `i`
desiring `bundle i`, `ksmDominantStrategy i p.value` is a dominant strategy in `Wrapper + KSM-PROC`
against all opponent full-history strategies. -/
theorem ksmDominantStrategy_isDominant (bundle : N → Finset M) (alg : (N → ℝ) → Finset N)
    (halg_feas : ∀ v : N → ℝ, (∀ i, 0 ≤ v i) → (alg v : Set N).PairwiseDisjoint bundle)
    (i : N) (p : SingleValuePlayer M) (hb : bundle i ∈ p.desired) :
    (ksmProc bundle alg).IsDominantStrategy p i (ksmDominantStrategy i p.value) := by
  intro st σ
  set P := ksmProc bundle alg
  set σ₁ := Function.update σ i st
  set σ₂ := Function.update σ i (ksmDominantStrategy i p.value)
  have hutil₂_nonneg : 0 ≤ P.utility σ₂ p i :=
    utility_nonneg_of_desired_of_val_le p (fun j => by rw [ksmProc_bundle_eq]; exact hb)
      (val_le_of_not_double_above p.one_le_value fun past st' W' s' =>
        ((show σ₂ i ∈ ksmDominantSet i p.value by
          simpa only [σ₂, Function.update_self] using ksmDominantStrategy_mem (M := M) i p.value)
          past st' W' s').1)
  by_cases heq : ∀ j, wrapperRunHist P σ₁ j = wrapperRunHist P σ₂ j
  · rw [utility_eq_of_wrapperRunHist_eq p i heq]
  · obtain ⟨j, hj_eq, hm_ne, hnotT₁, _⟩ := exists_first_wrapperRunHist_ne heq
    obtain ⟨hnotMem, hch_ne⟩ := step_divergence_of_proc_eq hj_eq hm_ne rfl
    refine (utility_le_zero_of_active_nonwinner
      (ksmProc_isProperOn_and_hasImprovementOn bundle halg_feas σ₁).1 p hnotT₁ hnotMem
      fun hch => ?_).trans hutil₂_nonneg
    have hst_ch : st (wrapperRunHist P σ₁ j).2 (wrapperRunHist P σ₁ j).1
        (P.proc σ₁ (wrapperRunHist P σ₁ j).2 (wrapperRunHist P σ₁ j).1).1
        (P.proc σ₁ (wrapperRunHist P σ₁ j).2 (wrapperRunHist P σ₁ j).1).2 = true := by
      simpa only [P, ksmProc, σ₁, Function.update_self] using hch
    have hdom_false : ksmDominantStrategy (M := M) i p.value (wrapperRunHist P σ₁ j).2
        (wrapperRunHist P σ₁ j).1 (P.proc σ₁ (wrapperRunHist P σ₁ j).2 (wrapperRunHist P σ₁ j).1).1
        (P.proc σ₁ (wrapperRunHist P σ₁ j).2 (wrapperRunHist P σ₁ j).1).2 = false :=
      Bool.eq_false_iff.2 fun h => hch_ne (hst_ch.trans h.symm)
    simp only [ksmDominantStrategy, decide_eq_false_iff_not, not_lt] at hdom_false
    exact hdom_false

/-- **Claim 12.43** ([Lavi2007], §12.5, p. 324): given any feasible `c`-approximation algorithm
`alg` for KSM players with public bundles `bundle`, `ksmProc bundle alg` is a
`c`-local-approximation with respect to `ksmDominantSet`. -/
theorem ksmProc_isLocalApproxOn [Fintype M] (bundle : N → Finset M)
    (hbundle : ∀ i, (bundle i).Nonempty) (v : N → ℝ) (hv : ∀ i, 1 ≤ v i)
    {alg : (N → ℝ) → Finset N} {c : ℝ} (hc : 0 ≤ c)
    (halg_feas : ∀ w : N → ℝ, (∀ i, 0 ≤ w i) → (alg w : Set N).PairwiseDisjoint bundle)
    (halg_approx : ∀ (w : N → ℝ), (∀ i, 0 ≤ w i) → ∀ W : Finset N,
      (W : Set N).PairwiseDisjoint bundle → ∑ i ∈ W, w i ≤ c * ∑ i ∈ alg w, w i) :
    let players := fun i => SingleValuePlayer.singleMinded (bundle i) (hbundle i) (v i) (hv i)
    (ksmProc bundle alg).IsLocalApproxOn players (fun i => ksmDominantSet i (v i)) c := by
  intro players σ hσ
  obtain ⟨hproper, himp⟩ := ksmProc_isProperOn_and_hasImprovementOn bundle halg_feas σ
  refine ⟨hproper, himp, ?_, fun j i => by rw [ksmProc_bundle_eq]; exact Subset.rfl,
    fun j i => val_le_of_not_double_above (hv i) (fun past st' W' s' => (hσ i past st' W' s').1) j,
    fun j i hi => half_le_val_of_retiredAt (fun past st' W' s' => (hσ i past st' W' s').2) hi⟩
  intro j hnotT
  classical
  refine optWelfareOn_le fun alloc hfeas => ?_
  set st := wrapperState (ksmProc bundle alg) σ j
  let Wopt : Finset N := (retiredAt (ksmProc bundle alg) σ j).filter fun i =>
    alloc i ∈ restrictedDesired (fun k => (players k).desired) st.bundle i
  have hWopt_pw : (Wopt : Set N).PairwiseDisjoint bundle := fun _ h1 _ h2 hne =>
    (hfeas hne).mono (Finset.mem_filter.1 h1).2.1 (Finset.mem_filter.1 h2).2.1
  have hsum_eq : welfareOn (retiredAt (ksmProc bundle alg) σ j) (fun i => (st.val i : ℝ))
      (restrictedDesired (fun i => (players i).desired) st.bundle) alloc =
      ∑ i ∈ Wopt, (st.val i : ℝ) := by
    simp only [welfareOn, Wopt, Finset.sum_filter]
  have hfilter_eq : ∑ i ∈ alg (fun i => (st.val i : ℝ)), (st.val i : ℝ) =
      ∑ i ∈ (alg fun i => (st.val i : ℝ)).filter (fun i => 0 < st.val i), (st.val i : ℝ) :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun i hi hi' => by
      simp only [Finset.mem_filter, hi, true_and, not_lt, Nat.le_zero] at hi'
      simp only [hi', Nat.cast_zero]).symm
  have hleW1 : ∑ i ∈ (alg fun i => (st.val i : ℝ)).filter (fun i => 0 < st.val i), (st.val i : ℝ) ≤
      ∑ i ∈ (wrapperState (ksmProc bundle alg) σ (j + 1)).winners, (st.val i : ℝ) := by
    rw [wrapperState_succ_winners hnotT]
    exact_mod_cast (ksmProc_step_props bundle halg_feas
      (disjoint_winners_losers_of_isProperOn hproper j)
      (by simpa only [ksmProc_bundle_eq] using
        winners_pairwiseDisjoint_of_isProperOn hproper j)).2.2.2.2
  rw [hsum_eq]
  exact (halg_approx _ (fun _ => Nat.cast_nonneg _) Wopt hWopt_pw).trans
    (mul_le_mul_of_nonneg_left (hfilter_eq.trans_le hleW1) hc)

/-- Intermediate game-theoretic step toward [Lavi2007], Theorem 12.45 (§12.5, p. 324); this is
NOT the full cited algorithmic theorem, because it models `alg` as an arbitrary mathematical
function without a machine-model polynomial running-time proof (tracked under `#7789`). Given any
feasible `c`-approximation function `alg` for known single-minded players with `1 ≤ v_i ≤ v_max`,
`Wrapper + KSM-PROC` is a game-theoretic dominant-strategy implementation achieving welfare
approximation `1 + 2 * (2 * Nat.log 2 ⌊v_max⌋₊ + 1) * c = O(log(v_max) * c)`. -/
theorem ksmProc_isDominantStrategyImpl_of_alg [Fintype M] (bundle : N → Finset M)
    (hbundle : ∀ i, (bundle i).Nonempty) (v : N → ℝ) (hv : ∀ i, 1 ≤ v i)
    {v_max : ℝ} (hv_le : ∀ i, v i ≤ v_max)
    {alg : (N → ℝ) → Finset N} {c : ℝ} (hc : 0 ≤ c)
    (halg_feas : ∀ w : N → ℝ, (∀ i, 0 ≤ w i) → (alg w : Set N).PairwiseDisjoint bundle)
    (halg_approx : ∀ (w : N → ℝ), (∀ i, 0 ≤ w i) → ∀ W : Finset N,
      (W : Set N).PairwiseDisjoint bundle → ∑ i ∈ W, w i ≤ c * ∑ i ∈ alg w, w i) :
    let players := fun i => SingleValuePlayer.singleMinded (bundle i) (hbundle i) (v i) (hv i)
    (ksmProc bundle alg).IsDominantStrategyImpl players (fun i => ksmDominantStrategy i (v i))
      (1 + 2 * (2 * (Nat.log 2 ⌊v_max⌋₊ : ℝ) + 1) * c) := by
  intro players
  set P := ksmProc bundle alg
  set σStar : N → KsmStrategy N M := fun i => ksmDominantStrategy i (v i)
  have hloc := ksmProc_isLocalApproxOn bundle hbundle v hv hc halg_feas halg_approx
  have hσStar_mem : ∀ i, σStar i ∈ ksmDominantSet i (v i) := fun i =>
    ksmDominantStrategy_mem i (v i)
  obtain ⟨hT, _, _, hrBar⟩ := P.optWelfare_rBar_le hloc hc hv_le hσStar_mem
  obtain ⟨hproper, _, _, hdes, _, _⟩ := hloc σStar hσStar_mem
  -- For KSM players, restricting to `bundle i` does not reduce optimal welfare over `L_J`.
  have hopt_losers : optWelfareOn (wrapperState P σStar (termRound P σStar)).losers
      (fun i => (players i).value) (fun i => (players i).desired) ≤
      optWelfareOn (wrapperState P σStar (termRound P σStar)).losers
        (fun i => (players i).value) (rBarDesired P σStar players) :=
    optWelfareOn_le fun alloc hfeas => by
      classical
      let alloc' : N → Finset M := fun i => if bundle i ⊆ alloc i then bundle i else ∅
      have hfeas' : IsFeasibleAlloc alloc' := fun i₁ i₂ hne => by
        simp only [alloc']
        split_ifs with h1 h2
        · exact (hfeas hne).mono h1 h2
        all_goals simp only [Finset.disjoint_empty_left, Finset.disjoint_empty_right]
      have hw_eq : welfareOn (wrapperState P σStar (termRound P σStar)).losers
            (fun i => (players i).value) (fun i => (players i).desired) alloc =
          welfareOn (wrapperState P σStar (termRound P σStar)).losers
            (fun i => (players i).value) (rBarDesired P σStar players) alloc' :=
        Finset.sum_congr rfl fun i _ => by
          have hbun : (wrapperState P σStar (retireRound P σStar i)).bundle i = bundle i :=
            by rw [ksmProc_bundle_eq]
          by_cases hsub : bundle i ⊆ alloc i
          · have hmem₁ : alloc i ∈ (players i).desired := hsub
            have hmem₂ : alloc' i ∈ rBarDesired P σStar players i := by
              simp only [rBarDesired, restrictedDesired, hbun, alloc', hsub, ↓reduceIte]
              exact ⟨Subset.rfl, Subset.rfl⟩
            simp only [hmem₁, hmem₂, ↓reduceIte]
          · have hmem₁ : alloc i ∉ (players i).desired := hsub
            have hmem₂ : alloc' i ∉ rBarDesired P σStar players i := by
              simp only [rBarDesired, restrictedDesired, hbun, alloc', hsub, ↓reduceIte]
              exact fun h => (hbundle i).ne_empty (Finset.subset_empty.1 h.1)
            simp only [hmem₁, hmem₂, ↓reduceIte]
      exact hw_eq.le.trans (welfareOn_le_optWelfareOn _ _ _ hfeas')
  have hsplit := optWelfare_le_socialWelfare_add_losers hT fun i _ => hdes (termRound P σStar) i
  exact ⟨fun i => ksmDominantStrategy_isDominant bundle alg halg_feas i (players i) Subset.rfl,
    hT, P.isFeasibleAlloc_of_isProperOn hproper, by linarith⟩

end KsmProc

/-! ### Single-Value Players (`1-CA-PROC`, Lemmas 12.47 & 12.49, Claim 12.50) -/

section OneCaProc

variable [Fintype N] [LinearOrder N] [Fintype M] [DecidableEq M]

/-- Items not allocated to any player in `X` under bundle assignment `s` ([Lavi2007], p. 325):
`Free(X, s) = Ω \ ⋃_{i ∈ X} s_i`. -/
@[expose] def freeItems (X : Finset N) (s : N → Finset M) : Finset M :=
  Finset.univ \ X.biUnion s

omit [Fintype N] [LinearOrder N] in
private theorem subset_freeItems_iff (X : Finset N) (s : N → Finset M) (b : Finset M) :
    b ⊆ freeItems X s ↔ ∀ k ∈ X, Disjoint b (s k) := by
  rw [freeItems, Finset.subset_sdiff, and_iff_right (Finset.subset_univ b),
    Finset.disjoint_biUnion_right]

omit [Fintype N] [LinearOrder N] in
private theorem exists_not_disjoint_of_not_subset_freeItems {X : Finset N} {s : N → Finset M}
    {b : Finset M} (h : ¬ b ⊆ freeItems X s) : ∃ l ∈ X, ¬ Disjoint b (s l) := by
  rw [subset_freeItems_iff] at h
  push Not at h
  exact h

/-- Intermediate state visible to player `i` when asked to shrink her bundle during `1-CA-PROC`
([Lavi2007], Definition 12.46, p. 325). -/
structure OneCaShrinkView (N M : Type*) where
  /-- Past wrapper states (strictly earlier iterations). -/
  past : List (WrapperState N M)
  /-- Wrapper state at the start of the current iteration `j`. -/
  state : WrapperState N M
  /-- Current tentative winner allocation `W_j` (with earlier updates in this iteration). -/
  currentWinners : Finset N
  /-- Current max-bidder allocation `M_j` (with earlier updates in this iteration). -/
  currentMax : Finset N
  /-- Current greedy allocation `GREEDY_j` (with earlier updates in this iteration). -/
  currentGreedy : Finset N
  /-- Current bundles `s^{j+1}` (updated for players already processed in this iteration). -/
  currentBundles : N → Finset M

/-- Full-history adaptive strategy for `Wrapper + 1-CA-PROC`. -/
structure OneCaStrategy (N M : Type*) where
  /-- Bundle shrink choice during `1-CA-PROC`: `some b` to shrink to `b`, or `none` to stay
  silent. Invalid bundles are ignored (treated as silent). -/
  shrink : OneCaShrinkView N M → Option (Finset M)
  /-- Step-2 choice when an active nonwinner: `true` to double, `false` to permanently retire. -/
  double : List (WrapperState N M) → WrapperState N M → Finset N → (N → Finset M) → Bool

/-- Validity of a shrink choice `b` in `1-CA-PROC`: nonempty, contained in
`Free(GREEDY_j, s^{j+1}) ∩ s_i^j`, and of cardinality at most `⌊√m⌋` (equivalently `≤ √m`). -/
@[expose] def IsValidShrink (G : Finset N) (s : N → Finset M) (cur b : Finset M) : Prop :=
  b.Nonempty ∧ b ⊆ freeItems G s ∩ cur ∧ b.card ≤ Nat.sqrt (Fintype.card M)

instance (G : Finset N) (s : N → Finset M) (cur b : Finset M) :
    Decidable (IsValidShrink G s cur b) := by
  unfold IsValidShrink
  infer_instance

/-- Descending bid order with deterministic tie-breaking by `≤` on `N`. -/
private def oneCaRel (v : N → ℕ) (i k : N) : Prop :=
  v k < v i ∨ (v k = v i ∧ i ≤ k)

private instance (v : N → ℕ) : DecidableRel (oneCaRel v) := fun i k => by
  unfold oneCaRel; infer_instance

private instance (v : N → ℕ) : Std.Total (oneCaRel v) := ⟨fun a b => by
  unfold oneCaRel
  rcases lt_trichotomy (v a) (v b) with h | h | h
  · exact Or.inr (Or.inl h)
  · exact (le_total a b).imp (fun hab => Or.inr ⟨h.symm, hab⟩) (fun hba => Or.inr ⟨h, hba⟩)
  · exact Or.inl (Or.inl h)⟩

private instance (v : N → ℕ) : IsTrans N (oneCaRel v) := ⟨fun _ _ _ hab hbc => by
  unfold oneCaRel at hab hbc ⊢
  rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
  exacts [Or.inl (h2.trans h1), Or.inl (h2 ▸ h1), Or.inl (h1 ▸ h2),
    Or.inr ⟨h2.trans h1, h1'.trans h2'⟩]⟩

private instance (v : N → ℕ) : Std.Antisymm (oneCaRel v) := ⟨fun _ _ hab hba => by
  unfold oneCaRel at hab hba
  rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hba with h2 | ⟨h2, h2'⟩
  · omega
  · omega
  · omega
  · exact le_antisymm h1' h2'⟩

/-- Accumulator state inside one iteration of `1-CA-PROC` ([Lavi2007], Definition 12.46, p. 325). -/
structure OneCaAcc (N M : Type*) where
  /-- Current tentative winner set `W_j`. -/
  wSet : Finset N
  /-- Current max-bidder candidate set `M_j`. -/
  mSet : Finset N
  /-- Current greedy candidate set `GREEDY_j`. -/
  gSet : Finset N
  /-- Current player bundle assignment `s^{j+1}`. -/
  bundles : N → Finset M

/-- Effective bundle selected for player `i` during one step of `1-CA-PROC`. -/
@[expose] def oneCaPickBundle (σ : N → OneCaStrategy N M) (past : List (WrapperState N M))
    (st : WrapperState N M) (acc : OneCaAcc N M) (i : N) : Finset M :=
  if i ∈ st.winners then acc.bundles i
  else
    let view : OneCaShrinkView N M := ⟨past, st, acc.wSet, acc.mSet, acc.gSet, acc.bundles⟩
    match (σ i).shrink view with
    | some b => if IsValidShrink acc.gSet acc.bundles (acc.bundles i) b then b else acc.bundles i
    | none => acc.bundles i

/-- One player step of the descending-value loop in `1-CA-PROC` ([Lavi2007], Definition 12.46,
p. 325). -/
@[expose] def oneCaStep (σ : N → OneCaStrategy N M) (past : List (WrapperState N M))
    (st : WrapperState N M) (acc : OneCaAcc N M) (i : N) : OneCaAcc N M :=
  let bNew := oneCaPickBundle σ past st acc i
  let sNext := Function.update acc.bundles i bNew
  if bNew.card ≤ Nat.sqrt (Fintype.card M) then
    let wNext := if bNew ⊆ freeItems acc.wSet sNext then insert i acc.wSet else acc.wSet
    let mNext := if bNew ⊆ freeItems acc.mSet sNext then insert i acc.mSet else acc.mSet
    let gNext := if bNew ⊆ freeItems acc.gSet sNext then insert i acc.gSet else acc.gSet
    ⟨wNext, mNext, gNext, sNext⟩
  else
    ⟨acc.wSet, acc.mSet, acc.gSet, sNext⟩

/-- Admission of player `i`, holding the new bundle `b` under bundle assignment `s`, into one of
the candidate sets `W_j`, `M_j`, `GREEDY_j` of `1-CA-PROC`. -/
private def oneCaAdmit (i : N) (b : Finset M) (s : N → Finset M) (A : Finset N) : Finset N :=
  if b.card ≤ Nat.sqrt (Fintype.card M) ∧ b ⊆ freeItems A s then insert i A else A

omit [Fintype N] in
private theorem oneCaStep_eq (σ : N → OneCaStrategy N M) (past : List (WrapperState N M))
    (st : WrapperState N M) (acc : OneCaAcc N M) (i : N) :
    oneCaStep σ past st acc i =
      let bNew := oneCaPickBundle σ past st acc i
      let sNext := Function.update acc.bundles i bNew
      ⟨oneCaAdmit i bNew sNext acc.wSet, oneCaAdmit i bNew sNext acc.mSet,
        oneCaAdmit i bNew sNext acc.gSet, sNext⟩ := by
  dsimp only [oneCaStep, oneCaAdmit]
  by_cases h : (oneCaPickBundle σ past st acc i).card ≤ Nat.sqrt (Fintype.card M) <;>
    simp only [h, true_and, false_and, ↓reduceIte]

omit [Fintype N] in
private theorem oneCaAdmit_bounds (i : N) (b : Finset M) (s : N → Finset M) (A : Finset N) :
    A ⊆ oneCaAdmit i b s A ∧ oneCaAdmit i b s A ⊆ insert i A := by
  unfold oneCaAdmit
  split_ifs
  exacts [⟨Finset.subset_insert _ _, Subset.rfl⟩, ⟨Subset.rfl, Finset.subset_insert _ _⟩]

omit [Fintype N] in
private theorem freeItems_update_of_notMem {X : Finset N} {i : N} (hi : i ∉ X)
    (s : N → Finset M) (b : Finset M) : freeItems X (Function.update s i b) = freeItems X s := by
  rw [freeItems, freeItems, Finset.biUnion_congr rfl fun k hk =>
    Function.update_of_ne (ne_of_mem_of_not_mem hk hi) b s]

omit [Fintype N] in
private theorem self_mem_oneCaAdmit (i : N) (b : Finset M) (s : N → Finset M) (A : Finset N) :
    i ∈ oneCaAdmit i b s A ↔
      i ∈ A ∨ (b.card ≤ Nat.sqrt (Fintype.card M) ∧ b ⊆ freeItems A s) := by
  unfold oneCaAdmit
  split_ifs with h <;> simp only [Finset.mem_insert_self, h, and_self, or_true, or_false]

/-- Index of the three candidate sets (`W_j`, `M_j`, `GREEDY_j`) maintained by `1-CA-PROC`. -/
private inductive OneCaCand | w | m | g

private def OneCaAcc.cand (acc : OneCaAcc N M) : OneCaCand → Finset N
  | .w => acc.wSet
  | .m => acc.mSet
  | .g => acc.gSet

private def OneCaCand.init (st : WrapperState N M) (iMax : N) : OneCaCand → Finset N
  | .w => st.winners
  | .m => {iMax}
  | .g => ∅

omit [Fintype N] in
private theorem oneCaStep_cand (σ : N → OneCaStrategy N M) (past : List (WrapperState N M))
    (st : WrapperState N M) (acc : OneCaAcc N M) (i : N) (c : OneCaCand) :
    (oneCaStep σ past st acc i).cand c =
      oneCaAdmit i (oneCaPickBundle σ past st acc i)
        (Function.update acc.bundles i (oneCaPickBundle σ past st acc i)) (acc.cand c) := by
  rw [oneCaStep_eq]
  cases c <;> rfl

omit [Fintype N] in
/-- Player `i` enters one of the candidate sets `W_j`, `M_j`, `GREEDY_j` at her own step iff her
new bundle is small and free of that set's bundles. -/
private theorem self_mem_oneCaStep {σ : N → OneCaStrategy N M} {past : List (WrapperState N M)}
    {st : WrapperState N M} {acc : OneCaAcc N M} {i : N} (c : OneCaCand) (hi : i ∉ acc.cand c) :
    i ∈ (oneCaStep σ past st acc i).cand c ↔
      (oneCaPickBundle σ past st acc i).card ≤ Nat.sqrt (Fintype.card M) ∧
        oneCaPickBundle σ past st acc i ⊆ freeItems (acc.cand c) acc.bundles := by
  rw [oneCaStep_cand, self_mem_oneCaAdmit, freeItems_update_of_notMem hi, or_iff_right hi]

omit [Fintype N] in
private theorem oneCaStep_cand_bounds (σ : N → OneCaStrategy N M)
    (past : List (WrapperState N M)) (st : WrapperState N M) (acc : OneCaAcc N M) (i : N)
    (c : OneCaCand) :
    acc.cand c ⊆ (oneCaStep σ past st acc i).cand c ∧
      (oneCaStep σ past st acc i).cand c ⊆ insert i (acc.cand c) := by
  rw [oneCaStep_cand]
  exact oneCaAdmit_bounds ..

omit [Fintype N] in
/-- A valid shrink request of a non-winner is granted. -/
private theorem oneCaPickBundle_of_valid {σ : N → OneCaStrategy N M}
    {past : List (WrapperState N M)} {st : WrapperState N M} {acc : OneCaAcc N M} {i : N}
    {b : Finset M} (hW : i ∉ st.winners)
    (hsh : (σ i).shrink ⟨past, st, acc.wSet, acc.mSet, acc.gSet, acc.bundles⟩ = some b)
    (hval : IsValidShrink acc.gSet acc.bundles (acc.bundles i) b) :
    oneCaPickBundle σ past st acc i = b := by
  simp only [oneCaPickBundle, hW, ↓reduceIte, hsh, hval]

omit [Fintype N] in
/-- Without a valid shrink request, the current bundle is kept. -/
private theorem oneCaPickBundle_of_not_valid {σ : N → OneCaStrategy N M}
    {past : List (WrapperState N M)} {st : WrapperState N M} {acc : OneCaAcc N M} {i : N}
    (h : i ∉ st.winners → ∀ b,
      (σ i).shrink ⟨past, st, acc.wSet, acc.mSet, acc.gSet, acc.bundles⟩ = some b →
      ¬ IsValidShrink acc.gSet acc.bundles (acc.bundles i) b) :
    oneCaPickBundle σ past st acc i = acc.bundles i := by
  unfold oneCaPickBundle
  split_ifs with hW
  · rfl
  · dsimp only
    split
    · next b hsh => simp only [h hW b hsh, ↓reduceIte]
    · rfl

omit [Fintype N] in
private theorem oneCaPickBundle_cases (σ : N → OneCaStrategy N M)
    (past : List (WrapperState N M)) (st : WrapperState N M) (acc : OneCaAcc N M) (i : N) :
    oneCaPickBundle σ past st acc i = acc.bundles i ∨
      (i ∉ st.winners ∧
       (σ i).shrink ⟨past, st, acc.wSet, acc.mSet, acc.gSet, acc.bundles⟩ =
         some (oneCaPickBundle σ past st acc i) ∧
       IsValidShrink acc.gSet acc.bundles (acc.bundles i) (oneCaPickBundle σ past st acc i)) := by
  by_cases h : ∃ b, i ∉ st.winners ∧
      (σ i).shrink ⟨past, st, acc.wSet, acc.mSet, acc.gSet, acc.bundles⟩ = some b ∧
      IsValidShrink acc.gSet acc.bundles (acc.bundles i) b
  · obtain ⟨b, hW, hsh, hval⟩ := h
    rw [oneCaPickBundle_of_valid hW hsh hval]
    exact Or.inr ⟨hW, hsh, hval⟩
  · exact Or.inl (oneCaPickBundle_of_not_valid fun hW b hsh hval => h ⟨b, hW, hsh, hval⟩)

omit [Fintype N] in
private theorem oneCaPickBundle_subset (σ : N → OneCaStrategy N M)
    (past : List (WrapperState N M)) (st : WrapperState N M) (acc : OneCaAcc N M) (i : N) :
    oneCaPickBundle σ past st acc i ⊆ acc.bundles i := by
  rcases oneCaPickBundle_cases σ past st acc i with h | ⟨_, _, hval⟩
  · exact h.le
  · exact hval.2.1.trans Finset.inter_subset_right

/-- Choose the highest-value allocation among `W_j`, `M_j`, `GREEDY_j`. -/
private def oneCaSelectBest (v : N → ℕ) (acc : OneCaAcc N M) : Finset N :=
  let sumW := ∑ k ∈ acc.wSet, v k
  let sumM := ∑ k ∈ acc.mSet, v k
  let sumG := ∑ k ∈ acc.gSet, v k
  if sumM ≤ sumW ∧ sumG ≤ sumW then acc.wSet
  else if sumG ≤ sumM then acc.mSet
  else acc.gSet

/-- Full execution of one call to `1-CA-PROC`, returning the final accumulator. -/
private def oneCaRunAcc (σ : N → OneCaStrategy N M) (past : List (WrapperState N M))
    (st : WrapperState N M) : OneCaAcc N M :=
  let active := Finset.univ.filter fun i => 0 < st.val i
  let order := active.sort (oneCaRel st.val)
  match order with
  | [] => ⟨st.winners, ∅, ∅, st.bundle⟩
  | iMax :: _ => order.foldl (oneCaStep σ past st) ⟨st.winners, {iMax}, ∅, st.bundle⟩

private theorem oneCaRunAcc_eq_foldl {σ : N → OneCaStrategy N M} {past : List (WrapperState N M)}
    {st : WrapperState N M} {iMax : N} {tl : List N}
    (hord : (Finset.univ.filter fun i => 0 < st.val i).sort (oneCaRel st.val) = iMax :: tl) :
    oneCaRunAcc σ past st =
      (iMax :: tl).foldl (oneCaStep σ past st) ⟨st.winners, {iMax}, ∅, st.bundle⟩ := by
  dsimp only [oneCaRunAcc]
  rw [hord]

/-- **The `1-CA-PROC` subprocedure** ([Lavi2007], Definition 12.46, p. 325) for single-value
combinatorial auctions. Initializes `s_i^0 = Finset.univ`. -/
def oneCaProc : WrapperProc N M (OneCaStrategy N M) where
  initBundle := fun _ => Finset.univ
  proc σ past st :=
    let acc := oneCaRunAcc σ past st
    (oneCaSelectBest st.val acc, acc.bundles)
  chooseDouble s past st W' s' := s.double past st W' s'

/-- `oneCaProc` initializes every player's bundle to `Finset.univ`. -/
theorem oneCaProc_initBundle :
    (oneCaProc (N := N) (M := M)).initBundle = fun _ => Finset.univ := by rfl

/-- `oneCaProc` delegates step-2 doubling decisions to `OneCaStrategy.double`. -/
theorem oneCaProc_chooseDouble (s : OneCaStrategy N M) (past : List (WrapperState N M))
    (st : WrapperState N M) (W' : Finset N) (s' : N → Finset M) :
    (oneCaProc (N := N) (M := M)).chooseDouble s past st W' s' = s.double past st W' s' := by rfl

/-- Stepping equation for `oneCaProc.proc` given an explicit descending active-player order
`iMax :: tl` (with deterministic tie-breaking by `≤` on `N`). -/
theorem oneCaProc_proc_of_order (σ : N → OneCaStrategy N M) (past : List (WrapperState N M))
    (st : WrapperState N M) {iMax : N} {tl : List N}
    (hnodup : (iMax :: tl).Nodup)
    (hmem : ∀ x, x ∈ Finset.univ.filter (fun i => 0 < st.val i) ↔ x ∈ iMax :: tl)
    (hpair : (iMax :: tl).Pairwise fun i k =>
      st.val k < st.val i ∨ (st.val k = st.val i ∧ i ≤ k)) :
    let acc := (iMax :: tl).foldl (oneCaStep σ past st) ⟨st.winners, {iMax}, ∅, st.bundle⟩
    let sumW := ∑ k ∈ acc.wSet, st.val k
    let sumM := ∑ k ∈ acc.mSet, st.val k
    let sumG := ∑ k ∈ acc.gSet, st.val k
    (oneCaProc (N := N) (M := M)).proc σ past st =
      (if sumM ≤ sumW ∧ sumG ≤ sumW then acc.wSet
       else if sumG ≤ sumM then acc.mSet else acc.gSet,
       acc.bundles) := by
  have hord : (Finset.univ.filter fun i => 0 < st.val i).sort (oneCaRel st.val) = iMax :: tl :=
    ((List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnodup).2 fun x => by
      rw [Finset.mem_sort, hmem]).eq_of_pairwise
      (fun _ _ _ _ h1 h2 => Std.Antisymm.antisymm (r := oneCaRel st.val) _ _ h1 h2)
      (Finset.pairwise_sort _ _) hpair
  dsimp only [oneCaProc, oneCaRunAcc, oneCaSelectBest]
  rw [hord]

/-- **Loser-if-silent** condition for player `i` at a `1-CA-PROC` shrink query ([Lavi2007], §12.5,
p. 325): `v̄ᵢ / 2 ≤ v_i^j`, `i` is not currently in `W_j`, `M_j`, or `GREEDY_j`, and staying silent
cannot place `i` into any of `W_j`, `M_j`, or `GREEDY_j`. -/
@[expose] def IsLoserIfSilent (p : SingleValuePlayer M) (i : N)
    (view : OneCaShrinkView N M) : Prop :=
  p.value / 2 ≤ (view.state.val i : ℝ) ∧
  i ∉ view.currentWinners ∧
  i ∉ view.currentMax ∧
  i ∉ view.currentGreedy ∧
  ¬ ((view.state.bundle i).card ≤ Nat.sqrt (Fintype.card M) ∧
      (view.state.bundle i ⊆ freeItems view.currentWinners view.currentBundles ∨
       view.state.bundle i ⊆ freeItems view.currentMax view.currentBundles ∨
       view.state.bundle i ⊆ freeItems view.currentGreedy view.currentBundles))

/-- **Canonical strategy class `D_i`** for player `i` with valuation `p` in `Wrapper + 1-CA-PROC`
(after [Lavi2007], §12.5, p. 325):
1. Never shrinks to a non-desired bundle.
2. Whenever `IsLoserIfSilent` and a valid desired bundle exists, declares a valid desired bundle.
3. Never doubles above `p.value` and never retires strictly below `p.value / 2`.

Note that `oneCaStrategyClass` excludes some payoff-equivalent genuinely undominated strategies
(at `p.value = 1`, zero-surplus states `st.val i = p.value = 2^k`, unreachable views, and
forced-loss states), so `dominateOneCaStrategy` establishes `VeryWeaklyDominates` rather than
strict-improvement `WeaklyDominates` on the entire complement (`#7789`). -/
@[expose] def oneCaStrategyClass (p : SingleValuePlayer M) (i : N) : Set (OneCaStrategy N M) :=
  {s |
    (∀ view b, s.shrink view = some b →
      IsValidShrink view.currentGreedy view.currentBundles (view.state.bundle i) b →
      b ∈ p.desired) ∧
    (∀ view, IsLoserIfSilent p i view →
      (∃ b, IsValidShrink view.currentGreedy view.currentBundles (view.state.bundle i) b ∧
        b ∈ p.desired) →
      ∃ b, s.shrink view = some b ∧
        IsValidShrink view.currentGreedy view.currentBundles (view.state.bundle i) b ∧
        b ∈ p.desired) ∧
    (∀ past st W' s',
      (p.value < 2 * (st.val i : ℝ) → s.double past st W' s' = false) ∧
      (2 * (st.val i : ℝ) < p.value → s.double past st W' s' = true))}

/-- Noncomputable very-weak-dominance map sending any strategy `st` to a strategy in
`oneCaStrategyClass p i` that never earns less utility than `st` (after [Lavi2007], §12.5, p. 325;
uses `Classical.choose` rather than a polynomial-time dominance transition, `#7789`). -/
@[expose] noncomputable def dominateOneCaStrategy (p : SingleValuePlayer M) (i : N)
    (st : OneCaStrategy N M) : OneCaStrategy N M where
  shrink view := by
    classical
    let fallback : Option (Finset M) :=
      if IsLoserIfSilent p i view then
        if h : ∃ b, IsValidShrink view.currentGreedy view.currentBundles (view.state.bundle i) b ∧
            b ∈ p.desired then some h.choose else none
      else none
    exact match st.shrink view with
    | some b =>
      if IsValidShrink view.currentGreedy view.currentBundles (view.state.bundle i) b ∧
          b ∈ p.desired then some b
      else fallback
    | none => fallback
  double past st' W' s' := by
    classical
    exact if p.value < 2 * (st'.val i : ℝ) then false
    else if 2 * (st'.val i : ℝ) < p.value then true
    else st.double past st' W' s'

omit [Fintype N] [LinearOrder N] in
theorem dominateOneCaStrategy_mem (p : SingleValuePlayer M) (i : N) (st : OneCaStrategy N M) :
    dominateOneCaStrategy p i st ∈ oneCaStrategyClass p i := by
  classical
  refine ⟨?_, ?_, fun past st' W' s' => ?_⟩
  · intro view b hsb _
    dsimp only [dominateOneCaStrategy] at hsb
    cases hst : st.shrink view with
    | none =>
      simp only [hst] at hsb
      split_ifs at hsb with _ h2
      injection hsb with hb; exact hb ▸ h2.choose_spec.2
    | some b₀ =>
      simp only [hst] at hsb
      split_ifs at hsb with h0 _ h2
      · injection hsb with hb; exact hb ▸ h0.2
      · injection hsb with hb; exact hb ▸ h2.choose_spec.2
  · intro view hlis hex
    dsimp only [dominateOneCaStrategy]
    cases hst : st.shrink view with
    | none =>
      simp only [hlis, hex, ↓reduceDIte, ↓reduceIte]
      exact ⟨hex.choose, rfl, hex.choose_spec⟩
    | some b₀ =>
      by_cases h0 : IsValidShrink view.currentGreedy view.currentBundles (view.state.bundle i) b₀ ∧
          b₀ ∈ p.desired
      · simp only [h0]
        exact ⟨b₀, rfl, h0⟩
      · simp only [h0, ↓reduceIte, hlis, hex, ↓reduceDIte]
        exact ⟨hex.choose, rfl, hex.choose_spec⟩
  · dsimp only [dominateOneCaStrategy]
    exact ⟨fun hgt => by simp only [hgt, ↓reduceIte],
      fun hlt => by simp only [not_lt.2 hlt.le, hlt, ↓reduceIte]⟩

/-! #### Loop invariants for `1-CA-PROC` -/

private structure OneCaSetInv (init active : Finset N) (visited : List N)
    (s : N → Finset M) (A : Finset N) : Prop where
  sub_active : A ⊆ active
  init_sub : init ⊆ A
  sub_init_or_visited : ∀ k ∈ A, k ∈ init ∨ k ∈ visited
  pw : (A : Set N).PairwiseDisjoint s
  pareto : ∀ k ∈ visited, k ∉ A → (s k).card ≤ Nat.sqrt (Fintype.card M) →
    ∃ l ∈ A, ¬ Disjoint (s k) (s l)

private structure OneCaFoldInv (st : WrapperState N M) (active : Finset N) (iMax : N)
    (visited : List N) (acc : OneCaAcc N M) : Prop where
  cand : ∀ c : OneCaCand, OneCaSetInv (c.init st iMax) active visited acc.bundles (acc.cand c)
  bundle_sub : ∀ k, acc.bundles k ⊆ st.bundle k
  bundle_unvisited : ∀ k, k ∉ visited → acc.bundles k = st.bundle k
  bundle_nonempty : ∀ k, (acc.bundles k).Nonempty
  bundle_dichotomy : ∀ k,
    acc.bundles k = Finset.univ ∨ (acc.bundles k).card ≤ Nat.sqrt (Fintype.card M)
  g_small : ∀ k ∈ acc.gSet, (acc.bundles k).card ≤ Nat.sqrt (Fintype.card M)
  g_first_shrink : ∀ k ∈ visited, (st.bundle k).card = Fintype.card M →
    (acc.bundles k).card < Fintype.card M → k ∈ acc.gSet

omit [Fintype N] in
private theorem oneCaStep_preserves_inv (σ : N → OneCaStrategy N M)
    (past : List (WrapperState N M)) (st : WrapperState N M) (active : Finset N) (iMax : N)
    (visited : List N) (acc : OneCaAcc N M) (i : N)
    (hinv : OneCaFoldInv st active iMax visited acc)
    (hi_act : i ∈ active) (hi_fresh : i ∉ visited)
    (hiMax_first : i = iMax → visited = []) :
    OneCaFoldInv st active iMax (i :: visited) (oneCaStep σ past st acc i) ∧
    (∀ c : OneCaCand, acc.cand c ⊆ (oneCaStep σ past st acc i).cand c) ∧
    (∀ k, k ≠ i → (oneCaStep σ past st acc i).bundles k = acc.bundles k) := by
  set bNew := oneCaPickBundle σ past st acc i
  set sNext := Function.update acc.bundles i bNew
  have hbi_eq : acc.bundles i = st.bundle i := hinv.bundle_unvisited i hi_fresh
  have hb_cases := oneCaPickBundle_cases σ past st acc i
  have hsNext_ne : ∀ k, k ≠ i → sNext k = acc.bundles k := fun k hk =>
    Function.update_of_ne hk bNew acc.bundles
  have hsNext_self : sNext i = bNew := Function.update_self i bNew acc.bundles
  have hsNext_sub (k : N) : sNext k ⊆ acc.bundles k := by
    by_cases hki : k = i
    · subst hki; rw [hsNext_self]; exact oneCaPickBundle_subset ..
    · rw [hsNext_ne k hki]
  have hg_vis {k : N} (hk : k ∈ acc.gSet) : k ∈ visited :=
    ((hinv.cand .g).sub_init_or_visited k hk).resolve_left (Finset.notMem_empty _)
  have hsNext_g : ∀ k ∈ acc.gSet, sNext k = acc.bundles k := fun k hk =>
    hsNext_ne k fun h => hi_fresh (h ▸ hg_vis hk)
  have hsNext_pres (c : OneCaCand) : ∀ k ∈ visited, ∀ l ∈ acc.cand c, sNext l = acc.bundles l := by
    intro k hk l hl
    cases c with
    | w =>
      by_cases hli : l = i
      · subst hli
        have hiW := ((hinv.cand .w).sub_init_or_visited l hl).resolve_right hi_fresh
        rw [hsNext_self]; exact oneCaPickBundle_of_not_valid fun h => absurd hiW h
      · exact hsNext_ne l hli
    | m =>
      refine hsNext_ne l fun hli => ?_
      have hlm : l = iMax := Finset.mem_singleton.1
        (((hinv.cand .m).sub_init_or_visited l hl).resolve_right (hli ▸ hi_fresh))
      exact List.not_mem_nil (hiMax_first (hli ▸ hlm) ▸ hk)
    | g => exact hsNext_g l hl
  have hbun_prop {P : Finset M → Prop} (hP : ∀ k, P (acc.bundles k))
      (hvalP : ∀ {b}, IsValidShrink acc.gSet acc.bundles (acc.bundles i) b → P b) (k : N) :
      P (sNext k) := by
    by_cases hki : k = i
    · subst hki; rw [hsNext_self]
      rcases hb_cases with h | ⟨_, _, hval⟩
      · dsimp only [bNew]; rw [h]; exact hP k
      · exact hvalP hval
    · rw [hsNext_ne k hki]; exact hP k
  have hbundles_eq : (oneCaStep σ past st acc i).bundles = sNext :=
    congrArg OneCaAcc.bundles (oneCaStep_eq σ past st acc i)
  refine ⟨⟨fun c => ?_, fun k => hbundles_eq ▸ (hsNext_sub k).trans (hinv.bundle_sub k),
    fun k hk => ?_, hbundles_eq ▸ hbun_prop hinv.bundle_nonempty fun h => h.1,
    hbun_prop (P := fun b => b = Finset.univ ∨ b.card ≤ Nat.sqrt (Fintype.card M))
      hinv.bundle_dichotomy (fun h => Or.inr h.2.2) |> (hbundles_eq ▸ ·), ?_, ?_⟩,
    fun c => (oneCaStep_cand_bounds ..).1, fun k hk => hbundles_eq ▸ hsNext_ne k hk⟩
  · rw [hbundles_eq, oneCaStep_cand]
    have hA := hinv.cand c
    obtain ⟨hsub, hupper⟩ := oneCaAdmit_bounds i bNew sNext (acc.cand c)
    refine ⟨hupper.trans (Finset.insert_subset_iff.2 ⟨hi_act, hA.sub_active⟩),
      hA.init_sub.trans hsub,
      fun k hk => (Finset.mem_insert.1 (hupper hk)).elim (fun h => Or.inr (h ▸ List.mem_cons_self))
        fun hk' => (hA.sub_init_or_visited k hk').imp_right (List.mem_cons_of_mem i),
      ?_, fun k hk hkNotA' hkCard => ?_⟩
    · have hpw0 : (acc.cand c : Set N).PairwiseDisjoint sNext := fun a ha b hb hne =>
        (hA.pw ha hb hne).mono (hsNext_sub a) (hsNext_sub b)
      unfold oneCaAdmit
      split_ifs with h
      · rw [Finset.coe_insert]
        exact hpw0.insert fun k hk _ => by
          rw [hsNext_self]; exact (subset_freeItems_iff _ _ _).1 h.2 k hk
      · exact hpw0
    · rcases List.mem_cons.1 hk with rfl | hkvis
      · rw [hsNext_self] at hkCard ⊢
        obtain ⟨l, hl, hnd⟩ := exists_not_disjoint_of_not_subset_freeItems fun hf =>
          hkNotA' ((self_mem_oneCaAdmit ..).2 (Or.inr ⟨hkCard, hf⟩))
        exact ⟨l, hsub hl, hnd⟩
      · have hkne : k ≠ i := fun h => hi_fresh (h ▸ hkvis)
        rw [hsNext_ne k hkne] at hkCard ⊢
        obtain ⟨l, hl, hnd⟩ := hA.pareto k hkvis (fun h => hkNotA' (hsub h)) hkCard
        exact ⟨l, hsub hl, by rw [hsNext_pres c k hkvis l hl]; exact hnd⟩
  · rw [List.mem_cons, not_or] at hk
    rw [hbundles_eq, hsNext_ne k hk.1]; exact hinv.bundle_unvisited k hk.2
  · intro k hk; rw [hbundles_eq]
    change k ∈ (oneCaStep σ past st acc i).cand .g at hk
    rw [oneCaStep_cand] at hk
    by_cases hkG : k ∈ acc.gSet
    · rw [hsNext_g k hkG]; exact hinv.g_small k hkG
    · obtain rfl := (Finset.mem_insert.1 ((oneCaAdmit_bounds ..).2 hk)).resolve_right hkG
      rw [hsNext_self]
      exact (((self_mem_oneCaAdmit ..).1 hk).resolve_left hkG).1
  · intro k hk hcardM hltM; rw [hbundles_eq] at hltM
    rcases List.mem_cons.1 hk with rfl | hkvis
    · rw [hsNext_self] at hltM
      have hkG : k ∉ acc.gSet := fun h => hi_fresh (hg_vis h)
      rcases hb_cases with h | ⟨_, _, hval⟩
      · exact absurd hcardM (by rw [← hbi_eq, ← h]; exact hltM.ne)
      · exact (self_mem_oneCaStep .g hkG).2 ⟨hval.2.2, hval.2.1.trans Finset.inter_subset_left⟩
    · rw [hsNext_ne k fun h => hi_fresh (h ▸ hkvis)] at hltM
      exact (oneCaStep_cand_bounds σ past st acc i .g).1 (hinv.g_first_shrink k hkvis hcardM hltM)

omit [Fintype N] in
private theorem oneCaFold_preserves_inv (σ : N → OneCaStrategy N M)
    (past : List (WrapperState N M)) (st : WrapperState N M) (active : Finset N) (iMax : N)
    (rem visited : List N) (acc : OneCaAcc N M)
    (hinv : OneCaFoldInv st active iMax visited acc)
    (hnodup : rem.Nodup) (hact : ∀ x ∈ rem, x ∈ active)
    (hdisj : ∀ x ∈ rem, x ∉ visited)
    (hiMax_first : ∀ x ∈ rem, x = iMax → visited = [] ∧ rem.head? = some iMax) :
    let accEnd := rem.foldl (oneCaStep σ past st) acc
    OneCaFoldInv st active iMax (rem.reverse ++ visited) accEnd ∧
    (∀ c : OneCaCand, acc.cand c ⊆ accEnd.cand c) ∧
    (∀ k, k ∉ rem → accEnd.bundles k = acc.bundles k) ∧
    (∀ c : OneCaCand, ∀ k, k ∉ rem → k ∉ acc.cand c → k ∉ accEnd.cand c) := by
  induction rem generalizing visited acc with
  | nil =>
    exact ⟨by simpa only [List.reverse_nil, List.nil_append, List.foldl_nil] using hinv,
      fun _ => Subset.rfl, fun _ _ => rfl, fun _ _ _ h => h⟩
  | cons a tl ih =>
    obtain ⟨ha_not_tl, htl_nodup⟩ := List.nodup_cons.1 hnodup
    obtain ⟨hinv1, hsub1, hbun1⟩ := oneCaStep_preserves_inv σ past st active iMax visited acc a hinv
      (hact a List.mem_cons_self) (hdisj a List.mem_cons_self)
      fun h => (hiMax_first a List.mem_cons_self h).1
    have htl_first : ∀ x ∈ tl, x = iMax → a :: visited = [] ∧ tl.head? = some iMax :=
      fun x hx hxi => by
        have hhead := (hiMax_first x (List.mem_cons_of_mem a hx) hxi).2
        simp only [List.head?_cons, Option.some.injEq] at hhead
        exact absurd (hhead.symm ▸ hxi ▸ hx) ha_not_tl
    obtain ⟨hinv2, hsub2, hbun2, hnot2⟩ := ih (a :: visited) (oneCaStep σ past st acc a) hinv1
      htl_nodup (fun x hx => hact x (List.mem_cons_of_mem a hx))
      (fun x hx hxmem => (List.mem_cons.1 hxmem).elim (fun h => ha_not_tl (h ▸ hx))
        (hdisj x (List.mem_cons_of_mem a hx)))
      htl_first
    have hrev : (a :: tl).reverse ++ visited = tl.reverse ++ (a :: visited) := by
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine ⟨hrev ▸ hinv2, fun c => (hsub1 c).trans (hsub2 c), fun k hk => ?_, fun c k hk hkC => ?_⟩
    · rw [List.mem_cons, not_or] at hk
      rw [List.foldl_cons, hbun2 k hk.2, hbun1 k hk.1]
    · rw [List.mem_cons, not_or] at hk
      exact hnot2 c k hk.2 fun h =>
        (Finset.mem_insert.1 ((oneCaStep_cand_bounds σ past st acc a c).2 h)).elim hk.1 hkC

omit [Fintype N] [LinearOrder N] [Fintype M] [DecidableEq M] in
private theorem oneCaSelectBest_props (v : N → ℕ) (acc : OneCaAcc N M) :
    (∃ c : OneCaCand, oneCaSelectBest v acc = acc.cand c) ∧
    ∀ c : OneCaCand, ∑ k ∈ acc.cand c, v k ≤ ∑ k ∈ oneCaSelectBest v acc, v k := by
  simp only [oneCaSelectBest]
  split_ifs with h1 h2
  · exact ⟨⟨.w, rfl⟩, fun c => by cases c <;> simp only [OneCaAcc.cand] <;> omega⟩
  · exact ⟨⟨.m, rfl⟩, fun c => by cases c <;> simp only [OneCaAcc.cand] <;> omega⟩
  · exact ⟨⟨.g, rfl⟩, fun c => by cases c <;> simp only [OneCaAcc.cand] <;> omega⟩

/-- State invariants maintained across every iteration of `Wrapper + 1-CA-PROC`. -/
private structure OneCaStateInv (st : WrapperState N M) : Prop where
  disj : Disjoint st.winners st.losers
  pw : (st.winners : Set N).PairwiseDisjoint st.bundle
  nonempty : ∀ i, (st.bundle i).Nonempty
  dichotomy : ∀ i, st.bundle i = Finset.univ ∨ (st.bundle i).card ≤ Nat.sqrt (Fintype.card M)

omit [LinearOrder N] [DecidableEq M] in
private theorem oneCaFoldInv_init {st : WrapperState N M} {iMax : N}
    (hlos : ∀ i, i ∈ st.losers ↔ st.val i = 0)
    (hst : OneCaStateInv st)
    (hiMax_act : iMax ∈ Finset.univ.filter fun i => 0 < st.val i) :
    OneCaFoldInv st (Finset.univ.filter fun i => 0 < st.val i) iMax []
      ⟨st.winners, {iMax}, ∅, st.bundle⟩ where
  cand c := by
    cases c with
    | w =>
      exact ⟨fun k hk => Finset.mem_filter.2 ⟨Finset.mem_univ k,
          Nat.pos_of_ne_zero (mt (hlos k).2 (Finset.disjoint_left.1 hst.disj hk))⟩,
        Subset.rfl, fun _ hk => Or.inl hk, hst.pw, fun _ hk => absurd hk List.not_mem_nil⟩
    | m =>
      exact ⟨Finset.singleton_subset_iff.2 hiMax_act, Subset.rfl, fun _ hk => Or.inl hk,
        by simp only [OneCaAcc.cand, Finset.coe_singleton, Set.pairwiseDisjoint_singleton],
        fun _ hk => absurd hk List.not_mem_nil⟩
    | g =>
      exact ⟨Finset.empty_subset _, Subset.rfl, fun _ hk => Or.inl hk,
        by simp only [OneCaAcc.cand, Finset.coe_empty, Set.pairwiseDisjoint_empty],
        fun _ hk => absurd hk List.not_mem_nil⟩
  bundle_sub _ := Subset.rfl
  bundle_unvisited _ _ := rfl
  bundle_nonempty := hst.nonempty
  bundle_dichotomy := hst.dichotomy
  g_small _ hk := absurd hk (Finset.notMem_empty _)
  g_first_shrink _ hk := absurd hk List.not_mem_nil

private theorem oneCaRunAcc_inv (σ : N → OneCaStrategy N M)
    (past : List (WrapperState N M)) (st : WrapperState N M)
    (hlos : ∀ i, i ∈ st.losers ↔ st.val i = 0)
    (hst : OneCaStateInv st)
    (hnotT : st.winners ∪ st.losers ≠ Finset.univ) :
    let active := Finset.univ.filter fun i => 0 < st.val i
    let order := active.sort (oneCaRel st.val)
    ∃ iMax : N, (∃ tl, order = iMax :: tl) ∧
      iMax ∈ active ∧
      (∀ k ∈ active, st.val k ≤ st.val iMax) ∧
      OneCaFoldInv st active iMax order.reverse (oneCaRunAcc σ past st) ∧
      (oneCaSelectBest st.val (oneCaRunAcc σ past st) : Set N).PairwiseDisjoint
        (oneCaRunAcc σ past st).bundles ∧
      Disjoint (oneCaSelectBest st.val (oneCaRunAcc σ past st)) st.losers ∧
      (∀ i, i ∉ oneCaSelectBest st.val (oneCaRunAcc σ past st) ∪ st.losers →
        ∃ l ∈ oneCaSelectBest st.val (oneCaRunAcc σ past st),
          ¬ Disjoint ((oneCaRunAcc σ past st).bundles i) ((oneCaRunAcc σ past st).bundles l)) ∧
      (∀ i, (oneCaRunAcc σ past st).bundles i ⊆ st.bundle i) ∧
      ∑ i ∈ st.winners, st.val i ≤
        ∑ i ∈ oneCaSelectBest st.val (oneCaRunAcc σ past st), st.val i := by
  set active := Finset.univ.filter fun i => 0 < st.val i
  set order := active.sort (oneCaRel st.val)
  have hact_ne : active.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine hnotT (Finset.eq_univ_iff_forall.2 fun i => Finset.mem_union_right _ ((hlos i).2 ?_))
    by_contra hnz
    exact Finset.notMem_empty i
      (hemp ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hnz⟩)
  cases hord : order with
  | nil =>
    obtain ⟨a, ha⟩ := hact_ne
    have ham : a ∈ order := (Finset.mem_sort (oneCaRel st.val)).2 ha
    rw [hord] at ham
    exact (List.not_mem_nil ham).elim
  | cons iMax tl =>
    have hmem_iff : ∀ x, x ∈ iMax :: tl ↔ x ∈ active := fun x => by
      rw [← hord, Finset.mem_sort]
    have hiMax_act : iMax ∈ active := (hmem_iff iMax).1 List.mem_cons_self
    have hiMax_ge : ∀ k ∈ active, st.val k ≤ st.val iMax := fun k hk => by
      rcases List.mem_cons.1 ((hmem_iff k).2 hk) with rfl | hktl
      · exact le_rfl
      · have hpair : (iMax :: tl).Pairwise (oneCaRel st.val) := by
          rw [← hord]; exact active.pairwise_sort (oneCaRel st.val)
        rcases (List.pairwise_cons.1 hpair).1 k hktl with hlt | ⟨heq, _⟩ <;> omega
    have hfold_inv := (oneCaFold_preserves_inv σ past st active iMax (iMax :: tl) []
      ⟨st.winners, {iMax}, ∅, st.bundle⟩ (oneCaFoldInv_init hlos hst hiMax_act)
      (hord ▸ active.sort_nodup (oneCaRel st.val)) (fun x hx => (hmem_iff x).1 hx)
      (fun _ _ => List.not_mem_nil) (fun _ _ _ => ⟨rfl, rfl⟩)).1
    rw [List.append_nil, ← oneCaRunAcc_eq_foldl hord] at hfold_inv
    set acc := oneCaRunAcc σ past st
    set Wout := oneCaSelectBest st.val acc
    obtain ⟨⟨c, hc⟩, hge⟩ := oneCaSelectBest_props st.val acc
    have hWout_inv := hfold_inv.cand c
    have hWout_disj : Disjoint Wout st.losers := Finset.disjoint_left.2 fun k hk hkL =>
      (Finset.mem_filter.1 (hWout_inv.sub_active (hc ▸ hk))).2.ne' ((hlos k).1 hkL)
    have hWout_ne : Wout.Nonempty := by
      have hpos : 0 < ∑ k ∈ Wout, st.val k :=
        lt_of_lt_of_le (Finset.mem_filter.1 hiMax_act).2
          ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            ((hfold_inv.cand .m).init_sub (Finset.mem_singleton_self iMax))).trans (hge .m))
      exact Finset.nonempty_of_ne_empty fun h => by
        simp only [h, Finset.sum_empty, lt_self_iff_false] at hpos
    have hpareto : ∀ i, i ∉ Wout ∪ st.losers →
        ∃ l ∈ Wout, ¬ Disjoint (acc.bundles i) (acc.bundles l) := fun i hi => by
      obtain ⟨hiW, hiL⟩ := Finset.notMem_union.1 hi
      have hi_rev : i ∈ (iMax :: tl).reverse := List.mem_reverse.2 ((hmem_iff i).2
        (Finset.mem_filter.2 ⟨Finset.mem_univ i, Nat.pos_of_ne_zero (mt (hlos i).2 hiL)⟩))
      rcases hfold_inv.bundle_dichotomy i with huniv | hsmall
      · obtain ⟨l, hl⟩ := hWout_ne
        obtain ⟨x, hx⟩ := hfold_inv.bundle_nonempty l
        exact ⟨l, hl, fun hd => Finset.disjoint_left.1 hd (huniv ▸ Finset.mem_univ x) hx⟩
      · dsimp only [Wout] at hiW ⊢
        rw [hc] at hiW ⊢
        exact hWout_inv.pareto i hi_rev hiW hsmall
    refine ⟨iMax, ⟨tl, hord⟩, hiMax_act, hiMax_ge, ?_, ?_, hWout_disj,
      hpareto, hfold_inv.bundle_sub,
      (Finset.sum_le_sum_of_subset (hfold_inv.cand .w).init_sub).trans (hge .w)⟩
    · rw [show active.sort (oneCaRel st.val) = iMax :: tl from hord]; exact hfold_inv
    · rw [show Wout = acc.cand c from hc]; exact hWout_inv.pw

private theorem oneCaStateInv_of_run [Nonempty M] (σ : N → OneCaStrategy N M) (j : ℕ) :
    OneCaStateInv (wrapperState oneCaProc σ j) := by
  induction j with
  | zero =>
    exact ⟨Finset.disjoint_empty_left _, by simp only [wrapperState_zero, initState,
      Finset.coe_empty, Set.pairwiseDisjoint_empty], fun _ => Finset.univ_nonempty,
      fun _ => Or.inl rfl⟩
  | succ j ih =>
    by_cases ht : TerminatedAt oneCaProc σ j
    · rwa [wrapperState_succ_of_terminatedAt ht]
    · set cur := wrapperRunHist oneCaProc σ j
      obtain ⟨_, _, _, _, hfold, hpw, hdisj, _, _, _⟩ :=
        oneCaRunAcc_inv σ cur.2 cur.1 (mem_losers_iff_val_eq_zero oneCaProc σ j) ih ht
      have hW' := wrapperState_succ_winners ht
      have hB' := wrapperState_succ_bundle ht
      exact ⟨disjoint_succ_winners_losers ht hdisj, hW' ▸ hB' ▸ hpw, hB' ▸ hfold.bundle_nonempty,
        hB' ▸ hfold.bundle_dichotomy⟩

private theorem oneCaProc_isProperOn [Nonempty M] (σ : N → OneCaStrategy N M) :
    (oneCaProc (N := N) (M := M)).IsProperOn σ := fun j hnotT => by
  set cur := wrapperRunHist oneCaProc σ j
  obtain ⟨_, _, _, _, _, hpw, hdisj, hpar, hsub, _⟩ := oneCaRunAcc_inv σ cur.2 cur.1
    (mem_losers_iff_val_eq_zero oneCaProc σ j) (oneCaStateInv_of_run σ j) hnotT
  exact ⟨hpw, hdisj, hpar, hsub⟩

private theorem oneCaProc_hasImprovementOn [Nonempty M] (σ : N → OneCaStrategy N M) :
    (oneCaProc (N := N) (M := M)).HasImprovementOn σ := fun j hnotT => by
  set cur := wrapperRunHist oneCaProc σ j
  obtain ⟨_, _, _, _, _, _, _, _, _, himp⟩ := oneCaRunAcc_inv σ cur.2 cur.1
    (mem_losers_iff_val_eq_zero oneCaProc σ j) (oneCaStateInv_of_run σ j) hnotT
  exact himp

/-- `1-CA-PROC` satisfies first-time shrink (Definition 12.48, p. 326) for every strategy profile
`σ`. -/
theorem oneCaProc_hasFirstTimeShrinkOn [Nonempty M] (σ : N → OneCaStrategy N M) :
    (oneCaProc (N := N) (M := M)).HasFirstTimeShrinkOn σ :=
  fun j hnotT i₁ i₂ hne h1eq h1lt h2eq h2lt => by
  set cur := wrapperRunHist oneCaProc σ j
  obtain ⟨_, _, _, _, hfold, _, _, _, _, _⟩ := oneCaRunAcc_inv σ cur.2 cur.1
    (mem_losers_iff_val_eq_zero oneCaProc σ j) (oneCaStateInv_of_run σ j) hnotT
  rw [wrapperState_succ_bundle hnotT] at h1lt h2lt ⊢
  have hmem_g {k : N} (heq : (cur.1.bundle k).card = Fintype.card M)
      (hlt : ((oneCaRunAcc σ cur.2 cur.1).bundles k).card < Fintype.card M) :
      k ∈ (oneCaRunAcc σ cur.2 cur.1).gSet :=
    hfold.g_first_shrink k (by_contra fun hnot =>
      hlt.ne (by rw [hfold.bundle_unvisited k hnot, heq])) heq hlt
  exact (hfold.cand .g).pw (hmem_g h1eq h1lt) (hmem_g h2eq h2lt) hne

/-! #### Turn decomposition for `1-CA-PROC` (shared by very weak dominance and Lemma 12.47) -/

private structure OneCaSplit (σ : N → OneCaStrategy N M) (past : List (WrapperState N M))
    (st : WrapperState N M) (i : N) where
  pre : List N
  suf : List N
  iMax : N
  accBefore : OneCaAcc N M
  split : (Finset.univ.filter fun k => 0 < st.val k).sort (oneCaRel st.val) = pre ++ i :: suf
  head : ∃ tl, (Finset.univ.filter fun k => 0 < st.val k).sort (oneCaRel st.val) = iMax :: tl
  acc_def : accBefore = pre.foldl (oneCaStep σ past st) ⟨st.winners, {iMax}, ∅, st.bundle⟩
  pre_ge : ∀ k ∈ pre, st.val i ≤ st.val k
  i_not_pre : i ∉ pre
  i_not_suf : i ∉ suf
  inv_pre : OneCaFoldInv st (Finset.univ.filter fun k => 0 < st.val k) iMax pre.reverse accBefore
  bi_eq : accBefore.bundles i = st.bundle i
  run_eq : oneCaRunAcc σ past st =
    suf.foldl (oneCaStep σ past st) (oneCaStep σ past st accBefore i)
  cand_sub : ∀ c : OneCaCand, accBefore.cand c ⊆ (oneCaRunAcc σ past st).cand c
  step_cand_sub : ∀ c : OneCaCand,
    (oneCaStep σ past st accBefore i).cand c ⊆ (oneCaRunAcc σ past st).cand c
  bun_end : (oneCaRunAcc σ past st).bundles i = (oneCaStep σ past st accBefore i).bundles i
  bun_pre : ∀ k ∈ pre, (oneCaRunAcc σ past st).bundles k = accBefore.bundles k
  not_cand : ∀ c : OneCaCand,
    i ∉ (oneCaStep σ past st accBefore i).cand c → i ∉ (oneCaRunAcc σ past st).cand c

private theorem oneCaRunAcc_split_at (σ : N → OneCaStrategy N M)
    (past : List (WrapperState N M)) (st : WrapperState N M)
    (hlos : ∀ i, i ∈ st.losers ↔ st.val i = 0)
    (hst : OneCaStateInv st)
    (hnotT : st.winners ∪ st.losers ≠ Finset.univ)
    {i : N} (hi_pos : 0 < st.val i) :
    Nonempty (OneCaSplit σ past st i) := by
  set active := Finset.univ.filter fun k => 0 < st.val k
  set order := active.sort (oneCaRel st.val)
  have hi_act : i ∈ active := Finset.mem_filter.2 ⟨Finset.mem_univ i, hi_pos⟩
  obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem ((Finset.mem_sort (oneCaRel st.val)).2 hi_act)
  have hnodup : (pre ++ i :: suf).Nodup := hsplit ▸ active.sort_nodup (oneCaRel st.val)
  have hi_not_suf : i ∉ suf := (List.nodup_cons.1 hnodup.of_append_right).1
  have hi_not_pre : i ∉ pre := fun h =>
    List.disjoint_of_nodup_append hnodup h List.mem_cons_self
  have hdisj_ps : ∀ x ∈ suf, x ∉ pre := fun x hx hxp =>
    List.disjoint_of_nodup_append hnodup hxp (List.mem_cons_of_mem i hx)
  have hmem_act : ∀ x ∈ pre ++ i :: suf, x ∈ active := fun x hx =>
    (Finset.mem_sort (oneCaRel st.val)).1 (hsplit.symm ▸ hx)
  have hpre_ge : ∀ k ∈ pre, st.val i ≤ st.val k := fun k hk => by
    rcases (List.pairwise_append.1 (hsplit ▸ active.pairwise_sort (oneCaRel st.val))).2.2 k hk i
      List.mem_cons_self with hlt | ⟨heq, _⟩ <;> omega
  obtain ⟨iMax, ⟨tl, hord⟩, hiMax_act, _⟩ := oneCaRunAcc_inv σ past st hlos hst hnotT
  have hhead_cases : (pre = [] ∧ i = iMax) ∨ iMax ∈ pre := by
    have h : pre ++ i :: suf = iMax :: tl := hsplit.symm.trans hord
    cases pre with
    | nil => exact .inl ⟨rfl, (List.cons.inj h).1⟩
    | cons a l => exact .inr ((List.cons.inj h).1 ▸ List.mem_cons_self)
  have hinv_pre := (oneCaFold_preserves_inv σ past st active iMax pre []
    ⟨st.winners, {iMax}, ∅, st.bundle⟩ (oneCaFoldInv_init hlos hst hiMax_act) hnodup.of_append_left
    (fun x hx => hmem_act x (List.mem_append_left _ hx)) (fun _ _ => List.not_mem_nil)
    fun x hx hxi => by
      subst hxi
      have h : pre ++ i :: suf = x :: tl := hsplit.symm.trans hord
      cases pre with
      | nil => exact absurd hx List.not_mem_nil
      | cons a l => exact ⟨rfl, by rw [(List.cons.inj h).1]; rfl⟩).1
  rw [List.append_nil] at hinv_pre
  set accBefore := pre.foldl (oneCaStep σ past st) ⟨st.winners, {iMax}, ∅, st.bundle⟩
  obtain ⟨hinv_mid, hsub_i, hbun_i⟩ := oneCaStep_preserves_inv σ past st active iMax pre.reverse
    accBefore i hinv_pre hi_act (by rwa [List.mem_reverse]) fun h =>
      hhead_cases.elim (fun ⟨hp, _⟩ => by rw [hp]; rfl) fun hp => absurd (h ▸ hp) hi_not_pre
  obtain ⟨_, hsub_s, hbun_s, hnot_s⟩ := oneCaFold_preserves_inv σ past st active iMax suf
    (i :: pre.reverse) (oneCaStep σ past st accBefore i) hinv_mid
    (List.nodup_cons.1 hnodup.of_append_right).2
    (fun x hx => hmem_act x (List.mem_append_right _ (List.mem_cons_of_mem i hx)))
    (fun x hx hxmem => (List.mem_cons.1 hxmem).elim (fun h => hi_not_suf (h ▸ hx))
      fun hxp => hdisj_ps x hx (List.mem_reverse.1 hxp))
    fun x hx hxi => by
      subst hxi
      exact hhead_cases.elim (fun ⟨_, h⟩ => absurd (h ▸ hx) hi_not_suf)
        fun hp => absurd hp (hdisj_ps x hx)
  have hrun_eq : oneCaRunAcc σ past st =
      suf.foldl (oneCaStep σ past st) (oneCaStep σ past st accBefore i) := by
    rw [oneCaRunAcc_eq_foldl hord, hord.symm.trans hsplit, List.foldl_append, List.foldl_cons]
  exact ⟨⟨pre, suf, iMax, accBefore, hsplit, ⟨tl, hord⟩, rfl, hpre_ge, hi_not_pre, hi_not_suf,
    hinv_pre, hinv_pre.bundle_unvisited i (by rwa [List.mem_reverse]), hrun_eq,
    fun c => (hsub_i c).trans (hrun_eq ▸ hsub_s c), fun c => hrun_eq ▸ hsub_s c,
    hrun_eq ▸ hbun_s i hi_not_suf,
    fun k hk => by
      rw [hrun_eq, hbun_s k fun h => hdisj_ps k h hk, hbun_i k fun h => hi_not_pre (h ▸ hk)],
    fun c h => hrun_eq ▸ hnot_s c i hi_not_suf h⟩⟩

/-! #### Strategy class `D` invariants and very weak dominance -/

omit [Fintype N] [LinearOrder N] in
private theorem isLoserIfSilent_iff_cand (p : SingleValuePlayer M) (i : N)
    (past : List (WrapperState N M)) (st : WrapperState N M) (acc : OneCaAcc N M) :
    IsLoserIfSilent p i ⟨past, st, acc.wSet, acc.mSet, acc.gSet, acc.bundles⟩ ↔
      p.value / 2 ≤ (st.val i : ℝ) ∧
      (∀ c : OneCaCand, i ∉ acc.cand c) ∧
      ∀ c : OneCaCand, ¬ ((st.bundle i).card ≤ Nat.sqrt (Fintype.card M) ∧
        st.bundle i ⊆ freeItems (acc.cand c) acc.bundles) := by
  simp only [IsLoserIfSilent]
  refine and_congr_right fun _ => ⟨fun ⟨hW, hM, hG, hnf⟩ =>
      ⟨fun c => by cases c <;> assumption, fun c ⟨hc, hf⟩ => hnf ⟨hc, by
        cases c; exacts [.inl hf, .inr (.inl hf), .inr (.inr hf)]⟩⟩,
    fun ⟨hnot, hnf⟩ => ⟨hnot .w, hnot .m, hnot .g, fun ⟨hc, h⟩ => by
      rcases h with h | h | h
      exacts [hnf .w ⟨hc, h⟩, hnf .m ⟨hc, h⟩, hnf .g ⟨hc, h⟩]⟩⟩

private theorem oneCaProc_bundle_prop_of_shrink [Nonempty M] {σ : N → OneCaStrategy N M} {i : N}
    {Q : Finset M → Prop} (hinit : Q Finset.univ)
    (hshrink : ∀ view b, (σ i).shrink view = some b →
      IsValidShrink view.currentGreedy view.currentBundles (view.state.bundle i) b → Q b) (j : ℕ) :
    Q ((wrapperState oneCaProc σ j).bundle i) := by
  induction j with
  | zero => exact hinit
  | succ j ih =>
    by_cases ht : TerminatedAt oneCaProc σ j
    · rwa [wrapperState_succ_of_terminatedAt ht]
    · set cur := wrapperRunHist oneCaProc σ j
      rw [congrFun (wrapperState_succ_bundle ht) i]
      change Q ((oneCaRunAcc σ cur.2 cur.1).bundles i)
      by_cases hpos : 0 < cur.1.val i
      · obtain ⟨sp⟩ := oneCaRunAcc_split_at σ cur.2 cur.1
          (mem_losers_iff_val_eq_zero oneCaProc σ j) (oneCaStateInv_of_run σ j) ht hpos
        simp only [sp.bun_end, oneCaStep_eq, Function.update_self]
        rcases oneCaPickBundle_cases σ cur.2 cur.1 sp.accBefore i with h | ⟨_, hsh, hval⟩
        · rw [h, sp.bi_eq]; exact ih
        · exact hshrink _ _ hsh (sp.bi_eq ▸ hval)
      · obtain ⟨_, _, _, _, hfold, _⟩ := oneCaRunAcc_inv σ cur.2 cur.1
          (mem_losers_iff_val_eq_zero oneCaProc σ j) (oneCaStateInv_of_run σ j) ht
        rw [hfold.bundle_unvisited i fun h => hpos
          (Finset.mem_filter.1 ((Finset.mem_sort (oneCaRel cur.1.val)).1
            (List.mem_reverse.1 h))).2]
        exact ih

private theorem oneCaStrategyClass_invariants [Nonempty M] {σ : N → OneCaStrategy N M}
    {i : N} {p : SingleValuePlayer M} (hσ : σ i ∈ oneCaStrategyClass p i) :
    (∀ j, (wrapperState oneCaProc σ j).bundle i ∈ p.desired) ∧
    (∀ j, ((wrapperState oneCaProc σ j).val i : ℝ) ≤ p.value) ∧
    (∀ j, i ∈ retiredAt oneCaProc σ j →
      p.value / 2 ≤ ((wrapperState oneCaProc σ j).val i : ℝ)) :=
  ⟨oneCaProc_bundle_prop_of_shrink p.univ_mem hσ.1,
    val_le_of_not_double_above p.one_le_value fun past st' W' s' => (hσ.2.2 past st' W' s').1,
    fun _ hi => half_le_val_of_retiredAt (fun past st' W' s' => (hσ.2.2 past st' W' s').2) hi⟩

/-- Intermediate very-weak-dominance step toward [Lavi2007], §12.5 (p. 325); this does NOT
establish strict-improvement `WeaklyDominates` for every strategy outside `oneCaStrategyClass`,
nor polynomial-time computability (`dominateOneCaStrategy` uses `Classical.choose`), both tracked
under `#7789`. Proves that `dominateOneCaStrategy p i st` yields at least as much utility as `st`
against every opponent strategy profile. -/
theorem dominateOneCaStrategy_veryWeaklyDominates [Nonempty M] (p : SingleValuePlayer M) (i : N)
    (st : OneCaStrategy N M) :
    (oneCaProc (N := N) (M := M)).VeryWeaklyDominates p i (dominateOneCaStrategy p i st) st := by
  intro σ
  set P := oneCaProc (N := N) (M := M)
  set σ₁ := Function.update σ i st
  set σ₂ := Function.update σ i (dominateOneCaStrategy p i st)
  have hinv₂ := oneCaStrategyClass_invariants (show σ₂ i ∈ oneCaStrategyClass p i by
    simpa only [σ₂, Function.update_self] using dominateOneCaStrategy_mem p i st)
  have hutil₂_nonneg : 0 ≤ P.utility σ₂ p i :=
    utility_nonneg_of_desired_of_val_le p hinv₂.1 hinv₂.2.1
  by_cases heq : ∀ j, wrapperRunHist P σ₁ j = wrapperRunHist P σ₂ j
  · rw [utility_eq_of_wrapperRunHist_eq p i heq]
  · obtain ⟨j, hj_eq, hm_ne, hnotT₁, _⟩ := exists_first_wrapperRunHist_ne heq
    set cur := wrapperRunHist P σ₁ j
    have hproper₁ := oneCaProc_isProperOn σ₁
    suffices hutil₁_le_zero : P.utility σ₁ p i ≤ 0 by exact hutil₁_le_zero.trans hutil₂_nonneg
    by_cases hproc_eq : oneCaRunAcc σ₁ cur.2 cur.1 = oneCaRunAcc σ₂ cur.2 cur.1
    · -- `oneCaRunAcc` matched, so `σ₁` and `σ₂` must have differed in step 2 (`double`) for `i`.
      obtain ⟨hnotMem, hch_ne⟩ := step_divergence_of_proc_eq hj_eq hm_ne
        (congrArg (fun a => (oneCaSelectBest cur.1.val a, a.bundles)) hproc_eq)
      refine utility_le_zero_of_active_nonwinner hproper₁ p hnotT₁ hnotMem fun hch => ?_
      simp only [oneCaProc_chooseDouble, σ₁, Function.update_self] at hch
      have hdom_false := Bool.eq_false_iff.2 fun h => hch_ne (hch.trans h.symm)
      dsimp only [P, oneCaProc, dominateOneCaStrategy] at hdom_false
      split_ifs at hdom_false with hgt _
      · exact hgt.le
      · exact Bool.noConfusion (hch.symm.trans hdom_false)
    · -- `oneCaRunAcc` differed at iteration `j`: `i` is active and `oneCaPickBundle` differed.
      have hfold_agree : ∀ (xs : List N) (acc : OneCaAcc N M), i ∉ xs →
          xs.foldl (oneCaStep σ₁ cur.2 cur.1) acc = xs.foldl (oneCaStep σ₂ cur.2 cur.1) acc := by
        intro xs
        induction xs with
        | nil => exact fun _ _ => rfl
        | cons a l ih =>
          intro acc hni
          rw [List.mem_cons, not_or] at hni
          rw [List.foldl_cons, List.foldl_cons,
            show oneCaStep σ₁ cur.2 cur.1 acc a = oneCaStep σ₂ cur.2 cur.1 acc a by
              simp only [oneCaStep, oneCaPickBundle, σ₁, σ₂, Function.update_of_ne (Ne.symm hni.1)]]
          exact ih _ hni.2
      have hi_pos : 0 < cur.1.val i := by_contra fun h0 => hproc_eq <| by
        simp only [oneCaRunAcc]
        cases hord : (Finset.univ.filter fun k => 0 < cur.1.val k).sort (oneCaRel cur.1.val) with
        | nil => rfl
        | cons iMax tl =>
          refine hfold_agree (iMax :: tl) _ fun h => h0 ?_
          rw [← hord, Finset.mem_sort, Finset.mem_filter] at h; exact h.2
      obtain ⟨sp⟩ := oneCaRunAcc_split_at σ₁ cur.2 cur.1 (mem_losers_iff_val_eq_zero P σ₁ j)
        (oneCaStateInv_of_run σ₁ j) hnotT₁ hi_pos
      have hpick_ne : oneCaPickBundle σ₁ cur.2 cur.1 sp.accBefore i ≠
          oneCaPickBundle σ₂ cur.2 cur.1 sp.accBefore i := fun hpick => hproc_eq <| by
        obtain ⟨tl, hord⟩ := sp.head
        rw [sp.run_eq, oneCaRunAcc_eq_foldl hord, ← hord, sp.split, List.foldl_append,
          List.foldl_cons, ← hfold_agree sp.pre _ sp.i_not_pre, ← sp.acc_def,
          show oneCaStep σ₁ cur.2 cur.1 sp.accBefore i =
            oneCaStep σ₂ cur.2 cur.1 sp.accBefore i by simp only [oneCaStep, hpick]]
        exact hfold_agree sp.suf _ sp.i_not_suf
      have hiNotW : i ∉ cur.1.winners := fun hW =>
        hpick_ne (by simp only [oneCaPickBundle, hW, ↓reduceIte])
      set view : OneCaShrinkView N M := ⟨cur.2, cur.1, sp.accBefore.wSet, sp.accBefore.mSet,
        sp.accBefore.gSet, sp.accBefore.bundles⟩
      have hσ₁i : σ₁ i = st := Function.update_self i st σ
      have hσ₂i : σ₂ i = dominateOneCaStrategy p i st := Function.update_self i _ σ
      by_cases hst_undes : ∃ b, st.shrink view = some b ∧
          IsValidShrink sp.accBefore.gSet sp.accBefore.bundles (cur.1.bundle i) b ∧ b ∉ p.desired
      · -- Violation 1: `st` shrunk to a valid but undesired bundle `b ∉ p.desired`.
        obtain ⟨b, hsh, hval, hbNotD⟩ := hst_undes
        have hB_j1 : (wrapperState P σ₁ (j + 1)).bundle i = b := by
          rw [congrFun (wrapperState_succ_bundle hnotT₁) i]
          change (oneCaRunAcc σ₁ cur.2 cur.1).bundles i = b
          simp only [sp.bun_end, oneCaStep_eq, Function.update_self]
          exact oneCaPickBundle_of_valid hiNotW (hσ₁i.symm ▸ hsh) (sp.bi_eq.symm ▸ hval)
        refine utility_le_zero_of_winner fun hT₁ _ => ?_
        rw [p.eval_of_not_mem fun hmem => hbNotD (p.upward_closed hmem
          (hB_j1 ▸ bundle_subset_of_isProperOn hproper₁
            (succ_le_termRound_of_not_terminatedAt hT₁ hnotT₁) i))]
        exact Nat.cast_nonneg _
      · -- Violation 2: `st` stayed silent while `IsLoserIfSilent p i view` held.
        push Not at hst_undes
        have hno_valid₁ : ∀ b, st.shrink view = some b →
            ¬ IsValidShrink sp.accBefore.gSet sp.accBefore.bundles (cur.1.bundle i) b :=
          fun b hsh hval => hpick_ne <|
            (oneCaPickBundle_of_valid hiNotW (hσ₁i.symm ▸ hsh) (sp.bi_eq.symm ▸ hval)).trans
            (oneCaPickBundle_of_valid hiNotW (hσ₂i.symm ▸ by
              simp only [dominateOneCaStrategy, view, hsh, hval, hst_undes b hsh hval, and_self,
                ↓reduceIte]) (sp.bi_eq.symm ▸ hval)).symm
        have hsilent : oneCaPickBundle σ₁ cur.2 cur.1 sp.accBefore i = cur.1.bundle i :=
          (oneCaPickBundle_of_not_valid fun _ b hsh hval =>
            hno_valid₁ b (hσ₁i ▸ hsh) (sp.bi_eq ▸ hval)).trans sp.bi_eq
        have hlis : IsLoserIfSilent p i view := by_contra fun hnotLis =>
          hpick_ne (hsilent.trans ((oneCaPickBundle_of_not_valid fun _ b hsh _ => by
            simp only [hσ₂i, dominateOneCaStrategy, view, hnotLis, ↓reduceIte] at hsh
            split at hsh
            · next b₀ h => split_ifs at hsh with hgood; exact hno_valid₁ b₀ h hgood.1
            · cases hsh).trans sp.bi_eq).symm)
        obtain ⟨hval_half, hnotC, hnotFree⟩ :=
          (isLoserIfSilent_iff_cand p i cur.2 cur.1 sp.accBefore).1 hlis
        obtain ⟨c, hc⟩ := (oneCaSelectBest_props cur.1.val (oneCaRunAcc σ₁ cur.2 cur.1)).1
        refine utility_le_zero_of_active_nonwinner hproper₁ p hnotT₁
          (Finset.notMem_union.2 ⟨by
              change i ∉ oneCaSelectBest cur.1.val (oneCaRunAcc σ₁ cur.2 cur.1)
              rw [hc]
              exact sp.not_cand c (by
                rw [self_mem_oneCaStep c (hnotC c), hsilent]; exact hnotFree c),
            fun hL => hi_pos.ne' ((mem_losers_iff_val_eq_zero P σ₁ j i).1 hL)⟩)
          fun _ => by dsimp only [wrapperState]; linarith

/-! #### Lemma 12.47 (`1-CA-PROC` is a `(3 + 2 √m)`-local-approximation) -/

/-- **Lemma 12.47** ([Lavi2007], §12.5, pp. 325–326): `1-CA-PROC` is a
`(3 + 2 * Real.sqrt (Fintype.card M))`-local-approximation with respect to `oneCaStrategyClass`. -/
theorem oneCaProc_isLocalApproxOn [Nonempty M] (players : N → SingleValuePlayer M) :
    (oneCaProc (N := N) (M := M)).IsLocalApproxOn players
      (fun i => oneCaStrategyClass (players i) i)
      (3 + 2 * Real.sqrt (Fintype.card M)) := by
  intro σ hσ
  have hinv_all i := oneCaStrategyClass_invariants (hσ i)
  refine ⟨oneCaProc_isProperOn σ, oneCaProc_hasImprovementOn σ, ?_,
    fun j i => (hinv_all i).1 j, fun j i => (hinv_all i).2.1 j, fun j i hi => (hinv_all i).2.2 j hi⟩
  intro j hnotT
  classical
  set P := oneCaProc (N := N) (M := M)
  set cur := wrapperRunHist P σ j
  set st := cur.1
  set acc := oneCaRunAcc σ cur.2 st
  set Wout := oneCaSelectBest st.val acc
  rw [wrapperState_succ_winners hnotT]
  obtain ⟨iMax, _, _, hiMax_ge, hfold, _⟩ :=
    oneCaRunAcc_inv σ cur.2 st (mem_losers_iff_val_eq_zero P σ j) (oneCaStateInv_of_run σ j) hnotT
  obtain ⟨_, hge⟩ := oneCaSelectBest_props st.val acc
  refine optWelfareOn_le fun alloc hfeas => ?_
  set optW : Finset N := (retiredAt P σ j).filter fun i =>
    alloc i ∈ restrictedDesired (fun k => (players k).desired) st.bundle i
  set m := Fintype.card M
  have hpos : ∀ i ∈ optW, 0 < st.val i := fun i hi => Nat.pos_of_ne_zero
    (mt (mem_losers_iff_val_eq_zero P σ j i).2 (Finset.mem_sdiff.1 (Finset.mem_filter.1 hi).1).2)
  have hle_best : ∀ i ∈ optW, st.val i ≤ ∑ k ∈ Wout, st.val k := fun i hi =>
    (hiMax_ge i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hpos i hi⟩)).trans
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        ((hfold.cand .m).init_sub (Finset.mem_singleton_self iMax))).trans (hge .m))
  set rest := optW \ (acc.mSet ∪ acc.gSet ∪ acc.wSet)
  set smallSet := rest.filter fun i => (alloc i).card ≤ Nat.sqrt m
  set bigSet := rest.filter fun i => ¬ (alloc i).card ≤ Nat.sqrt m
  -- Split `OPT(R̄)` over `M_j`, `GREEDY_j`, `W_j` and the small/large-bundle remainder.
  have hsplit : ∑ i ∈ optW, st.val i ≤ ∑ i ∈ acc.mSet, st.val i + ∑ i ∈ acc.gSet, st.val i +
      ∑ i ∈ acc.wSet, st.val i + (∑ i ∈ smallSet, st.val i + ∑ i ∈ bigSet, st.val i) := by
    have hu (s t) := sum_union_le (s := s) (t := t) (f := st.val) fun _ _ => Nat.zero_le _
    rw [Finset.sum_filter_add_sum_filter_not]
    have hsub : optW ⊆ acc.mSet ∪ acc.gSet ∪ acc.wSet ∪ rest := by
      rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right
    linarith [Finset.sum_le_sum_of_subset (f := st.val) hsub,
      hu (acc.mSet ∪ acc.gSet ∪ acc.wSet) rest, hu (acc.mSet ∪ acc.gSet) acc.wSet,
      hu acc.mSet acc.gSet]
  -- At most `√m` players of `OPT(R̄)` receive more than `√m` items.
  have hbig : ∑ i ∈ bigSet, st.val i ≤ Nat.sqrt m * ∑ k ∈ Wout, st.val k := by
    have hcard : bigSet.card * (Nat.sqrt m + 1) ≤ m :=
      (Finset.card_nsmul_le_sum _ _ _ fun i hi => not_le.1 (Finset.mem_filter.1 hi).2).trans
        ((Finset.card_biUnion fun _ _ _ _ hne => hfeas hne).symm.trans_le (Finset.card_le_univ _))
    have hcard' : bigSet.card ≤ Nat.sqrt m := by_contra fun h =>
      (Nat.lt_succ_sqrt m).not_ge ((Nat.mul_le_mul_right _ (not_le.1 h)).trans hcard)
    exact (Finset.sum_le_card_nsmul _ _ _ fun i hi =>
      hle_best i (Finset.mem_sdiff.1 (Finset.mem_filter.1 hi).1).1).trans
      (by rw [smul_eq_mul]; gcongr)
  -- Charging: each small-bundle player of `OPT(R̄)` outside the three allocations is blocked in
  -- `GREEDY_j` by a higher bidder.
  have hmap_ex : ∀ i ∈ smallSet, ∃ k ∈ acc.gSet,
      ¬ Disjoint (alloc i) (acc.bundles k) ∧ st.val i ≤ st.val k := fun i hi => by
    simp only [smallSet, rest, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union,
      not_or] at hi
    obtain ⟨⟨hiOpt, ⟨hiNotM, hiNotG⟩, hiNotW⟩, hsmall⟩ := hi
    obtain ⟨hiRet, hiDes, hiSub⟩ := Finset.mem_filter.1 hiOpt
    obtain ⟨sp⟩ := oneCaRunAcc_split_at σ cur.2 st (mem_losers_iff_val_eq_zero P σ j)
      (oneCaStateInv_of_run σ j) hnotT (hpos i hiOpt)
    have hnotAcc (c : OneCaCand) : i ∉ acc.cand c := by cases c <;> assumption
    have hnotC (c : OneCaCand) : i ∉ sp.accBefore.cand c := fun h => hnotAcc c (sp.cand_sub c h)
    have hb_sub : oneCaPickBundle σ cur.2 st sp.accBefore i ⊆ st.bundle i :=
      sp.bi_eq ▸ oneCaPickBundle_subset σ cur.2 st sp.accBefore i
    have hlis := (isLoserIfSilent_iff_cand (players i) i cur.2 st sp.accBefore).2
      ⟨(hinv_all i).2.2 j hiRet, hnotC, fun c ⟨hcard_st, hfree⟩ =>
        hnotAcc c (sp.step_cand_sub c ((self_mem_oneCaStep c (hnotC c)).2
          ⟨(Finset.card_le_card hb_sub).trans hcard_st, hb_sub.trans hfree⟩))⟩
    obtain ⟨k, hkG0, hnd⟩ := exists_not_disjoint_of_not_subset_freeItems fun hf => by
      obtain ⟨b, hsh, hval_b, _⟩ := (hσ i).2.1 _ hlis
        ⟨alloc i, ⟨(players i).nonempty_of_mem hiDes, Finset.subset_inter hf hiSub, hsmall⟩, hiDes⟩
      have hpick := oneCaPickBundle_of_valid
        (fun h => hnotC .w ((sp.inv_pre.cand .w).init_sub h)) hsh (sp.bi_eq.symm ▸ hval_b)
      exact hiNotG (sp.step_cand_sub .g ((self_mem_oneCaStep .g (hnotC .g)).2
        (hpick ▸ ⟨hval_b.2.2, hval_b.2.1.trans Finset.inter_subset_left⟩)))
    have hk_pre : k ∈ sp.pre := List.mem_reverse.1
      (((sp.inv_pre.cand .g).sub_init_or_visited k hkG0).resolve_left (Finset.notMem_empty _))
    exact ⟨k, sp.cand_sub .g hkG0, by rwa [sp.bun_pre k hk_pre], sp.pre_ge k hk_pre⟩
  choose! φ hφG hφnd hφle using hmap_ex
  have hsmall : ∑ i ∈ smallSet, st.val i ≤ Nat.sqrt m * ∑ k ∈ Wout, st.val k := by
    rw [← Finset.sum_fiberwise_of_maps_to hφG]
    refine (Finset.sum_le_sum fun k hk => ?_).trans
      (by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ (hge .g))
    have hfib : (smallSet.filter fun i => φ i = k).card ≤ Nat.sqrt m :=
      (Finset.card_le_card_of_forall_subsingleton (fun i x => x ∈ alloc i)
        (fun i hi => by
          obtain ⟨hiS, rfl⟩ := Finset.mem_filter.1 hi
          obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.1 (hφnd i hiS)
          exact ⟨x, hx', hx⟩)
        (fun _ _ _ hi₁ _ hi₂ => by_contra fun hne =>
          Finset.disjoint_left.1 (hfeas hne) hi₁.2 hi₂.2)).trans (hfold.g_small k hk)
    exact (Finset.sum_le_card_nsmul _ _ (st.val k) fun i hi => by
      obtain ⟨hiS, rfl⟩ := Finset.mem_filter.1 hi; exact hφle i hiS).trans
      (by rw [smul_eq_mul]; gcongr)
  have htotal : ∑ i ∈ optW, st.val i ≤ (3 + 2 * Nat.sqrt m) * ∑ k ∈ Wout, st.val k := by
    linarith [show ∑ k ∈ acc.wSet, st.val k ≤ _ from hge .w,
      show ∑ k ∈ acc.mSet, st.val k ≤ _ from hge .m, show ∑ k ∈ acc.gSet, st.val k ≤ _ from hge .g]
  calc welfareOn (retiredAt P σ j) (fun i => (st.val i : ℝ))
        (restrictedDesired (fun k => (players k).desired) st.bundle) alloc
      _ = ∑ i ∈ optW, (st.val i : ℝ) := by simp only [welfareOn, optW, Finset.sum_filter]
      _ ≤ (3 + 2 * Nat.sqrt m) * ∑ k ∈ Wout, (st.val k : ℝ) := by exact_mod_cast htotal
      _ ≤ (3 + 2 * Real.sqrt m) * ∑ k ∈ Wout, (st.val k : ℝ) := by
          gcongr; exact Real.nat_sqrt_le_real_sqrt

/-! #### Claim 12.50, Lemma 12.49, and intermediate step toward Theorem 12.51 -/

omit [DecidableEq M] in
/-- **Claim 12.50** ([Lavi2007], §12.5, p. 326): for any proper procedure starting from
`s_i^0 = Finset.univ` and satisfying first-time shrink, the optimal unrestricted welfare of the
losing players who shrank their bundle (`P = {i ∈ L_J | |s_i^J| < m}`) is at most `J * OPT(R̄)`. -/
theorem WrapperProc.optWelfare_shrunkLosers_le {P : WrapperProc N M Strat}
    {players : N → SingleValuePlayer M} {σ : N → Strat}
    (hinit : P.initBundle = fun _ => Finset.univ)
    (hproper : P.IsProperOn σ) (hfts : P.HasFirstTimeShrinkOn σ)
    (hdes : ∀ i, (wrapperState P σ (termRound P σ)).bundle i ∈ (players i).desired) :
    let J := termRound P σ
    let Pset := (wrapperState P σ J).losers.filter fun i =>
      ((wrapperState P σ J).bundle i).card < Fintype.card M
    optWelfareOn Pset (fun i => (players i).value) (fun i => (players i).desired) ≤
      (J : ℝ) * optWelfareOn (wrapperState P σ J).losers (fun i => (players i).value)
        (rBarDesired P σ players) := by
  classical
  set J := termRound P σ
  set L_J := (wrapperState P σ J).losers
  set Pset := L_J.filter fun i => ((wrapperState P σ J).bundle i).card < Fintype.card M
  let Pj : ℕ → Finset N := fun j => Pset.filter fun i =>
    ((wrapperState P σ j).bundle i).card = Fintype.card M ∧
    ((wrapperState P σ (j + 1)).bundle i).card < Fintype.card M
  have hcover : Pset ⊆ (Finset.range J).biUnion Pj := fun i hi => by
    have hex : ∃ t, ((wrapperState P σ t).bundle i).card < Fintype.card M :=
      ⟨J, (Finset.mem_filter.1 hi).2⟩
    cases hk : Nat.find hex with
    | zero =>
      have := hk ▸ Nat.find_spec hex
      rw [wrapperState_zero, initState, hinit, Finset.card_univ] at this
      exact (lt_irrefl _ this).elim
    | succ j =>
      have hj_le : j + 1 ≤ J := hk ▸ Nat.find_min' hex (Finset.mem_filter.1 hi).2
      have hj_eq : ((wrapperState P σ j).bundle i).card = Fintype.card M :=
        le_antisymm (Finset.card_le_univ _)
          (le_of_not_gt (Nat.find_min hex (hk ▸ Nat.lt_succ_self j)))
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 (by omega),
        Finset.mem_filter.2 ⟨hi, hj_eq, hk ▸ Nat.find_spec hex⟩⟩
  have hper_j : ∀ j ∈ Finset.range J,
      optWelfareOn (Pj j) (fun i => (players i).value) (fun i => (players i).desired) ≤
        optWelfareOn L_J (fun i => (players i).value) (rBarDesired P σ players) := fun j hj => by
    have hj' : j < J := Finset.mem_range.1 hj
    let alloc : N → Finset M := fun i => if i ∈ Pj j then (wrapperState P σ J).bundle i else ∅
    have hfeas : IsFeasibleAlloc alloc := fun i₁ i₂ hne => by
      simp only [alloc]
      split_ifs with h1 h2
      · obtain ⟨_, h1eq, h1lt⟩ := Finset.mem_filter.1 h1
        obtain ⟨_, h2eq, h2lt⟩ := Finset.mem_filter.1 h2
        exact (hfts j (not_terminatedAt_of_lt_termRound hj') hne h1eq h1lt h2eq h2lt).mono
          (bundle_subset_of_isProperOn hproper (Nat.succ_le_of_lt hj') i₁)
          (bundle_subset_of_isProperOn hproper (Nat.succ_le_of_lt hj') i₂)
      all_goals simp only [Finset.disjoint_empty_left, Finset.disjoint_empty_right]
    have hsubL : Pj j ⊆ L_J := fun i hi => (Finset.mem_filter.1 (Finset.mem_filter.1 hi).1).1
    have hsum_le : ∑ i ∈ Pj j, (players i).value ≤
        welfareOn L_J (fun i => (players i).value) (rBarDesired P σ players) alloc :=
      (Finset.sum_congr rfl fun i hi => by
        have hmemR : alloc i ∈ rBarDesired P σ players i := by
          simp only [alloc, hi, ↓reduceIte, rBarDesired, restrictedDesired]
          exact ⟨hdes i, bundle_subset_of_isProperOn hproper
            (mem_retiredAt_retireRound (hsubL hi)).1.le i⟩
        simp only [hmemR, ↓reduceIte]).trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg hsubL fun i _ _ => by
          split_ifs; exacts [(players i).value_pos.le, le_rfl])
    exact (optWelfareOn_le_sum fun i _ => (players i).value_pos.le).trans
      (hsum_le.trans (welfareOn_le_optWelfareOn _ _ _ hfeas))
  calc optWelfareOn Pset (fun i => (players i).value) (fun i => (players i).desired)
    _ ≤ optWelfareOn ((Finset.range J).biUnion Pj) (fun i => (players i).value)
          (fun i => (players i).desired) :=
        optWelfareOn_subset_le hcover fun i _ => (players i).value_pos.le
    _ ≤ ∑ j ∈ Finset.range J, optWelfareOn (Pj j) (fun i => (players i).value)
          (fun i => (players i).desired) :=
        optWelfareOn_biUnion_le _ _ fun _ _ i _ => (players i).value_pos.le
    _ ≤ ∑ _j ∈ Finset.range J,
          optWelfareOn L_J (fun i => (players i).value) (rBarDesired P σ players) :=
        Finset.sum_le_sum hper_j
    _ = (J : ℝ) * optWelfareOn L_J (fun i => (players i).value) (rBarDesired P σ players) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

omit [DecidableEq M] in
/-- **Lemma 12.49** ([Lavi2007], §12.5, pp. 326–327): given any `c`-local-approximation
starting from `s_i^0 = Finset.univ` that satisfies first-time shrink, every strategy profile in `D`
obtains an explicit `(1 + 2 * (2 ⌊log₂ v_max⌋ + 1) * (2 ⌊log₂ v_max⌋ + 2) * c)`-approximation
(`O(log²(v_max) * c)`) to optimal social welfare. -/
theorem WrapperProc.optWelfare_le_of_firstTimeShrink
    {P : WrapperProc N M Strat} {players : N → SingleValuePlayer M} {D : N → Set Strat}
    {c v_max : ℝ} {σ : N → Strat}
    (hinit : P.initBundle = fun _ => Finset.univ)
    (hloc : P.IsLocalApproxOn players D c) (hc : 0 ≤ c)
    (hfts : P.HasFirstTimeShrinkOn σ)
    (hval_le : ∀ i, (players i).value ≤ v_max)
    (hσ : ∀ i, σ i ∈ D i) :
    Terminates P σ ∧ IsFeasibleAlloc (P.alloc σ) ∧
    optWelfare players ≤
      (1 + 2 * (2 * (Nat.log 2 ⌊v_max⌋₊ : ℝ) + 1) * (2 * (Nat.log 2 ⌊v_max⌋₊ : ℝ) + 2) * c) *
        P.socialWelfare σ players := by
  obtain ⟨hproper, _, _, hdes, _, _⟩ := hloc σ hσ
  obtain ⟨hT, hJle, hrBar_J, _⟩ := P.optWelfare_rBar_le hloc hc hval_le hσ
  set J := termRound P σ
  set L_J := (wrapperState P σ J).losers
  set Pset := L_J.filter fun i => ((wrapperState P σ J).bundle i).card < Fintype.card M
  set Uset := L_J.filter fun i => ¬ ((wrapperState P σ J).bundle i).card < Fintype.card M
  have hSW_nonneg : 0 ≤ P.socialWelfare σ players :=
    (socialWelfare_eq_sum_winners hT fun i _ => hdes J i) ▸
      Finset.sum_nonneg fun i _ => (players i).value_pos.le
  -- Unshrunk losers `Uset` still had `s_i^{r_i} = Finset.univ`, so `OPT(Uset) ≤ OPT(R̄)`.
  have hU_le_rBar : optWelfareOn Uset (fun i => (players i).value) (fun i => (players i).desired) ≤
      optWelfareOn L_J (fun i => (players i).value) (rBarDesired P σ players) :=
    (optWelfareOn_mono_des (fun i _ => (players i).value_pos.le) fun i hi b hb => by
      obtain ⟨hiL, hnotlt⟩ := Finset.mem_filter.1 hi
      have hunivJ : (wrapperState P σ J).bundle i = Finset.univ :=
        Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (le_of_not_gt hnotlt))
      exact ⟨hb, (Finset.subset_univ b).trans
        (hunivJ ▸ bundle_subset_of_isProperOn hproper
          (mem_retiredAt_retireRound hiL).1.le i)⟩).trans
      (optWelfareOn_subset_le (Finset.filter_subset _ _) fun i _ => (players i).value_pos.le)
  have hP_le := P.optWelfare_shrunkLosers_le hinit hproper hfts (hdes J)
  have hL_le : optWelfareOn L_J (fun i => (players i).value) (fun i => (players i).desired) ≤
      ((J : ℝ) + 1) * optWelfareOn L_J (fun i => (players i).value)
        (rBarDesired P σ players) := by
    have hsplit : optWelfareOn L_J (fun i => (players i).value) (fun i => (players i).desired) ≤
        optWelfareOn Pset (fun i => (players i).value) (fun i => (players i).desired) +
        optWelfareOn Uset (fun i => (players i).value) (fun i => (players i).desired) := by
      rw [← Finset.filter_union_filter_not_eq (s := L_J)
        (p := fun i => ((wrapperState P σ J).bundle i).card < Fintype.card M)]
      exact optWelfareOn_union_le fun i _ => (players i).value_pos.le
    linarith
  have hopt_bound_J : optWelfare players ≤
      (1 + 2 * (J : ℝ) * ((J : ℝ) + 1) * c) * P.socialWelfare σ players := by
    have h1 := optWelfare_le_socialWelfare_add_losers hT fun i _ => hdes J i
    have h2 : ((J : ℝ) + 1) * optWelfareOn L_J (fun i => (players i).value)
        (rBarDesired P σ players) ≤
        ((J : ℝ) + 1) * (2 * (J : ℝ) * c * P.socialWelfare σ players) :=
      mul_le_mul_of_nonneg_left hrBar_J (by positivity)
    linarith
  refine ⟨hT, P.isFeasibleAlloc_of_isProperOn hproper, hopt_bound_J.trans ?_⟩
  have hJJ : (J : ℝ) * ((J : ℝ) + 1) ≤
      (2 * (Nat.log 2 ⌊v_max⌋₊ : ℝ) + 1) * (2 * (Nat.log 2 ⌊v_max⌋₊ : ℝ) + 2) := by
    cast_nlinarith [hJle]
  nlinarith [mul_nonneg hc hSW_nonneg]

/-- Intermediate step toward [Lavi2007], Theorem 12.51 (§12.5, p. 327; note the printed text
writes `c` where `√m` is intended from Lemma 12.47); this is NOT the cited implementation in
undominated strategies. It establishes only `IsVeryWeaklyDominatedClassImpl` (using reflexive
`VeryWeaklyDominates` without a strict-improvement witness) and omits machine-model polynomial
running time and computable polynomial-time dominance transitions (`dominateOneCaStrategy` uses
`Classical.choose`). In particular, it does NOT rule out genuinely undominated strategies outside
`oneCaStrategyClass`: at `v̄ᵢ = 1`, the silent strategy is a dominant (hence undominated) strategy
collapsing social welfare to `1` against `optWelfare = m` (`oneCaProc_not_isUndominatedImpl_unit`),
and even for `v̄ᵢ > 1`, `oneCaStrategyClass` excludes payoff-equivalent strategies on zero-surplus
(`v̄ᵢ = 2^k`), unreachable, and forced-loss states. The full cited objective remains open under
`#7789`. -/
theorem oneCaProc_isVeryWeaklyDominatedClassImpl [Nonempty M] (players : N → SingleValuePlayer M)
    {v_max : ℝ} (hval_le : ∀ i, (players i).value ≤ v_max) :
    (oneCaProc (N := N) (M := M)).IsVeryWeaklyDominatedClassImpl players
      (fun i => oneCaStrategyClass (players i) i)
      (1 + 2 * (2 * (Nat.log 2 ⌊v_max⌋₊ : ℝ) + 1) * (2 * (Nat.log 2 ⌊v_max⌋₊ : ℝ) + 2) *
        (3 + 2 * Real.sqrt (Fintype.card M))) := by
  refine ⟨fun σ hσ => ?_, fun i st => ⟨dominateOneCaStrategy (players i) i st,
    dominateOneCaStrategy_mem (players i) i st,
    dominateOneCaStrategy_veryWeaklyDominates (players i) i st⟩⟩
  exact (oneCaProc (N := N) (M := M)).optWelfare_le_of_firstTimeShrink
    rfl (oneCaProc_isLocalApproxOn players) (by positivity)
    (oneCaProc_hasFirstTimeShrinkOn σ) hval_le hσ

end OneCaProc

/-- **Unit-value impossibility for `Wrapper + 1-CA-PROC` under genuine weak dominance**:
with initial bid `vᵢ⁰ = 1`, on `m ≥ 2` unit-value single-minded players `players i` desiring `{i}`
at value `1`, the silent strategy is a dominant (hence genuinely undominated) strategy yielding
social welfare `1` against `optWelfare = m`. Consequently, `oneCaProc` admits no `c`-approximate
implementation in genuinely undominated strategies (`IsUndominatedImpl`) for any strategy family
`D` and any `c < m` (in particular refuting the `O(√m)` bound `13 + 8 * √m` for all `m ≥ 100`). -/
theorem oneCaProc_not_isUndominatedImpl_unit {m : ℕ} (hm : 2 ≤ m)
    (D : Fin m → Set (OneCaStrategy (Fin m) (Fin m))) {c : ℝ} (hc : c < (m : ℝ)) :
    let players : Fin m → SingleValuePlayer (Fin m) := fun i =>
      SingleValuePlayer.singleMinded {i} (Finset.singleton_nonempty i) 1 le_rfl
    ¬ (oneCaProc (N := Fin m) (M := Fin m)).IsUndominatedImpl players D c := by
  intro players himpl
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  set P := oneCaProc (N := Fin m) (M := Fin m)
  let stSilent : OneCaStrategy (Fin m) (Fin m) := ⟨fun _ => none, fun _ _ _ _ => false⟩
  let σSilent : Fin m → OneCaStrategy (Fin m) (Fin m) := fun _ => stSilent
  -- Every player's silent strategy is dominant (earns `0` while every strategy earns `≤ 0`).
  have hund : ∀ i : Fin m, P.IsUndominated (players i) i (σSilent i) := fun i =>
    WrapperProc.IsDominantStrategy.isUndominated fun st σ => by
      have hle0 : P.utility (Function.update σ i st) (players i) i ≤ 0 :=
        utility_le_zero_of_winner fun _ hW => by
          have hpos : 1 ≤ (wrapperState P (Function.update σ i st)
              (termRound P (Function.update σ i st))).val i :=
            Nat.one_le_iff_ne_zero.2 (mt (mem_losers_iff_val_eq_zero P _ _ i).2
              (Finset.disjoint_left.1
                (disjoint_winners_losers_of_isProperOn (oneCaProc_isProperOn _) _) hW))
          have heval : (players i).eval ((wrapperState P (Function.update σ i st)
              (termRound P (Function.update σ i st))).bundle i) ≤ 1 := (players i).eval_le_value _
          cast_linarith [hpos, heval]
      have hbun_univ : ∀ j, (wrapperState P (Function.update σ i stSilent) j).bundle i =
          Finset.univ :=
        oneCaProc_bundle_prop_of_shrink (Q := (· = Finset.univ)) rfl fun _ _ h _ => by
          simp only [Function.update_self, stSilent, reduceCtorEq] at h
      exact hle0.trans (utility_nonneg_of_desired_of_val_le (players i)
        (fun j => hbun_univ j ▸ (players i).univ_mem)
        (val_le_of_not_double_above (players i).one_le_value fun _ _ _ _ _ => by
          simp only [P, oneCaProc_chooseDouble, Function.update_self, σSilent, stSilent]))
  -- Under `σSilent`, round 0 leaves every bundle as `Finset.univ` (`card = m > √m`), so only
  -- `iMax` wins and every other player retires immediately: `termRound = 1`, `socialWelfare = 1`.
  have hnotle_sqrt : ¬ (Finset.univ : Finset (Fin m)).card ≤ Nat.sqrt (Fintype.card (Fin m)) := by
    rw [Finset.card_univ, Fintype.card_fin, Nat.le_sqrt]; nlinarith
  have hst0 : wrapperState P σSilent 0 = ⟨fun _ => 1, fun _ => Finset.univ, ∅, ∅⟩ := rfl
  have h0notT : ¬ TerminatedAt P σSilent 0 := fun ht => by
    have hmem : (⟨0, by omega⟩ : Fin m) ∈
        (wrapperState P σSilent 0).winners ∪ (wrapperState P σSilent 0).losers :=
      ht.symm ▸ Finset.mem_univ _
    simp only [hst0, Finset.empty_union, Finset.notMem_empty] at hmem
  have hfold_id : ∀ (xs : List (Fin m)) (acc : OneCaAcc (Fin m) (Fin m)),
      acc.bundles = (fun _ => Finset.univ) →
      xs.foldl (oneCaStep σSilent [] (wrapperState P σSilent 0)) acc = acc := fun xs => by
    induction xs with
    | nil => exact fun _ _ => rfl
    | cons a l ih =>
      intro acc hbun
      have hpick : oneCaPickBundle σSilent [] (wrapperState P σSilent 0) acc a = Finset.univ := by
        simp only [oneCaPickBundle, hst0, Finset.notMem_empty, ↓reduceIte, σSilent, stSilent, hbun]
      have hstep : oneCaStep σSilent [] (wrapperState P σSilent 0) acc a = acc := by
        simp only [oneCaStep, hpick, hbun ▸ Function.update_eq_self a (fun _ => Finset.univ),
          hnotle_sqrt, ↓reduceIte]
      rw [List.foldl_cons, hstep]; exact ih acc hbun
  obtain ⟨iMax, ⟨tl, hord⟩, _⟩ := oneCaRunAcc_inv σSilent [] (wrapperState P σSilent 0)
    (mem_losers_iff_val_eq_zero P σSilent 0) (oneCaStateInv_of_run σSilent 0) h0notT
  have hrun0 : oneCaRunAcc σSilent [] (wrapperState P σSilent 0) =
      ⟨∅, {iMax}, ∅, fun _ => Finset.univ⟩ :=
    (oneCaRunAcc_eq_foldl hord).trans (hfold_id (iMax :: tl) _ rfl)
  have hproc0 : P.proc σSilent [] (wrapperState P σSilent 0) = ({iMax}, fun _ => Finset.univ) := by
    change (oneCaSelectBest _ _, (oneCaRunAcc _ _ _).bundles) = _
    rw [hrun0]
    simp only [oneCaSelectBest, hst0, Finset.sum_empty, Finset.sum_singleton,
      show ¬ (1 : ℕ) ≤ 0 by decide, false_and, Nat.zero_le, ↓reduceIte]
  have hst1_W : (wrapperState P σSilent 1).winners = {iMax} :=
    (wrapperState_succ_winners h0notT).trans (congrArg Prod.fst hproc0)
  have h1T : TerminatedAt P σSilent 1 := Finset.eq_univ_iff_forall.2 fun k => by
    by_cases hki : k = iMax
    · exact Finset.mem_union_left _ (hst1_W ▸ Finset.mem_singleton.2 hki)
    · refine Finset.mem_union_right _ ((mem_losers_iff_val_eq_zero P σSilent 1 k).2 ?_)
      have hnotMem : k ∉ (P.proc σSilent [] (wrapperState P σSilent 0)).1 ∪
          (wrapperState P σSilent 0).losers := by
        rw [hproc0, hst0, Finset.union_empty, Finset.mem_singleton]; exact hki
      rw [wrapperState_succ_val_of_notMem h0notT hnotMem]
      simp only [P, oneCaProc_chooseDouble, σSilent, stSilent, Bool.false_eq_true, ↓reduceIte]
  have hJ : termRound P σSilent = 1 :=
    Nat.le_antisymm (termRound_le_of_terminatedAt h1T)
      (succ_le_termRound_of_not_terminatedAt ⟨1, h1T⟩ h0notT)
  have hSW : P.socialWelfare σSilent players = 1 := by
    rw [socialWelfare_eq_sum_winners ⟨1, h1T⟩ fun k _ => by
      rw [hJ, wrapperState_succ_bundle h0notT]
      change (P.proc σSilent [] (wrapperState P σSilent 0)).2 k ∈ (players k).desired
      rw [congrFun (congrArg Prod.snd hproc0) k]
      exact (players k).univ_mem, hJ, hst1_W, Finset.sum_singleton]
    rfl
  have hopt_ge : (m : ℝ) ≤ optWelfare players := by
    have hw : welfareOn Finset.univ (fun i => (players i).value) (fun i => (players i).desired)
        (fun i => {i}) = (m : ℝ) := by
      classical
      simp only [welfareOn, players, SingleValuePlayer.singleMinded, Set.mem_ofPred_eq,
        Subset.rfl, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
    exact hw ▸ welfareOn_le_optWelfareOn _ _ _ fun _ _ hab => Finset.disjoint_singleton.2 hab
  have happrox := (himpl.approx_of_isUndominated hund).2.2
  rw [hSW, mul_one] at happrox
  linarith

end Cslib.GameTheory.Mechanism.Wrapper

