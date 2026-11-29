/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Query.Matroid.IndepQuery
public import CslibFrontier.Algorithms.Lean.Query.SumQuery
public import CslibFrontier.Algorithms.Lean.Submodular.ApproxMatroidGreedy
public import Cslib.Algorithms.Lean.Query.Bounds
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Separate Marginal-Gain and Independence Query Complexity of Approximate `p`-System Greedy

This module runs `marginalGainMatroidGreedyM` in
`FreeM (SumQuery (MarginalGainQuery α β) (IndepQuery α))`, keeping marginal-gain value-oracle
queries (`SumQuery.countInl`) and independence-oracle queries (`SumQuery.countInr`) strictly
separate from each other and from any concrete oracle implementation
([CalinescuChekuriPalVondrak2011], Appendix B; [FisherNemhauserWolsey1978]).

## Main definitions

* `Cslib.Query.MarginalGainQuery`: query signature `.gain S x` requesting the (approximate)
  marginal gain of inserting `x` into `S`.
* `Cslib.Query.MarginalGainIndepQuery`: `SumQuery (MarginalGainQuery α β) (IndepQuery α)`.
* `Cslib.Query.marginalGainMatroidGreedyQuery`: the approximate-oracle greedy algorithm as a
  query program.

## Main results

* `eval_marginalGainMatroidGreedyQuery`: evaluation agrees with `marginalGainMatroidGreedy`.
* `countInr_marginalGainMatroidGreedyQuery`, `countInl_marginalGainMatroidGreedyQuery`,
  `countInl_le_countInr_marginalGainMatroidGreedyQuery`: exact separate independence- and
  marginal-gain-query counts.
* `two_mul_countInr_marginalGainMatroidGreedyQuery_le`,
  `two_mul_countInl_marginalGainMatroidGreedyQuery_le`,
  `countQueries_marginalGainMatroidGreedyQuery_le`,
  `marginalGainMatroidGreedyQuery_upperBound`: quadratic upper bounds (`≤ n(n + 1)/2` of each
  query kind, `≤ n(n + 1)` total).
* `div_add_mul_le_eval_marginalGainMatroidGreedyQuery`: the `α / (p + α)` approximation guarantee
  for the evaluated query program.

## References

* [CalinescuChekuriPalVondrak2011] Gruia Calinescu, Chandra Chekuri, Martin Pál, and Jan Vondrák,
  *Maximizing a Monotone Submodular Function Subject to a Matroid Constraint*, 2011 (Appendix B;
  exact theorem numbering not verified against primary PDF).
* [FisherNemhauserWolsey1978] Marshall L. Fisher, George L. Nemhauser, and Laurence A. Wolsey,
  *An Analysis of Approximations for Maximizing Submodular Set Functions—II*, 1978. Attributed via
  [CalinescuChekuriPalVondrak2011]; not inspected (paywalled).
-/

public section

open Cslib.Algorithms.Lean.Submodular
open Cslib.Algorithms.Lean.Matroid (IsPSystem)

namespace Cslib.Query

/-- Marginal-gain query signature: `.gain S x` asks for an (approximate) marginal gain of adding
`x` to `S`. -/
inductive MarginalGainQuery (α β : Type) : Type → Type where
  | gain (S : Finset α) (x : α) : MarginalGainQuery α β β

/-- Build a `MarginalGainQuery α β` oracle from `gain : Finset α → α → β`. -/
@[expose] def MarginalGainQuery.oracleOf {α β : Type} (gain : Finset α → α → β) :
    {ι : Type} → MarginalGainQuery α β ι → ι
  | _, .gain S x => gain S x

@[simp] theorem MarginalGainQuery.oracleOf_gain {α β : Type} (gain : Finset α → α → β)
    (S : Finset α) (x : α) : MarginalGainQuery.oracleOf gain (.gain S x) = gain S x := rfl

/-- Disjoint sum of marginal-gain queries (`.inl`) and independence queries (`.inr`). -/
abbrev MarginalGainIndepQuery (α β : Type) : Type → Type :=
  SumQuery (MarginalGainQuery α β) (IndepQuery α)

/-- The marginal-gain greedy algorithm over `p`-systems as a query program charging marginal-gain
and independence queries separately. -/
@[expose] def marginalGainMatroidGreedyQuery {α β : Type} [DecidableEq α] [LinearOrder β]
    (xs : List α) : FreeM (MarginalGainIndepQuery α β) (Finset α) :=
  marginalGainMatroidGreedyM (fun S x => SumQuery.liftInl (.gain S x))
    (fun S => SumQuery.liftInr (.indep S)) xs

/-! ## Shared counting helpers for `filterIndepM` -/

section FilterIndepHelpers

variable {α : Type} [DecidableEq α] {F : Type → Type}
  (oracle : {ι : Type} → SumQuery F (IndepQuery α) ι → ι)

theorem countInl_filterIndepM (S : Finset α) (cs : List α) :
    SumQuery.countInl oracle
      (filterIndepM (fun T => SumQuery.liftInr (.indep T)) S cs) = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [filterIndepM, SumQuery.countInl_bind, SumQuery.countInl_liftInr,
      SumQuery.countInl_map, ih, bind_pure_comp]

theorem countInr_filterIndepM (S : Finset α) (cs : List α) :
    SumQuery.countInr oracle
      (filterIndepM (fun T => SumQuery.liftInr (.indep T)) S cs) = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [filterIndepM, SumQuery.countInr_bind, SumQuery.countInr_liftInr,
      SumQuery.countInr_map, ih, bind_pure_comp, List.length_cons]
    omega

theorem eval_filterIndepM {indep : Finset α → Bool}
    (hi : ∀ T, oracle (.inr (.indep T)) = indep T) (S : Finset α) (cs : List α) :
    (filterIndepM (fun T => SumQuery.liftInr (.indep T)) S cs).eval oracle =
      cs.filter fun c => indep (insert c S) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [filterIndepM, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure, ih, hi,
      List.filter_cons]

theorem length_filter_notMem_add_card {u : List α} (hu : u.Nodup) {S : Finset α}
    (hS : S ⊆ u.toFinset) : (u.filter (· ∉ S)).length + S.card = u.length := by
  have htoFinset : (u.filter (· ∉ S)).toFinset = u.toFinset \ S := Finset.ext fun _ => by simp
  rw [← List.toFinset_card_of_nodup (hu.filter _), htoFinset, Finset.card_sdiff_of_subset hS,
    ← List.toFinset_card_of_nodup hu, Nat.sub_add_cancel (Finset.card_le_card hS)]

end FilterIndepHelpers

/-- Arithmetic bound `2 * ∑ t < k + 1, (n - t) ≤ n * (n + 1)` whenever `k ≤ n`. -/
theorem two_mul_sum_range_sub_le {k n : ℕ} (hk : k ≤ n) :
    2 * ∑ t ∈ Finset.range (k + 1), (n - t) ≤ n * (n + 1) := by
  have hmono : ∑ t ∈ Finset.range (k + 1), (n - t) ≤ ∑ t ∈ Finset.range (n + 1), t :=
    (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hk))).trans_eq
      (by simpa using Finset.sum_range_reflect id (n + 1))
  exact (Nat.mul_le_mul_left 2 hmono).trans_eq (by
    rw [Finset.sum_range_succ', Nat.add_zero]
    exact Finset.two_mul_sum_range_natCast_succ (R := ℕ) n)

section EvalAndCount

variable {α β : Type} [DecidableEq α] [LinearOrder β]

/-- Evaluation against any combined oracle agrees with `marginalGainMatroidGreedy`. -/
@[simp] theorem eval_marginalGainMatroidGreedyQuery
    (oracle : {ι : Type} → MarginalGainIndepQuery α β ι → ι) (xs : List α) :
    (marginalGainMatroidGreedyQuery xs).eval oracle =
      marginalGainMatroidGreedy (fun S x => oracle (.inl (.gain S x)))
        (fun S => oracle (.inr (.indep S))) xs :=
  Id.pure_injective <| by
    simp [marginalGainMatroidGreedyQuery,
      FreeM.isMonadHom_pure_eval oracle |>.map_marginalGainMatroidGreedyM _ _ xs]

variable (oracle : {ι : Type} → MarginalGainIndepQuery α β ι → ι)

omit [DecidableEq α] in
private theorem countInl_scanMarginalGainM (S : Finset α) (best : α) (bestVal : β)
    (cs : List α) :
    SumQuery.countInl oracle
      (scanMarginalGainM (fun T x => SumQuery.liftInl (.gain T x)) S best bestVal cs) =
      cs.length := by
  induction cs generalizing best bestVal with
  | nil => rfl
  | cons c cs ih =>
    simp only [scanMarginalGainM, SumQuery.countInl_bind, SumQuery.countInl_liftInl]
    split_ifs <;> simp [ih, Nat.add_comm]

omit [DecidableEq α] in
private theorem countInr_scanMarginalGainM (S : Finset α) (best : α) (bestVal : β)
    (cs : List α) :
    SumQuery.countInr oracle
      (scanMarginalGainM (fun T x => SumQuery.liftInl (.gain T x)) S best bestVal cs) = 0 := by
  induction cs generalizing best bestVal with
  | nil => rfl
  | cons c cs ih =>
    simp only [scanMarginalGainM, SumQuery.countInr_bind, SumQuery.countInr_liftInl]
    split_ifs <;> simp [ih]

private theorem eval_stepM {gain : Finset α → α → β} {indep : Finset α → Bool}
    (hg : ∀ T x, oracle (.inl (.gain T x)) = gain T x)
    (hi : ∀ T, oracle (.inr (.indep T)) = indep T) (u : List α) (S : Finset α) :
    (approxMatroidGreedyStepM
      (chooseByMarginalGainM (fun T x => SumQuery.liftInl (.gain T x)))
      (fun T => SumQuery.liftInr (.indep T)) u S).eval oracle =
      approxMatroidGreedyStep (chooseByMarginalGain gain) indep u S :=
  Id.pure_injective <| by
    simp [FreeM.isMonadHom_pure_eval oracle |>.map_approxMatroidGreedyStepM _ _ u S,
      FreeM.isMonadHom_pure_eval oracle |>.map_chooseByMarginalGainM, hg, hi]

private theorem countInl_stepM {indep : Finset α → Bool}
    (hi : ∀ T, oracle (.inr (.indep T)) = indep T) (u : List α) (S : Finset α) :
    SumQuery.countInl oracle
      (approxMatroidGreedyStepM
        (chooseByMarginalGainM (fun T x => SumQuery.liftInl (.gain T x)))
        (fun T => SumQuery.liftInr (.indep T)) u S) =
      (feasibleCandidates indep u S).length := by
  simp only [approxMatroidGreedyStepM, SumQuery.countInl_bind, countInl_filterIndepM,
    eval_filterIndepM oracle hi, Nat.zero_add, feasibleCandidates, List.filter_filter]
  cases List.filter (fun a => indep (insert a S) && !decide (a ∈ S)) u <;>
    simp [chooseByMarginalGainM, countInl_scanMarginalGainM, Nat.add_comm]

private theorem countInr_stepM {indep : Finset α → Bool}
    (hi : ∀ T, oracle (.inr (.indep T)) = indep T) (u : List α) (S : Finset α) :
    SumQuery.countInr oracle
      (approxMatroidGreedyStepM
        (chooseByMarginalGainM (fun T x => SumQuery.liftInl (.gain T x)))
        (fun T => SumQuery.liftInr (.indep T)) u S) = (u.filter (· ∉ S)).length := by
  simp only [approxMatroidGreedyStepM, SumQuery.countInr_bind, countInr_filterIndepM,
    eval_filterIndepM oracle hi]
  split <;> simp [chooseByMarginalGainM, countInr_scanMarginalGainM]

private theorem countInr_loopM {gain : Finset α → α → β} {indep : Finset α → Bool}
    (hg : ∀ T x, oracle (.inl (.gain T x)) = gain T x)
    (hi : ∀ T, oracle (.inr (.indep T)) = indep T)
    {u : List α} (hu : u.Nodup) (k : ℕ) {S : Finset α} (hS : S ⊆ u.toFinset)
    (hk : S.card + k = u.length) :
    SumQuery.countInr oracle
      (approxMatroidGreedyLoopM
        (chooseByMarginalGainM (fun T x => SumQuery.liftInl (.gain T x)))
        (fun T => SumQuery.liftInr (.indep T)) u k S) =
      ∑ t ∈ Finset.Ico S.card
        ((approxMatroidGreedyLoop (chooseByMarginalGain gain) indep u k S).card + 1),
        (u.length - t) := by
  induction k generalizing S with
  | zero =>
    simp only [approxMatroidGreedyLoopM, SumQuery.countInr_pure,
      approxMatroidGreedyLoop, Nat.Ico_succ_singleton, Finset.sum_singleton]
    omega
  | succ k ih =>
    simp only [approxMatroidGreedyLoopM, SumQuery.countInr_bind, countInr_stepM oracle hi,
      eval_stepM oracle hg hi, approxMatroidGreedyLoop]
    have hlen := length_filter_notMem_add_card hu hS
    rcases h : approxMatroidGreedyStep (chooseByMarginalGain gain) indep u S with _ | S'
    · simp only [SumQuery.countInr_pure, Nat.add_zero, Nat.Ico_succ_singleton,
        Finset.sum_singleton]
      omega
    · obtain ⟨c, hc, rfl⟩ :=
        exists_of_approxMatroidGreedyStep_eq_some (chooseByMarginalGain_mem gain) h
      obtain ⟨hcu, hcS, -⟩ := mem_feasibleCandidates.mp hc
      have hcard : (insert c S).card = S.card + 1 := Finset.card_insert_of_notMem hcS
      dsimp only
      rw [ih (Finset.insert_subset (List.mem_toFinset.mpr hcu) hS) (by omega), hcard]
      have hlt : S.card <
          (approxMatroidGreedyLoop (chooseByMarginalGain gain)
            indep u k (insert c S)).card + 1 := by
        have := Finset.card_le_card
          (subset_approxMatroidGreedyLoop (chooseByMarginalGain_mem gain) indep u k (insert c S))
        omega
      rw [Finset.sum_eq_sum_Ico_succ_bot hlt]; omega

/-- **Exact independence-query count.** With `n = xs.toFinset.card` distinct ground elements and
greedy output `G`, the program makes `∑ t ∈ range (|G| + 1), (n - t)` independence queries. -/
theorem countInr_marginalGainMatroidGreedyQuery (xs : List α) :
    SumQuery.countInr oracle (marginalGainMatroidGreedyQuery xs) =
      ∑ t ∈ Finset.range
        ((marginalGainMatroidGreedy (fun S x => oracle (.inl (.gain S x)))
          (fun S => oracle (.inr (.indep S))) xs).card + 1), (xs.toFinset.card - t) := by
  simpa only [marginalGainMatroidGreedyQuery, marginalGainMatroidGreedyM,
    approxMatroidGreedyM, marginalGainMatroidGreedy, approxMatroidGreedy,
    Finset.card_empty, ← Finset.range_eq_Ico, List.length_eraseDups] using
    countInr_loopM oracle (fun _ _ => rfl) (fun _ => rfl) (List.nodup_eraseDups xs)
      xs.eraseDups.length (Finset.empty_subset _) (by simp)

private theorem countInl_loopM_chain {gain : Finset α → α → β} {indep : Finset α → Bool}
    (hg : ∀ T x, oracle (.inl (.gain T x)) = gain T x)
    (hi : ∀ T, oracle (.inr (.indep T)) = indep T) (u : List α) (k t : ℕ) :
    SumQuery.countInl oracle
      (approxMatroidGreedyLoopM
        (chooseByMarginalGainM (fun T x => SumQuery.liftInl (.gain T x)))
        (fun T => SumQuery.liftInr (.indep T)) u k
        (approxMatroidGreedyChain (chooseByMarginalGain gain) indep u t)) =
      ∑ s ∈ Finset.range k,
        (feasibleCandidates indep u
          (approxMatroidGreedyChain (chooseByMarginalGain gain) indep u (t + s))).length := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [approxMatroidGreedyLoopM, SumQuery.countInl_bind, countInl_stepM oracle hi,
      eval_stepM oracle hg hi]
    rw [Finset.sum_range_succ', Nat.add_zero]
    rcases h : approxMatroidGreedyStep (chooseByMarginalGain gain) indep u
        (approxMatroidGreedyChain (chooseByMarginalGain gain) indep u t) with _ | S'
    · simp [approxMatroidGreedyStep_eq_none_iff.mp h,
        fun s => approxMatroidGreedyChain_add_of_step_eq_none h (s + 1)]
    · have hS' : S' = approxMatroidGreedyChain (chooseByMarginalGain gain) indep u (t + 1) := by
        rw [approxMatroidGreedyChain_succ, h, Option.getD_some]
      dsimp only
      rw [hS', ih (t + 1), Nat.add_comm]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Nat.add_right_comm, Nat.add_assoc]

/-- **Exact marginal-gain-query count.** Round `t` makes one marginal-gain query per feasible
candidate, so the total count is `∑ t ∈ range n, |feasibleCandidates indep u S_t|`. -/
theorem countInl_marginalGainMatroidGreedyQuery (xs : List α) :
    SumQuery.countInl oracle (marginalGainMatroidGreedyQuery xs) =
      ∑ t ∈ Finset.range xs.toFinset.card,
        (feasibleCandidates (fun S => oracle (.inr (.indep S))) xs.eraseDups
          (approxMatroidGreedyChain
            (chooseByMarginalGain (fun S x => oracle (.inl (.gain S x))))
            (fun S => oracle (.inr (.indep S))) xs.eraseDups t)).length := by
  simpa only [marginalGainMatroidGreedyQuery, marginalGainMatroidGreedyM,
    approxMatroidGreedyM, approxMatroidGreedyChain_zero, Nat.zero_add,
    List.length_eraseDups] using
    countInl_loopM_chain oracle (fun _ _ => rfl) (fun _ => rfl) xs.eraseDups
      xs.eraseDups.length 0

private theorem countInl_le_countInr_loopM {gain : Finset α → α → β} {indep : Finset α → Bool}
    (hg : ∀ T x, oracle (.inl (.gain T x)) = gain T x)
    (hi : ∀ T, oracle (.inr (.indep T)) = indep T) (u : List α) (k : ℕ) (S : Finset α) :
    SumQuery.countInl oracle
        (approxMatroidGreedyLoopM
          (chooseByMarginalGainM (fun T x => SumQuery.liftInl (.gain T x)))
          (fun T => SumQuery.liftInr (.indep T)) u k S) ≤
      SumQuery.countInr oracle
        (approxMatroidGreedyLoopM
          (chooseByMarginalGainM (fun T x => SumQuery.liftInl (.gain T x)))
          (fun T => SumQuery.liftInr (.indep T)) u k S) := by
  induction k generalizing S with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [approxMatroidGreedyLoopM, SumQuery.countInl_bind, SumQuery.countInr_bind,
      countInl_stepM oracle hi, countInr_stepM oracle hi, eval_stepM oracle hg hi]
    have hle : (feasibleCandidates indep u S).length ≤ (u.filter (· ∉ S)).length :=
      List.filter_sublist.length_le
    rcases approxMatroidGreedyStep (chooseByMarginalGain gain) indep u S with _ | S'
    · simpa using hle
    · exact Nat.add_le_add hle (ih S')

/-- Marginal-gain queries never exceed independence queries. -/
theorem countInl_le_countInr_marginalGainMatroidGreedyQuery (xs : List α) :
    SumQuery.countInl oracle (marginalGainMatroidGreedyQuery xs) ≤
      SumQuery.countInr oracle (marginalGainMatroidGreedyQuery xs) :=
  countInl_le_countInr_loopM oracle (fun _ _ => rfl) (fun _ => rfl) _ _ _

/-- At most `n (n + 1) / 2` independence queries (`n = xs.toFinset.card`). -/
theorem two_mul_countInr_marginalGainMatroidGreedyQuery_le (xs : List α) :
    2 * SumQuery.countInr oracle (marginalGainMatroidGreedyQuery xs) ≤
      xs.toFinset.card * (xs.toFinset.card + 1) := by
  rw [countInr_marginalGainMatroidGreedyQuery]
  exact two_mul_sum_range_sub_le (Finset.card_le_card
    (approxMatroidGreedy_subset_toFinset (chooseByMarginalGain_mem _) _ xs))

/-- At most `n (n + 1) / 2` marginal-gain queries (`n = xs.toFinset.card`). -/
theorem two_mul_countInl_marginalGainMatroidGreedyQuery_le (xs : List α) :
    2 * SumQuery.countInl oracle (marginalGainMatroidGreedyQuery xs) ≤
      xs.toFinset.card * (xs.toFinset.card + 1) :=
  (Nat.mul_le_mul_left 2 (countInl_le_countInr_marginalGainMatroidGreedyQuery oracle xs)).trans
    (two_mul_countInr_marginalGainMatroidGreedyQuery_le oracle xs)

/-- Total query bound: at most `n (n + 1)` queries across both oracles. -/
theorem countQueries_marginalGainMatroidGreedyQuery_le (xs : List α) :
    (marginalGainMatroidGreedyQuery xs).countQueries oracle ≤
      xs.toFinset.card * (xs.toFinset.card + 1) := by
  rw [← SumQuery.countInl_add_countInr]
  have h1 := two_mul_countInl_marginalGainMatroidGreedyQuery_le oracle xs
  have h2 := two_mul_countInr_marginalGainMatroidGreedyQuery_le oracle xs
  omega

/-- Uniform `Cslib.Query.UpperBound`: at most `m (m + 1)` total queries on ground lists of length
at most `m`. -/
theorem marginalGainMatroidGreedyQuery_upperBound :
    UpperBound (fun xs : List α => marginalGainMatroidGreedyQuery (β := β) xs)
      List.length (fun m => m * (m + 1)) :=
  UpperBound.of_pointwise
    (fun _ _ h => Nat.mul_le_mul h (Nat.succ_le_succ h))
    (fun oracle xs => (countQueries_marginalGainMatroidGreedyQuery_le oracle xs).trans
      (Nat.mul_le_mul (List.toFinset_card_le xs) (Nat.succ_le_succ (List.toFinset_card_le xs))))

end EvalAndCount

/-! ## `α / (p + α)` approximation guarantee for the query program -/

/-- **`α / (p + α)` approximation for `marginalGainMatroidGreedyQuery`**: under an `r`-approximate
marginal-gain oracle for monotone submodular `f` (`0 ≤ f ∅`, `0 < r`) and an independence oracle
implementing a `p`-system, evaluation achieves `(r / (p + r)) * f O`. -/
theorem div_add_mul_le_eval_marginalGainMatroidGreedyQuery {α β : Type} [DecidableEq α]
    [Field β] [LinearOrder β] [IsStrictOrderedRing β]
    {f : Finset α → β} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {gainOracle : {ι : Type} → MarginalGainQuery α β ι → ι}
    {indepOracle : {ι : Type} → IndepQuery α ι → ι}
    {p : ℕ} (hsys : IsPSystem (fun S => indepOracle (.indep S) = true) p)
    {r : β} (hr : 0 < r)
    (hlo : ∀ S c, indepOracle (.indep S) = true → c ∉ S →
      indepOracle (.indep (insert c S)) = true →
      r * marginalGain f S c ≤ gainOracle (.gain S c))
    (hhi : ∀ S c, indepOracle (.indep S) = true → c ∉ S →
      indepOracle (.indep (insert c S)) = true →
      gainOracle (.gain S c) ≤ marginalGain f S c)
    {xs : List α} {O : Finset α} (hO : indepOracle (.indep O) = true) (hOxs : O ⊆ xs.toFinset) :
    (r / ((p : β) + r)) * f O ≤ f ((marginalGainMatroidGreedyQuery xs).eval
      (SumQuery.combine gainOracle indepOracle)) := by
  rw [eval_marginalGainMatroidGreedyQuery]
  exact div_add_mul_le_marginalGainMatroidGreedy hf hmono hf0 hsys hr hlo hhi hO hOxs

end Cslib.Query
