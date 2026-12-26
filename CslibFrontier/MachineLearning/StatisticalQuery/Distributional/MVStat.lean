/-
Copyright (c) 2026 Edward Lockhart, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.MachineLearning.StatisticalQuery.Distributional.StatDim
public import CslibFrontier.MachineLearning.StatisticalQuery.VStatValid

import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Positivity

/-!
# Adaptive `MVSTAT` Query Lower Bound from Distributional Statistical Dimension

Defines the multivalued statistical query oracle `MVSTAT(t, L)`, randomized adaptive `MVSTAT`
programs `MVStatAlgorithm` built on `Cslib.ProbOracleComp`, and proves the randomized query lower
bound `mvstat_query_lower_bound_of_statDim` (a finite-domain decision version with explicit
constants of [FeldmanPerkinsVempala2018, Theorem 7.3]): any randomized adaptive `q`-query
`MVSTAT(1 / (12 κ² L), L)` algorithm distinguishing `D` from a family `𝒟` of statistical
dimension at least `d` with success probability at least `2 / 3` satisfies `d / (3 L) ≤ q`.

## Randomness and Oracle Model

* **Algorithms**: `MVStatAlgorithm X L` is `ProbOracleComp (MVStatSpec X L) Bool`, allowing
  adaptive `MVSTAT(t, L)` queries interleaved with private finite-uniform draws (`unifFin`) whose
  parameters may depend on prior oracle responses, subject to a structural query budget
  `ProbOracleComp.IsQueryBounded q` (at most `q` external oracle calls on every path; private
  draws are uncharged). Continuous or countably-infinite private randomness outside finite-uniform
  draws is not modeled by `ProbOracleComp`.
* **Oracle quantification**: `mvstat_query_lower_bound_of_statDim` quantifies universally over all
  valid deterministic `MVSTAT(t, L)` answer functions `O` (`IsValidMVStatOracle`) for `D` and for
  each `D' ∈ 𝒟`.

## Main definitions

* `Cslib.MachineLearning.StatisticalQuery.MVStatValid`, `IsValidMVStatOracle`: validity predicates
  for `MVSTAT(t, L)` oracle responses using the shared `vstatTol` tolerance from `VStatValid.lean`.
* `Cslib.MachineLearning.StatisticalQuery.MVStatQuery`, `MVStatSpec`, `MVStatAlgorithm`:
  `MVSTAT(t, L)` query records and randomized adaptive `ProbOracleComp` decision programs.
* `Cslib.MachineLearning.StatisticalQuery.acceptProbMVStat`: acceptance probability of an
  `MVStatAlgorithm` against a deterministic oracle `O`.

## Main results

* `Cslib.MachineLearning.StatisticalQuery.mvstatValid_self`: exact singleton probabilities are valid
  for their own distribution.
* `Cslib.MachineLearning.StatisticalQuery.mvstat_query_lower_bound_of_statDim`: `d / (3 L) ≤ q`
  lower bound for randomized adaptive `ProbOracleComp` `MVSTAT` distinguishers.
-/

public section

namespace Cslib.MachineLearning.StatisticalQuery

open Finset Cslib Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### `MVSTAT(t, L)` oracle and randomized adaptive `ProbOracleComp` algorithms -/

/-- Validity of an `MVSTAT(t, L)` oracle response `v : Fin L → ℝ` for query `(h, 𝒮)` under
distribution `D`. For nonpositive sample budgets `t ≤ 0`, `vstatTol` is `⊤` so every response
vector is valid. -/
@[expose] def MVStatValid {X : Type*} [Fintype X] (t : ℝ) (L : ℕ) (D : PMF X) (h : X → Fin L)
    (𝒮 : Finset (Finset (Fin L))) (v : Fin L → ℝ) : Prop :=
  ∀ Z ∈ 𝒮, ENNReal.ofReal |(∑ ℓ ∈ Z, v ℓ) - mvstatProb L D h Z| ≤ vstatTol (mvstatProb L D h Z) t

/-- The vector of exact singleton probabilities `ℓ ↦ mvstatProb L D h {ℓ}` is a valid
`MVSTAT(t, L)` response for its own distribution `D`. -/
theorem mvstatValid_self {X : Type*} [Fintype X] (t : ℝ) (L : ℕ) (D : PMF X)
    (h : X → Fin L) (𝒮 : Finset (Finset (Fin L))) :
    MVStatValid t L D h 𝒮 (fun ℓ ↦ mvstatProb L D h {ℓ}) := by
  intro Z _
  rw [← mvstatProb_eq_sum_singleton L D h Z, sub_self, abs_zero, ENNReal.ofReal_zero]
  exact zero_le

/-- An `MVSTAT(t, L)` oracle is valid for `D` if it returns a valid vector for every query
`(h, 𝒮)`. -/
@[expose] def IsValidMVStatOracle {X : Type*} [Fintype X] (t : ℝ) (L : ℕ) (D : PMF X)
    (O : (X → Fin L) → Finset (Finset (Fin L)) → (Fin L → ℝ)) : Prop :=
  ∀ h 𝒮, MVStatValid t L D h 𝒮 (O h 𝒮)

/-- An `MVSTAT(t, L)` query on domain `X`: a partition function `func : X → Fin L` together with a
finite family `subsets` of events over `Fin L`. -/
@[ext]
structure MVStatQuery (X : Type*) (L : ℕ) where
  /-- Partition function mapping domain points into `L` bins. -/
  func : X → Fin L
  /-- Family of subsets of `Fin L` on which the oracle response must satisfy the tolerance. -/
  subsets : Finset (Finset (Fin L))

/-- Oracle specification for `MVSTAT(t, L)`: each query receives a response vector `Fin L → ℝ`. -/
abbrev MVStatSpec (X : Type*) (L : ℕ) : OracleSpec (MVStatQuery X L) := fun _ => Fin L → ℝ

/-- A randomized adaptive `MVSTAT(t, L)` decision algorithm with private finite-uniform
randomness (`ProbOracleComp`). -/
abbrev MVStatAlgorithm (X : Type*) (L : ℕ) := ProbOracleComp (MVStatSpec X L) Bool

/-- Acceptance probability (probability of outputting `true`) of a randomized adaptive
`MVSTAT(t, L)` algorithm against a deterministic oracle `O`. -/
noncomputable def acceptProbMVStat {X : Type*} {L : ℕ}
    (O : (X → Fin L) → Finset (Finset (Fin L)) → (Fin L → ℝ))
    (A : MVStatAlgorithm X L) : ℝ :=
  (OracleComp.evalWith
    (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (O q.func q.subsets)))
    A true).toReal

/-- Unfolding `acceptProbMVStat`. -/
theorem acceptProbMVStat_eq {X : Type*} {L : ℕ}
    (O : (X → Fin L) → Finset (Finset (Fin L)) → (Fin L → ℝ)) (A : MVStatAlgorithm X L) :
    acceptProbMVStat O A =
      (OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (O q.func q.subsets)))
        A true).toReal := by
  rfl

/-- Returning a constant Boolean `b` accepts with probability `1` if `b = true` and `0`
otherwise. -/
theorem acceptProbMVStat_pure {X : Type*} {L : ℕ}
    (O : (X → Fin L) → Finset (Finset (Fin L)) → (Fin L → ℝ)) (b : Bool) :
    acceptProbMVStat O (pure b) = if b then 1 else 0 := by
  cases b <;> simp [acceptProbMVStat_eq]

/-- Every `acceptProbMVStat` value lies in `[0, 1]`. -/
theorem acceptProbMVStat_mem_Icc {X : Type*} {L : ℕ}
    (O : (X → Fin L) → Finset (Finset (Fin L)) → (Fin L → ℝ)) (A : MVStatAlgorithm X L) :
    0 ≤ acceptProbMVStat O A ∧ acceptProbMVStat O A ≤ 1 := by
  rw [acceptProbMVStat_eq]
  exact ⟨ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)⟩

/-- Evaluating `acceptProbMVStat` across a private uniform draw averages over `Fin (m + 1)`. -/
theorem acceptProbMVStat_unif_bind {X : Type*} {L : ℕ}
    (O : (X → Fin L) → Finset (Finset (Fin L)) → (Fin L → ℝ)) (m : ℕ)
    (cont : Fin (m + 1) → MVStatAlgorithm X L) :
    acceptProbMVStat O (OracleComp.query (Sum.inl m) >>= cont) =
      (∑ r : Fin (m + 1), acceptProbMVStat O (cont r)) / (m + 1 : ℝ) := by
  simp only [acceptProbMVStat_eq, OracleComp.evalWith_bind, OracleComp.evalWith_query,
    ProbComp.unifOracle, PMF.uniformOfFintype_bind_apply_toReal,
    Fintype.card_fin, Nat.cast_add, Nat.cast_one]

/-- Evaluating `acceptProbMVStat` across an `MVSTAT` query feeds `O q.func q.subsets` to the
continuation. -/
theorem acceptProbMVStat_query_bind {X : Type*} {L : ℕ}
    (O : (X → Fin L) → Finset (Finset (Fin L)) → (Fin L → ℝ)) (q : MVStatQuery X L)
    (cont : (Fin L → ℝ) → MVStatAlgorithm X L) :
    acceptProbMVStat O (OracleComp.query (Sum.inr q) >>= cont) =
      acceptProbMVStat O (cont (O q.func q.subsets)) := by
  simp [acceptProbMVStat_eq, OracleComp.evalWith_bind, OracleComp.evalWith_query, PMF.pure_bind]

/-! ### Subset-level deviation and reference-oracle validity -/

/-- Aggregating per-bin deviations $|p'_\ell - p_\ell| \le \kappa \sqrt{p_\ell}$ over any subset
`W : Finset (Fin L)` via Cauchy–Schwarz yields
$|p_W - p'_W| \le (\kappa \sqrt{L}) \sqrt{p_W}$. -/
private theorem abs_mvstatProb_sub_le_of_binwise {X : Type*} [Fintype X] {L : ℕ}
    {D D' : PMF X} {κ : ℝ} (hκ : 0 ≤ κ) (h : X → Fin L)
    (hbin : ∀ ℓ : Fin L, |mvstatProb L D' h {ℓ} - mvstatProb L D h {ℓ}| ≤
      κ * Real.sqrt (mvstatProb L D h {ℓ})) (W : Finset (Fin L)) :
    |mvstatProb L D h W - mvstatProb L D' h W| ≤
      (κ * Real.sqrt (L : ℝ)) * Real.sqrt (mvstatProb L D h W) := by
  have h1 : |mvstatProb L D h W - mvstatProb L D' h W| ≤
      κ * ∑ ℓ ∈ W, Real.sqrt (mvstatProb L D h {ℓ}) := by
    rw [mvstatProb_eq_sum_singleton L D h W, mvstatProb_eq_sum_singleton L D' h W,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun ℓ _ ↦ by
      rw [abs_sub_comm]; exact hbin ℓ
  have hsq : (∑ ℓ ∈ W, Real.sqrt (mvstatProb L D h {ℓ})) ^ 2 ≤
      (L : ℝ) * mvstatProb L D h W := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq W (fun _ ↦ (1 : ℝ))
      (fun ℓ ↦ Real.sqrt (mvstatProb L D h {ℓ}))
    have h2 : ∑ ℓ ∈ W, (Real.sqrt (mvstatProb L D h {ℓ})) ^ 2 = mvstatProb L D h W := by
      rw [mvstatProb_eq_sum_singleton]
      exact Finset.sum_congr rfl fun ℓ _ ↦ Real.sq_sqrt (mvstatProb_nonneg L D h {ℓ})
    have hWle : (W.card : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (by simpa [Fintype.card_fin] using Finset.card_le_univ W : W.card ≤ L)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, h2] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hWle (mvstatProb_nonneg L D h W))
  have hsum_sqrt : ∑ ℓ ∈ W, Real.sqrt (mvstatProb L D h {ℓ}) ≤
      Real.sqrt (L : ℝ) * Real.sqrt (mvstatProb L D h W) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg L)]
    exact (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt hsq)
  exact h1.trans ((mul_le_mul_of_nonneg_left hsum_sqrt hκ).trans_eq (mul_assoc _ _ _).symm)

/-- Off `queryBadSet`, the reference probability vector `ℓ ↦ mvstatProb L D h {ℓ}` is a valid
`MVSTAT(1 / (12 κ² L), L)` response for `D'`. -/
private theorem mvstatValid_ref_of_notMem_bad {X : Type*} [Fintype X] {L : ℕ}
    {𝒟₀ : Finset (PMF X)} {D D' : PMF X} {κ : ℝ} (hκ : 0 < κ)
    (hD' : D' ∈ 𝒟₀) (hsupp : D'.support ⊆ D.support)
    (h : X → Fin L) (hnot : D' ∉ queryBadSet 𝒟₀ D κ h) (𝒮 : Finset (Finset (Fin L))) :
    MVStatValid (1 / (12 * κ ^ 2 * (L : ℝ))) L D' h 𝒮 (fun ℓ ↦ mvstatProb L D h {ℓ}) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · obtain ⟨x, _⟩ := D.support_nonempty
    exact (h x).elim0
  intro Z _
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  set δ : ℝ := κ * Real.sqrt (L : ℝ)
  have hδpos : 0 < δ := mul_pos hκ (Real.sqrt_pos.mpr hLpos)
  have hsub := abs_mvstatProb_sub_le_of_binwise hκ.le h
    (abs_mvstatProb_sub_le_of_notMem_bad hD' hsupp h hnot)
  have hcompl : |mvstatProb L D h Z - mvstatProb L D' h Z| ≤
      δ * Real.sqrt (1 - mvstatProb L D h Z) := by
    have hc := hsub Zᶜ
    rw [mvstatProb_compl, mvstatProb_compl] at hc
    rwa [show (1 - mvstatProb L D h Z) - (1 - mvstatProb L D' h Z) =
      -(mvstatProb L D h Z - mvstatProb L D' h Z) by ring, abs_neg] at hc
  have ht_eq : (1 : ℝ) / (12 * δ ^ 2) = 1 / (12 * κ ^ 2 * (L : ℝ)) := by
    dsimp only [δ]; rw [mul_pow, Real.sq_sqrt hLpos.le]; ring
  rw [← mvstatProb_eq_sum_singleton L D h Z, ← ht_eq]
  exact abs_sub_le_vstatTol_of_le_sqrt_min (mvstatProb_nonneg _ _ _ _) (mvstatProb_le_one _ _ _ _)
    (mvstatProb_nonneg _ _ _ _) (mvstatProb_le_one _ _ _ _) hδpos (hsub Z) hcompl

/-! ### Reference and adversarial oracles and query lower bound -/

/-- Exact reference `MVSTAT` oracle returning `D`'s singleton probabilities. -/
private noncomputable def mvstatRefOracle {X : Type*} [Fintype X] (L : ℕ) (D : PMF X) :
    (X → Fin L) → Finset (Finset (Fin L)) → (Fin L → ℝ) :=
  fun h _ ℓ ↦ mvstatProb L D h {ℓ}

/-- Adversarial `MVSTAT` oracle for `D'`: returns `D`'s probabilities unless `D' ∈ queryBadSet`. -/
private noncomputable def mvstatAdvOracle {X : Type*} [Fintype X] [DecidableEq (PMF X)] {L : ℕ}
    (𝒟₀ : Finset (PMF X)) (D D' : PMF X) (κ : ℝ) :
    (X → Fin L) → Finset (Finset (Fin L)) → (Fin L → ℝ) :=
  fun h _ ↦ if D' ∈ queryBadSet 𝒟₀ D κ h then fun ℓ ↦ mvstatProb L D' h {ℓ}
    else fun ℓ ↦ mvstatProb L D h {ℓ}

/-- Summing acceptance under `mvstatAdvOracle` over `D' ∈ 𝒟₀` exceeds `|𝒟₀|` times reference
acceptance by at most `q * L * (|𝒟₀| / d)`. -/
private theorem avg_accept_adv_le {X : Type*} [Fintype X] [DecidableEq (PMF X)] {L d : ℕ}
    {𝒟₀ : Finset (PMF X)} {D : PMF X} {κ : ℝ} (hκ0 : 0 ≤ κ) (hd1 : 1 ≤ d)
    (h𝒟₀bound : ∀ 𝒟' : Finset (PMF X), 𝒟' ⊆ 𝒟₀ → 𝒟'.Nonempty →
      (𝒟₀.card : ℝ) / (d : ℝ) ≤ (𝒟'.card : ℝ) → discNorm 𝒟' D ≤ ENNReal.ofReal κ)
    {A : MVStatAlgorithm X L} {q : ℕ} (hq : A.IsQueryBounded q) :
    ∑ D' ∈ 𝒟₀, acceptProbMVStat (mvstatAdvOracle 𝒟₀ D D' κ) A ≤
      (𝒟₀.card : ℝ) * acceptProbMVStat (mvstatRefOracle L D) A +
        (q : ℝ) * (L : ℝ) * ((𝒟₀.card : ℝ) / (d : ℝ)) := by
  rw [mul_assoc]
  set B : ℝ := (L : ℝ) * ((𝒟₀.card : ℝ) / (d : ℝ))
  set adv := fun D' ↦ mvstatAdvOracle 𝒟₀ D D' κ
  set ref := mvstatRefOracle L D
  induction hq with
  | pure b n =>
    simp only [acceptProbMVStat_pure, Finset.sum_const, nsmul_eq_mul]
    linarith [show (0 : ℝ) ≤ (n : ℝ) * B by positivity]
  | liftBind s cont n _ ih =>
    cases s with
    | inl m =>
      have hmpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      simp only [Sum.elim_inl, add_zero]
      rw [Finset.sum_congr rfl fun D' _ ↦ acceptProbMVStat_unif_bind (adv D') m cont,
        acceptProbMVStat_unif_bind ref m cont]
      rw [← Finset.sum_div, Finset.sum_comm, ← mul_div_assoc, div_le_iff₀ hmpos,
        add_mul, div_mul_cancel₀ _ hmpos.ne']
      exact (Finset.sum_le_sum fun r _ ↦ ih r).trans_eq (by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm (m + 1 : ℝ)])
    | inr qry =>
      simp only [Sum.elim_inr]
      rw [Finset.sum_congr rfl fun D' _ ↦ acceptProbMVStat_query_bind (adv D') qry cont,
        acceptProbMVStat_query_bind ref qry cont]
      have hbad : ∑ D' ∈ 𝒟₀, (if D' ∈ queryBadSet 𝒟₀ D κ qry.func then (1 : ℝ) else 0) ≤ B := by
        rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)).trans
          (card_queryBadSet_le hκ0 hd1 h𝒟₀bound qry.func)
      have hstep : ∑ D' ∈ 𝒟₀, acceptProbMVStat (adv D') (cont (adv D' qry.func qry.subsets)) ≤
          ∑ D' ∈ 𝒟₀, ((if D' ∈ queryBadSet 𝒟₀ D κ qry.func then (1 : ℝ) else 0) +
            acceptProbMVStat (adv D') (cont (ref qry.func qry.subsets))) :=
        Finset.sum_le_sum fun D' _ ↦ by
          by_cases hb : D' ∈ queryBadSet 𝒟₀ D κ qry.func
          · rw [ite_eq_left hb]
            linarith [(acceptProbMVStat_mem_Icc (adv D') (cont (adv D' qry.func qry.subsets))).2,
              (acceptProbMVStat_mem_Icc (adv D') (cont (ref qry.func qry.subsets))).1]
          · rw [ite_eq_right hb, zero_add]
            dsimp only [adv, ref, mvstatAdvOracle, mvstatRefOracle]
            rw [ite_eq_right hb]
            exact le_rfl
      rw [Finset.sum_add_distrib] at hstep
      have hih := ih (ref qry.func qry.subsets)
      rw [Nat.cast_add, Nat.cast_one]
      linarith

/-- **Distributional `MVSTAT` query lower bound from statistical dimension** (finite-domain
decision version with explicit constants of [FeldmanPerkinsVempala2018, Theorem 7.3]):
if $\mathrm{SDN}(\mathcal{B}(\mathcal{D}, D), \kappa) \ge d$ (witnessed by `HasStatDimAtLeast`),
$L \ge 1$, and $\kappa > 0$, then any randomized adaptive algorithm `A : MVStatAlgorithm X L`
(`ProbOracleComp` with private finite-uniform sampling `unifFin`, which may depend adaptively on
prior oracle replies) making at most `q` queries on every execution path (`A.IsQueryBounded q`)
that accepts with probability at most `1 / 3` against every valid `MVSTAT(1 / (12 κ² L), L)`
oracle for `D` and at least `2 / 3` against every valid `MVSTAT(1 / (12 κ² L), L)` oracle for
each `D' ∈ 𝒟` requires `d / (3 L) ≤ q`. -/
theorem mvstat_query_lower_bound_of_statDim {X : Type*} [Fintype X] {L q d : ℕ}
    {𝒟 : Set (PMF X)} {D : PMF X} {κ : ℝ} (hκ : 0 < κ) (hL : 1 ≤ L)
    (hsd : HasStatDimAtLeast 𝒟 D κ d)
    {A : MVStatAlgorithm X L} (hq : A.IsQueryBounded q)
    (href : ∀ O, IsValidMVStatOracle (1 / (12 * κ ^ 2 * (L : ℝ))) L D O →
      acceptProbMVStat O A ≤ 1 / 3)
    (hplanted : ∀ D' ∈ 𝒟, ∀ O, IsValidMVStatOracle (1 / (12 * κ ^ 2 * (L : ℝ))) L D' O →
      (2 / 3 : ℝ) ≤ acceptProbMVStat O A) :
    (d : ℝ) / (3 * (L : ℝ)) ≤ (q : ℝ) := by
  classical
  obtain ⟨hκ0, hd1, 𝒟₀, h𝒟₀sub, h𝒟₀ne, h𝒟₀bound⟩ := hsd
  have hsupp0 : ∀ D' ∈ 𝒟₀, D'.support ⊆ D.support :=
    support_subset_of_discNorm_le_ofReal <|
      h𝒟₀bound 𝒟₀ Finset.Subset.rfl h𝒟₀ne (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hd1))
  let t : ℝ := 1 / (12 * κ ^ 2 * (L : ℝ))
  have hO_adv_valid (D' : PMF X) (hD' : D' ∈ 𝒟₀) :
      IsValidMVStatOracle t L D' (mvstatAdvOracle 𝒟₀ D D' κ) := fun h 𝒮 ↦ by
    dsimp only [mvstatAdvOracle]
    split_ifs with hbad
    · exact mvstatValid_self t L D' h 𝒮
    · exact mvstatValid_ref_of_notMem_bad hκ hD' (hsupp0 D' hD') h hbad 𝒮
  have href_le : acceptProbMVStat (mvstatRefOracle L D) A ≤ 1 / 3 :=
    href (mvstatRefOracle L D) (fun h 𝒮 ↦ mvstatValid_self t L D h 𝒮)
  have hsum_ge : (𝒟₀.card : ℝ) * (2 / 3 : ℝ) ≤
      ∑ D' ∈ 𝒟₀, acceptProbMVStat (mvstatAdvOracle 𝒟₀ D D' κ) A := by
    calc (𝒟₀.card : ℝ) * (2 / 3 : ℝ) = ∑ _D' ∈ 𝒟₀, (2 / 3 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun D' hD' ↦ hplanted D' (h𝒟₀sub hD') _ (hO_adv_valid D' hD')
  have hsum_le := avg_accept_adv_le hκ0 hd1 h𝒟₀bound hq
  have hD0pos : (0 : ℝ) < (𝒟₀.card : ℝ) := Nat.cast_pos.mpr h𝒟₀ne.card_pos
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have h13 : (𝒟₀.card : ℝ) * (1 / 3 : ℝ) ≤ (q : ℝ) * (L : ℝ) * ((𝒟₀.card : ℝ) / (d : ℝ)) := by
    nlinarith
  have hmul : (𝒟₀.card : ℝ) * (1 / 3 : ℝ) * (d : ℝ) ≤ (q : ℝ) * (L : ℝ) * (𝒟₀.card : ℝ) := by
    have hmul' := mul_le_mul_of_nonneg_right h13 hdpos.le
    rw [mul_assoc ((q : ℝ) * (L : ℝ)), div_mul_cancel₀ _ hdpos.ne'] at hmul'
    exact hmul'
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (L : ℝ))]
  nlinarith

end Cslib.MachineLearning.StatisticalQuery
