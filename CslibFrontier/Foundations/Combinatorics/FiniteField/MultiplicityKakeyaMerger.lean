/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Foundations.Combinatorics.Kakeya.MultiplicityMethod
public import CslibFrontier.Probability.Extractor.Basic
public import CslibFrontier.Probability.Extractor.LeftoverHash
public import CslibFrontier.Probability.MinEntropy
import CslibFrontier.Foundations.Data.List.FoldlIdx
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Polynomial.Roots

/-!
# DKSS Lagrange Curve Mergers, Weak-Source Extractors, and Read-Once Branching-Program Bounds

Building on the multivariate Hasse calculus, Multiplicity Schwartz–Zippel lemma, and Lagrange curve
merger in `CslibFrontier.Foundations.Combinatorics.Kakeya.MultiplicityMethod`, this module
formalizes the DKSS somewhere-source curve merger, extractor compositions, weak-source
seed-majority simulation, and a source-first read-once branching-program lower bound:

1. **DKSS Lagrange curve-tube incidence and somewhere-source curve merger**: we prove the
   heavy-tube incidence bound for degree-`(Λ - 1)` Lagrange curves (`curveTubeIncidenceBound_of_le`)
   and deduce the somewhere-`k`-source curve merger (`isSource_curveMerger`) into
   `Cslib.Probability.PMF.IsSource` with exact min-entropy `log₂ K_out` (via probability-mass
   redistribution, with zero `log₂(1 - ε)` loss), following [DvirKoppartySarafSudan2013].
2. **Extractor composition and weak-source seed-majority simulation**: composing `curveMergerDist`
   (with the curve seed `t : F` marginalized out) with strong extractors
   (`dist_curveMergerExtractor_le`) or two-universal hashing (`dist_curveMergerTwoUniversal_le`,
   [HILL1999], [Vadhan2012]) bounds `(s, output)` statistical distance to uniform on
   `Seed × Output`; for any bounded-error predicate `V : Output → Bool`, voting over all seed pairs
   `(t, s)` in `seedMajority` yields a weak-source failure-probability bound over `x ~ μ`
   (`toOuterMeasure_seedMajority_ne_le_of_curveMergerExtractor`) and a per-`(V, ans)` support
   witness (`exists_seedMajority_eq_of_curveMergerExtractor`).
3. **Read-once branching-program width lower bound**: any source-first `ReadOnceProgram`
   ([HatamiHoza2024]) computing a strong `(k, ε)`-extractor ([NisanZuckerman1996]) with `ε < 1 / 2`
   has strictly more than `2 ^ (N - k)` states (`rpow_lt_card_state_of_isStrongExtractor_readOnce`).

## Main definitions

* `Cslib.Combinatorics.FiniteField.CurveTubeParams`,
  `Cslib.Combinatorics.FiniteField.CurveTubeIncidenceBound`: parameter bundle and heavy-tube
  incidence predicate for degree-`(Λ - 1)` Lagrange curves `Kakeya.lagrangeCurveMerger`.
* `Cslib.Combinatorics.FiniteField.curveMergerDist`,
  `Cslib.Combinatorics.FiniteField.curveMergerError`,
  `Cslib.Combinatorics.FiniteField.seedMajority`: DKSS somewhere-source curve merger distribution,
  error bound, and strict-majority vote over `F × Seed`.

## Main results

* `Cslib.Combinatorics.FiniteField.curveTubeIncidenceBound_of_le`,
  `Cslib.Combinatorics.FiniteField.isSource_curveMerger`,
  `Cslib.Combinatorics.FiniteField.dist_curveMergerExtractor_le`,
  `Cslib.Combinatorics.FiniteField.dist_curveMergerTwoUniversal_le`,
  `Cslib.Combinatorics.FiniteField.toOuterMeasure_seedMajority_ne_le_of_curveMergerExtractor`,
  `Cslib.Combinatorics.FiniteField.exists_seedMajority_eq_of_curveMergerExtractor`:
  DKSS curve-tube incidence discharge, exact-min-entropy somewhere-source merger bound,
  marginalized-curve-seed extractor compositions, weak-source seed-majority failure bound, and
  support averaging witness.
* `Cslib.Combinatorics.FiniteField.rpow_lt_card_state_of_isStrongExtractor_readOnce`: source-first
  read-once branching-program width lower bound from strong extractors.

## References

* [Z. Dvir, S. Kopparty, S. Saraf, and M. Sudan, *Extensions to the Method of Multiplicities, with
  Applications to Kakeya Sets and Mergers*][DvirKoppartySarafSudan2013]
* [P. Hatami, W. Hoza, *Paradigms for Unconditional Pseudorandom Generators*][HatamiHoza2024]
* [J. Håstad, R. Impagliazzo, L. Levin, M. Luby, *A Pseudorandom Generator from any One-way
  Function*][HILL1999]
* [N. Nisan, D. Zuckerman, *Randomness is Linear in Space*][NisanZuckerman1996]
* [S. Vadhan, *Pseudorandomness*][Vadhan2012], Chapter 6
-/

public section

namespace Cslib.Combinatorics.FiniteField

open Finset MvPolynomial Cslib.Combinatorics.Kakeya Cslib.Probability Cslib.Probability.PMF
  Cslib.BitString Cslib.BranchingPrograms
open scoped BigOperators NNReal

/-! ### Part 1: DKSS Lagrange Curve-Tube Incidence & Somewhere-Source Curve Merger -/

/-- Parameter record for DKSS degree-`(Λ - 1)` Lagrange curve incidence in `F ^ n`. -/
structure CurveTubeParams (F : Type*) (n Λ : ℕ) where
  /-- Distinct interpolation nodes in `F`. -/
  nodes : Fin Λ ↪ F
  /-- Vanishing multiplicity `m` enforced on the target set `B`. -/
  mult : ℕ
  /-- Dropped vanishing order `r ≤ m` defining the exceptional set `Z`. -/
  dropOrder : ℕ
  /-- Total degree bound `d` of the interpolating polynomial. -/
  polyDeg : ℕ

/-- Pure-math heavy-tube incidence bound for degree-`(Λ - 1)` Lagrange curves
`Kakeya.lagrangeCurveMerger` hitting a target set `B ⊆ F ^ n`. -/
@[expose] def CurveTubeIncidenceBound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n Λ : ℕ} (P : CurveTubeParams F n Λ) : Prop :=
  ∀ B : Finset (Fin n → F),
    #B * Nat.choose (P.mult + n - 1) n < Nat.choose (P.polyDeg + n) n →
    ∃ Z : Finset (Fin n → F),
      #Z * P.dropOrder * Fintype.card F ≤ P.polyDeg * Fintype.card F ^ n ∧
      ∀ (x : Fin Λ → (Fin n → F)) (i₀ : Fin Λ), x i₀ ∉ Z →
        #{t : F | lagrangeCurveMerger P.nodes x t ∈ B} * (P.mult - P.dropOrder + 1) ≤
          P.polyDeg * (Λ - 1)

private theorem sum_rootMultiplicity_le_natDegree {R : Type*} [CommRing R] [IsDomain R]
    {g : Polynomial R} (S : Finset R) :
    ∑ b ∈ S, g.rootMultiplicity b ≤ g.natDegree := by
  classical
  have h1 : ∑ b ∈ S, g.rootMultiplicity b = ∑ b ∈ S, g.roots.count b :=
    sum_congr rfl fun b _ => (Polynomial.count_roots g).symm
  have h2 : ∑ b ∈ S, g.roots.count b = ∑ b ∈ S ∩ g.roots.toFinset, g.roots.count b := by
    refine (Finset.sum_subset Finset.inter_subset_left fun b hb hnot => ?_).symm
    have hnot' : b ∉ g.roots := fun hm =>
      hnot (Finset.mem_inter.mpr ⟨hb, Multiset.mem_toFinset.mpr hm⟩)
    exact Multiset.count_eq_zero_of_notMem hnot'
  have h3 : ∑ b ∈ S ∩ g.roots.toFinset, g.roots.count b ≤
      ∑ b ∈ g.roots.toFinset, g.roots.count b :=
    Finset.sum_le_sum_of_subset Finset.inter_subset_right
  have h4 : ∑ b ∈ g.roots.toFinset, g.roots.count b = Multiset.card g.roots :=
    Multiset.toFinset_sum_count_eq g.roots
  exact h1.le.trans (h2.le.trans (h3.trans (h4.le.trans (Polynomial.card_roots' g))))

/-- **Unconditional Discharge of Curve-Tube Incidence** [DvirKoppartySarafSudan2013]: holds
whenever `1 ≤ P.dropOrder ≤ P.mult`. -/
theorem curveTubeIncidenceBound_of_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n Λ : ℕ} (P : CurveTubeParams F n Λ)
    (hr : 1 ≤ P.dropOrder) (hrm : P.dropOrder ≤ P.mult) :
    CurveTubeIncidenceBound P := by
  classical
  intro B hB
  by_cases hn0 : n = 0
  · subst hn0
    have hBe : B = ∅ := by
      rw [Nat.choose_zero_right, Nat.choose_zero_right, mul_one] at hB
      exact Finset.card_eq_zero.mp (by omega)
    refine ⟨∅, by simp, fun x i₀ _ => ?_⟩
    simp [hBe]
  have hn : 1 ≤ n := by omega
  obtain ⟨Q, hQ_ne, hQ_deg, hQ_van⟩ := exists_ne_zero_forall_vanishesToOrder hn B hB
  set Z : Finset (Fin n → F) := univ.filter fun y => VanishesToOrder Q y P.dropOrder
  refine ⟨Z, ?_, fun x i₀ hx => ?_⟩
  · have hpi : Fintype.piFinset (fun _ : Fin n => (univ : Finset F)) = univ := by
      ext y
      simp only [Fintype.mem_piFinset, mem_univ, implies_true]
    have hsz : ∑ y : Fin n → F, vanishingMult Q y ≤ Q.totalDegree * Fintype.card F ^ (n - 1) := by
      simpa only [hpi, card_univ] using sum_vanishingMult_piFinset_le hn hQ_ne (univ : Finset F)
    have hZ_sum : #Z * P.dropOrder ≤ ∑ y : Fin n → F, vanishingMult Q y :=
      calc #Z * P.dropOrder = ∑ _y ∈ Z, P.dropOrder := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ y ∈ Z, vanishingMult Q y :=
          sum_le_sum fun y hy => (le_vanishingMult_iff hQ_ne y P.dropOrder).mpr (mem_filter.mp hy).2
        _ ≤ ∑ y : Fin n → F, vanishingMult Q y :=
          sum_le_sum_of_subset (subset_univ Z)
    calc #Z * P.dropOrder * Fintype.card F
        ≤ (Q.totalDegree * Fintype.card F ^ (n - 1)) * Fintype.card F :=
          Nat.mul_le_mul_right _ (hZ_sum.trans hsz)
      _ = Q.totalDegree * Fintype.card F ^ n := by
          rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
      _ ≤ P.polyDeg * Fintype.card F ^ n := Nat.mul_le_mul_right _ hQ_deg
  · have hnot : ¬ VanishesToOrder Q (x i₀) P.dropOrder := fun h =>
      hx (mem_filter.mpr ⟨mem_univ _, h⟩)
    unfold VanishesToOrder at hnot
    push Not at hnot
    obtain ⟨idx, hidx_lt, hidx_ne⟩ := hnot
    set R := mvHasseDeriv idx Q
    set g : Polynomial F := MvPolynomial.aeval (lagrangeCurvePoly P.nodes x) R
    have hg_eval : g.eval (P.nodes i₀) = MvPolynomial.eval (x i₀) R := by
      rw [eval_polynomial_aeval]
      exact congrArg (fun a => MvPolynomial.eval a R) (eval_lagrangeCurveMerger_node P.nodes x i₀)
    have hg_ne : g ≠ 0 := fun h => by
      rw [h, Polynomial.eval_zero] at hg_eval
      exact hidx_ne hg_eval.symm
    have hg_deg : g.natDegree ≤ P.polyDeg * (Λ - 1) :=
      (natDegree_aeval_le_mul (fun v => natDegree_lagrangeCurvePoly_le P.nodes x v) R).trans
        (Nat.mul_le_mul_right _ (((totalDegree_mvHasseDeriv_le idx Q).trans (Nat.sub_le _ _)).trans
          hQ_deg))
    have hrm_ge : ∀ t ∈ univ.filter (fun t : F => lagrangeCurveMerger P.nodes x t ∈ B),
        P.mult - P.dropOrder + 1 ≤ g.rootMultiplicity t := by
      intro t ht
      have hVR := vanishesToOrder_mvHasseDeriv (hQ_van _ (mem_filter.mp ht).2) idx
      exact (Polynomial.le_rootMultiplicity_iff hg_ne).mpr
        (pow_X_sub_C_dvd_aeval_of_vanishesToOrder R (lagrangeCurvePoly P.nodes x) t
          (vanishesToOrder_mono (by omega) hVR))
    calc #{t : F | lagrangeCurveMerger P.nodes x t ∈ B} * (P.mult - P.dropOrder + 1)
        = ∑ _t ∈ univ.filter (fun t : F => lagrangeCurveMerger P.nodes x t ∈ B),
            (P.mult - P.dropOrder + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ t ∈ univ.filter (fun t : F => lagrangeCurveMerger P.nodes x t ∈ B),
            g.rootMultiplicity t := sum_le_sum hrm_ge
      _ ≤ g.natDegree := sum_rootMultiplicity_le_natDegree _
      _ ≤ P.polyDeg * (Λ - 1) := hg_deg

private theorem isSource_of_heavy_le_exact {α : Type*} [Fintype α] (p : PMF α)
    {K : ℕ} (hK_pos : 1 ≤ K) (hK_le : K ≤ Fintype.card α) {δ : ℝ≥0}
    (hheavy : (p.toOuterMeasure {a | (K : ℝ)⁻¹ < (p a).toReal}).toReal ≤ δ) :
    IsSource p (Real.logb 2 K) δ := by
  classical
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have h2pow : (2 : ℝ) ^ (-(Real.logb 2 (K : ℝ))) = (K : ℝ)⁻¹ := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_logb two_pos (by norm_num) hK_real_pos]
  set M : ℝ := (K : ℝ)⁻¹
  set l : α → ℝ := fun a => min (p a).toReal M
  set D : ℝ := ∑ a : α, ((p a).toReal - l a)
  set R : ℝ := ∑ a : α, (M - l a)
  have hl_le_p : ∀ a, l a ≤ (p a).toReal := fun a => min_le_left _ _
  have hl_le_M : ∀ a, l a ≤ M := fun a => min_le_right _ _
  have hl_nonneg : ∀ a, 0 ≤ l a := fun a => le_min ENNReal.toReal_nonneg (by positivity)
  have hD_nonneg : 0 ≤ D := sum_nonneg fun a _ => sub_nonneg.mpr (hl_le_p a)
  have hD_le_heavy : D ≤ (p.toOuterMeasure {a | M < (p a).toReal}).toReal := by
    rw [toOuterMeasure_apply_toReal]
    refine sum_le_sum fun a _ => ?_
    simp only [Set.mem_ofPred_eq]
    by_cases ha : M < (p a).toReal
    · rw [ite_eq_left ha, show l a = M from min_eq_right ha.le]
      have hM : 0 ≤ M := by positivity
      linarith
    · rw [ite_eq_right ha, show l a = (p a).toReal from min_eq_left (not_lt.mp ha), sub_self]
  have hD_le_δ : D ≤ (δ : ℝ) := hD_le_heavy.trans hheavy
  have hDR : D ≤ R := by
    have hcard : (1 : ℝ) ≤ (Fintype.card α : ℝ) * M := by
      rw [← div_eq_mul_inv, one_le_div hK_real_pos]
      exact_mod_cast hK_le
    have hsum_p : ∑ a : α, (p a).toReal = 1 := sum_toReal p
    have hsum_M : ∑ _a : α, M = (Fintype.card α : ℝ) * M := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    have hdiff : R - D = (Fintype.card α : ℝ) * M - 1 := by
      dsimp only [R, D]
      rw [sum_sub_distrib, sum_sub_distrib, hsum_M, hsum_p]
      ring
    linarith
  by_cases hD0 : D = 0
  · refine ⟨p, (le_minEntropy_iff p).mpr fun a => ?_,
      StatisticallyClose.mono (zero_le (a := δ)) (StatisticallyClose.refl p)⟩
    rw [h2pow]
    have hterm : (p a).toReal - l a = 0 :=
      (sum_eq_zero_iff_of_nonneg fun b _ => sub_nonneg.mpr (hl_le_p b)).mp hD0 a (mem_univ a)
    exact (sub_eq_zero.mp hterm).le.trans (hl_le_M a)
  · have hD_pos : 0 < D := lt_of_le_of_ne hD_nonneg (Ne.symm hD0)
    have hR_pos : 0 < R := lt_of_lt_of_le hD_pos hDR
    have hratio_le : D / R ≤ 1 := (div_le_one hR_pos).mpr hDR
    have hratio_nonneg : 0 ≤ D / R := div_nonneg hD_nonneg hR_pos.le
    set qfun : α → ℝ := fun a => l a + (D / R) * (M - l a)
    have hq_nonneg : ∀ a, 0 ≤ qfun a := fun a =>
      add_nonneg (hl_nonneg a) (mul_nonneg hratio_nonneg (sub_nonneg.mpr (hl_le_M a)))
    have hq_le_M : ∀ a, qfun a ≤ M := fun a => by
      have h1 : (D / R) * (M - l a) ≤ 1 * (M - l a) :=
        mul_le_mul_of_nonneg_right hratio_le (sub_nonneg.mpr (hl_le_M a))
      dsimp only [qfun]
      linarith
    have hq_sum : ∑ a : α, qfun a = 1 := by
      have h1 : ∑ a : α, l a = 1 - D := by
        have hsp : ∑ a : α, (p a).toReal = 1 := sum_toReal p
        have hD' : D = (∑ a : α, (p a).toReal) - ∑ a : α, l a := by
          dsimp only [D]
          rw [sum_sub_distrib]
        linarith
      dsimp only [qfun]
      rw [sum_add_distrib, ← mul_sum, h1, show (∑ a : α, (M - l a)) = R from rfl,
        div_mul_cancel₀ _ hR_pos.ne']
      ring
    let q : PMF α := ⟨fun a => ENNReal.ofReal (qfun a), by
      have hsum_enn : ∑ a : α, ENNReal.ofReal (qfun a) = 1 := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hq_nonneg a), hq_sum, ENNReal.ofReal_one]
      rw [← hsum_enn]
      exact hasSum_fintype _⟩
    have hq_toReal : ∀ a, (q a).toReal = qfun a := fun a => ENNReal.toReal_ofReal (hq_nonneg a)
    refine ⟨q, (le_minEntropy_iff q).mpr fun a => by rw [hq_toReal, h2pow]; exact hq_le_M a, ?_⟩
    rw [StatisticallyClose, dist_eq]
    have habs : ∀ a : α, |(p a).toReal - (q a).toReal| =
        ((p a).toReal - l a) + (D / R) * (M - l a) := fun a => by
      rw [hq_toReal]
      by_cases ha : M < (p a).toReal
      · have hlM : l a = M := min_eq_right ha.le
        have hqM : qfun a = M := by simp only [qfun, hlM, sub_self, mul_zero, add_zero]
        rw [hqM, hlM, sub_self, mul_zero, add_zero, abs_of_nonneg (by linarith)]
      · have hlp : l a = (p a).toReal := min_eq_left (not_lt.mp ha)
        have hsub : (p a).toReal - qfun a = -((D / R) * (M - l a)) := by
          dsimp only [qfun]
          rw [hlp]
          ring
        rw [hsub, abs_neg, abs_of_nonneg (mul_nonneg hratio_nonneg (sub_nonneg.mpr (hl_le_M a))),
          hlp, sub_self, zero_add]
    have hsum_abs : ∑ a : α, |(p a).toReal - (q a).toReal| = 2 * D := by
      rw [sum_congr rfl fun a _ => habs a, sum_add_distrib, ← mul_sum,
        show (∑ a : α, ((p a).toReal - l a)) = D from rfl,
        show (∑ a : α, (M - l a)) = R from rfl, div_mul_cancel₀ _ hR_pos.ne']
      ring
    rw [hsum_abs]
    linarith

/-- Output distribution of the DKSS Lagrange curve merger on a joint block source `μ` (sampling
`x ~ μ` and a uniform curve parameter `t : F`, then outputting `lagrangeCurveMerger nodes x t` with
`t` marginalized out). -/
@[expose] noncomputable def curveMergerDist {F : Type*} [Field F] [Fintype F] {n Λ : ℕ}
    (nodes : Fin Λ ↪ F) (μ : PMF (Fin Λ → (Fin n → F))) : PMF (Fin n → F) :=
  μ.bind fun x => (PMF.uniformOfFintype F).map fun t => lagrangeCurveMerger nodes x t

/-- Error bound of the DKSS Lagrange curve merger at block min-entropy `k` (for parameters
satisfying `1 ≤ P.dropOrder ≤ P.mult`). -/
@[expose] noncomputable def curveMergerError {F : Type*} [Field F] [Fintype F] {n Λ : ℕ}
    (P : CurveTubeParams F n Λ) (k : ℝ) : ℝ≥0 :=
  ⟨((P.polyDeg * Fintype.card F ^ n : ℕ) : ℝ) /
      ((P.dropOrder * Fintype.card F : ℕ) : ℝ) * (2 : ℝ) ^ (-k) +
    ((P.polyDeg * (Λ - 1) : ℕ) : ℝ) /
      (((P.mult - P.dropOrder + 1) * Fintype.card F : ℕ) : ℝ), by positivity⟩

private theorem curveMergerDist_sum_finset {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n Λ : ℕ} (nodes : Fin Λ ↪ F) (μ : PMF (Fin Λ → (Fin n → F))) (B : Finset (Fin n → F)) :
    ∑ y ∈ B, (curveMergerDist nodes μ y).toReal =
      ∑ x : Fin Λ → Fin n → F, (μ x).toReal *
        ((#{t : F | lagrangeCurveMerger nodes x t ∈ B} : ℝ) / Fintype.card F) := by
  have hout_y : ∀ y : Fin n → F, (curveMergerDist nodes μ y).toReal =
      ∑ x : Fin Λ → Fin n → F, (μ x).toReal *
        ((#{t : F | lagrangeCurveMerger nodes x t = y} : ℝ) / Fintype.card F) := fun y => by
    dsimp only [curveMergerDist]
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    refine sum_congr rfl fun x _ => ?_
    rw [ENNReal.toReal_mul]
    congr 1
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun t _ => by
      split_ifs <;> simp only [PMF.apply_ne_top, ENNReal.zero_ne_top, ne_eq, not_false_eq_true])]
    calc _ = ∑ t : F, if lagrangeCurveMerger nodes x t = y then (Fintype.card F : ℝ)⁻¹ else 0 := by
          refine sum_congr rfl fun t _ => ?_
          by_cases ht : lagrangeCurveMerger nodes x t = y
          · rw [ite_eq_left ht.symm, ite_eq_left ht, PMF.uniformOfFintype_apply,
              ENNReal.toReal_inv, ENNReal.toReal_natCast]
          · rw [ite_eq_right (Ne.symm ht), ite_eq_right ht, ENNReal.toReal_zero]
      _ = (#{t : F | lagrangeCurveMerger nodes x t = y} : ℝ) / Fintype.card F := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [sum_congr rfl fun y _ => hout_y y, Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum, ← sum_div]
  congr 2
  norm_cast
  rw [← card_biUnion (fun y₁ _ y₂ _ hne => Finset.disjoint_left.mpr fun t h1 h2 =>
    hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
  refine congrArg Finset.card (Finset.ext fun t => ?_)
  simp only [mem_biUnion, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨_, hy, h⟩ => h ▸ hy, fun h => ⟨lagrangeCurveMerger nodes x t, h, rfl⟩⟩

private theorem sum_filter_map_toReal {α β : Type*} [Fintype α] [DecidableEq β]
    (μ : PMF α) (f : α → β) (Z : Finset β) :
    ∑ x ∈ univ.filter (fun x => f x ∈ Z), (μ x).toReal =
      ∑ z ∈ Z, ((μ.map f) z).toReal := by
  classical
  have hmap : ∀ z : β, ((μ.map f) z).toReal =
      ∑ x ∈ univ.filter (fun x => f x = z), (μ x).toReal := fun z => by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ => by
      split_ifs <;> simp only [PMF.apply_ne_top, ENNReal.zero_ne_top, ne_eq, not_false_eq_true])]
    calc _ = ∑ x : α, if f x = z then (μ x).toReal else 0 := by
          refine sum_congr rfl fun x _ => ?_
          by_cases hx : f x = z
          · rw [ite_eq_left hx.symm, ite_eq_left hx]
          · rw [ite_eq_right (Ne.symm hx), ite_eq_right hx, ENNReal.toReal_zero]
      _ = ∑ x ∈ univ.filter (fun x => f x = z), (μ x).toReal := (sum_filter _ _).symm
  rw [sum_congr rfl fun z _ => hmap z, ← Finset.sum_biUnion (fun z₁ _ z₂ _ hne =>
    Finset.disjoint_left.mpr fun x h1 h2 =>
      hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
  refine sum_congr (by
    ext x
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨f x, h, rfl⟩, fun ⟨_, ha, h⟩ => h ▸ ha⟩) fun _ _ => rfl

/-- **DKSS Somewhere-Source Curve Merger** [DvirKoppartySarafSudan2013]: if
`1 ≤ P.dropOrder ≤ P.mult` and the `i₀`-th marginal of `μ` has min-entropy `≥ k`
(i.e. `μ` is a somewhere-`k`-source at coordinate `i₀`), then `curveMergerDist P.nodes μ` is a
`(Real.logb 2 K_out, curveMergerError P k)`-source (exact min-entropy via mass redistribution). -/
theorem isSource_curveMerger
    {F : Type*} [Field F] [Fintype F] {n Λ : ℕ}
    (P : CurveTubeParams F n Λ) (hr : 1 ≤ P.dropOrder) (hrm : P.dropOrder ≤ P.mult)
    {K_out : ℕ} (hK_pos : 1 ≤ K_out) (hK_le : K_out ≤ Fintype.card F ^ n)
    (hK : K_out * Nat.choose (P.mult + n - 1) n < Nat.choose (P.polyDeg + n) n)
    (μ : PMF (Fin Λ → (Fin n → F))) (i₀ : Fin Λ) {k : ℝ}
    (hk : k ≤ minEntropy (μ.map fun x => x i₀)) :
    IsSource (curveMergerDist P.nodes μ) (Real.logb 2 K_out) (curveMergerError P k) := by
  classical
  set out := curveMergerDist P.nodes μ
  set B : Finset (Fin n → F) := univ.filter fun y => (K_out : ℝ)⁻¹ < (out y).toReal
  have hK_real_pos : (0 : ℝ) < (K_out : ℝ) := by exact_mod_cast hK_pos
  have hB_lt : #B < K_out := by
    rcases B.eq_empty_or_nonempty with hBe | hBne
    · rw [hBe, card_empty]
      omega
    · have hlt : (#B : ℝ) * (K_out : ℝ)⁻¹ < 1 :=
        calc (#B : ℝ) * (K_out : ℝ)⁻¹
            = ∑ _y ∈ B, (K_out : ℝ)⁻¹ := by rw [sum_const, nsmul_eq_mul]
          _ < ∑ y ∈ B, (out y).toReal :=
              Finset.sum_lt_sum_of_nonempty hBne fun y hy => (mem_filter.mp hy).2
          _ ≤ ∑ y : Fin n → F, (out y).toReal :=
              sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
          _ = 1 := sum_toReal out
      have hdiv : (#B : ℝ) / (K_out : ℝ) < 1 := by rwa [div_eq_mul_inv]
      exact_mod_cast (div_lt_one hK_real_pos).mp hdiv
  obtain ⟨Z, hZ_card, hZ_good⟩ := curveTubeIncidenceBound_of_le P hr hrm B
    ((Nat.mul_le_mul_right _ hB_lt.le).trans_lt hK)
  refine isSource_of_heavy_le_exact out hK_pos
    (by simpa only [Fintype.card_fun, Fintype.card_fin] using hK_le) ?_
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hheavy_eq : (out.toOuterMeasure {y | (K_out : ℝ)⁻¹ < (out y).toReal}).toReal =
      ∑ x : Fin Λ → Fin n → F, (μ x).toReal *
        ((#{t : F | lagrangeCurveMerger P.nodes x t ∈ B} : ℝ) / Fintype.card F) := by
    rw [toOuterMeasure_apply_toReal]
    simpa only [Set.mem_ofPred_eq, ← sum_filter] using curveMergerDist_sum_finset P.nodes μ B
  rw [hheavy_eq, ← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin Λ → Fin n → F))
    (fun x => x i₀ ∈ Z)]
  change _ ≤ ((P.polyDeg * Fintype.card F ^ n : ℕ) : ℝ) /
      ((P.dropOrder * Fintype.card F : ℕ) : ℝ) * (2 : ℝ) ^ (-k) +
    ((P.polyDeg * (Λ - 1) : ℕ) : ℝ) /
      (((P.mult - P.dropOrder + 1) * Fintype.card F : ℕ) : ℝ)
  refine add_le_add ?_ ?_
  · have hpart1 :
        ∑ x ∈ univ.filter (fun x : Fin Λ → Fin n → F => x i₀ ∈ Z),
          (μ x).toReal * ((#{t : F | lagrangeCurveMerger P.nodes x t ∈ B} : ℝ) / Fintype.card F) ≤
        ∑ x ∈ univ.filter (fun x : Fin Λ → Fin n → F => x i₀ ∈ Z), (μ x).toReal :=
      sum_le_sum fun x _ => mul_le_of_le_one_right ENNReal.toReal_nonneg <|
        (div_le_one hq_pos).mpr (by exact_mod_cast (card_filter_le univ _).trans_eq card_univ)
    have hZ_real : (#Z : ℝ) ≤
        ((P.polyDeg * Fintype.card F ^ n : ℕ) : ℝ) / ((P.dropOrder * Fintype.card F : ℕ) : ℝ) := by
      have hden : (0 : ℝ) < ((P.dropOrder * Fintype.card F : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos hr Fintype.card_pos
      rw [le_div_iff₀ hden]
      exact_mod_cast (show #Z * (P.dropOrder * Fintype.card F) ≤ P.polyDeg * Fintype.card F ^ n by
        simpa only [mul_assoc] using hZ_card)
    calc _ ≤ ∑ z ∈ Z, ((μ.map fun x => x i₀) z).toReal :=
            hpart1.trans_eq (sum_filter_map_toReal μ (fun x => x i₀) Z)
      _ ≤ ∑ _z ∈ Z, (2 : ℝ) ^ (-k) := sum_le_sum fun z _ => (le_minEntropy_iff _).mp hk z
      _ = (#Z : ℝ) * (2 : ℝ) ^ (-k) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hZ_real (by positivity)
  · set B_err : ℝ := ((P.polyDeg * (Λ - 1) : ℕ) : ℝ) /
        (((P.mult - P.dropOrder + 1) * Fintype.card F : ℕ) : ℝ)
    have hgood_bound : ∀ x ∈ univ.filter (fun x : Fin Λ → Fin n → F => x i₀ ∉ Z),
        (#{t : F | lagrangeCurveMerger P.nodes x t ∈ B} : ℝ) / Fintype.card F ≤ B_err := by
      intro x hx
      have hden : (0 : ℝ) < (((P.mult - P.dropOrder + 1) * Fintype.card F : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.succ_pos _) Fintype.card_pos
      rw [div_le_div_iff₀ hq_pos hden]
      have hnat : #{t : F | lagrangeCurveMerger P.nodes x t ∈ B} *
          ((P.mult - P.dropOrder + 1) * Fintype.card F) ≤
          (P.polyDeg * (Λ - 1)) * Fintype.card F := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (hZ_good x i₀ (mem_filter.mp hx).2)
      exact_mod_cast hnat
    calc _ ≤ ∑ x ∈ univ.filter (fun x : Fin Λ → Fin n → F => x i₀ ∉ Z), (μ x).toReal * B_err :=
            sum_le_sum fun x hx =>
              mul_le_mul_of_nonneg_left (hgood_bound x hx) ENNReal.toReal_nonneg
      _ = (∑ x ∈ univ.filter (fun x : Fin Λ → Fin n → F => x i₀ ∉ Z), (μ x).toReal) * B_err := by
            rw [sum_mul]
      _ ≤ (∑ x : Fin Λ → Fin n → F, (μ x).toReal) * B_err :=
            mul_le_mul_of_nonneg_right (sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg)
              (by positivity)
      _ = B_err := by rw [sum_toReal μ, one_mul]

/-! ### Part 2: Extractor Composition, Weak-Source Seed-Majority, and `ReadOnceProgram` LB -/

/-- **Curve-Merger + Strong-Extractor Composition**: composing `curveMergerDist P.nodes μ` (with
the curve seed `t : F` marginalized out) with any strong `(Real.logb 2 K_out, ε_ext)`-extractor
produces `(s, ext y s)` (revealing only the extractor seed `s : Seed`) within statistical distance
`curveMergerError P k + ε_ext` of uniform on `Seed × Output`. -/
theorem dist_curveMergerExtractor_le
    {F Seed Output : Type*} [Field F] [Fintype F]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output] {n Λ : ℕ}
    (P : CurveTubeParams F n Λ) (hr : 1 ≤ P.dropOrder) (hrm : P.dropOrder ≤ P.mult)
    {K_out : ℕ} (hK_pos : 1 ≤ K_out) (hK_le : K_out ≤ Fintype.card F ^ n)
    (hK : K_out * Nat.choose (P.mult + n - 1) n < Nat.choose (P.polyDeg + n) n)
    (ext : (Fin n → F) → Seed → Output) {ε_ext : ℝ}
    (hExt : IsStrongExtractor ext (Real.logb 2 K_out) ε_ext)
    (μ : PMF (Fin Λ → (Fin n → F))) (i₀ : Fin Λ) {k : ℝ}
    (hk : k ≤ minEntropy (μ.map fun x => x i₀)) :
    dist ((curveMergerDist P.nodes μ).bind fun y =>
      (PMF.uniformOfFintype Seed).map fun s => (s, ext y s))
      (PMF.uniformOfFintype (Seed × Output)) ≤ (curveMergerError P k : ℝ) + ε_ext :=
  hExt.dist_le_of_isSource (isSource_curveMerger P hr hrm hK_pos hK_le hK μ i₀ hk)

/-- **Curve-Merger + Two-Universal Hashing Composition**: composing `curveMergerDist P.nodes μ`
(with the curve seed `t : F` marginalized out) with a two-universal hash family (`IsTwoUniversal`,
[HILL1999], [Vadhan2012]) produces `(s, hash s y)` (revealing only the hash seed `s : Seed`) within
statistical distance `curveMergerError P k + δ / 2` of uniform on `Seed × Output`. -/
theorem dist_curveMergerTwoUniversal_le
    {F Seed Output : Type*} [Field F] [Fintype F]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output] {n Λ : ℕ}
    (P : CurveTubeParams F n Λ) (hr : 1 ≤ P.dropOrder) (hrm : P.dropOrder ≤ P.mult)
    {K_out : ℕ} (hK_pos : 1 ≤ K_out) (hK_le : K_out ≤ Fintype.card F ^ n)
    (hK : K_out * Nat.choose (P.mult + n - 1) n < Nat.choose (P.polyDeg + n) n)
    {hash : Seed → (Fin n → F) → Output}
    (hhash : IsTwoUniversal (PMF.uniformOfFintype Seed) hash)
    {δ : ℝ} (hδ : 0 < δ)
    (hlog : Real.logb 2 (Fintype.card Output) + 2 * Real.logb 2 δ⁻¹ ≤ Real.logb 2 K_out)
    (μ : PMF (Fin Λ → (Fin n → F))) (i₀ : Fin Λ) {k : ℝ}
    (hk : k ≤ minEntropy (μ.map fun x => x i₀)) :
    dist ((curveMergerDist P.nodes μ).bind fun y =>
      (PMF.uniformOfFintype Seed).map fun s => (s, hash s y))
      (PMF.uniformOfFintype (Seed × Output)) ≤ (curveMergerError P k : ℝ) + δ / 2 :=
  dist_curveMergerExtractor_le P hr hrm hK_pos hK_le hK (fun y s => hash s y)
    (hhash.isStrongExtractor_of_logb_le hδ hlog) μ i₀ hk

/-- Strict-majority vote of `V : Output → Bool` over all seed pairs `(t, s) : F × Seed` evaluating
`ext (lagrangeCurveMerger nodes x t) s` on a fixed block tuple `x`. -/
@[expose] noncomputable def seedMajority {F Seed Output : Type*} [Field F] [Fintype F]
    [Fintype Seed] {n Λ : ℕ}
    (nodes : Fin Λ ↪ F) (ext : (Fin n → F) → Seed → Output)
    (V : Output → Bool) (x : Fin Λ → (Fin n → F)) : Bool :=
  decide (Fintype.card (F × Seed) <
    2 * #{p : F × Seed | V (ext (lagrangeCurveMerger nodes x p.1) p.2) = true})

private theorem curveMergerExtractor_expect_bool
    {F Seed Output : Type*} [Field F] [Fintype F]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] {n Λ : ℕ}
    (nodes : Fin Λ ↪ F) (ext : (Fin n → F) → Seed → Output)
    (μ : PMF (Fin Λ → (Fin n → F))) (V : Output → Bool) :
    ∑ y : Output, (((curveMergerDist nodes μ).bind fun y =>
      (PMF.uniformOfFintype Seed).map fun s => ext y s) y).toReal *
        (if V y = true then (1 : ℝ) else 0) =
      ∑ x : Fin Λ → Fin n → F, (μ x).toReal *
        ((#{p : F × Seed | V (ext (lagrangeCurveMerger nodes x p.1) p.2) = true} : ℝ) /
          Fintype.card (F × Seed)) := by
  classical
  set D : PMF Output := (curveMergerDist nodes μ).bind fun y =>
    (PMF.uniformOfFintype Seed).map fun s => ext y s
  have hD_eq : ∀ y : Output, (D y).toReal =
      ∑ x : Fin Λ → Fin n → F, (μ x).toReal *
        ((#{p : F × Seed | ext (lagrangeCurveMerger nodes x p.1) p.2 = y} : ℝ) /
          Fintype.card (F × Seed)) := fun y => by
    dsimp only [D, curveMergerDist]
    rw [PMF.bind_bind, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    refine sum_congr rfl fun x _ => ?_
    rw [ENNReal.toReal_mul]
    congr 1
    rw [PMF.bind_map, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun t _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    simp only [Function.comp_apply]
    calc _ = ∑ t : F, ∑ s : Seed, if ext (lagrangeCurveMerger nodes x t) s = y then
            (Fintype.card (F × Seed) : ℝ)⁻¹ else 0 := by
          refine sum_congr rfl fun t _ => ?_
          rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
            ENNReal.toReal_natCast, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun s _ => by
              split_ifs <;> simp only [PMF.apply_ne_top, ENNReal.zero_ne_top, ne_eq,
                not_false_eq_true]), mul_sum]
          refine sum_congr rfl fun s _ => ?_
          by_cases hs : ext (lagrangeCurveMerger nodes x t) s = y
          · rw [ite_eq_left hs.symm, ite_eq_left hs, PMF.uniformOfFintype_apply,
              ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_prod, Nat.cast_mul, mul_inv]
          · rw [ite_eq_right (Ne.symm hs), ite_eq_right hs, ENNReal.toReal_zero, mul_zero]
      _ = (#{p : F × Seed | ext (lagrangeCurveMerger nodes x p.1) p.2 = y} : ℝ) /
            Fintype.card (F × Seed) := by
          rw [← Fintype.sum_prod_type', ← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [sum_congr rfl fun y _ => by rw [hD_eq y, sum_mul], Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_assoc, ← mul_sum]
  congr 1
  have hsum_y : (∑ y : Output,
      (#{p : F × Seed | ext (lagrangeCurveMerger nodes x p.1) p.2 = y} : ℝ) /
        Fintype.card (F × Seed) * if V y = true then (1 : ℝ) else 0) =
      (∑ y ∈ univ.filter (fun y : Output => V y = true),
        (#{p : F × Seed | ext (lagrangeCurveMerger nodes x p.1) p.2 = y} : ℝ)) /
        Fintype.card (F × Seed) := by
    rw [sum_div, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  rw [hsum_y]
  congr 1
  norm_cast
  rw [← card_biUnion (fun y₁ _ y₂ _ hne => Finset.disjoint_left.mpr fun p h1 h2 =>
    hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
  refine congrArg Finset.card (Finset.ext fun p => ?_)
  simp only [mem_biUnion, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨_, hy, h⟩ => h ▸ hy, fun h => ⟨ext (lagrangeCurveMerger nodes x p.1) p.2, h, rfl⟩⟩

private theorem seedMajority_fail_le_two_mul_err {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (μ : PMF α) (f : α → β → Bool) (ans : Bool) :
    (μ.toOuterMeasure {x | decide (Fintype.card β < 2 * #{p : β | f x p = true}) ≠ ans}).toReal ≤
      2 * ∑ x : α, (μ x).toReal *
        (if ans = true then 1 - (#{p : β | f x p = true} : ℝ) / Fintype.card β
         else (#{p : β | f x p = true} : ℝ) / Fintype.card β) := by
  classical
  have hβ_pos : (0 : ℝ) < (Fintype.card β : ℝ) := by exact_mod_cast Fintype.card_pos (α := β)
  rw [toOuterMeasure_apply_toReal, mul_sum]
  refine sum_le_sum fun x _ => ?_
  set k : ℕ := #{p : β | f x p = true}
  have hk_le : (k : ℝ) / Fintype.card β ≤ 1 :=
    (div_le_one hβ_pos).mpr (by exact_mod_cast (card_filter_le univ _).trans_eq card_univ)
  simp only [Set.mem_ofPred_eq]
  cases ans with
  | true =>
    simp only [↓reduceIte]
    by_cases hne : decide (Fintype.card β < 2 * k) ≠ true
    · rw [ite_eq_left hne]
      have hnotlt : ¬ Fintype.card β < 2 * k := by
        simpa only [decide_eq_false_iff_not] using Bool.eq_false_iff.mpr hne
      have hfrac : (k : ℝ) / Fintype.card β ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hβ_pos two_pos]
        cast_linarith [not_lt.mp hnotlt]
      nlinarith [ENNReal.toReal_nonneg (a := μ x)]
    · rw [ite_eq_right hne]
      exact mul_nonneg zero_le_two
        (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr hk_le))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hne : decide (Fintype.card β < 2 * k) ≠ false
    · rw [ite_eq_left hne]
      have hlt' : Fintype.card β < 2 * k := by
        simpa only [decide_eq_true_eq] using Bool.eq_true_of_not_eq_false hne
      have hfrac : 1 / 2 ≤ (k : ℝ) / Fintype.card β := by
        rw [div_le_div_iff₀ two_pos hβ_pos]
        cast_linarith [hlt']
      nlinarith [ENNReal.toReal_nonneg (a := μ x)]
    · rw [ite_eq_right hne]
      positivity

/-- **Weak-Source Seed-Majority Simulation Bound**: for any predicate `V : Output → Bool` and
target answer `ans : Bool` whose uniform acceptance fraction on `Output` errs by at most `δ_V`
(`1 - δ_V ≤ #{y | V y = true} / card Output` when `ans = true`, and
`#{y | V y = true} / card Output ≤ δ_V` when `ans = false`), drawing `x ~ μ` from a
somewhere-`k`-source and taking the strict majority vote `seedMajority P.nodes ext V x` over all
seed pairs `(t, s) : F × Seed` disagrees with `ans` with `μ`-probability at most
`2 * (δ_V + curveMergerError P k + ε_ext)`. -/
theorem toOuterMeasure_seedMajority_ne_le_of_curveMergerExtractor
    {F Seed Output : Type*} [Field F] [Fintype F]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output] {n Λ : ℕ}
    (P : CurveTubeParams F n Λ) (hr : 1 ≤ P.dropOrder) (hrm : P.dropOrder ≤ P.mult)
    {K_out : ℕ} (hK_pos : 1 ≤ K_out) (hK_le : K_out ≤ Fintype.card F ^ n)
    (hK : K_out * Nat.choose (P.mult + n - 1) n < Nat.choose (P.polyDeg + n) n)
    (ext : (Fin n → F) → Seed → Output) {ε_ext : ℝ}
    (hExt : IsExtractor ext (Real.logb 2 K_out) ε_ext)
    (μ : PMF (Fin Λ → (Fin n → F))) (i₀ : Fin Λ) {k : ℝ}
    (hk : k ≤ minEntropy (μ.map fun x => x i₀))
    (V : Output → Bool) (ans : Bool) {δ_V : ℝ}
    (hTrue : ans = true →
      1 - δ_V ≤ (#{y : Output | V y = true} : ℝ) / Fintype.card Output)
    (hFalse : ans = false →
      (#{y : Output | V y = true} : ℝ) / Fintype.card Output ≤ δ_V) :
    (μ.toOuterMeasure {x | seedMajority P.nodes ext V x ≠ ans}).toReal ≤
      2 * (δ_V + (curveMergerError P k : ℝ) + ε_ext) := by
  classical
  set D : PMF Output := (curveMergerDist P.nodes μ).bind fun y =>
    (PMF.uniformOfFintype Seed).map fun s => ext y s
  have hdist : dist D (PMF.uniformOfFintype Output) ≤ (curveMergerError P k : ℝ) + ε_ext :=
    hExt.dist_le_of_isSource (isSource_curveMerger P hr hrm hK_pos hK_le hK μ i₀ hk)
  set score : Output → ℝ := fun y => (if V y = true then (1 : ℝ) else 0) - 1 / 2
  have hgap := abs_sum_mul_sub_le D (PMF.uniformOfFintype Output) score (bound := 1 / 2) fun y => by
    dsimp only [score]
    split_ifs <;> norm_num
  have hD_score : ∑ y : Output, (D y).toReal * score y =
      (∑ y : Output, (D y).toReal * if V y = true then (1 : ℝ) else 0) - 1 / 2 := by
    simp only [score, mul_sub, sum_sub_distrib, ← sum_mul, sum_toReal, one_mul]
  have hU_score : ∑ y : Output, ((PMF.uniformOfFintype Output) y).toReal * score y =
      (#{y : Output | V y = true} : ℝ) / Fintype.card Output - 1 / 2 := by
    simp only [score, mul_sub, sum_sub_distrib, ← sum_mul, sum_toReal, one_mul]
    congr 1
    have hterm : ∀ y : Output, ((PMF.uniformOfFintype Output) y).toReal *
        (if V y = true then (1 : ℝ) else 0) =
        if V y = true then (Fintype.card Output : ℝ)⁻¹ else 0 := fun y => by
      rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      split_ifs <;> ring
    rw [sum_congr rfl fun y _ => hterm y, ← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hD_score, hU_score, sub_sub_sub_cancel_right,
    curveMergerExtractor_expect_bool P.nodes ext μ V,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul] at hgap
  have hgap_le := hgap.trans hdist
  have hmarkov := seedMajority_fail_le_two_mul_err μ
    (fun x (p : F × Seed) => V (ext (lagrangeCurveMerger P.nodes x p.1) p.2)) ans
  refine hmarkov.trans ?_
  cases ans with
  | true =>
    have h1 := (abs_le.mp hgap_le).1
    have ht := hTrue rfl
    have hrew : ∑ x : Fin Λ → Fin n → F, (μ x).toReal *
        (if (true : Bool) = true then 1 -
          (#{p : F × Seed | V (ext (lagrangeCurveMerger P.nodes x p.1) p.2) = true} : ℝ) /
            Fintype.card (F × Seed)
         else (#{p : F × Seed | V (ext (lagrangeCurveMerger P.nodes x p.1) p.2) = true} : ℝ) /
            Fintype.card (F × Seed)) =
        1 - ∑ x : Fin Λ → Fin n → F, (μ x).toReal *
          ((#{p : F × Seed | V (ext (lagrangeCurveMerger P.nodes x p.1) p.2) = true} : ℝ) /
            Fintype.card (F × Seed)) := by
      simp only [↓reduceIte, mul_sub, mul_one, sum_sub_distrib, sum_toReal]
    rw [hrew]
    linarith
  | false =>
    have h2 := (abs_le.mp hgap_le).2
    have hf := hFalse rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    linarith

/-- **Seed-Majority Averaging Witness**: for a fixed predicate `V : Output → Bool` and target
`ans : Bool` with `2 / 3` vs `1 / 3` uniform acceptance gap, if `curveMergerError P k + ε_ext <
1 / 6`, then the `μ`-failure probability of `seedMajority P.nodes ext V` is strictly `< 1`, so
there exists a sample `x ∈ μ.support` (depending on `V` and `ans`) with
`seedMajority P.nodes ext V x = ans`. -/
theorem exists_seedMajority_eq_of_curveMergerExtractor
    {F Seed Output : Type*} [Field F] [Fintype F]
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output] {n Λ : ℕ}
    (P : CurveTubeParams F n Λ) (hr : 1 ≤ P.dropOrder) (hrm : P.dropOrder ≤ P.mult)
    {K_out : ℕ} (hK_pos : 1 ≤ K_out) (hK_le : K_out ≤ Fintype.card F ^ n)
    (hK : K_out * Nat.choose (P.mult + n - 1) n < Nat.choose (P.polyDeg + n) n)
    (ext : (Fin n → F) → Seed → Output) {ε_ext : ℝ}
    (hExt : IsExtractor ext (Real.logb 2 K_out) ε_ext)
    (μ : PMF (Fin Λ → (Fin n → F))) (i₀ : Fin Λ) {k : ℝ}
    (hk : k ≤ minEntropy (μ.map fun x => x i₀))
    (hErr : (curveMergerError P k : ℝ) + ε_ext < 1 / 6)
    (V : Output → Bool) (ans : Bool)
    (hTrue : ans = true →
      (2 / 3 : ℝ) ≤ (#{y : Output | V y = true} : ℝ) / Fintype.card Output)
    (hFalse : ans = false →
      (#{y : Output | V y = true} : ℝ) / Fintype.card Output ≤ 1 / 3) :
    ∃ x ∈ μ.support, seedMajority P.nodes ext V x = ans := by
  set E : Set (Fin Λ → Fin n → F) := {x | seedMajority P.nodes ext V x = ans}
  have hfail : (μ.toOuterMeasure Eᶜ).toReal ≤
      2 * ((1 / 3 : ℝ) + (curveMergerError P k : ℝ) + ε_ext) :=
    toOuterMeasure_seedMajority_ne_le_of_curveMergerExtractor P hr hrm hK_pos hK_le hK ext hExt
      μ i₀ hk V ans (fun h => by linarith [hTrue h]) hFalse
  have hsum := toOuterMeasure_toReal_add_compl μ E
  have hpos : 0 < (μ.toOuterMeasure E).toReal := by linarith
  obtain ⟨x, hxE, hx_supp⟩ := (toOuterMeasure_toReal_pos_iff μ E).mp hpos
  exact ⟨x, hx_supp, hxE⟩

private theorem readOnceProgram_eval_append {N r : ℕ} {S : Type*}
    (prog : ReadOnceProgram (N + r) S Bool) (x : BitString N) (s : BitString r) :
    prog.eval (Fin.append x s) =
      prog.accept ((List.ofFn s).foldlIdx prog.stepAt
        ((List.ofFn x).foldlIdx prog.stepAt prog.start) N) := by
  rw [ReadOnceProgram.eval, ReadOnceProgram.finalState_eq]
  have hsplit : List.ofFn (Fin.append x s) =
      (List.ofFn (Fin.append x s)).take N ++ (List.ofFn (Fin.append x s)).drop N :=
    (List.take_append_drop N _).symm
  have htake : (List.ofFn (Fin.append x s)).take N = List.ofFn x := by
    refine List.ext_getElem (by
      rw [List.length_take, List.length_ofFn, List.length_ofFn,
        min_eq_left (Nat.le_add_right N r)]) fun i _ hi₂ => ?_
    rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    have hiN : i < N := by simpa only [List.length_ofFn] using hi₂
    exact Fin.append_left x s ⟨i, hiN⟩
  have hdrop : (List.ofFn (Fin.append x s)).drop N = List.ofFn s := by
    refine List.ext_getElem (by simp only [List.length_drop, List.length_ofFn,
      Nat.add_sub_cancel_left]) fun i _ hi₂ => ?_
    rw [List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
    have hir : i < r := by simpa only [List.length_ofFn] using hi₂
    exact Fin.append_right x s ⟨i, hir⟩
  rw [hsplit, htake, hdrop, List.foldlIdx_append, Nat.zero_add, List.length_ofFn]

private theorem dist_uniform_graph_bool_eq_half {r : ℕ} (f : BitString r → Bool) :
    dist ((PMF.uniformOfFintype (BitString r)).map fun s => (s, f s))
      (PMF.uniformOfFintype (BitString r × Bool)) = 1 / 2 := by
  rw [dist_eq, Fintype.sum_prod_type]
  have hcard_r : (Fintype.card (BitString r) : ℝ) = (2 : ℝ) ^ r := by
    rw [BitString.card]
    push_cast
    rfl
  have hcard_rb : (Fintype.card (BitString r × Bool) : ℝ) = 2 * (2 : ℝ) ^ r := by
    rw [Fintype.card_prod, BitString.card, Fintype.card_bool]
    push_cast
    ring
  have hseed_sum : ∀ s : BitString r,
      ∑ b : Bool,
        |(((PMF.uniformOfFintype (BitString r)).map fun s' => (s', f s')) (s, b)).toReal -
          ((PMF.uniformOfFintype (BitString r × Bool)) (s, b)).toReal| =
        ((2 : ℝ) ^ r)⁻¹ := fun s => by
    have hmap_val : ∀ b : Bool,
        (((PMF.uniformOfFintype (BitString r)).map fun s' => (s', f s')) (s, b)).toReal =
        if b = f s then ((2 : ℝ) ^ r)⁻¹ else 0 := fun b => by
      rw [PMF.map_apply, tsum_eq_single s (fun s' hs' => by
        rw [ite_eq_right (fun h => hs' (congrArg Prod.fst h).symm)])]
      by_cases hb : b = f s
      · rw [ite_eq_left (show (s, b) = (s, f s) from Prod.ext rfl hb), ite_eq_left hb,
          PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard_r]
      · rw [ite_eq_right (fun h => hb (congrArg Prod.snd h)), ite_eq_right hb, ENNReal.toReal_zero]
    have hu_val : ∀ b : Bool,
        ((PMF.uniformOfFintype (BitString r × Bool)) (s, b)).toReal =
          (2 * (2 : ℝ) ^ r)⁻¹ := fun b => by
      rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard_rb]
    rw [Fintype.sum_bool, hmap_val true, hmap_val false, hu_val true, hu_val false]
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hdiff_nonneg : 0 ≤ ((2 : ℝ) ^ r)⁻¹ - (2 * (2 : ℝ) ^ r)⁻¹ := by
      rw [mul_inv]
      linarith [inv_pos.mpr h2r_pos]
    cases f s <;> simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, zero_sub, abs_neg]
    · rw [abs_of_nonneg (by positivity), abs_of_nonneg hdiff_nonneg]
      field_simp
      ring
    · rw [abs_of_nonneg hdiff_nonneg, abs_of_nonneg (by positivity)]
      field_simp
      ring
  rw [sum_congr rfl fun s _ => hseed_sum s, sum_const, card_univ, nsmul_eq_mul, hcard_r,
    mul_inv_cancel₀ (by positivity : ((2 : ℝ) ^ r) ≠ 0)]

/-- **Source-First `ReadOnceProgram` Width Lower Bound from `IsStrongExtractor`**: any read-once
branching program ([HatamiHoza2024]) reading `N` source bits before `r` seed bits that computes a
strong `(k, ε)`-extractor ([NisanZuckerman1996]) with `ε < 1 / 2` has strictly more than
`2 ^ (N - k)` states. -/
theorem rpow_lt_card_state_of_isStrongExtractor_readOnce {N r : ℕ} {S : Type*} [Fintype S]
    (ext : BitString N → BitString r → Bool) {k ε : ℝ}
    (hExt : IsStrongExtractor ext k ε) (hε : ε < 1 / 2)
    (prog : ReadOnceProgram (N + r) S Bool)
    (hComp : ∀ (x : BitString N) (s : BitString r),
      prog.eval (Fin.append x s) = ext x s) :
    (2 : ℝ) ^ ((N : ℝ) - k) < Fintype.card S := by
  classical
  let st : BitString N → S := fun x => (List.ofFn x).foldlIdx prog.stepAt prog.start
  let g : S → BitString r → Bool := fun q s =>
    prog.accept ((List.ofFn s).foldlIdx prog.stepAt q N)
  have hfac : ∀ x s, ext x s = g (st x) s := fun x s => by
    rw [← hComp x s, readOnceProgram_eval_append]
  by_contra hle
  push Not at hle
  have hS_ne : (univ : Finset S).Nonempty := ⟨st (fun _ => false), mem_univ _⟩
  have hfib_exists : ∃ q : S, (2 : ℝ) ^ k ≤ (#{x : BitString N | st x = q} : ℝ) := by
    by_contra hno
    push Not at hno
    have hsum_nat : ∑ q : S, #{x : BitString N | st x = q} = 2 ^ N := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := st) (s := (univ : Finset (BitString N)))
        (t := (univ : Finset S)) (fun _ _ => mem_univ _)
      rw [card_univ, BitString.card] at h1
      exact h1.symm
    have hsum_lt : (∑ q : S, (#{x : BitString N | st x = q} : ℝ)) <
        (Fintype.card S : ℝ) * (2 : ℝ) ^ k :=
      calc ∑ q : S, (#{x : BitString N | st x = q} : ℝ)
          < ∑ _q : S, (2 : ℝ) ^ k := Finset.sum_lt_sum_of_nonempty hS_ne fun q _ => hno q
        _ = (Fintype.card S : ℝ) * (2 : ℝ) ^ k := by rw [sum_const, card_univ, nsmul_eq_mul]
    have hrhs_le : (Fintype.card S : ℝ) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ N :=
      calc (Fintype.card S : ℝ) * (2 : ℝ) ^ k
          ≤ (2 : ℝ) ^ ((N : ℝ) - k) * (2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (2 : ℝ) ^ (N : ℝ) := by rw [← Real.rpow_add two_pos, sub_add_cancel]
        _ = (2 : ℝ) ^ N := Real.rpow_natCast 2 N
    cast_linarith [hsum_nat]
  obtain ⟨q, hq_card⟩ := hfib_exists
  set Fq : Finset (BitString N) := univ.filter fun x => st x = q
  have hFq_pos : 0 < #Fq := by
    exact_mod_cast (lt_of_lt_of_le (by positivity) hq_card : (0 : ℝ) < #Fq)
  have hFq_ne : Fq.Nonempty := Finset.card_pos.mp hFq_pos
  have hk_ent : k ≤ minEntropy (PMF.uniformOfFinset Fq hFq_ne) := by
    rw [minEntropy_uniformOfFinset,
      Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hFq_pos)]
    exact hq_card
  have hdist := hExt (PMF.uniformOfFinset Fq hFq_ne) hk_ent
  have hdet :
      ((PMF.uniformOfFinset Fq hFq_ne).bind fun x =>
        (PMF.uniformOfFintype (BitString r)).map fun s => (s, ext x s)) =
      (PMF.uniformOfFintype (BitString r)).map fun s => (s, g q s) := by
    ext p
    rw [PMF.bind_apply]
    have hcongr : ∀ x : BitString N,
        (PMF.uniformOfFinset Fq hFq_ne) x *
          ((PMF.uniformOfFintype (BitString r)).map fun s => (s, ext x s)) p =
        (PMF.uniformOfFinset Fq hFq_ne) x *
          ((PMF.uniformOfFintype (BitString r)).map fun s => (s, g q s)) p := fun x => by
      by_cases hx : x ∈ Fq
      · have hfn : (fun s : BitString r => (s, ext x s)) = (fun s : BitString r => (s, g q s)) :=
          funext fun s => by rw [hfac x s, (mem_filter.mp hx).2]
        rw [hfn]
      · rw [(PMF.apply_eq_zero_iff _ x).mpr (by rwa [PMF.mem_support_uniformOfFinset_iff]),
          zero_mul, zero_mul]
    rw [tsum_congr hcongr, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hdet, dist_uniform_graph_bool_eq_half] at hdist
  linarith

end Cslib.Combinatorics.FiniteField
