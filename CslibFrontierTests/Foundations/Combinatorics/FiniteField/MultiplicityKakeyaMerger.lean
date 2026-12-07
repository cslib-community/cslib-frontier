/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Combinatorics.FiniteField.MultiplicityKakeyaMerger
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for `MultiplicityKakeyaMerger`

Ordinary-import client checks exercising concrete finite-field witnesses over `ZMod 2`, `ZMod 3`,
`ZMod 11`, and `ZMod 601` for every public theorem in
`CslibFrontier/Foundations/Combinatorics/FiniteField/MultiplicityKakeyaMerger.lean`.
-/

public section

namespace CslibFrontierTests.Foundations.Combinatorics.FiniteField.MultiplicityKakeyaMerger

open Finset MvPolynomial Cslib Cslib.Combinatorics.FiniteField Cslib.Probability
  Cslib.Probability.PMF Cslib.BitString Cslib.BranchingPrograms

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
private instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 601) := ⟨by norm_num⟩

/-! ### 1. Characteristic-2 Hasse calculus & Multiplicity Schwartz–Zippel tight witness -/

/-- Over `ZMod 2`, `P(X₀, X₁, X₂) = X₀² (X₀ + 1)²` vanishes to order `2` at all `8` points of
`(ZMod 2)³`, achieving exact equality `8 * 2 * 2 = 4 * 2³` in Multiplicity Schwartz–Zippel while
all ordinary first-order partial derivatives vanish identically. -/
private noncomputable def tightChar2Poly : MvPolynomial (Fin 3) (ZMod 2) :=
  (X 0 : MvPolynomial (Fin 3) (ZMod 2)) ^ 2 * (X 0 + 1) ^ 2

private theorem tightChar2Poly_eq :
    tightChar2Poly = (X 0 : MvPolynomial (Fin 3) (ZMod 2)) ^ 4 + X 0 ^ 2 := by
  dsimp only [tightChar2Poly]
  have h2 : (2 : MvPolynomial (Fin 3) (ZMod 2)) = 0 := by
    rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  linear_combination (X 0 ^ 3 : MvPolynomial (Fin 3) (ZMod 2)) * h2

private theorem tightChar2Poly_ne_zero : tightChar2Poly ≠ 0 := by
  intro h
  have hc := congrArg (fun p => p.coeff (Finsupp.single (0 : Fin 3) 4)) h
  rw [tightChar2Poly_eq] at hc
  change ((X 0 : MvPolynomial (Fin 3) (ZMod 2)) ^ 4).coeff (Finsupp.single 0 4) +
    ((X 0 : MvPolynomial (Fin 3) (ZMod 2)) ^ 2).coeff (Finsupp.single 0 4) = 0 at hc
  rw [X_pow_eq_monomial, X_pow_eq_monomial, coeff_monomial, coeff_monomial, ite_eq_left rfl,
    ite_eq_right (by intro heq; have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq; simp at this),
    add_zero] at hc
  exact one_ne_zero hc

private theorem tightChar2Poly_totalDegree : tightChar2Poly.totalDegree ≤ 4 := by
  rw [tightChar2Poly_eq]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [X_pow_eq_monomial]
    exact (totalDegree_monomial_le _ _).trans_eq (Finsupp.degree_single 0 4)
  · rw [X_pow_eq_monomial]
    exact ((totalDegree_monomial_le _ _).trans_eq (Finsupp.degree_single 0 2)).trans (by decide)

private theorem tightChar2Poly_vanishesToOrder (a : Fin 3 → ZMod 2) :
    VanishesToOrder tightChar2Poly a 2 := by
  intro i hi
  rw [eval_mvHasseDeriv, tightChar2Poly_eq]
  have hsh : MvPolynomial.shift a ((X 0 : MvPolynomial (Fin 3) (ZMod 2)) ^ 4 + X 0 ^ 2) =
      X 0 ^ 4 + X 0 ^ 2 := by
    have h2 : (2 : MvPolynomial (Fin 3) (ZMod 2)) = 0 := by
      rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
    have ha : a 0 ^ 4 + a 0 ^ 2 = 0 := by
      have hz : ∀ x : ZMod 2, x ^ 4 + x ^ 2 = 0 := by decide
      exact hz (a 0)
    have hca : (C (a 0) : MvPolynomial (Fin 3) (ZMod 2)) ^ 4 + C (a 0) ^ 2 = 0 := by
      rw [← map_pow, ← map_pow, ← map_add, ha, map_zero]
    rw [map_add, map_pow, map_pow, shift_X]
    linear_combination
      (2 * X 0 ^ 3 * C (a 0) + 3 * X 0 ^ 2 * C (a 0) ^ 2 + 2 * X 0 * C (a 0) ^ 3 +
        X 0 * C (a 0)) * h2 + hca
  rw [hsh]
  change ((X 0 : MvPolynomial (Fin 3) (ZMod 2)) ^ 4).coeff i +
    ((X 0 : MvPolynomial (Fin 3) (ZMod 2)) ^ 2).coeff i = 0
  have hne4 : Finsupp.single (0 : Fin 3) 4 ≠ i := fun h => by
    have hd := congrArg Finsupp.degree h
    rw [Finsupp.degree_single] at hd; omega
  have hne2 : Finsupp.single (0 : Fin 3) 2 ≠ i := fun h => by
    have hd := congrArg Finsupp.degree h
    rw [Finsupp.degree_single] at hd; omega
  rw [X_pow_eq_monomial, X_pow_eq_monomial, coeff_monomial, coeff_monomial, ite_eq_right hne4,
    ite_eq_right hne2, add_zero]

/-- Concrete witness exercising `@[expose]` unfolding of `mvHasseDeriv`, `coeff_mvHasseDeriv`,
`totalDegree_mvHasseDeriv_le`, `vanishesToOrder_iff_le_vanishingMult`,
`vanishesToOrder_mvHasseDeriv`, `eval_hasseDeriv_aeval_curve_eq_zero`,
`sum_vanishingMult_piFinset_mul_le`, and `card_filter_vanishesToOrder_piFinset_mul_le` (for an
arbitrary `DecidablePred` instance, with zero `open Classical`) on `tightChar2Poly` over
`ZMod 2`. -/
example :
    mvHasseDeriv (Finsupp.single 0 2) tightChar2Poly =
      (MvPolynomial.shift (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) (ZMod 2))
        tightChar2Poly).coeff (Finsupp.single 0 2) ∧
    (mvHasseDeriv (Finsupp.single 0 2) tightChar2Poly).coeff 0 = 1 ∧
    (mvHasseDeriv (Finsupp.single 0 2) tightChar2Poly).totalDegree ≤ 2 ∧
    (∀ a : Fin 3 → ZMod 2, 2 ≤ vanishingMult tightChar2Poly a) ∧
    (∀ a : Fin 3 → ZMod 2, VanishesToOrder (mvHasseDeriv (Finsupp.single 0 1) tightChar2Poly) a 1) ∧
    (Polynomial.hasseDeriv 1
      (MvPolynomial.aeval (fun _ : Fin 3 => Polynomial.X ^ 2 + Polynomial.X) tightChar2Poly)).eval
        (0 : ZMod 2) = 0 ∧
    (∑ a ∈ Fintype.piFinset (fun _ : Fin 3 => (univ : Finset (ZMod 2))),
      vanishingMult tightChar2Poly a) * #(univ : Finset (ZMod 2)) ≤ 4 * 2 ^ 3 ∧
    (∀ [DecidablePred fun a : Fin 3 → ZMod 2 => VanishesToOrder tightChar2Poly a 2],
      #{a ∈ Fintype.piFinset (fun _ : Fin 3 => (univ : Finset (ZMod 2))) |
        VanishesToOrder tightChar2Poly a 2} * 2 * #(univ : Finset (ZMod 2)) = 4 * 2 ^ 3) := by
  refine ⟨rfl, ?_, ?_,
    fun a => (vanishesToOrder_iff_le_vanishingMult tightChar2Poly_ne_zero a 2).mp
      (tightChar2Poly_vanishesToOrder a),
    fun a => by
      simpa only [Finsupp.degree_single] using
        vanishesToOrder_mvHasseDeriv (tightChar2Poly_vanishesToOrder a) (Finsupp.single 0 1),
    eval_hasseDeriv_aeval_curve_eq_zero (m := 2) (by
      have h0 : (fun _ : Fin 3 =>
          (Polynomial.X ^ 2 + Polynomial.X : Polynomial (ZMod 2)).eval 0) = fun _ => 0 := by
        funext _; simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]; decide
      rw [h0]; exact tightChar2Poly_vanishesToOrder (fun _ => 0)) (by decide),
    ?_, ?_⟩
  · rw [coeff_mvHasseDeriv, zero_add, tightChar2Poly_eq]
    have hsupp : (Finsupp.single (0 : Fin 3) 2).support = {0} := by
      ext v; fin_cases v <;> simp
    rw [hsupp, prod_singleton, Finsupp.single_eq_same, Nat.choose_self, one_smul]
    change ((X 0 : MvPolynomial (Fin 3) (ZMod 2)) ^ 4).coeff (Finsupp.single 0 2) +
      ((X 0 : MvPolynomial (Fin 3) (ZMod 2)) ^ 2).coeff (Finsupp.single 0 2) = 1
    rw [X_pow_eq_monomial, X_pow_eq_monomial, coeff_monomial, coeff_monomial,
      ite_eq_right (by intro heq; have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq; simp at this),
      ite_eq_left rfl, zero_add]
  · refine (totalDegree_mvHasseDeriv_le _ _).trans ?_
    have hd := tightChar2Poly_totalDegree
    rw [Finsupp.degree_single]
    omega
  · simpa only [card_univ, ZMod.card] using
      sum_vanishingMult_piFinset_mul_le tightChar2Poly_ne_zero tightChar2Poly_totalDegree
        (univ : Finset (ZMod 2))
  · intro _
    have hle := card_filter_vanishesToOrder_piFinset_mul_le (m := 2)
      tightChar2Poly_ne_zero tightChar2Poly_totalDegree (univ : Finset (ZMod 2))
    have hfilt : (Fintype.piFinset (fun _ : Fin 3 => (univ : Finset (ZMod 2)))).filter
        (fun a => VanishesToOrder tightChar2Poly a 2) = univ := by
      ext a
      simp only [mem_filter, Fintype.mem_piFinset, mem_univ, implies_true, true_and,
        tightChar2Poly_vanishesToOrder a]
    rw [hfilt, card_univ, Fintype.card_fun, Fintype.card_fin, card_univ, ZMod.card] at hle ⊢
    norm_num

/-- Concrete check of `mvHasseDeriv_comp` on `(X 0 : MvPolynomial (Fin 2) (ZMod 3)) ^ 2`. -/
example :
    mvHasseDeriv (Finsupp.single (0 : Fin 2) 1)
      (mvHasseDeriv (Finsupp.single (0 : Fin 2) 1)
        ((X 0 : MvPolynomial (Fin 2) (ZMod 3)) ^ 2)) =
    2 • mvHasseDeriv (Finsupp.single 0 1 + Finsupp.single 0 1)
      ((X 0 : MvPolynomial (Fin 2) (ZMod 3)) ^ 2) := by
  have h := mvHasseDeriv_comp (Finsupp.single (0 : Fin 2) 1) (Finsupp.single (0 : Fin 2) 1)
    ((X 0 : MvPolynomial (Fin 2) (ZMod 3)) ^ 2)
  have hsupp : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (0 : Fin 2) 1).support = {0} := by
    ext v
    fin_cases v <;> simp [Finsupp.mem_support_iff]
  have h0 : (Finsupp.single (0 : Fin 2) 1) 0 = 1 := Finsupp.single_eq_same
  have hch : (1 + 1).choose 1 = 2 := by decide
  rw [hsupp, prod_singleton, h0, hch] at h
  exact h

/-! ### 2. Concrete Kakeya witnesses over `ZMod 2` (`n = 2, 3`) and `ZMod 3` (`n = 2`) -/

/-- Tight Kakeya set of size `3 = Nat.choose 3 2` in `(ZMod 2)²`. -/
private def kakeyaF2Two : Finset (Fin 2 → ZMod 2) :=
  {![0, 0], ![0, 1], ![1, 0]}

private theorem isKakeyaSet_kakeyaF2Two : IsKakeyaSet kakeyaF2Two := by
  unfold IsKakeyaSet
  decide

/-- Minimal Kakeya set of size `5` in `(ZMod 2)³`. -/
private def kakeyaF2Three : Finset (Fin 3 → ZMod 2) :=
  {![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![1, 0, 0], ![1, 1, 1]}

private theorem isKakeyaSet_kakeyaF2Three : IsKakeyaSet kakeyaF2Three := by
  unfold IsKakeyaSet
  decide

example :
    Nat.choose (Fintype.card (ZMod 2) + 2 - 1) 2 ≤ #kakeyaF2Two ∧
    Fintype.card (ZMod 2) ^ (2 * 2) ≤ #kakeyaF2Two * (2 * Fintype.card (ZMod 2) - 1) ^ 2 ∧
    Fintype.card (ZMod 2) ^ 2 ≤ #kakeyaF2Two * 2 ^ 2 ∧
    Nat.choose (Fintype.card (ZMod 2) + 3 - 1) 3 ≤ #kakeyaF2Three ∧
    Fintype.card (ZMod 2) ^ (2 * 3) ≤ #kakeyaF2Three * (2 * Fintype.card (ZMod 2) - 1) ^ 3 ∧
    Fintype.card (ZMod 2) ^ 3 ≤ #kakeyaF2Three * 2 ^ 3 :=
  ⟨dvir_kakeya_card_ge (by decide) isKakeyaSet_kakeyaF2Two,
   klss_kakeya_card_mul_pow_ge (by decide) isKakeyaSet_kakeyaF2Two,
   dkss_kakeya_card_mul_two_pow_ge (by decide) isKakeyaSet_kakeyaF2Two,
   dvir_kakeya_card_ge (by decide) isKakeyaSet_kakeyaF2Three,
   klss_kakeya_card_mul_pow_ge (by decide) isKakeyaSet_kakeyaF2Three,
   dkss_kakeya_card_mul_two_pow_ge (by decide) isKakeyaSet_kakeyaF2Three⟩

/-- Minimal Kakeya set of size `7` in `(ZMod 3)²`, exercising `card_kakeya_mul_choose_ge_choose`
at `(r = 3, m = 5, d = 8)`. -/
private def kakeyaF3Two : Finset (Fin 2 → ZMod 3) :=
  {![0, 0], ![1, 0], ![2, 0], ![0, 1], ![0, 2], ![1, 2], ![1, 1]}

private theorem isKakeyaSet_kakeyaF3Two : IsKakeyaSet kakeyaF3Two := by
  unfold IsKakeyaSet
  decide

example : Nat.choose (8 + 2) 2 ≤ #kakeyaF3Two * Nat.choose (5 + 2 - 1) 2 :=
  card_kakeya_mul_choose_ge_choose (r := 3) (m := 5) (d := 8) (by decide)
    isKakeyaSet_kakeyaF3Two (by decide) (by decide)
    (by rw [ZMod.card]; decide) (by rw [ZMod.card]; decide)

/-! ### 3. Concrete DKSS Somewhere-Random Merger, Two-Universal Hash, & Seed-Majority Witnesses -/

/-- Genuine somewhere-random 2-block source on `Fin 2 → Fin n → F`: block `i₀` is uniform on
`Fin n → F` while the other block is deterministically `0` (zero min-entropy). -/
private noncomputable def somewhereRandomSource (F : Type*) [Fintype F] [Nonempty F] [Zero F]
    (n : ℕ) (i₀ : Fin 2) : PMF (Fin 2 → Fin n → F) :=
  (PMF.uniformOfFintype (Fin n → F)).map fun u j => if j = i₀ then u else 0

private theorem minEntropy_map_somewhereRandomSource_same {F : Type*} [Fintype F] [Nonempty F]
    [Zero F] {n : ℕ} (i₀ : Fin 2) :
    minEntropy ((somewhereRandomSource F n i₀).map fun x => x i₀) =
      Real.logb 2 ((Fintype.card F : ℝ) ^ n) := by
  dsimp only [somewhereRandomSource]
  rw [PMF.map_comp]
  have hid : ((fun x : Fin 2 → Fin n → F => x i₀) ∘ fun u j => if j = i₀ then u else 0) = id :=
    funext fun _ => ite_eq_left rfl
  rw [hid, PMF.map_id, minEntropy_uniformOfFintype, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow]

private theorem minEntropy_map_somewhereRandomSource_other {F : Type*} [Fintype F] [Nonempty F]
    [Zero F] {n : ℕ} {i₀ j : Fin 2} (hj : j ≠ i₀) :
    minEntropy ((somewhereRandomSource F n i₀).map fun x => x j) = 0 := by
  dsimp only [somewhereRandomSource]
  rw [PMF.map_comp]
  have hconst : ((fun x : Fin 2 → Fin n → F => x j) ∘ fun u k => if k = i₀ then u else 0) =
      fun _ => (0 : Fin n → F) := funext fun _ => ite_eq_right hj
  have hpure : (PMF.uniformOfFintype (Fin n → F)).map (fun _ => (0 : Fin n → F)) =
      PMF.pure (0 : Fin n → F) := by
    ext y
    rw [PMF.map_apply, PMF.pure_apply]
    by_cases hy : y = 0
    · subst hy
      simp only [↓reduceIte, PMF.tsum_coe]
    · simp only [hy, ↓reduceIte, tsum_zero]
  rw [hconst, hpure, minEntropy_pure]

private def paramsZMod11 : CurveTubeParams (ZMod 11) 2 2 where
  nodes := ⟨fun j => (j.val : ZMod 11), fun j₁ j₂ h => by
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all⟩
  mult := 4
  dropOrder := 2
  polyDeg := 7

/-- Concrete DKSS `CurveTubeIncidenceBound` and `isSource_curveMerger` witness over `ZMod 11`
(`K_out = 3`) on `somewhereRandomSource (ZMod 11) 2 1`, where block `0` has `minEntropy = 0` and
block `1` is uniform. -/
example :
    CurveTubeIncidenceBound paramsZMod11 ∧
    minEntropy ((somewhereRandomSource (ZMod 11) 2 1).map fun x => x 0) = 0 ∧
    IsSource (curveMergerDist paramsZMod11.nodes (somewhereRandomSource (ZMod 11) 2 1))
      (Real.logb 2 (3 : ℕ)) (curveMergerError paramsZMod11 (Real.logb 2 (11 ^ 2))) := by
  refine ⟨curveTubeIncidenceBound_of_le paramsZMod11 (by decide) (by decide),
    minEntropy_map_somewhereRandomSource_other (by decide), ?_⟩
  have hk : Real.logb 2 (11 ^ 2) ≤
      minEntropy ((somewhereRandomSource (ZMod 11) 2 1).map fun x => x 1) := by
    rw [minEntropy_map_somewhereRandomSource_same, ZMod.card 11]
    norm_num
  exact isSource_curveMerger paramsZMod11 (by decide) (by decide)
    (by decide) (by rw [ZMod.card 11]; decide) (by decide) _ 1 hk

private def paramsZMod601 : CurveTubeParams (ZMod 601) 2 2 where
  nodes := ⟨fun j => (j.val : ZMod 601), fun j₁ j₂ h => by
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all⟩
  mult := 4
  dropOrder := 2
  polyDeg := 53

private theorem curveMergerError_zmod601_lt :
    (curveMergerError paramsZMod601 (Real.logb 2 ((601 : ℝ) ^ 2)) : ℝ) + (1 / 6 : ℝ) / 2 <
      1 / 6 := by
  have hpow : (2 : ℝ) ^ (-(Real.logb 2 ((601 : ℝ) ^ 2))) = ((601 : ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_logb two_pos (by norm_num) (by norm_num)]
  have hval : (curveMergerError paramsZMod601 (Real.logb 2 ((601 : ℝ) ^ 2)) : ℝ) =
      ((53 * 601 ^ 2 : ℕ) : ℝ) / ((2 * 601 : ℕ) : ℝ) * ((601 : ℝ) ^ 2)⁻¹ +
      ((53 * 1 : ℕ) : ℝ) / ((3 * 601 : ℕ) : ℝ) := by
    unfold curveMergerError paramsZMod601
    simp only [ZMod.card 601, hpow]
    rfl
  rw [hval]
  norm_num

/-- End-to-end concrete witness over `ZMod 601` (`K_out = 144`, `δ = 1 / 6`, total error `< 1 / 6`)
on `somewhereRandomSource (ZMod 601) 2 0` (block `0` uniform, block `1` deterministically `0`),
exercising `dist_curveMergerExtractor_le`, `dist_curveMergerTwoUniversal_le`,
`toOuterMeasure_seedMajority_ne_le_of_curveMergerExtractor` (failure probability `< 5 / 6`), and
`exists_seedMajority_eq_of_curveMergerExtractor` on non-constant predicates `y 0 || y 1`
(`3 / 4 ≥ 2 / 3`) and `y 0 && y 1` (`1 / 4 ≤ 1 / 3`). -/
example :
    let μ := somewhereRandomSource (ZMod 601) 2 0
    minEntropy (μ.map fun x => x 1) = 0 ∧
    ∃ (enc : (Fin 2 → ZMod 601) ↪ BitString 19),
      let hash : (Fin 2 → BitString 19) → (Fin 2 → ZMod 601) → BitString 2 :=
        fun s y => BitString.LinearHash.hash s (enc y)
      dist ((curveMergerDist paramsZMod601.nodes μ).bind fun y =>
        (PMF.uniformOfFintype (Fin 2 → BitString 19)).map fun s => (s, hash s y))
        (PMF.uniformOfFintype ((Fin 2 → BitString 19) × BitString 2)) ≤
          (curveMergerError paramsZMod601 (Real.logb 2 ((601 : ℝ) ^ 2)) : ℝ) + (1 / 6 : ℝ) / 2 ∧
      (μ.toOuterMeasure
        {x | seedMajority paramsZMod601.nodes (fun y s => hash s y)
          (fun y : BitString 2 => y 0 || y 1) x ≠ true}).toReal < 5 / 6 ∧
      (∃ x ∈ μ.support,
        seedMajority paramsZMod601.nodes (fun y s => hash s y)
          (fun y : BitString 2 => y 0 || y 1) x = true) ∧
      (∃ x ∈ μ.support,
        seedMajority paramsZMod601.nodes (fun y s => hash s y)
          (fun y : BitString 2 => y 0 && y 1) x = false) := by
  let μ := somewhereRandomSource (ZMod 601) 2 0
  refine ⟨minEntropy_map_somewhereRandomSource_other (by decide), ?_⟩
  have hcard : Fintype.card (Fin 2 → ZMod 601) ≤ Fintype.card (BitString 19) := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card 601, BitString.card]
    norm_num
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨enc, ?_⟩
  dsimp only
  let hash : (Fin 2 → BitString 19) → (Fin 2 → ZMod 601) → BitString 2 :=
    fun s y => BitString.LinearHash.hash s (enc y)
  have htwo : IsTwoUniversal (PMF.uniformOfFintype (Fin 2 → BitString 19)) hash :=
    fun x y hxy => BitString.LinearHash.isTwoUniversal 19 2 (enc x) (enc y) (enc.injective.ne hxy)
  have hk : Real.logb 2 ((601 : ℝ) ^ 2) ≤ minEntropy (μ.map fun x => x 0) := by
    rw [minEntropy_map_somewhereRandomSource_same, ZMod.card 601]
    norm_num
  have hlog : Real.logb 2 (Fintype.card (BitString 2)) + 2 * Real.logb 2 ((1 / 6 : ℝ)⁻¹) ≤
      Real.logb 2 ((144 : ℕ) : ℝ) := by
    rw [BitString.card]
    have hinv : (1 / 6 : ℝ)⁻¹ = 6 := by norm_num
    rw [hinv]
    have hmul : (2 : ℝ) * Real.logb 2 6 = Real.logb 2 (6 ^ (2 : ℕ)) := by
      rw [Real.logb_pow]; norm_num
    rw [hmul, ← Real.logb_mul (by norm_num) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  have hstrong : IsStrongExtractor (fun y s => hash s y)
      (Real.logb 2 (144 : ℕ)) ((1 / 6 : ℝ) / 2) :=
    htwo.isStrongExtractor_of_logb_le (by norm_num) hlog
  have hdist1 := dist_curveMergerTwoUniversal_le paramsZMod601 (by decide) (by decide)
    (by decide) (by rw [ZMod.card 601]; norm_num) (by decide) htwo (by norm_num) hlog μ 0 hk
  have hdist2 := dist_curveMergerExtractor_le paramsZMod601 (by decide) (by decide)
    (by decide) (by rw [ZMod.card 601]; norm_num) (by decide) (fun y s => hash s y) hstrong μ 0 hk
  have hfail := toOuterMeasure_seedMajority_ne_le_of_curveMergerExtractor paramsZMod601
    (by decide) (by decide) (by decide) (by rw [ZMod.card 601]; norm_num) (by decide)
    (fun y s => hash s y) hstrong.isExtractor μ 0 hk
    (fun y : BitString 2 => y 0 || y 1) true (δ_V := 1 / 4)
    (fun _ => by
      have hcnt : #{y : BitString 2 | (y 0 || y 1) = true} = 3 := by decide
      rw [hcnt, BitString.card]; norm_num)
    (fun h => absurd h (by decide))
  have hfail_lt : (μ.toOuterMeasure
      {x | seedMajority paramsZMod601.nodes (fun y s => hash s y)
        (fun y : BitString 2 => y 0 || y 1) x ≠ true}).toReal < 5 / 6 := by
    have herr := curveMergerError_zmod601_lt
    linarith
  have htrue := exists_seedMajority_eq_of_curveMergerExtractor paramsZMod601
    (by decide) (by decide) (by decide) (by rw [ZMod.card 601]; norm_num) (by decide)
    (fun y s => hash s y) hstrong.isExtractor μ 0 hk curveMergerError_zmod601_lt
    (fun y : BitString 2 => y 0 || y 1) true
    (fun _ => by
      have hcnt : #{y : BitString 2 | (y 0 || y 1) = true} = 3 := by decide
      rw [hcnt, BitString.card]; norm_num)
    (fun h => absurd h (by decide))
  have hfalse := exists_seedMajority_eq_of_curveMergerExtractor paramsZMod601
    (by decide) (by decide) (by decide) (by rw [ZMod.card 601]; norm_num) (by decide)
    (fun y s => hash s y) hstrong.isExtractor μ 0 hk curveMergerError_zmod601_lt
    (fun y : BitString 2 => y 0 && y 1) false
    (fun h => absurd h (by decide))
    (fun _ => by
      have hcnt : #{y : BitString 2 | (y 0 && y 1) = true} = 1 := by decide
      rw [hcnt, BitString.card]; norm_num)
  exact ⟨(le_min hdist1 hdist2).trans (min_le_left _ _), hfail_lt, htrue, hfalse⟩

/-! ### 4. Concrete `ReadOnceProgram` Width Lower Bound Witnesses -/

private theorem isStrongExtractor_innerProd (N : ℕ) :
    IsStrongExtractor
      (fun (x : BitString N) (s : BitString N) =>
        BitString.LinearHash.hash (fun _ : Fin 1 => s) x 0)
      (3 : ℝ) ((1 / 2 : ℝ) / 2) := by
  have hraw : IsStrongExtractor
      (fun (x : BitString N) (rows : Fin 1 → BitString N) => BitString.LinearHash.hash rows x)
      (3 : ℝ) ((1 / 2 : ℝ) / 2) := by
    refine BitString.LinearHash.isStrongExtractor N 1 (δ := 1 / 2) (by norm_num) ?_
    have hlog : Real.logb 2 (1 / 2 : ℝ)⁻¹ = 1 := by
      rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, Real.logb_self_eq_one (by norm_num)]
    rw [hlog]; norm_num
  intro src hsrc
  let eS : (Fin 1 → BitString N) ≃ BitString N := Equiv.funUnique (Fin 1) (BitString N)
  let eO : BitString 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
  let e : ((Fin 1 → BitString N) × BitString 1) ≃ (BitString N × Bool) :=
    Equiv.prodCongr eS eO
  have hm := dist_map_le
    (src.bind fun x => (PMF.uniformOfFintype (Fin 1 → BitString N)).map fun rows =>
      (rows, BitString.LinearHash.hash rows x))
    (PMF.uniformOfFintype ((Fin 1 → BitString N) × BitString 1)) e
  have heq_lhs :
      ((src.bind fun x => (PMF.uniformOfFintype (Fin 1 → BitString N)).map fun rows =>
        (rows, BitString.LinearHash.hash rows x)).map e) =
      (src.bind fun x => (PMF.uniformOfFintype (BitString N)).map fun s =>
        (s, BitString.LinearHash.hash (fun _ : Fin 1 => s) x 0)) := by
    rw [PMF.map_bind]
    congr 1; funext x
    rw [PMF.map_comp, ← uniformOfFintype_map_equiv eS, PMF.map_comp]
    refine congrArg (fun f => (PMF.uniformOfFintype (Fin 1 → BitString N)).map f)
      (funext fun rows => ?_)
    simp only [Function.comp_apply, e, eS, eO, Equiv.prodCongr_apply, Equiv.funUnique_apply,
      Prod.map_apply]
    have hrows : (fun _ : Fin 1 => rows default) = rows := funext fun i => by fin_cases i; rfl
    rw [hrows]
    rfl
  rw [heq_lhs, uniformOfFintype_map_equiv] at hm
  exact hm.trans (hraw src hsrc)

/-- Explicit read-once branching program of length `4 + 4` storing `x : BitString 4` in its first
`4` steps and accumulating `∑ j, x j * s j` over `GF(2)` in its final `4` steps. -/
def innerProdROP4 : ReadOnceProgram (4 + 4) (BitString 4 × Bool) Bool where
  start := (fun _ => false, false)
  step i st b :=
    if h : i.val < 4 then
      (Function.update st.1 ⟨i.val, h⟩ b, st.2)
    else
      (st.1, st.2 ^^ (st.1 ⟨i.val - 4, by omega⟩ && b))
  accept st := st.2

private theorem eval_innerProdROP4 (x s : BitString 4) :
    innerProdROP4.eval (Fin.append x s) = BitString.LinearHash.hash (fun _ : Fin 1 => s) x 0 := by
  revert x s
  decide

/-- Unconditional concrete instantiation of `rpow_lt_card_state_of_isStrongExtractor_readOnce` on
`innerProdROP4` (with zero hypotheses), alongside the general `N = 6, r = 6, k = 3` width `> 8`
lower bound. -/
example : (2 : ℝ) < Fintype.card (BitString 4 × Bool) := by
  have hlb := rpow_lt_card_state_of_isStrongExtractor_readOnce _
    (isStrongExtractor_innerProd 4) (by norm_num) innerProdROP4 eval_innerProdROP4
  have h2 : (2 : ℝ) ^ (((4 : ℕ) : ℝ) - 3) = 2 := by norm_num
  rwa [h2] at hlb

/-- Concrete `N = 6, r = 6, k = 3` inner-product strong extractor (error `1 / 4 < 1 / 2`) forcing
strictly more than `2 ^ (6 - 3) = 8` states in any source-first `ReadOnceProgram 12 S Bool`. -/
example {S : Type*} [Fintype S] (prog : ReadOnceProgram (6 + 6) S Bool)
    (hComp : ∀ (x : BitString 6) (s : BitString 6),
      prog.eval (Fin.append x s) = BitString.LinearHash.hash (fun _ : Fin 1 => s) x 0) :
    (8 : ℝ) < Fintype.card S := by
  have hlb := rpow_lt_card_state_of_isStrongExtractor_readOnce _
    (isStrongExtractor_innerProd 6) (by norm_num) prog hComp
  have h8 : (2 : ℝ) ^ (((6 : ℕ) : ℝ) - 3) = 8 := by norm_num
  rwa [h8] at hlb

end CslibFrontierTests.Foundations.Combinatorics.FiniteField.MultiplicityKakeyaMerger
