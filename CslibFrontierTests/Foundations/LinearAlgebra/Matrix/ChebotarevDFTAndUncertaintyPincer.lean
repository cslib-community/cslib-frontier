/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module

-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFTAndUncertaintyPincer
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases

/-!
# Tests for Chebotarev's Prime-DFT Dichotomy, Rigidity Pincer, and Tao–Meshulam Uncertainty

Exercises every public definition and theorem from
`CslibFrontier/Foundations/LinearAlgebra/Matrix/ChebotarevDFTAndUncertaintyPincer.lean` on concrete
finite witnesses over `ℚ` and prime fields `ZMod q` (`q ∈ {5, 7, 11, 13, 29}`), verifies the strict
zero-`Real` invariant (`assert_not_exists Real`), and guards standard axioms on all 28 public
theorems.
-/

assert_not_exists Real

set_option linter.privateModule false

namespace CslibFrontierTests.ChebotarevDFTAndUncertaintyPincer

open Matrix

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

private theorem isPrimitiveRoot_of_pow_eq_one {R : Type*} [CommMonoid R] {n : ℕ} (hn : 0 < n)
    {ζ : R} (h1 : ζ ^ n = 1) (hlt : ∀ m : Fin n, 0 < m.val → ζ ^ m.val ≠ 1) :
    IsPrimitiveRoot ζ n := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨h1, fun l hl => ?_⟩
  by_contra hndvd
  have hmod_pos : 0 < l % n := Nat.pos_of_ne_zero fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hmod_lt : l % n < n := Nat.mod_lt l hn
  have hpow : ζ ^ (l % n) = 1 := by
    have hdiv := Nat.div_add_mod l n
    rw [← hdiv, pow_add, pow_mul, h1, one_pow, one_mul] at hl
    exact hl
  exact hlt ⟨l % n, hmod_lt⟩ hmod_pos hpow

private theorem primRoot_1_rat : IsPrimitiveRoot (1 : ℚ) 1 := IsPrimitiveRoot.one

private theorem primRoot_2_rat : IsPrimitiveRoot (-1 : ℚ) 2 :=
  isPrimitiveRoot_of_pow_eq_one (by omega) (by decide) (by decide)

private theorem primRoot_3_zmod7 : IsPrimitiveRoot (2 : ZMod 7) 3 :=
  isPrimitiveRoot_of_pow_eq_one (by omega) (by decide) (by decide)

private theorem primRoot_4_zmod5 : IsPrimitiveRoot (2 : ZMod 5) 4 :=
  isPrimitiveRoot_of_pow_eq_one (by omega) (by decide) (by decide)

private theorem primRoot_4_zmod13 : IsPrimitiveRoot (5 : ZMod 13) 4 :=
  isPrimitiveRoot_of_pow_eq_one (by omega) (by decide) (by decide)

private theorem primRoot_5_zmod11 : IsPrimitiveRoot (4 : ZMod 11) 5 :=
  isPrimitiveRoot_of_pow_eq_one (by omega) (by decide) (by decide)

private theorem primRoot_6_zmod7 : IsPrimitiveRoot (3 : ZMod 7) 6 :=
  isPrimitiveRoot_of_pow_eq_one (by omega) (by decide) (by decide)

private theorem primRoot_6_zmod13 : IsPrimitiveRoot (4 : ZMod 13) 6 :=
  isPrimitiveRoot_of_pow_eq_one (by omega) (by decide) (by decide)

private theorem primRoot_7_zmod29 : IsPrimitiveRoot (7 : ZMod 29) 7 :=
  isPrimitiveRoot_of_pow_eq_one (by omega) (by decide) (by decide)

/-! ### 1. DFT matrix, shifted-Taylor valuation, and Chebotarev dichotomies -/

example :
    rootDFTMatrix ℚ 2 (-1) 0 0 = 1 ∧
    rootDFTMatrix ℚ 2 (-1) 0 1 = 1 ∧
    rootDFTMatrix ℚ 2 (-1) 1 0 = 1 ∧
    rootDFTMatrix ℚ 2 (-1) 1 1 = -1 := by
  simp only [rootDFTMatrix_apply]
  decide

example : ringChar ℚ ≠ 2 ∧ ringChar (ZMod 7) ≠ 3 ∧ ringChar (ZMod 29) ≠ 7 :=
  ⟨ringChar_ne_of_isPrimitiveRoot_prime Nat.prime_two primRoot_2_rat,
   ringChar_ne_of_isPrimitiveRoot_prime Nat.prime_three primRoot_3_zmod7,
   ringChar_ne_of_isPrimitiveRoot_prime (by decide) primRoot_7_zmod29⟩

/-- Concrete `k = 3` shifted-Taylor valuation witness at `u = ![0, 1, 2]`, `v = ![0, 1, 3]`:
coefficients `0, 1, 2` vanish and `2 * coeff 3 = 2 * 6 = 12`, so `coeff 3 = 6`. -/
example :
    let F : Polynomial ℤ :=
      (Matrix.of fun a b : Fin 3 =>
        (1 + Polynomial.X : Polynomial ℤ) ^
          ((![0, 1, 2] : Fin 3 → ℕ) a * (![0, 1, 3] : Fin 3 → ℕ) b)).det
    F.coeff 0 = 0 ∧ F.coeff 1 = 0 ∧ F.coeff 2 = 0 ∧ F.coeff 3 = 6 := by
  have h := chebotarev_shifted_det_valuation (![0, 1, 2] : Fin 3 → ℕ) (![0, 1, 3] : Fin 3 → ℕ)
  rcases h with ⟨hvan, hlead⟩
  have hfac : (∏ t : Fin 3, (t.val.factorial : ℤ)) = 2 := by decide
  have hvu : (∏ a : Fin 3, ∏ b ∈ Finset.Ioi a,
      (((![0, 1, 2] : Fin 3 → ℕ) b : ℤ) - ((![0, 1, 2] : Fin 3 → ℕ) a : ℤ))) = 2 := by decide
  have hvv : (∏ a : Fin 3, ∏ b ∈ Finset.Ioi a,
      (((![0, 1, 3] : Fin 3 → ℕ) b : ℤ) - ((![0, 1, 3] : Fin 3 → ℕ) a : ℤ))) = 6 := by decide
  rw [hfac, hvu, hvv] at hlead
  have hc3 : ((Matrix.of fun a b : Fin 3 =>
      (1 + Polynomial.X : Polynomial ℤ) ^
        ((![0, 1, 2] : Fin 3 → ℕ) a * (![0, 1, 3] : Fin 3 → ℕ) b)).det).coeff 3 = 6 :=
    mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hlead
  exact ⟨hvan 0 (by decide), hvan 1 (by decide), hvan 2 (by decide), hc3⟩

/-- Concrete characteristic-zero total regularity (`n = 1, 2`) and composite failure (`n = 4`). -/
example :
    (rootDFTMatrix ℚ 1 1).IsTotallyRegular ∧
    (rootDFTMatrix ℚ 2 (-1)).IsTotallyRegular ∧
    ¬ (rootDFTMatrix (ZMod 5) 4 2).IsTotallyRegular ∧
    ¬ (rootDFTMatrix ℚ 4 (-1)).IsTotallyRegular := by
  refine ⟨(isTotallyRegular_rootDFTMatrix_iff (by omega) primRoot_1_rat).mpr (Or.inl rfl),
    isTotallyRegular_rootDFTMatrix_of_prime Nat.prime_two primRoot_2_rat,
    not_isTotallyRegular_rootDFTMatrix_of_mul (a := 2) (b := 2) (by omega) (by omega)
      (by decide : (2 : ZMod 5) ^ (2 * 2) = 1),
    not_isTotallyRegular_rootDFTMatrix_of_mul (a := 2) (b := 2) (by omega) (by omega)
      (by decide : (-1 : ℚ) ^ (2 * 2) = 1)⟩

/-- All-characteristic border minor nonsingularity (`k = 3 = 5 - 2`) and small total regularity
over prime fields `ZMod 7`, `ZMod 11`, and `ZMod 29` (`n ∈ {3, 5, 7}`). -/
example :
    ((rootDFTMatrix (ZMod 11) 5 4).submatrix
      (![0, 1, 3] : Fin 3 → Fin 5) (![0, 2, 4] : Fin 3 → Fin 5)).det ≠ 0 ∧
    (rootDFTMatrix (ZMod 7) 3 2).IsTotallyRegular ∧
    (rootDFTMatrix (ZMod 11) 5 4).IsTotallyRegular ∧
    (rootDFTMatrix (ZMod 29) 7 7).IsTotallyRegular := by
  refine ⟨det_submatrix_rootDFTMatrix_prime_ne_zero_of_border Nat.prime_five primRoot_5_zmod11
      (by omega) (Or.inr (by omega)) (by decide) (by decide),
    isTotallyRegular_rootDFTMatrix_small (Or.inr (Or.inr (Or.inl rfl))) primRoot_3_zmod7,
    isTotallyRegular_rootDFTMatrix_small (Or.inr (Or.inr (Or.inr rfl))) primRoot_5_zmod11,
    (isTotallyRegular_rootDFTMatrix_seven_iff primRoot_7_zmod29).mpr (by
      rw [ZMod.ringChar_zmod_n]; decide)⟩

/-- Non-vacuous `𝔽_8` counterexample: total regularity fails and `3 + 4 = 7 < 8`. -/
example :
    ∃ (K : Type) (hF : Field K) (hfin : Fintype K),
      letI := hF; letI := hfin;
      CharP K 2 ∧ Fintype.card K = 8 ∧
      ∃ (ζ : K) (f : ZMod 7 → K),
        IsPrimitiveRoot ζ 7 ∧ ¬ (rootDFTMatrix K 7 ζ).IsTotallyRegular ∧
        {i : ZMod 7 | f i ≠ 0}.ncard + {j : ZMod 7 | zmodDFT ζ f j ≠ 0}.ncard = 7 := by
  obtain ⟨K, hF, hfin, hchar, hcard, ζ, f, hprim, hnot, _, hsupp, hdft⟩ :=
    exists_charTwo_rootDFTMatrix_seven_counterexample
  exact ⟨K, hF, hfin, hchar, hcard, ζ, f, hprim, hnot, by omega⟩

/-! ### 2. Rigidity pincer, Pillai row-folding, and `{-1, 0, 1}` rational descent -/

/-- Exact all-field rank-`1` rigidities at `n ∈ {2, 3, 5}` and Reiman/spike bounds at `n = 5`. -/
example :
    (rootDFTMatrix ℚ 2 (-1)).rigidity 1 = 1 ∧
    (rootDFTMatrix (ZMod 7) 3 2).rigidity 1 = 3 ∧
    (rootDFTMatrix (ZMod 11) 5 4).rigidity 1 = 13 ∧
    (rootDFTMatrix (ZMod 11) 5 4).rigidity 1 ≤ 5 ^ 2 - 3 * 5 + 3 ∧
    12 * (12 - 5) ≤ 5 * 5 * (5 - 1) := by
  have h5 := rigidity_one_rootDFTMatrix_five primRoot_5_zmod11
  have hspike := (rigidity_one_rootDFTMatrix_le_spike (by omega) primRoot_5_zmod11).right
  have hreiman := (isTotallyRegular_rootDFTMatrix_small
    (Or.inr (Or.inr (Or.inr rfl))) primRoot_5_zmod11).choose_two_sub_rigidity_one_le (by omega)
  have hu : 5 * 5 - (rootDFTMatrix (ZMod 11) 5 4).rigidity 1 = 12 := by omega
  exact ⟨rigidity_one_rootDFTMatrix_two primRoot_2_rat,
    rigidity_one_rootDFTMatrix_three primRoot_3_zmod7, h5, hspike, hu ▸ hreiman.right⟩

/-- Strict sub-Reiman composite separation at `n ∈ {4, 6}` (with concrete `cauchyNat` totally
regular witnesses over `ZMod 13`) and Pillai rank-`2` bound at `n = 6`. -/
example :
    (rootDFTMatrix (ZMod 5) 4 2).rigidity 1 = 6 ∧
    (rootDFTMatrix (ZMod 13) 4 5).rigidity 1 = 6 ∧
    7 ≤ (cauchyNat (ZMod 13) 4).rigidity 1 ∧
    (rootDFTMatrix (ZMod 7) 6 3).rigidity 1 ≤ 18 ∧
    (rootDFTMatrix (ZMod 13) 6 4).rigidity 1 ≤ 18 ∧
    20 ≤ (cauchyNat (ZMod 13) 6).rigidity 1 ∧
    (rootDFTMatrix (ZMod 7) 6 3).rigidity 2 ≤ 16 := by
  have h4 := (rigidity_one_rootDFTMatrix_four_lt_totallyRegular primRoot_4_zmod5).left
  have h4_13 := rigidity_one_rootDFTMatrix_four_lt_totallyRegular primRoot_4_zmod13
  have h4_tr := h4_13.right (cauchyNat (ZMod 13) 4) (isTotallyRegular_cauchyNat_zmod (by omega))
  have h6 := (rigidity_one_rootDFTMatrix_six_lt_totallyRegular primRoot_6_zmod7).left
  have h6_13 := rigidity_one_rootDFTMatrix_six_lt_totallyRegular primRoot_6_zmod13
  have h6_tr := h6_13.right (cauchyNat (ZMod 13) 6) (isTotallyRegular_cauchyNat_zmod (by omega))
  have hpillai := rigidity_rootDFTMatrix_mul_le_pillai (a := 2) (b := 3) (by omega) (by omega)
    primRoot_6_zmod7
  have hval : (2 * 3) ^ 2 - 2 ^ 2 * ∑ q ∈ Finset.range 3, Nat.gcd q 3 = 16 := by decide
  exact ⟨h4, h4_13.left, h4_tr, h6, h6_13.left, h6_tr, hpillai.trans_eq hval⟩

/-- Concrete all-rank SSS check at `p = 2, r = 1` (`ℚ`) and `{-1, 0, 1}` rational descent at
`p = 2` (exact entries) and `p = 3, r = 1` (`6 ≤ rigidity 1`). -/
example :
    cyclotomicPrimeDFT ℚ 2 (0, 0) 0 = 1 ∧
    cyclotomicPrimeDFT ℚ 2 (0, 1) 1 = -1 ∧
    cyclotomicPrimeDFTSquare ℚ 2 1 1 = -1 ∧
    1 ≤ (rootDFTMatrix ℚ 2 (-1)).rigidity 1 ∧
    6 ≤ (cyclotomicPrimeDFTSquare ℚ 3).rigidity 1 := by
  have hsss2 := rootDFTMatrix_prime_choose_rigidity_lb Nat.prime_two (r := 1) (by omega)
    primRoot_2_rat
  have hlb2 : 1 ≤ (rootDFTMatrix ℚ 2 (-1)).rigidity 1 := by
    by_contra hlt
    have h0 : (rootDFTMatrix ℚ 2 (-1)).rigidity 1 = 0 := by omega
    rw [h0] at hsss2
    exact absurd hsss2 (by decide)
  have hdesc := cyclotomicPrimeDFTSquare_choose_rigidity_lb Nat.prime_three (r := 1) (by omega)
  obtain ⟨s₀, _, hmul_le, hbinom⟩ := hdesc
  have hs₀_ge3 : 3 ≤ s₀ := by
    by_contra hlt
    have hcases : s₀ = 0 ∨ s₀ = 1 ∨ s₀ = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> exact absurd hbinom (by decide)
  have h6 : 6 ≤ (cyclotomicPrimeDFTSquare ℚ 3).rigidity 1 := by omega
  exact ⟨by decide, by decide, by decide, hlb2, h6⟩

/-! ### 3. Tao (2005) prime uncertainty and Meshulam (2006) abelian uncertainty -/

/-- Concrete `zmodDFT` and Tao uncertainty + bijective support attainment at `p = 2` over `ℚ`. -/
example :
    let f : ZMod 2 → ℚ := fun i => if i = 0 then 1 else 0
    zmodDFT (-1 : ℚ) f 0 = 1 ∧ zmodDFT (-1 : ℚ) f 1 = 1 ∧
    3 ≤ {i : ZMod 2 | f i ≠ 0}.ncard + {j : ZMod 2 | zmodDFT (-1 : ℚ) f j ≠ 0}.ncard ∧
    ∃ g : ZMod 2 → ℚ, (∀ i : ZMod 2, g i ≠ 0 ↔ i ∈ ({0} : Finset (ZMod 2))) ∧
      (∀ j : ZMod 2, zmodDFT (-1 : ℚ) g j ≠ 0 ↔ j ∈ ({0, 1} : Finset (ZMod 2))) := by
  let f : ZMod 2 → ℚ := fun i => if i = 0 then 1 else 0
  have hf_ne : f ≠ 0 := fun h0 => by
    have hval := congrFun h0 0
    exact (by decide : (1 : ℚ) ≠ 0) hval
  have htao := tao_prime_uncertainty primRoot_2_rat hf_ne
  obtain ⟨g, hgA, hgB, _⟩ := tao_exists_exact_support_and_unique primRoot_2_rat
    (A := ({0} : Finset (ZMod 2))) (B := ({0, 1} : Finset (ZMod 2)))
    (by decide) (by decide) (by decide)
  have hdft_eval : ∀ j : ZMod 2, zmodDFT (-1 : ℚ) f j = 1 := fun j => by
    dsimp only [zmodDFT]
    rw [Finset.sum_eq_single (0 : ZMod 2)]
    · simp only [f, ↓reduceIte, ZMod.val_zero, zero_mul, pow_zero, mul_one]
    · intro i _ hne
      simp only [f, hne, ↓reduceIte, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  exact ⟨hdft_eval 0, hdft_eval 1, htao, ⟨g, hgA, hgB⟩⟩

/-- Concrete `meshulamBound` evaluations and identities (`prime`, `dvd`, `le_mul`). -/
example :
    meshulamBound 5 2 = 4 ∧
    meshulamBound 6 2 = 3 ∧
    meshulamBound 6 3 = 2 ∧
    meshulamBound 6 4 = 2 ∧
    meshulamBound 12 5 = 3 ∧
    12 ≤ 5 * meshulamBound 12 5 := by
  refine ⟨meshulamBound_prime Nat.prime_five (by omega) (by omega),
    meshulamBound_dvd (n := 6) (d := 2) (by omega) (by decide),
    meshulamBound_dvd (n := 6) (d := 3) (by omega) (by decide),
    by decide, by decide, le_mul_meshulamBound (by omega) (by omega)⟩

/-- Concrete `abelianDFT` on `ZMod 2 × ZMod 2` over `ℚ` exercising Meshulam's lower bound,
unit-exact attainment at `k = 2`, and `zmodDFT_meshulam_pincer` on `ZMod 2`. -/
example :
    let ns : Fin 2 → ℕ := ![2, 2]
    letI : ∀ t : Fin 2, NeZero (ns t) := fun t => by fin_cases t <;> exact ⟨by decide⟩
    let ζ : Fin 2 → ℚ := ![-1, -1]
    let f : (∀ t : Fin 2, ZMod (ns t)) → ℚ := fun x => if x 0 = 0 ∧ x 1 = 0 then 1 else 0
    abelianDFT ζ f (fun _ => 0) = 1 ∧
    meshulamBound 4 1 ≤ {ξ | abelianDFT ζ f ξ ≠ 0}.ncard ∧
    (∃ g : (∀ t : Fin 2, ZMod (ns t)) → ℚ,
      g ≠ 0 ∧ {x | g x ≠ 0}.ncard ≤ 2 ∧ {ξ | abelianDFT ζ g ξ ≠ 0}.ncard = 2) ∧
    (∃ h : ZMod 2 → ℚ,
      {i : ZMod 2 | h i ≠ 0}.ncard = 2 ∧ {j : ZMod 2 | zmodDFT (-1 : ℚ) h j ≠ 0}.ncard = 1) := by
  let ns : Fin 2 → ℕ := ![2, 2]
  have : ∀ t : Fin 2, NeZero (ns t) := fun t => by fin_cases t <;> exact ⟨by decide⟩
  let ζ : Fin 2 → ℚ := ![-1, -1]
  have hζ : ∀ t : Fin 2, IsPrimitiveRoot (ζ t) (ns t) := fun t => by
    fin_cases t <;> exact primRoot_2_rat
  let f : (∀ t : Fin 2, ZMod (ns t)) → ℚ := fun x => if x 0 = 0 ∧ x 1 = 0 then 1 else 0
  have hf_ne : f ≠ 0 := fun h0 => by
    have hval := congrFun h0 (fun _ => 0)
    exact (by decide : (1 : ℚ) ≠ 0) hval
  have hf_supp : {x : ∀ t : Fin 2, ZMod (ns t) | f x ≠ 0}.ncard ≤ 1 := by
    have hsub : {x : ∀ t : Fin 2, ZMod (ns t) | f x ≠ 0} ⊆ ({fun _ => 0} : Set _) := by
      intro x hx
      rw [Set.mem_singleton_iff]
      funext t
      have hcond : x 0 = 0 ∧ x 1 = 0 := by
        by_contra hnot
        exact hx (by simp only [f, hnot, ↓reduceIte])
      fin_cases t
      · exact hcond.left
      · exact hcond.right
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)
  have hprod : ∏ t : Fin 2, ns t = 4 := by decide
  have hlb := abelianDFT_support_ge_meshulamBound hζ hf_ne hf_supp
  rw [hprod] at hlb
  obtain ⟨g, hg_ne, hg_supp, hg_dft⟩ :=
    exists_abelianDFT_support_eq_meshulamBound hζ (k := 2) (by omega) (by rw [hprod]; omega)
  rw [hprod, show meshulamBound 4 2 = 2 by decide] at hg_dft
  obtain ⟨_, _, hpincer_div⟩ := zmodDFT_meshulam_pincer primRoot_2_rat
  obtain ⟨h, hh1, hh2⟩ := hpincer_div 2 (by omega) (dvd_refl 2)
  have hdft0 : abelianDFT ζ f (fun _ => 0) = 1 := by
    dsimp only [abelianDFT]
    rw [Finset.sum_eq_single (fun _ => 0)]
    · simp only [f, and_self, ↓reduceIte, ZMod.val_zero, mul_zero, pow_zero, Finset.prod_const_one,
        mul_one]
    · intro x _ hne
      have hnot : ¬ (x 0 = 0 ∧ x 1 = 0) := fun ⟨h0, h1⟩ => hne (funext fun t => by
        fin_cases t
        · exact h0
        · exact h1)
      simp only [f, hnot, ↓reduceIte, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  exact ⟨hdft0, hlb, ⟨g, hg_ne, hg_supp, hg_dft⟩, ⟨h, hh1, hh2⟩⟩

/-! ### 4. Standard-axiom guards (100% of public theorems: 28 / 28) -/

/-- info: 'Matrix.rootDFTMatrix_apply' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.rootDFTMatrix_apply

/--
info: 'Matrix.ringChar_ne_of_isPrimitiveRoot_prime' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.ringChar_ne_of_isPrimitiveRoot_prime

/--
info: 'Matrix.chebotarev_shifted_det_valuation' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.chebotarev_shifted_det_valuation

/--
info: 'Matrix.isTotallyRegular_rootDFTMatrix_of_prime' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.isTotallyRegular_rootDFTMatrix_of_prime

/--
info: 'Matrix.not_isTotallyRegular_rootDFTMatrix_of_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.not_isTotallyRegular_rootDFTMatrix_of_mul

/--
info: 'Matrix.isTotallyRegular_rootDFTMatrix_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.isTotallyRegular_rootDFTMatrix_iff

/--
info: 'Matrix.det_submatrix_rootDFTMatrix_prime_ne_zero_of_border' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.det_submatrix_rootDFTMatrix_prime_ne_zero_of_border

/--
info: 'Matrix.isTotallyRegular_rootDFTMatrix_small' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.isTotallyRegular_rootDFTMatrix_small

/--
info: 'Matrix.isTotallyRegular_rootDFTMatrix_seven_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.isTotallyRegular_rootDFTMatrix_seven_iff

/--
info: 'Matrix.IsTotallyRegular.choose_two_sub_rigidity_one_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.IsTotallyRegular.choose_two_sub_rigidity_one_le

/--
info: 'Matrix.rigidity_one_rootDFTMatrix_le_spike' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.rigidity_one_rootDFTMatrix_le_spike

/--
info: 'Matrix.rigidity_one_rootDFTMatrix_two' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.rigidity_one_rootDFTMatrix_two

/--
info: 'Matrix.rigidity_one_rootDFTMatrix_three' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.rigidity_one_rootDFTMatrix_three

/--
info: 'Matrix.rigidity_one_rootDFTMatrix_five' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.rigidity_one_rootDFTMatrix_five

/--
info: 'Matrix.rigidity_one_rootDFTMatrix_four_lt_totallyRegular' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.rigidity_one_rootDFTMatrix_four_lt_totallyRegular

/--
info: 'Matrix.rigidity_one_rootDFTMatrix_six_lt_totallyRegular' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.rigidity_one_rootDFTMatrix_six_lt_totallyRegular

/--
info: 'Matrix.rigidity_rootDFTMatrix_mul_le_pillai' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.rigidity_rootDFTMatrix_mul_le_pillai

/--
info: 'Matrix.rootDFTMatrix_prime_choose_rigidity_lb' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.rootDFTMatrix_prime_choose_rigidity_lb

/--
info: 'Matrix.cyclotomicPrimeDFTSquare_choose_rigidity_lb' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.cyclotomicPrimeDFTSquare_choose_rigidity_lb

/--
info: 'Matrix.tao_prime_uncertainty' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.tao_prime_uncertainty

/--
info: 'Matrix.tao_exists_exact_support_and_unique' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.tao_exists_exact_support_and_unique

/--
info: 'Matrix.exists_charTwo_rootDFTMatrix_seven_counterexample' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.exists_charTwo_rootDFTMatrix_seven_counterexample

/--
info: 'Matrix.meshulamBound_prime' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.meshulamBound_prime

/--
info: 'Matrix.meshulamBound_dvd' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.meshulamBound_dvd

/--
info: 'Matrix.le_mul_meshulamBound' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.le_mul_meshulamBound

/--
info: 'Matrix.abelianDFT_support_ge_meshulamBound' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.abelianDFT_support_ge_meshulamBound

/--
info: 'Matrix.exists_abelianDFT_support_eq_meshulamBound' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.exists_abelianDFT_support_eq_meshulamBound

/--
info: 'Matrix.zmodDFT_meshulam_pincer' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.zmodDFT_meshulam_pincer

end CslibFrontierTests.ChebotarevDFTAndUncertaintyPincer
