/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Computability.Communication.SymmetricPatternSignRank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Client tests and non-vacuity witnesses for `SymmetricPatternSignRank`

Exercises every public definition and theorem of
`CslibFrontier.Computability.Communication.SymmetricPatternSignRank` on concrete non-vacuous
finite instances (with zero `open Classical`), including:
1. Computable `by decide` checks on `profileSignChanges` and `modCountBool`.
2. Explicit `n = 4, t = 2` (`Exactly-2`) verification of `symBinomialDual`,
   `symBinomialDual_sign_and_orth`, `symBinomialDual_dynamic_range_le`,
   `signRank_patternFun_symmetric_ge` (`2 ≤ signRank` at `k = 192`),
   `signRank_patternFun_symmetric_span_ge`, and `signRank_patternFun_symmetric_le`
   (`4 ≤ signRank ≤ 137` at `k = 4`).
3. Concrete instantiations of `signRank_patternFun_exactlyT_ge`,
   `two_pow_le_signRank_patternFun_modCountThree`, and composite-modulus (`m = 6`)
   `two_pow_le_signRank_patternFun_modCount`.
4. Explicit 2-bit `XOR` duality witness for both directions of
   `not_isPTFOn_iff_exists_nonneg_orthogonal_dual`.
5. Non-square (`Fin 4 × Fin 8`, `[H₄ | H₄]`) nonempty-`Bad` witness deriving `2 ≤ signRank g` from
   `signRank_ge_of_twoSided_corrupted_witness` and single-entry corrupted parity-pattern witness for
   `signRank_patternFun_twoSided_corrupted_ge`.
-/

open Finset Matrix Cslib Cslib.BitString Cslib.Communication
open scoped BigOperators Matrix.Norms.L2Operator

namespace CslibFrontierTests.SymmetricPatternSignRank

/-! ### 1. Computable checks on `profileSignChanges` and `modCountBool` -/

example : profileSignChanges (![true, false, false, true] : Fin 4 → Bool) = 2 := by decide

example : modCountBool 3 4 ![true, true, true, false] = true := by decide

example : modCountBool 3 4 ![true, true, false, false] = false := by decide

example : modCountBool 6 6 (fun _ => true) = true := by decide

example : modCountBool 6 6 ![true, false, false, false, false, false] = false := by decide

/-! ### 2. `Exactly-2` on `4` bits (`n = 4, t = 2` guardrail case) -/

example : profileSignChanges (fun m : Fin 5 => decide (m.val = 2)) = 2 := by decide

/-- Non-vacuous evaluation, sign/orthogonality, and dynamic-range witness at `n = 4, t = 2`. -/
example :
    let D : Fin 5 → Bool := fun m => decide (m.val = 2)
    (∀ z : Fin 4 → Bool,
      0 < signVal (D ⟨#(univ.filter fun i => z i = true),
        Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (card_fin 4))⟩) *
        symBinomialDual D z) ∧
    fourierCoeff (symBinomialDual D) ({0} : Finset (Fin 4)) = 0 ∧
    |symBinomialDual D (fun _ => false)| ≤
      96 * |symBinomialDual D ![true, true, false, false]| := by
  intro D
  obtain ⟨hsign, horth⟩ := symBinomialDual_sign_and_orth D
  have hS : profileSignChanges D = 2 := by decide
  have hcard1 : #({0} : Finset (Fin 4)) < profileSignChanges D := by
    rw [hS, card_singleton]
    omega
  have hdyn := symBinomialDual_dynamic_range_le D
    (fun _ => false) ![true, true, false, false]
  dsimp only at hdyn
  have hc42 : Nat.choose 4 2 = 6 := by decide
  rw [hS, hc42] at hdyn
  refine ⟨hsign, horth {0} hcard1, ?_⟩
  norm_num at hdyn
  exact hdyn

/-- Non-vacuous `2 ≤ signRank` witness at `(n = 4, k = 192)` for `signRank_patternFun_symmetric_ge`
and two-sided sandwich `4 ≤ signRank ≤ 137` at `(n = 4, k = 4)` for `Exactly-2`. -/
example :
    let D : Fin 5 → Bool := fun m => decide (m.val = 2)
    let f : (Fin 4 → Bool) → Bool := fun z =>
      D ⟨#(univ.filter fun i => z i = true),
        Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (card_fin 4))⟩
    2 ≤ signRank (patternFun 4 192 f) ∧
    4 ≤ signRank (patternFun 4 4 f) ∧
    signRank (patternFun 4 4 f) ≤ 137 := by
  intro D f
  have hS : profileSignChanges D = 2 := by decide
  have hge_full :=
    signRank_patternFun_symmetric_ge (n := 4) (k := 192) (by omega) D
  dsimp only at hge_full
  rw [hS] at hge_full
  have hspan : ∀ j : Fin 4,
      D j.castSucc ≠ D j.succ → 1 ≤ j.val ∧ j.val < 1 + 2 := by
    intro j hj
    fin_cases j <;> simp [D] at hj ⊢
  have hge_span := signRank_patternFun_symmetric_span_ge (n := 4) (k := 4) (a := 1) (L := 2)
    (by omega) (by omega) D hspan
  dsimp only at hge_span
  rw [hS] at hge_span
  have hle := signRank_patternFun_symmetric_le (n := 4) (k := 4) D
  dsimp only at hle
  rw [hS] at hle
  refine ⟨?_, ?_, ?_⟩
  · have hc42 : Nat.choose 4 2 = 6 := by decide
    have hval : √(((192 : ℕ) : ℝ) ^ 2) / ((4 ^ (4 - 2) * (4).choose 2 : ℕ) : ℝ) = 2 := by
      rw [hc42, Real.sqrt_sq (by positivity)]
      norm_num
    rw [hval] at hge_full
    exact_mod_cast hge_full
  · have hv2 : √(((4 : ℕ) : ℝ) ^ 2) / ((4 ^ (2 - 2) * (2).choose 2 : ℕ) : ℝ) = 4 := by
      rw [Real.sqrt_sq (by positivity)]
      norm_num
    rw [hv2] at hge_span
    exact_mod_cast hge_span
  · have hsum : ∑ j ∈ range (2 + 1), (4 * 4).choose j = 137 := by decide
    rwa [hsum] at hle

/-! ### 3. `Exactly-t`, `MOD_3`, and composite `MOD_6` witnesses -/

example :
    5 ≤ signRank (patternFun 3 5 fun z : Fin 3 → Bool =>
      decide (#(univ.filter fun i => z i = true) = 1)) :=
  signRank_patternFun_exactlyT_ge (n := 3) (k := 5) (t := 1) (by omega) (by omega) (by omega)

example : 2 ≤ signRank (patternFun 6 64 (modCountBool 3 6)) := by
  simpa using two_pow_le_signRank_patternFun_modCountThree (n := 6)

example : 16 ≤ signRank (patternFun 4 (256 ^ 6) (modCountBool 6 4)) := by
  simpa using two_pow_le_signRank_patternFun_modCount (m := 6) (n := 4) (by omega) (by omega)

example : 4 ≤ signRank (patternFun 2 (256 ^ 5) (modCountBool 5 2)) := by
  simpa using two_pow_le_signRank_patternFun_modCount (m := 5) (n := 2) (by omega) (by omega)

/-! ### 4. Gordan–Hahn–Banach PTF duality on 2-bit `XOR` -/

/-- `XOR` on `Fin 2 → Bool` is not a degree-`≤ 1` PTF, witnessed by `ψ z = signVal (f z) / 4`. -/
example :
    let T : Finset (Finset (Fin 2)) := {∅, {0}, {1}}
    let f : (Fin 2 → Bool) → Bool := fun z => xor (z 0) (z 1)
    ¬ IsPTFOn T f ∧
    ∃ ψ : (Fin 2 → Bool) → ℝ,
      ∑ z, |ψ z| = 1 ∧ (∀ z, 0 ≤ signVal (f z) * ψ z) ∧ ∀ S ∈ T, fourierCoeff ψ S = 0 := by
  intro T f
  let ψ₀ : (Fin 2 → Bool) → ℝ := fun z => signVal (f z) / 4
  have hψ₀ :
      ∑ z, |ψ₀ z| = 1 ∧ (∀ z, 0 ≤ signVal (f z) * ψ₀ z) ∧ ∀ S ∈ T, fourierCoeff ψ₀ S = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · have habs : ∀ z : Fin 2 → Bool, |ψ₀ z| = 1 / 4 := fun z => by
        dsimp only [ψ₀]
        rw [abs_div, abs_signVal]
        norm_num
      simp [habs]
    · intro z
      dsimp only [ψ₀]
      rw [mul_div_assoc', signVal_mul_self]
      norm_num
    · intro S hS
      have hchi : ψ₀ = fun z => (1 / 4 : ℝ) * chi ℝ (univ : Finset (Fin 2)) z := by
        funext z
        have huniv : (univ : Finset (Fin 2)) = {0, 1} := by decide
        rw [huniv, chi_eq_prod_signVal, prod_pair (by decide)]
        dsimp only [ψ₀, f]
        rw [signVal_xor]
        ring
      rw [hchi, fourierCoeff_const_mul, fourierCoeff_chi]
      have hne : (univ : Finset (Fin 2)) ≠ S := by
        intro heq
        have hc := congrArg Finset.card heq
        rw [card_univ, Fintype.card_fin] at hc
        simp only [T, mem_insert, mem_singleton] at hS
        rcases hS with rfl | rfl | rfl <;> simp at hc
      rw [ite_eq_right hne, mul_zero]
  have hnot : ¬ IsPTFOn T f :=
    (not_isPTFOn_iff_exists_nonneg_orthogonal_dual T f).mpr ⟨ψ₀, hψ₀⟩
  exact ⟨hnot, (not_isPTFOn_iff_exists_nonneg_orthogonal_dual T f).mp hnot⟩

/-! ### 5. Rectangular (`Fin 4 × Fin 8`) and pattern-matrix corrupted Forster witnesses -/

/-- Non-square `Fin 4 × Fin 8` `[H₄ | H₄]` witness with nonempty `Bad = {(0, 0)}`, `g 0 0 ≠ f 0 0`,
and nontrivial lower bound `2 ≤ signRank g` (`√32 / (√8 + 2) > 1`). -/
example :
    let f : Fin 4 → Fin 8 → Bool := fun x y =>
      xor (decide (x.val % 2 = 1) && decide (y.val % 2 = 1))
        (decide (x.val / 2 = 1) && decide ((y.val % 4) / 2 = 1))
    let Bad : Finset (Fin 4 × Fin 8) := {(0, 0)}
    let g : Fin 4 → Fin 8 → Bool := fun x y => if (x, y) ∈ Bad then !(f x y) else f x y
    g 0 0 ≠ f 0 0 ∧ Bad.Nonempty ∧ 2 ≤ signRank g := by
  intro f Bad g
  let W : Matrix (Fin 4) (Fin 8) ℝ := Matrix.of fun x y => signVal (f x y)
  have hagree : ∀ x y, (x, y) ∉ Bad → g x y = f x y := fun x y hxy => ite_eq_right hxy
  have hW1 : ∀ x y, (x, y) ∉ Bad → 1 ≤ signVal (f x y) * W x y := fun x y _ => by
    dsimp only [W, Matrix.of_apply]
    rw [signVal_mul_self]
  have hWbad : ∀ x y, (x, y) ∈ Bad → |W x y| ≤ (1 : ℝ) := fun x y _ => by
    dsimp only [W, Matrix.of_apply]
    rw [abs_signVal]
  have hrow : ∀ x : Fin 4, #(univ.filter fun y : Fin 8 => (x, y) ∈ Bad) ≤ 1 := by
    intro x
    have hsub : (univ.filter fun y : Fin 8 => (x, y) ∈ Bad) ⊆ {0} := fun y hy => by
      have hmem := (mem_filter.mp hy).2
      rw [mem_singleton] at hmem ⊢
      exact congrArg Prod.snd hmem
    exact (card_le_card hsub).trans (by simp)
  have hcol : ∀ y : Fin 8, #(univ.filter fun x : Fin 4 => (x, y) ∈ Bad) ≤ 1 := by
    intro y
    have hsub : (univ.filter fun x : Fin 4 => (x, y) ∈ Bad) ⊆ {0} := fun x hx => by
      have hmem := (mem_filter.mp hx).2
      rw [mem_singleton] at hmem ⊢
      exact congrArg Prod.fst hmem
    exact (card_le_card hsub).trans (by simp)
  have hW_norm : ‖W‖ ≤ √8 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 8) fun v => ?_
    have hv_norm : ‖v‖ = √(∑ y : Fin 8, v.ofLp y ^ 2) := by
      simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    have hWv_norm :
        ‖((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap W) v‖ =
          √(∑ x : Fin 4, (W *ᵥ v.ofLp) x ^ 2) := by
      have hWv_eq :
          ((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap W) v =
            WithLp.toLp 2 (W *ᵥ v.ofLp) := rfl
      rw [hWv_eq]
      simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    rw [hv_norm, hWv_norm]
    let q : Fin 8 → ℝ := v.ofLp
    have hMv_sq : ∑ x : Fin 4, (W *ᵥ q) x ^ 2 ≤ 8 * ∑ y : Fin 8, q y ^ 2 := by
      have hdiff :
          8 * ∑ y : Fin 8, q y ^ 2 - ∑ x : Fin 4, (W *ᵥ q) x ^ 2 =
            4 * ((q 0 - q 4) ^ 2 + (q 1 - q 5) ^ 2 + (q 2 - q 6) ^ 2 + (q 3 - q 7) ^ 2) := by
        rw [Fin.sum_univ_eight, Fin.sum_univ_four]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, W, Matrix.of_apply]
        dsimp only [f, signVal]
        norm_num
        ring
      have hsq_nn :
          0 ≤ 4 * ((q 0 - q 4) ^ 2 + (q 1 - q 5) ^ 2 + (q 2 - q 6) ^ 2 + (q 3 - q 7) ^ 2) := by
        positivity
      linarith
    calc √(∑ x : Fin 4, (W *ᵥ q) x ^ 2)
        ≤ √(8 * ∑ y : Fin 8, q y ^ 2) := Real.sqrt_le_sqrt hMv_sq
      _ = √8 * √(∑ y : Fin 8, q y ^ 2) := Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8) _
  have h := signRank_ge_of_twoSided_corrupted_witness f g Bad W (ρ := 1) (tr := 1) (tc := 1)
    (by norm_num) hagree hW1 hWbad hrow hcol
  have hcard : (Fintype.card (Fin 4) : ℝ) * (Fintype.card (Fin 8) : ℝ) = 4 * 8 := by
    simp only [Fintype.card_fin]
    norm_num
  have h1 : √(((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) = 1 := by norm_num
  rw [hcard, h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at h
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4] at h
  have hbound : 2 * √8 ≤ (√8 + 2) * (signRank g : ℝ) := by
    calc 2 * √8 ≤ (‖W‖ + (1 + 1) * 1) * (signRank g : ℝ) := h
      _ ≤ (√8 + (1 + 1) * 1) * (signRank g : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ = (√8 + 2) * (signRank g : ℝ) := by ring
  have h2lt : (2 : ℝ) < √8 := by
    rw [← hsqrt4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsr_ge2 : 2 ≤ signRank g := by
    by_contra hlt
    have hle1 : (signRank g : ℝ) ≤ 1 := by exact_mod_cast (by omega : signRank g ≤ 1)
    have hle_rhs : (√8 + 2) * (signRank g : ℝ) ≤ √8 + 2 := by
      calc (√8 + 2) * (signRank g : ℝ)
          ≤ (√8 + 2) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = √8 + 2 := mul_one _
    linarith
  exact ⟨by decide, singleton_nonempty _, hsr_ge2⟩

/-- Concrete corrupted 2-bit parity pattern matrix `(n = 2, k = 4)` with nonempty `Bad` and
positive derived lower bound `2 ≤ signRank g`. -/
example :
    let f : (Fin 2 → Bool) → Bool := fun z => xor (z 0) (z 1)
    let x₀ : Fin 2 → Fin 4 → Bool := fun _ _ => false
    let y₀ : (Fin 2 → Fin 4) × (Fin 2 → Bool) := (fun _ => 0, fun _ => false)
    let Bad : Finset ((Fin 2 → Fin 4 → Bool) × ((Fin 2 → Fin 4) × (Fin 2 → Bool))) := {(x₀, y₀)}
    let g : (Fin 2 → Fin 4 → Bool) → ((Fin 2 → Fin 4) × (Fin 2 → Bool)) → Bool :=
      fun x y => if (x, y) ∈ Bad then !(patternFun 2 4 f x y) else patternFun 2 4 f x y
    2 ≤ signRank g := by
  intro f x₀ y₀ Bad g
  let φ : (Fin 2 → Bool) → ℝ := fun z => signVal (f z)
  have hmin : ∀ z : Fin 2 → Bool, (1 : ℝ) ≤ signVal (f z) * φ z := fun z => by
    dsimp only [φ]
    rw [signVal_mul_self]
  have hmax : ∀ z : Fin 2 → Bool, |φ z| ≤ (1 : ℝ) := fun z => by
    dsimp only [φ]
    rw [abs_signVal]
  have horth : ∀ S : Finset (Fin 2), #S < 2 → fourierCoeff φ S = 0 := by
    intro S hS
    have hchi : φ = chi ℝ (univ : Finset (Fin 2)) := by
      funext z
      have huniv : (univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [huniv, chi_eq_prod_signVal, prod_pair (by decide)]
      exact signVal_xor (z 0) (z 1)
    rw [hchi, fourierCoeff_chi]
    have hne : (univ : Finset (Fin 2)) ≠ S := by
      intro heq
      rw [← heq, card_univ, Fintype.card_fin] at hS
      omega
    exact ite_eq_right hne
  have hagree : ∀ x y, (x, y) ∉ Bad → g x y = patternFun 2 4 f x y := fun x y hxy => by
    simp [g, hxy]
  have hrow : ∀ x, #(univ.filter fun y => (x, y) ∈ Bad) ≤ 1 := fun x => by
    have hsub : (univ.filter fun y => (x, y) ∈ Bad) ⊆ {y₀} := fun y hy => by
      have hmem := (mem_filter.mp hy).2
      rw [mem_singleton] at hmem ⊢
      exact congrArg Prod.snd hmem
    exact (card_le_card hsub).trans (by simp)
  have hcol : ∀ y, #(univ.filter fun x => (x, y) ∈ Bad) ≤ 1 := fun y => by
    have hsub : (univ.filter fun x => (x, y) ∈ Bad) ⊆ {x₀} := fun x hx => by
      have hmem := (mem_filter.mp hx).2
      rw [mem_singleton] at hmem ⊢
      exact congrArg Prod.fst hmem
    exact (card_le_card hsub).trans (by simp)
  have h := signRank_patternFun_twoSided_corrupted_ge (n := 2) (k := 4) (d := 2)
    (tr := 1) (tc := 1) (by omega) f φ (m₀ := 1) (M₀ := 1) (by norm_num) hmin hmax horth
    g Bad hagree hrow hcol
  dsimp only at h
  have hN : √((2 : ℝ) ^ (2 * 4) * (2 * ((4 : ℕ) : ℝ)) ^ 2) = 128 := by
    have hval : (2 : ℝ) ^ (2 * 4) * (2 * ((4 : ℕ) : ℝ)) ^ 2 = (128 : ℝ) ^ 2 := by norm_num
    rw [hval, Real.sqrt_sq (by norm_num)]
  have hk : √(((4 : ℕ) : ℝ) ^ 2) = 4 := by
    rw [Real.sqrt_sq (by positivity)]
    norm_num
  have htr : √(((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) = 1 := by norm_num
  rw [hN, hk, htr] at h
  -- `128 ≤ (1 / 4 * 128 + 2 * 1) * signRank g = 34 * signRank g`, so `4 ≤ signRank g`, hence `2 ≤`.
  have hsr_real : (2 : ℝ) ≤ (signRank g : ℝ) := by linarith
  exact_mod_cast hsr_real

end CslibFrontierTests.SymmetricPatternSignRank
