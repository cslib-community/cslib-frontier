/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.BooleanAnalysis.PTFIntegerWeight.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `PTFIntegerWeight.Basic`

Concrete witnesses and boundary checks for:

* `padDummy`, `IsPTF.padDummy`, and `exists_isUnitMarginPTF_of_padDummy` on non-constant 2-bit
  AND (`Fin 2 → Bool` padded to `Fin 4 → Bool`), including a unit-margin representation with a
  nonzero dummy-coordinate weight that averages out under `exists_isUnitMarginPTF_of_padDummy`.
* Degree and weight failure boundaries: 2-bit XOR (`xor2`) fails `IsPTF 1` both before and after
  `padDummy` while satisfying `IsPTF 2`, and 2-bit AND satisfies `HasBitPTFWeight 1 1` /
  `HasIntLTFLinearWeight 1` while failing at weight `W = 0`.
* Basis conversions (`IsBitPTFRep.exists_isUnitMarginPTF`,
  `hasIntLTFLinearWeight_iff_hasBitPTFWeight_one`) and concrete `3 × 3` `upperShiftMatrix` /
  `bidiagInv` identities.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.BooleanAnalysis.PTFIntegerWeight.Basic

open Cslib.BitString Finset Matrix
open scoped BigOperators

/-! ### Concrete functions and `padDummy` behavior -/

/-- Non-constant 2-bit conjunction (`true` iff both bits are `true`). -/
private def and2 : (Fin 2 → Bool) → Bool :=
  fun x => x 0 && x 1

/-- 2-bit conjunction padded from `Fin 2` to `Fin 4` with two dummy coordinates. -/
private def paddedAnd2 : (Fin 4 → Bool) → Bool :=
  padDummy (by decide : 2 ≤ 4) and2

/-- Non-constant 2-bit parity (`true` iff the two bits differ). -/
private def xor2 : (Fin 2 → Bool) → Bool :=
  fun x => x 0 ^^ x 1

/-- `padDummy` preserves `and2` on concrete inputs covering both `false` and `true` outputs, and
is invariant under arbitrary changes to the dummy coordinates `2` and `3`. -/
example :
    paddedAnd2 ![false, false, true, false] = false ∧
    paddedAnd2 ![false, true, true, true] = false ∧
    paddedAnd2 ![true, false, false, true] = false ∧
    paddedAnd2 ![true, true, false, false] = true ∧
    (∀ a b c₁ d₁ c₂ d₂ : Bool,
      paddedAnd2 ![a, b, c₁, d₁] = paddedAnd2 ![a, b, c₂, d₂] ∧
      paddedAnd2 ![a, b, c₁, d₁] = and2 ![a, b]) ∧
    (∀ x y : Fin 4 → Bool, x 0 = y 0 → x 1 = y 1 → paddedAnd2 x = paddedAnd2 y) := by
  refine ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ => ⟨rfl, rfl⟩, fun x y h0 h1 => ?_⟩
  simp only [paddedAnd2, padDummy, and2]
  change (x 0 && x 1) = (y 0 && y 1)
  rw [h0, h1]

/-- Boundary case `n = N = 2`: `padDummy` with zero added dummy variables is the identity. -/
example (x : Fin 2 → Bool) : padDummy (le_refl 2) and2 x = and2 x := rfl

/-! ### PTF representability and unit-margin averaging under `padDummy` -/

private def and2Poly (x : Fin 2 → Bool) : ℝ :=
  1 + chi ℝ {0} x + chi ℝ {1} x

private theorem fourierCoeff_and2Poly (S : Finset (Fin 2)) :
    fourierCoeff and2Poly S =
      (if S = ∅ then (1 : ℝ) else 0) +
      (if ({0} : Finset (Fin 2)) = S then 1 else 0) +
      (if ({1} : Finset (Fin 2)) = S then 1 else 0) := by
  unfold and2Poly
  rw [fourierCoeff_add, fourierCoeff_add, fourierCoeff_const, fourierCoeff_chi, fourierCoeff_chi]

private theorem isUnitMarginPTF_and2 : IsUnitMarginPTF 1 and2 and2Poly := by
  refine ⟨fun S hS => ?_, fun x => ?_⟩
  · rw [fourierCoeff_and2Poly]
    have h0 : S ≠ ∅ := fun h => by subst h; simp at hS
    have h1 : ({0} : Finset (Fin 2)) ≠ S := fun h => by rw [← h] at hS; simp at hS
    have h2 : ({1} : Finset (Fin 2)) ≠ S := fun h => by rw [← h] at hS; simp at hS
    simp only [h0, h1, h2, ↓reduceIte, add_zero]
  · simp only [and2, and2Poly, chi_singleton]
    cases x 0 <;> cases x 1 <;> norm_num

/-- `IsPTF.padDummy` preserves degree-1 PTF representability of `and2` when padded to 4 bits. -/
example : IsPTF 1 paddedAnd2 :=
  isUnitMarginPTF_and2.isPTF.padDummy (by decide : 2 ≤ 4)

/-- Unit-margin degree-1 PTF for `paddedAnd2` that deliberately places a nonzero weight `1` on the
dummy coordinate `2`. -/
private def paddedAnd2PolyWithDummy (x : Fin 4 → Bool) : ℝ :=
  2 + 2 * chi ℝ {0} x + 2 * chi ℝ {1} x + chi ℝ {2} x

private theorem fourierCoeff_paddedAnd2PolyWithDummy (S : Finset (Fin 4)) :
    fourierCoeff paddedAnd2PolyWithDummy S =
      (if S = ∅ then (2 : ℝ) else 0) +
      2 * (if ({0} : Finset (Fin 4)) = S then 1 else 0) +
      2 * (if ({1} : Finset (Fin 4)) = S then 1 else 0) +
      (if ({2} : Finset (Fin 4)) = S then 1 else 0) := by
  unfold paddedAnd2PolyWithDummy
  rw [fourierCoeff_add, fourierCoeff_add, fourierCoeff_add, fourierCoeff_const,
    fourierCoeff_const_mul, fourierCoeff_const_mul, fourierCoeff_chi, fourierCoeff_chi,
    fourierCoeff_chi]

private theorem isUnitMarginPTF_paddedAnd2PolyWithDummy :
    IsUnitMarginPTF 1 paddedAnd2 paddedAnd2PolyWithDummy := by
  refine ⟨fun S hS => ?_, fun x => ?_⟩
  · rw [fourierCoeff_paddedAnd2PolyWithDummy]
    have h0 : S ≠ ∅ := fun h => by subst h; simp at hS
    have h1 : ({0} : Finset (Fin 4)) ≠ S := fun h => by rw [← h] at hS; simp at hS
    have h2 : ({1} : Finset (Fin 4)) ≠ S := fun h => by rw [← h] at hS; simp at hS
    have h3 : ({2} : Finset (Fin 4)) ≠ S := fun h => by rw [← h] at hS; simp at hS
    simp only [h0, h1, h2, h3, ↓reduceIte, mul_zero, add_zero]
  · change 1 ≤ signVal (x 0 && x 1) *
      (2 + 2 * chi ℝ {0} x + 2 * chi ℝ {1} x + chi ℝ {2} x)
    simp only [chi_singleton]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num

/-- `exists_isUnitMarginPTF_of_padDummy` averages out the nonzero dummy weight
(`fourierCoeff q {2} = 1`) on `Fin 4` to produce a unit-margin degree-1 representation `q'` of
`and2` on `Fin 2` preserving the original Fourier coefficients `2, 2, 2` and vanishing at
degree 2. -/
example :
    fourierCoeff paddedAnd2PolyWithDummy {2} = 1 ∧
    ∃ q' : (Fin 2 → Bool) → ℝ,
      IsUnitMarginPTF 1 and2 q' ∧
      fourierCoeff q' ∅ = 2 ∧
      fourierCoeff q' {0} = 2 ∧
      fourierCoeff q' {1} = 2 ∧
      fourierCoeff q' {0, 1} = 0 := by
  have hne20 : ({0} : Finset (Fin 4)) ≠ {2} := by decide
  have hne21 : ({1} : Finset (Fin 4)) ≠ {2} := by decide
  have hne01 : ({0} : Finset (Fin 4)) ≠ {1} := by decide
  have hne10 : ({1} : Finset (Fin 4)) ≠ {0} := by decide
  have hne2_0 : ({2} : Finset (Fin 4)) ≠ {0} := by decide
  have hne2_1 : ({2} : Finset (Fin 4)) ≠ {1} := by decide
  have hne0e : ({0} : Finset (Fin 4)) ≠ ∅ := by decide
  have hne1e : ({1} : Finset (Fin 4)) ≠ ∅ := by decide
  have hne2e : ({2} : Finset (Fin 4)) ≠ ∅ := by decide
  refine ⟨?_, ?_⟩
  · rw [fourierCoeff_paddedAnd2PolyWithDummy]
    simp only [hne2e, hne20, hne21, ↓reduceIte]
    norm_num
  · obtain ⟨q', hq', hfc⟩ :=
      exists_isUnitMarginPTF_of_padDummy (by decide : 2 ≤ 4) isUnitMarginPTF_paddedAnd2PolyWithDummy
    refine ⟨q', hq', ?_, ?_, ?_, ?_⟩
    · rw [hfc ∅, map_empty, fourierCoeff_paddedAnd2PolyWithDummy]
      simp only [hne0e, hne1e, hne2e, ↓reduceIte]
      norm_num
    · rw [hfc {0}, map_singleton, Fin.castLEEmb_apply]
      have h0 : (Fin.castLE (by decide : 2 ≤ 4) (0 : Fin 2)) = (0 : Fin 4) := rfl
      rw [h0, fourierCoeff_paddedAnd2PolyWithDummy]
      simp only [hne0e, hne10, hne2_0, ↓reduceIte]
      norm_num
    · rw [hfc {1}, map_singleton, Fin.castLEEmb_apply]
      have h1 : (Fin.castLE (by decide : 2 ≤ 4) (1 : Fin 2)) = (1 : Fin 4) := rfl
      rw [h1, fourierCoeff_paddedAnd2PolyWithDummy]
      simp only [hne1e, hne01, hne2_1, ↓reduceIte]
      norm_num
    · exact hq'.1 {0, 1} (by decide)

/-! ### Degree boundary on `xor2` (fails `d = 1`, holds at `d = 2`) -/

private theorem not_isPTF_one_xor2 : ¬ IsPTF 1 xor2 := by
  intro hptf
  obtain ⟨q, hdeg, hpos⟩ := isPTF_iff.1 hptf
  have hval (x : Fin 2 → Bool) :
      q x = fourierCoeff q ∅ + fourierCoeff q {0} * signVal (x 0) +
        fourierCoeff q {1} * signVal (x 1) := by
    rw [← sum_fourierCoeff_mul_chi q x]
    have huniv : (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
    rw [huniv, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_singleton, hdeg {0, 1} (by decide), zero_mul, add_zero, chi_empty, mul_one,
      chi_singleton, chi_singleton]
    ring
  have hff := hpos ![false, false]
  have hft := hpos ![false, true]
  have htf := hpos ![true, false]
  have htt := hpos ![true, true]
  simp only [xor2, hval, Matrix.cons_val_zero, Matrix.cons_val_one,
    Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, signVal_false, signVal_true]
    at hff hft htf htt
  linarith

/-- `padDummy` does not collapse degree separation: `padDummy _ xor2` fails `IsPTF 1` while
satisfying `IsPTF 2`. -/
example :
    ¬ IsPTF 1 (padDummy (by decide : 2 ≤ 4) xor2) ∧
    IsPTF 2 (padDummy (by decide : 2 ≤ 4) xor2) := by
  constructor
  · intro hptf
    obtain ⟨q, hdeg, hpos⟩ := isPTF_iff.1 hptf
    let m : ℝ := Finset.univ.inf' Finset.univ_nonempty
      fun x : Fin 4 → Bool => signVal (padDummy (by decide : 2 ≤ 4) xor2 x) * q x
    have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun x _ => hpos x
    have hunit : IsUnitMarginPTF 1 (padDummy (by decide : 2 ≤ 4) xor2) (fun x => m⁻¹ * q x) := by
      refine ⟨fun S hS => by rw [fourierCoeff_const_mul, hdeg S hS, mul_zero], fun x => ?_⟩
      have hle : m ≤ signVal (padDummy (by decide : 2 ≤ 4) xor2 x) * q x :=
        Finset.inf'_le _ (mem_univ x)
      rw [mul_left_comm, ← div_eq_inv_mul, one_le_div hm_pos]
      exact hle
    obtain ⟨q', hq', _⟩ := exists_isUnitMarginPTF_of_padDummy (by decide : 2 ≤ 4) hunit
    exact not_isPTF_one_xor2 hq'.isPTF
  · have hdeg2 : (chi ℝ ({0, 1} : Finset (Fin 2))) ∈ lowDegree ℝ (Fin 2) 2 := by
      simpa only [show #({0, 1} : Finset (Fin 2)) = 2 by decide] using
        chi_mem_lowDegree (F := ℝ) ({0, 1} : Finset (Fin 2))
    have hne : ∀ x : Fin 2 → Bool, chi ℝ ({0, 1} : Finset (Fin 2)) x ≠ 0 := fun x => by
      rw [chi_eq_prod_signVal, prod_pair (by decide : (0 : Fin 2) ≠ 1)]
      cases x 0 <;> cases x 1 <;> norm_num
    have hxor_eq : xor2 = fun x => decide (chi ℝ ({0, 1} : Finset (Fin 2)) x < 0) := by
      funext x
      rw [chi_eq_prod_signVal, prod_pair (by decide : (0 : Fin 2) ≠ 1)]
      simp only [xor2]
      cases x 0 <;> cases x 1 <;> norm_num
    have hptf2 : IsPTF 2 xor2 := by
      rw [hxor_eq]
      exact isPTF_decide_lt_zero hdeg2 hne
    exact hptf2.padDummy (by decide : 2 ≤ 4)

/-! ### Bit-basis vs sign-basis integer weights and `W = 0` failure boundary -/

private def and2BitWeights : Finset (Fin 2) → ℤ :=
  fun S => if S = {0} ∨ S = {1} then -1 else 0

private theorem isBitPTFRep_and2 : IsBitPTFRep 1 and2 and2BitWeights (-1) := by
  refine ⟨fun S hS => ?_, fun x => ?_⟩
  · have h0 : S ≠ {0} := by
      rintro rfl
      rcases hS with h | h <;> simp at h
    have h1 : S ≠ {1} := by
      rintro rfl
      rcases hS with h | h <;> simp at h
    simp only [and2BitWeights, h0, h1, or_self, ↓reduceIte]
  · have hsum : ∑ S : Finset (Fin 2), and2BitWeights S * monomial ℤ S x =
        -(bitVal ℤ (x 0)) - bitVal ℤ (x 1) := by
      have huniv : (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
      have hwE : and2BitWeights ∅ = 0 := by decide
      have hw0 : and2BitWeights {0} = -1 := by decide
      have hw1 : and2BitWeights {1} = -1 := by decide
      have hw01 : and2BitWeights {0, 1} = 0 := by decide
      rw [huniv, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
        sum_singleton, hwE, hw0, hw1, hw01, monomial_singleton, monomial_singleton]
      ring
    rw [hsum]
    simp only [and2]
    cases x 0 <;> cases x 1 <;> simp

/-- `and2` has exact bit-basis and sign-basis integer linear weight `1`: it succeeds at `W = 1`,
fails at `W = 0`, and `IsBitPTFRep.exists_isUnitMarginPTF` yields top-degree Fourier coefficients
`(-1)^1 / 2^0 * (-1) = 1`. -/
example :
    HasBitPTFWeight 1 1 and2 ∧
    HasIntLTFLinearWeight 1 and2 ∧
    ¬ HasIntLTFLinearWeight 0 and2 ∧
    ¬ HasBitPTFWeight 1 0 and2 ∧
    (∃ q : (Fin 2 → Bool) → ℝ,
      IsUnitMarginPTF 1 and2 q ∧ fourierCoeff q {0} = 1 ∧ fourierCoeff q {1} = 1) := by
  have hbit1 : HasBitPTFWeight 1 1 and2 :=
    ⟨and2BitWeights, -1, isBitPTFRep_and2, fun S => by
      dsimp only [and2BitWeights]
      split_ifs <;> norm_num⟩
  have hint1 : HasIntLTFLinearWeight 1 and2 :=
    hasIntLTFLinearWeight_iff_hasBitPTFWeight_one.2 hbit1
  have hno0 : ¬ HasIntLTFLinearWeight 0 and2 := by
    rintro ⟨q, hdeg, _, hW, hpos⟩
    have h0 : fourierCoeff q {0} = 0 := abs_nonpos_iff.1 (by simpa using hW 0)
    have h1 : fourierCoeff q {1} = 0 := abs_nonpos_iff.1 (by simpa using hW 1)
    have hconst (x : Fin 2 → Bool) : q x = fourierCoeff q ∅ := by
      rw [← sum_fourierCoeff_mul_chi q x]
      have huniv : (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
      rw [huniv, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
        sum_singleton, h0, h1, hdeg {0, 1} (by decide)]
      simp
    have hff := hpos ![false, false]
    have htt := hpos ![true, true]
    simp only [and2, hconst, Matrix.cons_val_zero, Matrix.cons_val_one,
      Bool.and_self, signVal_false, signVal_true] at hff htt
    linarith
  have hnobit0 : ¬ HasBitPTFWeight 1 0 and2 :=
    mt hasIntLTFLinearWeight_iff_hasBitPTFWeight_one.2 hno0
  obtain ⟨q, hq, htop⟩ := isBitPTFRep_and2.exists_isUnitMarginPTF le_rfl
  refine ⟨hbit1, hint1, hno0, hnobit0, ⟨q, hq, ?_, ?_⟩⟩
  · have h := htop {0} (by decide)
    have hw0 : and2BitWeights {0} = -1 := by decide
    rw [hw0] at h
    norm_num at h
    exact h
  · have h := htop {1} (by decide)
    have hw1 : and2BitWeights {1} = -1 := by decide
    rw [hw1] at h
    norm_num at h
    exact h

/-! ### Concrete `upperShiftMatrix` and `bidiagInv` checks -/

/-- Concrete `3 × 3` upper-shift action (including the zero boundary at the last coordinate) and
two-sided `bidiagInv` inverse identities for `ρ = 2 : ℤ`. -/
example :
    (upperShiftMatrix ℤ 3).mulVec ![10, 20, 30] = ![20, 30, 0] ∧
    bidiagInv ℤ 3 2 0 2 = 4 ∧
    bidiagInv ℤ 3 2 2 0 = 0 ∧
    (1 + (2 : ℤ) • upperShiftMatrix ℤ 3) * bidiagInv ℤ 3 2 = 1 ∧
    bidiagInv ℤ 3 2 * (1 + (2 : ℤ) • upperShiftMatrix ℤ 3) = 1 := by
  refine ⟨?_, by decide, by decide,
    one_add_smul_upperShiftMatrix_mul_bidiagInv 3 2,
    bidiagInv_mul_one_add_smul_upperShiftMatrix 3 2⟩
  funext i
  rw [upperShiftMatrix_mulVec]
  fin_cases i <;> decide

end CslibFrontierTests.Foundations.BooleanAnalysis.PTFIntegerWeight.Basic
