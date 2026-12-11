/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Foundations.Data.Code.RothRuckenstein
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.ComputeDegree

/-!
# Tests: Roth–Ruckenstein root-finding and concatenated Sudan–Hadamard list decoding

Exercises `CslibFrontier.Foundations.Data.Code.RothRuckenstein` via ordinary `module` imports
(without `import all`) on concrete, non-vacuous instances:

1. **Characteristic-2 inseparable root multiplicity:** `Q = (Y - C (1 + X)) ^ 2` over `ZMod 2`
   verifies `natDegree_evalZeroPoly_stripX_shiftY_le`, inclusion of `[1, 1]`, exclusion of `[0, 1]`,
   and the `≤ 2` root-list bound.
2. **Multi-root recovery over `ZMod 5`:** `(Y - C (1 + 2 * X)) * (Y - C (3 + 4 * X))` recovers both
   `[1, 2]` and `[3, 4]`, excludes `[0, 0]`, and bounds frontier and root lengths by `2`.
3. **`k = 0` boundary:** verifies `[] ∈ rrRoots _ Y 0` and `(rrRoots _ 1 0).length = 0`.
4. **Sudan box interpolation + Roth–Ruckenstein with 1 error over `ZMod 5`:** exercises the sharp
   `A_X + d * (B_Y - 1)` root-containment threshold (`A_X = 3`, `B_Y = 2`, `d = 1`, 4 agreeing
   points out of 5) and recovers `[1, 2]` from `rrRoots`.
5. **Exact integer Parseval and Hadamard inner list bound on `BitString 2`:** checks the concrete
   2-bit bent function `β ↦ β 0 && β 1`.
6. **Non-vacuity of `mem_rsHadamardSudanRoots`:** instantiates the concatenated Reed–Solomon ∘
   Hadamard theorem on `GaloisField 2 8` (`w = 8`, `k_rs = 1`, `M = 2`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Data.Code.RothRuckenstein

open Cslib Cslib.BitString Cslib.Code.RothRuckenstein Finset Polynomial
open scoped Polynomial.Bivariate

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def enumZ2 : List (ZMod 2) := [0, 1]

private theorem enumZ2_nodup : enumZ2.Nodup := by decide

private theorem enumZ2_full : ∀ x : ZMod 2, x ∈ enumZ2 := by decide

private def enumZ5 : List (ZMod 5) := [0, 1, 2, 3, 4]

private theorem enumZ5_nodup : enumZ5.Nodup := by decide

private theorem enumZ5_full : ∀ x : ZMod 5, x ∈ enumZ5 := by decide

/-! ### 1. Characteristic-2 inseparable root multiplicity -/

example :
    let P : (ZMod 2)[X] := C 1 + X
    let Q : (ZMod 2)[X][Y] := (Y - C P) ^ 2
    ([1, 1] : List (ZMod 2)) ∈ rrRoots enumZ2 Q 2 ∧
    ([0, 1] : List (ZMod 2)) ∉ rrRoots enumZ2 Q 2 ∧
    (rrRoots enumZ2 Q 2).length ≤ 2 ∧
    (evalZeroPoly (stripX (shiftY Q 1))).natDegree ≤ (evalZeroPoly Q).rootMultiplicity 1 := by
  intro P Q
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hev := congrArg (fun R : (ZMod 2)[X][Y] => R.eval (P + 1)) h0
    simp [Q] at hev
  have hQ_deg : Q.natDegree ≤ 2 := by
    have hlin : (Y - C P : (ZMod 2)[X][Y]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    exact Polynomial.natDegree_pow_le.trans (by omega)
  have hq0_ne : evalZeroPoly Q ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (0 : ZMod 2)) h0
    rw [eval_evalZeroPoly, Polynomial.eval_zero] at hev
    simp [Q, P, Polynomial.evalEval] at hev
  have hpoly11 : polyOfCoeffs ([1, 1] : List (ZMod 2)) = P := by
    simp [P]
  have hpoly01 : polyOfCoeffs ([0, 1] : List (ZMod 2)) = X := by
    simp
  refine ⟨?_, ?_, ?_, (natDegree_evalZeroPoly_stripX_shiftY_le hq0_ne (β := 1)).2.2⟩
  · rw [mem_rrRoots_iff enumZ2_full hQ_ne]
    exact ⟨rfl, by simp [Q, hpoly11]⟩
  · rw [mem_rrRoots_iff enumZ2_full hQ_ne]
    rintro ⟨_, hev⟩
    rw [hpoly01] at hev
    have h0 := congrArg (Polynomial.eval (0 : ZMod 2)) hev
    simp [Q, P] at h0
  · exact (length_rrRoots_le enumZ2_nodup Q 2).trans hQ_deg

/-! ### 2. Multi-root recovery over `ZMod 5` -/

example :
    let P₁ : (ZMod 5)[X] := C 1 + C 2 * X
    let P₂ : (ZMod 5)[X] := C 3 + C 4 * X
    let Q : (ZMod 5)[X][Y] := (Y - C P₁) * (Y - C P₂)
    ([1, 2] : List (ZMod 5)) ∈ rrRoots enumZ5 Q 2 ∧
    ([3, 4] : List (ZMod 5)) ∈ rrRoots enumZ5 Q 2 ∧
    ([0, 0] : List (ZMod 5)) ∉ rrRoots enumZ5 Q 2 ∧
    (rrLevels enumZ5 Q 1).length ≤ 2 ∧
    (rrRoots enumZ5 Q 2).length ≤ 2 := by
  intro P₁ P₂ Q
  have hQ00 : (Q.eval 0).eval 0 ≠ 0 := by
    have hval : (Q.eval 0).eval 0 = (3 : ZMod 5) := by simp [Q, P₁, P₂]
    rw [hval]
    decide
  have hQ_ne : Q ≠ 0 := fun h0 => hQ00 (by simp [h0])
  have hQ_deg : Q.natDegree ≤ 2 := by
    have h1 : (Y - C P₁ : (ZMod 5)[X][Y]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have h2 : (Y - C P₂ : (ZMod 5)[X][Y]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    exact Polynomial.natDegree_mul_le.trans (by omega)
  have hpoly12 : polyOfCoeffs ([1, 2] : List (ZMod 5)) = P₁ := by
    simp only [polyOfCoeffs_cons, polyOfCoeffs_nil, mul_zero, add_zero, P₁]
    ring
  have hpoly34 : polyOfCoeffs ([3, 4] : List (ZMod 5)) = P₂ := by
    simp only [polyOfCoeffs_cons, polyOfCoeffs_nil, mul_zero, add_zero, P₂]
    ring
  refine ⟨?_, ?_, ?_,
    (length_rrLevels_le enumZ5_nodup Q (le_refl 1)).trans hQ_deg,
    (length_rrRoots_le enumZ5_nodup Q 2).trans hQ_deg⟩
  · rw [mem_rrRoots_iff enumZ5_full hQ_ne]
    exact ⟨rfl, by simp [Q, hpoly12]⟩
  · rw [mem_rrRoots_iff enumZ5_full hQ_ne]
    exact ⟨rfl, by simp [Q, hpoly34]⟩
  · rw [mem_rrRoots_iff enumZ5_full hQ_ne]
    rintro ⟨_, hev⟩
    have h00 : polyOfCoeffs ([0, 0] : List (ZMod 5)) = 0 := by simp
    rw [h00] at hev
    exact hQ00 (by rw [hev, Polynomial.eval_zero])

/-! ### 3. `k = 0` boundary -/

example :
    ([] : List (ZMod 2)) ∈ rrRoots enumZ2 (Y : (ZMod 2)[X][Y]) 0 ∧
    (rrRoots enumZ2 (1 : (ZMod 2)[X][Y]) 0).length = 0 := by
  constructor
  · rw [mem_rrRoots_iff enumZ2_full Polynomial.X_ne_zero]
    exact ⟨rfl, by simp⟩
  · have hle := length_rrRoots_le enumZ2_nodup (1 : (ZMod 2)[X][Y]) 0
    simp only [Polynomial.natDegree_one] at hle
    exact Nat.eq_zero_of_le_zero hle

/-! ### 4. Rectangular Sudan box interpolation + Roth–Ruckenstein with 1 error over `ZMod 5` -/

example :
    let pts : List (ZMod 5 × ZMod 5) := [(0, 0), (1, 3), (2, 0), (3, 2), (4, 4)]
    let Q := sudanBoxInterpolant pts 3 2
    Q ≠ 0 ∧
    Q.natDegree < 2 ∧
    ([1, 2] : List (ZMod 5)) ∈ rrRoots enumZ5 Q 2 ∧
    (rrRoots enumZ5 Q 2).length < 2 := by
  intro pts Q
  have hQ_ne : Q ≠ 0 := sudanBoxInterpolant_ne_zero (by decide : pts.length < 3 * 2)
  have hQ_deg : Q.natDegree < 2 := natDegree_sudanBoxInterpolant_lt (by decide : 0 < 2)
  let P : (ZMod 5)[X] := C 1 + C 2 * X
  have hP_deg : P.natDegree ≤ 1 := by
    dsimp only [P]
    compute_degree!
  let good : Finset (ZMod 5) := {1, 2, 3, 4}
  have hgood : ∀ α ∈ good, (α, P.eval α) ∈ pts := by
    intro α hα
    simp only [good, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl | rfl <;>
      (simp only [pts, P, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, List.mem_cons, List.not_mem_nil, or_false]; decide)
  have hcard : 3 + 1 * (2 - 1) ≤ #good := by decide
  have hQ_eval : Q.eval P = 0 := sudanBoxInterpolant_eval_eq_zero hP_deg hgood hcard
  have hpoly12 : polyOfCoeffs ([1, 2] : List (ZMod 5)) = P := by
    simp only [polyOfCoeffs_cons, polyOfCoeffs_nil, mul_zero, add_zero, P]
    ring
  refine ⟨hQ_ne, hQ_deg, ?_, (length_rrRoots_le enumZ5_nodup Q 2).trans_lt hQ_deg⟩
  rw [mem_rrRoots_iff enumZ5_full hQ_ne]
  exact ⟨rfl, by rw [hpoly12]; exact hQ_eval⟩

/-! ### 5. Exact integer Parseval and Hadamard inner list bound on `BitString 2` -/

example :
    let f : BitString 2 → Bool := fun β => β 0 && β 1
    hadamardAgreeCount f 0 = 3 ∧
    (∑ v : BitString 2, (2 * (hadamardAgreeCount f v : ℤ) - (2 ^ 2 : ℤ)) ^ 2 = 16) ∧
    #(Finset.univ.filter fun v : BitString 2 =>
      (2 + 1) * 2 ^ 2 ≤ 2 * 2 * hadamardAgreeCount f v) ≤ 4 := by
  intro f
  refine ⟨by decide, ?_, card_hadamardInnerList_le (M := 2) f⟩
  simpa using sum_sq_hadamardCorr_eq f

/-! ### 6. Non-vacuity of `mem_rsHadamardSudanRoots` on `GaloisField 2 8` -/

example :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (eBits : F ≃ BitString 8) (enumF : List F) (g : F → BitString 8 → Bool),
      let pts := rsHadamardInnerPoints eBits enumF 2 g
      let Q := sudanBoxInterpolant pts (2 ^ 8 / 4) (4 * 2 ^ 3)
      pts.length < (2 ^ 8 / 4) * (4 * 2 ^ 3) ∧
      Q ≠ 0 ∧
      Q.eval (0 : F[X]) = 0 ∧
      ([0] : List F) ∈ rrRoots enumF Q 1 ∧
      (rrRoots enumF Q 1).length < 4 * 2 ^ 3 := by
  classical
  let _ : Fintype (GaloisField 2 8) := Fintype.ofFinite _
  have hcardF : Fintype.card (GaloisField 2 8) = 2 ^ 8 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 8 (by decide)]
  have hcard : Fintype.card (GaloisField 2 8) = Fintype.card (BitString 8) := by
    rw [hcardF, BitString.card]
  let eBits : GaloisField 2 8 ≃ BitString 8 := Fintype.equivOfCardEq hcard
  let enumF : List (GaloisField 2 8) := Finset.univ.toList
  have hnodup : enumF.Nodup := Finset.nodup_toList _
  have hfull : ∀ β : GaloisField 2 8, β ∈ enumF := fun β =>
    Finset.mem_toList.mpr (Finset.mem_univ β)
  let g : GaloisField 2 8 → BitString 8 → Bool :=
    fun _ β => BitString.hadamardCode (eBits 0) β
  have hagree : (2 + 2) * (2 ^ 8) ^ 2 ≤
      2 * 2 * ∑ α : GaloisField 2 8,
        hadamardAgreeCount (g α) (eBits ((0 : (GaloisField 2 8)[X]).eval α)) := by
    have hcnt : ∀ α : GaloisField 2 8,
        hadamardAgreeCount (g α) (eBits ((0 : (GaloisField 2 8)[X]).eval α)) = 2 ^ 8 := fun α => by
      simp [hadamardAgreeCount, g, Fintype.card_bool, Fintype.card_fin]
    simp only [hcnt, Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardF]
    omega
  have hres := mem_rsHadamardSudanRoots eBits hnodup hfull (k_rs := 1) (M := 2)
    (by decide : 16 * max 1 (1 - 1) * 2 ^ 4 ≤ 2 ^ 8) g
    (P := (0 : (GaloisField 2 8)[X])) (by simp) hagree
  refine ⟨GaloisField 2 8, inferInstance, inferInstance, inferInstance, eBits, enumF, g, ?_⟩
  simpa using hres

end CslibFrontierTests.Foundations.Data.Code.RothRuckenstein
