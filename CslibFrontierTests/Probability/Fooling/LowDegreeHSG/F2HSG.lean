/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.Fooling.LowDegreeHSG.F2HSG
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Probability.Fooling.LowDegreeHSG.F2HSG`

Concrete checks on `f2HSGNumDirs`, `f2HSGSmallBiasExp`, `f2HSGSeedLen`, `iterState`,
`linearCombGen`, `card_filter_lowDegree_ne_zero_ge`, `exists_lowDegree_density_le`,
`prob_pos_iterState_le`, `linearCombGen_density_ge`, `exists_f2_lowDegree_hsg`, and
`exists_f2_lowDegree_hitting_point`.
-/

namespace CslibFrontierTests.Probability.Fooling.LowDegreeHSG.F2HSG

open Finset Cslib Cslib.BitString Cslib.Probability

example : f2HSGNumDirs 2 1 = 11 := rfl

example : f2HSGSmallBiasExp 4 = 4 := by decide

example : f2HSGSeedLen 4 2 1 = 99 := by decide

example : iterState (fun (n : ℕ) (b : Bool) => if b then n - 1 else n) 2 ![true, false, true] =
    0 := rfl

example :
    linearCombGen (fun b : BitString 2 => b)
        (![![true, false], ![true, true]], ![true, true]) = ![false, true] := by
  ext i
  fin_cases i <;> decide

example :
    2 ^ 2 ≤ 2 ^ 1 * #{x : BitString 2 | bitVal (ZMod 2) (x 0) ≠ 0} := by
  refine card_filter_lowDegree_ne_zero_ge (bitVal_mem_lowDegree (R := ZMod 2) (0 : Fin 2)) ?_
  intro h0
  have h := congrFun h0 ![true, false]
  simp only [Pi.zero_apply, Matrix.cons_val_zero, bitVal] at h
  exact one_ne_zero h

/-- Exact tightness witness pairing `exists_lowDegree_density_le` with
`card_filter_lowDegree_ne_zero_ge`: under the uniform distribution on `BitString 2`, there exists
a nonzero degree-`≤ 1` polynomial whose acceptance density is equal to `1 / 2` (both `≤ 1/2` and
`≥ 1/2`). -/
example :
    ∃ P : BitString 2 → ZMod 2, P ∈ lowDegree (ZMod 2) (Fin 2) 1 ∧ P ≠ 0 ∧
      ∑ x : BitString 2, ((PMF.uniformOfFintype (BitString 2)) x).toReal *
          (if P x = 1 then (1 : ℝ) else 0) = 1 / 2 := by
  classical
  obtain ⟨P, hP, hP0, hle⟩ := exists_lowDegree_density_le (n := 2) (d := 1) (by decide)
    (PMF.uniformOfFintype (BitString 2))
  refine ⟨P, hP, hP0, le_antisymm (by simpa using hle) ?_⟩
  have hcard := card_filter_lowDegree_ne_zero_ge hP hP0
  have hcard_eq : #{x : BitString 2 | P x = 1} = #{x : BitString 2 | P x ≠ 0} := by
    refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
    have hlt := ZMod.val_lt (P x)
    constructor
    · intro h; rw [h]; decide
    · intro h
      have hne : (P x).val ≠ 0 := fun hv => h ((ZMod.val_eq_zero _).1 hv)
      have hv1 : (P x).val = 1 := by omega
      rw [← ZMod.natCast_zmod_val (P x), hv1]; rfl
  have hsum : ∑ x : BitString 2, ((PMF.uniformOfFintype (BitString 2)) x).toReal *
        (if P x = 1 then (1 : ℝ) else 0) = (#{x : BitString 2 | P x = 1} : ℝ) / 4 := by
    have hunif (x : BitString 2) : ((PMF.uniformOfFintype (BitString 2)) x).toReal = 1 / 4 := by
      simp [PMF.uniformOfFintype_apply]
    simp_rw [hunif, ← Finset.mul_sum, Finset.sum_boole, div_eq_inv_mul]
    norm_num
  rw [hsum, hcard_eq]
  have hcardR : (4 : ℝ) ≤ 2 * (#{x : BitString 2 | P x ≠ 0} : ℝ) := by exact_mod_cast hcard
  linarith

example :
    (#{ω : Fin 2 → Bool | 0 < iterState (fun (n : ℕ) (b : Bool) => if b then n - 1 else n) 1 ω} :
      ℝ) / (Fintype.card Bool : ℝ) ^ 2 ≤ (1 - (1 / 2 : ℝ) * (1 - 1 / 2)) ^ 2 * (2 : ℝ) ^ 1 := by
  have h := prob_pos_iterState_le (S := ℕ) (Ω := Bool) (fun n => n)
    (fun n b => if b then n - 1 else n) (p := 1 / 2) (C := 2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun n b => by cases b <;> simp)
    (fun n hn => by
      have hfilt : (univ.filter fun b : Bool => (if b then n - 1 else n) < n) = {true} := by
        ext b; cases b <;> simp [hn]
      rw [hfilt, card_singleton, Fintype.card_bool]
      norm_num)
    2 1
  exact h

example :
    (1 - (1 - ((1 - (0 : ℝ)) / 2) * (1 - 1 / 2)) ^ 2 * (2 : ℝ) ^ 1) * (1 / 2 : ℝ) ^ 1 ≤
      (#{p : (Fin 2 → BitString 2) × BitString 2 |
        bitVal (ZMod 2) (linearCombGen (id : BitString 2 → BitString 2) p 0) = 1} : ℝ) /
        ((Fintype.card (BitString 2) : ℝ) ^ 2 * 2 ^ 2) := by
  have hg : IsSmallBias 0 ((PMF.uniformOfFintype (BitString 2)).map id) := by
    intro S hS
    rw [PMF.map_id, bias_uniformOfFintype, ite_eq_right hS.ne_empty, abs_zero]
  have hne : (fun x : BitString 2 => bitVal (ZMod 2) (x 0)) ≠ 0 := by
    intro h0
    have h := congrFun h0 ![true, false]
    simp only [Pi.zero_apply, Matrix.cons_val_zero, bitVal] at h
    exact one_ne_zero h
  exact linearCombGen_density_ge (id : BitString 2 → BitString 2) (ε := 0) (C := 2) (k := 2)
    (P := fun x => bitVal (ZMod 2) (x 0)) le_rfl zero_le_one (by norm_num) hg
    (bitVal_mem_lowDegree 0) hne

/-- Concrete compressing HSG witness at `n = 256, d = 1, t = 1`: `f2HSGSeedLen 256 1 1 = 147 < 256`,
and `exists_f2_lowDegree_hsg` yields a generator `BitString 147 → BitString 256` achieving density
`≥ 1 / 4` (and hence hitting a concrete point) on the explicit polynomial `x ↦ x 0`. -/
example :
    f2HSGSeedLen 256 1 1 = 147 ∧ f2HSGSeedLen 256 1 1 < 256 ∧
      ∃ G : BitString (f2HSGSeedLen 256 1 1) → BitString 256,
        (1 / 4 : ℝ) ≤
          (#{s : BitString (f2HSGSeedLen 256 1 1) | bitVal (ZMod 2) (G s 0) = 1} : ℝ) /
            2 ^ f2HSGSeedLen 256 1 1 ∧
        ∃ s : BitString (f2HSGSeedLen 256 1 1), bitVal (ZMod 2) (G s 0) = 1 := by
  have hseed : f2HSGSeedLen 256 1 1 = 147 := by decide
  refine ⟨hseed, by omega, ?_⟩
  obtain ⟨G, hG⟩ := exists_f2_lowDegree_hsg 256 1 1
  have hne : (fun x : BitString 256 => bitVal (ZMod 2) (x 0)) ≠ 0 := by
    intro h0
    have h := congrFun h0 (fun _ => true)
    simp only [Pi.zero_apply, bitVal] at h
    exact one_ne_zero h
  have hdens := hG (fun x => bitVal (ZMod 2) (x 0)) (bitVal_mem_lowDegree 0) hne
  have hhit := exists_f2_lowDegree_hitting_point (n := 256) (d := 1) (t := 1)
    (P := fun x => bitVal (ZMod 2) (x 0)) le_rfl hdens
  exact ⟨G, (show (1 / 4 : ℝ) = (1 - (1 / 2 : ℝ) ^ 1) * (1 / 2 : ℝ) ^ 1 by norm_num).trans_le hdens,
    hhit⟩

end CslibFrontierTests.Probability.Fooling.LowDegreeHSG.F2HSG
