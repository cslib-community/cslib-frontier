/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.PCP.KPlayerXOR.Basic
import CslibFrontier.Probability.PMF.ToReal

/-!
# Client Witnesses for `KPlayerXOR.Basic`

Concrete witnesses exercising `KPlayerXORGame`, `GeneralizedXORGame`, `value_lt_one_iff`,
`toGeneralized`, `powWinProb_eq_sum_tensorBias`, `norm_tensorBias_le_of_support`, and the
`TwoProverGame.xorGame` bridge on both binary CHSH (`p = 2, k = 2`) and a composite-modulus
generalized 3-player game (`p = 4, k = 3`).
-/

public section

namespace CslibFrontierTests.Computability.PCP.KPlayerXOR.Basic

open Cslib.PCP

/-- Uniform distribution on `Bool`. -/
noncomputable def uniformBool : PMF Bool :=
  PMF.ofFintype (fun _ => (2⁻¹ : ENNReal)) (by simp [ENNReal.mul_inv_cancel])

/-- Uniform question distribution on `Bool × Bool`. -/
noncomputable def chshDist : PMF (Bool × Bool) :=
  uniformBool.bind fun a => uniformBool.map fun b => (a, b)

/-- Direct binary CHSH `KPlayerXORGame 2 2` over uniform `Fin 2 → Bool` questions. -/
noncomputable def chshGame : KPlayerXORGame 2 2 (fun _ => Bool) where
  questions := chshDist.map fun p => ![p.1, p.2]
  target q := if q 0 && q 1 then 1 else 0

/-- CHSH has value strictly less than `1` (unsatisfiable binary XOR system) and agrees with
`toGeneralized` on both single-shot and `n`-fold parallel repetition values. -/
theorem chshGame_value_lt_one (n : ℕ) :
    chshGame.value < 1 ∧
      chshGame.toGeneralized.value = chshGame.value ∧
      chshGame.toGeneralized.powValue n = chshGame.powValue n := by
  refine ⟨?_, chshGame.value_toGeneralized, chshGame.powValue_toGeneralized n⟩
  rw [KPlayerXORGame.value_lt_one_iff]
  intro f
  by_contra hall
  push Not at hall
  have hmem_bool : ∀ b : Bool, b ∈ uniformBool.support := fun b => by
    simp [uniformBool]
  have hmem : ∀ a b : Bool, ![a, b] ∈ chshGame.questions.support := fun a b => by
    rw [chshGame, PMF.support_map]
    refine ⟨(a, b), ?_, rfl⟩
    rw [chshDist, PMF.mem_support_bind_iff]
    exact ⟨a, hmem_bool a, by rw [PMF.support_map]; exact ⟨b, hmem_bool b, rfl⟩⟩
  have h00 := hall ![false, false] (hmem false false)
  have h01 := hall ![false, true] (hmem false true)
  have h10 := hall ![true, false] (hmem true false)
  have h11 := hall ![true, true] (hmem true true)
  simp only [Fin.sum_univ_two, chshGame, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true,
    ↓reduceIte] at h00 h01 h10 h11
  have hsum : (f 0 false + f 1 false) + (f 0 false + f 1 true) +
      (f 0 true + f 1 false) + (f 0 true + f 1 true) = 0 := by
    have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
    calc (f 0 false + f 1 false) + (f 0 false + f 1 true) +
          (f 0 true + f 1 false) + (f 0 true + f 1 true)
        = (f 0 false + f 0 false) + (f 0 true + f 0 true) +
          (f 1 false + f 1 false) + (f 1 true + f 1 true) := by ring
      _ = 0 := by simp only [h2]
  rw [h00, h01, h10, h11] at hsum
  revert hsum
  decide

/-- The `ofTwoProverXORGame` bridge agrees with `TwoProverGame.xorGame` for single-shot and
`n`-fold parallel repetition values. -/
theorem ofTwoProverXORGame_chsh_bridge (n : ℕ) :
    (KPlayerXORGame.ofTwoProverXORGame chshDist (fun x y => x && y)).value =
        (TwoProverGame.xorGame chshDist (fun x y => x && y)).value ∧
      (KPlayerXORGame.ofTwoProverXORGame chshDist (fun x y => x && y)).powValue n =
        ((TwoProverGame.xorGame chshDist (fun x y => x && y)).pow n).value :=
  ⟨KPlayerXORGame.value_ofTwoProverXORGame chshDist _,
    KPlayerXORGame.powValue_ofTwoProverXORGame chshDist _ n⟩

/-- A generalized 3-player XOR game over composite modulus `ZMod 4` (`[NeZero 4]`, non-prime)
whose single question tuple occurs with two distinct targets `0` and `1`. -/
noncomputable def conflictingMod4Game : GeneralizedXORGame 4 (Fin 3) (fun _ => Unit) where
  dist := uniformBool.map fun b => (fun _ => (), if b then (1 : ZMod 4) else 0)

/-- The composite-modulus game `conflictingMod4Game` has value in `[0, 1)` and satisfies the
Fourier expansion `powWinProb_eq_sum_tensorBias`. -/
theorem conflictingMod4Game_witness :
    0 ≤ conflictingMod4Game.value ∧ conflictingMod4Game.value < 1 ∧
      ∀ (f : ∀ _ : Fin 3, (Fin 2 → Unit) → (Fin 2 → ZMod 4)),
        (conflictingMod4Game.powWinProb 2 f : ℂ) =
          (((4 : ℂ) ^ 2)⁻¹) * ∑ a : Fin 2 → ZMod 4,
            conflictingMod4Game.tensorBias a
              (fun i x => ∏ r : Fin 2, ZMod.stdAddChar (a r * f i x r)) := by
  refine ⟨conflictingMod4Game.value_nonneg, ?_,
    fun f => conflictingMod4Game.powWinProb_eq_sum_tensorBias 2 f⟩
  rw [GeneralizedXORGame.value_lt_one_iff]
  intro f
  have hmem_bool : ∀ b : Bool, b ∈ uniformBool.support := fun b => by
    simp [uniformBool]
  have hmem0 : ((fun _ : Fin 3 => ()), (0 : ZMod 4)) ∈ conflictingMod4Game.dist.support := by
    rw [conflictingMod4Game, PMF.support_map]
    exact ⟨false, hmem_bool false, by simp⟩
  have hmem1 : ((fun _ : Fin 3 => ()), (1 : ZMod 4)) ∈ conflictingMod4Game.dist.support := by
    rw [conflictingMod4Game, PMF.support_map]
    exact ⟨true, hmem_bool true, by simp⟩
  by_cases h0 : ∑ i : Fin 3, f i () = 0
  · refine ⟨((fun _ => ()), 1), hmem1, ?_⟩
    rw [h0]
    decide
  · exact ⟨((fun _ => ()), 0), hmem0, h0⟩

/-- `norm_tensorBias_le_of_support` restricts a 2-coordinate character `a` over `ZMod 4`
to its nonzero support. -/
theorem conflictingMod4Game_support_bound (a : Fin 2 → ZMod 4) :
    ‖conflictingMod4Game.tensorBias a (fun _ _ => 1)‖ ≤ 1 := by
  refine conflictingMod4Game.norm_tensorBias_le_of_support a
    (fun _ _ => 1) (fun _ _ => by simp) fun G hG => ?_
  let S := {r : Fin 2 // a r ≠ 0}
  unfold GeneralizedXORGame.tensorBias
  calc ‖∑ q : S → (∀ _ : Fin 3, Unit) × ZMod 4,
          ((∏ r : S, (conflictingMod4Game.dist (q r)).toReal : ℝ) : ℂ) *
            (∏ r : S, ZMod.stdAddChar (-(a r.val * (q r).snd))) *
            (∏ i : Fin 3, G i fun r => (q r).fst i)‖
      ≤ ∑ q : S → (∀ _ : Fin 3, Unit) × ZMod 4,
          ‖((∏ r : S, (conflictingMod4Game.dist (q r)).toReal : ℝ) : ℂ) *
            (∏ r : S, ZMod.stdAddChar (-(a r.val * (q r).snd))) *
            (∏ i : Fin 3, G i fun r => (q r).fst i)‖ := norm_sum_le _ _
    _ ≤ ∑ q : S → (∀ _ : Fin 3, Unit) × ZMod 4,
          ∏ r : S, (conflictingMod4Game.dist (q r)).toReal := by
        refine Finset.sum_le_sum fun q _ => ?_
        have hw : 0 ≤ ∏ r : S, (conflictingMod4Game.dist (q r)).toReal :=
          Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
        have hchar : ‖∏ r : S, ZMod.stdAddChar (-(a r.val * (q r).snd))‖ = 1 := by
          rw [norm_prod]
          refine Finset.prod_eq_one fun r _ => ?_
          rw [ZMod.stdAddChar_apply, Circle.norm_coe]
        have hGprod : ‖∏ i : Fin 3, G i fun r => (q r).fst i‖ ≤ 1 := by
          rw [norm_prod, Fin.prod_univ_three]
          have h0 := hG 0 (fun r => (q r).fst 0)
          have h1 := hG 1 (fun r => (q r).fst 1)
          have h2 := hG 2 (fun r => (q r).fst 2)
          have hn0 : 0 ≤ ‖G 0 fun r => (q r).fst 0‖ := norm_nonneg _
          have hn1 : 0 ≤ ‖G 1 fun r => (q r).fst 1‖ := norm_nonneg _
          have hn2 : 0 ≤ ‖G 2 fun r => (q r).fst 2‖ := norm_nonneg _
          have h01 : ‖G 0 fun r => (q r).fst 0‖ * ‖G 1 fun r => (q r).fst 1‖ ≤ 1 := by nlinarith
          nlinarith
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw, hchar, mul_one]
        exact mul_le_of_le_one_right hw hGprod
    _ = 1 := by
        rw [← Fintype.prod_sum
          (fun (_ : S) (x : (∀ _ : Fin 3, Unit) × ZMod 4) => (conflictingMod4Game.dist x).toReal)]
        exact Finset.prod_eq_one fun _ _ => Cslib.Probability.PMF.sum_toReal _

end CslibFrontierTests.Computability.PCP.KPlayerXOR.Basic
