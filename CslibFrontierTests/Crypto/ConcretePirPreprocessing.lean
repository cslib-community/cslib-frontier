/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Concrete
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete tests for preprocessing PIR statistical bounds and Piano seed transfers

Exercises `CslibFrontier/Crypto/Protocols/PIR/Preprocessing/Concrete.lean` with non-vacuous finite
witnesses:
* finite `pianoWithTables` table-distribution transfer at distance `1/4`
  (`indistinguishableWithin_pianoWithTables_of_closeTo`) together with a
  `Game.IndistinguishableWithin.not_of_lt` sharpness refutation showing `1/4` cannot be lowered to
  `1/5`;
* a non-zero `1/4` `privacyAdvantage_pianoWithTables_eq` witness at `k = 1` (exercising
  `privacyAdvantage_ofSeed_eq`, `adaptiveServerToSeedDistinguisher`, and `Scheme.ofSeed`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcretePirPreprocessing

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.PIR.Preprocessing Cslib.Probability
open scoped NNReal ENNReal

/-- Biased `Bool` sampler returning `true` with probability `1/4` and `false` with `3/4`. -/
private noncomputable def quarterTrueBool : ProbComp Bool := do
  let x ← ProbComp.uniform (Fin 4)
  pure (decide (x.val = 0))

private theorem eval_quarterTrueBool (b : Bool) :
    ProbComp.eval quarterTrueBool b =
      if b then ((1 / 4 : ℝ≥0) : ℝ≥0∞) else ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
  simp only [quarterTrueBool, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_fin,
    Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [show (3 : Fin 4).val = 3 from rfl]
  cases b <;> simp only [decide_true, decide_false, Nat.reduceEqDiff, Bool.true_eq_false,
    Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, Nat.cast_ofNat]
  · rw [show ((4 : ℝ≥0∞)⁻¹) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) by norm_num, ← ENNReal.coe_add,
      ← ENNReal.coe_add, ENNReal.coe_inj]
    norm_num
  · rw [show ((4 : ℝ≥0∞)⁻¹) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) by norm_num]

private theorem closeTo_quarterTrueBool :
    CloseTo (ProbComp.eval quarterTrueBool) (PMF.uniformOfFintype Bool) ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  rw [closeTo_iff_tsum_tsub_le, tsum_fintype, Fintype.sum_bool,
    eval_quarterTrueBool true, eval_quarterTrueBool false]
  simp only [↓reduceIte, Bool.false_eq_true]
  have hu : ∀ b : Bool, PMF.uniformOfFintype Bool b = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    intro b
    simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
    rw [show ((2 : ℝ≥0∞)⁻¹) = (((1 / 2 : ℝ≥0) : ℝ≥0∞)) by norm_num]
  have hle : (1 / 4 : ℝ≥0) ≤ 1 / 2 := by
    rw [← NNReal.coe_le_coe]
    norm_num
  rw [hu true, hu false, ← ENNReal.coe_sub, ← ENNReal.coe_sub, ← ENNReal.coe_add,
    ENNReal.coe_le_coe, tsub_eq_zero_of_le hle, zero_add, tsub_le_iff_right]
  norm_num

private theorem advantage_quarterTrueBool_uniform :
    Game.advantage (ProbComp.eval quarterTrueBool) (PMF.uniformOfFintype Bool) = 1 / 4 := by
  rw [← NNReal.coe_inj, Game.coe_advantage, Game.succProbability, Game.succProbability,
    eval_quarterTrueBool true]
  simp only [↓reduceIte, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    ENNReal.toNNReal_coe]
  rw [show (2 : ℝ≥0∞)⁻¹ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by norm_num, ENNReal.toNNReal_coe]
  push_cast
  norm_num

/-- Biased `PianoTable` sampler (`1/4` away from `uniformPianoTable 1 1 (Fin 1) (Fin 2)` on
`replOffsets`). -/
private noncomputable def biasedPianoTable : ProbComp (PianoTable 1 1 (Fin 1) (Fin 2)) := do
  let primarySets ← ProbComp.uniform (Fin 1 → Fin 1 → Fin 2)
  let b ← quarterTrueBool
  let backupSets ← ProbComp.uniform (Fin 1 → Fin 1 → Fin 1 → Fin 2)
  pure ⟨primarySets, fun _ _ => if b then (0 : Fin 2) else 1, backupSets⟩

private noncomputable def pianoReplEquiv : (Fin 1 → Fin 1 → Fin 2) ≃ Bool where
  toFun f := f 0 0 == 0
  invFun b _ _ := if b then (0 : Fin 2) else 1
  left_inv f := funext fun i => funext fun j => by
    fin_cases i
    fin_cases j
    by_cases h0 : f 0 0 = 0
    · simp [h0]
    · have h1 : f 0 0 = 1 := Fin.ext (by
        have hlt := (f 0 0).isLt
        have hne := Fin.val_ne_of_ne h0
        omega)
      simp [h1]
  right_inv b := by cases b <;> decide

private theorem closeTo_biasedPianoTable :
    CloseTo (ProbComp.eval biasedPianoTable)
      (ProbComp.eval (uniformPianoTable 1 1 (Fin 1) (Fin 2))) ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  have hunif :
      ProbComp.eval (uniformPianoTable 1 1 (Fin 1) (Fin 2)) =
        (ProbComp.eval (ProbComp.uniform (Fin 1 → Fin 1 → Fin 2))).bind fun primarySets =>
          (PMF.uniformOfFintype Bool).bind fun b =>
            ProbComp.eval (do
              let backupSets ← ProbComp.uniform (Fin 1 → Fin 1 → Fin 1 → Fin 2)
              pure ⟨primarySets, fun _ _ => if b then (0 : Fin 2) else 1, backupSets⟩) := by
    simp only [uniformPianoTable, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    congr 1 with primarySets : 1
    exact (Cslib.Probability.PMF.uniformOfFintype_bind_bijective pianoReplEquiv.symm.bijective
      fun _ => rfl).symm
  rw [hunif]
  simp only [biasedPianoTable, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  refine CloseTo.bind_right _ fun _ _ => ?_
  exact CloseTo.bind_left closeTo_quarterTrueBool _

/-- `pianoWithTables` concrete `1/4` adaptive privacy over arbitrary `Within`. -/
private theorem biasedPiano_indistinguishable {Resource : Type*}
    {Within : ℕ → Resource →
      AdaptivePrivacyAdversary (fun _ => Fin 1 × Fin 2) (fun _ => Fin 1 → Fin 2)
        (fun _ => Bool) → Prop} :
    Game.IndistinguishableWithin
      (adaptiveRealGame fun _ => pianoWithTables 1 1 (Fin 1) (Fin 2) biasedPianoTable)
      (adaptiveIdealGame fun _ => ProbComp.uniform (Fin 1 → Fin 2)) Within
      (fun _ _ => (1 / 4 : ℝ≥0)) :=
  indistinguishableWithin_pianoWithTables_of_closeTo (fun _ => biasedPianoTable) (fun _ => 1 / 4)
    (fun _ => closeTo_biasedPianoTable)

/-- Non-zero (`1/4`) single-parameter table advantage witness at `k = 1` exercising
`privacyAdvantage_pianoWithTables_eq`. -/
private theorem biasedPiano_privacyAdvantage_eq_quarter :
    let adv : AdaptiveServer (Fin 1 × Fin 2) (Fin 1 → Fin 2) Bool Bool :=
      { chooseQuery := fun st => pure (st, ((0 : Fin 1), (0 : Fin 2)))
        onQuery := fun _ q => pure (q 0 == 0, false) }
    (pianoWithTables 1 1 (Fin 1) (Fin 2) biasedPianoTable).privacyAdvantage
        (ProbComp.uniform (Fin 1 → Fin 2)) adv id (fun _ => false) 1 false = 1 / 4 := by
  intro adv
  rw [privacyAdvantage_pianoWithTables_eq]
  have hdist :
      adaptiveServerToSeedDistinguisher (Piano.pianoIdealScheme 1 1 (Fin 1) (Fin 2))
          (fun db (tbl : PianoTable 1 1 (Fin 1) (Fin 2)) =>
            Piano.streamPreprocess db tbl.primarySets tbl.replOffsets tbl.backupSets)
          adv id (fun _ => false) 1 false =
        fun tbl => PMF.pure (tbl.replOffsets 0 0 == 0) := funext fun tbl => by
    simp only [adaptiveServerToSeedDistinguisher, Scheme.realAdaptiveFrom, Scheme.realAdaptiveStep,
      Piano.pianoIdealScheme, Piano.streamPreprocess, Piano.streamUpTo, adv,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind,
      PMF.pure_map, Nat.zero_lt_succ, ↓reduceDIte]
    cases Piano.findHint tbl.primarySets (0, 0) <;>
      simp [Piano.replaceInChunk, PMF.pure_bind]
  rw [hdist]
  have hreal :
      ((ProbComp.eval biasedPianoTable).bind fun tbl =>
          PMF.pure (tbl.replOffsets 0 0 == 0)) =
        ProbComp.eval quarterTrueBool := by
    simp only [biasedPianoTable, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_const]
    have hdec : ∀ b : Bool, ((if b then (0 : Fin 2) else 1) == 0) = b := fun b => by
      cases b <;> decide
    trans (ProbComp.eval quarterTrueBool).bind fun b => PMF.pure b
    · congr 1 with b : 1
      rw [PMF.bind_const, hdec b]
    · exact PMF.bind_pure _
  have hideal :
      ((ProbComp.eval (uniformPianoTable 1 1 (Fin 1) (Fin 2))).bind fun tbl =>
          PMF.pure (tbl.replOffsets 0 0 == 0)) =
        PMF.uniformOfFintype Bool := by
    simp only [uniformPianoTable, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_const]
    trans (PMF.uniformOfFintype (Fin 1 → Fin 1 → Fin 2)).bind fun repl =>
        PMF.pure (pianoReplEquiv repl)
    · congr 1 with repl : 1
      rw [PMF.bind_const]
      rfl
    · exact (Cslib.Probability.PMF.uniformOfFintype_bind_bijective pianoReplEquiv.bijective
        fun _ => rfl).trans (PMF.bind_pure _)
  rw [hreal, hideal, advantage_quarterTrueBool_uniform]

private noncomputable def biasedPianoAttackAdv :
    AdaptivePrivacyAdversary (fun _ => Fin 1 × Fin 2) (fun _ => Fin 1 → Fin 2)
      (fun _ => Bool) where
  St _ := Bool
  adv _ :=
    { chooseQuery := fun st => pure (st, ((0 : Fin 1), (0 : Fin 2)))
      onQuery := fun _ q => pure (q 0 == 0, false) }
  finalize _ st := st
  db _ _ := false
  k _ := 1
  st₀ _ := false

/-- Sharpness witness for `ε₀ = 1/4`: `biasedPianoAttackAdv` breaks `< 1/4`. -/
private theorem biasedPiano_not_indistinguishable_lt_quarter :
    ¬ Game.IndistinguishableWithin
        (adaptiveRealGame fun _ => pianoWithTables 1 1 (Fin 1) (Fin 2) biasedPianoTable)
        (adaptiveIdealGame fun _ => ProbComp.uniform (Fin 1 → Fin 2))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 5 : ℝ≥0)) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 () biasedPianoAttackAdv True.intro ?_
  change (1 / 5 : ℝ≥0) <
    (pianoWithTables 1 1 (Fin 1) (Fin 2) biasedPianoTable).privacyAdvantage
      (ProbComp.uniform (Fin 1 → Fin 2))
      { chooseQuery := fun st => pure (st, ((0 : Fin 1), (0 : Fin 2)))
        onQuery := fun _ q => pure (q 0 == 0, false) } id (fun _ => false) 1 false
  rw [biasedPiano_privacyAdvantage_eq_quarter]
  norm_num

end CslibFrontierTests.Crypto.ConcretePirPreprocessing
