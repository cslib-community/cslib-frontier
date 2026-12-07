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
* non-zero `1/4` seed-replacement statistical closeness (`indistinguishableWithin_ofSeed_closeTo`)
  over arbitrary `Within` predicates;
* non-zero `1/4` per-query closeness (`indistinguishableWithin_adaptiveRealGame_of_closeTo` under
  `AdaptivePrivacyAdversary.WithinQueries`) together with a `Game.IndistinguishableWithin.not_of_lt`
  refutation at `q = 1` showing `ε₁ = 1/4` cannot be lowered to `1/5`;
* `n`-dependent `pianoWithTables` table-distribution transfer at distance `1/4`
  (`indistinguishableWithin_pianoWithTables_of_closeTo`) alongside
  `isPerfectlyPrivateWith_pianoWithTables_uniform` and `privacyAdvantage_pianoWithTables_eq`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcretePirPreprocessing

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.PIR.Preprocessing Cslib.Probability
open scoped NNReal ENNReal

/-- Biased `Bool` sampler returning `true` with probability `1/4` and `false` with `3/4`. -/
private noncomputable def quarterTrueBool : ProbComp Bool := do
  let x ← ProbComp.uniform (Fin 4)
  pure (decide (x.val = 0))

private theorem quarterTrueBool_true :
    ProbComp.eval quarterTrueBool true = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  simp only [quarterTrueBool, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_fin,
    Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [show (3 : Fin 4).val = 3 from rfl]
  simp only [decide_true, decide_false, Nat.reduceEqDiff, Bool.true_eq_false, ↓reduceIte,
    mul_one, mul_zero, add_zero, Nat.cast_ofNat]
  rw [show ((4 : ℝ≥0∞)⁻¹) = (((1 / 4 : ℝ≥0) : ℝ≥0∞)) by norm_num]

private theorem closeTo_quarterTrueBool :
    CloseTo (ProbComp.eval quarterTrueBool) (PMF.uniformOfFintype Bool) ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  rw [closeTo_iff_tsum_tsub_le, tsum_fintype, Fintype.sum_bool, quarterTrueBool_true]
  have hpF : ProbComp.eval quarterTrueBool false = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
    simp only [quarterTrueBool, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_fin,
      Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [show (3 : Fin 4).val = 3 from rfl]
    simp only [decide_true, decide_false, Nat.reduceEqDiff, Bool.false_eq_true, ↓reduceIte,
      mul_zero, mul_one, zero_add, Nat.cast_ofNat]
    rw [show ((4 : ℝ≥0∞)⁻¹) = (((1 / 4 : ℝ≥0) : ℝ≥0∞)) by norm_num, ← ENNReal.coe_add,
      ← ENNReal.coe_add, ENNReal.coe_inj]
    norm_num
  have hu : ∀ b : Bool, PMF.uniformOfFintype Bool b = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    intro b
    simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
    rw [show ((2 : ℝ≥0∞)⁻¹) = (((1 / 2 : ℝ≥0) : ℝ≥0∞)) by norm_num]
  have hle : (1 / 4 : ℝ≥0) ≤ 1 / 2 := by
    rw [← NNReal.coe_le_coe]
    norm_num
  rw [hpF, hu true, hu false, ← ENNReal.coe_sub, ← ENNReal.coe_sub, ← ENNReal.coe_add,
    ENNReal.coe_le_coe, tsub_eq_zero_of_le hle, zero_add, tsub_le_iff_right]
  norm_num

/-- Stateless 1-bit `Bool` preprocessing scheme drawing preprocessing hints from `preCoin` and
online query messages from `queryCoin`. -/
private noncomputable def toyBoolScheme (preCoin queryCoin : ProbComp Bool) :
    Scheme Unit Bool Bool Bool Bool where
  preprocess _ := preCoin
  query _ _ := do
    let q ← queryCoin
    pure (q, q)
  answer _ q := q
  reconstruct _ a := a
  refresh h _ _ _ := pure h

private theorem toyBoolScheme_uniform_private :
    (toyBoolScheme (ProbComp.uniform Bool) (ProbComp.uniform Bool)).IsPerfectlyPrivateWith
      (ProbComp.uniform Bool) := by
  intro St adv db k st₀
  have hfrom : ∀ (h : Bool) (st : St),
      ProbComp.eval
          ((toyBoolScheme (ProbComp.uniform Bool) (ProbComp.uniform Bool)).realAdaptiveFrom
            adv k h st) =
        ProbComp.eval (idealAdaptiveView (ProbComp.uniform Bool) adv k st) := by
    intro h st
    induction k generalizing h st with
    | zero => rfl
    | succ k ih =>
      simp only [Scheme.realAdaptiveFrom, Scheme.realAdaptiveStep, idealAdaptiveView,
        idealAdaptiveStep, toyBoolScheme, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
        PMF.pure_bind]
      congr 1 with p : 1
      congr 1 with r : 1
      congr 1 with a : 1
      exact ih h a.1
  simp only [Scheme.realAdaptiveView, ProbComp.eval_bind, toyBoolScheme]
  trans (ProbComp.eval (ProbComp.uniform Bool)).bind fun _ =>
      ProbComp.eval (idealAdaptiveView (ProbComp.uniform Bool) adv k st₀)
  · exact congrArg (PMF.bind (ProbComp.eval (ProbComp.uniform Bool))) (funext fun h => hfrom h st₀)
  · simp [PMF.bind_const]

/-- Biased preprocessing seed transfer (`ε₀ = 1/4 > 0`) over arbitrary `Within`. -/
private theorem toyBiasedPre_indistinguishable {Resource : Type*}
    {Within : ℕ → Resource →
      AdaptivePrivacyAdversary (fun _ => Unit) (fun _ => Bool) (fun _ => Bool) → Prop} :
    Game.IndistinguishableWithin
      (adaptiveRealGame fun _ =>
        (toyBoolScheme (ProbComp.uniform Bool) (ProbComp.uniform Bool)).ofSeed quarterTrueBool
          (fun _ b => b))
      (adaptiveIdealGame fun _ => ProbComp.uniform Bool) Within (fun _ _ => (1 / 4 : ℝ≥0)) :=
  indistinguishableWithin_ofSeed_closeTo
    (fun _ => toyBoolScheme (ProbComp.uniform Bool) (ProbComp.uniform Bool))
    (fun _ => quarterTrueBool) (fun _ => ProbComp.uniform Bool) (fun _ _ b => b)
    (fun _ => ProbComp.uniform Bool) (fun _ => 1 / 4)
    (fun _ => toyBoolScheme_uniform_private)
    (fun _ => by simpa only [ProbComp.eval_uniform] using closeTo_quarterTrueBool)

/-- Biased online query transfer (`ε₀ = 0`, `ε₁ = 1/4 > 0`) under `WithinQueries`. -/
private theorem toyBiasedQuery_indistinguishable :
    Game.IndistinguishableWithin
      (adaptiveRealGame fun _ => toyBoolScheme (ProbComp.uniform Bool) quarterTrueBool)
      (adaptiveIdealGame fun _ => ProbComp.uniform Bool)
      AdaptivePrivacyAdversary.WithinQueries (fun _ q => (q : ℝ≥0) * (1 / 4 : ℝ≥0)) := by
  have hzero : (fun (_ q : ℕ) => (0 : ℝ≥0) + (q : ℝ≥0) * (1 / 4 : ℝ≥0)) =
      fun _ (q : ℕ) => (q : ℝ≥0) * (1 / 4 : ℝ≥0) := by
    funext _ _
    exact zero_add _
  rw [← hzero]
  exact indistinguishableWithin_adaptiveRealGame_of_closeTo
    (fun _ => toyBoolScheme (ProbComp.uniform Bool) quarterTrueBool)
    (fun _ => toyBoolScheme (ProbComp.uniform Bool) (ProbComp.uniform Bool))
    (fun _ => ProbComp.uniform Bool) (fun _ => 0) (fun _ => 1 / 4)
    (fun _ => toyBoolScheme_uniform_private)
    (fun _ _ => CloseTo.refl _)
    (fun _ _ _ => by
      simp only [toyBoolScheme, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
      exact CloseTo.bind_left closeTo_quarterTrueBool _)
    (fun _ => rfl) (fun _ => rfl)

/-- Single-query adaptive server outputting `decide (q = true)` on the first received query. -/
private noncomputable def firstQueryTrueAdv :
    AdaptivePrivacyAdversary (fun _ => Unit) (fun _ => Bool) (fun _ => Bool) where
  St _ := Bool
  adv _ :=
    { chooseQuery := fun st => pure (st, ())
      onQuery := fun _ q => pure (q, q) }
  finalize _ st := st
  db _ _ := false
  k _ := 1
  st₀ _ := false

/-- Sharpness witness for `ε₁ = 1/4`: `firstQueryTrueAdv` breaks `< 1/4` at `q = 1`. -/
private theorem toyBiasedQuery_not_indistinguishable_lt_quarter :
    ¬ Game.IndistinguishableWithin
        (adaptiveRealGame fun _ => toyBoolScheme (ProbComp.uniform Bool) quarterTrueBool)
        (adaptiveIdealGame fun _ => ProbComp.uniform Bool)
        AdaptivePrivacyAdversary.WithinQueries (fun _ q => (q : ℝ≥0) * (1 / 5 : ℝ≥0)) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 1 firstQueryTrueAdv (le_rfl : 1 ≤ 1) ?_
  have hreal :
      adaptiveRealGame (fun _ => toyBoolScheme (ProbComp.uniform Bool) quarterTrueBool)
          firstQueryTrueAdv 0 =
        ProbComp.eval quarterTrueBool := by
    simp only [adaptiveRealGame, firstQueryTrueAdv, Scheme.realAdaptiveView,
      Scheme.realAdaptiveFrom, Scheme.realAdaptiveStep, toyBoolScheme, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_const,
      PMF.map_bind, PMF.pure_map]
    exact PMF.bind_pure _
  have hideal :
      adaptiveIdealGame (fun _ => ProbComp.uniform Bool) firstQueryTrueAdv 0 =
        PMF.uniformOfFintype Bool := by
    simp only [adaptiveIdealGame, firstQueryTrueAdv, idealAdaptiveView, idealAdaptiveStep,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      PMF.map_bind, PMF.pure_map]
    exact PMF.bind_pure _
  rw [hreal, hideal]
  have hadv :
      Game.advantage (ProbComp.eval quarterTrueBool) (PMF.uniformOfFintype Bool) = 1 / 4 := by
    rw [Game.advantage, Game.succProbability, Game.succProbability, NNReal.nndist_eq,
      ← ENNReal.coe_inj, ENNReal.coe_max, ENNReal.coe_sub, ENNReal.coe_sub,
      ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
      quarterTrueBool_true]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
    have hle : (1 / 4 : ℝ≥0) ≤ 1 / 2 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      norm_num
    rw [show (2 : ℝ≥0∞)⁻¹ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by norm_num, ← ENNReal.coe_sub,
      ← ENNReal.coe_sub, ← ENNReal.coe_max, ENNReal.coe_inj, tsub_eq_zero_of_le hle,
      max_eq_right zero_le, ← NNReal.coe_inj, NNReal.coe_sub hle]
    push_cast
    norm_num
  rw [hadv]
  norm_num

/-- Biased `PianoTable` sampler (`1/4` away from `uniformPianoTable 1 1 (Fin 1) (Fin 2)`). -/
private noncomputable def biasedPianoTable : ProbComp (PianoTable 1 1 (Fin 1) (Fin 2)) := do
  let b ← quarterTrueBool
  let replOffsets ← ProbComp.uniform (Fin 1 → Fin 1 → Fin 2)
  let backupSets ← ProbComp.uniform (Fin 1 → Fin 1 → Fin 1 → Fin 2)
  pure ⟨fun _ _ => if b then (0 : Fin 2) else 1, replOffsets, backupSets⟩

private theorem closeTo_biasedPianoTable :
    CloseTo (ProbComp.eval biasedPianoTable)
      (ProbComp.eval (uniformPianoTable 1 1 (Fin 1) (Fin 2))) ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  let e : (Fin 1 → Fin 1 → Fin 2) ≃ Bool :=
    { toFun := fun f => decide ((f 0 0).val = 0)
      invFun := fun b _ _ => if b then (0 : Fin 2) else 1
      left_inv := fun f => funext fun i => funext fun j => by
        have hlt : (f 0 0).val < 2 := (f 0 0).isLt
        have h : (if decide ((f 0 0).val = 0) then (0 : Fin 2) else 1) = f 0 0 := by
          by_cases h0 : (f 0 0).val = 0
          · simp [Fin.ext_iff, h0]
          · simp [Fin.ext_iff, h0]
            omega
        fin_cases i
        fin_cases j
        exact h
      right_inv := fun b => by cases b <;> decide }
  have hunif :
      ProbComp.eval (uniformPianoTable 1 1 (Fin 1) (Fin 2)) =
        (PMF.uniformOfFintype Bool).bind fun b =>
          ProbComp.eval (do
            let replOffsets ← ProbComp.uniform (Fin 1 → Fin 1 → Fin 2)
            let backupSets ← ProbComp.uniform (Fin 1 → Fin 1 → Fin 1 → Fin 2)
            pure ⟨fun _ _ => if b then (0 : Fin 2) else 1, replOffsets, backupSets⟩) := by
    simp only [uniformPianoTable, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    exact (Cslib.Probability.PMF.uniformOfFintype_bind_bijective e.symm.bijective
      fun _ => rfl).symm
  rw [hunif]
  simp only [biasedPianoTable, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  exact CloseTo.bind_left closeTo_quarterTrueBool _

/-- Uniform `PianoTable` sampling preserves perfect adaptive privacy via `uniformPianoTable`. -/
private theorem uniformPiano_isPerfectlyPrivate :
    (pianoWithTables 1 1 (Fin 1) (Fin 2)
      (uniformPianoTable 1 1 (Fin 1) (Fin 2))).IsPerfectlyPrivateWith
      (ProbComp.uniform (Fin 1 → Fin 2)) :=
  isPerfectlyPrivateWith_pianoWithTables_uniform 1 1 (Fin 1) (Fin 2)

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

/-- Exact single-parameter table advantage witness exercising
`privacyAdvantage_pianoWithTables_eq`. -/
private theorem biasedPiano_privacyAdvantage_zero_queries {St : Type}
    (adv : AdaptiveServer (Fin 1 × Fin 2) (Fin 1 → Fin 2) Bool St)
    (finalize : St → Bool) (db : Fin 1 × Fin 2 → Bool) (st₀ : St) :
    (pianoWithTables 1 1 (Fin 1) (Fin 2) biasedPianoTable).privacyAdvantage
        (ProbComp.uniform (Fin 1 → Fin 2)) adv finalize db 0 st₀ = 0 := by
  rw [privacyAdvantage_pianoWithTables_eq]
  have hconst :
      adaptiveServerToSeedDistinguisher (Piano.pianoIdealScheme 1 1 (Fin 1) (Fin 2))
          (fun db (tbl : PianoTable 1 1 (Fin 1) (Fin 2)) =>
            Piano.streamPreprocess db tbl.primarySets tbl.replOffsets tbl.backupSets)
          adv finalize db 0 st₀ =
        fun _ => PMF.pure (finalize st₀) := funext fun _ => by
    simp [adaptiveServerToSeedDistinguisher, Scheme.realAdaptiveFrom]
  rw [hconst, PMF.bind_const, PMF.bind_const, Game.advantage_self]

end CslibFrontierTests.Crypto.ConcretePirPreprocessing
