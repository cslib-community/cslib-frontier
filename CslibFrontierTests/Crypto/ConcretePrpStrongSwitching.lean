/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Primitives.PRP.StrongSwitchingConcrete

set_option linter.privateModule false

/-!
# Concrete tests for `CslibFrontier.Crypto.Primitives.PRP.StrongSwitchingConcrete`

Exercises concrete `Fin 5`, `Fin 3`, `Bool`, `Unit`, and exponential `Fin n → Bool`
instantiations for every public definition and theorem in `StrongSwitchingConcrete`.
-/

namespace CslibFrontierTests.Crypto.ConcretePrpStrongSwitching

open Cslib Cslib.Crypto Cslib.Crypto.PRP Cslib.Probability Cslib.RandomPermutation
open scoped ENNReal NNReal

private def fin5Step (x : Fin 5) : Fin 5 := x + 1

private theorem fin5Step_ne (y : Fin 5) : fin5Step y ≠ y := by
  fin_cases y <;> decide

private def fin3Step (x : Fin 3) : Fin 3 := x + 1

private theorem fin3Step_ne (y : Fin 3) : fin3Step y ≠ y := by
  fin_cases y <;> decide

private def fin5OneQueryAdv : PRF.Adversary (Fin 5) (Fin 5) :=
  (ProbOracleComp.query (spec := fun _ : Fin 5 => Fin 5) (0 : Fin 5) >>= fun _ => pure true :
    ProbOracleComp (fun _ : Fin 5 => Fin 5) Bool)

private theorem isQueryBounded_fin5OneQueryAdv : fin5OneQueryAdv.IsQueryBounded 1 := by
  unfold fin5OneQueryAdv
  change OracleComp.IsCostBounded _ _ (1 + 0)
  exact (ProbOracleComp.isCostBounded_query _ (0 : Fin 5)).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0

private def unitOneQueryAdv : PRF.Adversary Unit Unit :=
  (ProbOracleComp.query (spec := fun _ : Unit => Unit) () >>= fun _ => pure true :
    ProbOracleComp (fun _ : Unit => Unit) Bool)

private theorem isQueryBounded_unitOneQueryAdv : unitOneQueryAdv.IsQueryBounded 1 := by
  unfold unitOneQueryAdv
  change OracleComp.IsCostBounded _ _ (1 + 0)
  exact (ProbOracleComp.isCostBounded_query _ ()).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0

private def unitThreeQueryAdv : StrongAdversary Unit := (do
  let _ ← ProbOracleComp.query (spec := PermOracleSpec Unit) (PermQuery.forward ())
  let _ ← ProbOracleComp.query (spec := PermOracleSpec Unit) (PermQuery.inverse ())
  let _ ← ProbOracleComp.query (spec := PermOracleSpec Unit) (PermQuery.forward ())
  pure true : ProbOracleComp (PermOracleSpec Unit) Bool)

private theorem isQueryBounded_unitThreeQueryAdv : unitThreeQueryAdv.IsQueryBounded 3 := by
  unfold unitThreeQueryAdv
  change OracleComp.IsCostBounded _ _ (1 + (1 + (1 + 0)))
  exact (ProbOracleComp.isCostBounded_query _ _).bind fun _ =>
    (ProbOracleComp.isCostBounded_query _ _).bind fun _ =>
      (ProbOracleComp.isCostBounded_query _ _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0

private theorem forwardAndSwitching_fin5_bounds :
    Game.advantage (ProbComp.eval (strongIdealExperiment
        (StrongAdversary.ofForward (birthdayDistinguisher ![(0 : Fin 5), 1]))))
        (strongForwardPRFGame (Fin 5)
          (StrongAdversary.ofForward (birthdayDistinguisher ![(0 : Fin 5), 1])) 0) =
      (5 : ℝ≥0)⁻¹ ∧
    Game.advantage (ProbComp.eval (strongIdealExperiment
        (StrongAdversary.ofForward fin5OneQueryAdv)))
        (strongForgetfulGame (Fin 5) (StrongAdversary.ofForward fin5OneQueryAdv) 0) ≤
      (3 : ℝ≥0) / 5 ∧
    Game.advantage (ProbComp.eval (idealExperiment (birthdayDistinguisher ![(0 : Fin 5), 1])))
        (ProbComp.eval (PRF.idealExperiment (birthdayDistinguisher ![(0 : Fin 5), 1]))) ≤
      (3 : ℝ≥0) / 5 := by
  have hx : (0 : Fin 5) ≠ 1 := by decide
  have hf := advantage_ideal_prfIdeal_birthdayDistinguisher hx
  rw [← strongIdealExperiment_ofForward, ← strongForwardPRFGame_ofForward (Fin 5) _ 0] at hf
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hf
  have hw := strongIdeal_forgetful_indistinguishableWithin (D := Fin 5)
    (fun _ q (A : StrongAdversary (Fin 5)) => A.IsQueryBounded q) (fun _ q => q)
    (fun _ _ _ hA => hA) 0 3 (StrongAdversary.ofForward fin5OneQueryAdv)
    ((StrongAdversary.isQueryBounded_ofForward isQueryBounded_fin5OneQueryAdv).mono
      (by decide : 1 ≤ 3))
  have hb := isQueryBounded_birthdayDistinguisher (D := Fin 5) ![(0 : Fin 5), 1]
  have hi := ideal_prfIdeal_indistinguishableWithin (D := Fin 5)
    (fun _ q (A : PRF.Adversary (Fin 5) (Fin 5)) => A.IsQueryBounded q) (fun _ q => q)
    (fun _ _ _ hA => hA) 0 3 _ (hb.mono (by decide : 2 ≤ 3))
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hw hi
  have hw' := le_trans hw (by rw [← NNReal.coe_le_coe]; norm_num : _ ≤ (3 : ℝ≥0) / 5)
  have hi' := le_trans hi (by rw [← NNReal.coe_le_coe]; norm_num : _ ≤ (3 : ℝ≥0) / 5)
  exact ⟨hf, hw', hi'⟩

private theorem asymptotic_bitVec_switching_recovery :
    Game.Indistinguishable
      (fun (A : ∀ n, StrongAdversary (Fin n → Bool)) n =>
        ProbComp.eval (strongIdealExperiment (A n)))
      (fun A n => strongForgetfulGame (Fin n → Bool) (A n) n)
      (fun A => ∀ n, (A n).IsQueryBounded 2) ∧
    Game.Indistinguishable
      (fun (A : ∀ n, PRF.Adversary (Fin n → Bool) (Fin n → Bool)) n =>
        ProbComp.eval (idealExperiment (A n)))
      (fun A n => ProbComp.eval (PRF.idealExperiment (A n)))
      (fun A => ∀ n, (A n).IsQueryBounded 2) := by
  have hneg : Negligible fun n : ℕ =>
      ((2 : ℕ).choose 2 : ℝ≥0) / Fintype.card (Fin n → Bool) := by
    have heq : (fun n : ℕ => ((2 : ℕ).choose 2 : ℝ≥0) / Fintype.card (Fin n → Bool)) =
        fun n : ℕ => (1 : ℝ≥0) / 2 ^ n := by
      funext n
      simp [Fintype.card_bool]
    rw [heq]
    simpa only [Nat.cast_one] using negligible_const_div_two_pow 1
  have hs := strongIdeal_forgetful_indistinguishable_of_within
    (D := fun n => Fin n → Bool) (Resource := Unit)
    (Within := fun _ _ A => A.IsQueryBounded 2) (q := fun _ _ => 2) (fun _ _ _ hA => hA)
    (Poly := fun A => ∀ n, (A n).IsQueryBounded 2) (fun _ hA => ⟨fun _ => (), hA, hneg⟩)
  have hf := ideal_prfIdeal_indistinguishable_of_within
    (D := fun n => Fin n → Bool) (Resource := Unit)
    (Within := fun _ _ A => A.IsQueryBounded 2) (q := fun _ _ => 2) (fun _ _ _ hA => hA)
    (Poly := fun A => ∀ n, (A n).IsQueryBounded 2) (fun _ hA => ⟨fun _ => (), hA, hneg⟩)
  exact ⟨hs, hf⟩

private theorem twoSided_transfers_on_id_perm_fin5 :
    Game.advantage (ProbComp.eval (realExperiment (id : Equiv.Perm (Fin 5) → Equiv.Perm (Fin 5))
        (birthdayDistinguisher ![(0 : Fin 5), 1])))
      (ProbComp.eval (idealExperiment (birthdayDistinguisher ![(0 : Fin 5), 1]))) ≤
      (2 : ℝ≥0) / 5 ∧
    Game.advantage (ProbComp.eval (realExperiment (id : Equiv.Perm (Fin 5) → Equiv.Perm (Fin 5))
        (birthdayDistinguisher ![(0 : Fin 5), 1])))
      (ProbComp.eval (idealExperiment (birthdayDistinguisher ![(0 : Fin 5), 1]))) = 0 ∧
    Game.advantage (ProbComp.eval (PRF.realExperiment (fun k : Equiv.Perm (Fin 5) => ⇑k)
        (birthdayDistinguisher ![(0 : Fin 5), 1])))
      (ProbComp.eval (PRF.idealExperiment (birthdayDistinguisher ![(0 : Fin 5), 1]))) ≤
      (1 : ℝ≥0) / 5 ∧
    Game.advantage
      (ProbComp.eval (strongRealExperiment (id : Equiv.Perm (Fin 5) → Equiv.Perm (Fin 5))
        (strongAdaptiveInverseHitTest (0 : Fin 5) fin5Step)))
      (strongForgetfulGame (Fin 5) (strongAdaptiveInverseHitTest (0 : Fin 5) fin5Step) 0) ≤
      (1 : ℝ≥0) / 5 ∧
    Game.advantage
      (ProbComp.eval (strongRealExperiment (id : Equiv.Perm (Fin 5) → Equiv.Perm (Fin 5))
        (strongAdaptiveInverseHitTest (0 : Fin 5) fin5Step)))
      (ProbComp.eval (strongIdealExperiment (strongAdaptiveInverseHitTest (0 : Fin 5) fin5Step))) ≤
      (2 : ℝ≥0) / 5 := by
  have hprp0 : Game.IndistinguishableWithin
      (fun (A : PRF.Adversary (Fin 5) (Fin 5)) _ => ProbComp.eval (realExperiment id A))
      (fun (A : PRF.Adversary (Fin 5) (Fin 5)) _ => ProbComp.eval (idealExperiment A))
      (fun _ q A => A.IsQueryBounded q) (fun _ _ => 0) :=
    fun _ _ _ _ => by
      dsimp only
      rw [show realExperiment id _ = idealExperiment _ from rfl, Game.advantage_self]
  have hs0 : Game.IndistinguishableWithin
      (fun (A : StrongAdversary (Fin 5)) _ => ProbComp.eval (strongRealExperiment id A))
      (fun (A : StrongAdversary (Fin 5)) _ => ProbComp.eval (strongIdealExperiment A))
      (fun _ q A => A.IsQueryBounded q) (fun _ _ => 0) :=
    fun _ _ _ _ => by
      dsimp only
      rw [show strongRealExperiment id _ = strongIdealExperiment _ from rfl, Game.advantage_self]
  have hprf := prf_of_prp_indistinguishableWithin id (fun _ q => q) (fun _ _ _ h => h) hprp0
  have hback := prp_of_prf_indistinguishableWithin id (fun _ q => q) (fun _ _ _ h => h) hprf
  have hfp := prp_of_strongPRP_indistinguishableWithin id (fun _ q => q) (fun _ _ _ h => h) hs0
  have hfprf := prf_of_strongPRP_indistinguishableWithin id (fun _ q => q) (fun _ _ _ h => h) hs0
  have hsf := strongForgetful_of_strongPRP_indistinguishableWithin id (fun _ q => q)
    (fun _ _ _ h => h) hs0
  have hss := strongPRP_of_strongForgetful_indistinguishableWithin id (fun _ q => q)
    (fun _ _ _ h => h) hsf
  have hb := isQueryBounded_birthdayDistinguisher (D := Fin 5) ![(0 : Fin 5), 1]
  have h0a := hback 0 2 _ hb
  have h0b := le_antisymm (hfp 0 2 _ hb) zero_le
  have h1 := hfprf 0 2 _ hb
  have h2 := hsf 0 2 _ (isQueryBounded_strongAdaptiveInverseHitTest (0 : Fin 5) fin5Step)
  have h3 := hss 0 2 _ (isQueryBounded_strongAdaptiveInverseHitTest (0 : Fin 5) fin5Step)
  simp only [Fintype.card_fin] at h0a h1 h2 h3
  have h0a' := le_trans h0a (by rw [← NNReal.coe_le_coe]; norm_num : _ ≤ (2 : ℝ≥0) / 5)
  have h1' := le_trans h1 (by rw [← NNReal.coe_le_coe]; norm_num : _ ≤ (1 : ℝ≥0) / 5)
  have h2' := le_trans h2 (by rw [← NNReal.coe_le_coe]; norm_num : _ ≤ (1 : ℝ≥0) / 5)
  have h3' := le_trans h3 (by rw [← NNReal.coe_le_coe]; norm_num : _ ≤ (2 : ℝ≥0) / 5)
  exact ⟨h0a', h0b, h1', h2', h3'⟩

private theorem zero_advantage_le_one_and_subsingleton :
    Game.advantage
        (ProbComp.eval (strongIdealExperiment (StrongAdversary.ofForward fin5OneQueryAdv)))
        (strongForgetfulGame (Fin 5) (StrongAdversary.ofForward fin5OneQueryAdv) 0) = 0 ∧
    Game.advantage (ProbComp.eval (idealExperiment fin5OneQueryAdv))
        (ProbComp.eval (PRF.idealExperiment fin5OneQueryAdv)) = 0 ∧
    advantage (id : Equiv.Perm (Fin 5) → Equiv.Perm (Fin 5)) fin5OneQueryAdv =
      PRF.advantage (fun (k : Equiv.Perm (Fin 5)) => ⇑k) fin5OneQueryAdv ∧
    Game.advantage (ProbComp.eval (idealExperiment unitOneQueryAdv))
        (ProbComp.eval (PRF.idealExperiment unitOneQueryAdv)) = 0 ∧
    Game.advantage (ProbComp.eval (strongIdealExperiment unitThreeQueryAdv))
        (strongForgetfulGame Unit unitThreeQueryAdv 0) = 0 := by
  have hs1' := strongIdeal_forgetful_indistinguishableWithin_le_one (D := Fin 5)
    (fun _ (_ : Unit) A => A.IsQueryBounded 1) (fun _ _ => 1) (fun _ _ => le_rfl)
    (fun _ _ _ h => h) 0 () (StrongAdversary.ofForward fin5OneQueryAdv)
    (StrongAdversary.isQueryBounded_ofForward isQueryBounded_fin5OneQueryAdv)
  have hf1 := ideal_prfIdeal_indistinguishableWithin_le_one (D := Fin 5)
    (fun _ (_ : Unit) A => A.IsQueryBounded 1) (fun _ _ => 1) (fun _ _ => le_rfl)
    (fun _ _ _ h => h) 0 () fin5OneQueryAdv isQueryBounded_fin5OneQueryAdv
  have heq := prpAdvantage_eq_prfAdvantage_of_isQueryBounded_one
    (id : Equiv.Perm (Fin 5) → Equiv.Perm (Fin 5)) isQueryBounded_fin5OneQueryAdv
  have hu1 := ideal_prfIdeal_subsingleton_indistinguishableWithin (D := Unit)
    (fun _ q (A : PRF.Adversary Unit Unit) => A.IsQueryBounded q) 0 1 unitOneQueryAdv
    isQueryBounded_unitOneQueryAdv
  have hu2 := strongIdeal_forgetful_subsingleton_indistinguishableWithin (D := Unit)
    (fun _ q (A : StrongAdversary Unit) => A.IsQueryBounded q) 0 3 unitThreeQueryAdv
    isQueryBounded_unitThreeQueryAdv
  exact ⟨le_antisymm hs1' zero_le, le_antisymm hf1 zero_le, heq,
    le_antisymm hu1 zero_le, le_antisymm hu2 zero_le⟩

private theorem strongHitTest_separations :
    ProbComp.eval (strongIdealExperiment (strongAdaptiveInverseHitTest (0 : Fin 5) fin5Step)) =
      PMF.pure false ∧
    (strongForgetfulGame (Fin 5)
        (strongAdaptiveInverseHitTest (0 : Fin 5) fin5Step) 0) true = (5 : ℝ≥0∞)⁻¹ ∧
    Game.advantage
        (ProbComp.eval (strongIdealExperiment (strongAdaptiveInverseHitTest (0 : Fin 3) fin3Step)))
        (strongForgetfulGame (Fin 3) (strongAdaptiveInverseHitTest (0 : Fin 3) fin3Step) 0) =
      1 / 3 ∧
    ¬ Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (strongIdealExperiment A)) (strongForgetfulGame (Fin 5))
      (fun _ (_ : Unit) A => A = strongAdaptiveInverseHitTest (0 : Fin 5) fin5Step)
      (fun _ _ => 1 / 6) ∧
    ¬ Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (strongIdealExperiment A)) (strongForgetfulGame Bool)
      (fun _ b A => A.IsQueryBounded b) (fun _ _ => 1 / 3) := by
  have heval := eval_strongIdealExperiment_strongAdaptiveInverseHitTest (0 : Fin 5) fin5Step_ne
  have hfg := strongForgetfulGame_strongAdaptiveInverseHitTest (0 : Fin 5) fin5Step_ne 0
  have hmass : (strongForgetfulGame (Fin 5)
      (strongAdaptiveInverseHitTest (0 : Fin 5) fin5Step) 0) true = (5 : ℝ≥0∞)⁻¹ := by
    rw [hfg, PMF.map_apply, tsum_eq_single (0 : Fin 5)]
    · simp [PMF.uniformOfFintype_apply]
    · intro a ha
      simp [ha]
  have hadv3 : Game.advantage
      (ProbComp.eval (strongIdealExperiment (strongAdaptiveInverseHitTest (0 : Fin 3) fin3Step)))
      (strongForgetfulGame (Fin 3) (strongAdaptiveInverseHitTest (0 : Fin 3) fin3Step) 0) =
      1 / 3 := by
    rw [advantage_strongAdaptiveInverseHitTest (0 : Fin 3) fin3Step_ne 0]
    norm_num
  have hadv5 := advantage_strongAdaptiveInverseHitTest (0 : Fin 5) fin5Step_ne 0
  have hlt5 : ((1 : ℝ≥0) / 6) <
      Game.advantage
        (ProbComp.eval (strongIdealExperiment (strongAdaptiveInverseHitTest (0 : Fin 5) fin5Step)))
        (strongForgetfulGame (Fin 5) (strongAdaptiveInverseHitTest (0 : Fin 5) fin5Step) 0) := by
    rw [hadv5]
    simp only [Fintype.card_fin]
    rw [← NNReal.coe_lt_coe]
    norm_num
  have hpt : ¬ Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (strongIdealExperiment A)) (strongForgetfulGame (Fin 5))
      (fun _ (_ : Unit) A => A = strongAdaptiveInverseHitTest (0 : Fin 5) fin5Step)
      (fun _ _ => 1 / 6) :=
    Game.IndistinguishableWithin.not_of_lt 0 ()
      (strongAdaptiveInverseHitTest (0 : Fin 5) fin5Step) rfl hlt5
  have hadvBool := advantage_strongAdaptiveInverseHitTest (false : Bool)
    (step := (!·)) (fun b => by cases b <;> decide) 0
  have hltBool : ((1 : ℝ≥0) / 3) <
      Game.advantage
        (ProbComp.eval
          (strongIdealExperiment (strongAdaptiveInverseHitTest (false : Bool) (!·))))
        (strongForgetfulGame Bool (strongAdaptiveInverseHitTest (false : Bool) (!·)) 0) := by
    rw [hadvBool]
    simp only [Fintype.card_bool]
    rw [← NNReal.coe_lt_coe]
    norm_num
  have hqb : ¬ Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (strongIdealExperiment A)) (strongForgetfulGame Bool)
      (fun _ b A => A.IsQueryBounded b) (fun _ _ => 1 / 3) :=
    Game.IndistinguishableWithin.not_of_lt 0 3
      (strongAdaptiveInverseHitTest (false : Bool) (!·))
      ((isQueryBounded_strongAdaptiveInverseHitTest (false : Bool) (!·)).mono (by decide : 2 ≤ 3))
      hltBool
  exact ⟨heval, hmass, hadv3, hpt, hqb⟩

private theorem birthday_separations :
    Game.advantage (ProbComp.eval (idealExperiment (birthdayDistinguisher ![(0 : Fin 5), 1])))
        (ProbComp.eval (PRF.idealExperiment (birthdayDistinguisher ![(0 : Fin 5), 1]))) =
      1 / 5 ∧
    (3 : ℝ≥0) / 10 ≤ Game.advantage
        (ProbComp.eval (idealExperiment (birthdayDistinguisher ![(0 : Fin 5), 1, 2])))
        (ProbComp.eval (PRF.idealExperiment (birthdayDistinguisher ![(0 : Fin 5), 1, 2]))) ∧
    ¬ Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (idealExperiment A))
      (fun A _ => ProbComp.eval (PRF.idealExperiment A))
      (fun _ (_ : Unit) A => A = birthdayDistinguisher ![(0 : Fin 5), 1])
      (fun _ _ => 1 / 6) ∧
    ¬ Game.IndistinguishableWithin
      (fun (A : PRF.Adversary (Fin 5) (Fin 5)) _ => ProbComp.eval (idealExperiment A))
      (fun (A : PRF.Adversary (Fin 5) (Fin 5)) _ => ProbComp.eval (PRF.idealExperiment A))
      (fun _ b A => A.IsQueryBounded b) (fun _ _ => 1 / 6) := by
  have hx : (0 : Fin 5) ≠ 1 := by decide
  have hadv : Game.advantage
      (ProbComp.eval (idealExperiment (birthdayDistinguisher ![(0 : Fin 5), 1])))
      (ProbComp.eval (PRF.idealExperiment (birthdayDistinguisher ![(0 : Fin 5), 1]))) = 1 / 5 := by
    rw [advantage_ideal_prfIdeal_birthdayDistinguisher hx]
    simp [one_div]
  have hinj3 : Function.Injective ![(0 : Fin 5), 1, 2] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> revert hij <;> decide
  have hmin : (3 : ℝ≥0) / 10 ≤ Game.advantage
      (ProbComp.eval (idealExperiment (birthdayDistinguisher ![(0 : Fin 5), 1, 2])))
      (ProbComp.eval (PRF.idealExperiment (birthdayDistinguisher ![(0 : Fin 5), 1, 2]))) := by
    have h := min_le_advantage_ideal_prfIdeal_of_injective hinj3
    simp only [Fintype.card_fin] at h
    have hm : (3 : ℝ≥0) / 10 ≤
        min (1 / 2 : ℝ≥0) (((3 * (3 - 1) : ℕ) : ℝ≥0) / ((4 * 5 : ℕ) : ℝ≥0)) := by
      rw [← NNReal.coe_le_coe]
      norm_num
    exact le_trans hm h
  have hlt : (1 : ℝ≥0) / 6 <
      Game.advantage
        (ProbComp.eval (idealExperiment (birthdayDistinguisher ![(0 : Fin 5), 1])))
        (ProbComp.eval (PRF.idealExperiment (birthdayDistinguisher ![(0 : Fin 5), 1]))) := by
    rw [hadv, ← NNReal.coe_lt_coe]
    norm_num
  have hpt : ¬ Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (idealExperiment A))
      (fun A _ => ProbComp.eval (PRF.idealExperiment A))
      (fun _ (_ : Unit) A => A = birthdayDistinguisher ![(0 : Fin 5), 1])
      (fun _ _ => 1 / 6) :=
    Game.IndistinguishableWithin.not_of_lt 0 ()
      (birthdayDistinguisher ![(0 : Fin 5), 1]) rfl hlt
  have hqb : ¬ Game.IndistinguishableWithin
      (fun (A : PRF.Adversary (Fin 5) (Fin 5)) _ => ProbComp.eval (idealExperiment A))
      (fun (A : PRF.Adversary (Fin 5) (Fin 5)) _ => ProbComp.eval (PRF.idealExperiment A))
      (fun _ b A => A.IsQueryBounded b) (fun _ _ => 1 / 6) :=
    Game.IndistinguishableWithin.not_of_lt 0 3
      (birthdayDistinguisher ![(0 : Fin 5), 1])
      ((isQueryBounded_birthdayDistinguisher (D := Fin 5) ![(0 : Fin 5), 1]).mono
        (by decide : 2 ≤ 3)) hlt
  exact ⟨hadv, hmin, hpt, hqb⟩

private theorem roundtrip_separations :
    (strongRoundtripTest (0 : Fin 5)).IsQueryBounded 2 ∧
    ProbComp.eval (strongIdealExperiment (strongRoundtripTest (0 : Fin 5))) = PMF.pure true ∧
    (strongForwardPRFGame (Fin 5) (strongRoundtripTest (0 : Fin 5)) 0) true = (5 : ℝ≥0∞)⁻¹ ∧
    Game.advantage (ProbComp.eval (strongIdealExperiment (strongRoundtripTest (0 : Fin 3))))
        (strongForwardPRFGame (Fin 3) (strongRoundtripTest (0 : Fin 3)) 0) =
      2 / 3 ∧
    ¬ Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (strongIdealExperiment A)) (strongForwardPRFGame (Fin 5))
      (fun _ (_ : Unit) A => A = strongRoundtripTest (0 : Fin 5))
      (fun _ _ => 3 / 4) ∧
    ¬ Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (strongIdealExperiment A)) (strongForwardPRFGame (Fin 5))
      (fun _ b A => A.IsQueryBounded b) (fun _ _ => 3 / 4) := by
  have hq := isQueryBounded_strongRoundtripTest (0 : Fin 5)
  have heval := eval_strongIdealExperiment_strongRoundtripTest (0 : Fin 5)
  have hfg := strongForwardPRFGame_strongRoundtripTest (0 : Fin 5) 0
  have hmass : (strongForwardPRFGame (Fin 5) (strongRoundtripTest (0 : Fin 5)) 0) true =
      (5 : ℝ≥0∞)⁻¹ := by
    rw [hfg, PMF.map_apply, tsum_eq_single (0 : Fin 5)]
    · simp [PMF.uniformOfFintype_apply]
    · intro a ha
      simp [ha]
  have hadv3 : Game.advantage
      (ProbComp.eval (strongIdealExperiment (strongRoundtripTest (0 : Fin 3))))
      (strongForwardPRFGame (Fin 3) (strongRoundtripTest (0 : Fin 3)) 0) = 2 / 3 := by
    rw [advantage_strongRoundtripTest, ← NNReal.coe_inj]
    simp only [Fintype.card_fin]
    rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
    norm_num
  have hadv5 := advantage_strongRoundtripTest (0 : Fin 5) 0
  have hlt5 : (3 : ℝ≥0) / 4 <
      Game.advantage (ProbComp.eval (strongIdealExperiment (strongRoundtripTest (0 : Fin 5))))
        (strongForwardPRFGame (Fin 5) (strongRoundtripTest (0 : Fin 5)) 0) := by
    rw [hadv5, ← NNReal.coe_lt_coe]
    simp only [Fintype.card_fin]
    rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
    norm_num
  have hpt : ¬ Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (strongIdealExperiment A)) (strongForwardPRFGame (Fin 5))
      (fun _ (_ : Unit) A => A = strongRoundtripTest (0 : Fin 5))
      (fun _ _ => 3 / 4) :=
    Game.IndistinguishableWithin.not_of_lt 0 ()
      (strongRoundtripTest (0 : Fin 5)) rfl hlt5
  have hqb : ¬ Game.IndistinguishableWithin
      (fun A _ => ProbComp.eval (strongIdealExperiment A)) (strongForwardPRFGame (Fin 5))
      (fun _ b A => A.IsQueryBounded b) (fun _ _ => 3 / 4) :=
    Game.IndistinguishableWithin.not_of_lt 0 2
      (strongRoundtripTest (0 : Fin 5)) hq hlt5
  exact ⟨hq, heval, hmass, hadv3, hpt, hqb⟩

end CslibFrontierTests.Crypto.ConcretePrpStrongSwitching
