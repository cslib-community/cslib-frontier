/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.TwoProverGame.CheckedAnswerInformation
import CslibFrontier.Computability.PCP.TwoProverGame.EntangledRepetition
import CslibFrontier.Computability.PCP.TwoProverGame.Tsirelson
import CslibFrontier.Foundations.Quantum.POVM.Postprocessing

/-! # Entangled repetition of CHSH -/

set_option linter.privateModule false

open Cslib.PCP.TwoProverGame
open scoped Real

example {n : ℕ} (hn : 0 < n) : (chsh.pow n).quantumValue ≤ Real.cos (π / 8) ^ 2 := by
  rw [← quantumValue_chsh]
  exact chsh.quantumValue_pow_le_of_pos hn

open Cslib.PCP (QuantumStrategy)
open Cslib.Probability.PMF (coin)
open scoped unitInterval

private noncomputable def echoStrategy :
    QuantumStrategy Bool Bool (Fin 2 → Bool) (Fin 2 → Bool) (Fin 1) (Fin 1) :=
  QuantumStrategy.ofDeterministic (fun x _ => x) (fun y _ => y)

/-- The branch with both checked answers true has weight `1 - η` when the coin
replaces Alice's true input by false and Bob's input is always true. -/
private theorem echo_weight (η : I) :
    ‖echoStrategy.averagedCheckedVector {0}
      ((coin η).bind fun erase => PMF.pure (!erase)) (PMF.pure true)
      (fun _ => true) (fun _ => true)‖ ^ 2 = 1 - (η : ℝ) := by
  classical
  have h (x : Bool) :
      ‖echoStrategy.averagedCheckedVector {0} (PMF.pure x) (PMF.pure true)
        (fun _ => true) (fun _ => true)‖ ^ 2 = if x then 1 else 0 := by
    rw [QuantumStrategy.norm_averagedCheckedVector_sq]
    simp only [PMF.pure_bind, echoStrategy, QuantumStrategy.checkedAnswers,
      QuantumStrategy.answers_ofDeterministic, PMF.pure_map, Prod.map_apply, PMF.pure_apply]
    cases x
    · have hn : (fun _ : ({0} : Finset (Fin 2)) => true) ≠ fun _ => false :=
        fun e => Bool.noConfusion (congrFun e ⟨0, by simp⟩)
      simp [Prod.mk.injEq, hn]
    · simp
  have hmix : (fun erase : Bool => PMF.pure (!erase)) =
      (fun erase => if erase then PMF.pure false else PMF.pure true) := by
    funext erase
    cases erase <;> rfl
  rw [hmix, QuantumStrategy.norm_averagedCheckedVector_sq_coin, h, h]
  simp

open Cslib.Quantum (normalizeDensity partialTraceRight pureState relativeEntropy)

/-- A noisy question with erase probability `η < 1` gives an entropy bound in
terms of the surviving branch weight `1 - η`. -/
example (η : I) (hη : (η : ℝ) < 1) :
    relativeEntropy
      (partialTraceRight (pureState (echoStrategy.normalizedCheckedVector {0}
        ((coin η).bind fun erase => PMF.pure (!erase)) (PMF.pure true)
        (fun _ => true) (fun _ => true))))
      (echoStrategy.averagedCheckedMarginalAlice {0}
        ((coin η).bind fun erase => PMF.pure (!erase))) ≤
      ((-Real.log (1 - (η : ℝ)) : ℝ) : WithTop ℝ) := by
  classical
  let p := (coin η).bind fun erase => PMF.pure (!erase)
  let q := PMF.pure true
  let a : ({0} : Finset (Fin 2)) → Bool := fun _ => true
  let b : ({0} : Finset (Fin 2)) → Bool := fun _ => true
  have hw : ((p.bind fun x => q.bind fun y => echoStrategy.checkedAnswers {0} x y) (a, b)).toReal =
      1 - (η : ℝ) := (echoStrategy.norm_averagedCheckedVector_sq {0} p q a b).symm.trans
        (echo_weight η)
  have h : (a, b) ∈ (p.bind fun x => q.bind fun y => echoStrategy.checkedAnswers {0} x y).support :=
    (PMF.mem_support_iff _ _).mpr (fun hz => by
      rw [hz, ENNReal.toReal_zero] at hw
      exact (sub_pos.mpr hη).ne' hw.symm)
  simpa only [hw] using
    echoStrategy.relativeEntropy_normalizedCheckedVector_partialTraceRight_le {0} p q a b h

/-- Keeping Bob's true label and the corresponding checked answers has event mass
`η` and costs at most `log 4 - log η` nats against the uniform answer reference. -/
example (η : I) (hη : 0 < (η : ℝ)) :
    let C : Finset (Fin 2) := {0}
    let w (y : Bool) : Set ((C → Bool) × (C → Bool)) :=
      if y then {(fun _ => true, fun _ => true)} else ∅
    relativeEntropy
      (normalizeDensity (echoStrategy.checkedAnswerRegister C (fun _ => PMF.pure true)
        (coin η) PMF.pure w))
      (echoStrategy.checkedAnswerProductReference C (fun _ => PMF.pure true) (coin η)) ≤
      ((Real.log 4 - Real.log (η : ℝ) : ℝ) : WithTop ℝ) := by
  classical
  dsimp only
  let C : Finset (Fin 2) := {0}
  let ans : (C → Bool) × (C → Bool) := (fun _ => true, fun _ => true)
  let w (y : Bool) : Set ((C → Bool) × (C → Bool)) := if y then {ans} else ∅
  let p (_ : Bool) := PMF.pure true
  have he : {z : Bool × ((C → Bool) × (C → Bool)) | z.2 ∈ w z.1} = {(true, ans)} := by
    ext ⟨y, z⟩
    cases y <;> simp [w]
  have hw : ((echoStrategy.checkedAnswersWithLabel C p (coin η) PMF.pure).toOuterMeasure
      {z | z.2 ∈ w z.1}).toReal = (η : ℝ) := by
    rw [he, PMF.toOuterMeasure_apply_singleton, echoStrategy.checkedAnswersWithLabel_apply]
    simp [ans, p, echoStrategy, QuantumStrategy.checkedAnswers,
      QuantumStrategy.answers_ofDeterministic, PMF.pure_map, Prod.map_apply, PMF.pure_apply,
      Cslib.Probability.PMF.coin_apply_toReal]
  have hc : Fintype.card ((C → Bool) × (C → Bool)) = 4 := by
    simp [Fintype.card_prod, C]
  have h := echoStrategy.relativeEntropy_normalize_checkedAnswerRegister_le C
    p (coin η) PMF.pure w (hw.symm ▸ hη)
  simpa only [hw, hc, Nat.cast_ofNat] using h

open Cslib.Probability.PMF (conditionalSnd pi)
open Cslib.Quantum (IsDensityMatrix POVM bell classicalQuantumMarginal mutualInformation norm_bell)

/-- Alice reports a constant and Bob measures a Bell pair in the computational basis. Bob's
input determines whether he flips the reported bit. At fixed checked answers, the two questions
therefore select different basis states in Alice's reduced register. -/
private noncomputable def steeringStrategy :
    QuantumStrategy Unit Bool (Fin 1 → Bool) (Fin 1 → Bool) Bool Bool where
  state := bell
  norm_state := norm_bell
  alice _ := POVM.const (fun _ => false)
  bob y := (POVM.basis : POVM Bool Bool).map (fun b _ => if y then !b else b)

/-- A fixed reported answer selects opposite computational-basis projectors at the two
questions. -/
example (y b : Bool) :
    (steeringStrategy.bob y).effect (fun _ => b) =
      Matrix.single (if y then !b else b) (if y then !b else b) 1 := by
  classical
  simp only [steeringStrategy, POVM.map_effect, Finset.sum_filter, Fintype.sum_bool,
    POVM.basis_effect]
  cases y <;> cases b <;> simp [funext_iff]

/-- The one-bit test keeps the supported block characterization and density conditions on an
entangled two-qubit state. -/
example (μ : PMF Bool) :
    let C : Finset (Fin 1) := {0}
    let p (_ : Unit) := PMF.pure ()
    let r := PMF.pure ()
    let s (_ : Unit) (_ : Fin 1) := μ
    let q (_ : Unit) (y : Fin 1 → Bool) := PMF.pure (y 0)
    let W (_ : Unit) : Set ((C → Bool) × (C → Bool)) := Set.univ
    let P := steeringStrategy.checkedWinTranscriptLaw C (fun _ : Fin 1 => Bool) p r s q W (by
      simp only [W, Set.mem_univ, Set.ofPred_true]
      rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)]
      norm_num)
    ∃ ρ : (Unit × ((C → Bool) × (C → Bool))) × (Fin 1 → Bool) → Matrix Bool Bool ℂ,
      (∀ z, IsDensityMatrix (ρ z)) ∧
      (∀ (a b : C → Bool) (y : Fin 1 → Bool),
        (((), a, b), y) ∈ P.support →
        ρ (((), a, b), y) = normalizeDensity (partialTraceRight (pureState
          (steeringStrategy.averagedCheckedVector C (p ()) (q () y) a b)))) ∧
      (∑ t, (((P.map Prod.fst) t).toReal : WithTop ℝ) *
        mutualInformation (classicalQuantumMarginal (conditionalSnd P t)
          (fun y => ρ (t, y)) (fun y => y 0))) ≤ (Real.log 4 : WithTop ℝ) := by
  dsimp only
  let C : Finset (Fin 1) := {0}
  let p (_ : Unit) := PMF.pure ()
  let r := PMF.pure ()
  let s (_ : Unit) (_ : Fin 1) := μ
  let q (_ : Unit) (y : Fin 1 → Bool) := PMF.pure (y 0)
  let W (_ : Unit) : Set ((C → Bool) × (C → Bool)) := Set.univ
  obtain ⟨ρ, hρ, hblock, h⟩ := steeringStrategy.exists_checkedWin_coordinateInformation_le C
    (fun _ : Fin 1 => Bool) p r s q W (by
      simp only [W, Set.mem_univ, Set.ofPred_true]
      rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)]
      norm_num)
  have hc : Fintype.card ((C → Bool) × (C → Bool)) = 4 := by simp [Fintype.card_prod, C]
  refine ⟨ρ, hρ, hblock (), ?_⟩
  have hb := h.trans (show _ ≤ (Real.log 4 : WithTop ℝ) by
    simp only [W, Set.mem_univ, Set.ofPred_true]
    rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _),
      hc, Nat.cast_ofNat, ENNReal.toReal_one, Real.log_one, sub_zero])
  simpa only [Fin.sum_univ_one] using hb

/-- Independent play gives the lower end of the interval for repeated CHSH. -/
example (n : ℕ) : (Real.cos (π / 8) ^ 2) ^ n ≤ (chsh.pow n).quantumValue := by
  rw [← quantumValue_chsh]
  exact chsh.pow_quantumValue_le_quantumValue_pow n
