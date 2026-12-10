/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Interactive.AuxZK
import CslibFrontier.Computability.Interactive.Sequential
import CslibFrontier.Computability.Interactive.Sumcheck
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontierTests.EfficientSimulators
import CslibFrontierTests.InteractiveKnowledgeSound
import CslibFrontierTests.UnboundedSimulators

/-!
# Tests for sequential composition, auxiliary-input ZK, and product composition

* Non-vacuous one-challenge reduction `coinStep` exercising `RbrSound`, `append`, and `iterate`.
* Malicious-verifier `UnboundedAuxZK` vs `EfficientAuxHVZK` separation on `sendWitnessDL`,
  negative two-witness `AuxHVZK` witness, and `seqProd` on `sendWitness` and `Sumcheck.round`.
-/

namespace CslibFrontierTests.InteractiveReduction

open Cslib Cslib.Interactive Spec Probability Turing.MultiTapeTM Crypto
open CslibFrontierTests.InteractiveKnowledgeSound
open CslibFrontierTests.UnboundedSimulators
open CslibFrontierTests.EfficientSimulators
open scoped ENNReal NNReal

/-! ### Part 1: One-challenge sequential reduction (`coinStep`) -/

private abbrev coinSpec : Spec := [.verifier Bool]
private def coinRel : Bool → Unit → Prop := fun x _ => x = true

private noncomputable def coinStep :
    Reduction OracleSpec.empty OracleSpec.empty coinSpec Bool Unit Bool Unit where
  prover x _ := pure (show Bool → ProbOracleComp OracleSpec.empty (Bool × Unit) from
    fun c => pure (x || c, ()))
  verifier :=
    { samplers := (ProbComp.uniform Bool, ())
      decide := fun x c => pure (some (x || c.1)) }

private theorem coinStep_complete : coinStep.Complete World.plain coinRel coinRel 0 := by
  rintro x ⟨⟩ (rfl : x = true)
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp [coinStep, runStrategy, Verifier.outputOn, coinRel]
  rfl

private theorem coinStep_rbrSound :
    coinStep.verifier.RbrSound (language coinRel) (language coinRel) ((1 / 2 : ℝ≥0∞), ()) := by
  refine ⟨fun x p => match p with
      | none => x = true
      | some (c, ()) => (x || c) = true,
    fun x hx hS => hx ⟨(), hS⟩, fun x => ⟨fun hx => ?_, fun c hS ⟨x', ⟨⟨⟩, hx'⟩, hout⟩ => ?_⟩⟩
  · have hset : {c : Bool | (x || c) = true} = {true} := by
      ext c; cases x <;> cases c <;> simp_all
    change (ProbComp.eval (ProbComp.uniform Bool)).toOuterMeasure {c | (x || c) = true} ≤ 1 / 2
    rw [hset, ProbComp.eval_uniform, Probability.PMF.toOuterMeasure_uniformOfFintype]
    have hcard : (Finset.univ.filter (· ∈ ({true} : Set Bool))).card = 1 := by decide
    rw [hcard, Fintype.card_bool]; simp
  · simp only [Verifier.outputOn, coinStep] at hout
    exact hS ((Option.some.inj hout).trans hx')

example :
    (coinStep.append coinStep).verifier.Sound (oP := OracleSpec.empty) World.plain
      (language coinRel) (language coinRel) (1 / 2 + 1 / 2) ∧
    ∀ k : ℕ, (Reduction.iterate (s := fun _ => coinSpec) (S := fun _ => Bool) (W := fun _ => Unit)
      (fun _ => coinStep) k).Complete World.plain coinRel coinRel 0 := by
  refine ⟨?_, fun k => by
    simpa using Reduction.Complete.iterate (rel := fun _ => coinRel) (ε := fun _ => 0) k
      fun _ _ => coinStep_complete⟩
  have h := (coinStep_rbrSound.append coinStep_rbrSound).sound
  simp only [PerChallenge.sum_append, PerChallenge.sum, add_zero] at h
  exact h

/-! ### Part 2: Auxiliary-input ZK and malicious-verifier ZK separations -/

abbrev eqRel (x w : List Bool) : Prop := w = x

theorem perfectHVZK_sendWitness_eqRel :
    (sendWitness eqRel).PerfectHVZK eqRel (fun x => pure (x, ())) := by
  intro x w hxw
  rw [Reduction.honestTranscript, sendWitness_transcript, hxw, ProbComp.eval_pure]

noncomputable def simMaliciousSendWitness {Aux View : Type}
    (Vstar : List Bool → Aux →
      ProbOracleComp OracleSpec.empty
        (VerifierStrategy (ProbOracleComp OracleSpec.empty) (witnessSpec (List Bool)) View))
    (x : List Bool) (z : Aux) : ProbComp View :=
  closeProgram do
    let v ← Vstar x z
    let v' ← v x
    v'

theorem unboundedAuxZK_sendWitness_eqRel {Aux View : Type} :
    (sendWitness eqRel).UnboundedAuxZK eqRel
      (simMaliciousSendWitness (Aux := Aux) (View := View)) (fun _ _ => 0) := by
  intro Vstar x w z hxw
  rw [simMaliciousSendWitness, eval_closeProgram, Reduction.viewOf, hxw]
  have heq :
      (plainLaw do
        let p ← (sendWitness eqRel).prover x x
        let v ← Vstar x z
        let r ← runAgainst (witnessSpec (List Bool)) p v
        return r.2.2) =
      (plainLaw do
        let v ← Vstar x z
        let v' ← v x
        v') := by
    simp [sendWitness, runAgainst, plainLaw_bind]
  rw [heq]
  exact CloseTo.refl _

/-- Negative witness for `AuxHVZK`: revealing a 2-witness bit cannot be simulated with `2ε < 1`. -/
theorem not_auxHVZK_sendWitness_twoWitness {Aux : Type} (z₀ : Aux)
    (Sim : Unit → Aux → ProbComp (Transcript (witnessSpec Bool)))
    {ε : Unit → Aux → ℝ≥0∞} (hε : 2 * ε () z₀ < 1) :
    ¬ (sendWitness fun (_ : Unit) (_ : Bool) => True).AuxHVZK (fun _ _ => True) Sim ε :=
  fun h => not_sendWitness_hvzk (fun x => Sim x z₀) hε (h.hvzk z₀ fun _ => le_rfl)

theorem efficientHVZK_sendWitness_eqRel :
    Reduction.EfficientHVZK (fun _ : ℕ => sendWitness eqRel)
      (fun _ => eqRel) wordEncoding (fun _ x => pure (x, ())) (fun _ => 0) (fun _ => 0) where
  hvzk _ := perfectHVZK_sendWitness_eqRel.hvzk
  realized := ⟨fun p => pure p.2, (ComputableInPolyTime.snd _ _).isPPTOn, fun _ x => by
    rw [ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map]
    exact CloseTo.refl (PMF.pure x)⟩

/-- Unbounded malicious-verifier ZK holds for `sendWitnessDL` via an unbounded discrete-log
simulator, separating `UnboundedAuxZK` from `EfficientAuxHVZK` below. -/
example {F : PrimeOrderGroupFamily} (i : ℕ × F.Desc) {Aux View : Type} :
    (sendWitnessDL F i).UnboundedAuxZK (dlStmtRel F i)
      (fun (Vstar : F.Carrier i.2 → Aux → ProbOracleComp OracleSpec.empty
          (VerifierStrategy (ProbOracleComp OracleSpec.empty)
            (witnessSpec (ZMod (F.order i.2))) View)) u z =>
        closeProgram do
          let v ← Vstar u z
          let v' ← v (dlRel_total i u).choose
          v') (fun _ _ => 0) := by
  intro Vstar u w z huw
  have hchoose : (dlRel_total i u).choose = w :=
    dlRel_unique i (dlRel_total i u).choose_spec huw
  dsimp only
  rw [hchoose, eval_closeProgram, Reduction.viewOf]
  have heq :
      (plainLaw do
        let p ← (sendWitnessDL F i).prover u w
        let v ← Vstar u z
        let r ← runAgainst (witnessSpec (ZMod (F.order i.2))) p v
        return r.2.2) =
      (plainLaw do
        let v ← Vstar u z
        let v' ← v w
        v') := by
    simp [sendWitnessDL, sendWitness, runAgainst, plainLaw_bind]
  rw [heq]
  exact CloseTo.refl _

/-- Negative witness for `EfficientAuxHVZK` under the discrete-logarithm assumption. -/
theorem not_efficientAuxHVZK_sendWitnessDL {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDL : F.DiscreteLog setup)
    (Sim : ∀ i : ℕ × F.Desc, F.Carrier i.2 → Unit →
      ProbComp (Transcript (witnessSpec (ZMod (F.order i.2)))))
    {ε δ : ℕ × F.Desc → ℝ≥0∞} (hεδ : ∀ i, ε i + δ i ≤ 1 / 2) :
    ¬ Reduction.EfficientAuxHVZK (sendWitnessDL F) (dlStmtRel F) (sendWitnessDLEncoding F)
      (fun _ => encUnit) Sim ε δ := by
  intro h
  refine not_efficientHVZK_sendWitnessDL hDL (fun i x => Sim i x ()) hεδ ?_
  refine ⟨fun i => (h.auxHVZK i).hvzk () fun _ => le_rfl, ?_⟩
  obtain ⟨program, hppt, hreal⟩ := h.realized
  refine ⟨fun p => program (p.1, p.2, encUnit ()), ?_, fun i x => hreal i x ()⟩
  exact hppt.preprocess
    (prepare := fun p : (ℕ × F.Desc) × List Bool => (p.1, p.2, encUnit ())) (by fun_prop)

/-! ### Part 3: Product composition (`seqProd`) -/

noncomputable abbrev sendWitnessProd {X₁ W₁ X₂ W₂ : Type}
    (rel₁ : X₁ → W₁ → Prop) (rel₂ : X₂ → W₂ → Prop)
    [∀ x₁ w₁, Decidable (rel₁ x₁ w₁)] [∀ x₂ w₂, Decidable (rel₂ x₂ w₂)] :
    Reduction OracleSpec.empty OracleSpec.empty
      (witnessSpec W₁ ++ witnessSpec W₂) (X₁ × X₂) (W₁ × W₂) (Unit × Unit) (Unit × Unit) :=
  (sendWitness rel₁).seqProd (sendWitness rel₂)

example {X₁ W₁ X₂ W₂ : Type} (rel₁ : X₁ → W₁ → Prop) (rel₂ : X₂ → W₂ → Prop)
    [∀ x₁ w₁, Decidable (rel₁ x₁ w₁)] [∀ x₂ w₂, Decidable (rel₂ x₂ w₂)] :
    (sendWitnessProd rel₁ rel₂).Complete World.plain
      (relProd rel₁ rel₂) (relProd Accept Accept) 0 ∧
    (sendWitnessProd rel₁ rel₂).verifier.KnowledgeSound
      (relProd rel₁ rel₂) (relProd Accept Accept)
      (Verifier.extractSeqProd (fun _ (τ₁ : Transcript (witnessSpec W₁)) _ => τ₁.1)
        (fun _ (τ₂ : Transcript (witnessSpec W₂)) _ => τ₂.1)) 0 :=
  ⟨(sendWitness_complete rel₁).seqProd_zero (sendWitness_complete rel₂),
   by simpa using (sendWitness_knowledgeSound rel₁).seqProd (sendWitness_knowledgeSound rel₂)⟩

example {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (d₁ d₂ : ℕ) (P₁ P₂ : MvPolynomial (Fin n) F)
    (hP₁ : ∀ j, P₁.degreeOf j ≤ d₁) (hP₂ : ∀ j, P₂.degreeOf j ≤ d₂) {i : ℕ} (hi : i < n) :
    ((Sumcheck.round d₁ P₁ i).verifier.seqProd (Sumcheck.round d₂ P₂ i).verifier).Sound
      (oP := OracleSpec.empty) World.plain
      (language (relProd (Sumcheck.rel P₁ i) (Sumcheck.rel P₂ i)))
      (language (relProd (Sumcheck.rel P₁ (i + 1)) (Sumcheck.rel P₂ (i + 1))))
      (max ((d₁ : ℝ≥0∞) / Fintype.card F) ((d₂ : ℝ≥0∞) / Fintype.card F)) := by
  rw [language_relProd, language_relProd]
  have hs₁ : (Sumcheck.round d₁ P₁ i).verifier.Sound (oP := OracleSpec.empty) World.plain
      (language (Sumcheck.rel P₁ i)) (language (Sumcheck.rel P₁ (i + 1)))
      ((d₁ : ℝ≥0∞) / Fintype.card F) := by
    simpa [PerChallenge.sum] using (Sumcheck.round_rbrSound d₁ P₁ hP₁ hi).sound
  have hs₂ : (Sumcheck.round d₂ P₂ i).verifier.Sound (oP := OracleSpec.empty) World.plain
      (language (Sumcheck.rel P₂ i)) (language (Sumcheck.rel P₂ (i + 1)))
      ((d₂ : ℝ≥0∞) / Fintype.card F) := by
    simpa [PerChallenge.sum] using (Sumcheck.round_rbrSound d₂ P₂ hP₂ hi).sound
  exact hs₁.seqProd hs₂

end CslibFrontierTests.InteractiveReduction
