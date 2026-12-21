/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Interactive.Sequential
import CslibFrontier.Probability.PMF.Uniform

/-!
# Tests for interactive reductions

A one-challenge reduction `coinStep` on Boolean claims: the verifier sends a fair coin `c` and
outputs the claim `x || c`. It reduces the claim "`x` is `true`" to itself, is perfectly complete,
and is round-by-round sound with error `1 / 2`, since a false claim survives only when `c` is
`true`. Its iterations exercise sequential composition with nonzero errors, so the composition
and iteration theorems are applied to satisfiable hypotheses.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Interactive

open Cslib Cslib.Interactive Spec
open scoped ENNReal

/-- One round: a public fair coin. -/
abbrev coinSpec : Spec := [.verifier Bool]

/-- The claim that the Boolean statement is `true`; there is no witness. -/
def rel : Bool → Unit → Prop := fun x _ => x = true

/-- The verifier sends a fair coin `c` and both parties continue with the claim `x || c`. -/
noncomputable def coinStep :
    Reduction OracleSpec.empty OracleSpec.empty coinSpec Bool Unit Bool Unit where
  prover x _ := pure (show Bool → ProbOracleComp OracleSpec.empty (Bool × Unit) from
    fun c => pure (x || c, ()))
  verifier :=
    { samplers := (ProbComp.uniform Bool, ())
      decide := fun x c => pure (some (x || c.1)) }

/-- The coin round is perfectly complete. -/
theorem coinStep_complete : coinStep.Complete World.plain rel rel 0 := by
  rintro x ⟨⟩ (rfl : x = true)
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  have hpure : (pure (some true) : Id (Option Bool)) = some true := rfl
  simp only [coinStep, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample, PMF.pure_bind,
    PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply, Set.mem_preimage,
    Set.mem_ofPred_eq, Verifier.outputOn, OracleComp.interpret_pure, rel, Bool.true_or, hpure,
    and_self, not_true_eq_false, ↓reduceIte, mul_zero, tsum_zero, le_refl]

/-- The coin round is round-by-round sound with error `1 / 2`. -/
theorem coinStep_rbrSound :
    coinStep.verifier.RbrSound (language rel) (language rel) ((1 / 2 : ℝ≥0∞), ()) := by
  refine ⟨fun x p => match p with
      | none => x = true
      | some (c, ()) => (x || c) = true,
    fun x hx hS => hx ⟨(), hS⟩, fun x => ⟨fun hx => ?_, fun c hS ⟨x', ⟨⟨⟩, hx'⟩, hout⟩ => ?_⟩⟩
  · have hset : {c : Bool | (x || c) = true} = {true} := by
      ext c
      cases x <;> cases c <;> simp_all
    change (ProbComp.eval (ProbComp.uniform Bool)).toOuterMeasure {c | (x || c) = true} ≤ 1 / 2
    rw [hset, ProbComp.eval_uniform, Probability.PMF.toOuterMeasure_uniformOfFintype]
    have hcard : (Finset.univ.filter (· ∈ ({true} : Set Bool))).card = 1 := by decide
    rw [hcard, Fintype.card_bool]
    simp
  · simp only [Verifier.outputOn, coinStep] at hout
    exact hS ((Option.some.inj hout).trans hx')

/-- The coin round is sound with error `1 / 2`, by round-by-round soundness. -/
theorem coinStep_sound :
    coinStep.verifier.Sound (oP := OracleSpec.empty) World.plain (language rel) (language rel)
      (1 / 2) := by
  simpa [PerChallenge.sum] using coinStep_rbrSound.sound

/-- Two coin rounds in sequence are complete, by composition. -/
example : (coinStep.append coinStep).Complete World.plain rel rel 0 := by
  simpa using coinStep_complete.append coinStep_complete

/-- Two coin rounds in sequence are sound with error `1`, by composition of round-by-round
soundness; the composed errors are concatenated. -/
example :
    (coinStep.append coinStep).verifier.Sound (oP := OracleSpec.empty) World.plain (language rel)
      (language rel) (1 / 2 + 1 / 2) := by
  have h := (coinStep_rbrSound.append coinStep_rbrSound).sound
  simp only [PerChallenge.sum_append, PerChallenge.sum, add_zero] at h
  exact h

/-- Iterated coin rounds are complete, by iterated composition. -/
example (k : ℕ) :
    (Reduction.iterate (s := fun _ => coinSpec) (S := fun _ => Bool) (W := fun _ => Unit)
      (fun _ => coinStep) k).Complete World.plain rel rel 0 := by
  simpa using Reduction.Complete.iterate (rel := fun _ => rel) (ε := fun _ => 0) k
    fun _ _ => coinStep_complete

/-- `Verifier.execute` in `World.plain` populates `Execution.transcript`, `Execution.output`, and
`Execution.result` from the strategy run and verifier decision, and projecting
`Execution.transcript` recovers the coin transcript law. -/
example (x : Bool) :
    World.plain.eval (coinStep.verifier.execute (oP := OracleSpec.empty) x (coinStep.prover x ())) =
      (ProbComp.eval (ProbComp.uniform Bool)).map
        (fun c => { transcript := (c, ()), output := some (x || c), result := (x || c, ()) }) ∧
      (World.plain.eval (coinStep.run x ())).map Execution.transcript =
        (ProbComp.eval (ProbComp.uniform Bool)).map (·, ()) := by
  have hexec :
      World.plain.eval
          (coinStep.verifier.execute (oP := OracleSpec.empty) x (coinStep.prover x ())) =
        (ProbComp.eval (ProbComp.uniform Bool)).map fun c =>
          { transcript := (c, ()), output := some (x || c), result := (x || c, ()) } := by
    rw [World.plain_eval_execute]
    simp only [coinStep, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample, PMF.pure_bind,
      PMF.map_bind, PMF.pure_map, Verifier.outputOn]
    rfl
  refine ⟨hexec, ?_⟩
  rw [Reduction.run, hexec, PMF.map_comp]
  rfl

end CslibFrontierTests.Interactive
