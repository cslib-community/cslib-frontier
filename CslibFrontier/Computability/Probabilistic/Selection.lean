/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Selection
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict PPT empirical selection

Candidate selection composes an efficient indexed trial with polynomial candidate and repetition
counts. The common adaptive-loop certificate charges for both indices and the running success
count. Their bounds hold on every execution, independently of the statistical accuracy theorem.

## Main results

* `Cslib.Probability.IsPPTOn.selectBest`: certify a complete indexed search.
* `Cslib.Probability.IsPPTOn.selectFrom`: charge the input list, lookup and validation.
* `Cslib.Probability.IsPPTOn.sampleBest`: compose candidate generation and selection.

## References

Adapted from the cslib `crypto` branch at `5ff69ca93402e7c947208dc56396d6d86203ccd8`.
-/

public section

namespace Cslib.Probability

open Turing.MultiTapeTM

/-- Selecting among polynomially many efficient tests using polynomially many trials is strict
PPT. The test may capture the complete original input. -/
@[program_certificate]
theorem IsPPTOn.selectBest {α : Type} {input : α ↪ List Bool}
    {count trials : α → ℕ} {test : α → ℕ → ProbComp Bool}
    (htest : IsPPTOn (encProd input encUnary) encBool (fun pair => test pair.1 pair.2))
    (hcount : ComputableInPolyTime count input encUnary)
    (htrials : ComputableInPolyTime trials input encUnary) :
    IsPPTOn input encUnary (fun a => OracleComp.selectBest (count a) (trials a) (test a)) := by
  let stateEncoding := encProd encUnary (encProd encUnary encUnary)
  have hstep : IsPPTOn (encProd input stateEncoding) stateEncoding
      (fun pair => OracleComp.selectStep (trials pair.1) (test pair.1) pair.2) := by
    have _ := (htest.preprocess (input := encProd input stateEncoding)
      (prepare := fun p : α × (ℕ × ℕ × ℕ) => (p.1, p.2.1))
      (by realize_ppt [stateEncoding])).countTrue (count := fun p => trials p.1) (by realize_ppt)
    realize_ppt [OracleComp.selectStep, OracleComp.selectUpdate, stateEncoding]
  have _ := (IsPPTOn.iterateWith_spec
    (stateEncoding := stateEncoding) (initial := fun _ => (0, 0, 0))
    (step := fun a s => OracleComp.selectStep (trials a) (test a) s)
    hcount (by realize_ppt) hstep
    (fun a i state => state.1 = i ∧ state.2.1 ≤ i ∧ state.2.2 ≤ trials a)
    (by simp) (fun a i ⟨next, best, count⟩ _ hstate ⟨next', best', count'⟩ hnext =>
      ProbComp.selectStep_bounded (trials a) (test a) i next best count hstate next' best' count'
        hnext)
    (size := fun a => 4 * count a + trials a + 2)
    (ComputableInPolyTime.polyBounded (by realize_ppt)) (by
      intro a i state hi hstate
      dsimp only [stateEncoding]
      enc_len)).1
  realize_ppt [OracleComp.selectBest]

/-- Selecting from an efficiently computed list charges for the whole list and each test. -/
@[program_certificate]
theorem IsPPTOn.selectFrom {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {values : α → List β} {trials : α → ℕ} {test : α → β → ProbComp Bool} (fallback : β)
    (hvalues : ComputableInPolyTime values input (encList output))
    (htrials : ComputableInPolyTime trials input encUnary)
    (htest : IsPPTOn (encProd input output) encBool (fun pair => test pair.1 pair.2)) :
    IsPPTOn input output
      (fun a => OracleComp.selectFrom (values a) (trials a) (test a) fallback) := by
  have _ := IsPPTOn.selectBest (count := fun a => (values a).length)
    (test := fun a idx => test a ((values a)[idx]?.getD fallback))
    (htest.preprocess (input := encProd input encUnary)
      (prepare := fun p : α × ℕ => (p.1, ((values p.1)[p.2]?).getD fallback))
      (by realize_ppt))
    (by realize_ppt) htrials
  realize_ppt [OracleComp.selectFrom]

/-- Sampling a polynomial candidate pool and selecting empirically is a uniform strict PPT
program. Both the generator and the validation test may capture the original input. -/
@[program_certificate]
theorem IsPPTOn.sampleBest {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {source : α → ProbComp β} {test : α → β → ProbComp Bool} {count trials : α → ℕ}
    (fallback : β) (hsource : IsPPTOn input output source)
    (htest : IsPPTOn (encProd input output) encBool (fun pair => test pair.1 pair.2))
    (hcount : ComputableInPolyTime count input encUnary)
    (htrials : ComputableInPolyTime trials input encUnary) :
    IsPPTOn input output (fun a =>
      OracleComp.sampleBest (count a) (trials a) (source a) (test a) fallback) := by
  have _ := IsPPTOn.selectFrom (input := encProd input (encList output))
    (values := Prod.snd) (trials := fun p => trials p.1) (test := fun p => test p.1) fallback
    (by realize_ppt) (by realize_ppt)
    (htest.preprocess (prepare := fun p : (α × List β) × β => (p.1.1, p.2)) (by realize_ppt))
  realize_ppt [OracleComp.sampleBest]

end Cslib.Probability
