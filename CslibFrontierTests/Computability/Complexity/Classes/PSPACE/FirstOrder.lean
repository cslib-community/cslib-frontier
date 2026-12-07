/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.PSPACE.FirstOrder

/-!
# Tests for polynomial-space evaluation of ordered FO(PFP)

Exercises `PFP.ModelChecker.eval`, `modelChecker`, `eval_eq_true_iff`,
`computableInPolySpace_modelChecker`, and `PFPDefinable.encodedLanguage_mem_PSPACE` on concrete
non-monotone stabilizing and oscillating FO(PFP) formulas and malformed/undersized inputs.
-/

open FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Complexity Turing.MultiTapeTM

namespace CslibFrontierTests.Computability.Complexity.Classes.PSPACE.FirstOrder

/-- Concrete non-monotone stabilizing vs. oscillating FO(PFP) evaluation, LFP/PFP policy
separation, malformed/undersized input rejection, exact realization agreement, and `PSPACE`
membership. -/
example :
    let emptyVocab : Vocabulary Language.empty :=
      { count := 0, symbol := Equiv.equivOfIsEmpty _ _ }
    let oscFormula : PFP.Formula (Ordered.language Language.empty) [] Empty :=
      PFP.pfp (k := 1) (.neg (.rel .here (fun _ => .var (.inr 0))))
        (fun _ => Ordered.zero Language.empty)
    let nonMonoBody : PFP.Formula (Ordered.language Language.empty) [1] (Empty ⊕ Fin 1) :=
      .disj (.neg (.ex (.rel .here (fun _ => .var none))))
        (.ofFO ((Term.var (.inr 0)).equal (Ordered.one Language.empty)))
    let nonMonoAtOne : PFP.Formula (Ordered.language Language.empty) [] Empty :=
      PFP.pfp nonMonoBody (fun _ => Ordered.one Language.empty)
    nonMonoAtOne.wellFormed LFP.policy = false ∧
      nonMonoAtOne.wellFormed PFP.policy = true ∧
      PFP.ModelChecker.modelChecker emptyVocab (.ofFO ⊤) (1, []) = false ∧
      PFP.ModelChecker.modelChecker emptyVocab (.ofFO ⊤) (2, [ [true] ]) = false ∧
      PFP.ModelChecker.modelChecker emptyVocab oscFormula (2, []) = false ∧
      PFP.ModelChecker.modelChecker emptyVocab
        (PFP.pfp nonMonoBody (fun _ => Ordered.zero Language.empty)) (2, []) = false ∧
      PFP.ModelChecker.modelChecker emptyVocab nonMonoAtOne (2, []) = true ∧
      (letI := emptyVocab.decode (2, [])
       letI : Fact (2 ≤ (2, ([] : List (List Bool))).1) := ⟨le_rfl⟩
       nonMonoAtOne.Realize (M := Fin 2) PFP.interpretation ScopedEnv.empty Empty.elim) ∧
      Ordered.Query.encodedLanguage
        ({M | nonMonoAtOne.Realize (M := M) PFP.interpretation ScopedEnv.empty Empty.elim} :
          Ordered.Query Language.empty) emptyVocab ∈ PSPACE encStructure ∧
      ComputableInPolySpace (PFP.ModelChecker.modelChecker emptyVocab nonMonoAtOne)
        encStructure encBool := by
  intro emptyVocab oscFormula nonMonoBody nonMonoAtOne
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_,
    Ordered.PFPDefinable.encodedLanguage_mem_PSPACE emptyVocab
      (K := {M | nonMonoAtOne.Realize (M := M) PFP.interpretation ScopedEnv.empty Empty.elim})
      ⟨nonMonoAtOne, fun _ => Iff.rfl⟩,
    PFP.ModelChecker.computableInPolySpace_modelChecker emptyVocab nonMonoAtOne⟩
  have heval := PFP.ModelChecker.eval_eq_true_iff emptyVocab (a := (2, [])) le_rfl
    nonMonoAtOne [] Empty.elim
  have hrels : @LFP.ModelChecker.relations [] 2 [] = ScopedEnv.empty := by ext k r; exact nomatch r
  have hempty : (fun x : Empty => (Empty.elim x : Fin 2).val) = Empty.elim := Subsingleton.elim _ _
  rw [hrels, hempty] at heval
  exact heval.mp (by decide)

end CslibFrontierTests.Computability.Complexity.Classes.PSPACE.FirstOrder
