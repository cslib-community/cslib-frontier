/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.PSPACE.FirstOrder

/-!
# Tests for polynomial-space evaluation of ordered FO(PFP)

Exercises `PFP.ModelChecker.eval`, `modelChecker`, `eval_eq_true_iff`,
`computableInPolySpace_modelChecker`, and `PFPDefinable.encodedLanguage_mem_PSPACE` on concrete
non-monotone stabilizing and oscillating FO(PFP) formulas and malformed/undersized inputs.
-/

public section

open FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Complexity Turing.MultiTapeTM

namespace CslibFrontierTests.Computability.Complexity.Classes.PSPACE.FirstOrder

/-- Empty vocabulary for `Language.empty`. -/
@[expose] def emptyVocab : Vocabulary Language.empty where
  count := 0
  symbol := Equiv.equivOfIsEmpty _ _

/-- Non-monotone oscillating FO(PFP) sentence: `R(x) := ¬ R(x)` evaluated at `0`. -/
@[expose] def oscFormula : PFP.Formula (Ordered.language Language.empty) [] Empty :=
  PFP.pfp (k := 1) (.neg (.rel .here (fun _ => .var (.inr 0))))
    (fun _ => Ordered.zero Language.empty)

/-- Non-monotone stabilizing PFP body: `∅ ↦ univ`, nonempty `↦ {1}`. -/
@[expose] def nonMonoBody :
    PFP.Formula (Ordered.language Language.empty) [1] (Empty ⊕ Fin 1) :=
  .disj (.neg (.ex (.rel .here (fun _ => .var none))))
    (.ofFO ((Term.var (.inr 0)).equal (Ordered.one Language.empty)))

/-- Non-monotone stabilizing PFP evaluated at `1`, genuinely outside positive `LFP.policy`. -/
@[expose] def nonMonoAtOne : PFP.Formula (Ordered.language Language.empty) [] Empty :=
  PFP.pfp nonMonoBody (fun _ => Ordered.one Language.empty)

/-- `nonMonoAtOne` fails `LFP.policy` while passing `PFP.policy`, and `modelChecker` rejects
undersized/malformed inputs and evaluates oscillating vs stabilizing non-monotone PFP. -/
theorem modelChecker_concrete_cases :
    nonMonoAtOne.wellFormed LFP.policy = false ∧
      nonMonoAtOne.wellFormed PFP.policy = true ∧
      PFP.ModelChecker.modelChecker emptyVocab (.ofFO ⊤) (1, []) = false ∧
      PFP.ModelChecker.modelChecker emptyVocab (.ofFO ⊤) (2, [ [true] ]) = false ∧
      PFP.ModelChecker.modelChecker emptyVocab oscFormula (2, []) = false ∧
      PFP.ModelChecker.modelChecker emptyVocab
        (PFP.pfp nonMonoBody (fun _ => Ordered.zero Language.empty)) (2, []) = false ∧
      PFP.ModelChecker.modelChecker emptyVocab nonMonoAtOne (2, []) = true := by
  decide

/-- Agreement between `PFP.ModelChecker.eval` and `PFP.interpretation` on `nonMonoAtOne`. -/
theorem nonMonoAtOne_realize_sizeTwo :
    letI := emptyVocab.decode (2, [])
    letI : Fact (2 ≤ (2, ([] : List (List Bool))).1) := ⟨le_rfl⟩
    nonMonoAtOne.Realize (M := Fin 2) PFP.interpretation ScopedEnv.empty Empty.elim := by
  have heval := PFP.ModelChecker.eval_eq_true_iff emptyVocab (a := (2, [])) le_rfl
    nonMonoAtOne [] Empty.elim
  have hrels : @LFP.ModelChecker.relations [] 2 [] = ScopedEnv.empty := by ext k r; exact nomatch r
  have hempty : (fun x : Empty => (Empty.elim x : Fin 2).val) = Empty.elim := Subsingleton.elim _ _
  rw [hrels, hempty] at heval
  exact heval.mp (by decide)

/-- The non-monotone PFP query defined by `nonMonoAtOne` lies in `PSPACE`, with a native
polynomial-space certificate for its sentence decider. -/
theorem nonMonoAtOne_mem_PSPACE :
    let K : Ordered.Query Language.empty :=
      {M | nonMonoAtOne.Realize (M := M) PFP.interpretation ScopedEnv.empty Empty.elim}
    K.encodedLanguage emptyVocab ∈ PSPACE encStructure ∧
      ComputableInPolySpace (PFP.ModelChecker.modelChecker emptyVocab nonMonoAtOne)
        encStructure encBool :=
  ⟨Ordered.PFPDefinable.encodedLanguage_mem_PSPACE emptyVocab ⟨nonMonoAtOne, fun _ => Iff.rfl⟩,
    PFP.ModelChecker.computableInPolySpace_modelChecker emptyVocab nonMonoAtOne⟩

end CslibFrontierTests.Computability.Complexity.Classes.PSPACE.FirstOrder
