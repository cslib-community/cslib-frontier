/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Problems.CNF
public import CslibFrontier.Logics.SecondOrder.Existential
import CslibFrontier.Tactic.FirstOrder.Simp

/-!
# SAT and 3SAT are existential second-order definable

A CNF structure is satisfiable when it satisfies the existential second-order sentence
`∃ S, ∀ c, ∃ x, (pos(c, x) ∧ S x) ∨ (neg(c, x) ∧ ¬ S x)` [Immerman, Chapter 7][Immerman1999].
Combined with the first-order definability of 3-CNF structures
(`Cslib.Logic.FO.cnf.definable_isThreeCNF`), both `Cslib.Logic.FO.cnf.SAT` and
`Cslib.Logic.FO.cnf.ThreeSAT` are existential second-order definable.

## Main definitions

* `Cslib.Logic.FO.cnf.posSym`, `Cslib.Logic.FO.cnf.negSym`, `Cslib.Logic.FO.cnf.trueSym`,
  `Cslib.Logic.FO.cnf.satMatrix`, `Cslib.Logic.FO.cnf.satSentence`: the defining existential
  second-order sentence for SAT.

## Main results

* `Cslib.Logic.FO.cnf.realize_satSentence`: semantics of `satSentence`.
* `Cslib.Logic.FO.cnf.definable_SAT`, `Cslib.Logic.FO.cnf.definable_ThreeSAT`: SAT and 3SAT are
  existential second-order definable.

## References

* [N. Immerman, *Descriptive Complexity*][Immerman1999], Section 7.1, Example 7.1.
-/

public section

universe w

namespace Cslib.Logic.FO.cnf

open FirstOrder Language Structure

/-- The symbol `pos` among those of the satisfiability sentence. -/
abbrev posSym : (cnf.sum (ESO.varLanguage fun _ : Unit => 1)).Relations 2 :=
  Sum.inl cnf.pos

/-- The symbol `neg` among those of the satisfiability sentence. -/
abbrev negSym : (cnf.sum (ESO.varLanguage fun _ : Unit => 1)).Relations 2 :=
  Sum.inl cnf.neg

/-- The relation variable `S` of the satisfiability sentence, the set of true variables. -/
abbrev trueSym : (cnf.sum (ESO.varLanguage fun _ : Unit => 1)).Relations 1 :=
  Sum.inr ⟨(), rfl⟩

/-- The first-order part of the satisfiability sentence:
`∀ c, ∃ x, (pos(c, x) ∧ S x) ∨ (neg(c, x) ∧ ¬ S x)`. -/
def satMatrix : (cnf.sum (ESO.varLanguage fun _ : Unit => 1)).Sentence :=
  ∀' ∃' ((posSym.boundedFormula₂ &0 &1 ⊓ trueSym.boundedFormula₁ &1) ⊔
    (negSym.boundedFormula₂ &0 &1 ⊓ ∼(trueSym.boundedFormula₁ &1)))

/-- The **satisfiability sentence** `∃ S, ∀ c, ∃ x, (pos(c, x) ∧ S x) ∨ (neg(c, x) ∧ ¬ S x)`. -/
def satSentence : ESO.Sentence cnf :=
  ⟨Unit, fun _ => 1, satMatrix⟩

variable {M : Type*} [cnf.Structure M]

private theorem relMap_posSym (R : Unit → Set (Fin 1 → M)) (x : Fin 2 → M) :
    @RelMap _ M (@sumStructure _ _ M _ (ESO.varLanguage.structure R)) 2 posSym x ↔
      RelMap cnf.pos x :=
  Iff.rfl

private theorem relMap_negSym (R : Unit → Set (Fin 1 → M)) (x : Fin 2 → M) :
    @RelMap _ M (@sumStructure _ _ M _ (ESO.varLanguage.structure R)) 2 negSym x ↔
      RelMap cnf.neg x :=
  Iff.rfl

private theorem relMap_trueSym (R : Unit → Set (Fin 1 → M)) (x : Fin 1 → M) :
    @RelMap _ M (@sumStructure _ _ M _ (ESO.varLanguage.structure R)) 1 trueSym x ↔ x ∈ R () :=
  Iff.rfl

private theorem realize_satMatrix (R : Unit → Set (Fin 1 → M)) :
    (letI := ESO.varLanguage.structure (arity := fun _ : Unit => 1) R; M ⊨ satMatrix) ↔
      Satisfies fun x => ![x] ∈ R () := by
  let _ := ESO.varLanguage.structure (arity := fun _ : Unit => 1) R
  fo_simp [satMatrix, relMap_posSym, relMap_negSym, relMap_trueSym, Satisfies, ClauseSatisfied]

/-- The satisfiability sentence holds exactly in the satisfiable CNF structures. -/
theorem realize_satSentence : satSentence.Realize M ↔ Satisfiable M := by
  change (∃ R : Unit → Set (Fin 1 → M),
    letI := ESO.varLanguage.structure (arity := fun _ : Unit => 1) R; M ⊨ satMatrix) ↔ _
  simp only [realize_satMatrix]
  exact ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨A, hA⟩ => ⟨fun _ => {v | A (v 0)}, by simpa using hA⟩⟩

/-- **SAT is existential second-order definable.** -/
theorem definable_SAT : ESO.Definable SAT.{w} :=
  ⟨satSentence, fun _ _ => realize_satSentence.symm⟩

/-- **3SAT is existential second-order definable.** -/
theorem definable_ThreeSAT : ESO.Definable ThreeSAT.{w} :=
  (ESO.Definable.of_fo definable_isThreeCNF).inter definable_SAT

end Cslib.Logic.FO.cnf
