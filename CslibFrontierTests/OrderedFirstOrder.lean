/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.FirstOrder.Ordered
import CslibFrontier.Computability.Circuit.Boolean.FirstOrder.Ordered.Parity
import CslibFrontier.Logics.FirstOrder.Ordered.FullTuple.Composition
import CslibFrontier.Logics.FirstOrder.Ordered.Interpretation

/-! # Ordered first-order semantics, circuit compilation, and full-tuple composition tests -/

set_option linter.privateModule false

namespace CslibFrontierTests.OrderedFirstOrder

open FirstOrder Language Structure Cslib.Logic FO
open Cslib.Circuits.Boolean

private inductive Relation : ℕ → Type
  | mark : Relation 1

private abbrev inputLanguage : Language where
  Functions _ := Empty
  Relations := Relation

private instance : inputLanguage.IsRelational := fun _ => inferInstance

private instance : Fact (2 ≤ 2) := ⟨by decide⟩
private instance : Fact (2 ≤ 3) := ⟨by decide⟩

/-! ### Canonical ordered first-order semantics and input constants -/

section Semantics

private local instance {n : ℕ} : inputLanguage.Structure (Fin n) where
  RelMap r x := match r with | .mark => (x 0).val = 2

-- `2` is binary `10`: bit `0` is false and bit `1` is true, even though the base has size `3`.
example :
    ¬(Ordered.bit inputLanguage (.var ()) (Ordered.zero inputLanguage)).Realize
      (fun _ : Unit => (2 : Fin 3)) ∧
    (Ordered.bit inputLanguage (.var ()) (Ordered.one inputLanguage)).Realize
      (fun _ : Unit => (2 : Fin 3)) :=
  ⟨by rw [Ordered.realize_bit]; decide, by rw [Ordered.realize_bit]; decide⟩

private def mixedBody : (Ordered.language inputLanguage).Formula (Fin 1) :=
  (LHom.sumInl : inputLanguage →ᴸ Ordered.language inputLanguage).onFormula
    (Relations.formula₁ (L := inputLanguage) Relation.mark (.var 0)) ⊓
  Ordered.bit inputLanguage (.var 0) (Ordered.one inputLanguage)

-- An input relation and numeric constant occur together under an existential quantifier.
example : Fin 3 ⊨ closeEx (Fin 1) mixedBody := by
  apply (realize_closeEx _ _).mpr
  refine ⟨fun _ => 2, ?_⟩
  change ((LHom.sumInl : inputLanguage →ᴸ Ordered.language inputLanguage).onFormula
    (Relations.formula₁ (L := inputLanguage) Relation.mark (.var 0)) ⊓
    Ordered.bit inputLanguage (.var 0) (Ordered.one inputLanguage)).Realize (fun _ => (2 : Fin 3))
  rw [Formula.realize_inf, Ordered.realize_inputFormula, Formula.realize_rel₁,
    Ordered.realize_bit]
  exact ⟨rfl, by decide⟩

private def oddQuery : Interpretation (Ordered.language inputLanguage) inputLanguage Unit where
  domain := ⊤
  rel r := match r with
    | .mark => Ordered.bit inputLanguage (.var (0, ())) (Ordered.zero inputLanguage)

example (x : oddQuery.Model (Fin 3)) :
    RelMap (L := inputLanguage) Relation.mark ![x] ↔ (x.val ()).val.testBit 0 = true := by
  change (Ordered.bit inputLanguage (.var (0, ())) (Ordered.zero inputLanguage)).Realize
    (fun p => (![x] p.1).val p.2) ↔ _
  rw [Ordered.realize_bit]
  rfl

-- Input constants remain genuine function symbols alongside the added numeric constants.
private abbrev constantLanguage := Language.constantsOn Unit

private local instance : constantLanguage.Structure (Fin 3) :=
  Language.constantsOn.structure (fun _ => 2)

private noncomputable def constantSentence : constantLanguage.Sentence :=
  closeEx (Fin 1) ((Constants.term ()).equal (.var 0))

example : Fin 3 ⊨
    (LHom.sumInl : constantLanguage →ᴸ Ordered.language constantLanguage).onSentence
      constantSentence :=
  (LHom.realize_onSentence _ _ _).mpr
    ((realize_closeEx _ _).mpr ⟨fun _ => 2, Formula.realize_equal.mpr rfl⟩)

end Semantics

/-! ### Ordered first-order circuit compilation and parity separation -/

section Circuits

open Cslib.Logic.FO.Ordered

private def atomEquiv (n : ℕ) : Atom inputLanguage n ≃ Fin n where
  toFun a := match a with | ⟨⟨_, .mark⟩, xs⟩ => xs 0
  invFun i := ⟨⟨1, .mark⟩, fun _ => i⟩
  left_inv := by
    rintro ⟨⟨_, r⟩, xs⟩
    cases r
    exact congrArg
      (fun t : Fin 1 → Fin n => (⟨⟨1, Relation.mark⟩, t⟩ : Atom inputLanguage n))
      (funext fun i => congrArg xs (Subsingleton.elim 0 i))
  right_inv _ := rfl

private def compile {n : ℕ} [Fact (2 ≤ n)] (φ : (language inputLanguage).Sentence) :=
  ModelChecking.Ordered.toUnbounded (atomEquiv n) φ Fin.elim0

private def marked (t : (language inputLanguage).Term Empty) :
    (language inputLanguage).Sentence :=
  Relations.formula₁ (L := language inputLanguage) (Sum.inl Relation.mark) t

private def lowBit : (language inputLanguage).Sentence :=
  bit inputLanguage (max inputLanguage) (zero inputLanguage)

private def nextBit : (language inputLanguage).Sentence :=
  bit inputLanguage (max inputLanguage) (one inputLanguage)

private def mixed : (language inputLanguage).Sentence :=
  ((Relations.boundedFormula₁ (L := language inputLanguage) (Sum.inl Relation.mark)
      (.var (.inr 0))).iff
    (Relations.boundedFormula₂ (L := language inputLanguage) (Sum.inr NumericRelation.bit)
      (.var (.inr 0)) (one inputLanguage)) ⊓
    (Relations.boundedFormula₂ (L := language inputLanguage) (Sum.inr NumericRelation.le)
      (zero inputLanguage) (.var (.inr 0))) ⊓
    (Relations.boundedFormula₂ (L := language inputLanguage) (Sum.inr NumericRelation.le)
      (.var (.inr 0)) (max inputLanguage))).all

private def nested : (language inputLanguage).Sentence :=
  ((Term.var (Sum.inr (0 : Fin 2)) : (language inputLanguage).Term (Empty ⊕ Fin 2)).bdEqual
    (.var (.inr 1)) ⊓
    Relations.boundedFormula₂ (L := language inputLanguage) (Sum.inr NumericRelation.le)
      (.var (.inr 1)) (max inputLanguage)).ex.all

private def markedAbove : (language inputLanguage).Sentence :=
  (Relations.boundedFormula₂ (L := language inputLanguage) (Sum.inr NumericRelation.le)
    (.var (.inr (0 : Fin 2))) (.var (.inr 1)) ⊓
    Relations.boundedFormula₁ (L := language inputLanguage) (Sum.inl Relation.mark)
      (.var (.inr 1))).ex.all

private def allMarked : (language inputLanguage).Sentence :=
  (Relations.boundedFormula₁ (L := language inputLanguage) (Sum.inl Relation.mark)
    (.var (.inr 0))).all

-- Numeric constants, bit predicates, quantifiers, and exact gate/leaf counts.
example :
    (compile (n := 3) (marked (zero inputLanguage))).eval Unbounded.interpretation
      ![true, false, true] = true ∧
    (compile (n := 3) (marked (one inputLanguage))).eval Unbounded.interpretation
      ![true, false, true] = false ∧
    (compile (n := 3) (marked (max inputLanguage))).eval Unbounded.interpretation
      ![true, false, true] = true ∧
    (compile (n := 3) (marked (max inputLanguage))).size = 0 ∧
    (compile (n := 3) (marked (max inputLanguage))).depth = 0 ∧
    (compile (n := 3) (marked (max inputLanguage))).leafSize = 1 ∧
    (compile (n := 3) lowBit).eval Unbounded.interpretation ![true, true, true] = false ∧
    (compile (n := 3) nextBit).eval Unbounded.interpretation ![false, false, false] = true ∧
    (compile (n := 2) lowBit).eval Unbounded.interpretation ![false, false] = true ∧
    (compile (n := 3) nextBit).size = 1 ∧
    (compile (n := 3) nextBit).depth = 1 ∧
    (compile (n := 3) nextBit).leafSize = 0 ∧
    (compile (n := 3) mixed).eval Unbounded.interpretation ![false, false, true] = true ∧
    (compile (n := 3) mixed).eval Unbounded.interpretation ![false, true, true] = false ∧
    (compile (n := 2) mixed).eval Unbounded.interpretation ![false, false] = true ∧
    (compile (n := 3) nested).eval Unbounded.interpretation ![false, true, false] = true ∧
    (compile (n := 2) nested).eval Unbounded.interpretation ![true, false] = true ∧
    (compile (n := 3) markedAbove).eval Unbounded.interpretation ![false, false, true] = true ∧
    (compile (n := 3) markedAbove).eval Unbounded.interpretation ![true, false, false] = false ∧
    (compile (n := 3) allMarked).size = 1 ∧
    (compile (n := 3) allMarked).depth = 1 ∧
    (compile (n := 3) allMarked).leafSize = 3 := by
  decide

-- Correctness applies to the explicit enumeration used by computation.
example (s : inputLanguage.Structure (Fin 3)) :
    letI := s;
    (compile (n := 3) mixed).eval Unbounded.interpretation
      (atomsOf (L := inputLanguage) (Equiv.refl _) ∘ (atomEquiv 3).symm) = true ↔
        Fin 3 ⊨ mixed := by
  let _ := s
  exact (ModelChecking.Ordered.eval_toUnbounded_atomsOf (atomEquiv 3) mixed Fin.elim0).trans (by
    rw [Sentence.Realize, Formula.Realize]
    exact iff_of_eq (congrArg₂
      (fun (v : Empty → Fin 3) (xs : Fin 0 → Fin 3) => BoundedFormula.Realize mixed v xs)
      (Subsingleton.elim _ _) (Subsingleton.elim _ _)))

private def emptyAtoms (n : ℕ) : Atom Language.empty n ≃ Fin 0 where
  toFun a := a.1.2.elim
  invFun := Fin.elim0
  left_inv a := a.1.2.elim
  right_inv i := i.elim0

private inductive NullaryRelation : ℕ → Type
  | flag : NullaryRelation 0

private abbrev nullaryLanguage : Language where
  Functions _ := Empty
  Relations := NullaryRelation

private instance : nullaryLanguage.IsRelational := fun _ => inferInstance

private def nullaryAtoms (n : ℕ) : Atom nullaryLanguage n ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨⟨0, .flag⟩, Fin.elim0⟩
  left_inv := by
    rintro ⟨⟨_, r⟩, xs⟩
    cases r
    exact congrArg
      (fun t : Fin 0 → Fin n => (⟨⟨0, NullaryRelation.flag⟩, t⟩ :
        Atom nullaryLanguage n)) (Subsingleton.elim _ _)
  right_inv _ := Subsingleton.elim _ _

private def flag : (language nullaryLanguage).Sentence :=
  .rel (Sum.inl NullaryRelation.flag) Fin.elim0

-- Empty and nullary input vocabularies compile to zero and one input bits respectively.
example :
    (ModelChecking.Ordered.toUnbounded (n := 3) (emptyAtoms 3)
      (bit Language.empty (max Language.empty) (one Language.empty)) Fin.elim0).eval
        Unbounded.interpretation Fin.elim0 = true ∧
    (ModelChecking.Ordered.toUnbounded (n := 2) (emptyAtoms 2)
      ((zero Language.empty).equal (one Language.empty)) Fin.elim0).eval
        Unbounded.interpretation Fin.elim0 = false ∧
    (ModelChecking.Ordered.toUnbounded (n := 2) (nullaryAtoms 2) flag Fin.elim0).eval
      Unbounded.interpretation ![true] = true ∧
    (ModelChecking.Ordered.toUnbounded (n := 3) (nullaryAtoms 3) flag Fin.elim0).eval
      Unbounded.interpretation ![false] = false ∧
    (ModelChecking.Ordered.toUnbounded (n := 3) (nullaryAtoms 3) flag Fin.elim0).leafSize = 1 :=
  by decide

private instance : Fintype (Σ l, inputLanguage.Relations l) where
  elems := {⟨1, Relation.mark⟩}
  complete := by rintro ⟨_, r⟩; cases r; simp

private def markedStructure {n : ℕ} [Fact (2 ≤ n)] (x : Fin n → Bool) :
    Cslib.Logic.FO.Ordered.Structure inputLanguage :=
  ⟨n, Fact.out, { RelMap := fun r t => match r with | .mark => x (t 0) = true }⟩

private def evenMarked : Query inputLanguage :=
  {M | Even (Nat.card {x : M //
    FirstOrder.Language.Structure.RelMap (L := inputLanguage) Relation.mark ![x]})}

-- The parity query has accepting/rejecting witnesses and is not FO-definable.
example :
    markedStructure ![false, false] ∈ evenMarked ∧
    markedStructure ![true, true] ∈ evenMarked ∧
    markedStructure ![true, false] ∉ evenMarked ∧
    ¬Definable evenMarked := by
  refine ⟨?_, ?_, ?_, ModelChecking.Ordered.not_definable_even_card (L := inputLanguage)
    Relation.mark⟩
  · change Even (Nat.card {x : Fin 2 // ![false, false] x = true})
    rw [Nat.card_eq_fintype_card]; decide
  · change Even (Nat.card {x : Fin 2 // ![true, true] x = true})
    rw [Nat.card_eq_fintype_card]; decide
  · change ¬Even (Nat.card {x : Fin 2 // ![true, false] x = true})
    rw [Nat.card_eq_fintype_card]; decide

end Circuits

/-! ### Full-tuple composition -/

section Composition

open Cslib.Logic.FO.Ordered

private local instance {n : ℕ} : inputLanguage.Structure (Fin n) where
  RelMap r x := match r with | .mark => (x 0).val = 1

private def inner : FullTupleInterpretation inputLanguage inputLanguage 2 where
  rel r := match r with
    | .mark => (LHom.sumInl : inputLanguage →ᴸ language inputLanguage).onFormula
        (Relations.formula₁ Relation.mark (.var (0, 0))) ⊓
      bit inputLanguage (.var (0, 1)) (one inputLanguage)

private def outer : FullTupleInterpretation inputLanguage inputLanguage 3 where
  rel r := match r with
    | .mark => (LHom.sumInl : inputLanguage →ᴸ language inputLanguage).onFormula
        (Relations.formula₁ Relation.mark (.var (0, 1))) ⊓
      bit inputLanguage (.var (0, 2)) (one inputLanguage)

private def rows : Fin 3 → Fin 2 → Fin 3 := ![![0, 1], ![1, 2], ![2, 0] ]

private def bitQuery : (language inputLanguage).Formula (Fin 2) :=
  bit inputLanguage (.var 0) (.var 1)

private noncomputable def oneBits : (language inputLanguage).Sentence :=
  closeAll Unit ((bit inputLanguage (one inputLanguage) (.var ())).iff
    ((Term.var ()).equal (zero inputLanguage)))

/-- Flattened tuple ranks and dimension-0 invalidity vs. composite constant validity. -/
example (I : FullTupleInterpretation inputLanguage inputLanguage 0) :
    (fun j => lexRank (rows j)) = ![1, 5, 6] ∧
    lexRank (flattenTuple rows) = 132 ∧
    lexRank (flattenTuple (fun i j => rows j i)) = 150 ∧
    ¬I.constants.Valid (Fin 3) ∧
    (outer.comp inner).constants.Valid (Fin 3) :=
  ⟨by decide, by decide, by decide,
    fun h => let ⟨_, hx, _⟩ := h .zero; hx,
    (outer.comp inner).constants_valid (by decide)⟩

/-- Composite relation, native BIT pullback at rank `132`, and quantified numeric constants. -/
example :
    ((outer.comp inner).rel Relation.mark).Realize (fun p => flattenTuple rows p.2) ∧
    ((outer.comp inner).onFormula bitQuery).Realize
      (fun p => if p.1 = 0 then flattenTuple rows p.2 else
        (![0, 0, 0, 0, 2, 1] : Fin 6 → Fin 3) p.2) ∧
    ¬((outer.comp inner).onFormula bitQuery).Realize
      (fun p => if p.1 = 0 then flattenTuple rows p.2 else (2 : Fin 3)) ∧
    Fin 3 ⊨ (outer.comp inner).onSentence oneBits := by
  let := (outer.comp inner).inputStructure (n := 3)
  let : Fact (2 ≤ 3 ^ (3 * 2)) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [outer.realize_comp_rel inner (by decide) Relation.mark (fun _ => rows)]
    simp only [outer, Formula.realize_inf, realize_inputFormula, Formula.realize_rel₁,
      realize_bit, Term.realize_var, realize_one_val]
    change ((inner.rel Relation.mark).Realize (fun p => lexEquiv.symm (lexEquiv (rows 1)) p.2)) ∧
      (lexRank (rows 2)).testBit 1 = true
    simp only [Equiv.symm_apply_apply, inner, Formula.realize_inf, realize_inputFormula,
      Formula.realize_rel₁, Term.realize_var, realize_bit, realize_one_val]
    change ((rows 1 0).val = 1 ∧ (rows 1 1).val.testBit 1 = true) ∧
      (lexRank (rows 2)).testBit 1 = true
    decide
  · rw [(outer.comp inner).realize_onFormula (by decide) bitQuery
      (fun a i => if a = 0 then flattenTuple rows i else ![0, 0, 0, 0, 2, 1] i),
      bitQuery, realize_bit]
    decide
  · rw [(outer.comp inner).realize_onFormula (by decide) bitQuery
      (fun a i => if a = 0 then flattenTuple rows i else 2),
      bitQuery, realize_bit]
    decide
  · rw [(outer.comp inner).realize_onSentence (by decide)]
    simp only [oneBits, realize_closeAll, Formula.realize_iff, realize_bit,
      Formula.realize_equal, Term.realize_var, realize_one_val]
    intro u
    change ((1 : ℕ).testBit (u ()).val = true) ↔ u () = 0
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero, Fin.ext_iff]
    rfl

end Composition

end CslibFrontierTests.OrderedFirstOrder
