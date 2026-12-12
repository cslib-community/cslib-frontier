/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Logics.SecondOrder.Alternation

/-!
# Tests for second-order quantifier alternation and prenex normalization

Concrete strict-`module` tests exercising `CslibFrontier.Logics.SecondOrder.Alternation` on
empty and nonempty finite structures (`Empty`, `Fin 1`, `Bool`, `Fin 2`), covering
`PrefixSentence`, negation duality, full-`SO` embedding, `withLinearOrder`, prenex normalization
(`Sentence.exists_prefixSentence`), and `Σ_k^1` / `Π_k^1` definability.
-/

public section

namespace CslibFrontierTests.Logics.SecondOrder.Alternation

open FirstOrder Language Structure CategoryTheory BoundedFormula Cslib.Logic.SO

/-- The unique empty-language structure on any type `M`. -/
local instance (priority := low) instEmptyStructure (M : Type) : Language.empty.Structure M where
  funMap f := f.elim
  RelMap r := r.elim

/-- Unary second-order relation symbol for `existsNonemptyUnary` and
`nonprenexNonemptySentence`. -/
@[expose] def unarySym : (Cslib.Logic.ESO.varLanguage (fun _ : Unit => 1)).Relations 1 :=
  ⟨(), rfl⟩

/-- `∃ R : unary, ∃ x, R(x)` as a `Σ_1^1` prenex sentence over the empty language. -/
@[expose] def existsNonemptyUnary : PrefixSentence Language.empty true 1 :=
  .cons (ι := Unit) inferInstance (fun _ => 1)
    (.nil (∃' Relations.boundedFormula₁ (Sum.inr unarySym) &0))

private theorem realize_existsNonemptyUnary (M : Type) [Language.empty.Structure M] :
    existsNonemptyUnary.Realize M ↔ Nonempty M := by
  constructor
  · rintro ⟨R, hR⟩
    let _ := Cslib.Logic.ESO.varLanguage.structure (M := M) (arity := fun _ : Unit => 1) R
    simp only [PrefixSentence.Realize, FirstOrder.Language.Sentence.Realize,
      FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.realize_ex] at hR
    exact hR.elim fun x _ => ⟨x⟩
  · rintro ⟨x⟩
    refine ⟨fun _ => Set.univ, ?_⟩
    let _ := Cslib.Logic.ESO.varLanguage.structure (M := M) (arity := fun _ : Unit => 1)
      (fun _ => Set.univ)
    simp only [PrefixSentence.Realize, FirstOrder.Language.Sentence.Realize,
      FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.realize_ex]
    exact ⟨x, trivial⟩

/-- On `Bool` and `Empty`, `existsNonemptyUnary` agrees with its full-`SO` embedding and its
`Π_1^1` negation. -/
theorem test_realize_toSentence_and_neg :
    existsNonemptyUnary.toSentence.Realize Bool ∧ existsNonemptyUnary.neg.Realize Empty := by
  refine ⟨(existsNonemptyUnary.realize_toSentence Bool).2
    ((realize_existsNonemptyUnary Bool).2 ⟨true⟩), ?_⟩
  rw [existsNonemptyUnary.realize_neg, realize_existsNonemptyUnary]
  exact fun ⟨x⟩ => x.elim

/-- A `Σ_1^1` sentence over `L.sum orderLanguage` expressing `∃ x y, x < y`. -/
@[expose] def hasOrderedPair :
    PrefixSentence (Language.empty.sum Cslib.Logic.ESO.orderLanguage) true 1 :=
  .cons (ι := Empty) inferInstance Empty.elim
    (.nil (∃' ∃' Relations.boundedFormula₂ (Sum.inl (Sum.inr Cslib.Logic.ESO.ltSym)) &0 &1))

/-- `withLinearOrder` distinguishes `Fin 2` (has a strict `<`-pair) from `Fin 1` (does not). -/
theorem test_withLinearOrder_fin2_fin1 :
    hasOrderedPair.withLinearOrder.Realize (Fin 2) ∧
      ¬ hasOrderedPair.withLinearOrder.Realize (Fin 1) := by
  constructor
  · rw [PrefixSentence.realize_withLinearOrder_true]
    refine ⟨Finite.equivFin (Fin 2), fun i => i.elim, ?_⟩
    let _ := Cslib.Logic.ESO.varLanguage.structure (M := Fin 2) (arity := fun _ : Unit => 2)
      (Cslib.Logic.ESO.orderRelOfEquiv (Finite.equivFin (Fin 2)))
    let _ := Cslib.Logic.ESO.varLanguage.structure (M := Fin 2) (arity := Empty.elim)
      (fun i => i.elim)
    simp only [PrefixSentence.Realize, FirstOrder.Language.Sentence.Realize,
      FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.realize_ex]
    refine ⟨(Finite.equivFin (Fin 2)).symm ⟨0, by rw [Nat.card_fin]; decide⟩,
      (Finite.equivFin (Fin 2)).symm ⟨1, by rw [Nat.card_fin]; decide⟩, ?_⟩
    change (Finite.equivFin (Fin 2) ((Finite.equivFin (Fin 2)).symm ⟨0, _⟩)).val <
      (Finite.equivFin (Fin 2) ((Finite.equivFin (Fin 2)).symm ⟨1, _⟩)).val
    simp only [Equiv.apply_symm_apply]
    decide
  · rw [PrefixSentence.realize_withLinearOrder_true]
    rintro ⟨e, R, hR⟩
    let _ := Cslib.Logic.ESO.varLanguage.structure (M := Fin 1) (arity := fun _ : Unit => 2)
      (Cslib.Logic.ESO.orderRelOfEquiv e)
    let _ := Cslib.Logic.ESO.varLanguage.structure (M := Fin 1) (arity := Empty.elim) R
    simp only [PrefixSentence.Realize, FirstOrder.Language.Sentence.Realize,
      FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.realize_ex] at hR
    rcases hR with ⟨x, y, hxy⟩
    have hlt : (e x).val < (e y).val := hxy
    have hcard : Nat.card (Fin 1) = 1 := Nat.card_fin 1
    omega

/-- A non-prenex `SO.Sentence` (`∃ x, ∃ R : unary, R(x)`) that holds iff the carrier is
nonempty. -/
@[expose] def nonprenexNonemptySentence : Cslib.Logic.SO.Sentence Language.empty :=
  Cslib.Logic.SO.BoundedFormula.ex
    (Cslib.Logic.SO.BoundedFormula.exRel (fun _ : Unit => 1)
      (.ofFirstOrder (Relations.boundedFormula₁ (Sum.inr unarySym) &0)))

/-- Prenex normalization turns `nonprenexNonemptySentence` into an equivalent `Σ_k^1`
`PrefixSentence` on every empty-language structure, rejecting `Empty` and accepting `Bool`. -/
theorem test_exists_prefixSentence_nonprenex :
    ∃ (k : ℕ) (Φ : PrefixSentence Language.empty true k),
      (∀ (M : Type) [Language.empty.Structure M],
        Φ.Realize M ↔ nonprenexNonemptySentence.Realize M) ∧
        ¬ Φ.Realize Empty ∧ Φ.Realize Bool := by
  obtain ⟨k, Φ, hΦ⟩ :=
    Cslib.Logic.SO.Sentence.exists_prefixSentence.{0, 0, 0} nonprenexNonemptySentence
  refine ⟨k, Φ, fun M _ => (hΦ M).symm, ?_, ?_⟩
  · rw [← hΦ Empty, Cslib.Logic.SO.Sentence.Realize, nonprenexNonemptySentence,
      Cslib.Logic.SO.BoundedFormula.realize_ex]
    exact fun ⟨x, _⟩ => x.elim
  · rw [← hΦ Bool, Cslib.Logic.SO.Sentence.Realize, nonprenexNonemptySentence,
      Cslib.Logic.SO.BoundedFormula.realize_ex]
    refine ⟨true, ?_⟩
    rw [Cslib.Logic.SO.BoundedFormula.realize_exRel]
    refine ⟨fun _ => Set.univ, ?_⟩
    let _ := Cslib.Logic.ESO.varLanguage.structure (M := Bool) (arity := fun _ : Unit => 1)
      (fun _ => Set.univ)
    trivial

/-- The class of nonempty finite structures is `Σ_1^1`-definable, its complement is
`Π_1^1`-definable, and it is `SO`-definable via prenex normalization. -/
theorem test_nonempty_hierarchy :
    let K : Set (Bundled.{0} Language.empty.Structure) := {M | Nonempty M}
    SigmaOneDefinable 1 K ∧ PiOneDefinable 1 Kᶜ ∧ Definable K := by
  intro K
  have hSig : SigmaOneDefinable 1 K :=
    ⟨existsNonemptyUnary, fun M _ => (realize_existsNonemptyUnary M).symm⟩
  exact ⟨hSig, compl_piOneDefinable_iff_sigmaOneDefinable.2 hSig,
    (definable_iff_exists_sigmaOneDefinable K).2 ⟨1, hSig⟩⟩

/-- On `ℕ`, `realize_withLinearOrder_true'` and `realize_withLinearOrder_false'` characterize
`withLinearOrder`, and `padTo` unfolds definitionally in a strict-`module` client. -/
private theorem test_withLinearOrder_nat_and_padTo :
    hasOrderedPair.withLinearOrder.Realize ℕ ∧
      (PrefixSentence.withLinearOrder
        (PrefixSentence.cons (ι := Empty) inferInstance Empty.elim
          (.nil (∃' ∃' Relations.boundedFormula₂
            (LHom.sumInl.onRelation (LHom.sumInr.onRelation Cslib.Logic.ESO.ltSym)) &0 &1)) :
          PrefixSentence (Language.empty.sum Cslib.Logic.ESO.orderLanguage) false 1)).Realize
        ℕ ∧
      existsNonemptyUnary.padTo (k' := 2) (by decide) = existsNonemptyUnary.padEnd := by
  refine ⟨?_, ?_, rfl⟩
  · rw [PrefixSentence.realize_withLinearOrder_true']
    let R : ∀ _ : Unit, Set (Fin 2 → ℕ) := fun _ => {x | x 0 < x 1}
    have hlin :
        (letI := Cslib.Logic.ESO.varLanguage.structure (arity := fun _ : Unit => 2) R;
          ℕ ⊨ Cslib.Logic.ESO.isStrictLinearOrderSentence) := by
      rw [Cslib.Logic.ESO.realize_isStrictLinearOrderSentence_iff_irrefl_trans_trichotomous]
      exact ⟨⟨fun a => Nat.lt_irrefl a, fun _ _ _ ⟨h₁, h₂⟩ => Nat.lt_trans h₁ h₂⟩,
        fun a b => Nat.lt_trichotomy a b⟩
    refine ⟨R, hlin, fun i => i.elim, ?_⟩
    let _ := Cslib.Logic.ESO.varLanguage.structure (M := ℕ) (arity := fun _ : Unit => 2) R
    let _ := Cslib.Logic.ESO.varLanguage.structure (M := ℕ) (arity := Empty.elim)
      (fun i => i.elim)
    simp only [PrefixSentence.Realize, FirstOrder.Language.Sentence.Realize,
      FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.realize_ex]
    exact ⟨0, 1, by change (0 : ℕ) < 1; decide⟩
  · rw [PrefixSentence.realize_withLinearOrder_false']
    intro R hlin R'
    let instSum : ((Language.empty.sum Cslib.Logic.ESO.orderLanguage).sum
        (Cslib.Logic.ESO.varLanguage Empty.elim)).Structure ℕ :=
      @sumStructure _ _ ℕ
        (@sumStructure _ _ ℕ (instEmptyStructure ℕ)
          (Cslib.Logic.ESO.varLanguage.structure (arity := fun _ : Unit => 2) R))
        (Cslib.Logic.ESO.varLanguage.structure (arity := Empty.elim) R')
    rw [Cslib.Logic.ESO.realize_isStrictLinearOrderSentence_iff_irrefl_trans_trichotomous] at hlin
    simp only [PrefixSentence.Realize, FirstOrder.Language.Sentence.Realize,
      FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.realize_ex]
    rcases hlin.2 0 1 with h01 | h01 | h10
    · refine ⟨0, 1, ?_⟩
      rw [@FirstOrder.Language.BoundedFormula.realize_rel₂ _ ℕ instSum]
      simp only [FirstOrder.Language.Term.realize_var, Sum.elim_inr, Function.comp_apply]
      change ![0, 1] ∈ R ()
      exact h01
    · exact absurd h01 (by decide)
    · refine ⟨1, 0, ?_⟩
      rw [@FirstOrder.Language.BoundedFormula.realize_rel₂ _ ℕ instSum]
      simp only [FirstOrder.Language.Term.realize_var, Sum.elim_inr, Function.comp_apply]
      change ![1, 0] ∈ R ()
      exact h10

end CslibFrontierTests.Logics.SecondOrder.Alternation
