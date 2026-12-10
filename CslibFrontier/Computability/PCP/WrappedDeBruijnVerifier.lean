/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.BinaryAffineReedSolomon
public import CslibFrontier.Computability.PCP.WrappedDeBruijnAffineInput
import CslibFrontier.Computability.PCP.AffineConstraintComposition
import CslibFrontier.Foundations.Algebra.Polynomial.Degree
import CslibFrontier.Foundations.FieldTheory.Finite.PrimitivePolynomial
import Mathlib.Data.List.GetD

/-!
# The paired affine verifier for wrapped coloring

The compiled affine input fixes the root domain, ordered affine slots, and encoded
constraint. The verifier checks the labeling and the nodal quotient through paired
Reed–Solomon checks on a shared random tape.

## Main results

* `Cslib.PCP.wrappedDeBruijnCompiledAffineVerifier_correct` gives perfect completeness and
  a quantitative rejection bound for the compiled wrapped coloring instance.
-/

public section

namespace Cslib.PCP

open BinaryField Polynomial Probability
open scoped ENNReal

private theorem eval_rootWords_iff_affineConstraintEval (p : BinaryAffineVerifierInput)
    [Fact (Irreducible (polyOfBits (p.modulusTail ++ [true])))] :
    let q := polyOfBits (p.modulusTail ++ [true])
    ∀ (constraint : MvPolynomial (Fin (p.slots.length + 1)) (AdjoinRoot q)),
      polynomialOfTerms (modulusBasis p.modulusTail) p.terms =
        MvPolynomial.rename Fin.val constraint →
      ∀ f : AdjoinRoot q → AdjoinRoot q,
        let scale (i : Fin p.slots.length) := AdjoinRoot.mk q (polyOfBits p.slots[i.val].scale)
        let offset (i : Fin p.slots.length) := AdjoinRoot.mk q (polyOfBits p.slots[i.val].offset)
        (∀ word ∈ p.roots,
          let labels := p.slots.map fun slot =>
            f (AdjoinRoot.mk q (polyOfBits (slot.address p.modulusTail word)))
          MvPolynomial.eval
            (fun j => (labels ++ [AdjoinRoot.mk q (polyOfBits word)]).getD j 0)
            (polynomialOfTerms (modulusBasis p.modulusTail) p.terms) = 0) ↔
          ∀ x ∈ (p.roots.map (AdjoinRoot.mk q ∘ polyOfBits)).toFinset,
            affineConstraintEval constraint scale offset f x = 0 := by
  intro q constraint hrename f scale offset
  have heval (word : List Bool) :
      let point := AdjoinRoot.mk (polyOfBits (p.modulusTail ++ [true])) (polyOfBits word)
      let labels := p.slots.map fun slot =>
        f (AdjoinRoot.mk _ (polyOfBits (slot.address p.modulusTail word)))
      MvPolynomial.eval (fun j => (labels ++ [point]).getD j 0)
        (polynomialOfTerms (modulusBasis p.modulusTail) p.terms) =
        affineConstraintEval constraint scale offset f point := by
    intro point labels
    rw [hrename]
    apply eval_rename_affineConstraint_eq constraint scale offset f point labels (List.length_map _)
    intro j
    have hj : j.val < labels.length := by simpa only [labels, List.length_map] using j.isLt
    rw [List.getD_eq_getElem _ _ hj]
    simp only [labels, List.getElem_map, point, scale, offset]
    exact congrArg f (AffineLabelSlot.mk_polyOfBits_address _ _ _)
  constructor
  · intro h x hx
    obtain ⟨word, hword, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact (heval word).symm.trans (h word hword)
  · intro h word hword
    exact (heval word).trans (h _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨word, hword, rfl⟩)))

/-- A satisfiable wrapped coloring has a fixed oracle that the compiled paired affine
verifier accepts with probability one. If the coloring instance is unsatisfiable, every
oracle is rejected with the paired Reed–Solomon lower bound. This uses the supplied
full-order clock, the decoded distinct alphabet, and the eighteen affine slots of the
compiler. Full order makes the two tagged vertex copies fill the packed root domain,
so completeness uses the coloring interpolation on the vertex set. The preparation and
answer degree need only match the compiled instance at the supplied argument. -/
theorem wrappedDeBruijnCompiledAffineVerifier_correct {α : Type} {clockTail : List Bool}
    (prepare : α → BinaryAffineVerifierInput) (answerDegree : α → ℕ) (a : α)
    (g : (AdjoinRoot (polyOfBits (clockTail ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (clockTail ++ [true]))) =
      AdjoinRoot.root (polyOfBits (clockTail ++ [true])))
    (horder : orderOf g + 1 = 2 ^ clockTail.length) {k : ℕ}
    (alphabet : List (List Bool)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool)
    {labelingWidth quotientWidth : ℕ}
    (hprepare : prepare a = wrappedDeBruijnCompiledAffineInput clockTail k (orderOf g)
      alphabet accepts labelingWidth quotientWidth) (hdegree : answerDegree a = alphabet.length) :
    let input := wrappedDeBruijnCompiledAffineInput clockTail k (orderOf g) alphabet accepts
      labelingWidth quotientWidth
    let q := polyOfBits (input.modulusTail ++ [true])
    let symbol : Fin alphabet.length → AdjoinRoot q := fun j =>
      fieldOfBits (modulusBasis input.modulusTail) (alphabet.getD j [])
    let I : WrappedDeBruijnColoringInstance (Fin alphabet.length) :=
      ⟨k, orderOf g, fun v colors =>
        accepts v.2.val (List.ofFn fun j => BitString.bitEquiv (v.1 j))
          (fun j => (colors j).val) = true⟩
    let verifier := binaryAffineCanonicalPairedReedSolomonRandomCheck prepare answerDegree a
    let Reply := AffineProximityWordOp Bool Bool × List Bool → List Bool
    let bound := (1 : ℝ≥0∞) / (((200 + 10 * input.slots.length : ℕ) : ℝ≥0∞) *
      (880 : ℝ≥0∞) ^ Nat.clog 2 (input.modulusTail.length - 5))
    Function.Injective symbol →
      (I.Satisfiable → ∃ reply : Reply,
        ProbComp.eval (verifier.run (fun x => pure (reply x))) = PMF.pure true) ∧
      (¬ I.Satisfiable → ∀ reply : Reply,
        bound ≤ (ProbComp.eval (verifier.run (fun x => pure (reply x)))) false) := by
  classical
  intro input q symbol I verifier Reply bound hdistinct
  let _ : Fact (Irreducible (polyOfBits (clockTail ++ [true]))) := ⟨by
    have : Finite (AdjoinRoot (polyOfBits (clockTail ++ [true]))) :=
      Nat.finite_of_card_ne_zero (by
        rw [natCard_adjoinRoot_append_true]
        positivity)
    have hpos := orderOf_pos g
    apply irreducible_of_orderOf_root
    · rw [natDegree_polyOfBits_append_true]
      refine Nat.pos_of_ne_zero fun hzero => ?_
      simp only [hzero, pow_zero] at horder
      omega
    · rw [← hg, orderOf_units, ZMod.card, natDegree_polyOfBits_append_true]
      omega⟩
  let _ : Fact (Irreducible q) := ⟨irreducible_wrappedDeBruijnCompiledAffineInput
    clockTail k (orderOf g) alphabet accepts labelingWidth quotientWidth⟩
  let base := wrappedDeBruijnAffineInput clockTail k alphabet.length [] labelingWidth quotientWidth
  let terms := wrappedDeBruijnConstraintTerms clockTail base.modulusTail (orderOf g) alphabet
    base.roots accepts
  have hinput : input = wrappedDeBruijnAffineInput clockTail k alphabet.length terms
      labelingWidth quotientWidth :=
    wrappedDeBruijnCompiledAffineInput_eq_affineInput clockTail k (orderOf g) alphabet accepts
      labelingWidth quotientWidth
  have hslots : input.slots = List.ofFn (wrappedDeBruijnAffineSlot clockTail k) := by
    rw [hinput, wrappedDeBruijnAffineInput]
  have hrootWords : input.roots = BitString.enumList (clockTail.length + k + 2) := by
    rw [hinput, wrappedDeBruijnAffineInput]
  have hnodup : (input.roots.map (AdjoinRoot.mk q ∘ polyOfBits)).Nodup := by
    have h :=
      (wrappedDeBruijnAffineInput_domain clockTail (k := k) alphabet.length
        terms labelingWidth quotientWidth g horder).2.2.1
    exact (congrArg (fun p : BinaryAffineVerifierInput =>
      (p.roots.map (AdjoinRoot.mk (polyOfBits (p.modulusTail ++ [true])) ∘ polyOfBits)).Nodup)
      hinput).mpr h
  let H := (input.roots.map (AdjoinRoot.mk q ∘ polyOfBits)).toFinset
  have hcard : H.card = input.roots.length :=
    (List.toFinset_card_of_nodup hnodup).trans (List.length_map _)
  have hcount : input.roots.length = 2 ^ (clockTail.length + k + 2) := by
    rw [hrootWords, BitString.length_enumList]
  have hnonempty : H.Nonempty := by
    rw [← Finset.card_pos, hcard, hcount]
    positivity
  have hfield := wrappedDeBruijnAffineInput_verifierField clockTail k alphabet.length terms
    labelingWidth quotientWidth
  dsimp only at hfield
  rw [← hinput] at hfield
  obtain ⟨hwidth, hmod, hfield, hlabel, hquotient⟩ := hfield
  obtain ⟨constraint, hrename, hlast, hanswer⟩ :=
    exists_wrappedDeBruijnCompiledAffineInput_constraint clockTail k (orderOf g) alphabet
      accepts labelingWidth quotientWidth
  have hclockSize : Fintype.card (WrappedDeBruijnVertex k (orderOf g)) ≤ H.card := by
    rw [hcard, hcount]
    simp only [WrappedDeBruijnVertex, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, horder, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hscale (i : Fin input.slots.length) :
      AdjoinRoot.mk q (polyOfBits input.slots[i.val].scale) ≠ 0 := by
    simp only [hslots, List.getElem_ofFn]
    exact mk_polyOfBits_wrappedDeBruijnAffineSlot_scale_ne_zero clockTail input.modulusTail k
      _ (by omega)
  have hstrong := eval_wrappedDeBruijnCompiledAffineInput_roots_eq_zero_iff g hg horder
    alphabet accepts labelingWidth quotientWidth hdistinct
  have hpolynomial := exists_wrappedDeBruijnCompiledAffineInput_polynomial_iff g hg horder
    alphabet accepts labelingWidth quotientWidth hdistinct
  have hlast' : constraint.degreeOf (Fin.last input.slots.length) ≤ H.card - 1 := by
    rw [hcard]
    exact hlast
  have hverifier : verifier = binaryAffineCanonicalPairedReedSolomonRandomCheck
      (fun _ : Unit => input) (fun _ => alphabet.length) () :=
    binaryAffineCanonicalPairedReedSolomonRandomCheck_congr hprepare hdegree
  rw [hverifier]
  constructor
  · intro hs
    obtain ⟨p, hp, hzero⟩ := hpolynomial.mpr hs
    exact binaryAffineCanonicalPairedReedSolomonRandomCheck_complete
      (fun _ : Unit => input) (fun _ => alphabet.length) () hmod constraint hrename hnodup p
      hnonempty (natDegree_le_pred_of_degree_lt (hp.trans_le (by exact_mod_cast hclockSize)))
      hlast' hanswer (hcard.symm ▸ hlabel) (hcard.symm ▸ hquotient)
      ((eval_rootWords_iff_affineConstraintEval input constraint hrename p.eval).mp hzero)
  · intro hs reply
    refine binaryAffineCanonicalPairedReedSolomonRandomCheck_rejection_ge
      (fun _ : Unit => input) (fun _ => alphabet.length) () (by omega) hmod constraint hrename
      hnodup reply hscale hlast' hanswer (hcard.symm ▸ hfield) ?_
    intro p _
    by_contra! hzero
    obtain ⟨color, hcolor⟩ := (hstrong p.eval).mp
      ((eval_rootWords_iff_affineConstraintEval input constraint hrename p.eval).mpr hzero)
    exact hs ⟨color, fun v => (hcolor v).2⟩

end Cslib.PCP
