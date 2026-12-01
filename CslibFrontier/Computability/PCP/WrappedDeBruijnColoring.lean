/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.WrappedDeBruijn
public import Mathlib.Algebra.MvPolynomial.Degrees
import CslibFrontier.Computability.PCP.ColoringPolynomial
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Logic.Embedding.Set
import Mathlib.Tactic.FinCases

/-!
# Affine queries for wrapped de Bruijn coloring

A vertex constraint reads the vertex's own color and the colors of its two successors.
The translated copy of the vertex set checks membership in the color alphabet. The two
copies fill the evaluation subspace. Eighteen fixed affine maps suffice for all these
queries: the identity, translation back to the vertex image, and sixteen successor shifts.

## Main results

* `Cslib.PCP.exists_wrappedDeBruijnColoringPolynomial`: vanishing on the evaluation
  subspace characterizes colorings satisfying the given local constraints.

## References

* [E. Ben-Sasson and M. Sudan, *Short PCPs with Polylog Query Complexity*][BenSassonSudan2008],
  §5.2, proof of Theorem 3.7, equation (5.5).
-/

public section

namespace Cslib.PCP

open Polynomial MvPolynomial

/-- A semantic arithmetization step in [BenSassonSudan2008], §5.2. The first entry of each
local predicate is the vertex's color, followed by its zero and one successors. The
polynomial uses the eighteen queried values and the address. Its last-variable degree
is at most the size of the evaluation subspace minus one. Its query degrees depend
only on the alphabet size. The affine query maps have nonzero slopes, so each is
a permutation of the field. An accepted coloring exists exactly when there is a univariate
labeling polynomial of degree below the vertex count satisfying the constraints.
An encoded construction and a proximity bound remain part of #8457. -/
theorem exists_wrappedDeBruijnColoringPolynomial {p q : (ZMod 2)[X]}
    [Fact (Irreducible p)] [Fact (Irreducible q)] {A : Type*} [Fintype A]
    (alphabet : A ↪ AdjoinRoot q) (g : (AdjoinRoot p)ˣ)
    (hg : (g : AdjoinRoot p) = AdjoinRoot.root p) {k : ℕ}
    (horder : orderOf g + 1 = 2 ^ p.natDegree)
    (hdeg : p.natDegree + k + 1 < q.natDegree)
    (accepts : ((Fin (k + 1) → ZMod 2) × Fin (orderOf g + 1)) → (Fin 3 → A) → Prop) :
    let V := (Fin (k + 1) → ZMod 2) × Fin (orderOf g + 1)
    let embed := wrappedDeBruijnEmbedding q g (k := k)
    let H : Set (AdjoinRoot q) :=
      ↑((degreeLT (ZMod 2) (p.natDegree + k + 2)).map (AdjoinRoot.mkₐ q).toLinearMap)
    let valid (color : V → A) (v : V) :=
      accepts v ![color v, color (wrappedDeBruijnWordStep 0 v.1, v.2 + 1),
        color (wrappedDeBruijnWordStep 1 v.1, v.2 + 1)]
    ∃ scale offset : Fin 18 → AdjoinRoot q, ∃ constraint : MvPolynomial (Fin 19) (AdjoinRoot q),
      (∀ i, scale i ≠ 0) ∧
      constraint.degreeOf (Fin.last 18) ≤ Fintype.card (V ⊕ V) - 1 ∧
      (∀ i : Fin 18, constraint.degreeOf i.castSucc ≤ max (3 * (Fintype.card A - 1))
        (Fintype.card A)) ∧
      let vanishes (f : AdjoinRoot q → AdjoinRoot q) :=
        ∀ x ∈ H, MvPolynomial.eval
          (Fin.snoc (fun i => f (scale i * x + offset i)) x) constraint = 0
      (∀ f, vanishes f ↔ ∃ color : V → A, ∀ v,
        f (embed v) = alphabet (color v) ∧ valid color v) ∧
      ((∃ witness : (AdjoinRoot q)[X],
        witness.degree < Fintype.card V ∧ vanishes witness.eval) ↔
        ∃ color : V → A, ∀ v, valid color v) := by
  classical
  dsimp only
  let V := (Fin (k + 1) → ZMod 2) × Fin (orderOf g + 1)
  let e := wrappedDeBruijnEmbedding q g (k := k)
  let shift := AdjoinRoot.root q ^ (p.natDegree + k + 1)
  obtain ⟨hdisjoint, hdomain⟩ := wrappedDeBruijnEmbedding_evaluationDomain g horder hdeg
  have he := wrappedDeBruijnEmbedding_injective g (k := k) (q := q) (by omega)
  let copies := Equiv.sumCongr (Equiv.ofInjective e he)
    (Equiv.ofInjective (fun v => e v + shift) fun _ _ huv => he (add_right_cancel huv))
  let address : V ⊕ V ↪ AdjoinRoot q :=
    copies.toEmbedding.trans (Function.Embedding.sumSet hdisjoint)
  let Q := Unit ⊕ (Unit ⊕ (Fin 4 → ZMod 2))
  let index : Q ≃ Fin 18 := Fintype.equivFinOfCardEq (by
    norm_num [Q, Fintype.card_sum, Fintype.card_pi_const, ZMod.card])
  let scale : Fin 18 → AdjoinRoot q := fun i =>
    Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun _ => AdjoinRoot.root q)) (index.symm i)
  have hroot : AdjoinRoot.root q ≠ 0 := by
    intro h
    rw [← AdjoinRoot.mk_X, AdjoinRoot.mk_eq_zero] at h
    have hle := natDegree_le_of_dvd h X_ne_zero
    rw [natDegree_X] at hle
    omega
  have hscale (i : Fin 18) : scale i ≠ 0 := by
    dsimp only [scale]
    rcases index.symm i with _ | (_ | _)
    · exact one_ne_zero
    · exact one_ne_zero
    · exact hroot
  let offset : Fin 18 → AdjoinRoot q := fun i =>
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => -shift) (wrappedDeBruijnShift p q k)) (index.symm i)
  let successor (v : V) (b : ZMod 2) : V := (wrappedDeBruijnWordStep b v.1, v.2 + 1)
  let neighbor (v : V) : Fin 3 → V := ![v, successor v 0, successor v 1]
  let select (v : V) : Fin 3 → Fin 18 :=
    ![index (.inl ()), index (.inr (.inr (wrappedDeBruijnShiftIndex g v.1 v.2 0))),
      index (.inr (.inr (wrappedDeBruijnShiftIndex g v.1 v.2 1)))]
  let check : Fin 18 := index (.inr (.inl ()))
  let query (x : AdjoinRoot q) (i : Fin 18) := scale i * x + offset i
  have hinl (v : V) : address (.inl v) = e v := rfl
  have hinr (v : V) : address (.inr v) = e v + shift := rfl
  have hread (v : V) (i : Fin 3) : query (address (.inl v)) (select v i) =
      address (.inl (neighbor v i)) := by
    fin_cases i
    · simp [query, select, neighbor, scale, offset]
    · simpa [query, hinl, select, neighbor, successor, scale, offset] using
        (wrappedDeBruijnEmbedding_step (q := q) g hg v.1 v.2 0).symm
    · simpa [query, hinl, select, neighbor, successor, scale, offset] using
        (wrappedDeBruijnEmbedding_step (q := q) g hg v.1 v.2 1).symm
  have hcheck (v : V) : query (address (.inr v)) check = address (.inl v) := by
    simp [query, hinl, hinr, check, scale, offset]
  obtain ⟨constraint, hlast, hquery, hvanish⟩ :=
    exists_coloringConstraintPolynomial_of_queryAddresses alphabet address query
      neighbor select check accepts hread hcheck
  have hrange : Set.range address =
      ↑((degreeLT (ZMod 2) (p.natDegree + k + 2)).map (AdjoinRoot.mkₐ q).toLinearMap) := by
    change Set.range (Function.Embedding.sumSet hdisjoint ∘ copies) = _
    rw [EquivLike.range_comp, Function.Embedding.sumSet_range, hdomain]
  refine ⟨scale, offset, constraint, hscale, hlast, hquery, ?_⟩
  rw [← hrange]
  simp only [Set.forall_mem_range]
  have htuple (color : V → A) (v : V) :
      color ∘ neighbor v = ![color v, color (successor v 0), color (successor v 1)] := by
    funext i
    fin_cases i <;> rfl
  simp only [hinl, htuple] at hvanish
  simp only [Function.comp_def, query, e, successor] at hvanish
  refine ⟨hvanish, ?_⟩
  constructor
  · rintro ⟨witness, -, hwitness⟩
    obtain ⟨color, hcolor⟩ := (hvanish witness.eval).mp hwitness
    exact ⟨color, fun v => (hcolor v).2⟩
  · rintro ⟨color, hcolor⟩
    let values := alphabet ∘ color
    let witness := Lagrange.interpolate Finset.univ e values
    have hdegree : witness.degree < Fintype.card V := by
      simpa only [witness, Finset.card_univ] using
        Lagrange.degree_interpolate_lt values (s := Finset.univ) he.injOn
    refine ⟨witness, hdegree, (hvanish witness.eval).mpr ⟨color, fun v => ⟨?_, hcolor v⟩⟩⟩
    exact Lagrange.eval_interpolate_at_node values he.injOn (Finset.mem_univ v)

end Cslib.PCP
