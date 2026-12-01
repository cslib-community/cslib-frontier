/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.SparseCompleteness.Gadget

/-!
# Weighted exactly-one formulas

A *weighted exactly-one formula* over finite variables `V` and clauses `K` has a finite set of
literals in each clause and weights on some variables
(`Cslib.Circuits.SparseCompleteness.Formula`). Its value is the sum, over the assignments with
exactly one true literal in every clause, of the product of the weights on the true variables.
Numbering the variables and clauses and placing the occurrences of each variable along its path
lays it out as a `Cslib.Circuits.SparseCompleteness.Spec` with the same satisfying assignments and
value (`Cslib.Circuits.SparseCompleteness.Formula.toSpec_sat_iff`,
`Cslib.Circuits.SparseCompleteness.Formula.value_toSpec`), whose graph has
`3 (∑ |c| + L) + 4 |V| + |K|` vertices.
-/

public section

namespace Cslib.Circuits.SparseCompleteness

open Finset

/-- A *weighted exactly-one formula* over the variables `V` with clauses indexed by `K`: each
clause is a finite set of literals `(v, p)`, true when `v` has the value `p`, and `L` weights sit on
the variables `wvar j`. -/
structure Formula (V K : Type) where
  /-- The literals of each clause. -/
  clause : K → Finset (V × Bool)
  /-- The number of weights. -/
  L : ℕ
  /-- The variable carrying each weight. -/
  wvar : Fin L → V

namespace Formula

variable {V K : Type} [Fintype V] [Fintype K] (Φ : Formula V K)

/-- `z` satisfies the formula: every clause has exactly one true literal. -/
@[expose] def Sat (z : V → Bool) : Prop :=
  ∀ c, ((Φ.clause c).filter fun l => z l.1 = l.2).card = 1

open Classical in
/-- The value of the formula: the sum over its satisfying assignments of the product of the
weights on true variables. -/
@[expose] noncomputable def value {R : Type*} [CommSemiring R] (w : Fin Φ.L → R) : R :=
  ∑ z with Φ.Sat z, ∏ j, if z (Φ.wvar j) then w j else 1

/-- The occurrences: the literals of the clauses, and the weights. -/
abbrev Occ := (Σ c : K, {l // l ∈ Φ.clause c}) ⊕ Fin Φ.L

/-- The variable of an occurrence. -/
@[expose] def varOf : Φ.Occ → V
  | .inl ⟨_, l⟩ => l.val.fst
  | .inr j => Φ.wvar j

/-- The fibre of a variable numbered `x`: the occurrences of that variable. -/
abbrev Fibre (x : Fin (Fintype.card V)) := {o : Φ.Occ // Fintype.equivFin V (Φ.varOf o) = x}

/-- The item of an occurrence. -/
@[expose] noncomputable def kindOf (o : Φ.Occ) : Item (Fintype.card K) Φ.L :=
  match o with
  | .inl ⟨c, l⟩ => .gap (Fintype.equivFin K c) l.val.snd
  | .inr j => .weight j

/-- **The formula laid out on paths**: variables and clauses numbered, and the items on the path
of a variable its occurrences, in some order. -/
@[expose] noncomputable def toSpec : Spec where
  n := Fintype.card V
  k := Fintype.card K
  W := Φ.L
  items x := Fintype.card (Φ.Fibre x)
  item x t := Φ.kindOf ((Fintype.equivFin (Φ.Fibre x)).symm t).val

/-- The numbering of the variables. -/
private noncomputable abbrev vnum : V ≃ Fin Φ.toSpec.n := Fintype.equivFin V

/-- The numbering of the clauses. -/
private noncomputable abbrev cnum : K ≃ Fin Φ.toSpec.k := Fintype.equivFin K

/-- The occurrences of the spec are those of the formula. -/
@[expose] noncomputable def occEquiv : Φ.toSpec.Occ ≃ Φ.Occ :=
  (Equiv.sigmaCongrRight fun x => (Fintype.equivFin (Φ.Fibre x)).symm).trans
    (Equiv.sigmaFiberEquiv fun o => Fintype.equivFin V (Φ.varOf o))

private theorem item_eq (p : Φ.toSpec.Occ) : Φ.toSpec.item p.1 p.2 = Φ.kindOf (Φ.occEquiv p) :=
  rfl

private theorem fst_eq (p : Φ.toSpec.Occ) : p.1 = Φ.vnum (Φ.varOf (Φ.occEquiv p)) := by
  exact (((Equiv.sigmaCongrRight fun x : Fin (Fintype.card V) =>
    (Fintype.equivFin (Φ.Fibre x)).symm) p).snd.property).symm

private theorem kindOf_inl (c : K) (l : {l // l ∈ Φ.clause c}) :
    Φ.kindOf (.inl ⟨c, l⟩) = .gap (Φ.cnum c) l.val.snd :=
  rfl

omit [Fintype V] in
private theorem kindOf_inr (j : Fin Φ.L) : Φ.kindOf (.inr j) = .weight j :=
  rfl

/-- Counting the true literals of a clause through the occurrences. -/
private theorem card_trueIn (z : Fin Φ.toSpec.n → Bool) (c : K) :
    (univ.filter (Φ.toSpec.TrueIn z (Φ.cnum c))).card =
      ((Φ.clause c).filter fun l => z (Φ.vnum l.1) = l.2).card := by
  classical
  rw [← Finset.card_map Φ.occEquiv.toEmbedding]
  symm
  refine Finset.card_bij (fun l hl => .inl ⟨c, ⟨l, (mem_filter.1 hl).1⟩⟩) ?_ ?_ ?_
  · intro l hl
    simp only [mem_filter] at hl
    simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
    refine ⟨Φ.occEquiv.symm (.inl ⟨c, ⟨l, hl.1⟩⟩), ?_, by simp⟩
    rw [Spec.TrueIn, item_eq, Equiv.apply_symm_apply, kindOf_inl, fst_eq,
      Equiv.apply_symm_apply]
    simp only [varOf, hl.2]
    rfl
  · intro l₁ _ l₂ _ h
    simp only [Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, Subtype.mk.injEq, true_and] at h
    exact h
  · intro o ho
    simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding] at ho
    obtain ⟨p, hp, rfl⟩ := ho
    rw [Spec.TrueIn, item_eq, fst_eq] at hp
    rcases ho : Φ.occEquiv p with ⟨c', l⟩ | j
    · rw [ho, kindOf_inl] at hp
      obtain ⟨hc, hl⟩ := Item.gap.inj hp
      obtain rfl := Φ.cnum.injective hc
      exact ⟨l.val, mem_filter.2 ⟨l.property, by simpa [varOf] using hl.symm⟩, rfl⟩
    · rw [ho, kindOf_inr] at hp
      cases hp

/-- **The spec is satisfied exactly by the satisfying assignments of the formula.** -/
theorem toSpec_sat_iff (z : Fin Φ.toSpec.n → Bool) :
    Φ.toSpec.Sat z ↔ Φ.Sat fun v => z (Fintype.equivFin V v) := by
  constructor
  · intro h c
    exact (card_trueIn Φ z c).symm.trans (h _)
  · intro h c'
    obtain ⟨c, rfl⟩ := Φ.cnum.surjective c'
    exact (card_trueIn Φ z c).trans (h c)

/-- The weights of an assignment, collected over the occurrences. -/
private theorem prod_factor {R : Type*} [CommSemiring R] (w : Fin Φ.L → R)
    (z : Fin Φ.toSpec.n → Bool) :
    ∏ x, ∏ t, Φ.toSpec.factor w z x t = ∏ j, if z (Φ.vnum (Φ.wvar j)) then w j else 1 := by
  rw [← Fintype.prod_sigma (fun p : Φ.toSpec.Occ => Φ.toSpec.factor w z p.1 p.2)]
  rw [← Φ.occEquiv.symm.prod_comp, Fintype.prod_sum_type]
  have h1 : ∀ o : Σ c : K, {l // l ∈ Φ.clause c},
      Φ.toSpec.factor w z (Φ.occEquiv.symm (.inl o)).1 (Φ.occEquiv.symm (.inl o)).2 = 1 := by
    rintro ⟨c, l⟩
    simp only [Spec.factor, item_eq, Equiv.apply_symm_apply, kindOf_inl]
  rw [Finset.prod_eq_one fun o _ => h1 o, one_mul]
  refine prod_congr rfl fun j _ => ?_
  simp only [Spec.factor, item_eq, Equiv.apply_symm_apply, kindOf_inr]
  have := fst_eq Φ (Φ.occEquiv.symm (.inr j))
  rw [Equiv.apply_symm_apply] at this
  simp only [this]
  rfl

/-- **The spec has the value of the formula.** -/
theorem value_toSpec {R : Type*} [CommSemiring R] (w : Fin Φ.L → R) :
    Φ.toSpec.value w = Φ.value w := by
  classical
  unfold Spec.value value
  simp_rw [prod_factor]
  let e : (Fin Φ.toSpec.n → Bool) ≃ (V → Bool) :=
    Equiv.arrowCongr Φ.vnum.symm (Equiv.refl Bool)
  have he (z : Fin Φ.toSpec.n → Bool) (v : V) : e z v = z (Φ.vnum v) := by
    simp [e]
  refine Finset.sum_bij' (fun z _ => e z) (fun z _ => e.symm z) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    replace hz := (toSpec_sat_iff Φ z).1 hz
    convert hz using 1
    funext v
    exact he z v
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    refine (toSpec_sat_iff Φ _).2 ?_
    convert hz using 1
    funext v
    exact (he (e.symm z) v).symm.trans (congrFun (e.apply_symm_apply z) v)
  · intro z _; exact e.symm_apply_apply z
  · intro z _; exact e.apply_symm_apply z
  · intro z _
    simp only [he]

/-- The graph of the formula has `3 (∑_c |c| + L) + 4 |V| + |K|` vertices. -/
theorem card_vtx_toSpec :
    Fintype.card Φ.toSpec.Vtx =
      3 * (∑ c, (Φ.clause c).card + Φ.L) + 4 * Fintype.card V + Fintype.card K := by
  rw [Spec.card_vtx]
  have h : ∑ x, Φ.toSpec.items x = Fintype.card Φ.Occ := by
    rw [← Fintype.card_congr Φ.occEquiv, Fintype.card_sigma]
    simp
  have h2 : Fintype.card Φ.Occ = ∑ c, (Φ.clause c).card + Φ.L := by
    simp [Fintype.card_sum, Fintype.card_sigma]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h, h2]
  simp only [sum_const, card_univ, smul_eq_mul]
  change _ + Fintype.card (Fin (Fintype.card V)) * 3 + Fintype.card K + Fintype.card V = _
  rw [Fintype.card_fin]
  omega

/-- A weight item is the occurrence of that weight. -/
theorem eq_of_item_eq_weight {p : Φ.toSpec.Occ} {j : Fin Φ.L}
    (h : Φ.toSpec.item p.1 p.2 = .weight j) : p = Φ.occEquiv.symm (.inr j) := by
  rw [item_eq] at h
  rw [Equiv.eq_symm_apply]
  rcases ho : Φ.occEquiv p with ⟨c, l⟩ | j'
  · rw [ho, kindOf_inl] at h; cases h
  · rw [ho, kindOf_inr] at h; cases h; rfl

/-- Each weight is the item of one occurrence. -/
theorem item_occEquiv_symm_inr (j : Fin Φ.L) :
    Φ.toSpec.item (Φ.occEquiv.symm (.inr j)).1 (Φ.occEquiv.symm (.inr j)).2 = .weight j := by
  rw [item_eq, Equiv.apply_symm_apply, kindOf_inr]
  rfl

end Formula

end Cslib.Circuits.SparseCompleteness
