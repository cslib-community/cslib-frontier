/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/
module
-- upstream: candidate
public import CslibFrontier.Logics.Propositional.Algebraic.Hitting.Succinct
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification.CountingList

/-!
# Weighted hitting refutations and the partial assignments of clauses

A *hitting refutation* of a CNF formula `φ` is a list of weakenings `D₁, …, D_s` of clauses of `φ`
such that every assignment falsifies exactly one of them (equivalently, the subcubes of assignments
falsifying the `D_i` partition the Boolean cube). The *weighted* version attaches a nonzero weight
`w_i` to each `D_i` and asks that, at every assignment, the weights of the falsified weakenings sum
to `1` [Braulov, Filmus, Smal, Definition 2.1][BraulovFilmusSmal2026]. Its *size* is the number of
terms and its *width* is the largest number of distinct literals of a `D_i`.

The Nullstellensatz refutations over twin variables of the source are Nullstellensatz refutations
(`Cslib.Logic.PL.NS.IsProof`) from `Cslib.Logic.PL.CNF.toPCRPolys`: the clause polynomials
`∏_{l ∈ C} X l.negate` (`Cslib.Logic.PL.Clause.toPCRPoly`), the complementarity axioms
`x_v + x̄_v - 1` (`Cslib.Logic.PL.PCR.complementAxiom`) and the Boolean axioms.

This file relates a clause to the partial assignment that fixes the variable of each of its
literals to the value falsifying it (`Cslib.Logic.PL.Hitting.cubeOf`). For a clause that is not a
tautology (`Cslib.Logic.PL.CNF.Sparsification.Clause.isTautology`), the monomial of that partial
assignment is the clause polynomial (`Cslib.Logic.PL.Hitting.cubePoly_cubeOf`), it fixes one
variable for each distinct literal (`Cslib.Logic.PL.Hitting.card_support_cubeOf`), and the
assignments that agree with it are those that falsify the clause
(`Cslib.Logic.PL.Hitting.agrees_cubeOf_iff`).

## Main definitions

* `Cslib.Logic.PL.Hitting.IsWeightedRefutation`: weighted hitting refutation.
* `Cslib.Logic.PL.Hitting.cubeOf`: the partial assignment falsifying a clause.

## Main results

* `Cslib.Logic.PL.Hitting.cubePoly_cubeOf`, `Cslib.Logic.PL.Hitting.card_support_cubeOf`,
  `Cslib.Logic.PL.Hitting.agrees_cubeOf_iff`: the monomial, the fixed variables and the agreeing
  assignments of the partial assignment of a clause.

## References

* [G. Braulov, Y. Filmus, A. V. Smal, *Hitting is Nullstellensatz in disguise*,
  arXiv:2612.37676][BraulovFilmusSmal2026]
-/

@[expose] public section

namespace Cslib.Logic.PL.Hitting

open MvPolynomial Cslib.BitString CNF.Sparsification

section Definitions

variable {V : Type*}

/-- The weighted number of terms of `L` whose clause is falsified by `σ`: the sum of the weights of
the terms `(w, D)` with `D` falsified. -/
def weightSum {R : Type*} [AddMonoid R] (L : List (R × Clause V)) (σ : V → Bool) : R :=
  (L.map fun ⟨w, D⟩ => if D.eval σ then 0 else w).sum

/-- A **weighted hitting refutation** of `φ` over `R`: a list of terms `(w, D)` with nonzero weight
`w` and `D` a weakening of a clause of `φ` (every literal of the clause occurs in `D`), such that
at every assignment the weights of the falsified clauses sum to `1`. -/
structure IsWeightedRefutation {R : Type*} [AddMonoidWithOne R] (φ : CNF V)
    (L : List (R × Clause V)) : Prop where
  /-- Every weight is nonzero. -/
  weight_ne_zero : ∀ w D, (w, D) ∈ L → w ≠ 0
  /-- Every clause is a weakening of an input clause. -/
  weakens : ∀ w D, (w, D) ∈ L → ∃ C ∈ φ, ∀ l ∈ C, l ∈ D
  /-- At every assignment the falsified terms have total weight `1`. -/
  weightSum_eq_one : ∀ σ, weightSum L σ = 1

end Definitions

section Cubes

variable {V : Type*} [DecidableEq V]

/-- The partial assignment of the assignments that falsify a clause: the variable of a literal
`(v, b)` is fixed to `!b`. For a tautology this is not meaningful, and it is only used for clauses
that are not. -/
def cubeOf (D : Clause V) : PartialAssignment V := fun v =>
  if (v, true) ∈ D then some false else if (v, false) ∈ D then some true else none

private theorem cubeOf_of_mem {D : Clause V} (hD : Clause.isTautology D = false) {v : V}
    {b : Bool} (h : (v, b) ∈ D) : cubeOf D v = some (!b) := by
  cases b
  · have : (v, true) ∉ D := Clause.isTautology_eq_false_iff.1 hD (v, false) h
    simp [cubeOf, this, h]
  · simp [cubeOf, h]

private theorem cubeOf_eq_none {D : Clause V} {v : V} (h : ∀ b, (v, b) ∉ D) :
    cubeOf D v = none := by
  simp [cubeOf, h true, h false]

private theorem cubeOf_ne_none_iff {D : Clause V} {v : V} :
    cubeOf D v ≠ none ↔ ∃ b, (v, b) ∈ D := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    exact h (cubeOf_eq_none hne)
  · rintro ⟨b, hb⟩ hnone
    by_cases ht : (v, true) ∈ D
    · simp [cubeOf, ht] at hnone
    · have hf : (v, false) ∈ D := by
        cases b
        · exact hb
        · exact absurd hb ht
      simp [cubeOf, ht, hf] at hnone

omit [DecidableEq V] in
private theorem eval_eq_false_iff (D : Clause V) (σ : V → Bool) :
    D.eval σ = false ↔ ∀ l ∈ D, Literal.eval σ l = false := by
  simp [Clause.eval]

/-- The assignments that agree with the partial assignment of a clause that is not a tautology
are those that falsify the clause. -/
theorem agrees_cubeOf_iff {D : Clause V} (hD : Clause.isTautology D = false) (σ : V → Bool) :
    (cubeOf D).Agrees σ ↔ D.eval σ = false := by
  rw [eval_eq_false_iff]
  constructor
  · rintro h ⟨v, b⟩ hl
    have h2 := h v (!b) (cubeOf_of_mem hD hl)
    cases b <;> simp_all [Literal.eval]
  · intro h v b hvb
    by_cases hv : ∃ b', (v, b') ∈ D
    · obtain ⟨b', hb'⟩ := hv
      rw [cubeOf_of_mem hD hb'] at hvb
      have := h _ hb'
      cases b' <;> cases hσ : σ v <;> simp_all [Literal.eval]
    · push Not at hv
      rw [cubeOf_eq_none hv] at hvb
      exact absurd hvb (by simp)

end Cubes

section CubesFinite

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem injOn_fst {D : Clause V} (hD : Clause.isTautology D = false) :
    Set.InjOn (fun l : Literal V => Prod.fst l) (D.toFinset : Set (Literal V)) := by
  rintro ⟨v, b⟩ hl ⟨v', b'⟩ hl' (rfl : v = v')
  have h1 := List.mem_toFinset.1 (Finset.mem_coe.1 hl)
  have h2 := List.mem_toFinset.1 (Finset.mem_coe.1 hl')
  have hn := Clause.isTautology_eq_false_iff.1 hD
  cases b <;> cases b' <;> first
    | rfl
    | exact absurd h2 (hn _ h1)

private theorem image_fst_eq (D : Clause V) :
    D.toFinset.image Prod.fst = (cubeOf D).support := by
  ext v
  simp only [Finset.mem_image, List.mem_toFinset, PartialAssignment.mem_support,
    Option.isSome_iff_ne_none, cubeOf_ne_none_iff]
  constructor
  · rintro ⟨⟨v', b⟩, hl, rfl⟩
    exact ⟨b, hl⟩
  · rintro ⟨b, hb⟩
    exact ⟨(v, b), hb, rfl⟩

/-- The partial assignment of a clause that is not a tautology fixes one variable for each
distinct literal. -/
theorem card_support_cubeOf {D : Clause V} (hD : Clause.isTautology D = false) :
    (cubeOf D).support.card = D.width := by
  unfold Clause.width
  rw [← image_fst_eq, Finset.card_image_of_injOn (injOn_fst hD)]

/-- The monomial of the partial assignment of a clause that is not a tautology is the clause
polynomial. -/
theorem cubePoly_cubeOf {R : Type*} [CommRing R] {D : Clause V}
    (hD : Clause.isTautology D = false) :
    cubePoly R (cubeOf D) = D.toPCRPoly R := by
  rw [Clause.toPCRPoly_eq_prod]
  unfold cubePoly
  have h1 : ∏ v, (cubeOf D v).elim (1 : MvPolynomial (Literal V) R) (fun b => X (v, b)) =
      ∏ v ∈ D.toFinset.image Prod.fst,
        (cubeOf D v).elim (1 : MvPolynomial (Literal V) R) (fun b => X (v, b)) := by
    refine (Finset.prod_subset (Finset.subset_univ _) fun v _ hv => ?_).symm
    rw [image_fst_eq, PartialAssignment.mem_support, Option.not_isSome_iff_eq_none] at hv
    simp [hv]
  rw [h1, Finset.prod_image (injOn_fst hD)]
  refine Finset.prod_congr rfl fun l hl => ?_
  obtain ⟨v, b⟩ := l
  rw [cubeOf_of_mem hD (List.mem_toFinset.1 hl)]
  rfl

end CubesFinite

end Cslib.Logic.PL.Hitting
