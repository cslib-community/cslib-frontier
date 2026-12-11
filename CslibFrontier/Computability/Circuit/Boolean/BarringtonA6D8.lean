/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.MonoidProgram
public import CslibFrontier.Computability.Circuit.Boolean.NegationNormalForm
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Decoupled `D₈ ≤ A₆` central-commutator engine and alternating NNF compilation

This module formalizes the zero-table width-6 alternating-group engine and alternating formula
compiler over the double-transposition involution conjugacy class `C_{2,2}` (`|C_{2,2}| = 45`) of
`A₆ = alternatingGroup (Fin 6)` (building on `Cslib.BranchingPrograms.MonoidProgram` and
`Cslib.Circuits.Formula` [Barrington1989]):

1. **Abstract `D₈ ≤ G` decoupled `4 × 8` central-commutator master lemma (`DihedralEightData`):**
   In any group `G` containing involutions `g₀, h₀` with `(g₀ * h₀) ^ 4 = 1` and
   `(g₀ * h₀) ^ 2 ≠ 1`, let `a = ⁅g₀, h₀⁆ = (g₀ * h₀) ^ 2`. Partitioning
   `L₀ = {1, a}`, `L₁ = {g₀, g₀ * a}`, `R₀ = L₀ ∪ L₁`, and `R₁ = h₀ • R₀` gives
   `⁅x, y⁆ = a` when `x ∈ L₁` and `y ∈ R₁`, and `⁅x, y⁆ = 1` for all other pairs in
   `(L₀ ∪ L₁) × (R₀ ∪ R₁)`. Left multiplication by `g₀` swaps `L₀ ↔ L₁`, and left multiplication
   by `h₀` swaps `R₀ ↔ R₁`.
2. **Exact `A₆` instantiation inside `C_{2,2}` (`card_doubleTransposition_a6`, `ChannelSpec`):**
   `A₆` is the smallest alternating group containing `D₈` (since `8 ∤ 60 = |A₅|`, proved in
   `not_exists_dihedralEightData_a5`). Seven explicit involutions `a₆, g₀, h₀, c₁, c₂, d₁, d₂` in
   the single 45-element `A₆`-conjugacy class `C_{2,2}` give two independent channels (Left and
   Right), each supporting five zero-overhead computable constructors (`chanVar`, `chanAnd2`,
   `chanOr2`, `chanAndOr2`, `chanOrAnd2`) on arbitrary **non-empty** input programs. Combining
   two channels by `[u_L, u_R]` yields all `5 × 5 = 25` two-sided gadgets of exact length
   `2 * |u_L| + 2 * |u_R|`, including unit length-12 `AND₄` (with every non-identity branch letter
   in `C_{2,2}`) and unit length-20 `gadgetAnd2Or2Or2` for
   `x₀ && (y₁ || y₂) && (x₁ && (z₁ || z₂))`. Note that general `or`-channel gadgets use `mulLeft`,
   which keeps every instruction in `A₆` (for example `h₀ * d₁` has cycle type `{4, 2}`).
3. **Zero-table alternating NNF bound (`exists_a6_program_of_isConstFreeAltNNF`):**
   Every constant-free alternating NNF De Morgan formula of binary-gate depth `d` (no `and` has
   an `and` child and no `or` has an `or` child, balanced or unbalanced) compiles computably to a
   non-empty `A₆`-program `σ`-computing it (for any `σ ∈ C_{2,2}`) with length obeying the pure
   integer recurrence inequality `rd ^ d * |P| ≤ 2 * rn ^ d` whenever `3 * rd ≤ rn` and
   `4 * rn * rd ^ 2 + 16 * rd ^ 3 ≤ rn ^ 3`. In particular, for `(rn, rd) = (3043, 1000)`
   (approximating the unique positive root `r₆ ≈ 3.0428` of `r₆ ^ 3 = 4 * r₆ + 16`),
   `1000 ^ d * |P| ≤ 2 * 3043 ^ d`. Balanced alternating
   formulas of depths `0, 1, 2, 3, 4, 5` achieve exact lengths `1, 4, 12, 32, 112, 320`.
4. **One-way `{NAND}`-only inclusion and equal-depth caveat (`NandFormula`):**
   Every constant-free `{NAND}`-only formula of depth `d` converts to a constant-free alternating
   NNF formula of exact depth `d`, inheriting the `1000 ^ d * |P| ≤ 2 * 3043 ^ d` bound. The
   reverse equal-depth inclusion for positive-leaf `{NAND}` formulas fails (`x₀ && x₁` is not
   computed by any depth-`≤ 1` positive-leaf `NandFormula 2`). Standalone constants `false` and
   `true` trivially compile to lengths `0` and `1` (the latter requiring `[NeZero n]`);
   constant-folding arbitrary formulas can break strict alternation.

## Background and attribution

This development is an original formalization of a decoupled `D₈ ≤ A₆` central-commutator
compiler over `C_{2,2}`, building on the permutation branching-program framework of
[Barrington1989] and the bounded-width algebraic/formula-simulation lineage of
[Cleve1991] and [BenOrCleve1992].

## Main definitions

* `Cslib.Circuits.Boolean.BarringtonA6D8.DihedralEightData`: dihedral-8 generators in any group.
* `Cslib.Circuits.Boolean.BarringtonA6D8.IsDoubleTransposition`: cycle type `{2, 2}` in `S₆`.
* `Cslib.Circuits.Boolean.BarringtonA6D8.ChannelSpec`: Left/Right `D₈ ≤ A₆` channel parameters.
* `Cslib.Circuits.Boolean.BarringtonA6D8.IsConstFreeAltNNF`: constant-free alternating NNF
  predicate on canonical `Cslib.Circuits.Formula Boolean.signature n`.
* `Cslib.Circuits.Boolean.BarringtonA6D8.compileAltNNF`: computable alternating NNF compiler.
* `Cslib.Circuits.Boolean.BarringtonA6D8.NandFormula`: constant-free positive-leaf `{NAND}`
  formulas.

## Main results

* `Cslib.Circuits.Boolean.BarringtonA6D8.DihedralEightData.commutator_eq_ite`:
  the decoupled `4 × 8` central-commutator master lemma.
* `Cslib.Circuits.Boolean.BarringtonA6D8.card_doubleTransposition_a6`: `|C_{2,2}| = 45`.
* `Cslib.Circuits.Boolean.BarringtonA6D8.not_exists_dihedralEightData_a5`: `A₅` contains no `D₈`.
* `Cslib.Circuits.Boolean.BarringtonA6D8.exists_a6_program_of_isConstFreeAltNNF`:
  `1000 ^ d * |P| ≤ 2 * 3043 ^ d` for every target `σ ∈ C_{2,2}` in `A₆`.
* `Cslib.Circuits.Boolean.BarringtonA6D8.exists_perm6_program_of_isConstFreeAltNNF`:
  width-6 `Equiv.Perm (Fin 6)` corollary.
* `Cslib.Circuits.Boolean.BarringtonA6D8.exists_a6_program_of_nandFormula`:
  forward depth-preserving compilation for constant-free `{NAND}`-only formulas.
* `Cslib.Circuits.Boolean.BarringtonA6D8.not_exists_nandFormula_depth_le_one_and2`:
  equal-depth converse caveat for positive-leaf `{NAND}` formulas.

## References

* [D. A. Barrington, *Bounded-width polynomial-size branching programs recognize exactly those
  languages in NC¹*][Barrington1989]
* [M. Ben-Or and R. Cleve, *Computing Algebraic Formulas Using a Constant Number of
  Registers*][BenOrCleve1992]
* [R. Cleve, *Towards optimal simulations of formulas by bounded-width programs*][Cleve1991]
-/

public section

namespace Cslib.Circuits.Boolean.BarringtonA6D8

open Equiv Equiv.Perm Cslib.BranchingPrograms Cslib.Circuits Cslib.Circuits.Boolean
open scoped commutatorElement

/-! ### Section 1: Abstract `D₈ ≤ G` decoupled `4 × 8` central-commutator master lemma -/

/-- Involutory generators `g₀, h₀` of a dihedral subgroup of order `8` inside any group `G`:
`g₀² = h₀² = (g₀ h₀)⁴ = 1` and `(g₀ h₀)² ≠ 1`. -/
structure DihedralEightData (G : Type*) [Group G] where
  /-- First involution generator (left channel swap). -/
  g₀ : G
  /-- Second involution generator (right channel swap). -/
  h₀ : G
  /-- `g₀` has order dividing `2`. -/
  g₀_mul_self : g₀ * g₀ = 1
  /-- `h₀` has order dividing `2`. -/
  h₀_mul_self : h₀ * h₀ = 1
  /-- `g₀ * h₀` has order dividing `4`. -/
  gh_pow_four : (g₀ * h₀) ^ 4 = 1
  /-- `(g₀ * h₀)² ≠ 1`, ensuring exact order `8` for `⟨g₀, h₀⟩`. -/
  gh_sq_ne_one : (g₀ * h₀) ^ 2 ≠ 1

namespace DihedralEightData

variable {G : Type*} [Group G] (D : DihedralEightData G)

private theorem involution_mul_of_comm {G : Type*} [Group G] {x y : G}
    (hx : x * x = 1) (hy : y * y = 1) (hc : x * y = y * x) : (x * y) * (x * y) = 1 := by
  calc x * y * (x * y)
      = x * (y * x) * y := by group
    _ = x * (x * y) * y := by rw [← hc]
    _ = (x * x) * (y * y) := by group
    _ = 1 := by rw [hx, hy, mul_one]

/-- The non-identity central involution `a = ⁅g₀, h₀⁆` of `D₈`. -/
@[expose] def center : G :=
  ⁅D.g₀, D.h₀⁆

private theorem g₀_inv : D.g₀⁻¹ = D.g₀ :=
  inv_eq_of_mul_eq_one_right D.g₀_mul_self

private theorem h₀_inv : D.h₀⁻¹ = D.h₀ :=
  inv_eq_of_mul_eq_one_right D.h₀_mul_self

private theorem center_eq_sq : D.center = (D.g₀ * D.h₀) ^ 2 := by
  rw [center, commutatorElement_def, D.g₀_inv, D.h₀_inv, sq, mul_assoc]

/-- The central element `a` is not `1`. -/
theorem center_ne_one : D.center ≠ 1 := by
  rw [D.center_eq_sq]
  exact D.gh_sq_ne_one

/-- `a * a = 1`. -/
theorem center_mul_self : D.center * D.center = 1 := by
  rw [D.center_eq_sq, ← pow_add]
  exact D.gh_pow_four

private theorem center_inv : D.center⁻¹ = D.center :=
  inv_eq_of_mul_eq_one_right D.center_mul_self

private theorem gh_inv : (D.g₀ * D.h₀)⁻¹ = D.h₀ * D.g₀ := by
  rw [mul_inv_rev, D.g₀_inv, D.h₀_inv]

private theorem center_eq_hg_sq : D.center = (D.h₀ * D.g₀) ^ 2 := by
  calc D.center = D.center⁻¹ := D.center_inv.symm
    _ = ((D.g₀ * D.h₀) ^ 2)⁻¹ := by rw [D.center_eq_sq]
    _ = ((D.g₀ * D.h₀)⁻¹) ^ 2 := (inv_pow _ _).symm
    _ = (D.h₀ * D.g₀) ^ 2 := by rw [D.gh_inv]

private theorem comm_of_eq_sq_mul {x y c : G}
    (hxy : c = (x * y) ^ 2) (hyx : c = (y * x) ^ 2) : x * c = c * x := by
  conv_lhs => rw [hyx, sq]
  conv_rhs => rw [hxy, sq]
  group

private theorem g₀_comm_center : D.g₀ * D.center = D.center * D.g₀ :=
  comm_of_eq_sq_mul D.center_eq_sq D.center_eq_hg_sq

private theorem h₀_comm_center : D.h₀ * D.center = D.center * D.h₀ :=
  comm_of_eq_sq_mul D.center_eq_hg_sq D.center_eq_sq

private theorem conj_g₀_h₀ : D.g₀ * D.h₀ * D.g₀ = D.center * D.h₀ := by
  rw [center, commutatorElement_def, D.g₀_inv, D.h₀_inv]
  calc D.g₀ * D.h₀ * D.g₀
      = D.g₀ * D.h₀ * D.g₀ * (D.h₀ * D.h₀) := by rw [D.h₀_mul_self, mul_one]
    _ = D.g₀ * D.h₀ * D.g₀ * D.h₀ * D.h₀ := by group

private theorem g₀_mul_h₀ : D.g₀ * D.h₀ = D.center * (D.h₀ * D.g₀) := by
  calc D.g₀ * D.h₀
      = (D.g₀ * D.h₀ * D.g₀) * D.g₀ := by rw [mul_assoc, D.g₀_mul_self, mul_one]
    _ = D.center * (D.h₀ * D.g₀) := by rw [D.conj_g₀_h₀, mul_assoc]

/-- Left false region `L₀ = {1, a} = Z(D₈)`. -/
@[expose] def leftZero : Set G :=
  {1, D.center}

/-- Left true region `L₁ = {g₀, g₀ * a}`. -/
@[expose] def leftOne : Set G :=
  {D.g₀, D.g₀ * D.center}

/-- Right false region `R₀ = L₀ ∪ L₁ = {1, a, g₀, g₀ * a} ≅ V₄`. -/
@[expose] def rightZero : Set G :=
  D.leftZero ∪ D.leftOne

/-- Right true region `R₁ = h₀ • R₀ = {h₀, h₀ * a, h₀ * g₀, h₀ * g₀ * a}`. -/
@[expose] def rightOne : Set G :=
  {D.h₀, D.h₀ * D.center, D.h₀ * D.g₀, D.h₀ * D.g₀ * D.center}

private theorem g₀_not_mem_leftZero : D.g₀ ∉ D.leftZero := by
  rintro (hg | hg)
  · apply D.center_ne_one
    rw [center, hg, commutatorElement_one_left]
  · apply D.center_ne_one
    rw [D.center_eq_sq, sq, hg]
    exact involution_mul_of_comm D.center_mul_self D.h₀_mul_self D.h₀_comm_center.symm

/-- `L₀` and `L₁` are disjoint. -/
theorem disjoint_leftZero_leftOne : Disjoint D.leftZero D.leftOne := by
  rw [Set.disjoint_left]
  intro x hx0 hx1
  apply D.g₀_not_mem_leftZero
  rcases hx0 with rfl | rfl <;> rcases hx1 with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by
      calc D.g₀ = (D.g₀ * D.center) * D.center := by rw [mul_assoc, D.center_mul_self, mul_one]
        _ = D.center := by rw [← h, one_mul])
  · exact Or.inr h.symm
  · exact Or.inl (by
      calc D.g₀ = (D.g₀ * D.center) * D.center := by rw [mul_assoc, D.center_mul_self, mul_one]
        _ = D.center * D.center := by rw [← h]
        _ = 1 := D.center_mul_self)

private theorem h₀_not_mem_rightZero : D.h₀ ∉ D.rightZero := by
  rintro ((hh | hh) | (hh | hh))
  · exact D.center_ne_one (by rw [center, hh, commutatorElement_one_right])
  · apply D.center_ne_one
    rw [D.center_eq_sq, sq, hh]
    exact involution_mul_of_comm D.g₀_mul_self D.center_mul_self D.g₀_comm_center
  · apply D.gh_sq_ne_one
    rw [sq, hh, D.g₀_mul_self, mul_one]
  · apply D.gh_sq_ne_one
    rw [sq, hh, ← mul_assoc D.g₀ D.g₀ D.center, D.g₀_mul_self, one_mul]
    exact D.center_mul_self

private theorem mul_mem_rightZero {r s : G} (hr : r ∈ D.rightZero) (hs : s ∈ D.rightZero) :
    r * s ∈ D.rightZero := by
  rcases hr with (rfl | rfl) | (rfl | rfl) <;> rcases hs with (rfl | rfl) | (rfl | rfl)
  · exact Or.inl (Or.inl (one_mul 1))
  · exact Or.inl (Or.inr (one_mul _))
  · exact Or.inr (Or.inl (one_mul _))
  · exact Or.inr (Or.inr (one_mul _))
  · exact Or.inl (Or.inr (mul_one _))
  · exact Or.inl (Or.inl D.center_mul_self)
  · exact Or.inr (Or.inr D.g₀_comm_center.symm)
  · refine Or.inr (Or.inl ?_)
    rw [← mul_assoc, ← D.g₀_comm_center, mul_assoc, D.center_mul_self, mul_one]
  · exact Or.inr (Or.inl (mul_one _))
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl (Or.inl D.g₀_mul_self)
  · exact Or.inl (Or.inr (by rw [← mul_assoc, D.g₀_mul_self, one_mul]; rfl))
  · exact Or.inr (Or.inr (mul_one _))
  · exact Or.inr (Or.inl (by rw [mul_assoc, D.center_mul_self, mul_one]))
  · refine Or.inl (Or.inr ?_)
    rw [mul_assoc, ← D.g₀_comm_center, ← mul_assoc, D.g₀_mul_self, one_mul]
    rfl
  · exact Or.inl (Or.inl (involution_mul_of_comm D.g₀_mul_self D.center_mul_self D.g₀_comm_center))

private theorem exists_h₀_mul_of_mem_rightOne {y : G} (hy : y ∈ D.rightOne) :
    ∃ r ∈ D.rightZero, y = D.h₀ * r := by
  rcases hy with rfl | rfl | rfl | rfl
  · exact ⟨1, Or.inl (Or.inl rfl), (mul_one _).symm⟩
  · exact ⟨D.center, Or.inl (Or.inr rfl), rfl⟩
  · exact ⟨D.g₀, Or.inr (Or.inl rfl), rfl⟩
  · exact ⟨D.g₀ * D.center, Or.inr (Or.inr rfl), mul_assoc _ _ _⟩

/-- `R₀` and `R₁` are disjoint. -/
theorem disjoint_rightZero_rightOne : Disjoint D.rightZero D.rightOne := by
  rw [Set.disjoint_left]
  intro x hx0 hx1
  obtain ⟨r, hr, rfl⟩ := D.exists_h₀_mul_of_mem_rightOne hx1
  have hrinv : r * r = 1 := by
    rcases hr with (rfl | rfl) | (rfl | rfl)
    · exact one_mul 1
    · exact D.center_mul_self
    · exact D.g₀_mul_self
    · exact involution_mul_of_comm D.g₀_mul_self D.center_mul_self D.g₀_comm_center
  apply D.h₀_not_mem_rightZero
  rw [show D.h₀ = (D.h₀ * r) * r by rw [mul_assoc, hrinv, mul_one]]
  exact D.mul_mem_rightZero hx0 hr

/-- Left multiplication by `g₀` maps `L₀` into `L₁`. -/
theorem mul_left_g₀_mem_leftOne {x : G} (hx : x ∈ D.leftZero) : D.g₀ * x ∈ D.leftOne := by
  rcases hx with rfl | rfl
  · exact Or.inl (mul_one _)
  · exact Or.inr rfl

/-- Left multiplication by `g₀` maps `L₁` into `L₀`. -/
theorem mul_left_g₀_mem_leftZero {x : G} (hx : x ∈ D.leftOne) : D.g₀ * x ∈ D.leftZero := by
  rcases hx with rfl | rfl
  · exact Or.inl D.g₀_mul_self
  · exact Or.inr (by rw [← mul_assoc, D.g₀_mul_self, one_mul]; rfl)

/-- Left multiplication by `h₀` maps `R₀` into `R₁`. -/
theorem mul_left_h₀_mem_rightOne {y : G} (hy : y ∈ D.rightZero) : D.h₀ * y ∈ D.rightOne := by
  rcases hy with (rfl | rfl) | (rfl | rfl)
  · exact Or.inl (mul_one _)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (mul_assoc _ _ _).symm))

/-- Left multiplication by `h₀` maps `R₁` into `R₀`. -/
theorem mul_left_h₀_mem_rightZero {y : G} (hy : y ∈ D.rightOne) : D.h₀ * y ∈ D.rightZero := by
  rcases hy with rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl D.h₀_mul_self)
  · exact Or.inl (Or.inr (by rw [← mul_assoc, D.h₀_mul_self, one_mul]; rfl))
  · exact Or.inr (Or.inl (by rw [← mul_assoc, D.h₀_mul_self, one_mul]))
  · exact Or.inr (Or.inr (by rw [← mul_assoc, ← mul_assoc, D.h₀_mul_self, one_mul]; rfl))

private theorem closure_subset_rightUnion :
    (Subgroup.closure ({D.g₀, D.h₀} : Set G) : Set G) ⊆ D.rightZero ∪ D.rightOne := by
  let S : Set G := D.rightZero ∪ D.rightOne
  have hmul_g : ∀ x ∈ S, D.g₀ * x ∈ S := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (D.mul_mem_rightZero (Or.inr (Or.inl rfl)) hx)
    · obtain ⟨r, hr, rfl⟩ := D.exists_h₀_mul_of_mem_rightOne hx
      have heq : D.g₀ * (D.h₀ * r) = D.h₀ * (D.center * (D.g₀ * r)) := by
        calc D.g₀ * (D.h₀ * r)
            = (D.g₀ * D.h₀) * r := (mul_assoc _ _ _).symm
          _ = D.center * (D.h₀ * D.g₀) * r := by rw [D.g₀_mul_h₀]
          _ = (D.center * D.h₀) * (D.g₀ * r) := by group
          _ = D.h₀ * (D.center * (D.g₀ * r)) := by rw [← D.h₀_comm_center, mul_assoc]
      rw [heq]
      exact Or.inr (D.mul_left_h₀_mem_rightOne
        (D.mul_mem_rightZero (Or.inl (Or.inr rfl)) (D.mul_mem_rightZero (Or.inr (Or.inl rfl)) hr)))
  have hmul_h : ∀ x ∈ S, D.h₀ * x ∈ S := fun x hx =>
    hx.elim (fun h => Or.inr (D.mul_left_h₀_mem_rightOne h))
      (fun h => Or.inl (D.mul_left_h₀_mem_rightZero h))
  intro x hx
  have hboth : (∀ z ∈ S, x * z ∈ S) ∧ (∀ z ∈ S, x⁻¹ * z ∈ S) := by
    refine Subgroup.closure_induction
      (p := fun y _ => (∀ z ∈ S, y * z ∈ S) ∧ (∀ z ∈ S, y⁻¹ * z ∈ S)) ?_ ?_ ?_ ?_ hx
    · rintro y (rfl | rfl)
      · exact ⟨hmul_g, fun z hz => D.g₀_inv.symm ▸ hmul_g z hz⟩
      · exact ⟨hmul_h, fun z hz => D.h₀_inv.symm ▸ hmul_h z hz⟩
    · exact ⟨fun z hz => by rwa [one_mul], fun z hz => by rwa [inv_one, one_mul]⟩
    · rintro u v _ _ ⟨hu, hu'⟩ ⟨hv, hv'⟩
      refine ⟨fun z hz => ?_, fun z hz => ?_⟩
      · rw [mul_assoc]
        exact hu _ (hv z hz)
      · rw [mul_inv_rev, mul_assoc]
        exact hv' _ (hu' z hz)
    · rintro y _ ⟨hy, hy'⟩
      exact ⟨hy', fun z hz => (inv_inv y).symm ▸ hy z hz⟩
  simpa only [mul_one] using hboth.1 1 (Or.inl (Or.inl (Or.inl rfl)))

/-- Exact subgroup order: `⟨g₀, h₀⟩` has cardinality `8`. -/
theorem card_closure_eq_eight :
    Nat.card (Subgroup.closure ({D.g₀, D.h₀} : Set G)) = 8 := by
  classical
  let elems : Bool × Bool × Bool → G
    | (bH, bG, bA) =>
      (if bH then D.h₀ else 1) * ((if bG then D.g₀ else 1) * (if bA then D.center else 1))
  have hmem : ∀ p, elems p ∈ Subgroup.closure ({D.g₀, D.h₀} : Set G) := by
    have hg : D.g₀ ∈ Subgroup.closure ({D.g₀, D.h₀} : Set G) := Subgroup.subset_closure (by simp)
    have hh : D.h₀ ∈ Subgroup.closure ({D.g₀, D.h₀} : Set G) := Subgroup.subset_closure (by simp)
    have ha : D.center ∈ Subgroup.closure ({D.g₀, D.h₀} : Set G) := by
      rw [D.center_eq_sq, sq]
      exact mul_mem (mul_mem hg hh) (mul_mem hg hh)
    rintro ⟨bH, bG, bA⟩
    refine mul_mem ?_ (mul_mem ?_ ?_)
    · cases bH <;> simp [one_mem, hh]
    · cases bG <;> simp [one_mem, hg]
    · cases bA <;> simp [one_mem, ha]
  have hR0 : ∀ bG bA, elems (false, bG, bA) ∈ D.rightZero := by
    intro bG bA
    cases bG <;> cases bA <;> simp [elems, rightZero, leftZero, leftOne]
  have hL01 : ∀ a1 a2 : Bool,
      (1 : G) * (if a1 then D.center else 1) ≠ D.g₀ * (if a2 then D.center else 1) := by
    intro a1 a2 heq
    have h0 : (1 : G) * (if a1 then D.center else 1) ∈ D.leftZero := by
      cases a1 <;> simp [leftZero]
    have h1 : D.g₀ * (if a2 then D.center else 1) ∈ D.leftOne := by
      cases a2 <;> simp [leftOne]
    exact Set.disjoint_left.mp D.disjoint_leftZero_leftOne h0 (heq ▸ h1)
  have hinj : Function.Injective elems := by
    rintro ⟨h1, g1, a1⟩ ⟨h2, g2, a2⟩ heq
    have hEqH : h1 = h2 := by
      have hdisj := Set.disjoint_left.mp D.disjoint_rightZero_rightOne
      cases h1 <;> cases h2
      · rfl
      · exact False.elim (hdisj (hR0 g1 a1)
          (heq ▸ D.mul_left_h₀_mem_rightOne (by simpa [elems] using hR0 g2 a2)))
      · exact False.elim (hdisj (hR0 g2 a2)
          (heq.symm ▸ D.mul_left_h₀_mem_rightOne (by simpa [elems] using hR0 g1 a1)))
      · rfl
    subst hEqH
    have heq' : (if g1 then D.g₀ else 1) * (if a1 then D.center else 1) =
        (if g2 then D.g₀ else 1) * (if a2 then D.center else 1) := mul_left_cancel heq
    have hEqG : g1 = g2 := by
      cases g1 <;> cases g2
      · rfl
      · exact False.elim (hL01 a1 a2 (by simpa using heq'))
      · exact False.elim (hL01 a2 a1 (by simpa using heq'.symm))
      · rfl
    subst hEqG
    have heq'' : (if a1 then D.center else 1) = (if a2 then D.center else 1) := mul_left_cancel heq'
    have hEqA : a1 = a2 := by
      cases a1 <;> cases a2
      · rfl
      · exact absurd heq''.symm D.center_ne_one
      · exact absurd heq'' D.center_ne_one
      · rfl
    subst hEqA
    rfl
  let f : Bool × Bool × Bool → Subgroup.closure ({D.g₀, D.h₀} : Set G) := fun p => ⟨elems p, hmem p⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun i j h => hinj (congrArg Subtype.val h), fun ⟨x, hx⟩ => ?_⟩
    rcases D.closure_subset_rightUnion hx with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl | rfl | rfl)
    · exact ⟨(false, false, false), Subtype.ext (by simp [f, elems])⟩
    · exact ⟨(false, false, true), Subtype.ext (by simp [f, elems])⟩
    · exact ⟨(false, true, false), Subtype.ext (by simp [f, elems])⟩
    · exact ⟨(false, true, true), Subtype.ext (by simp [f, elems])⟩
    · exact ⟨(true, false, false), Subtype.ext (by simp [f, elems])⟩
    · exact ⟨(true, false, true), Subtype.ext (by simp [f, elems])⟩
    · exact ⟨(true, true, false), Subtype.ext (by simp [f, elems])⟩
    · exact ⟨(true, true, true), Subtype.ext (by simp [f, elems, mul_assoc])⟩
  rw [← Nat.card_eq_of_bijective f hbij]
  simp

/-- `L₀` is central in `D₈`, so `⁅x, y⁆ = 1` for `x ∈ L₀` and `y ∈ R₀ ∪ R₁`. -/
theorem commutator_eq_one_of_mem_leftZero {x y : G} (hx : x ∈ D.leftZero)
    (hy : y ∈ D.rightZero ∪ D.rightOne) : ⁅x, y⁆ = 1 := by
  have hcomm : x * y = y * x := by
    rcases hx with rfl | rfl
    · rw [one_mul, mul_one]
    · rcases hy with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl | rfl | rfl)
      · rw [mul_one, one_mul]
      · rfl
      · exact D.g₀_comm_center.symm
      · rw [← mul_assoc, ← D.g₀_comm_center, mul_assoc]
      · exact D.h₀_comm_center.symm
      · rw [← mul_assoc, ← D.h₀_comm_center, mul_assoc]
      · rw [← mul_assoc, ← D.h₀_comm_center, mul_assoc, ← D.g₀_comm_center, mul_assoc]
      · rw [← mul_assoc, ← mul_assoc, ← D.h₀_comm_center, mul_assoc D.h₀, ← D.g₀_comm_center]
        group
  rw [commutatorElement_def, hcomm]
  group

/-- `R₀ = L₀ ∪ L₁` is abelian, so `⁅x, y⁆ = 1` for `x ∈ L₁` and `y ∈ R₀`. -/
theorem commutator_eq_one_of_mem_rightZero {x y : G} (hx : x ∈ D.leftOne) (hy : y ∈ D.rightZero) :
    ⁅x, y⁆ = 1 := by
  have hcomm : x * y = y * x := by
    rcases hx with rfl | rfl <;> rcases hy with (rfl | rfl) | (rfl | rfl)
    · rw [mul_one, one_mul]
    · exact D.g₀_comm_center
    · rfl
    · rw [mul_assoc D.g₀ D.center, ← D.g₀_comm_center, ← mul_assoc]
    · rw [mul_one, one_mul]
    · rw [← mul_assoc D.center, ← D.g₀_comm_center]
    · rw [mul_assoc, ← D.g₀_comm_center, ← mul_assoc]
    · rfl
  rw [commutatorElement_def, hcomm]
  group

/-- For every `x ∈ L₁` and `y ∈ R₁`, `⁅x, y⁆ = a`. -/
theorem commutator_eq_center_of_mem_leftOne_rightOne {x y : G} (hx : x ∈ D.leftOne)
    (hy : y ∈ D.rightOne) : ⁅x, y⁆ = D.center := by
  obtain ⟨r, hr, rfl⟩ := D.exists_h₀_mul_of_mem_rightOne hy
  have hg₀r : D.g₀ * r = r * D.g₀ := by
    rcases hr with (rfl | rfl) | (rfl | rfl)
    · rw [mul_one, one_mul]
    · exact D.g₀_comm_center
    · rfl
    · rw [mul_assoc D.g₀ D.center, ← D.g₀_comm_center, ← mul_assoc]
  have hconj : x * (D.h₀ * r) * x⁻¹ = D.center * (D.h₀ * r) := by
    have hbase : D.g₀ * (D.h₀ * r) * D.g₀⁻¹ = D.center * (D.h₀ * r) := by
      rw [D.g₀_inv]
      calc D.g₀ * (D.h₀ * r) * D.g₀
          = (D.g₀ * D.h₀) * (r * D.g₀) := by group
        _ = (D.g₀ * D.h₀) * (D.g₀ * r) := by rw [hg₀r]
        _ = (D.g₀ * D.h₀ * D.g₀) * r := by group
        _ = D.center * (D.h₀ * r) := by rw [D.conj_g₀_h₀, mul_assoc]
    rcases hx with rfl | rfl
    · exact hbase
    · have hca : D.center * (D.h₀ * r) = (D.h₀ * r) * D.center := by
        have h1 := D.commutator_eq_one_of_mem_leftZero (Or.inr rfl)
          (Or.inr (D.mul_left_h₀_mem_rightOne hr))
        rw [commutatorElement_def] at h1
        calc D.center * (D.h₀ * r)
            = (D.center * (D.h₀ * r) * D.center⁻¹ * (D.h₀ * r)⁻¹) *
                ((D.h₀ * r) * D.center) := by group
          _ = (D.h₀ * r) * D.center := by rw [h1, one_mul]
      calc D.g₀ * D.center * (D.h₀ * r) * (D.g₀ * D.center)⁻¹
          = D.g₀ * (D.center * (D.h₀ * r)) * D.center⁻¹ * D.g₀⁻¹ := by
              rw [mul_inv_rev]
              group
        _ = D.g₀ * ((D.h₀ * r) * D.center) * D.center⁻¹ * D.g₀⁻¹ := by rw [hca]
        _ = D.g₀ * (D.h₀ * r) * D.g₀⁻¹ := by group
        _ = D.center * (D.h₀ * r) := hbase
  rw [commutatorElement_def, hconj]
  group

/-- **Decoupled `4 × 8` central-commutator master lemma:** for every `x ∈ L₀ ∪ L₁` and
`y ∈ R₀ ∪ R₁`, `⁅x, y⁆ = a` if `x ∈ L₁ ∧ y ∈ R₁` and `⁅x, y⁆ = 1` otherwise. -/
theorem commutator_eq_ite {x y : G} [Decidable (x ∈ D.leftOne ∧ y ∈ D.rightOne)]
    (hx : x ∈ D.leftZero ∪ D.leftOne) (hy : y ∈ D.rightZero ∪ D.rightOne) :
    ⁅x, y⁆ = if x ∈ D.leftOne ∧ y ∈ D.rightOne then D.center else 1 := by
  split_ifs with h
  · exact D.commutator_eq_center_of_mem_leftOne_rightOne h.1 h.2
  · rcases hx with hx0 | hx1
    · exact D.commutator_eq_one_of_mem_leftZero hx0 hy
    · rcases hy with hy0 | hy1
      · exact D.commutator_eq_one_of_mem_rightZero hx1 hy0
      · exact absurd ⟨hx1, hy1⟩ h

end DihedralEightData

/-- `A₅` (`|A₅| = 60`) contains no dihedral subgroup of order `8` (`8 ∤ 60`). -/
theorem not_exists_dihedralEightData_a5 : IsEmpty (DihedralEightData (alternatingGroup (Fin 5))) :=
  ⟨fun D => by
    have hdvd : Nat.card (Subgroup.closure ({D.g₀, D.h₀} : Set (alternatingGroup (Fin 5)))) ∣
        Nat.card (alternatingGroup (Fin 5)) :=
      Subgroup.card_subgroup_dvd_card _
    rw [D.card_closure_eq_eight] at hdvd
    have h60 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]
      decide
    rw [h60] at hdvd
    exact absurd hdvd (by decide)⟩

/-! ### Section 2: Exact `A₆` instantiation inside `C_{2,2}` (`|C_{2,2}| = 45`) -/

/-- A permutation of `Fin 6` lies in the double-transposition class `C_{2,2}` iff its cycle type
is `{2, 2}`. -/
@[expose] def IsDoubleTransposition (σ : Perm (Fin 6)) : Prop :=
  σ.cycleType = {2, 2}

/-- Every double transposition in `S₆` is even (`∈ A₆`). -/
theorem IsDoubleTransposition.mem_alternatingGroup {σ : Perm (Fin 6)}
    (h : IsDoubleTransposition σ) : σ ∈ alternatingGroup (Fin 6) := by
  rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_of_cycleType, h]
  rfl

/-- Every double transposition is an involution (`σ * σ = 1`). -/
theorem IsDoubleTransposition.mul_self {σ : Perm (Fin 6)} (h : IsDoubleTransposition σ) :
    σ * σ = 1 := by
  have hord : orderOf σ = 2 := by
    rw [← lcm_cycleType, h]
    decide
  rw [← sq, ← hord, pow_orderOf_eq_one]

/-- Every double transposition is non-identity. -/
theorem IsDoubleTransposition.ne_one {σ : Perm (Fin 6)} (h : IsDoubleTransposition σ) :
    σ ≠ 1 := by
  rintro rfl
  simp [IsDoubleTransposition] at h

private theorem mem_alt_two_swaps {i j k l : Fin 6} (h1 : i ≠ j) (h2 : k ≠ l) :
    Equiv.swap i j * Equiv.swap k l ∈ alternatingGroup (Fin 6) := by
  rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap h1, Equiv.Perm.sign_swap h2]
  rfl

private theorem mem_alt_four_swaps {a b c d e f g h : Fin 6}
    (h1 : a ≠ b) (h2 : c ≠ d) (h3 : e ≠ f) (h4 : g ≠ h) :
    Equiv.swap a b * Equiv.swap c d * Equiv.swap e f * Equiv.swap g h ∈
      alternatingGroup (Fin 6) := by
  rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_mul,
    Equiv.Perm.sign_swap h1, Equiv.Perm.sign_swap h2,
    Equiv.Perm.sign_swap h3, Equiv.Perm.sign_swap h4]
  rfl

/-- Shorthand for the alternating group `A₆`. -/
abbrev A6 : Type := alternatingGroup (Fin 6)

/-- Reference double transposition `a₆ = (0 1)(2 3) = ![1, 0, 3, 2, 4, 5]` in `A₆`. -/
@[expose] def a6 : A6 :=
  ⟨⟨![1, 0, 3, 2, 4, 5], ![1, 0, 3, 2, 4, 5], by decide, by decide⟩, by
    rw [show (⟨![1, 0, 3, 2, 4, 5], ![1, 0, 3, 2, 4, 5], by decide, by decide⟩ : Perm (Fin 6)) =
      Equiv.swap 0 1 * Equiv.swap 2 3 by decide]
    exact mem_alt_two_swaps (by decide) (by decide)⟩

/-- Left swap involution `g₀ = (2 3)(4 5) = ![0, 1, 3, 2, 5, 4]` in `A₆`. -/
@[expose] def g0 : A6 :=
  ⟨⟨![0, 1, 3, 2, 5, 4], ![0, 1, 3, 2, 5, 4], by decide, by decide⟩, by
    rw [show (⟨![0, 1, 3, 2, 5, 4], ![0, 1, 3, 2, 5, 4], by decide, by decide⟩ : Perm (Fin 6)) =
      Equiv.swap 2 3 * Equiv.swap 4 5 by decide]
    exact mem_alt_two_swaps (by decide) (by decide)⟩

/-- Right swap involution `h₀ = (0 2)(1 3) = ![2, 3, 0, 1, 4, 5]` in `A₆`. -/
@[expose] def h0 : A6 :=
  ⟨⟨![2, 3, 0, 1, 4, 5], ![2, 3, 0, 1, 4, 5], by decide, by decide⟩, by
    rw [show (⟨![2, 3, 0, 1, 4, 5], ![2, 3, 0, 1, 4, 5], by decide, by decide⟩ : Perm (Fin 6)) =
      Equiv.swap 0 2 * Equiv.swap 1 3 by decide]
    exact mem_alt_two_swaps (by decide) (by decide)⟩

/-- Left conjugator `c₁ = (2 4)(3 5) = ![0, 1, 4, 5, 2, 3]` in `A₆`. -/
@[expose] def c1 : A6 :=
  ⟨⟨![0, 1, 4, 5, 2, 3], ![0, 1, 4, 5, 2, 3], by decide, by decide⟩, by
    rw [show (⟨![0, 1, 4, 5, 2, 3], ![0, 1, 4, 5, 2, 3], by decide, by decide⟩ : Perm (Fin 6)) =
      Equiv.swap 2 4 * Equiv.swap 3 5 by decide]
    exact mem_alt_two_swaps (by decide) (by decide)⟩

/-- Left conjugator `c₂ = (0 4)(1 5) = ![4, 5, 2, 3, 0, 1]` in `A₆`. -/
@[expose] def c2 : A6 :=
  ⟨⟨![4, 5, 2, 3, 0, 1], ![4, 5, 2, 3, 0, 1], by decide, by decide⟩, by
    rw [show (⟨![4, 5, 2, 3, 0, 1], ![4, 5, 2, 3, 0, 1], by decide, by decide⟩ : Perm (Fin 6)) =
      Equiv.swap 0 4 * Equiv.swap 1 5 by decide]
    exact mem_alt_two_swaps (by decide) (by decide)⟩

/-- Right conjugator `d₁ = (1 2)(4 5) = ![0, 2, 1, 3, 5, 4]` in `A₆`. -/
@[expose] def d1 : A6 :=
  ⟨⟨![0, 2, 1, 3, 5, 4], ![0, 2, 1, 3, 5, 4], by decide, by decide⟩, by
    rw [show (⟨![0, 2, 1, 3, 5, 4], ![0, 2, 1, 3, 5, 4], by decide, by decide⟩ : Perm (Fin 6)) =
      Equiv.swap 1 2 * Equiv.swap 4 5 by decide]
    exact mem_alt_two_swaps (by decide) (by decide)⟩

/-- Right conjugator `d₂ = (1 3)(4 5) = ![0, 3, 2, 1, 5, 4]` in `A₆`. -/
@[expose] def d2 : A6 :=
  ⟨⟨![0, 3, 2, 1, 5, 4], ![0, 3, 2, 1, 5, 4], by decide, by decide⟩, by
    rw [show (⟨![0, 3, 2, 1, 5, 4], ![0, 3, 2, 1, 5, 4], by decide, by decide⟩ : Perm (Fin 6)) =
      Equiv.swap 1 3 * Equiv.swap 4 5 by decide]
    exact mem_alt_two_swaps (by decide) (by decide)⟩

private theorem a6_val_eq_swaps : (a6 : Perm (Fin 6)) = Equiv.swap 0 1 * Equiv.swap 2 3 := by
  decide

/-- `a₆` belongs to `C_{2,2}`. -/
theorem isDoubleTransposition_a6 : IsDoubleTransposition (a6 : Perm (Fin 6)) := by
  rw [IsDoubleTransposition, a6_val_eq_swaps]
  exact Equiv.Perm.cycleType_swap_mul_swap_of_nodup (by decide)

private theorem isDoubleTransposition_of_conj {x c : A6} (h : c * a6 * c⁻¹ = x) :
    IsDoubleTransposition (x : Perm (Fin 6)) := by
  have hx : (x : Perm (Fin 6)) = (c : Perm (Fin 6)) * (a6 : Perm (Fin 6)) * (c : Perm (Fin 6))⁻¹ :=
    congrArg Subtype.val h.symm
  rw [IsDoubleTransposition, hx, cycleType_conj]
  exact isDoubleTransposition_a6

private theorem a6_mul_self : a6 * a6 = 1 := by decide

/-- `C_{2,2}` forms a single conjugacy class in `A₆` (it does not split from `S₆` because the
odd transposition `swap 4 5` commutes with `a₆`). -/
theorem exists_conj_a6_eq {σ : A6} (hσ : IsDoubleTransposition (σ : Perm (Fin 6))) :
    ∃ c : A6, c * a6 * c⁻¹ = σ := by
  have hconj : IsConj (a6 : Perm (Fin 6)) (σ : Perm (Fin 6)) :=
    Equiv.Perm.isConj_iff_cycleType_eq.mpr (isDoubleTransposition_a6.trans hσ.symm)
  obtain ⟨u, hu⟩ := hconj
  rw [SemiconjBy] at hu
  let w : Perm (Fin 6) := (u : Perm (Fin 6))
  have hmul : w * (a6 : Perm (Fin 6)) * w⁻¹ = (σ : Perm (Fin 6)) := by
    rw [show w * (a6 : Perm (Fin 6)) = (σ : Perm (Fin 6)) * w from hu, mul_inv_cancel_right]
  rcases Int.units_eq_one_or (Perm.sign w) with hs | hs
  · refine ⟨⟨w, hs⟩, Subtype.ext hmul⟩
  · let t : Perm (Fin 6) := Equiv.swap 4 5
    have ht_sign : Perm.sign t = -1 := Perm.sign_swap (by decide)
    have ht_comm : t * (a6 : Perm (Fin 6)) * t⁻¹ = (a6 : Perm (Fin 6)) := by decide
    have hut_sign : Perm.sign (w * t) = 1 := by
      rw [map_mul, hs, ht_sign]
      rfl
    refine ⟨⟨w * t, hut_sign⟩, Subtype.ext ?_⟩
    change (w * t) * (a6 : Perm (Fin 6)) * (w * t)⁻¹ = (σ : Perm (Fin 6))
    calc (w * t) * (a6 : Perm (Fin 6)) * (w * t)⁻¹
        = w * (t * (a6 : Perm (Fin 6)) * t⁻¹) * w⁻¹ := by group
      _ = w * (a6 : Perm (Fin 6)) * w⁻¹ := by rw [ht_comm]
      _ = (σ : Perm (Fin 6)) := hmul

/-- Exact size of the double-transposition class in `A₆`: `|C_{2,2}| = 45`. -/
theorem card_doubleTransposition_a6 :
    Nat.card {σ : A6 // IsDoubleTransposition (σ : Perm (Fin 6))} = 45 := by
  classical
  let e : {σ : A6 // IsDoubleTransposition (σ : Perm (Fin 6))} ≃
      ({σ : Perm (Fin 6) | σ.cycleType = {2, 2}} : Finset (Perm (Fin 6))) :=
    { toFun := fun ⟨⟨σ, _⟩, hσ⟩ => ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ⟩⟩
      invFun := fun ⟨σ, hσ⟩ =>
        have hdt : IsDoubleTransposition σ := (Finset.mem_filter.1 hσ).2
        ⟨⟨σ, hdt.mem_alternatingGroup⟩, hdt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Equiv.Perm.card_of_cycleType (Fin 6) ({2, 2} : Multiset ℕ)]
  have hcond : ({2, 2} : Multiset ℕ).sum ≤ Fintype.card (Fin 6) ∧
      ∀ a ∈ ({2, 2} : Multiset ℕ), 2 ≤ a := by decide
  simp only [hcond]
  decide

/-- Concrete `D₈ ≤ A₆` instance generated by `g₀ = (2 3)(4 5)` and `h₀ = (0 2)(1 3)`. -/
@[expose] def a6Dihedral : DihedralEightData A6 where
  g₀ := g0
  h₀ := h0
  g₀_mul_self := by decide
  h₀_mul_self := by decide
  gh_pow_four := by decide
  gh_sq_ne_one := by decide

/-- The central involution of `a6Dihedral` is `a₆ = (0 1)(2 3)`. -/
theorem a6Dihedral_center : a6Dihedral.center = a6 := by decide

/-! ### Section 3: Zero-overhead `MonoidProgram` operators and unified channel constructors -/

private def mulLeftNonempty {ι α M : Type*} [Monoid M] (g : M) (P : MonoidProgram ι α M) :
    MonoidProgram ι α M :=
  match P.toList with
  | [] => 1
  | I :: l => FreeMonoid.ofList (I.map (g * ·) :: l)

private theorem length_mulLeftNonempty {ι α M : Type*} [Monoid M] (g : M)
    (P : MonoidProgram ι α M) : (mulLeftNonempty g P).toList.length = P.toList.length := by
  unfold mulLeftNonempty
  cases h : P.toList with
  | nil => rfl
  | cons I l => simp

private theorem toList_mulLeftNonempty_ne_nil {ι α M : Type*} [Monoid M] (g : M)
    {P : MonoidProgram ι α M} (hP : P.toList ≠ []) : (mulLeftNonempty g P).toList ≠ [] := by
  intro h
  have := length_mulLeftNonempty g P
  rw [h, List.length_nil] at this
  exact hP (List.eq_nil_of_length_eq_zero this.symm)

private theorem eval_mulLeftNonempty {ι α M : Type*} [Monoid M] (g : M)
    {P : MonoidProgram ι α M} (hP : P.toList ≠ []) (x : ι → α) :
    (mulLeftNonempty g P).eval x = g * P.eval x := by
  unfold mulLeftNonempty
  cases h : P.toList with
  | nil => exact absurd h hP
  | cons I l => simp [MonoidProgram.eval_eq_prod, h, mul_assoc]

private theorem toList_map_ne_nil {ι α M N : Type*} [Monoid M] [Monoid N] (f : M →* N)
    {P : MonoidProgram ι α M} (hP : P.toList ≠ []) : (P.map f).toList ≠ [] := by
  intro h
  have hlen := MonoidProgram.length_map f P
  rw [h, List.length_nil] at hlen
  exact hP (List.eq_nil_of_length_eq_zero hlen.symm)

private def negateA6 {ι : Type*} (P : MonoidProgram ι Bool A6) : MonoidProgram ι Bool A6 :=
  mulLeftNonempty a6 P

private theorem length_negateA6 {ι : Type*} (P : MonoidProgram ι Bool A6) :
    (negateA6 P).toList.length = P.toList.length :=
  length_mulLeftNonempty a6 P

private theorem toList_negateA6_ne_nil {ι : Type*} {P : MonoidProgram ι Bool A6}
    (hP : P.toList ≠ []) : (negateA6 P).toList ≠ [] :=
  toList_mulLeftNonempty_ne_nil a6 hP

private theorem computes_negateA6 {ι : Type*} {P : MonoidProgram ι Bool A6} {f : (ι → Bool) → Bool}
    (hPne : P.toList ≠ []) (hP : P.Computes a6 f) :
    (negateA6 P).Computes a6 (fun x => !f x) := fun x => by
  rw [negateA6, eval_mulLeftNonempty a6 hPne, hP x]
  cases hf : f x <;> simp [hf, a6_mul_self]

/-- A program *channel-computes* `f` into `(S₀, S₁)` if it evaluates inside `S₁` when `f x = true`
and inside `S₀` when `f x = false`. -/
@[expose] def ChannelComputes {ι G : Type*} [Group G] (P : MonoidProgram ι Bool G)
    (S₀ S₁ : Set G) (f : (ι → Bool) → Bool) : Prop :=
  ∀ x, if f x then P.eval x ∈ S₁ else P.eval x ∈ S₀

/-- Parameters for a Left or Right channel of the `D₈ ≤ A₆` decoupled engine. -/
structure ChannelSpec where
  /-- False output region (`L₀` or `R₀`). -/
  zeroSet : Set A6
  /-- True output region (`L₁` or `R₁`). -/
  oneSet : Set A6
  /-- Involution swapping `zeroSet ↔ oneSet` (`g₀` or `h₀`). -/
  sw : A6
  /-- First channel conjugator element (`c₁` or `d₁`). -/
  e1 : A6
  /-- Second channel conjugator element (`c₂` or `d₂`). -/
  e2 : A6
  /-- Explicit `A₆` element conjugating `a₆` to `sw`. -/
  cSw : A6
  /-- Explicit `A₆` element conjugating `a₆` to `e1`. -/
  cE1 : A6
  /-- Explicit `A₆` element conjugating `a₆` to `e2`. -/
  cE2 : A6
  /-- Proof that `cSw` conjugates `a₆` to `sw`. -/
  cSw_spec : cSw * a6 * cSw⁻¹ = sw
  /-- Proof that `cE1` conjugates `a₆` to `e1`. -/
  cE1_spec : cE1 * a6 * cE1⁻¹ = e1
  /-- Proof that `cE2` conjugates `a₆` to `e2`. -/
  cE2_spec : cE2 * a6 * cE2⁻¹ = e2
  /-- `1 ∈ zeroSet`. -/
  one_mem_zero : (1 : A6) ∈ zeroSet
  /-- `a₆ ∈ zeroSet`. -/
  a6_mem_zero : a6 ∈ zeroSet
  /-- `sw ∈ oneSet`. -/
  sw_mem_one : sw ∈ oneSet
  /-- `e₁ * a₆ * e₁⁻¹ ∈ oneSet`. -/
  conj_e1_mem_one : e1 * a6 * e1⁻¹ ∈ oneSet
  /-- `e₂ * a₆ * e₂⁻¹ ∈ oneSet`. -/
  conj_e2_mem_one : e2 * a6 * e2⁻¹ ∈ oneSet
  /-- `(e₁ * e₂) * a₆ * (e₁ * e₂)⁻¹ ∈ oneSet`. -/
  conj_e1e2_mem_one : (e1 * e2) * a6 * (e1 * e2)⁻¹ ∈ oneSet
  /-- Left multiplication by `sw` maps `zeroSet` into `oneSet`. -/
  sw_zero_to_one : ∀ {x}, x ∈ zeroSet → sw * x ∈ oneSet
  /-- Left multiplication by `sw` maps `oneSet` into `zeroSet`. -/
  sw_one_to_zero : ∀ {x}, x ∈ oneSet → sw * x ∈ zeroSet

/-- Left channel `(L₀, L₁)` with `(sw, e₁, e₂) = (g₀, c₁, c₂)`. -/
def leftChannel : ChannelSpec where
  zeroSet := a6Dihedral.leftZero
  oneSet := a6Dihedral.leftOne
  sw := g0
  e1 := c1
  e2 := c2
  cSw :=
    ⟨⟨![2, 3, 4, 5, 0, 1], ![4, 5, 0, 1, 2, 3], by decide, by decide⟩, by
      rw [show (⟨![2, 3, 4, 5, 0, 1], ![4, 5, 0, 1, 2, 3], by decide, by decide⟩ : Perm (Fin 6)) =
        Equiv.swap 0 4 * Equiv.swap 0 2 * Equiv.swap 1 5 * Equiv.swap 1 3 by decide]
      exact mem_alt_four_swaps (by decide) (by decide) (by decide) (by decide)⟩
  cE1 :=
    ⟨⟨![2, 4, 3, 5, 1, 0], ![5, 4, 0, 2, 1, 3], by decide, by decide⟩, by
      rw [show (⟨![2, 4, 3, 5, 1, 0], ![5, 4, 0, 2, 1, 3], by decide, by decide⟩ : Perm (Fin 6)) =
        Equiv.swap 0 5 * Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 1 4 by decide]
      exact mem_alt_four_swaps (by decide) (by decide) (by decide) (by decide)⟩
  cE2 :=
    ⟨⟨![0, 4, 1, 5, 3, 2], ![0, 2, 5, 4, 1, 3], by decide, by decide⟩, by
      rw [show (⟨![0, 4, 1, 5, 3, 2], ![0, 2, 5, 4, 1, 3], by decide, by decide⟩ : Perm (Fin 6)) =
        Equiv.swap 1 2 * Equiv.swap 1 5 * Equiv.swap 1 3 * Equiv.swap 1 4 by decide]
      exact mem_alt_four_swaps (by decide) (by decide) (by decide) (by decide)⟩
  cSw_spec := by decide
  cE1_spec := by decide
  cE2_spec := by decide
  one_mem_zero := Or.inl rfl
  a6_mem_zero := Or.inr a6Dihedral_center.symm
  sw_mem_one := Or.inl rfl
  conj_e1_mem_one := Or.inr (by rw [a6Dihedral_center]; decide)
  conj_e2_mem_one := Or.inl (by decide)
  conj_e1e2_mem_one := Or.inl (by decide)
  sw_zero_to_one hx := a6Dihedral.mul_left_g₀_mem_leftOne hx
  sw_one_to_zero hx := a6Dihedral.mul_left_g₀_mem_leftZero hx

/-- Right channel `(R₀, R₁)` with `(sw, e₁, e₂) = (h₀, d₁, d₂)`. -/
def rightChannel : ChannelSpec where
  zeroSet := a6Dihedral.rightZero
  oneSet := a6Dihedral.rightOne
  sw := h0
  e1 := d1
  e2 := d2
  cSw := d1
  cE1 :=
    ⟨⟨![1, 2, 4, 5, 0, 3], ![4, 0, 1, 5, 2, 3], by decide, by decide⟩, by
      rw [show (⟨![1, 2, 4, 5, 0, 3], ![4, 0, 1, 5, 2, 3], by decide, by decide⟩ : Perm (Fin 6)) =
        Equiv.swap 0 4 * Equiv.swap 0 2 * Equiv.swap 0 1 * Equiv.swap 3 5 by decide]
      exact mem_alt_four_swaps (by decide) (by decide) (by decide) (by decide)⟩
  cE2 :=
    ⟨⟨![1, 3, 4, 5, 2, 0], ![5, 0, 4, 1, 2, 3], by decide, by decide⟩, by
      rw [show (⟨![1, 3, 4, 5, 2, 0], ![5, 0, 4, 1, 2, 3], by decide, by decide⟩ : Perm (Fin 6)) =
        Equiv.swap 0 5 * Equiv.swap 0 3 * Equiv.swap 0 1 * Equiv.swap 2 4 by decide]
      exact mem_alt_four_swaps (by decide) (by decide) (by decide) (by decide)⟩
  cSw_spec := by decide
  cE1_spec := by decide
  cE2_spec := by decide
  one_mem_zero := Or.inl (Or.inl rfl)
  a6_mem_zero := Or.inl (Or.inr a6Dihedral_center.symm)
  sw_mem_one := Or.inl rfl
  conj_e1_mem_one := Or.inl (by decide)
  conj_e2_mem_one := Or.inr (Or.inl (by rw [a6Dihedral_center]; decide))
  conj_e1e2_mem_one := Or.inr (Or.inl (by rw [a6Dihedral_center]; decide))
  sw_zero_to_one hy := a6Dihedral.mul_left_h₀_mem_rightOne hy
  sw_one_to_zero hy := a6Dihedral.mul_left_h₀_mem_rightZero hy

/-- All seven engine generators lie in the single involution conjugacy class `C_{2,2}`. -/
theorem isDoubleTransposition_generators :
    IsDoubleTransposition (a6 : Perm (Fin 6)) ∧
    IsDoubleTransposition (g0 : Perm (Fin 6)) ∧
    IsDoubleTransposition (h0 : Perm (Fin 6)) ∧
    IsDoubleTransposition (c1 : Perm (Fin 6)) ∧
    IsDoubleTransposition (c2 : Perm (Fin 6)) ∧
    IsDoubleTransposition (d1 : Perm (Fin 6)) ∧
    IsDoubleTransposition (d2 : Perm (Fin 6)) :=
  ⟨isDoubleTransposition_a6,
    isDoubleTransposition_of_conj leftChannel.cSw_spec,
    isDoubleTransposition_of_conj rightChannel.cSw_spec,
    isDoubleTransposition_of_conj leftChannel.cE1_spec,
    isDoubleTransposition_of_conj leftChannel.cE2_spec,
    isDoubleTransposition_of_conj rightChannel.cE1_spec,
    isDoubleTransposition_of_conj rightChannel.cE2_spec⟩

namespace ChannelSpec

variable {ι : Type*} (ch : ChannelSpec)

private def chanNot (P : MonoidProgram ι Bool A6) : MonoidProgram ι Bool A6 :=
  mulLeftNonempty ch.sw P

private theorem length_chanNot (P : MonoidProgram ι Bool A6) :
    (ch.chanNot P).toList.length = P.toList.length :=
  length_mulLeftNonempty ch.sw P

private theorem toList_chanNot_ne_nil {P : MonoidProgram ι Bool A6} (hP : P.toList ≠ []) :
    (ch.chanNot P).toList ≠ [] :=
  toList_mulLeftNonempty_ne_nil ch.sw hP

private theorem channelComputes_chanNot {P : MonoidProgram ι Bool A6} {f : (ι → Bool) → Bool}
    (hPne : P.toList ≠ []) (hP : ChannelComputes P ch.zeroSet ch.oneSet f) :
    ChannelComputes (ch.chanNot P) ch.zeroSet ch.oneSet (fun x => !f x) := fun x => by
  have hx := hP x
  rw [chanNot, eval_mulLeftNonempty ch.sw hPne]
  cases hf : f x <;> simp only [hf, Bool.not_false, Bool.not_true, ↓reduceIte,
    Bool.false_eq_true] at hx ⊢
  · exact ch.sw_zero_to_one hx
  · exact ch.sw_one_to_zero hx

/-- Constructor 1 (`chan_var`): retargets `P_x` to `sw` (length `|P_x|`). -/
def chanVar (Px : MonoidProgram ι Bool A6) : MonoidProgram ι Bool A6 :=
  Px.map (MulAut.conj ch.cSw).toMonoidHom

@[simp] theorem length_chanVar (Px : MonoidProgram ι Bool A6) :
    (ch.chanVar Px).toList.length = Px.toList.length :=
  MonoidProgram.length_map _ Px

private theorem toList_chanVar_ne_nil {Px : MonoidProgram ι Bool A6} (hPx : Px.toList ≠ []) :
    (ch.chanVar Px).toList ≠ [] :=
  toList_map_ne_nil _ hPx

theorem channelComputes_chanVar {Px : MonoidProgram ι Bool A6} {fx : (ι → Bool) → Bool}
    (hPx : Px.Computes a6 fx) :
    ChannelComputes (ch.chanVar Px) ch.zeroSet ch.oneSet fx := fun x => by
  rw [chanVar, MonoidProgram.eval_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hPx x]
  cases fx x <;> simp only [↓reduceIte, Bool.false_eq_true]
  · simp only [mul_one, mul_inv_cancel]
    exact ch.one_mem_zero
  · rw [ch.cSw_spec]
    exact ch.sw_mem_one

/-- Constructor 2 (`chan_and2`): `e₁^y * a₆^x * e₁^{-y}` (length `|P_x| + 2 * |P_y|`). -/
def chanAnd2 (Px Py : MonoidProgram ι Bool A6) : MonoidProgram ι Bool A6 :=
  let Qy := Py.map (MulAut.conj ch.cE1).toMonoidHom
  Qy * Px * Qy.inv

@[simp] theorem length_chanAnd2 (Px Py : MonoidProgram ι Bool A6) :
    (ch.chanAnd2 Px Py).toList.length = Px.toList.length + 2 * Py.toList.length := by
  simp only [chanAnd2, FreeMonoid.toList_mul, List.length_append, MonoidProgram.length_inv,
    MonoidProgram.length_map]
  omega

private theorem toList_chanAnd2_ne_nil {Px Py : MonoidProgram ι Bool A6} (hPx : Px.toList ≠ []) :
    (ch.chanAnd2 Px Py).toList ≠ [] := by
  intro h
  have hlen := ch.length_chanAnd2 Px Py
  rw [h, List.length_nil] at hlen
  exact hPx (List.eq_nil_of_length_eq_zero (by omega))

theorem channelComputes_chanAnd2 {Px Py : MonoidProgram ι Bool A6}
    {fx fy : (ι → Bool) → Bool} (hPx : Px.Computes a6 fx) (hPy : Py.Computes a6 fy) :
    ChannelComputes (ch.chanAnd2 Px Py) ch.zeroSet ch.oneSet (fun x => fx x && fy x) := fun x => by
  simp only [chanAnd2, MonoidProgram.eval_mul, MonoidProgram.eval_inv, MonoidProgram.eval_map,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hPx x, hPy x]
  cases fx x <;> cases fy x <;>
    simp only [Bool.and_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true]
  · simp only [mul_one, mul_inv_cancel, inv_one]
    exact ch.one_mem_zero
  · rw [ch.cE1_spec, mul_one, mul_inv_cancel]
    exact ch.one_mem_zero
  · simp only [mul_one, mul_inv_cancel, one_mul, inv_one]
    exact ch.a6_mem_zero
  · rw [ch.cE1_spec]
    exact ch.conj_e1_mem_one

/-- Constructor 3 (`chan_or2`): `sw * chan_and2(¬P_x, ¬P_y)` (length `|P_x| + 2 * |P_y|`). -/
def chanOr2 (Px Py : MonoidProgram ι Bool A6) : MonoidProgram ι Bool A6 :=
  ch.chanNot (ch.chanAnd2 (negateA6 Px) (negateA6 Py))

@[simp] theorem length_chanOr2 (Px Py : MonoidProgram ι Bool A6) :
    (ch.chanOr2 Px Py).toList.length = Px.toList.length + 2 * Py.toList.length := by
  simp only [chanOr2, length_chanNot, length_chanAnd2, length_negateA6]

private theorem toList_chanOr2_ne_nil {Px Py : MonoidProgram ι Bool A6} (hPx : Px.toList ≠ []) :
    (ch.chanOr2 Px Py).toList ≠ [] :=
  ch.toList_chanNot_ne_nil (ch.toList_chanAnd2_ne_nil (toList_negateA6_ne_nil hPx))

theorem channelComputes_chanOr2 {Px Py : MonoidProgram ι Bool A6}
    {fx fy : (ι → Bool) → Bool} (hPxne : Px.toList ≠ []) (hPyne : Py.toList ≠ [])
    (hPx : Px.Computes a6 fx) (hPy : Py.Computes a6 fy) :
    ChannelComputes (ch.chanOr2 Px Py) ch.zeroSet ch.oneSet (fun x => fx x || fy x) := by
  have h1 := ch.channelComputes_chanAnd2 (computes_negateA6 hPxne hPx) (computes_negateA6 hPyne hPy)
  have h2 := ch.channelComputes_chanNot
    (ch.toList_chanAnd2_ne_nil (toList_negateA6_ne_nil hPxne)) h1
  intro x
  have hx := h2 x
  change if fx x || fy x then (ch.chanNot (ch.chanAnd2 (negateA6 Px) (negateA6 Py))).eval x ∈
    ch.oneSet else (ch.chanNot (ch.chanAnd2 (negateA6 Px) (negateA6 Py))).eval x ∈ ch.zeroSet
  simpa only [Bool.not_and, Bool.not_not] using hx

/-- Constructor 4 (`chan_and_or2`): `e₁^{y₁} e₂^{y₂} a₆^x e₂^{-y₂} e₁^{-y₁}`
(length `|P_x| + 2 * |P_{y₁}| + 2 * |P_{y₂}|`). -/
def chanAndOr2 (Px Py1 Py2 : MonoidProgram ι Bool A6) : MonoidProgram ι Bool A6 :=
  let Q1 := Py1.map (MulAut.conj ch.cE1).toMonoidHom
  let Q2 := Py2.map (MulAut.conj ch.cE2).toMonoidHom
  Q1 * Q2 * Px * Q2.inv * Q1.inv

@[simp] theorem length_chanAndOr2 (Px Py1 Py2 : MonoidProgram ι Bool A6) :
    (ch.chanAndOr2 Px Py1 Py2).toList.length =
      Px.toList.length + 2 * Py1.toList.length + 2 * Py2.toList.length := by
  simp only [chanAndOr2, FreeMonoid.toList_mul, List.length_append, MonoidProgram.length_inv,
    MonoidProgram.length_map]
  omega

private theorem toList_chanAndOr2_ne_nil {Px Py1 Py2 : MonoidProgram ι Bool A6}
    (hPx : Px.toList ≠ []) : (ch.chanAndOr2 Px Py1 Py2).toList ≠ [] := by
  intro h
  have hlen := ch.length_chanAndOr2 Px Py1 Py2
  rw [h, List.length_nil] at hlen
  exact hPx (List.eq_nil_of_length_eq_zero (by omega))

theorem channelComputes_chanAndOr2 {Px Py1 Py2 : MonoidProgram ι Bool A6}
    {fx f1 f2 : (ι → Bool) → Bool}
    (hPx : Px.Computes a6 fx) (hP1 : Py1.Computes a6 f1) (hP2 : Py2.Computes a6 f2) :
    ChannelComputes (ch.chanAndOr2 Px Py1 Py2) ch.zeroSet ch.oneSet
      (fun x => fx x && (f1 x || f2 x)) := fun x => by
  have hq1 : (Py1.map (MulAut.conj ch.cE1).toMonoidHom).eval x = if f1 x then ch.e1 else 1 := by
    rw [MonoidProgram.eval_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hP1 x]
    cases f1 x
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_inv_cancel]
    · simp only [↓reduceIte, ch.cE1_spec]
  have hq2 : (Py2.map (MulAut.conj ch.cE2).toMonoidHom).eval x = if f2 x then ch.e2 else 1 := by
    rw [MonoidProgram.eval_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hP2 x]
    cases f2 x
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_inv_cancel]
    · simp only [↓reduceIte, ch.cE2_spec]
  simp only [chanAndOr2, MonoidProgram.eval_mul, MonoidProgram.eval_inv, hq1, hq2, hPx x]
  cases fx x
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have htriv (u v : A6) : u * v * 1 * v⁻¹ * u⁻¹ = 1 := by group
    rw [htriv]
    exact ch.one_mem_zero
  · cases f1 x <;> cases f2 x <;>
      simp only [Bool.true_and, Bool.false_or, Bool.true_or, ↓reduceIte, Bool.false_eq_true]
    · simpa only [one_mul, inv_one, mul_one] using ch.a6_mem_zero
    · simpa only [one_mul, inv_one, mul_one] using ch.conj_e2_mem_one
    · simpa only [mul_one, inv_one] using ch.conj_e1_mem_one
    · simpa only [mul_inv_rev, mul_assoc] using ch.conj_e1e2_mem_one

/-- Constructor 5 (`chan_or_and2`): `sw * chan_and_or2(¬P_x, ¬P_{y₁}, ¬P_{y₂})`
(length `|P_x| + 2 * |P_{y₁}| + 2 * |P_{y₂}|`). -/
def chanOrAnd2 (Px Py1 Py2 : MonoidProgram ι Bool A6) : MonoidProgram ι Bool A6 :=
  ch.chanNot (ch.chanAndOr2 (negateA6 Px) (negateA6 Py1) (negateA6 Py2))

@[simp] theorem length_chanOrAnd2 (Px Py1 Py2 : MonoidProgram ι Bool A6) :
    (ch.chanOrAnd2 Px Py1 Py2).toList.length =
      Px.toList.length + 2 * Py1.toList.length + 2 * Py2.toList.length := by
  simp only [chanOrAnd2, length_chanNot, length_chanAndOr2, length_negateA6]

private theorem toList_chanOrAnd2_ne_nil {Px Py1 Py2 : MonoidProgram ι Bool A6}
    (hPx : Px.toList ≠ []) : (ch.chanOrAnd2 Px Py1 Py2).toList ≠ [] :=
  ch.toList_chanNot_ne_nil (ch.toList_chanAndOr2_ne_nil (toList_negateA6_ne_nil hPx))

theorem channelComputes_chanOrAnd2 {Px Py1 Py2 : MonoidProgram ι Bool A6}
    {fx f1 f2 : (ι → Bool) → Bool}
    (hPxne : Px.toList ≠ []) (hP1ne : Py1.toList ≠ []) (hP2ne : Py2.toList ≠ [])
    (hPx : Px.Computes a6 fx) (hP1 : Py1.Computes a6 f1) (hP2 : Py2.Computes a6 f2) :
    ChannelComputes (ch.chanOrAnd2 Px Py1 Py2) ch.zeroSet ch.oneSet
      (fun x => fx x || (f1 x && f2 x)) := by
  have h1 := ch.channelComputes_chanAndOr2
    (computes_negateA6 hPxne hPx) (computes_negateA6 hP1ne hP1) (computes_negateA6 hP2ne hP2)
  have h2 := ch.channelComputes_chanNot
    (ch.toList_chanAndOr2_ne_nil (toList_negateA6_ne_nil hPxne)) h1
  intro x
  have hx := h2 x
  change if fx x || (f1 x && f2 x) then
    (ch.chanNot (ch.chanAndOr2 (negateA6 Px) (negateA6 Py1) (negateA6 Py2))).eval x ∈ ch.oneSet
    else (ch.chanNot (ch.chanAndOr2 (negateA6 Px) (negateA6 Py1) (negateA6 Py2))).eval x ∈
      ch.zeroSet
  simpa only [Bool.not_and, Bool.not_or, Bool.not_not] using hx

end ChannelSpec

/-- Combine a Left-channel program and a Right-channel program by their group commutator
`u_L * u_R * u_L.inv * u_R.inv`, yielding all `5 × 5 = 25` two-sided gadgets of exact length
`2 * |u_L| + 2 * |u_R|`. -/
def combineChannels {ι : Type*} (uL uR : MonoidProgram ι Bool A6) : MonoidProgram ι Bool A6 :=
  uL * uR * uL.inv * uR.inv

@[simp] theorem length_combineChannels {ι : Type*} (uL uR : MonoidProgram ι Bool A6) :
    (combineChannels uL uR).toList.length = 2 * uL.toList.length + 2 * uR.toList.length := by
  simp only [combineChannels, FreeMonoid.toList_mul, List.length_append, MonoidProgram.length_inv]
  omega

private theorem toList_combineChannels_ne_nil {ι : Type*} {uL uR : MonoidProgram ι Bool A6}
    (hL : uL.toList ≠ []) : (combineChannels uL uR).toList ≠ [] := by
  intro h
  have hlen := length_combineChannels uL uR
  rw [h, List.length_nil] at hlen
  exact hL (List.eq_nil_of_length_eq_zero (by omega))

/-- **Two-sided channel combination:** combining any Left-channel program for `fL` with any
Right-channel program for `fR` produces a program that `a₆`-computes `fL && fR`. -/
theorem computes_combineChannels {ι : Type*} {uL uR : MonoidProgram ι Bool A6}
    {fL fR : (ι → Bool) → Bool}
    (hL : ChannelComputes uL leftChannel.zeroSet leftChannel.oneSet fL)
    (hR : ChannelComputes uR rightChannel.zeroSet rightChannel.oneSet fR) :
    (combineChannels uL uR).Computes a6 (fun x => fL x && fR x) := fun x => by
  have hxL := hL x
  have hxR := hR x
  have hev : (combineChannels uL uR).eval x = ⁅uL.eval x, uR.eval x⁆ := by
    simp only [combineChannels, MonoidProgram.eval_mul, MonoidProgram.eval_inv,
      commutatorElement_def]
  rw [hev]
  cases hfL : fL x <;> cases hfR : fR x <;>
    simp only [hfL, hfR, Bool.and_false, Bool.and_true, ↓reduceIte,
      Bool.false_eq_true] at hxL hxR ⊢
  · exact a6Dihedral.commutator_eq_one_of_mem_leftZero hxL (Or.inl hxR)
  · exact a6Dihedral.commutator_eq_one_of_mem_leftZero hxL (Or.inr hxR)
  · exact a6Dihedral.commutator_eq_one_of_mem_rightZero hxL hxR
  · rw [← a6Dihedral_center]
    exact a6Dihedral.commutator_eq_center_of_mem_leftOne_rightOne hxL hxR

/-- Named `AND₄` gadget `[chan_and2(P₀, P₁), chan_and2(P₂, P₃)]` of exact length
`2|P₀| + 4|P₁| + 2|P₂| + 4|P₃|` (unit length `12`). -/
def gadgetAnd4 {ι : Type*} (P0 P1 P2 P3 : MonoidProgram ι Bool A6) : MonoidProgram ι Bool A6 :=
  combineChannels (leftChannel.chanAnd2 P0 P1) (rightChannel.chanAnd2 P2 P3)

theorem length_gadgetAnd4 {ι : Type*} (P0 P1 P2 P3 : MonoidProgram ι Bool A6) :
    (gadgetAnd4 P0 P1 P2 P3).toList.length =
      2 * P0.toList.length + 4 * P1.toList.length +
        2 * P2.toList.length + 4 * P3.toList.length := by
  simp only [gadgetAnd4, length_combineChannels, ChannelSpec.length_chanAnd2]
  omega

theorem computes_gadgetAnd4 {ι : Type*} {P0 P1 P2 P3 : MonoidProgram ι Bool A6}
    {f0 f1 f2 f3 : (ι → Bool) → Bool}
    (h0 : P0.Computes a6 f0) (h1 : P1.Computes a6 f1)
    (h2 : P2.Computes a6 f2) (h3 : P3.Computes a6 f3) :
    (gadgetAnd4 P0 P1 P2 P3).Computes a6 (fun x => (f0 x && f1 x) && (f2 x && f3 x)) :=
  computes_combineChannels
    (leftChannel.channelComputes_chanAnd2 h0 h1)
    (rightChannel.channelComputes_chanAnd2 h2 h3)

/-- Named 6-input gadget `G_{and2,or2,or2}` computing `(f₀ && (y₁ || y₂)) && (f₁ && (z₁ || z₂))`
with exact length `2|P₀| + 4|Py₁| + 4|Py₂| + 2|P₁| + 4|Pz₁| + 4|Pz₂|` (unit length `20`). -/
def gadgetAnd2Or2Or2 {ι : Type*} (Px0 Py1 Py2 Px1 Pz1 Pz2 : MonoidProgram ι Bool A6) :
    MonoidProgram ι Bool A6 :=
  combineChannels (leftChannel.chanAndOr2 Px0 Py1 Py2) (rightChannel.chanAndOr2 Px1 Pz1 Pz2)

theorem length_gadgetAnd2Or2Or2 {ι : Type*}
    (Px0 Py1 Py2 Px1 Pz1 Pz2 : MonoidProgram ι Bool A6) :
    (gadgetAnd2Or2Or2 Px0 Py1 Py2 Px1 Pz1 Pz2).toList.length =
      2 * Px0.toList.length + 4 * Py1.toList.length + 4 * Py2.toList.length +
        2 * Px1.toList.length + 4 * Pz1.toList.length + 4 * Pz2.toList.length := by
  simp only [gadgetAnd2Or2Or2, length_combineChannels, ChannelSpec.length_chanAndOr2]
  omega

theorem computes_gadgetAnd2Or2Or2 {ι : Type*}
    {Px0 Py1 Py2 Px1 Pz1 Pz2 : MonoidProgram ι Bool A6}
    {fx0 fy1 fy2 fx1 fz1 fz2 : (ι → Bool) → Bool}
    (hx0 : Px0.Computes a6 fx0) (hy1 : Py1.Computes a6 fy1) (hy2 : Py2.Computes a6 fy2)
    (hx1 : Px1.Computes a6 fx1) (hz1 : Pz1.Computes a6 fz1) (hz2 : Pz2.Computes a6 fz2) :
    (gadgetAnd2Or2Or2 Px0 Py1 Py2 Px1 Pz1 Pz2).Computes a6
      (fun x => (fx0 x && (fy1 x || fy2 x)) && (fx1 x && (fz1 x || fz2 x))) :=
  computes_combineChannels
    (leftChannel.channelComputes_chanAndOr2 hx0 hy1 hy2)
    (rightChannel.channelComputes_chanAndOr2 hx1 hz1 hz2)

private def litPosProg {ι : Type*} (i : ι) : MonoidProgram ι Bool A6 :=
  FreeMonoid.of (Instruction.cond i a6 1)

private def litNegProg {ι : Type*} (i : ι) : MonoidProgram ι Bool A6 :=
  FreeMonoid.of (Instruction.cond i 1 a6)

private theorem length_litPosProg {ι : Type*} (i : ι) : (litPosProg i).toList.length = 1 := rfl
private theorem length_litNegProg {ι : Type*} (i : ι) : (litNegProg i).toList.length = 1 := rfl

private theorem toList_litPosProg_ne_nil {ι : Type*} (i : ι) : (litPosProg i).toList ≠ [] := by
  simp [litPosProg]

private theorem toList_litNegProg_ne_nil {ι : Type*} (i : ι) : (litNegProg i).toList ≠ [] := by
  simp [litNegProg]

private theorem computes_litPosProg {ι : Type*} (i : ι) :
    (litPosProg i).Computes a6 (fun x => x i) := fun x => by
  cases hx : x i <;> simp [litPosProg, hx]

private theorem computes_litNegProg {ι : Type*} (i : ι) :
    (litNegProg i).Computes a6 (fun x => !x i) := fun x => by
  cases hx : x i <;> simp [litNegProg, hx]

/-- Unit-length `AND₄` program of length `12` in `A₆`, where every non-identity branch letter
lies in the single double-transposition class `C_{2,2}`. -/
def a6And4UnitProg : MonoidProgram (Fin 4) Bool A6 :=
  gadgetAnd4 (litPosProg 0) (litPosProg 1) (litPosProg 2) (litPosProg 3)

theorem length_a6And4UnitProg : a6And4UnitProg.toList.length = 12 := by
  simp [a6And4UnitProg, length_gadgetAnd4, length_litPosProg]

theorem computes_a6And4UnitProg :
    a6And4UnitProg.Computes a6 (fun x => decide (∀ i : Fin 4, x i = true)) := by
  have h := computes_gadgetAnd4
    (computes_litPosProg (0 : Fin 4)) (computes_litPosProg (1 : Fin 4))
    (computes_litPosProg (2 : Fin 4)) (computes_litPosProg (3 : Fin 4))
  intro x
  rw [a6And4UnitProg, h x]
  have hiff : (∀ i : Fin 4, x i = true) ↔
      x 0 = true ∧ x 1 = true ∧ x 2 = true ∧ x 3 = true :=
    ⟨fun hall => ⟨hall 0, hall 1, hall 2, hall 3⟩, fun ⟨h0, h1, h2, h3⟩ i => by
      fin_cases i <;> assumption⟩
  have heq : (((x 0 && x 1) && (x 2 && x 3)) = true) ↔
      (decide (∀ i : Fin 4, x i = true) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, hiff, and_assoc]
  exact if_congr heq rfl rfl

/-- Every instruction in `a6And4UnitProg` selects `1` or an element of `C_{2,2}`. -/
theorem a6And4UnitProg_letters_in_doubleTransposition :
    ∀ I ∈ a6And4UnitProg.toList, ∀ b : Bool,
      I.select b = 1 ∨ IsDoubleTransposition (I.select b : Perm (Fin 6)) := by
  have hc1_inv : c1⁻¹ = c1 := by decide
  have hd1_inv : d1⁻¹ = d1 := by decide
  have ha6_inv : a6⁻¹ = a6 := by decide
  have hc1_conj : leftChannel.cE1 * a6 * leftChannel.cE1⁻¹ = c1 := leftChannel.cE1_spec
  have hd1_conj : rightChannel.cE1 * a6 * rightChannel.cE1⁻¹ = d1 := rightChannel.cE1_spec
  obtain ⟨ha, _, _, hc, _, hd, _⟩ := isDoubleTransposition_generators
  intro I hI b
  simp only [a6And4UnitProg, gadgetAnd4, combineChannels, ChannelSpec.chanAnd2,
    litPosProg, MonoidProgram.toList_inv,
    MonoidProgram.map, FreeMonoid.toList_mul, FreeMonoid.toList_map, FreeMonoid.toList_of,
    List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.mem_cons,
    List.not_mem_nil, or_false] at hI
  rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases b <;>
    simp only [Instruction.map_select, Instruction.cond_select, Function.comp_apply,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Bool.cond_true, Bool.cond_false, mul_one,
      mul_inv_cancel, inv_one, hc1_conj, hd1_conj, hc1_inv, hd1_inv, ha6_inv]
  all_goals first | exact Or.inl (by simp) | exact Or.inr ha |
    exact Or.inr hc | exact Or.inr hd

/-- Unit-length `G_{and2,or2,or2}` program of exact length `20` in `A₆`. -/
def a6And2Or2Or2UnitProg : MonoidProgram (Fin 6) Bool A6 :=
  gadgetAnd2Or2Or2 (litPosProg 0) (litPosProg 1) (litPosProg 2)
    (litPosProg 3) (litPosProg 4) (litPosProg 5)

theorem length_a6And2Or2Or2UnitProg : a6And2Or2Or2UnitProg.toList.length = 20 := by
  simp [a6And2Or2Or2UnitProg, length_gadgetAnd2Or2Or2, length_litPosProg]

/-- `a6And2Or2Or2UnitProg` `a₆`-computes `(x₀ && (x₁ || x₂)) && (x₃ && (x₄ || x₅))`. -/
theorem computes_a6And2Or2Or2UnitProg :
    a6And2Or2Or2UnitProg.Computes a6
      (fun x => (x 0 && (x 1 || x 2)) && (x 3 && (x 4 || x 5))) :=
  computes_gadgetAnd2Or2Or2 (computes_litPosProg 0) (computes_litPosProg 1)
    (computes_litPosProg 2) (computes_litPosProg 3) (computes_litPosProg 4)
    (computes_litPosProg 5)

/-! ### Section 4: Zero-table alternating NNF compilation (`3043 / 1000`) -/

private theorem r6_cubic_upper_bracket :
    4 * 3043 * 1000 ^ 2 + 16 * 1000 ^ 3 < 3043 ^ 3 := by decide

/-- Whether a De Morgan formula has `and` as its root gate. -/
@[expose] def isAndRoot {n : ℕ} : Formula signature n → Prop
  | .gate .and _ => True
  | _ => False

/-- Whether a De Morgan formula has `or` as its root gate. -/
@[expose] def isOrRoot {n : ℕ} : Formula signature n → Prop
  | .gate .or _ => True
  | _ => False

/-- A canonical De Morgan formula `F : Formula signature n` is a *constant-free alternating NNF
formula* if negations appear only directly on inputs, no constant gates occur, no `and` has an
`and` child, and no `or` has an `or` child (balanced or unbalanced). -/
inductive IsConstFreeAltNNF {n : ℕ} : Formula signature n → Prop
  /-- Positive input literal `xᵢ`. -/
  | input (i : Fin n) : IsConstFreeAltNNF (.input i)
  /-- Negated input literal `¬xᵢ`. -/
  | not_input (i : Fin n) : IsConstFreeAltNNF (Formula.input i).not
  /-- Conjunction of two non-`and` constant-free alternating NNF formulas. -/
  | and {F G : Formula signature n} :
      IsConstFreeAltNNF F → IsConstFreeAltNNF G →
      ¬isAndRoot F → ¬isAndRoot G → IsConstFreeAltNNF (F.and G)
  /-- Disjunction of two non-`or` constant-free alternating NNF formulas. -/
  | or {F G : Formula signature n} :
      IsConstFreeAltNNF F → IsConstFreeAltNNF G →
      ¬isOrRoot F → ¬isOrRoot G → IsConstFreeAltNNF (F.or G)

/-- Every constant-free alternating NNF formula is in canonical negation normal form. -/
theorem IsConstFreeAltNNF.isNNF {n : ℕ} {F : Formula signature n} (h : IsConstFreeAltNNF F) :
    F.IsNNF := by
  induction h with
  | input i => exact .input i
  | not_input i => exact .not_input i
  | and _ _ _ _ ihF ihG => exact .and ihF ihG
  | or _ _ _ _ ihF ihG => exact .or ihF ihG

private theorem size_arg_lt_gate {n : ℕ} (op : signature.Op)
    (args : Fin (signature.Arity op) → Formula signature n) (j : Fin (signature.Arity op)) :
    (args j).size < (Formula.gate op args).size := by
  have hle : (args j).size ≤ ∑ i : Fin (signature.Arity op), (args i).size :=
    Finset.single_le_sum (f := fun i => (args i).size) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  change (args j).size < (∑ i : Fin (signature.Arity op), (args i).size) + 1
  omega

private def matchBin {n : ℕ} (op : Boolean.Op) :
    Formula signature n → Option (Formula signature n × Formula signature n)
  | .gate .and a => if op = .and then some (a 0, a 1) else none
  | .gate .or a => if op = .or then some (a 0, a 1) else none
  | _ => none

private theorem size_lt_of_matchBin {n : ℕ} {op : Boolean.Op} {F F0 F1 : Formula signature n}
    (h : matchBin op F = some (F0, F1)) : F0.size < F.size ∧ F1.size < F.size := by
  cases F with
  | input _ => simp [matchBin] at h
  | gate op' a =>
    cases op' with
    | const _ | not => simp [matchBin] at h
    | and | or =>
      simp only [matchBin] at h
      split_ifs at h
      obtain ⟨rfl, rfl⟩ := Option.some.inj h
      exact ⟨size_arg_lt_gate _ a 0, size_arg_lt_gate _ a 1⟩

private def altComb2 {n : ℕ} (neg : Bool) (ch : ChannelSpec)
    (p0 p1 : MonoidProgram (Fin n) Bool A6) : MonoidProgram (Fin n) Bool A6 :=
  if neg then ch.chanNot (ch.chanAnd2 p0 p1) else ch.chanOr2 p0 p1

private def altComb3 {n : ℕ} (neg : Bool) (ch : ChannelSpec)
    (pB p0 p1 : MonoidProgram (Fin n) Bool A6) : MonoidProgram (Fin n) Bool A6 :=
  if neg then ch.chanNot (ch.chanAndOr2 pB p0 p1) else ch.chanOrAnd2 pB p0 p1

private def compileAltSide {n k : ℕ}
    (rec : ∀ H : Formula signature n, H.size < k → MonoidProgram (Fin n) Bool A6)
    (neg : Bool) (ch : ChannelSpec) (sub : Formula signature n) (hsub : sub.size < k) :
    MonoidProgram (Fin n) Bool A6 :=
  let outerOp : Boolean.Op := if neg then .and else .or
  let innerOp : Boolean.Op := if neg then .or else .and
  match sub with
  | .input i => ch.chanVar (if neg then litNegProg i else litPosProg i)
  | .gate .not u =>
    match u 0 with
    | .input i => ch.chanVar (if neg then litPosProg i else litNegProg i)
    | _ => 1
  | F =>
    match hF : matchBin outerOp F with
    | none => 1
    | some (c0, c1) =>
      have hc := size_lt_of_matchBin hF
      match h1 : matchBin innerOp c1 with
      | some (a0, a1) =>
        have ha := size_lt_of_matchBin h1
        altComb3 neg ch (rec c0 (hc.1.trans hsub))
          (rec a0 (ha.1.trans (hc.2.trans hsub))) (rec a1 (ha.2.trans (hc.2.trans hsub)))
      | none =>
        match h0 : matchBin innerOp c0 with
        | some (a0, a1) =>
          have ha := size_lt_of_matchBin h0
          altComb3 neg ch (rec c1 (hc.2.trans hsub))
            (rec a0 (ha.1.trans (hc.1.trans hsub))) (rec a1 (ha.2.trans (hc.1.trans hsub)))
        | none =>
          altComb2 neg ch (rec c0 (hc.1.trans hsub)) (rec c1 (hc.2.trans hsub))

private theorem compileAltSide_congr {n k₁ k₂ : ℕ}
    (f : Formula signature n → MonoidProgram (Fin n) Bool A6)
    (neg : Bool) (ch : ChannelSpec) (sub : Formula signature n)
    (h₁ : sub.size < k₁) (h₂ : sub.size < k₂) :
    compileAltSide (fun H _ => f H) neg ch sub h₁ =
      compileAltSide (fun H _ => f H) neg ch sub h₂ := by
  unfold compileAltSide
  cases sub with
  | input _ => rfl
  | gate op args => cases op <;> rfl

/-- Computable zero-table alternating NNF compiler over `A₆` (returns an `a₆`-computing program
on every `IsConstFreeAltNNF` formula; non-NNF fallback branches return `1`). -/
def compileAltNNF {n : ℕ} : Formula signature n → MonoidProgram (Fin n) Bool A6
  | .input i => litPosProg i
  | .gate Boolean.Op.not args =>
    match args 0 with
    | .input i => litNegProg i
    | _ => 1
  | .gate (Boolean.Op.const _) _ => 1
  | .gate Boolean.Op.and args =>
    combineChannels
      (compileAltSide
        (fun H (_hH : H.size < (@Formula.gate signature n Boolean.Op.and args).size) =>
          compileAltNNF H)
        false leftChannel (args 0) (size_arg_lt_gate Boolean.Op.and args 0))
      (compileAltSide
        (fun H (_hH : H.size < (@Formula.gate signature n Boolean.Op.and args).size) =>
          compileAltNNF H)
        false rightChannel (args 1) (size_arg_lt_gate Boolean.Op.and args 1))
  | .gate Boolean.Op.or args =>
    negateA6 (combineChannels
      (compileAltSide
        (fun H (_hH : H.size < (@Formula.gate signature n Boolean.Op.or args).size) =>
          compileAltNNF H)
        true leftChannel (args 0) (size_arg_lt_gate Boolean.Op.or args 0))
      (compileAltSide
        (fun H (_hH : H.size < (@Formula.gate signature n Boolean.Op.or args).size) =>
          compileAltNNF H)
        true rightChannel (args 1) (size_arg_lt_gate Boolean.Op.or args 1)))
termination_by F => F.size
decreasing_by all_goals exact _hH

private def compileAltChild {n : ℕ} (neg : Bool) (ch : ChannelSpec) (sub : Formula signature n) :
    MonoidProgram (Fin n) Bool A6 :=
  compileAltSide (fun H _ => compileAltNNF H) neg ch sub (Nat.lt_succ_self _)

private theorem compileAltNNF_input {n : ℕ} (i : Fin n) :
    compileAltNNF (.input i) = litPosProg i := by
  rw [compileAltNNF]

private theorem compileAltNNF_not_input {n : ℕ} (i : Fin n) :
    compileAltNNF (Formula.input i).not = litNegProg i := by
  rw [Formula.not, compileAltNNF]
  rfl

private theorem compileAltNNF_and {n : ℕ} (F G : Formula signature n) :
    compileAltNNF (F.and G) =
      combineChannels (compileAltChild false leftChannel F)
        (compileAltChild false rightChannel G) := by
  rw [Formula.and, compileAltNNF]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, compileAltChild]
  rw [compileAltSide_congr compileAltNNF false leftChannel F,
    compileAltSide_congr compileAltNNF false rightChannel G]

private theorem compileAltNNF_or {n : ℕ} (F G : Formula signature n) :
    compileAltNNF (F.or G) =
      negateA6 (combineChannels (compileAltChild true leftChannel F)
        (compileAltChild true rightChannel G)) := by
  rw [Formula.or, compileAltNNF]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, compileAltChild]
  rw [compileAltSide_congr compileAltNNF true leftChannel F,
    compileAltSide_congr compileAltNNF true rightChannel G]

private theorem bound_lift {rd rn a b len : ℕ} (hle : rd ≤ rn) (hab : a ≤ b)
    (h : rd ^ a * len ≤ 2 * rn ^ a) : rd ^ b * len ≤ 2 * rn ^ b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  calc rd ^ (a + k) * len
      = rd ^ k * (rd ^ a * len) := by rw [pow_add]; ring
    _ ≤ rd ^ k * (2 * rn ^ a) := Nat.mul_le_mul_left _ h
    _ = 2 * (rd ^ k * rn ^ a) := by ring
    _ ≤ 2 * (rn ^ k * rn ^ a) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle k))
    _ = 2 * rn ^ (a + k) := by rw [pow_add]; ring

private def SideLenBound (rn rd d len : ℕ) : Prop :=
  (d = 1 → len = 1) ∧
  (d = 2 → len ≤ 3) ∧
  (∀ k, d = k + 3 → rd ^ (k + 1) * len ≤ 2 * rn ^ (k + 1) + 8 * rd * rn ^ k)

private theorem sideLenBound_one {rn rd d : ℕ} (hle : rd ≤ rn) :
    SideLenBound rn rd d 1 :=
  ⟨fun _ => rfl, fun _ => by decide, fun k _ => by
    have hpow : rd ^ (k + 1) ≤ rn ^ (k + 1) := Nat.pow_le_pow_left hle (k + 1)
    omega⟩

private theorem sideLenBound_three {rn rd d : ℕ} (hr3 : 3 * rd ≤ rn) (hd2 : 2 ≤ d) :
    SideLenBound rn rd d 3 := by
  have hle : rd ≤ rn := by omega
  refine ⟨fun h => by omega, fun _ => le_rfl, fun k _ => ?_⟩
  have h3 : rd ^ (k + 1) * 3 ≤ 2 * rn ^ (k + 1) := by
    calc rd ^ (k + 1) * 3
        = (3 * rd) * rd ^ k := by rw [pow_succ]; ring
      _ ≤ rn * rn ^ k := Nat.mul_le_mul hr3 (Nat.pow_le_pow_left hle k)
      _ = rn ^ (k + 1) := by rw [pow_succ]; ring
      _ ≤ 2 * rn ^ (k + 1) := Nat.le_mul_of_pos_left _ (by decide)
  omega

private theorem sideLenBound_bin3 {rn rd d lenB lenA0 lenA1 : ℕ} (hd3 : 3 ≤ d)
    (hB : ∀ k, d = k + 3 → rd ^ (k + 1) * lenB ≤ 2 * rn ^ (k + 1))
    (hA0 : ∀ k, d = k + 3 → rd ^ k * lenA0 ≤ 2 * rn ^ k)
    (hA1 : ∀ k, d = k + 3 → rd ^ k * lenA1 ≤ 2 * rn ^ k) :
    SideLenBound rn rd d (lenB + 2 * lenA0 + 2 * lenA1) := by
  refine ⟨fun h => by omega, fun h => by omega, fun k hdk => ?_⟩
  have hmul : ∀ len, rd ^ k * len ≤ 2 * rn ^ k → rd ^ (k + 1) * (2 * len) ≤ 4 * rd * rn ^ k :=
    fun len hlen => by
      calc rd ^ (k + 1) * (2 * len)
          = 2 * rd * (rd ^ k * len) := by rw [pow_succ]; ring
        _ ≤ 2 * rd * (2 * rn ^ k) := Nat.mul_le_mul_left _ hlen
        _ = 4 * rd * rn ^ k := by ring
  rw [Nat.mul_add, Nat.mul_add]
  exact (Nat.add_le_add (Nat.add_le_add (hB k hdk) (hmul _ (hA0 k hdk)))
    (hmul _ (hA1 k hdk))).trans_eq (by ring)

private theorem combine_sideLenBound {rn rd d uL uR : ℕ} (hr3 : 3 * rd ≤ rn)
    (hcubic : 4 * rn * rd ^ 2 + 16 * rd ^ 3 ≤ rn ^ 3) (hdpos : 1 ≤ d)
    (hL : SideLenBound rn rd d uL) (hR : SideLenBound rn rd d uR) :
    rd ^ d * (2 * uL + 2 * uR) ≤ 2 * rn ^ d := by
  match d with
  | 0 => omega
  | 1 =>
    rw [hL.1 rfl, hR.1 rfl, pow_one, pow_one]
    omega
  | 2 =>
    have hsum : 2 * uL + 2 * uR ≤ 12 := by
      have := hL.2.1 rfl
      have := hR.2.1 rfl
      omega
    calc rd ^ 2 * (2 * uL + 2 * uR)
        ≤ rd ^ 2 * 12 := Nat.mul_le_mul_left _ hsum
      _ ≤ rd ^ 2 * 18 := Nat.mul_le_mul_left _ (by decide)
      _ = 2 * (3 * rd) ^ 2 := by ring
      _ ≤ 2 * rn ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hr3 2)
  | k + 3 =>
    have bL := hL.2.2 k rfl
    have bR := hR.2.2 k rfl
    calc rd ^ (k + 3) * (2 * uL + 2 * uR)
        = 2 * rd ^ 2 * (rd ^ (k + 1) * uL + rd ^ (k + 1) * uR) := by
            rw [show k + 3 = (k + 1) + 2 by omega, pow_add]
            ring
      _ ≤ 2 * rd ^ 2 * ((2 * rn ^ (k + 1) + 8 * rd * rn ^ k) +
            (2 * rn ^ (k + 1) + 8 * rd * rn ^ k)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add bL bR)
      _ = 2 * (4 * rn * rd ^ 2 + 16 * rd ^ 3) * rn ^ k := by
          rw [pow_succ rn k]
          ring
      _ ≤ 2 * rn ^ 3 * rn ^ k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hcubic)
      _ = 2 * rn ^ (k + 3) := by
          rw [pow_add]
          ring

private def ChildSpec {n : ℕ} (rn rd d : ℕ) (ch : ChannelSpec)
    (P : MonoidProgram (Fin n) Bool A6) (f : (Fin n → Bool) → Bool) : Prop :=
  P.toList ≠ [] ∧ ChannelComputes P ch.zeroSet ch.oneSet f ∧ SideLenBound rn rd d P.toList.length

private theorem altComb2_length {n : ℕ} (neg : Bool) (ch : ChannelSpec)
    (p0 p1 : MonoidProgram (Fin n) Bool A6) :
    (altComb2 neg ch p0 p1).toList.length = p0.toList.length + 2 * p1.toList.length := by
  cases neg <;> simp [altComb2, ChannelSpec.length_chanNot]

private theorem altComb3_length {n : ℕ} (neg : Bool) (ch : ChannelSpec)
    (pB p0 p1 : MonoidProgram (Fin n) Bool A6) :
    (altComb3 neg ch pB p0 p1).toList.length =
      pB.toList.length + 2 * p0.toList.length + 2 * p1.toList.length := by
  cases neg <;> simp [altComb3, ChannelSpec.length_chanNot]

private theorem altComb2_ne_nil {n : ℕ} (neg : Bool) (ch : ChannelSpec)
    {p0 p1 : MonoidProgram (Fin n) Bool A6} (h0 : p0.toList ≠ []) :
    (altComb2 neg ch p0 p1).toList ≠ [] := by
  cases neg
  · exact ch.toList_chanOr2_ne_nil h0
  · exact ch.toList_chanNot_ne_nil (ch.toList_chanAnd2_ne_nil h0)

private theorem altComb3_ne_nil {n : ℕ} (neg : Bool) (ch : ChannelSpec)
    {pB p0 p1 : MonoidProgram (Fin n) Bool A6} (hB : pB.toList ≠ []) :
    (altComb3 neg ch pB p0 p1).toList ≠ [] := by
  cases neg
  · exact ch.toList_chanOrAnd2_ne_nil hB
  · exact ch.toList_chanNot_ne_nil (ch.toList_chanAndOr2_ne_nil hB)

private theorem altComb2_channelComputes {n : ℕ} (neg : Bool) (ch : ChannelSpec)
    {p0 p1 : MonoidProgram (Fin n) Bool A6} {f0 f1 : (Fin n → Bool) → Bool}
    (h0ne : p0.toList ≠ []) (h1ne : p1.toList ≠ [])
    (h0 : p0.Computes a6 f0) (h1 : p1.Computes a6 f1) :
    ChannelComputes (altComb2 neg ch p0 p1) ch.zeroSet ch.oneSet
      (fun x => (if neg then f0 x && f1 x else f0 x || f1 x) ^^ neg) := by
  cases neg
  · simpa [altComb2] using ch.channelComputes_chanOr2 h0ne h1ne h0 h1
  · simpa [altComb2] using
      ch.channelComputes_chanNot (ch.toList_chanAnd2_ne_nil h0ne)
        (ch.channelComputes_chanAnd2 h0 h1)

private theorem altComb3_channelComputes {n : ℕ} (neg : Bool) (ch : ChannelSpec)
    {pB p0 p1 : MonoidProgram (Fin n) Bool A6} {fB f0 f1 : (Fin n → Bool) → Bool}
    (hBne : pB.toList ≠ []) (h0ne : p0.toList ≠ []) (h1ne : p1.toList ≠ [])
    (hB : pB.Computes a6 fB) (h0 : p0.Computes a6 f0) (h1 : p1.Computes a6 f1) :
    ChannelComputes (altComb3 neg ch pB p0 p1) ch.zeroSet ch.oneSet
      (fun x => (if neg then fB x && (f0 x || f1 x) else fB x || (f0 x && f1 x)) ^^ neg) := by
  cases neg
  · simpa [altComb3] using ch.channelComputes_chanOrAnd2 hBne h0ne h1ne hB h0 h1
  · simpa [altComb3] using ch.channelComputes_chanNot (ch.toList_chanAndOr2_ne_nil hBne)
      (ch.channelComputes_chanAndOr2 hB h0 h1)

private theorem isConstFreeAltNNF_of_matchBin {n : ℕ} (neg : Bool) {F A0 A1 : Formula signature n}
    (hF : IsConstFreeAltNNF F) (hm : matchBin (if neg then .or else .and) F = some (A0, A1)) :
    IsConstFreeAltNNF A0 ∧ IsConstFreeAltNNF A1 ∧
    F.depthWith binaryCost = max (A0.depthWith binaryCost) (A1.depthWith binaryCost) + 1 ∧
    ∀ x, F.eval interpretation x =
      if neg then A0.eval interpretation x || A1.eval interpretation x
      else A0.eval interpretation x && A1.eval interpretation x := by
  cases hF with
  | input _ => cases neg <;> simp [matchBin] at hm
  | not_input _ => cases neg <;> simp [Formula.not, matchBin] at hm
  | and h0 h1 _ _ =>
    cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte, Formula.and, matchBin,
        Matrix.cons_val_zero, Matrix.cons_val_one, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨h0, h1, by simp, fun _ => by simp⟩
    · simp [Formula.and, matchBin] at hm
  | or h0 h1 _ _ =>
    cases neg
    · simp [Formula.or, matchBin] at hm
    · simp only [↓reduceIte, Formula.or, matchBin,
        Matrix.cons_val_zero, Matrix.cons_val_one, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨h0, h1, by simp, fun _ => by simp⟩

private theorem length_compileAltNNF_of_matchBin_none {n : ℕ} (neg : Bool)
    {F : Formula signature n} (hF : IsConstFreeAltNNF F)
    (hno : if neg then ¬isAndRoot F else ¬isOrRoot F)
    (hm : matchBin (if neg then .or else .and) F = none) :
    (compileAltNNF F).toList.length = 1 := by
  cases hF with
  | input i => rw [compileAltNNF_input]; rfl
  | not_input i => rw [compileAltNNF_not_input]; rfl
  | and _ _ _ _ =>
    cases neg
    · simp [Formula.and, matchBin] at hm
    · exact absurd trivial hno
  | or _ _ _ _ =>
    cases neg
    · exact absurd trivial hno
    · simp [Formula.or, matchBin] at hm

private theorem childSpec_branch {n rn rd d : ℕ}
    (ih_le : ∀ {H : Formula signature n}, IsConstFreeAltNNF H → H.depthWith binaryCost < d →
      (compileAltNNF H).toList ≠ [] ∧ (compileAltNNF H).Computes a6 (H.eval interpretation) ∧
      ∀ m, H.depthWith binaryCost ≤ m → rd ^ m * (compileAltNNF H).toList.length ≤ 2 * rn ^ m)
    (neg : Bool) (ch : ChannelSpec) {B A0 A1 : Formula signature n}
    (hB : IsConstFreeAltNNF B) (hA0 : IsConstFreeAltNNF A0) (hA1 : IsConstFreeAltNNF A1)
    (hBd : B.depthWith binaryCost + 2 ≤ d)
    (hA0d : A0.depthWith binaryCost + 3 ≤ d) (hA1d : A1.depthWith binaryCost + 3 ≤ d)
    {f : (Fin n → Bool) → Bool}
    (heval : ∀ x, f x =
      ((if neg then
          B.eval interpretation x && (A0.eval interpretation x || A1.eval interpretation x)
        else
          B.eval interpretation x || (A0.eval interpretation x && A1.eval interpretation x)) ^^
        neg)) :
    ChildSpec rn rd d ch
      (altComb3 neg ch (compileAltNNF B) (compileAltNNF A0) (compileAltNNF A1)) f := by
  obtain ⟨hBne, hBcomp, hBlen⟩ := ih_le hB (by omega)
  obtain ⟨hA0ne, hA0comp, hA0len⟩ := ih_le hA0 (by omega)
  obtain ⟨hA1ne, hA1comp, hA1len⟩ := ih_le hA1 (by omega)
  refine ⟨altComb3_ne_nil neg ch hBne, fun x => ?_, ?_⟩
  · have hx := altComb3_channelComputes neg ch hBne hA0ne hA1ne hBcomp hA0comp hA1comp x
    rw [heval x]
    exact hx
  · rw [altComb3_length]
    exact sideLenBound_bin3 (by omega) (fun k _ => hBlen (k + 1) (by omega))
      (fun k _ => hA0len k (by omega)) (fun k _ => hA1len k (by omega))

private theorem compileAltChild_bin_eq {n : ℕ} (neg : Bool) (ch : ChannelSpec)
    {sub C0 C1 : Formula signature n}
    (hmatch : matchBin (if neg then .and else .or) sub = some (C0, C1)) :
    compileAltChild neg ch sub =
      match matchBin (if neg then .or else .and) C1 with
      | some (a0, a1) => altComb3 neg ch (compileAltNNF C0) (compileAltNNF a0) (compileAltNNF a1)
      | none =>
        match matchBin (if neg then .or else .and) C0 with
        | some (a0, a1) =>
          altComb3 neg ch (compileAltNNF C1) (compileAltNNF a0) (compileAltNNF a1)
        | none => altComb2 neg ch (compileAltNNF C0) (compileAltNNF C1) := by
  cases sub with
  | input _ => simp [matchBin] at hmatch
  | gate op args =>
    cases op with
    | const _ | not => simp [matchBin] at hmatch
    | and | or =>
      unfold compileAltChild compileAltSide
      dsimp only
      split
      · rename_i heq
        exact absurd (hmatch.symm.trans heq) (Option.some_ne_none _)
      · rename_i c0 c1 heq
        obtain ⟨rfl, rfl⟩ := Option.some.inj (hmatch.symm.trans heq)
        split
        · rename_i a0 a1 h1
          simp only [h1]
        · rename_i h1
          simp only [h1]
          split
          · rename_i a0 a1 h0
            simp only [h0]
          · rename_i h0
            simp only [h0]

private theorem compileAltChild_bin_spec {n rn rd d : ℕ} (hr3 : 3 * rd ≤ rn)
    (ih_le : ∀ {H : Formula signature n}, IsConstFreeAltNNF H → H.depthWith binaryCost < d →
      (compileAltNNF H).toList ≠ [] ∧ (compileAltNNF H).Computes a6 (H.eval interpretation) ∧
      ∀ m, H.depthWith binaryCost ≤ m → rd ^ m * (compileAltNNF H).toList.length ≤ 2 * rn ^ m)
    (neg : Bool) (ch : ChannelSpec) {sub C0 C1 : Formula signature n}
    (hC0 : IsConstFreeAltNNF C0) (hC1 : IsConstFreeAltNNF C1)
    (hC0no : if neg then ¬isAndRoot C0 else ¬isOrRoot C0)
    (hC1no : if neg then ¬isAndRoot C1 else ¬isOrRoot C1)
    (hdep : max (C0.depthWith binaryCost) (C1.depthWith binaryCost) + 2 ≤ d)
    (hmatch : matchBin (if neg then .and else .or) sub = some (C0, C1))
    (heval : ∀ x, sub.eval interpretation x =
      if neg then C0.eval interpretation x && C1.eval interpretation x
      else C0.eval interpretation x || C1.eval interpretation x) :
    ChildSpec rn rd d ch (compileAltChild neg ch sub)
      (fun x => sub.eval interpretation x ^^ neg) := by
  have hSome {B X a0 a1 : Formula signature n} (hB : IsConstFreeAltNNF B)
      (hX : IsConstFreeAltNNF X) (hm : matchBin (if neg then .or else .and) X = some (a0, a1))
      (hBd : B.depthWith binaryCost + 2 ≤ d) (hXd : X.depthWith binaryCost + 2 ≤ d)
      (hcomm : ∀ x, sub.eval interpretation x =
        if neg then B.eval interpretation x && X.eval interpretation x
        else B.eval interpretation x || X.eval interpretation x) :
      ChildSpec rn rd d ch
        (altComb3 neg ch (compileAltNNF B) (compileAltNNF a0) (compileAltNNF a1))
        (fun x => sub.eval interpretation x ^^ neg) := by
    obtain ⟨ha0, ha1, hdX, heX⟩ := isConstFreeAltNNF_of_matchBin neg hX hm
    exact childSpec_branch ih_le neg ch hB ha0 ha1 hBd (by omega) (by omega) fun x =>
      congrArg (· ^^ neg) (by rw [hcomm x, heX x]; cases neg <;> rfl)
  rw [compileAltChild_bin_eq neg ch hmatch]
  cases hm1 : matchBin (if neg then .or else .and) C1 with
  | some p => exact hSome hC0 hC1 hm1 (by omega) (by omega) heval
  | none =>
    cases hm0 : matchBin (if neg then .or else .and) C0 with
    | some p =>
      exact hSome hC1 hC0 hm0 (by omega) (by omega) fun x => by
        rw [heval x]; cases neg <;> simp [Bool.and_comm, Bool.or_comm]
    | none =>
      obtain ⟨h0ne, h0comp, _⟩ := ih_le hC0 (by omega)
      obtain ⟨h1ne, h1comp, _⟩ := ih_le hC1 (by omega)
      have h0l := length_compileAltNNF_of_matchBin_none neg hC0 hC0no hm0
      have h1l := length_compileAltNNF_of_matchBin_none neg hC1 hC1no hm1
      refine ⟨altComb2_ne_nil neg ch h0ne, fun x => ?_, ?_⟩
      · have hx := altComb2_channelComputes neg ch h0ne h1ne h0comp h1comp x
        simpa only [heval x] using hx
      · simpa only [altComb2_length, h0l, h1l] using sideLenBound_three hr3 (by omega)

private theorem compileAltChild_spec {n rn rd d : ℕ} (hr3 : 3 * rd ≤ rn)
    (ih_le : ∀ {H : Formula signature n}, IsConstFreeAltNNF H → H.depthWith binaryCost < d →
      (compileAltNNF H).toList ≠ [] ∧ (compileAltNNF H).Computes a6 (H.eval interpretation) ∧
      ∀ m, H.depthWith binaryCost ≤ m → rd ^ m * (compileAltNNF H).toList.length ≤ 2 * rn ^ m)
    (neg : Bool) (ch : ChannelSpec) {sub : Formula signature n}
    (hsub : IsConstFreeAltNNF sub)
    (hroot : if neg then ¬isOrRoot sub else ¬isAndRoot sub)
    (hdep : sub.depthWith binaryCost + 1 ≤ d) :
    ChildSpec rn rd d ch (compileAltChild neg ch sub)
      (fun x => sub.eval interpretation x ^^ neg) := by
  have hr_le : rd ≤ rn := by omega
  cases hsub with
  | input i =>
    cases neg
    · exact ⟨ch.toList_chanVar_ne_nil (toList_litPosProg_ne_nil i),
        by simpa [compileAltChild, compileAltSide] using
          ch.channelComputes_chanVar (computes_litPosProg i),
        sideLenBound_one hr_le⟩
    · exact ⟨ch.toList_chanVar_ne_nil (toList_litNegProg_ne_nil i),
        by simpa [compileAltChild, compileAltSide] using
          ch.channelComputes_chanVar (computes_litNegProg i),
        sideLenBound_one hr_le⟩
  | not_input i =>
    cases neg
    · refine ⟨ch.toList_chanVar_ne_nil (toList_litNegProg_ne_nil i), fun x => ?_,
        sideLenBound_one hr_le⟩
      have hx := ch.channelComputes_chanVar (computes_litNegProg i) x
      exact (if_congr (by simp : ((!x i) = true) ↔
        (((Formula.input i).not.eval interpretation x ^^ false) = true)) rfl rfl).mp hx
    · refine ⟨ch.toList_chanVar_ne_nil (toList_litPosProg_ne_nil i), fun x => ?_,
        sideLenBound_one hr_le⟩
      have hx := ch.channelComputes_chanVar (computes_litPosProg i) x
      exact (if_congr (by simp : (x i = true) ↔
        (((Formula.input i).not.eval interpretation x ^^ true) = true)) rfl rfl).mp hx
  | @and C0 C1 hC0 hC1 hC0na hC1na =>
    cases neg
    · exact absurd trivial hroot
    · exact compileAltChild_bin_spec hr3 ih_le true ch hC0 hC1 hC0na hC1na
        (by simpa only [Formula.depthWith_and, binaryCost_and] using hdep) rfl (fun _ => by simp)
  | @or C0 C1 hC0 hC1 hC0no hC1no =>
    cases neg
    · exact compileAltChild_bin_spec hr3 ih_le false ch hC0 hC1 hC0no hC1no
        (by simpa only [Formula.depthWith_or, binaryCost_or] using hdep) rfl (fun _ => by simp)
    · exact absurd trivial hroot

/-- Parametric soundness and pure-integer exponential length bound for `compileAltNNF`:
for any natural numbers `rn, rd` with `3 * rd ≤ rn` and `4 * rn * rd ^ 2 + 16 * rd ^ 3 ≤ rn ^ 3`,
every constant-free alternating NNF formula `F` of binary-gate depth `d` compiles to a non-empty
`A₆`-program `a₆`-computing `F` with `rd ^ d * |P| ≤ 2 * rn ^ d`. -/
theorem compileAltNNF_spec_parametric {n rn rd : ℕ} (hr3 : 3 * rd ≤ rn)
    (hcubic : 4 * rn * rd ^ 2 + 16 * rd ^ 3 ≤ rn ^ 3) :
    ∀ (d : ℕ) (F : Formula signature n),
      IsConstFreeAltNNF F → F.depthWith binaryCost = d →
      (compileAltNNF F).toList ≠ [] ∧
      (compileAltNNF F).Computes a6 (F.eval interpretation) ∧
      rd ^ d * (compileAltNNF F).toList.length ≤ 2 * rn ^ d := by
  have hr_le : rd ≤ rn := by omega
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    have ih_le : ∀ {H : Formula signature n}, IsConstFreeAltNNF H →
        H.depthWith binaryCost < d →
        (compileAltNNF H).toList ≠ [] ∧
        (compileAltNNF H).Computes a6 (H.eval interpretation) ∧
        ∀ m, H.depthWith binaryCost ≤ m →
          rd ^ m * (compileAltNNF H).toList.length ≤ 2 * rn ^ m := by
      intro H hH hlt
      obtain ⟨hne, hcomp, hlen⟩ := ih _ hlt H hH rfl
      exact ⟨hne, hcomp, fun m hm => bound_lift hr_le hm hlen⟩
    have hBinStep (neg : Bool) {F0 F1 : Formula signature n}
        (hF0 : IsConstFreeAltNNF F0) (hF1 : IsConstFreeAltNNF F1)
        (h0r : if neg then ¬isOrRoot F0 else ¬isAndRoot F0)
        (h1r : if neg then ¬isOrRoot F1 else ¬isAndRoot F1)
        (hmax : max (F0.depthWith binaryCost) (F1.depthWith binaryCost) + 1 = d) :
        let P := combineChannels (compileAltChild neg leftChannel F0)
          (compileAltChild neg rightChannel F1)
        P.toList ≠ [] ∧
        P.Computes a6 (fun x =>
          (F0.eval interpretation x ^^ neg) && (F1.eval interpretation x ^^ neg)) ∧
        rd ^ d * P.toList.length ≤ 2 * rn ^ d := by
      obtain ⟨hLne, hLcomp, hLb⟩ :=
        compileAltChild_spec hr3 ih_le neg leftChannel hF0 h0r (by omega)
      obtain ⟨_, hRcomp, hRb⟩ :=
        compileAltChild_spec hr3 ih_le neg rightChannel hF1 h1r (by omega)
      exact ⟨toList_combineChannels_ne_nil hLne, computes_combineChannels hLcomp hRcomp, by
        rw [length_combineChannels]
        exact combine_sideLenBound hr3 hcubic (by omega) hLb hRb⟩
    intro F hF hdep
    cases hF with
    | input i =>
      have hd0 : d = 0 := by simpa using hdep.symm
      subst hd0
      rw [compileAltNNF_input]
      exact ⟨toList_litPosProg_ne_nil i, computes_litPosProg i, by simp [length_litPosProg]⟩
    | not_input i =>
      have hd0 : d = 0 := by simpa using hdep.symm
      subst hd0
      rw [compileAltNNF_not_input]
      exact ⟨toList_litNegProg_ne_nil i, computes_litNegProg i, by simp [length_litNegProg]⟩
    | @and F0 F1 hF0 hF1 hF0na hF1na =>
      obtain ⟨hne, hcomp, hlen⟩ := hBinStep false hF0 hF1 hF0na hF1na
        (by simpa only [Formula.depthWith_and, binaryCost_and] using hdep)
      rw [compileAltNNF_and]
      exact ⟨hne, fun x => (hcomp x).trans (if_congr (by simp) rfl rfl), hlen⟩
    | @or F0 F1 hF0 hF1 hF0no hF1no =>
      obtain ⟨hne, hcomp, hlen⟩ := hBinStep true hF0 hF1 hF0no hF1no
        (by simpa only [Formula.depthWith_or, binaryCost_or] using hdep)
      rw [compileAltNNF_or]
      exact ⟨toList_negateA6_ne_nil hne,
        fun x => (computes_negateA6 hne hcomp x).trans (if_congr (by simp) rfl rfl),
        by rw [length_negateA6]; exact hlen⟩

/-- **Computable `a₆`-target bound:** every constant-free alternating NNF formula `F` of
binary-gate depth `d` compiles via `compileAltNNF` to a non-empty `A₆`-program `a₆`-computing `F`
with `1000 ^ d * |P| ≤ 2 * 3043 ^ d`. -/
theorem compileAltNNF_spec {n : ℕ} {F : Formula signature n} (hF : IsConstFreeAltNNF F) :
    (compileAltNNF F).toList ≠ [] ∧
    (compileAltNNF F).Computes a6 (F.eval interpretation) ∧
    1000 ^ F.depthWith binaryCost * (compileAltNNF F).toList.length ≤
      2 * 3043 ^ F.depthWith binaryCost :=
  compileAltNNF_spec_parametric (by decide) r6_cubic_upper_bracket.le _ F hF rfl

/-- **`A₆` compilation for arbitrary target `σ ∈ C_{2,2}`:** for every constant-free alternating
NNF formula `F` of binary-gate depth `d` and every double transposition `σ ∈ C_{2,2}` of `A₆`,
there exists a non-empty `A₆`-program `P` that `σ`-computes `F` and satisfies
`1000 ^ d * |P| ≤ 2 * 3043 ^ d`. -/
theorem exists_a6_program_of_isConstFreeAltNNF {n : ℕ} {F : Formula signature n}
    (hF : IsConstFreeAltNNF F) {σ : A6} (hσ : IsDoubleTransposition (σ : Perm (Fin 6))) :
    ∃ P : MonoidProgram (Fin n) Bool A6,
      P.toList ≠ [] ∧
      P.Computes σ (F.eval interpretation) ∧
      1000 ^ F.depthWith binaryCost * P.toList.length ≤ 2 * 3043 ^ F.depthWith binaryCost := by
  obtain ⟨c, hc⟩ := exists_conj_a6_eq hσ
  obtain ⟨hne, hcomp, hlen⟩ := compileAltNNF_spec hF
  refine ⟨(compileAltNNF F).map (MulAut.conj c).toMonoidHom, toList_map_ne_nil _ hne,
    fun x => ?_, ?_⟩
  · have := hcomp.map (MulAut.conj c).toMonoidHom x
    simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hc] using this
  · simpa only [MonoidProgram.length_map] using hlen

/-- **Width-6 permutation branching-program bound (`Equiv.Perm (Fin 6)`):** mapping the
`A₆`-program into `S₆` gives a width-6 permutation branching program obeying the exact same
`1000 ^ d * |P| ≤ 2 * 3043 ^ d` bound. -/
theorem exists_perm6_program_of_isConstFreeAltNNF {n : ℕ} {F : Formula signature n}
    (hF : IsConstFreeAltNNF F) {σ : Perm (Fin 6)} (hσ : IsDoubleTransposition σ) :
    ∃ P : MonoidProgram (Fin n) Bool (Perm (Fin 6)),
      P.toList ≠ [] ∧
      P.Computes σ (F.eval interpretation) ∧
      1000 ^ F.depthWith binaryCost * P.toList.length ≤ 2 * 3043 ^ F.depthWith binaryCost := by
  obtain ⟨P, hne, hcomp, hlen⟩ :=
    exists_a6_program_of_isConstFreeAltNNF hF (σ := ⟨σ, hσ.mem_alternatingGroup⟩) hσ
  exact ⟨P.map (alternatingGroup (Fin 6)).subtype, toList_map_ne_nil _ hne, hcomp.map _,
    by simpa only [MonoidProgram.length_map] using hlen⟩

/-! ### Section 5: Balanced alternating lengths `d = 0..5` (`1, 4, 12, 32, 112, 320`) -/

/-- Exact balanced alternating formula family on `n` variables (`[NeZero n]`) indexed by root
connective (`isAnd = true` for `and`-rooted, `false` for `or`-rooted). -/
@[expose] def balancedAltFormula {n : ℕ} [NeZero n] : ℕ → Bool → Formula signature n
  | 0, _ => .input 0
  | d + 1, true => (balancedAltFormula d false).and (balancedAltFormula d false)
  | d + 1, false => (balancedAltFormula d true).or (balancedAltFormula d true)

theorem isConstFreeAltNNF_balancedAltFormula {n : ℕ} [NeZero n] :
    ∀ d b, IsConstFreeAltNNF (balancedAltFormula (n := n) d b)
  | 0, _ => .input 0
  | d + 1, true =>
    .and (isConstFreeAltNNF_balancedAltFormula d false)
      (isConstFreeAltNNF_balancedAltFormula d false)
      (by cases d <;> simp [balancedAltFormula, isAndRoot, Formula.or])
      (by cases d <;> simp [balancedAltFormula, isAndRoot, Formula.or])
  | d + 1, false =>
    .or (isConstFreeAltNNF_balancedAltFormula d true)
      (isConstFreeAltNNF_balancedAltFormula d true)
      (by cases d <;> simp [balancedAltFormula, isOrRoot, Formula.and])
      (by cases d <;> simp [balancedAltFormula, isOrRoot, Formula.and])

theorem depthWith_balancedAltFormula {n : ℕ} [NeZero n] :
    ∀ d b, (balancedAltFormula (n := n) d b).depthWith binaryCost = d
  | 0, _ => by simp [balancedAltFormula]
  | d + 1, true => by
    simp [balancedAltFormula, depthWith_balancedAltFormula d false]
  | d + 1, false => by
    simp [balancedAltFormula, depthWith_balancedAltFormula d true]

private theorem compileAltChild_balanced1 {n : ℕ} [NeZero n] (neg : Bool) (ch : ChannelSpec) :
    compileAltChild neg ch (balancedAltFormula (n := n) 1 neg) =
      altComb2 neg ch (litPosProg 0) (litPosProg 0) := by
  cases neg
  · change altComb2 false ch (compileAltNNF (Formula.input (0 : Fin n)))
      (compileAltNNF (Formula.input (0 : Fin n))) = _
    rw [compileAltNNF_input]
  · change altComb2 true ch (compileAltNNF (Formula.input (0 : Fin n)))
      (compileAltNNF (Formula.input (0 : Fin n))) = _
    rw [compileAltNNF_input]

/-- Exact recurrence `L(d + 3) = 4 * L(d + 1) + 16 * L(d)` for balanced alternating formulas. -/
theorem length_compileAltNNF_balanced_recurrence {n : ℕ} [NeZero n] (d : ℕ) :
    (compileAltNNF (balancedAltFormula (n := n) (d + 3) true)).toList.length =
      4 * (compileAltNNF (balancedAltFormula (n := n) (d + 1) true)).toList.length +
        16 * (compileAltNNF (balancedAltFormula (n := n) d false)).toList.length := by
  have hch (ch : ChannelSpec) :
      compileAltChild false ch (balancedAltFormula (n := n) (d + 2) false) =
        altComb3 false ch (compileAltNNF (balancedAltFormula (n := n) (d + 1) true))
          (compileAltNNF (balancedAltFormula (n := n) d false))
          (compileAltNNF (balancedAltFormula (n := n) d false)) := rfl
  rw [balancedAltFormula, compileAltNNF_and, length_combineChannels, hch leftChannel,
    hch rightChannel, altComb3_length, altComb3_length]
  omega

/-- Dual balanced recurrence for `or`-rooted formulas. -/
theorem length_compileAltNNF_balanced_false_eq_true {n : ℕ} [NeZero n] :
    ∀ d, (compileAltNNF (balancedAltFormula (n := n) d false)).toList.length =
      (compileAltNNF (balancedAltFormula (n := n) d true)).toList.length
  | 0 => rfl
  | 1 => by
    simp [balancedAltFormula, compileAltNNF_or, compileAltNNF_and, length_negateA6,
      compileAltChild, compileAltSide, length_litPosProg, length_litNegProg]
  | 2 => by
    change (compileAltNNF ((balancedAltFormula (n := n) 1 true).or
        (balancedAltFormula (n := n) 1 true))).toList.length =
      (compileAltNNF ((balancedAltFormula (n := n) 1 false).and
        (balancedAltFormula (n := n) 1 false))).toList.length
    rw [compileAltNNF_or, compileAltNNF_and, length_negateA6, length_combineChannels,
      length_combineChannels, compileAltChild_balanced1, compileAltChild_balanced1,
      compileAltChild_balanced1, compileAltChild_balanced1]
    simp [altComb2_length, length_litPosProg]
  | d + 3 => by
    have h1 := length_compileAltNNF_balanced_false_eq_true (n := n) (d + 1)
    have h0 := length_compileAltNNF_balanced_false_eq_true (n := n) d
    have hch (ch : ChannelSpec) :
        compileAltChild true ch (balancedAltFormula (n := n) (d + 2) true) =
          altComb3 true ch
            (compileAltNNF (balancedAltFormula (n := n) (d + 1) false))
            (compileAltNNF (balancedAltFormula (n := n) d true))
            (compileAltNNF (balancedAltFormula (n := n) d true)) := rfl
    rw [length_compileAltNNF_balanced_recurrence (n := n) d]
    change (compileAltNNF ((balancedAltFormula (n := n) (d + 2) true).or
        (balancedAltFormula (n := n) (d + 2) true))).toList.length = _
    rw [compileAltNNF_or, length_negateA6, length_combineChannels, hch leftChannel,
      hch rightChannel, altComb3_length, altComb3_length]
    omega

/-- Exact balanced compiled lengths for `d = 0, 1, 2, 3, 4, 5`: `1, 4, 12, 32, 112, 320`. -/
theorem length_compileAltNNF_balanced_0_to_5 {n : ℕ} [NeZero n] :
    (compileAltNNF (balancedAltFormula (n := n) 0 true)).toList.length = 1 ∧
    (compileAltNNF (balancedAltFormula (n := n) 1 true)).toList.length = 4 ∧
    (compileAltNNF (balancedAltFormula (n := n) 2 true)).toList.length = 12 ∧
    (compileAltNNF (balancedAltFormula (n := n) 3 true)).toList.length = 32 ∧
    (compileAltNNF (balancedAltFormula (n := n) 4 true)).toList.length = 112 ∧
    (compileAltNNF (balancedAltFormula (n := n) 5 true)).toList.length = 320 := by
  have h0 : (compileAltNNF (balancedAltFormula (n := n) 0 true)).toList.length = 1 := by
    simp [balancedAltFormula, compileAltNNF_input, length_litPosProg]
  have h1 : (compileAltNNF (balancedAltFormula (n := n) 1 true)).toList.length = 4 := by
    simp [balancedAltFormula, compileAltNNF_and, compileAltChild, compileAltSide, length_litPosProg]
  have h2 : (compileAltNNF (balancedAltFormula (n := n) 2 true)).toList.length = 12 := by
    rw [balancedAltFormula, compileAltNNF_and, length_combineChannels,
      compileAltChild_balanced1, compileAltChild_balanced1]
    simp [altComb2_length, length_litPosProg]
  have h3 : (compileAltNNF (balancedAltFormula (n := n) 3 true)).toList.length = 32 := by
    rw [length_compileAltNNF_balanced_recurrence 0,
      length_compileAltNNF_balanced_false_eq_true 0, h1, h0]
  have h4 : (compileAltNNF (balancedAltFormula (n := n) 4 true)).toList.length = 112 := by
    rw [length_compileAltNNF_balanced_recurrence 1,
      length_compileAltNNF_balanced_false_eq_true 1, h2, h1]
  have h5 : (compileAltNNF (balancedAltFormula (n := n) 5 true)).toList.length = 320 := by
    rw [length_compileAltNNF_balanced_recurrence 2,
      length_compileAltNNF_balanced_false_eq_true 2, h3, h2]
  exact ⟨h0, h1, h2, h3, h4, h5⟩

/-! ### Section 6: Constant-free `{NAND}`-only formulas (forward inclusion & equal-depth caveat) -/

/-- A constant-free positive-leaf `{NAND}`-only formula on `n` Boolean inputs. -/
inductive NandFormula (n : ℕ) : Type
  /-- Positive input variable `xᵢ`. -/
  | input (i : Fin n)
  /-- Binary NAND gate `¬(left ∧ right)`. -/
  | nand (left right : NandFormula n)

namespace NandFormula

/-- Evaluate a `{NAND}`-only formula on a bitstring. -/
@[expose] def eval {n : ℕ} : NandFormula n → BitString n → Bool
  | .input i, x => x i
  | .nand l r, x => !(l.eval x && r.eval x)

/-- Gate depth of a `{NAND}`-only formula. -/
@[expose] def depth {n : ℕ} : NandFormula n → ℕ
  | .input _ => 0
  | .nand l r => max l.depth r.depth + 1

/-- Convert a `{NAND}`-only formula (or its negation when `neg = true`) to a constant-free
alternating NNF De Morgan formula of the exact same binary-gate depth. -/
@[expose] def toDeMorgan {n : ℕ} : NandFormula n → Bool → Formula signature n
  | .input i, false => .input i
  | .input i, true => (Formula.input i).not
  | .nand l r, false => (l.toDeMorgan true).or (r.toDeMorgan true)
  | .nand l r, true => (l.toDeMorgan false).and (r.toDeMorgan false)

theorem eval_toDeMorgan {n : ℕ} (F : NandFormula n) (neg : Bool) (x : BitString n) :
    (F.toDeMorgan neg).eval interpretation x = (F.eval x ^^ neg) := by
  induction F generalizing neg with
  | input i => cases neg <;> simp [toDeMorgan, eval]
  | nand l r ihl ihr =>
    cases neg <;> simp only [toDeMorgan, Formula.eval_or, Formula.eval_and, eval, ihl, ihr]
    · cases l.eval x <;> cases r.eval x <;> rfl
    · cases l.eval x <;> cases r.eval x <;> rfl

theorem depthWith_toDeMorgan {n : ℕ} (F : NandFormula n) (neg : Bool) :
    (F.toDeMorgan neg).depthWith binaryCost = F.depth := by
  induction F generalizing neg with
  | input i => cases neg <;> simp [toDeMorgan, depth]
  | nand l r ihl ihr =>
    cases neg <;> simp [toDeMorgan, depth, ihl, ihr]

private theorem not_isOrRoot_toDeMorgan_true {n : ℕ} (F : NandFormula n) :
    ¬isOrRoot (F.toDeMorgan true) := by
  cases F <;> simp [toDeMorgan, isOrRoot, Formula.not, Formula.and]

private theorem not_isAndRoot_toDeMorgan_false {n : ℕ} (F : NandFormula n) :
    ¬isAndRoot (F.toDeMorgan false) := by
  cases F <;> simp [toDeMorgan, isAndRoot, Formula.or]

theorem isConstFreeAltNNF_toDeMorgan {n : ℕ} (F : NandFormula n) (neg : Bool) :
    IsConstFreeAltNNF (F.toDeMorgan neg) := by
  induction F generalizing neg with
  | input i =>
    cases neg
    · exact .input i
    · exact .not_input i
  | nand l r ihl ihr =>
    cases neg
    · exact .or (ihl true) (ihr true)
        (not_isOrRoot_toDeMorgan_true l) (not_isOrRoot_toDeMorgan_true r)
    · exact .and (ihl false) (ihr false)
        (not_isAndRoot_toDeMorgan_false l) (not_isAndRoot_toDeMorgan_false r)

end NandFormula

/-- **Forward `{NAND}`-only compilation bound:** every constant-free `{NAND}`-only formula of depth
`d` is `σ`-computed (for every `σ ∈ C_{2,2}`) by a non-empty `A₆`-program obeying
`1000 ^ d * |P| ≤ 2 * 3043 ^ d`. -/
theorem exists_a6_program_of_nandFormula {n : ℕ} (F : NandFormula n)
    {σ : A6} (hσ : IsDoubleTransposition (σ : Perm (Fin 6))) :
    ∃ P : MonoidProgram (Fin n) Bool A6,
      P.toList ≠ [] ∧
      P.Computes σ F.eval ∧
      1000 ^ F.depth * P.toList.length ≤ 2 * 3043 ^ F.depth := by
  obtain ⟨P, hne, hcomp, hlen⟩ :=
    exists_a6_program_of_isConstFreeAltNNF (F.isConstFreeAltNNF_toDeMorgan false) hσ
  rw [F.depthWith_toDeMorgan false] at hlen
  refine ⟨P, hne, fun x => ?_, hlen⟩
  rw [hcomp x, F.eval_toDeMorgan false x, Bool.xor_false]

/-- **Equal-depth converse caveat:** the constant-free alternating NNF formula `x₀ ∧ x₁` has
binary-gate depth `1`, yet no positive-leaf `{NAND}`-only formula of depth `≤ 1` computes
`x₀ && x₁` (the reverse conversion at equal depth requires negated leaves and an optional root
negation). -/
theorem not_exists_nandFormula_depth_le_one_and2 :
    ¬∃ F : NandFormula 2, F.depth ≤ 1 ∧ ∀ x : BitString 2, F.eval x = (x 0 && x 1) := by
  rintro ⟨F, hdep, heval⟩
  cases F with
  | input i =>
    fin_cases i
    · have := heval ![true, false]
      simp [NandFormula.eval] at this
    · have := heval ![false, true]
      simp [NandFormula.eval] at this
  | nand l r =>
    have hl : l.depth = 0 := by
      simp [NandFormula.depth] at hdep
      omega
    have hr : r.depth = 0 := by
      simp [NandFormula.depth] at hdep
      omega
    cases l with
    | nand _ _ => simp [NandFormula.depth] at hl
    | input i =>
      cases r with
      | nand _ _ => simp [NandFormula.depth] at hr
      | input j =>
        have h00 := heval ![false, false]
        fin_cases i <;> fin_cases j <;> simp [NandFormula.eval] at h00

end Cslib.Circuits.Boolean.BarringtonA6D8
