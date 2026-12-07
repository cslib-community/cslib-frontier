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
   (bracketing the unique positive root `r₆` of `r₆ ^ 3 = 4 * r₆ + 16` in `(3042/1000, 3043/1000)`,
   with `2 ^ (321 / 200) < 3043 / 1000 < 2 ^ (201 / 125)`, i.e.
   `1.605 < log₂(3043/1000) < 1.608`), `1000 ^ d * |P| ≤ 2 * 3043 ^ d`. Balanced alternating
   formulas of depths `0, 1, 2, 3, 4, 5` achieve exact lengths `1, 4, 12, 32, 112, 320`.
4. **One-way `{NAND}`-only inclusion and equal-depth caveat (`NandFormula`):**
   Every constant-free `{NAND}`-only formula of depth `d` converts to a constant-free alternating
   NNF formula of exact depth `d`, inheriting the `1000 ^ d * |P| ≤ 2 * 3043 ^ d` bound. The
   reverse equal-depth inclusion for positive-leaf `{NAND}` formulas fails (`x₀ && x₁` is not
   computed by any depth-`≤ 1` positive-leaf `NandFormula 2`). Standalone constants `false` and
   `true` trivially compile to lengths `0` and `1` (the latter requiring `[NeZero n]`);
   constant-folding arbitrary formulas can break strict alternation.

## Novelty and citation note

These results are original clean-room formalizations graded conservatively at tier `N2a[Pub]`
(provisional `N1` pending direct primary-PDF verification of [Cleve1991] for explicit fixed
width-6 permutation branching-program constants; see also the constant-register algebraic lineage
[BenOrCleve1992] and classical width-5 `4 ^ d` [Barrington1989]).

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

@[expose] public section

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

/-- The non-identity central involution `a = ⁅g₀, h₀⁆` of `D₈`. -/
def center : G :=
  ⁅D.g₀, D.h₀⁆

/-- `g₀⁻¹ = g₀`. -/
theorem g₀_inv : D.g₀⁻¹ = D.g₀ :=
  inv_eq_of_mul_eq_one_right D.g₀_mul_self

/-- `h₀⁻¹ = h₀`. -/
theorem h₀_inv : D.h₀⁻¹ = D.h₀ :=
  inv_eq_of_mul_eq_one_right D.h₀_mul_self

/-- The commutator `⁅g₀, h₀⁆` equals `(g₀ * h₀) ^ 2`. -/
theorem center_eq_sq : D.center = (D.g₀ * D.h₀) ^ 2 := by
  rw [center, commutatorElement_def, D.g₀_inv, D.h₀_inv, sq, mul_assoc]

/-- The central element `a` is not `1`. -/
theorem center_ne_one : D.center ≠ 1 := by
  rw [D.center_eq_sq]
  exact D.gh_sq_ne_one

/-- `a * a = 1`. -/
theorem center_mul_self : D.center * D.center = 1 := by
  rw [D.center_eq_sq, ← pow_add]
  exact D.gh_pow_four

/-- `a⁻¹ = a`. -/
theorem center_inv : D.center⁻¹ = D.center :=
  inv_eq_of_mul_eq_one_right D.center_mul_self

/-- `(g₀ * h₀)⁻¹ = h₀ * g₀`. -/
theorem gh_inv : (D.g₀ * D.h₀)⁻¹ = D.h₀ * D.g₀ := by
  rw [mul_inv_rev, D.g₀_inv, D.h₀_inv]

/-- `a = (h₀ * g₀) ^ 2`. -/
theorem center_eq_hg_sq : D.center = (D.h₀ * D.g₀) ^ 2 := by
  calc D.center = D.center⁻¹ := D.center_inv.symm
    _ = ((D.g₀ * D.h₀) ^ 2)⁻¹ := by rw [D.center_eq_sq]
    _ = ((D.g₀ * D.h₀)⁻¹) ^ 2 := (inv_pow _ _).symm
    _ = (D.h₀ * D.g₀) ^ 2 := by rw [D.gh_inv]

/-- `g₀` commutes with `a`. -/
theorem g₀_comm_center : D.g₀ * D.center = D.center * D.g₀ := by
  calc D.g₀ * D.center
      = D.g₀ * (D.h₀ * D.g₀ * (D.h₀ * D.g₀)) := by rw [D.center_eq_hg_sq, sq]
    _ = (D.g₀ * D.h₀) * (D.g₀ * D.h₀) * D.g₀ := by group
    _ = D.center * D.g₀ := by rw [D.center_eq_sq, sq]

/-- `h₀` commutes with `a`. -/
theorem h₀_comm_center : D.h₀ * D.center = D.center * D.h₀ := by
  calc D.h₀ * D.center
      = D.h₀ * (D.g₀ * D.h₀ * (D.g₀ * D.h₀)) := by rw [D.center_eq_sq, sq]
    _ = (D.h₀ * D.g₀) * (D.h₀ * D.g₀) * D.h₀ := by group
    _ = D.center * D.h₀ := by rw [D.center_eq_hg_sq, sq]

/-- `g₀ * h₀ * g₀ = a * h₀`. -/
theorem conj_g₀_h₀ : D.g₀ * D.h₀ * D.g₀ = D.center * D.h₀ := by
  rw [center, commutatorElement_def, D.g₀_inv, D.h₀_inv]
  calc D.g₀ * D.h₀ * D.g₀
      = D.g₀ * D.h₀ * D.g₀ * (D.h₀ * D.h₀) := by rw [D.h₀_mul_self, mul_one]
    _ = D.g₀ * D.h₀ * D.g₀ * D.h₀ * D.h₀ := by group

/-- `g₀ * h₀ = a * (h₀ * g₀)`. -/
theorem g₀_mul_h₀ : D.g₀ * D.h₀ = D.center * (D.h₀ * D.g₀) := by
  calc D.g₀ * D.h₀
      = (D.g₀ * D.h₀ * D.g₀) * D.g₀ := by rw [mul_assoc, D.g₀_mul_self, mul_one]
    _ = D.center * (D.h₀ * D.g₀) := by rw [D.conj_g₀_h₀, mul_assoc]

/-- Left false region `L₀ = {1, a} = Z(D₈)`. -/
def leftZero : Set G :=
  {1, D.center}

/-- Left true region `L₁ = {g₀, g₀ * a}`. -/
def leftOne : Set G :=
  {D.g₀, D.g₀ * D.center}

/-- Right false region `R₀ = L₀ ∪ L₁ = {1, a, g₀, g₀ * a} ≅ V₄`. -/
def rightZero : Set G :=
  D.leftZero ∪ D.leftOne

/-- Right true region `R₁ = h₀ • R₀ = {h₀, h₀ * a, h₀ * g₀, h₀ * g₀ * a}`. -/
def rightOne : Set G :=
  {D.h₀, D.h₀ * D.center, D.h₀ * D.g₀, D.h₀ * D.g₀ * D.center}

/-- `g₀` is distinct from `1` and `a`. -/
theorem g₀_not_mem_leftZero : D.g₀ ∉ D.leftZero := by
  rintro (hg | hg)
  · apply D.center_ne_one
    rw [center, hg, commutatorElement_one_left]
  · apply D.center_ne_one
    rw [D.center_eq_sq, sq, hg]
    have hcomm : D.center * D.h₀ = D.h₀ * D.center := D.h₀_comm_center.symm
    calc D.center * D.h₀ * (D.center * D.h₀)
        = (D.center * D.center) * (D.h₀ * D.h₀) := by
            rw [mul_assoc D.center D.h₀, ← mul_assoc D.h₀ D.center, ← hcomm]
            group
      _ = 1 := by rw [D.center_mul_self, D.h₀_mul_self, mul_one]

/-- `L₀` and `L₁` are disjoint. -/
theorem disjoint_leftZero_leftOne : Disjoint D.leftZero D.leftOne := by
  rw [Set.disjoint_left]
  intro x hx0 hx1
  apply D.g₀_not_mem_leftZero
  rcases hx0 with rfl | rfl <;> rcases hx1 with h | h
  · exact Or.inl h.symm
  · have : D.g₀ = D.center := by
      calc D.g₀ = D.g₀ * (D.center * D.center) := by rw [D.center_mul_self, mul_one]
        _ = (D.g₀ * D.center) * D.center := (mul_assoc _ _ _).symm
        _ = D.center := by rw [← h, one_mul]
    exact Or.inr this
  · exact Or.inr h.symm
  · have : D.g₀ = 1 := by
      calc D.g₀ = D.g₀ * (D.center * D.center) := by rw [D.center_mul_self, mul_one]
        _ = (D.g₀ * D.center) * D.center := (mul_assoc _ _ _).symm
        _ = D.center * D.center := by rw [← h]
        _ = 1 := D.center_mul_self
    exact Or.inl this

/-- `h₀` does not lie in `R₀`. -/
theorem h₀_not_mem_rightZero : D.h₀ ∉ D.rightZero := by
  rintro ((hh | hh) | (hh | hh))
  · exact D.center_ne_one (by rw [center, hh, commutatorElement_one_right])
  · apply D.center_ne_one
    rw [D.center_eq_sq, sq, hh]
    calc D.g₀ * D.center * (D.g₀ * D.center)
        = (D.g₀ * D.g₀) * (D.center * D.center) := by
            rw [mul_assoc D.g₀ D.center, ← mul_assoc D.center D.g₀, ← D.g₀_comm_center]
            group
      _ = 1 := by rw [D.g₀_mul_self, D.center_mul_self, mul_one]
  · apply D.gh_sq_ne_one
    rw [sq, hh, D.g₀_mul_self, mul_one]
  · apply D.gh_sq_ne_one
    rw [sq, hh, ← mul_assoc D.g₀ D.g₀ D.center, D.g₀_mul_self, one_mul]
    exact D.center_mul_self

/-- `R₀` and `R₁` are disjoint. -/
theorem disjoint_rightZero_rightOne : Disjoint D.rightZero D.rightOne := by
  have hmul : ∀ r ∈ D.rightZero, ∀ s ∈ D.rightZero, r * s ∈ D.rightZero := by
    intro r hr s hs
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
      rw [mul_assoc, ← D.g₀_comm_center, ← mul_assoc, D.g₀_mul_self, one_mul]; rfl
    · refine Or.inl (Or.inl ?_)
      calc D.g₀ * D.center * (D.g₀ * D.center)
          = (D.g₀ * D.g₀) * (D.center * D.center) := by
              rw [mul_assoc D.g₀ D.center, ← mul_assoc D.center D.g₀, ← D.g₀_comm_center]
              group
        _ = 1 := by rw [D.g₀_mul_self, D.center_mul_self, mul_one]
  rw [Set.disjoint_left]
  intro x hx0 hx1
  have hr1 : ∃ r ∈ D.rightZero, x = D.h₀ * r := by
    rcases hx1 with rfl | rfl | rfl | rfl
    · exact ⟨1, Or.inl (Or.inl rfl), (mul_one _).symm⟩
    · exact ⟨D.center, Or.inl (Or.inr rfl), rfl⟩
    · exact ⟨D.g₀, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨D.g₀ * D.center, Or.inr (Or.inr rfl), mul_assoc _ _ _⟩
  obtain ⟨r, hr, rfl⟩ := hr1
  have hrinv : r * r = 1 := by
    rcases hr with (rfl | rfl) | (rfl | rfl)
    · exact one_mul 1
    · exact D.center_mul_self
    · exact D.g₀_mul_self
    · calc D.g₀ * D.center * (D.g₀ * D.center)
          = (D.g₀ * D.g₀) * (D.center * D.center) := by
              rw [mul_assoc D.g₀ D.center, ← mul_assoc D.center D.g₀, ← D.g₀_comm_center]
              group
        _ = 1 := by rw [D.g₀_mul_self, D.center_mul_self, mul_one]
  apply D.h₀_not_mem_rightZero
  have : D.h₀ = (D.h₀ * r) * r := by rw [mul_assoc, hrinv, mul_one]
  rw [this]
  exact hmul _ hx0 _ hr

/-- Exact subgroup order: `⟨g₀, h₀⟩` has cardinality `8`. -/
theorem card_closure_eq_eight :
    Nat.card (Subgroup.closure ({D.g₀, D.h₀} : Set G)) = 8 := by
  classical
  let elems : Fin 8 → G :=
    ![1, D.center, D.g₀, D.g₀ * D.center,
      D.h₀, D.h₀ * D.center, D.h₀ * D.g₀, D.h₀ * D.g₀ * D.center]
  have hmem : ∀ k : Fin 8, elems k ∈ Subgroup.closure ({D.g₀, D.h₀} : Set G) := by
    have hg : D.g₀ ∈ Subgroup.closure ({D.g₀, D.h₀} : Set G) :=
      Subgroup.subset_closure (by simp)
    have hh : D.h₀ ∈ Subgroup.closure ({D.g₀, D.h₀} : Set G) :=
      Subgroup.subset_closure (by simp)
    have ha : D.center ∈ Subgroup.closure ({D.g₀, D.h₀} : Set G) := by
      rw [D.center_eq_sq, sq]
      exact mul_mem (mul_mem hg hh) (mul_mem hg hh)
    intro k
    fin_cases k
    · exact one_mem _
    · exact ha
    · exact hg
    · exact mul_mem hg ha
    · exact hh
    · exact mul_mem hh ha
    · exact mul_mem hh hg
    · exact mul_mem (mul_mem hh hg) ha
  let elems4 : Fin 4 → G
    | 0 => 1
    | 1 => D.center
    | 2 => D.g₀
    | 3 => D.g₀ * D.center
  have h4inj : Function.Injective elems4 := by
    have hdisj := Set.disjoint_left.mp D.disjoint_leftZero_leftOne
    have hne := D.center_ne_one
    have h1g : (1 : G) ≠ D.g₀ := fun h => hdisj (Or.inl rfl) (h ▸ Or.inl rfl)
    have h1ga : (1 : G) ≠ D.g₀ * D.center := fun h => hdisj (Or.inl rfl) (h ▸ Or.inr rfl)
    have hag : D.center ≠ D.g₀ := fun h => hdisj (Or.inr rfl) (h ▸ Or.inl rfl)
    have haga : D.center ≠ D.g₀ * D.center := fun h => hdisj (Or.inr rfl) (h ▸ Or.inr rfl)
    have hgga : D.g₀ ≠ D.g₀ * D.center := fun h =>
      hne (mul_left_cancel (a := D.g₀) (by rw [mul_one]; exact h.symm))
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [elems4] at hab
    all_goals first
      | rfl | exact absurd hab hne | exact absurd hab.symm hne
      | exact absurd hab h1g | exact absurd hab.symm h1g
      | exact absurd hab h1ga | exact absurd hab.symm h1ga
      | exact absurd hab hag | exact absurd hab.symm hag
      | exact absurd hab haga | exact absurd hab.symm haga
      | exact absurd hab hgga | exact absurd hab.symm hgga
  have hlo : ∀ i : Fin 8, (hi : i.val < 4) → elems i = elems4 ⟨i.val, hi⟩ := by
    intro i hi
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
  have hhi : ∀ i : Fin 8, (hi : ¬i.val < 4) →
      elems i = D.h₀ * elems4 ⟨i.val - 4, by omega⟩ := by
    intro i hi
    fin_cases i
    · exact absurd (by decide : (0 : ℕ) < 4) hi
    · exact absurd (by decide : (1 : ℕ) < 4) hi
    · exact absurd (by decide : (2 : ℕ) < 4) hi
    · exact absurd (by decide : (3 : ℕ) < 4) hi
    · exact (mul_one _).symm
    · rfl
    · rfl
    · exact mul_assoc _ _ _
  have h4_mem : ∀ k : Fin 4, elems4 k ∈ D.rightZero := by
    intro k
    fin_cases k
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hh_mem : ∀ k : Fin 4, D.h₀ * elems4 k ∈ D.rightOne := by
    intro k
    fin_cases k
    · exact Or.inl (mul_one _)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (mul_assoc _ _ _).symm))
  have hinj : Function.Injective elems := by
    have hdisjR := Set.disjoint_left.mp D.disjoint_rightZero_rightOne
    intro i j hij
    by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
    · rw [hlo i hi, hlo j hj] at hij
      have hval := congrArg Fin.val (h4inj hij)
      exact Fin.ext hval
    · rw [hlo i hi, hhi j hj] at hij
      have h1 : elems4 ⟨i.val, hi⟩ ∈ D.rightOne := by rw [hij]; exact hh_mem _
      exact absurd h1 (hdisjR (h4_mem ⟨i.val, hi⟩))
    · rw [hhi i hi, hlo j hj] at hij
      have h1 : elems4 ⟨j.val, hj⟩ ∈ D.rightOne := by rw [← hij]; exact hh_mem _
      exact absurd h1 (hdisjR (h4_mem ⟨j.val, hj⟩))
    · rw [hhi i hi, hhi j hj] at hij
      have hval := congrArg Fin.val (h4inj (mul_left_cancel hij))
      dsimp only at hval
      exact Fin.ext (by omega)
  let S : Set G := D.rightZero ∪ D.rightOne
  have hS_sub : (Subgroup.closure ({D.g₀, D.h₀} : Set G) : Set G) ⊆ S := by
    have hmul_g : ∀ x ∈ S, D.g₀ * x ∈ S := by
      intro x hx
      rcases hx with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl | rfl | rfl)
      · exact Or.inl (Or.inr (Or.inl (mul_one _)))
      · exact Or.inl (Or.inr (Or.inr rfl))
      · exact Or.inl (Or.inl (Or.inl D.g₀_mul_self))
      · exact Or.inl (Or.inl (Or.inr (by rw [← mul_assoc, D.g₀_mul_self, one_mul]; rfl)))
      · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
        rw [D.g₀_mul_h₀, ← mul_assoc, ← D.h₀_comm_center, mul_assoc, D.g₀_comm_center, ← mul_assoc]
        rfl
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        calc D.g₀ * (D.h₀ * D.center)
            = (D.g₀ * D.h₀) * D.center := (mul_assoc _ _ _).symm
          _ = D.center * (D.h₀ * D.g₀) * D.center := by rw [D.g₀_mul_h₀]
          _ = (D.center * D.h₀) * D.g₀ * D.center := by rw [mul_assoc D.center D.h₀]
          _ = (D.h₀ * D.center) * D.g₀ * D.center := by rw [← D.h₀_comm_center]
          _ = D.h₀ * (D.center * D.g₀) * D.center := by rw [mul_assoc D.h₀]
          _ = D.h₀ * (D.g₀ * D.center) * D.center := by rw [← D.g₀_comm_center]
          _ = D.h₀ * D.g₀ * (D.center * D.center) := by group
          _ = D.h₀ * D.g₀ := by rw [D.center_mul_self, mul_one]
      · refine Or.inr (Or.inr (Or.inl ?_))
        rw [← mul_assoc, D.conj_g₀_h₀, ← D.h₀_comm_center]
      · refine Or.inr (Or.inl ?_)
        calc D.g₀ * (D.h₀ * D.g₀ * D.center)
            = (D.g₀ * D.h₀ * D.g₀) * D.center := by group
          _ = D.center * D.h₀ * D.center := by rw [D.conj_g₀_h₀]
          _ = D.h₀ * (D.center * D.center) := by rw [← D.h₀_comm_center, mul_assoc]
          _ = D.h₀ := by rw [D.center_mul_self, mul_one]
    have hmul_h : ∀ x ∈ S, D.h₀ * x ∈ S := by
      intro x hx
      rcases hx with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inl (mul_one _))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (mul_assoc _ _ _).symm)))
      · exact Or.inl (Or.inl (Or.inl D.h₀_mul_self))
      · exact Or.inl (Or.inl (Or.inr (by rw [← mul_assoc, D.h₀_mul_self, one_mul]; rfl)))
      · exact Or.inl (Or.inr (Or.inl (by rw [← mul_assoc, D.h₀_mul_self, one_mul])))
      · exact Or.inl (Or.inr (Or.inr (by
          rw [← mul_assoc, ← mul_assoc, D.h₀_mul_self, one_mul]; rfl)))
    intro x hx
    have hboth : (∀ z ∈ S, x * z ∈ S) ∧ (∀ z ∈ S, x⁻¹ * z ∈ S) := by
      refine Subgroup.closure_induction
        (p := fun y _ => (∀ z ∈ S, y * z ∈ S) ∧ (∀ z ∈ S, y⁻¹ * z ∈ S)) ?_ ?_ ?_ ?_ hx
      · rintro y (rfl | rfl)
        · exact ⟨hmul_g, fun z hz => by rw [D.g₀_inv]; exact hmul_g z hz⟩
        · exact ⟨hmul_h, fun z hz => by rw [D.h₀_inv]; exact hmul_h z hz⟩
      · exact ⟨fun z hz => by rwa [one_mul], fun z hz => by rwa [inv_one, one_mul]⟩
      · rintro u v _ _ ⟨hu, hu'⟩ ⟨hv, hv'⟩
        exact ⟨fun z hz => by rw [mul_assoc]; exact hu _ (hv z hz),
          fun z hz => by rw [mul_inv_rev, mul_assoc]; exact hv' _ (hu' z hz)⟩
      · rintro y _ ⟨hy, hy'⟩
        exact ⟨hy', fun z hz => by rw [inv_inv]; exact hy z hz⟩
    have : x * 1 ∈ S := hboth.1 1 (Or.inl (Or.inl (Or.inl rfl)))
    rwa [mul_one] at this
  let f : Fin 8 → Subgroup.closure ({D.g₀, D.h₀} : Set G) := fun k => ⟨elems k, hmem k⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun i j h => hinj (congrArg Subtype.val h), fun ⟨x, hx⟩ => ?_⟩
    rcases hS_sub hx with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
  rw [← Nat.card_eq_of_bijective f hbij, Nat.card_fin]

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
  have hr : ∃ r ∈ D.rightZero, y = D.h₀ * r := by
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨1, Or.inl (Or.inl rfl), (mul_one _).symm⟩
    · exact ⟨D.center, Or.inl (Or.inr rfl), rfl⟩
    · exact ⟨D.g₀, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨D.g₀ * D.center, Or.inr (Or.inr rfl), mul_assoc _ _ _⟩
  obtain ⟨r, hr, rfl⟩ := hr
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
              rw [mul_inv_rev]; group
        _ = D.g₀ * ((D.h₀ * r) * D.center) * D.center⁻¹ * D.g₀⁻¹ := by rw [hca]
        _ = D.g₀ * (D.h₀ * r) * D.g₀⁻¹ := by group
        _ = D.center * (D.h₀ * r) := hbase
  rw [commutatorElement_def, hconj]
  group

/-- **Theorem W2(1) (Decoupled `4 × 8` central-commutator master lemma):** for every
`x ∈ L₀ ∪ L₁` and `y ∈ R₀ ∪ R₁`, `⁅x, y⁆ = a` if `x ∈ L₁ ∧ y ∈ R₁` and `⁅x, y⁆ = 1` otherwise. -/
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
def IsDoubleTransposition (σ : Perm (Fin 6)) : Prop :=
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
def a6 : A6 :=
  ⟨⟨![1, 0, 3, 2, 4, 5], ![1, 0, 3, 2, 4, 5], by decide, by decide⟩, by
    rw [show (⟨![1, 0, 3, 2, 4, 5], ![1, 0, 3, 2, 4, 5], by decide, by decide⟩ : Perm (Fin 6)) =
      Equiv.swap 0 1 * Equiv.swap 2 3 by decide]
    exact mem_alt_two_swaps (by decide) (by decide)⟩

/-- Left swap involution `g₀ = (2 3)(4 5) = ![0, 1, 3, 2, 5, 4]` in `A₆`. -/
def g0 : A6 :=
  ⟨⟨![0, 1, 3, 2, 5, 4], ![0, 1, 3, 2, 5, 4], by decide, by decide⟩, by
    rw [show (⟨![0, 1, 3, 2, 5, 4], ![0, 1, 3, 2, 5, 4], by decide, by decide⟩ : Perm (Fin 6)) =
      Equiv.swap 2 3 * Equiv.swap 4 5 by decide]
    exact mem_alt_two_swaps (by decide) (by decide)⟩

/-- Right swap involution `h₀ = (0 2)(1 3) = ![2, 3, 0, 1, 4, 5]` in `A₆`. -/
def h0 : A6 :=
  ⟨⟨![2, 3, 0, 1, 4, 5], ![2, 3, 0, 1, 4, 5], by decide, by decide⟩, by
    rw [show (⟨![2, 3, 0, 1, 4, 5], ![2, 3, 0, 1, 4, 5], by decide, by decide⟩ : Perm (Fin 6)) =
      Equiv.swap 0 2 * Equiv.swap 1 3 by decide]
    exact mem_alt_two_swaps (by decide) (by decide)⟩

/-- Left conjugator `c₁ = (2 4)(3 5) = ![0, 1, 4, 5, 2, 3]` in `A₆`. -/
def c1 : A6 :=
  ⟨⟨![0, 1, 4, 5, 2, 3], ![0, 1, 4, 5, 2, 3], by decide, by decide⟩, by
    rw [show (⟨![0, 1, 4, 5, 2, 3], ![0, 1, 4, 5, 2, 3], by decide, by decide⟩ : Perm (Fin 6)) =
      Equiv.swap 2 4 * Equiv.swap 3 5 by decide]
    exact mem_alt_two_swaps (by decide) (by decide)⟩

/-- Left conjugator `c₂ = (0 4)(1 5) = ![4, 5, 2, 3, 0, 1]` in `A₆`. -/
def c2 : A6 :=
  ⟨⟨![4, 5, 2, 3, 0, 1], ![4, 5, 2, 3, 0, 1], by decide, by decide⟩, by
    rw [show (⟨![4, 5, 2, 3, 0, 1], ![4, 5, 2, 3, 0, 1], by decide, by decide⟩ : Perm (Fin 6)) =
      Equiv.swap 0 4 * Equiv.swap 1 5 by decide]
    exact mem_alt_two_swaps (by decide) (by decide)⟩

/-- Right conjugator `d₁ = (1 2)(4 5) = ![0, 2, 1, 3, 5, 4]` in `A₆`. -/
def d1 : A6 :=
  ⟨⟨![0, 2, 1, 3, 5, 4], ![0, 2, 1, 3, 5, 4], by decide, by decide⟩, by
    rw [show (⟨![0, 2, 1, 3, 5, 4], ![0, 2, 1, 3, 5, 4], by decide, by decide⟩ : Perm (Fin 6)) =
      Equiv.swap 1 2 * Equiv.swap 4 5 by decide]
    exact mem_alt_two_swaps (by decide) (by decide)⟩

/-- Right conjugator `d₂ = (1 3)(4 5) = ![0, 3, 2, 1, 5, 4]` in `A₆`. -/
def d2 : A6 :=
  ⟨⟨![0, 3, 2, 1, 5, 4], ![0, 3, 2, 1, 5, 4], by decide, by decide⟩, by
    rw [show (⟨![0, 3, 2, 1, 5, 4], ![0, 3, 2, 1, 5, 4], by decide, by decide⟩ : Perm (Fin 6)) =
      Equiv.swap 1 3 * Equiv.swap 4 5 by decide]
    exact mem_alt_two_swaps (by decide) (by decide)⟩

/-- Explicit `A₆` conjugator mapping `a₆` to `g₀`. -/
def conjToG0 : A6 :=
  ⟨⟨![2, 3, 4, 5, 0, 1], ![4, 5, 0, 1, 2, 3], by decide, by decide⟩, by
    rw [show (⟨![2, 3, 4, 5, 0, 1], ![4, 5, 0, 1, 2, 3], by decide, by decide⟩ : Perm (Fin 6)) =
      Equiv.swap 0 4 * Equiv.swap 0 2 * Equiv.swap 1 5 * Equiv.swap 1 3 by decide]
    exact mem_alt_four_swaps (by decide) (by decide) (by decide) (by decide)⟩

/-- Explicit `A₆` conjugator mapping `a₆` to `h₀` (equals `d₁`). -/
def conjToH0 : A6 := d1

/-- Explicit `A₆` conjugator mapping `a₆` to `c₁`. -/
def conjToC1 : A6 :=
  ⟨⟨![2, 4, 3, 5, 1, 0], ![5, 4, 0, 2, 1, 3], by decide, by decide⟩, by
    rw [show (⟨![2, 4, 3, 5, 1, 0], ![5, 4, 0, 2, 1, 3], by decide, by decide⟩ : Perm (Fin 6)) =
      Equiv.swap 0 5 * Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 1 4 by decide]
    exact mem_alt_four_swaps (by decide) (by decide) (by decide) (by decide)⟩

/-- Explicit `A₆` conjugator mapping `a₆` to `c₂`. -/
def conjToC2 : A6 :=
  ⟨⟨![0, 4, 1, 5, 3, 2], ![0, 2, 5, 4, 1, 3], by decide, by decide⟩, by
    rw [show (⟨![0, 4, 1, 5, 3, 2], ![0, 2, 5, 4, 1, 3], by decide, by decide⟩ : Perm (Fin 6)) =
      Equiv.swap 1 2 * Equiv.swap 1 5 * Equiv.swap 1 3 * Equiv.swap 1 4 by decide]
    exact mem_alt_four_swaps (by decide) (by decide) (by decide) (by decide)⟩

/-- Explicit `A₆` conjugator mapping `a₆` to `d₁`. -/
def conjToD1 : A6 :=
  ⟨⟨![1, 2, 4, 5, 0, 3], ![4, 0, 1, 5, 2, 3], by decide, by decide⟩, by
    rw [show (⟨![1, 2, 4, 5, 0, 3], ![4, 0, 1, 5, 2, 3], by decide, by decide⟩ : Perm (Fin 6)) =
      Equiv.swap 0 4 * Equiv.swap 0 2 * Equiv.swap 0 1 * Equiv.swap 3 5 by decide]
    exact mem_alt_four_swaps (by decide) (by decide) (by decide) (by decide)⟩

/-- Explicit `A₆` conjugator mapping `a₆` to `d₂`. -/
def conjToD2 : A6 :=
  ⟨⟨![1, 3, 4, 5, 2, 0], ![5, 0, 4, 1, 2, 3], by decide, by decide⟩, by
    rw [show (⟨![1, 3, 4, 5, 2, 0], ![5, 0, 4, 1, 2, 3], by decide, by decide⟩ : Perm (Fin 6)) =
      Equiv.swap 0 5 * Equiv.swap 0 3 * Equiv.swap 0 1 * Equiv.swap 2 4 by decide]
    exact mem_alt_four_swaps (by decide) (by decide) (by decide) (by decide)⟩

theorem conjToG0_spec : conjToG0 * a6 * conjToG0⁻¹ = g0 := by decide
theorem conjToH0_spec : conjToH0 * a6 * conjToH0⁻¹ = h0 := by decide
theorem conjToC1_spec : conjToC1 * a6 * conjToC1⁻¹ = c1 := by decide
theorem conjToC2_spec : conjToC2 * a6 * conjToC2⁻¹ = c2 := by decide
theorem conjToD1_spec : conjToD1 * a6 * conjToD1⁻¹ = d1 := by decide
theorem conjToD2_spec : conjToD2 * a6 * conjToD2⁻¹ = d2 := by decide

/-- `a₆` equals the product of disjoint transpositions `swap 0 1 * swap 2 3`. -/
theorem a6_val_eq_swaps : (a6 : Perm (Fin 6)) = Equiv.swap 0 1 * Equiv.swap 2 3 := by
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
    isDoubleTransposition_of_conj conjToG0_spec,
    isDoubleTransposition_of_conj conjToH0_spec,
    isDoubleTransposition_of_conj conjToC1_spec,
    isDoubleTransposition_of_conj conjToC2_spec,
    isDoubleTransposition_of_conj conjToD1_spec,
    isDoubleTransposition_of_conj conjToD2_spec⟩

/-- `a₆ * a₆ = 1`. -/
theorem a6_mul_self : a6 * a6 = 1 := by decide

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

private theorem fin6_mem_0123_of_ne_45 {x a b : Fin 6} (ha : a = 4 ∨ a = 5) (hb : b = 4 ∨ b = 5)
    (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  have h4 : x ≠ 4 := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hxa
    · exact hxb
    · exact absurd rfl hab
  have h5 : x ≠ 5 := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hxb
    · exact hxa
    · exact absurd rfl hab
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact absurd rfl h4
  · exact absurd rfl h5

private theorem a6_cent_mk_comm (b0 b1 b2 b3 : Bool) :
    let p : Perm (Fin 6) :=
      (if b0 then Equiv.swap 0 2 * Equiv.swap 1 3 else 1) *
      (if b1 then Equiv.swap 0 1 else 1) *
      (if b2 then Equiv.swap 2 3 else 1) *
      (if b3 then Equiv.swap 4 5 else 1)
    (a6 : Perm (Fin 6)) * p = p * (a6 : Perm (Fin 6)) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem a6_cent_mk_leftInv (b0 b1 b2 b3 : Bool) :
    let p : Perm (Fin 6) :=
      (if b0 then Equiv.swap 0 2 * Equiv.swap 1 3 else 1) *
      (if b1 then Equiv.swap 0 1 else 1) *
      (if b2 then Equiv.swap 2 3 else 1) *
      (if b3 then Equiv.swap 4 5 else 1)
    (decide (p 0 = 2 ∨ p 0 = 3), decide (p 0 = 1 ∨ p 0 = 3),
      decide (p 2 = 1 ∨ p 2 = 3), decide (p 4 = 5)) = (b0, b1, b2, b3) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem a6_fix_iff_45 {x : Fin 6} (h : (a6 : Perm (Fin 6)) x = x) : x = 4 ∨ x = 5 := by
  fin_cases x
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Exact size of the centralizer of `a₆` in `S₆` (`|C_{S₆}(a₆)| = 16`). -/
private theorem card_centralizer_a6_s6 :
    Nat.card (Subgroup.centralizer ({(a6 : Perm (Fin 6))} : Set (Perm (Fin 6)))) = 16 := by
  classical
  let mk : Bool × Bool × Bool × Bool → Perm (Fin 6)
    | (b0, b1, b2, b3) =>
      (if b0 then Equiv.swap 0 2 * Equiv.swap 1 3 else 1) *
      (if b1 then Equiv.swap 0 1 else 1) *
      (if b2 then Equiv.swap 2 3 else 1) *
      (if b3 then Equiv.swap 4 5 else 1)
  have hmk_comm : ∀ k,
      mk k ∈ Subgroup.centralizer ({(a6 : Perm (Fin 6))} : Set (Perm (Fin 6))) := by
    rintro ⟨b0, b1, b2, b3⟩
    rw [Subgroup.mem_centralizer_iff]
    rintro _ rfl
    exact a6_cent_mk_comm b0 b1 b2 b3
  have hmk_inj : Function.Injective mk := by
    rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ h
    have ha := a6_cent_mk_leftInv a0 a1 a2 a3
    have hb := a6_cent_mk_leftInv b0 b1 b2 b3
    change (decide (mk (a0, a1, a2, a3) 0 = 2 ∨ mk (a0, a1, a2, a3) 0 = 3),
      decide (mk (a0, a1, a2, a3) 0 = 1 ∨ mk (a0, a1, a2, a3) 0 = 3),
      decide (mk (a0, a1, a2, a3) 2 = 1 ∨ mk (a0, a1, a2, a3) 2 = 3),
      decide (mk (a0, a1, a2, a3) 4 = 5)) = _ at ha
    rw [h] at ha
    exact ha.symm.trans hb
  have hprop : ∀ u : Perm (Fin 6),
      u ∈ Subgroup.centralizer ({(a6 : Perm (Fin 6))} : Set (Perm (Fin 6))) →
      (u 4 = 4 ∨ u 4 = 5) ∧ (u 5 = 4 ∨ u 5 = 5) ∧ u 4 ≠ u 5 ∧
      (u 0 = 0 ∨ u 0 = 1 ∨ u 0 = 2 ∨ u 0 = 3) ∧
      u 1 = (a6 : Perm (Fin 6)) (u 0) ∧
      (u 2 = 0 ∨ u 2 = 1 ∨ u 2 = 2 ∨ u 2 = 3) ∧
      u 3 = (a6 : Perm (Fin 6)) (u 2) ∧
      u 2 ≠ u 0 ∧ u 2 ≠ u 1 := by
    intro u hu
    rw [Subgroup.mem_centralizer_iff] at hu
    have happ : ∀ i : Fin 6, (a6 : Perm (Fin 6)) (u i) = u ((a6 : Perm (Fin 6)) i) := fun i =>
      congrArg (fun p : Perm (Fin 6) => p i) (hu _ rfl)
    have hu4 : u 4 = 4 ∨ u 4 = 5 := a6_fix_iff_45 (by
      have ha4 : (a6 : Perm (Fin 6)) 4 = 4 := by decide
      simpa only [ha4] using happ 4)
    have hu5 : u 5 = 4 ∨ u 5 = 5 := a6_fix_iff_45 (by
      have ha5 : (a6 : Perm (Fin 6)) 5 = 5 := by decide
      simpa only [ha5] using happ 5)
    have h45ne : u 4 ≠ u 5 := fun h => absurd (u.injective h) (by decide)
    have hu0 : u 0 = 0 ∨ u 0 = 1 ∨ u 0 = 2 ∨ u 0 = 3 :=
      fin6_mem_0123_of_ne_45 hu4 hu5 h45ne
        (fun h => absurd (u.injective h) (by decide))
        (fun h => absurd (u.injective h) (by decide))
    have hu2 : u 2 = 0 ∨ u 2 = 1 ∨ u 2 = 2 ∨ u 2 = 3 :=
      fin6_mem_0123_of_ne_45 hu4 hu5 h45ne
        (fun h => absurd (u.injective h) (by decide))
        (fun h => absurd (u.injective h) (by decide))
    exact ⟨hu4, hu5, h45ne, hu0, (happ 0).symm, hu2, (happ 2).symm,
      fun h => absurd (u.injective h) (by decide),
      fun h => absurd (u.injective h) (by decide)⟩
  let invFn : Subgroup.centralizer ({(a6 : Perm (Fin 6))} : Set (Perm (Fin 6))) →
      Bool × Bool × Bool × Bool := fun u =>
    (decide (u.val 0 = 2 ∨ u.val 0 = 3), decide (u.val 0 = 1 ∨ u.val 0 = 3),
      decide (u.val 2 = 1 ∨ u.val 2 = 3), decide (u.val 4 = 5))
  have hinv_inj : Function.Injective invFn := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ heq
    obtain ⟨hu4, hu5, hu45, hu0, hu1, hu2, hu3, hu02, hu12⟩ := hprop u hu
    obtain ⟨hv4, hv5, hv45, hv0, hv1, hv2, hv3, hv02, hv12⟩ := hprop v hv
    simp only [invFn, Prod.mk.injEq, decide_eq_decide] at heq
    obtain ⟨hb0, hb1, hb2, hb3⟩ := heq
    have e0 : u 0 = v 0 := by
      rcases hu0 with h | h | h | h <;> rcases hv0 with h' | h' | h' | h' <;> simp_all
    have e1 : u 1 = v 1 := by rw [hu1, hv1, e0]
    have ha0 : (a6 : Perm (Fin 6)) 0 = 1 := by decide
    have ha1 : (a6 : Perm (Fin 6)) 1 = 0 := by decide
    have ha2 : (a6 : Perm (Fin 6)) 2 = 3 := by decide
    have ha3 : (a6 : Perm (Fin 6)) 3 = 2 := by decide
    have hdrop01 : ∀ x : Fin 6, (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) → x ≠ 0 → x ≠ 1 →
        x = 2 ∨ x = 3 := by
      rintro x (rfl | rfl | rfl | rfl) h0 h1
      · exact absurd rfl h0
      · exact absurd rfl h1
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hdrop23 : ∀ x : Fin 6, (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) → x ≠ 2 → x ≠ 3 →
        x = 0 ∨ x = 1 := by
      rintro x (rfl | rfl | rfl | rfl) h2 h3
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl h2
      · exact absurd rfl h3
    have e2 : u 2 = v 2 := by
      have hpair : (u 2 = 0 ∨ u 2 = 1) ∧ (v 2 = 0 ∨ v 2 = 1) ∨
          (u 2 = 2 ∨ u 2 = 3) ∧ (v 2 = 2 ∨ v 2 = 3) := by
        rw [e0] at hu02; rw [e1] at hu12
        rcases hv0 with h0 | h0 | h0 | h0
        · rw [h0] at hu02 hv02 hv1; rw [ha0] at hv1; rw [hv1] at hu12 hv12
          exact Or.inr ⟨hdrop01 _ hu2 hu02 hu12, hdrop01 _ hv2 hv02 hv12⟩
        · rw [h0] at hu02 hv02 hv1; rw [ha1] at hv1; rw [hv1] at hu12 hv12
          exact Or.inr ⟨hdrop01 _ hu2 hu12 hu02, hdrop01 _ hv2 hv12 hv02⟩
        · rw [h0] at hu02 hv02 hv1; rw [ha2] at hv1; rw [hv1] at hu12 hv12
          exact Or.inl ⟨hdrop23 _ hu2 hu02 hu12, hdrop23 _ hv2 hv02 hv12⟩
        · rw [h0] at hu02 hv02 hv1; rw [ha3] at hv1; rw [hv1] at hu12 hv12
          exact Or.inl ⟨hdrop23 _ hu2 hu12 hu02, hdrop23 _ hv2 hv12 hv02⟩
      rcases hpair with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
      · rcases hu' with h | h <;> rcases hv' with h' | h' <;> simp_all
      · rcases hu' with h | h <;> rcases hv' with h' | h' <;> simp_all
    have e3 : u 3 = v 3 := by rw [hu3, hv3, e2]
    have e4 : u 4 = v 4 := by
      rcases hu4 with h | h <;> rcases hv4 with h' | h'
      · exact h.trans h'.symm
      · exfalso; rw [h, h'] at hb3; exact absurd (hb3.mpr rfl) (by decide)
      · exfalso; rw [h, h'] at hb3; exact absurd (hb3.mp rfl) (by decide)
      · exact h.trans h'.symm
    have h45pair : ∀ x y : Fin 6, (x = 4 ∨ x = 5) → (y = 4 ∨ y = 5) → x ≠ y →
        (x = 4 → y = 5) ∧ (x = 5 → y = 4) := by
      rintro x y (rfl | rfl) (rfl | rfl) hne
      · exact absurd rfl hne
      · exact ⟨fun _ => rfl, fun h => absurd h (by decide)⟩
      · exact ⟨fun h => absurd h (by decide), fun _ => rfl⟩
      · exact absurd rfl hne
    have e5 : u 5 = v 5 := by
      have hpU := h45pair _ _ hu4 hu5 hu45
      have hpV := h45pair _ _ hv4 hv5 hv45
      rcases hu4 with h4 | h4
      · exact (hpU.1 h4).trans (hpV.1 (e4.symm.trans h4)).symm
      · exact (hpU.2 h4).trans (hpV.2 (e4.symm.trans h4)).symm
    refine Subtype.ext (Perm.ext fun i => ?_)
    match i with
    | ⟨0, _⟩ => exact e0
    | ⟨1, _⟩ => exact e1
    | ⟨2, _⟩ => exact e2
    | ⟨3, _⟩ => exact e3
    | ⟨4, _⟩ => exact e4
    | ⟨5, _⟩ => exact e5
  let fwd : (Bool × Bool × Bool × Bool) →
      Subgroup.centralizer ({(a6 : Perm (Fin 6))} : Set (Perm (Fin 6))) :=
    fun k => ⟨mk k, hmk_comm k⟩
  have hfwd_inj : Function.Injective fwd := fun _ _ h => hmk_inj (congrArg Subtype.val h)
  have hle : Nat.card (Subgroup.centralizer ({(a6 : Perm (Fin 6))} : Set (Perm (Fin 6)))) ≤
      Nat.card (Bool × Bool × Bool × Bool) := Nat.card_le_card_of_injective invFn hinv_inj
  have hge : Nat.card (Bool × Bool × Bool × Bool) ≤
      Nat.card (Subgroup.centralizer ({(a6 : Perm (Fin 6))} : Set (Perm (Fin 6)))) :=
    Nat.card_le_card_of_injective fwd hfwd_inj
  have h16 : Nat.card (Bool × Bool × Bool × Bool) = 16 := by simp
  omega

/-- Exact size of the double-transposition class in `A₆`: `|C_{2,2}| = 45`. -/
theorem card_doubleTransposition_a6 :
    Nat.card {σ : A6 // IsDoubleTransposition (σ : Perm (Fin 6))} = 45 := by
  classical
  let H : Subgroup (Perm (Fin 6)) := Subgroup.centralizer {(a6 : Perm (Fin 6))}
  let φ : Perm (Fin 6) ⧸ H → {σ : A6 // IsDoubleTransposition (σ : Perm (Fin 6))} :=
    Quotient.lift
      (fun u =>
        have hc : IsDoubleTransposition (u * (a6 : Perm (Fin 6)) * u⁻¹) := by
          rw [IsDoubleTransposition, cycleType_conj]; exact isDoubleTransposition_a6
        ⟨⟨u * (a6 : Perm (Fin 6)) * u⁻¹, hc.mem_alternatingGroup⟩, hc⟩)
      (fun u v huv => by
        have hmem : u⁻¹ * v ∈ H := (QuotientGroup.leftRel_apply).mp huv
        rw [Subgroup.mem_centralizer_iff] at hmem
        have hca : (a6 : Perm (Fin 6)) * (u⁻¹ * v) = (u⁻¹ * v) * (a6 : Perm (Fin 6)) := hmem _ rfl
        apply Subtype.ext; apply Subtype.ext
        change u * (a6 : Perm (Fin 6)) * u⁻¹ = v * (a6 : Perm (Fin 6)) * v⁻¹
        have h1 : u * ((a6 : Perm (Fin 6)) * (u⁻¹ * v)) * v⁻¹ =
            u * ((u⁻¹ * v) * (a6 : Perm (Fin 6))) * v⁻¹ := by rw [hca]
        simpa [mul_assoc] using h1)
  have hbij : Function.Bijective φ := by
    constructor
    · intro q1 q2 hq
      refine Quotient.inductionOn₂ q1 q2 (fun u v h => ?_) hq
      apply QuotientGroup.eq.mpr
      rw [Subgroup.mem_centralizer_iff]
      rintro _ rfl
      have hval : u * (a6 : Perm (Fin 6)) * u⁻¹ = v * (a6 : Perm (Fin 6)) * v⁻¹ :=
        congrArg (fun x => (x.val : Perm (Fin 6))) h
      calc (a6 : Perm (Fin 6)) * (u⁻¹ * v)
          = u⁻¹ * (u * (a6 : Perm (Fin 6)) * u⁻¹) * v := by group
        _ = u⁻¹ * (v * (a6 : Perm (Fin 6)) * v⁻¹) * v := by rw [hval]
        _ = (u⁻¹ * v) * (a6 : Perm (Fin 6)) := by group
    · rintro ⟨σ, hσ⟩
      obtain ⟨c, hc⟩ := exists_conj_a6_eq hσ
      refine ⟨QuotientGroup.mk (c : Perm (Fin 6)), Subtype.ext (Subtype.ext ?_)⟩
      exact congrArg Subtype.val hc
  rw [← Nat.card_eq_of_bijective φ hbij]
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup H
  have hcardS6 : Nat.card (Perm (Fin 6)) = 720 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  rw [hcardS6, card_centralizer_a6_s6] at hlag
  omega

/-- Concrete `D₈ ≤ A₆` instance generated by `g₀ = (2 3)(4 5)` and `h₀ = (0 2)(1 3)`. -/
def a6Dihedral : DihedralEightData A6 where
  g₀ := g0
  h₀ := h0
  g₀_mul_self := by decide
  h₀_mul_self := by decide
  gh_pow_four := by decide
  gh_sq_ne_one := by decide

/-- The central involution of `a6Dihedral` is `a₆ = (0 1)(2 3)`. -/
theorem a6Dihedral_center : a6Dihedral.center = a6 := by decide

/-! ### Section 3: Zero-overhead `MonoidProgram` operators and unified channel constructors -/

/-- Left-multiply the first instruction of a `MonoidProgram` by `g` without requiring
`[Inhabited ι]`. On non-empty programs this matches `MonoidProgram.mulLeft` and preserves exact
length. -/
def mulLeftNonempty {ι α M : Type*} [Monoid M] (g : M) (P : MonoidProgram ι α M) :
    MonoidProgram ι α M :=
  match P.toList with
  | [] => 1
  | I :: l => FreeMonoid.ofList (I.map (g * ·) :: l)

/-- `mulLeftNonempty` preserves the exact instruction count of every program. -/
@[simp] theorem length_mulLeftNonempty {ι α M : Type*} [Monoid M] (g : M)
    (P : MonoidProgram ι α M) : (mulLeftNonempty g P).toList.length = P.toList.length := by
  unfold mulLeftNonempty
  cases h : P.toList with
  | nil => rfl
  | cons I l => simp

/-- `mulLeftNonempty` preserves non-emptiness. -/
theorem toList_mulLeftNonempty_ne_nil {ι α M : Type*} [Monoid M] (g : M)
    {P : MonoidProgram ι α M} (hP : P.toList ≠ []) : (mulLeftNonempty g P).toList ≠ [] := by
  intro h
  have := length_mulLeftNonempty g P
  rw [h, List.length_nil] at this
  exact hP (List.eq_nil_of_length_eq_zero this.symm)

/-- On every non-empty program, `mulLeftNonempty g P` evaluates to `g * P.eval x`. -/
theorem eval_mulLeftNonempty {ι α M : Type*} [Monoid M] (g : M)
    {P : MonoidProgram ι α M} (hP : P.toList ≠ []) (x : ι → α) :
    (mulLeftNonempty g P).eval x = g * P.eval x := by
  unfold mulLeftNonempty
  cases h : P.toList with
  | nil => exact absurd h hP
  | cons I l => simp [MonoidProgram.eval_eq_prod, h, mul_assoc]

/-- On every non-empty program over an inhabited position type, `mulLeftNonempty` equals canonical
`MonoidProgram.mulLeft`. -/
theorem mulLeftNonempty_eq_mulLeft {ι α M : Type*} [Monoid M] [Inhabited ι] (g : M)
    {P : MonoidProgram ι α M} (hP : P.toList ≠ []) :
    mulLeftNonempty g P = MonoidProgram.mulLeft g P := by
  unfold mulLeftNonempty MonoidProgram.mulLeft
  cases h : P.toList with
  | nil => exact absurd h hP
  | cons I l => rfl

/-- Conjugate every instruction of a group program by `c`. -/
def conjProg {ι α G : Type*} [Group G] (c : G) (P : MonoidProgram ι α G) :
    MonoidProgram ι α G :=
  P.map (MulAut.conj c).toMonoidHom

/-- Conjugation preserves program length. -/
@[simp] theorem length_conjProg {ι α G : Type*} [Group G] (c : G) (P : MonoidProgram ι α G) :
    (conjProg c P).toList.length = P.toList.length :=
  MonoidProgram.length_map _ P

/-- Conjugation evaluates to `c * P.eval x * c⁻¹`. -/
@[simp] theorem eval_conjProg {ι α G : Type*} [Group G] (c : G) (P : MonoidProgram ι α G)
    (x : ι → α) : (conjProg c P).eval x = c * P.eval x * c⁻¹ :=
  MonoidProgram.eval_map (MulAut.conj c).toMonoidHom P x

/-- Conjugation preserves non-emptiness. -/
theorem toList_conjProg_ne_nil {ι α G : Type*} [Group G] (c : G)
    {P : MonoidProgram ι α G} (hP : P.toList ≠ []) : (conjProg c P).toList ≠ [] := by
  intro h
  have := length_conjProg c P
  rw [h, List.length_nil] at this
  exact hP (List.eq_nil_of_length_eq_zero this.symm)

/-- Zero-overhead negation of a non-empty `a₆`-computing program (since `a₆² = 1`). -/
def negateA6 {ι : Type*} (P : MonoidProgram ι Bool A6) : MonoidProgram ι Bool A6 :=
  mulLeftNonempty a6 P

/-- `negateA6` preserves exact length. -/
@[simp] theorem length_negateA6 {ι : Type*} (P : MonoidProgram ι Bool A6) :
    (negateA6 P).toList.length = P.toList.length :=
  length_mulLeftNonempty a6 P

/-- `negateA6` preserves non-emptiness. -/
theorem toList_negateA6_ne_nil {ι : Type*} {P : MonoidProgram ι Bool A6} (hP : P.toList ≠ []) :
    (negateA6 P).toList ≠ [] :=
  toList_mulLeftNonempty_ne_nil a6 hP

/-- `negateA6` negates any non-empty `a₆`-computing program. -/
theorem computes_negateA6 {ι : Type*} {P : MonoidProgram ι Bool A6} {f : (ι → Bool) → Bool}
    (hPne : P.toList ≠ []) (hP : P.Computes a6 f) :
    (negateA6 P).Computes a6 (fun x => !f x) := fun x => by
  rw [negateA6, eval_mulLeftNonempty a6 hPne, hP x]
  cases hf : f x <;> simp [hf, a6_mul_self]

/-- A program *channel-computes* `f` into `(S₀, S₁)` if it evaluates inside `S₁` when `f x = true`
and inside `S₀` when `f x = false`. -/
def ChannelComputes {ι G : Type*} [Group G] (P : MonoidProgram ι Bool G)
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
  cSw := conjToG0
  cE1 := conjToC1
  cE2 := conjToC2
  cSw_spec := conjToG0_spec
  cE1_spec := conjToC1_spec
  cE2_spec := conjToC2_spec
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
  cSw := conjToH0
  cE1 := conjToD1
  cE2 := conjToD2
  cSw_spec := conjToH0_spec
  cE1_spec := conjToD1_spec
  cE2_spec := conjToD2_spec
  one_mem_zero := Or.inl (Or.inl rfl)
  a6_mem_zero := Or.inl (Or.inr a6Dihedral_center.symm)
  sw_mem_one := Or.inl rfl
  conj_e1_mem_one := Or.inl (by decide)
  conj_e2_mem_one := Or.inr (Or.inl (by rw [a6Dihedral_center]; decide))
  conj_e1e2_mem_one := Or.inr (Or.inl (by rw [a6Dihedral_center]; decide))
  sw_zero_to_one hy := a6Dihedral.mul_left_h₀_mem_rightOne hy
  sw_one_to_zero hy := a6Dihedral.mul_left_h₀_mem_rightZero hy

namespace ChannelSpec

variable {ι : Type*} (ch : ChannelSpec)

/-- Flip a non-empty channel program between `zeroSet` and `oneSet` by left-multiplying by `sw`. -/
def chanNot (P : MonoidProgram ι Bool A6) : MonoidProgram ι Bool A6 :=
  mulLeftNonempty ch.sw P

@[simp] theorem length_chanNot (P : MonoidProgram ι Bool A6) :
    (ch.chanNot P).toList.length = P.toList.length :=
  length_mulLeftNonempty ch.sw P

theorem toList_chanNot_ne_nil {P : MonoidProgram ι Bool A6} (hP : P.toList ≠ []) :
    (ch.chanNot P).toList ≠ [] :=
  toList_mulLeftNonempty_ne_nil ch.sw hP

theorem channelComputes_chanNot {P : MonoidProgram ι Bool A6} {f : (ι → Bool) → Bool}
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
  conjProg ch.cSw Px

@[simp] theorem length_chanVar (Px : MonoidProgram ι Bool A6) :
    (ch.chanVar Px).toList.length = Px.toList.length :=
  length_conjProg ch.cSw Px

theorem toList_chanVar_ne_nil {Px : MonoidProgram ι Bool A6} (hPx : Px.toList ≠ []) :
    (ch.chanVar Px).toList ≠ [] :=
  toList_conjProg_ne_nil ch.cSw hPx

theorem channelComputes_chanVar {Px : MonoidProgram ι Bool A6} {fx : (ι → Bool) → Bool}
    (_hPxne : Px.toList ≠ []) (hPx : Px.Computes a6 fx) :
    ChannelComputes (ch.chanVar Px) ch.zeroSet ch.oneSet fx := fun x => by
  rw [chanVar, eval_conjProg, hPx x]
  cases fx x <;> simp only [↓reduceIte, Bool.false_eq_true]
  · simp only [mul_one, mul_inv_cancel]; exact ch.one_mem_zero
  · rw [ch.cSw_spec]; exact ch.sw_mem_one

/-- Constructor 2 (`chan_and2`): `e₁^y * a₆^x * e₁^{-y}` (length `|P_x| + 2 * |P_y|`). -/
def chanAnd2 (Px Py : MonoidProgram ι Bool A6) : MonoidProgram ι Bool A6 :=
  let Qy := conjProg ch.cE1 Py
  Qy * Px * Qy.inv

@[simp] theorem length_chanAnd2 (Px Py : MonoidProgram ι Bool A6) :
    (ch.chanAnd2 Px Py).toList.length = Px.toList.length + 2 * Py.toList.length := by
  simp only [chanAnd2, FreeMonoid.toList_mul, List.length_append, MonoidProgram.length_inv,
    length_conjProg]
  omega

theorem toList_chanAnd2_ne_nil {Px Py : MonoidProgram ι Bool A6} (hPx : Px.toList ≠ []) :
    (ch.chanAnd2 Px Py).toList ≠ [] := by
  intro h
  have hlen := ch.length_chanAnd2 Px Py
  rw [h, List.length_nil] at hlen
  exact hPx (List.eq_nil_of_length_eq_zero (by omega))

theorem channelComputes_chanAnd2 {Px Py : MonoidProgram ι Bool A6}
    {fx fy : (ι → Bool) → Bool} (_hPxne : Px.toList ≠ []) (_hPyne : Py.toList ≠ [])
    (hPx : Px.Computes a6 fx) (hPy : Py.Computes a6 fy) :
    ChannelComputes (ch.chanAnd2 Px Py) ch.zeroSet ch.oneSet (fun x => fx x && fy x) := fun x => by
  simp only [chanAnd2, MonoidProgram.eval_mul, MonoidProgram.eval_inv, eval_conjProg, hPx x, hPy x]
  cases hfx : fx x <;> cases hfy : fy x <;>
    simp only [Bool.and_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true]
  · simp only [mul_one, mul_inv_cancel, inv_one]; exact ch.one_mem_zero
  · rw [ch.cE1_spec, mul_one, mul_inv_cancel]; exact ch.one_mem_zero
  · simp only [mul_one, mul_inv_cancel, one_mul, inv_one]; exact ch.a6_mem_zero
  · rw [ch.cE1_spec]; exact ch.conj_e1_mem_one

/-- Constructor 3 (`chan_or2`): `sw * chan_and2(¬P_x, ¬P_y)` (length `|P_x| + 2 * |P_y|`). -/
def chanOr2 (Px Py : MonoidProgram ι Bool A6) : MonoidProgram ι Bool A6 :=
  ch.chanNot (ch.chanAnd2 (negateA6 Px) (negateA6 Py))

@[simp] theorem length_chanOr2 (Px Py : MonoidProgram ι Bool A6) :
    (ch.chanOr2 Px Py).toList.length = Px.toList.length + 2 * Py.toList.length := by
  simp only [chanOr2, length_chanNot, length_chanAnd2, length_negateA6]

theorem toList_chanOr2_ne_nil {Px Py : MonoidProgram ι Bool A6} (hPx : Px.toList ≠ []) :
    (ch.chanOr2 Px Py).toList ≠ [] :=
  ch.toList_chanNot_ne_nil (ch.toList_chanAnd2_ne_nil (toList_negateA6_ne_nil hPx))

theorem channelComputes_chanOr2 {Px Py : MonoidProgram ι Bool A6}
    {fx fy : (ι → Bool) → Bool} (hPxne : Px.toList ≠ []) (hPyne : Py.toList ≠ [])
    (hPx : Px.Computes a6 fx) (hPy : Py.Computes a6 fy) :
    ChannelComputes (ch.chanOr2 Px Py) ch.zeroSet ch.oneSet (fun x => fx x || fy x) := by
  have h1 := ch.channelComputes_chanAnd2 (toList_negateA6_ne_nil hPxne)
    (toList_negateA6_ne_nil hPyne) (computes_negateA6 hPxne hPx) (computes_negateA6 hPyne hPy)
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
  let Q1 := conjProg ch.cE1 Py1
  let Q2 := conjProg ch.cE2 Py2
  Q1 * Q2 * Px * Q2.inv * Q1.inv

@[simp] theorem length_chanAndOr2 (Px Py1 Py2 : MonoidProgram ι Bool A6) :
    (ch.chanAndOr2 Px Py1 Py2).toList.length =
      Px.toList.length + 2 * Py1.toList.length + 2 * Py2.toList.length := by
  simp only [chanAndOr2, FreeMonoid.toList_mul, List.length_append, MonoidProgram.length_inv,
    length_conjProg]
  omega

theorem toList_chanAndOr2_ne_nil {Px Py1 Py2 : MonoidProgram ι Bool A6} (hPx : Px.toList ≠ []) :
    (ch.chanAndOr2 Px Py1 Py2).toList ≠ [] := by
  intro h
  have hlen := ch.length_chanAndOr2 Px Py1 Py2
  rw [h, List.length_nil] at hlen
  exact hPx (List.eq_nil_of_length_eq_zero (by omega))

theorem channelComputes_chanAndOr2 {Px Py1 Py2 : MonoidProgram ι Bool A6}
    {fx f1 f2 : (ι → Bool) → Bool}
    (_hPxne : Px.toList ≠ []) (_hP1ne : Py1.toList ≠ []) (_hP2ne : Py2.toList ≠ [])
    (hPx : Px.Computes a6 fx) (hP1 : Py1.Computes a6 f1) (hP2 : Py2.Computes a6 f2) :
    ChannelComputes (ch.chanAndOr2 Px Py1 Py2) ch.zeroSet ch.oneSet
      (fun x => fx x && (f1 x || f2 x)) := fun x => by
  simp only [chanAndOr2, MonoidProgram.eval_mul, MonoidProgram.eval_inv, eval_conjProg,
    hPx x, hP1 x, hP2 x]
  cases hfx : fx x <;> cases hf1 : f1 x <;> cases hf2 : f2 x <;>
    simp only [Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or, ↓reduceIte,
      Bool.false_eq_true]
  · simp only [mul_one, mul_inv_cancel, inv_one]; exact ch.one_mem_zero
  · rw [ch.cE2_spec]; simp only [mul_one, one_mul, mul_inv_cancel, inv_one]; exact ch.one_mem_zero
  · rw [ch.cE1_spec]; simp only [mul_one, mul_inv_cancel, inv_one]; exact ch.one_mem_zero
  · rw [ch.cE1_spec, ch.cE2_spec]
    have : ch.e1 * ch.e2 * 1 * ch.e2⁻¹ * ch.e1⁻¹ = 1 := by group
    rw [this]; exact ch.one_mem_zero
  · simp only [mul_one, one_mul, mul_inv_cancel, inv_one]; exact ch.a6_mem_zero
  · rw [ch.cE2_spec]
    have : ch.cE1 * 1 * ch.cE1⁻¹ * ch.e2 * a6 * ch.e2⁻¹ * (ch.cE1 * 1 * ch.cE1⁻¹)⁻¹ =
        ch.e2 * a6 * ch.e2⁻¹ := by group
    rw [this]; exact ch.conj_e2_mem_one
  · rw [ch.cE1_spec]
    have : ch.e1 * (ch.cE2 * 1 * ch.cE2⁻¹) * a6 * (ch.cE2 * 1 * ch.cE2⁻¹)⁻¹ * ch.e1⁻¹ =
        ch.e1 * a6 * ch.e1⁻¹ := by group
    rw [this]; exact ch.conj_e1_mem_one
  · rw [ch.cE1_spec, ch.cE2_spec]
    have : ch.e1 * ch.e2 * a6 * ch.e2⁻¹ * ch.e1⁻¹ = (ch.e1 * ch.e2) * a6 * (ch.e1 * ch.e2)⁻¹ := by
      group
    rw [this]; exact ch.conj_e1e2_mem_one

/-- Constructor 5 (`chan_or_and2`): `sw * chan_and_or2(¬P_x, ¬P_{y₁}, ¬P_{y₂})`
(length `|P_x| + 2 * |P_{y₁}| + 2 * |P_{y₂}|`). -/
def chanOrAnd2 (Px Py1 Py2 : MonoidProgram ι Bool A6) : MonoidProgram ι Bool A6 :=
  ch.chanNot (ch.chanAndOr2 (negateA6 Px) (negateA6 Py1) (negateA6 Py2))

@[simp] theorem length_chanOrAnd2 (Px Py1 Py2 : MonoidProgram ι Bool A6) :
    (ch.chanOrAnd2 Px Py1 Py2).toList.length =
      Px.toList.length + 2 * Py1.toList.length + 2 * Py2.toList.length := by
  simp only [chanOrAnd2, length_chanNot, length_chanAndOr2, length_negateA6]

theorem toList_chanOrAnd2_ne_nil {Px Py1 Py2 : MonoidProgram ι Bool A6} (hPx : Px.toList ≠ []) :
    (ch.chanOrAnd2 Px Py1 Py2).toList ≠ [] :=
  ch.toList_chanNot_ne_nil (ch.toList_chanAndOr2_ne_nil (toList_negateA6_ne_nil hPx))

theorem channelComputes_chanOrAnd2 {Px Py1 Py2 : MonoidProgram ι Bool A6}
    {fx f1 f2 : (ι → Bool) → Bool}
    (hPxne : Px.toList ≠ []) (hP1ne : Py1.toList ≠ []) (hP2ne : Py2.toList ≠ [])
    (hPx : Px.Computes a6 fx) (hP1 : Py1.Computes a6 f1) (hP2 : Py2.Computes a6 f2) :
    ChannelComputes (ch.chanOrAnd2 Px Py1 Py2) ch.zeroSet ch.oneSet
      (fun x => fx x || (f1 x && f2 x)) := by
  have h1 := ch.channelComputes_chanAndOr2
    (toList_negateA6_ne_nil hPxne) (toList_negateA6_ne_nil hP1ne) (toList_negateA6_ne_nil hP2ne)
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

theorem toList_combineChannels_ne_nil {ι : Type*} {uL uR : MonoidProgram ι Bool A6}
    (hL : uL.toList ≠ []) : (combineChannels uL uR).toList ≠ [] := by
  intro h
  have hlen := length_combineChannels uL uR
  rw [h, List.length_nil] at hlen
  exact hL (List.eq_nil_of_length_eq_zero (by omega))

/-- **Theorem W2(2) (Two-sided channel combination):** combining any Left-channel program for `fL`
with any Right-channel program for `fR` produces a program that `a₆`-computes `fL && fR`. -/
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
    (h0ne : P0.toList ≠ []) (h1ne : P1.toList ≠ [])
    (h2ne : P2.toList ≠ []) (h3ne : P3.toList ≠ [])
    (h0 : P0.Computes a6 f0) (h1 : P1.Computes a6 f1)
    (h2 : P2.Computes a6 f2) (h3 : P3.Computes a6 f3) :
    (gadgetAnd4 P0 P1 P2 P3).Computes a6 (fun x => (f0 x && f1 x) && (f2 x && f3 x)) :=
  computes_combineChannels
    (leftChannel.channelComputes_chanAnd2 h0ne h1ne h0 h1)
    (rightChannel.channelComputes_chanAnd2 h2ne h3ne h2 h3)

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
    (hx0ne : Px0.toList ≠ []) (hy1ne : Py1.toList ≠ []) (hy2ne : Py2.toList ≠ [])
    (hx1ne : Px1.toList ≠ []) (hz1ne : Pz1.toList ≠ []) (hz2ne : Pz2.toList ≠ [])
    (hx0 : Px0.Computes a6 fx0) (hy1 : Py1.Computes a6 fy1) (hy2 : Py2.Computes a6 fy2)
    (hx1 : Px1.Computes a6 fx1) (hz1 : Pz1.Computes a6 fz1) (hz2 : Pz2.Computes a6 fz2) :
    (gadgetAnd2Or2Or2 Px0 Py1 Py2 Px1 Pz1 Pz2).Computes a6
      (fun x => (fx0 x && (fy1 x || fy2 x)) && (fx1 x && (fz1 x || fz2 x))) :=
  computes_combineChannels
    (leftChannel.channelComputes_chanAndOr2 hx0ne hy1ne hy2ne hx0 hy1 hy2)
    (rightChannel.channelComputes_chanAndOr2 hx1ne hz1ne hz2ne hx1 hz1 hz2)

/-- Single-instruction positive literal program for `i` returning `a₆` when `x i = true`. -/
def litPosProg {ι : Type*} (i : ι) : MonoidProgram ι Bool A6 :=
  FreeMonoid.of (Instruction.cond i a6 1)

/-- Single-instruction negative literal program for `i` returning `a₆` when `x i = false`. -/
def litNegProg {ι : Type*} (i : ι) : MonoidProgram ι Bool A6 :=
  FreeMonoid.of (Instruction.cond i 1 a6)

@[simp] theorem length_litPosProg {ι : Type*} (i : ι) : (litPosProg i).toList.length = 1 := rfl
@[simp] theorem length_litNegProg {ι : Type*} (i : ι) : (litNegProg i).toList.length = 1 := rfl

theorem toList_litPosProg_ne_nil {ι : Type*} (i : ι) : (litPosProg i).toList ≠ [] := by
  simp [litPosProg]

theorem toList_litNegProg_ne_nil {ι : Type*} (i : ι) : (litNegProg i).toList ≠ [] := by
  simp [litNegProg]

theorem computes_litPosProg {ι : Type*} (i : ι) :
    (litPosProg i).Computes a6 (fun x => x i) := fun x => by
  cases hx : x i <;> simp [litPosProg, hx]

theorem computes_litNegProg {ι : Type*} (i : ι) :
    (litNegProg i).Computes a6 (fun x => !x i) := fun x => by
  cases hx : x i <;> simp [litNegProg, hx]

/-- Unit-length `AND₄` program of length `12` in `A₆`, where every non-identity branch letter
lies in the single double-transposition class `C_{2,2}`. -/
def a6And4UnitProg : MonoidProgram (Fin 4) Bool A6 :=
  gadgetAnd4 (litPosProg 0) (litPosProg 1) (litPosProg 2) (litPosProg 3)

theorem length_a6And4UnitProg : a6And4UnitProg.toList.length = 12 := by
  simp [a6And4UnitProg, length_gadgetAnd4]

theorem computes_a6And4UnitProg :
    a6And4UnitProg.Computes a6 (fun x => decide (∀ i : Fin 4, x i = true)) := by
  have h := computes_gadgetAnd4
    (toList_litPosProg_ne_nil (0 : Fin 4)) (toList_litPosProg_ne_nil (1 : Fin 4))
    (toList_litPosProg_ne_nil (2 : Fin 4)) (toList_litPosProg_ne_nil (3 : Fin 4))
    (computes_litPosProg 0) (computes_litPosProg 1)
    (computes_litPosProg 2) (computes_litPosProg 3)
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
  obtain ⟨ha, _, _, hc, _, hd, _⟩ := isDoubleTransposition_generators
  intro I hI b
  simp only [a6And4UnitProg, gadgetAnd4, combineChannels, ChannelSpec.chanAnd2,
    leftChannel, rightChannel, conjProg, litPosProg, MonoidProgram.toList_inv,
    MonoidProgram.map, FreeMonoid.toList_mul, FreeMonoid.toList_map, FreeMonoid.toList_of,
    List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.mem_cons,
    List.not_mem_nil, or_false] at hI
  rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases b <;>
    simp only [Instruction.map_select, Instruction.cond_select, Function.comp_apply,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Bool.cond_true, Bool.cond_false, mul_one,
      mul_inv_cancel, inv_one, conjToC1_spec, conjToD1_spec, hc1_inv, hd1_inv, ha6_inv]
  all_goals first | exact Or.inl (by simp) | exact Or.inr ha |
    exact Or.inr hc | exact Or.inr hd

/-- Unit-length `G_{and2,or2,or2}` program of exact length `20` in `A₆`. -/
def a6And2Or2Or2UnitProg : MonoidProgram (Fin 6) Bool A6 :=
  gadgetAnd2Or2Or2 (litPosProg 0) (litPosProg 1) (litPosProg 2)
    (litPosProg 3) (litPosProg 4) (litPosProg 5)

theorem length_a6And2Or2Or2UnitProg : a6And2Or2Or2UnitProg.toList.length = 20 := by
  simp [a6And2Or2Or2UnitProg, length_gadgetAnd2Or2Or2]

/-! ### Section 4: Theorem W3a — zero-table alternating NNF compilation (`3043 / 1000`) -/

/-- Exact lower cubic witness for `r₆ ^ 3 = 4 * r₆ + 16`: `3042 / 1000 < r₆`. -/
theorem r6_cubic_lower_bracket :
    3042 ^ 3 < 4 * 3042 * 1000 ^ 2 + 16 * 1000 ^ 3 := by decide

/-- Exact upper cubic witness for `r₆ ^ 3 = 4 * r₆ + 16`: `r₆ < 3043 / 1000`. -/
theorem r6_cubic_upper_bracket :
    4 * 3043 * 1000 ^ 2 + 16 * 1000 ^ 3 < 3043 ^ 3 := by decide

/-- Pure-integer witness that `3043 / 1000 < 2 ^ (201 / 125)` (`201 / 125 = 1.608`). -/
theorem r6_upper_lt_two_pow_201_125 :
    3043 ^ 125 < 2 ^ 201 * 1000 ^ 125 := by decide

/-- Pure-integer witness that `3043 / 1000 > 2 ^ (321 / 200)` (`321 / 200 = 1.605`). -/
theorem r6_upper_gt_two_pow_321_200 :
    2 ^ 321 * 1000 ^ 200 < 3043 ^ 200 := by
  rw [show (321 : ℕ) = 160 + 161 by rfl, pow_add]
  decide

/-- Whether a De Morgan formula has `and` as its root gate. -/
def isAndRoot {n : ℕ} : Formula signature n → Prop
  | .gate .and _ => True
  | _ => False

/-- Whether a De Morgan formula has `or` as its root gate. -/
def isOrRoot {n : ℕ} : Formula signature n → Prop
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

/-- Child `Formula.size` is strictly smaller than the enclosing gate `Formula.size`. -/
theorem size_arg_lt_gate {n : ℕ} (op : signature.Op)
    (args : Fin (signature.Arity op) → Formula signature n) (j : Fin (signature.Arity op)) :
    (args j).size < (Formula.gate op args).size := by
  have hle : (args j).size ≤ ∑ i : Fin (signature.Arity op), (args i).size :=
    Finset.single_le_sum (f := fun i => (args i).size) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  change (args j).size < (∑ i : Fin (signature.Arity op), (args i).size) + 1
  omega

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
    let side (ch : ChannelSpec) (sub : Formula signature n)
        (hsub : sub.size < (@Formula.gate signature n Boolean.Op.and args).size) :
        MonoidProgram (Fin n) Bool A6 :=
      match hs : sub with
      | .input i => ch.chanVar (litPosProg i)
      | .gate Boolean.Op.not u =>
        match u 0 with
        | .input i => ch.chanVar (litNegProg i)
        | _ => 1
      | .gate Boolean.Op.or c =>
        have hc0 : (c 0).size < (@Formula.gate signature n Boolean.Op.and args).size :=
          (size_arg_lt_gate Boolean.Op.or c 0).trans (hs ▸ hsub)
        have hc1 : (c 1).size < (@Formula.gate signature n Boolean.Op.and args).size :=
          (size_arg_lt_gate Boolean.Op.or c 1).trans (hs ▸ hsub)
        match h1 : c 1 with
        | .gate Boolean.Op.and a =>
          have _ha0 : (a 0).size < (@Formula.gate signature n Boolean.Op.and args).size :=
            (size_arg_lt_gate Boolean.Op.and a 0).trans (h1 ▸ hc1)
          have _ha1 : (a 1).size < (@Formula.gate signature n Boolean.Op.and args).size :=
            (size_arg_lt_gate Boolean.Op.and a 1).trans (h1 ▸ hc1)
          ch.chanOrAnd2 (compileAltNNF (c 0)) (compileAltNNF (a 0)) (compileAltNNF (a 1))
        | _ =>
          match h0 : c 0 with
          | .gate Boolean.Op.and a =>
            have _ha0 : (a 0).size < (@Formula.gate signature n Boolean.Op.and args).size :=
              (size_arg_lt_gate Boolean.Op.and a 0).trans (h0 ▸ hc0)
            have _ha1 : (a 1).size < (@Formula.gate signature n Boolean.Op.and args).size :=
              (size_arg_lt_gate Boolean.Op.and a 1).trans (h0 ▸ hc0)
            ch.chanOrAnd2 (compileAltNNF (c 1)) (compileAltNNF (a 0)) (compileAltNNF (a 1))
          | _ => ch.chanOr2 (compileAltNNF (c 0)) (compileAltNNF (c 1))
      | _ => 1
    combineChannels
      (side leftChannel (args 0) (size_arg_lt_gate Boolean.Op.and args 0))
      (side rightChannel (args 1) (size_arg_lt_gate Boolean.Op.and args 1))
  | .gate Boolean.Op.or args =>
    let sideNeg (ch : ChannelSpec) (sub : Formula signature n)
        (hsub : sub.size < (@Formula.gate signature n Boolean.Op.or args).size) :
        MonoidProgram (Fin n) Bool A6 :=
      match hs : sub with
      | .input i => ch.chanVar (litNegProg i)
      | .gate Boolean.Op.not u =>
        match u 0 with
        | .input i => ch.chanVar (litPosProg i)
        | _ => 1
      | .gate Boolean.Op.and c =>
        have hc0 : (c 0).size < (@Formula.gate signature n Boolean.Op.or args).size :=
          (size_arg_lt_gate Boolean.Op.and c 0).trans (hs ▸ hsub)
        have hc1 : (c 1).size < (@Formula.gate signature n Boolean.Op.or args).size :=
          (size_arg_lt_gate Boolean.Op.and c 1).trans (hs ▸ hsub)
        match h1 : c 1 with
        | .gate Boolean.Op.or a =>
          have _ha0 : (a 0).size < (@Formula.gate signature n Boolean.Op.or args).size :=
            (size_arg_lt_gate Boolean.Op.or a 0).trans (h1 ▸ hc1)
          have _ha1 : (a 1).size < (@Formula.gate signature n Boolean.Op.or args).size :=
            (size_arg_lt_gate Boolean.Op.or a 1).trans (h1 ▸ hc1)
          ch.chanNot (ch.chanAndOr2
            (compileAltNNF (c 0)) (compileAltNNF (a 0)) (compileAltNNF (a 1)))
        | _ =>
          match h0 : c 0 with
          | .gate Boolean.Op.or a =>
            have _ha0 : (a 0).size < (@Formula.gate signature n Boolean.Op.or args).size :=
              (size_arg_lt_gate Boolean.Op.or a 0).trans (h0 ▸ hc0)
            have _ha1 : (a 1).size < (@Formula.gate signature n Boolean.Op.or args).size :=
              (size_arg_lt_gate Boolean.Op.or a 1).trans (h0 ▸ hc0)
            ch.chanNot (ch.chanAndOr2
              (compileAltNNF (c 1)) (compileAltNNF (a 0)) (compileAltNNF (a 1)))
          | _ => ch.chanNot (ch.chanAnd2 (compileAltNNF (c 0)) (compileAltNNF (c 1)))
      | _ => 1
    negateA6 (combineChannels
      (sideNeg leftChannel (args 0) (size_arg_lt_gate Boolean.Op.or args 0))
      (sideNeg rightChannel (args 1) (size_arg_lt_gate Boolean.Op.or args 1)))
termination_by F => F.size
decreasing_by all_goals first | exact hc0 | exact hc1 | exact _ha0 | exact _ha1

/-- Non-empty subprogram compilation of an `and`-child into channel `ch` (extracts exact
`side` semantics cleanly for unfolding proofs). -/
def compileAltOrChild {n : ℕ} (ch : ChannelSpec) (sub : Formula signature n) :
    MonoidProgram (Fin n) Bool A6 :=
  match sub with
  | .input i => ch.chanVar (litPosProg i)
  | .gate .not u =>
    match u 0 with
    | .input i => ch.chanVar (litNegProg i)
    | _ => 1
  | .gate .or c =>
    match c 1 with
    | .gate .and a =>
      ch.chanOrAnd2 (compileAltNNF (c 0)) (compileAltNNF (a 0)) (compileAltNNF (a 1))
    | _ =>
      match c 0 with
      | .gate .and a =>
        ch.chanOrAnd2 (compileAltNNF (c 1)) (compileAltNNF (a 0)) (compileAltNNF (a 1))
      | _ => ch.chanOr2 (compileAltNNF (c 0)) (compileAltNNF (c 1))
  | _ => 1

/-- Non-empty subprogram compilation of a negated `or`-child into channel `ch`. -/
def compileAltAndChildNeg {n : ℕ} (ch : ChannelSpec) (sub : Formula signature n) :
    MonoidProgram (Fin n) Bool A6 :=
  match sub with
  | .input i => ch.chanVar (litNegProg i)
  | .gate .not u =>
    match u 0 with
    | .input i => ch.chanVar (litPosProg i)
    | _ => 1
  | .gate .and c =>
    match c 1 with
    | .gate .or a =>
      ch.chanNot (ch.chanAndOr2
        (compileAltNNF (c 0)) (compileAltNNF (a 0)) (compileAltNNF (a 1)))
    | _ =>
      match c 0 with
      | .gate .or a =>
        ch.chanNot (ch.chanAndOr2
          (compileAltNNF (c 1)) (compileAltNNF (a 0)) (compileAltNNF (a 1)))
      | _ => ch.chanNot (ch.chanAnd2 (compileAltNNF (c 0)) (compileAltNNF (c 1)))
  | _ => 1

theorem compileAltNNF_input {n : ℕ} (i : Fin n) :
    compileAltNNF (.input i) = litPosProg i := by
  rw [compileAltNNF]

theorem compileAltNNF_not_input {n : ℕ} (i : Fin n) :
    compileAltNNF (Formula.input i).not = litNegProg i := by
  rw [Formula.not, compileAltNNF]
  rfl

theorem compileAltNNF_and {n : ℕ} (F G : Formula signature n) :
    compileAltNNF (F.and G) =
      combineChannels (compileAltOrChild leftChannel F) (compileAltOrChild rightChannel G) := by
  rw [Formula.and, compileAltNNF]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  on_goal 1 => revert F
  on_goal 2 => revert G
  all_goals
    intro H
    cases H with
    | input _ => rfl
    | gate op args =>
      cases op with
      | const _ | not | and => rfl
      | or =>
        simp only [compileAltOrChild]
        cases args 1 with
        | input _ => cases args 0 with | input _ => rfl | gate op0 _ => cases op0 <;> rfl
        | gate op1 _ =>
          cases op1 with
          | and => rfl
          | const _ | not | or =>
            cases args 0 with | input _ => rfl | gate op0 _ => cases op0 <;> rfl

theorem compileAltNNF_or {n : ℕ} (F G : Formula signature n) :
    compileAltNNF (F.or G) =
      negateA6 (combineChannels
        (compileAltAndChildNeg leftChannel F) (compileAltAndChildNeg rightChannel G)) := by
  rw [Formula.or, compileAltNNF]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 2
  on_goal 1 => revert F
  on_goal 2 => revert G
  all_goals
    intro H
    cases H with
    | input _ => rfl
    | gate op args =>
      cases op with
      | const _ | not | or => rfl
      | and =>
        simp only [compileAltAndChildNeg]
        cases args 1 with
        | input _ => cases args 0 with | input _ => rfl | gate op0 _ => cases op0 <;> rfl
        | gate op1 _ =>
          cases op1 with
          | or => rfl
          | const _ | not | and =>
            cases args 0 with | input _ => rfl | gate op0 _ => cases op0 <;> rfl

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

/-- Parametric soundness and pure-integer exponential length bound for `compileAltNNF`:
for any positive integers `rn, rd` with `3 * rd ≤ rn` and `4 * rn * rd ^ 2 + 16 * rd ^ 3 ≤ rn ^ 3`,
every constant-free alternating NNF formula `F` of binary-gate depth `d` compiles to a non-empty
`A₆`-program `a₆`-computing `F` with `rd ^ d * |P| ≤ 2 * rn ^ d`. -/
theorem compileAltNNF_spec_parametric {n rn rd : ℕ} (hrd : 0 < rd) (hr3 : 3 * rd ≤ rn)
    (hcubic : 4 * rn * rd ^ 2 + 16 * rd ^ 3 ≤ rn ^ 3) :
    ∀ (d : ℕ) (F : Formula signature n),
      IsConstFreeAltNNF F → F.depthWith binaryCost = d →
      (compileAltNNF F).toList ≠ [] ∧
      (compileAltNNF F).Computes a6 (F.eval interpretation) ∧
      rd ^ d * (compileAltNNF F).toList.length ≤ 2 * rn ^ d := by
  have hr_le : rd ≤ rn := by omega
  have hmulA : ∀ (k len : ℕ), rd ^ k * len ≤ 2 * rn ^ k →
      rd ^ (k + 1) * (2 * len) ≤ 4 * rd * rn ^ k :=
    fun k len hlen => by
      calc rd ^ (k + 1) * (2 * len)
          = 2 * rd * (rd ^ k * len) := by rw [pow_succ]; ring
        _ ≤ 2 * rd * (2 * rn ^ k) := Nat.mul_le_mul_left _ hlen
        _ = 4 * rd * rn ^ k := by ring
  have h3_bound : ∀ k : ℕ, rd ^ (k + 1) * 3 ≤ 2 * rn ^ (k + 1) := fun k => by
    calc rd ^ (k + 1) * 3
        = (3 * rd) * rd ^ k := by rw [pow_succ]; ring
      _ ≤ rn * rn ^ k := Nat.mul_le_mul hr3 (Nat.pow_le_pow_left hr_le k)
      _ = rn ^ (k + 1) := by rw [pow_succ]; ring
      _ ≤ 2 * rn ^ (k + 1) := Nat.le_mul_of_pos_left _ (by decide)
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
    have hbin3_len : ∀ {B A0 A1 : Formula signature n},
        IsConstFreeAltNNF B → IsConstFreeAltNNF A0 → IsConstFreeAltNNF A1 →
        B.depthWith binaryCost + 2 ≤ d →
        A0.depthWith binaryCost + 3 ≤ d → A1.depthWith binaryCost + 3 ≤ d →
        ∀ k, d = k + 3 →
          rd ^ (k + 1) * ((compileAltNNF B).toList.length +
            2 * (compileAltNNF A0).toList.length + 2 * (compileAltNNF A1).toList.length) ≤
            2 * rn ^ (k + 1) + 8 * rd * rn ^ k := by
      intro B A0 A1 hB hA0 hA1 hBd hA0d hA1d k hdk
      obtain ⟨_, _, hBlen⟩ := ih_le hB (by omega)
      obtain ⟨_, _, hA0len⟩ := ih_le hA0 (by omega)
      obtain ⟨_, _, hA1len⟩ := ih_le hA1 (by omega)
      rw [Nat.mul_add, Nat.mul_add]
      exact (Nat.add_le_add (Nat.add_le_add (hBlen (k + 1) (by omega))
        (hmulA k _ (hA0len k (by omega)))) (hmulA k _ (hA1len k (by omega)))).trans_eq (by ring)
    have hsideOr : ∀ (ch : ChannelSpec) (sub : Formula signature n),
        IsConstFreeAltNNF sub → ¬isAndRoot sub → sub.depthWith binaryCost + 1 ≤ d →
        (compileAltOrChild ch sub).toList ≠ [] ∧
        ChannelComputes (compileAltOrChild ch sub) ch.zeroSet ch.oneSet (sub.eval interpretation) ∧
        (d = 1 → (compileAltOrChild ch sub).toList.length = 1) ∧
        (d = 2 → (compileAltOrChild ch sub).toList.length ≤ 3) ∧
        (∀ k, d = k + 3 →
          rd ^ (k + 1) * (compileAltOrChild ch sub).toList.length ≤
            2 * rn ^ (k + 1) + 8 * rd * rn ^ k) := by
      intro ch sub hsub hnotAnd hdep
      cases hsub with
      | input i =>
        refine ⟨ch.toList_chanVar_ne_nil (toList_litPosProg_ne_nil i),
          ch.channelComputes_chanVar (toList_litPosProg_ne_nil i) (computes_litPosProg i),
          fun _ => rfl, fun _ => by simp [compileAltOrChild], fun k _ => ?_⟩
        simp only [compileAltOrChild, ChannelSpec.length_chanVar, length_litPosProg, mul_one]
        have hpow : rd ^ (k + 1) ≤ rn ^ (k + 1) := Nat.pow_le_pow_left hr_le (k + 1)
        omega
      | not_input i =>
        have hdef : compileAltOrChild ch (Formula.input i).not = ch.chanVar (litNegProg i) := rfl
        rw [hdef]
        refine ⟨ch.toList_chanVar_ne_nil (toList_litNegProg_ne_nil i),
          ch.channelComputes_chanVar (toList_litNegProg_ne_nil i) (computes_litNegProg i),
          fun _ => rfl, fun _ => by simp, fun k _ => ?_⟩
        simp only [ChannelSpec.length_chanVar, length_litNegProg, mul_one]
        have hpow : rd ^ (k + 1) ≤ rn ^ (k + 1) := Nat.pow_le_pow_left hr_le (k + 1)
        omega
      | and _ _ _ _ => exact absurd trivial hnotAnd
      | @or C0 C1 hC0 hC1 hC0no hC1no =>
        have hdep_or : max (C0.depthWith binaryCost) (C1.depthWith binaryCost) + 1 + 1 ≤ d := by
          simpa only [Formula.depthWith_or, binaryCost_or] using hdep
        obtain ⟨hC0ne, hC0comp, _⟩ := ih_le hC0 (by omega)
        obtain ⟨hC1ne, hC1comp, _⟩ := ih_le hC1 (by omega)
        have hlitOr : ∀ (h0len : (compileAltNNF C0).toList.length = 1)
            (h1len : (compileAltNNF C1).toList.length = 1)
            (hdef : compileAltOrChild ch (C0.or C1) =
              ch.chanOr2 (compileAltNNF C0) (compileAltNNF C1)),
            (compileAltOrChild ch (C0.or C1)).toList ≠ [] ∧
            ChannelComputes (compileAltOrChild ch (C0.or C1)) ch.zeroSet ch.oneSet
              ((C0.or C1).eval interpretation) ∧
            (d = 1 → (compileAltOrChild ch (C0.or C1)).toList.length = 1) ∧
            (d = 2 → (compileAltOrChild ch (C0.or C1)).toList.length ≤ 3) ∧
            (∀ k, d = k + 3 → rd ^ (k + 1) * (compileAltOrChild ch (C0.or C1)).toList.length ≤
              2 * rn ^ (k + 1) + 8 * rd * rn ^ k) := by
          intro h0len h1len hdef
          rw [hdef]
          refine ⟨ch.toList_chanOr2_ne_nil hC0ne,
            ch.channelComputes_chanOr2 hC0ne hC1ne hC0comp hC1comp, fun _ => by omega,
            fun _ => by simp only [ChannelSpec.length_chanOr2, h0len, h1len]; omega,
            fun k _ => by
              simp only [ChannelSpec.length_chanOr2, h0len, h1len]
              have := h3_bound k; omega⟩
        have hswapOr : ∀ {A0 A1 : Formula signature n} (hA0 : IsConstFreeAltNNF A0)
            (hA1 : IsConstFreeAltNNF A1), C0 = A0.and A1 →
            compileAltOrChild ch ((A0.and A1).or C1) =
              ch.chanOrAnd2 (compileAltNNF C1) (compileAltNNF A0) (compileAltNNF A1) →
            (compileAltOrChild ch (C0.or C1)).toList ≠ [] ∧
            ChannelComputes (compileAltOrChild ch (C0.or C1)) ch.zeroSet ch.oneSet
              ((C0.or C1).eval interpretation) ∧
            (d = 1 → (compileAltOrChild ch (C0.or C1)).toList.length = 1) ∧
            (d = 2 → (compileAltOrChild ch (C0.or C1)).toList.length ≤ 3) ∧
            (∀ k, d = k + 3 → rd ^ (k + 1) * (compileAltOrChild ch (C0.or C1)).toList.length ≤
              2 * rn ^ (k + 1) + 8 * rd * rn ^ k) := by
          intro A0 A1 hA0 hA1 hC0eq hdef
          subst hC0eq
          have hA0d : A0.depthWith binaryCost + 3 ≤ d := by
            simp only [Formula.depthWith_and, binaryCost_and] at hdep_or; omega
          have hA1d : A1.depthWith binaryCost + 3 ≤ d := by
            simp only [Formula.depthWith_and, binaryCost_and] at hdep_or; omega
          obtain ⟨hA0ne, hA0comp, _⟩ := ih_le hA0 (by omega)
          obtain ⟨hA1ne, hA1comp, _⟩ := ih_le hA1 (by omega)
          rw [hdef]
          refine ⟨ch.toList_chanOrAnd2_ne_nil hC1ne, fun x => ?_, fun _ => by omega,
            fun _ => by omega, fun k hdk => ?_⟩
          · have hx := ch.channelComputes_chanOrAnd2 hC1ne hA0ne hA1ne hC1comp hA0comp hA1comp x
            exact (if_congr (by simp [Bool.or_comm]) rfl rfl).mp hx
          · rw [ChannelSpec.length_chanOrAnd2]
            exact hbin3_len hC1 hA0 hA1 (by omega) hA0d hA1d k hdk
        cases hC1 with
        | @and A0 A1 hA0 hA1 _ _ =>
          have hA0d : A0.depthWith binaryCost + 3 ≤ d := by
            simp only [Formula.depthWith_and, binaryCost_and] at hdep_or; omega
          have hA1d : A1.depthWith binaryCost + 3 ≤ d := by
            simp only [Formula.depthWith_and, binaryCost_and] at hdep_or; omega
          obtain ⟨hA0ne, hA0comp, _⟩ := ih_le hA0 (by omega)
          obtain ⟨hA1ne, hA1comp, _⟩ := ih_le hA1 (by omega)
          have hdef : compileAltOrChild ch (C0.or (A0.and A1)) =
              ch.chanOrAnd2 (compileAltNNF C0) (compileAltNNF A0) (compileAltNNF A1) := rfl
          rw [hdef]
          refine ⟨ch.toList_chanOrAnd2_ne_nil hC0ne,
            ch.channelComputes_chanOrAnd2 hC0ne hA0ne hA1ne hC0comp hA0comp hA1comp,
            fun _ => by omega, fun _ => by omega, fun k hdk => ?_⟩
          rw [ChannelSpec.length_chanOrAnd2]
          exact hbin3_len hC0 hA0 hA1 (by omega) hA0d hA1d k hdk
        | or _ _ _ _ => exact absurd trivial hC1no
        | input j1 =>
          cases hC0 with
          | @and A0 A1 hA0 hA1 _ _ => exact hswapOr hA0 hA1 rfl rfl
          | or _ _ _ _ => exact absurd trivial hC0no
          | input j0 =>
            exact hlitOr (by rw [compileAltNNF_input, length_litPosProg])
              (by rw [compileAltNNF_input, length_litPosProg]) rfl
          | not_input j0 =>
            exact hlitOr (by rw [compileAltNNF_not_input, length_litNegProg])
              (by rw [compileAltNNF_input, length_litPosProg]) rfl
        | not_input j1 =>
          cases hC0 with
          | @and A0 A1 hA0 hA1 _ _ => exact hswapOr hA0 hA1 rfl rfl
          | or _ _ _ _ => exact absurd trivial hC0no
          | input j0 =>
            exact hlitOr (by rw [compileAltNNF_input, length_litPosProg])
              (by rw [compileAltNNF_not_input, length_litNegProg]) rfl
          | not_input j0 =>
            exact hlitOr (by rw [compileAltNNF_not_input, length_litNegProg])
              (by rw [compileAltNNF_not_input, length_litNegProg]) rfl
    have hsideAnd : ∀ (ch : ChannelSpec) (sub : Formula signature n),
        IsConstFreeAltNNF sub → ¬isOrRoot sub → sub.depthWith binaryCost + 1 ≤ d →
        (compileAltAndChildNeg ch sub).toList ≠ [] ∧
        ChannelComputes (compileAltAndChildNeg ch sub) ch.zeroSet ch.oneSet
          (fun x => !sub.eval interpretation x) ∧
        (d = 1 → (compileAltAndChildNeg ch sub).toList.length = 1) ∧
        (d = 2 → (compileAltAndChildNeg ch sub).toList.length ≤ 3) ∧
        (∀ k, d = k + 3 →
          rd ^ (k + 1) * (compileAltAndChildNeg ch sub).toList.length ≤
            2 * rn ^ (k + 1) + 8 * rd * rn ^ k) := by
      intro ch sub hsub hnotOr hdep
      cases hsub with
      | input i =>
        refine ⟨ch.toList_chanVar_ne_nil (toList_litNegProg_ne_nil i),
          ch.channelComputes_chanVar (toList_litNegProg_ne_nil i) (computes_litNegProg i),
          fun _ => rfl, fun _ => by simp [compileAltAndChildNeg], fun k _ => ?_⟩
        simp only [compileAltAndChildNeg, ChannelSpec.length_chanVar, length_litNegProg, mul_one]
        have hpow : rd ^ (k + 1) ≤ rn ^ (k + 1) := Nat.pow_le_pow_left hr_le (k + 1)
        omega
      | not_input i =>
        have hdef : compileAltAndChildNeg ch (Formula.input i).not =
            ch.chanVar (litPosProg i) := rfl
        rw [hdef]
        refine ⟨ch.toList_chanVar_ne_nil (toList_litPosProg_ne_nil i), fun x => ?_,
          fun _ => rfl, fun _ => by simp, fun k _ => ?_⟩
        · have hx := ch.channelComputes_chanVar (toList_litPosProg_ne_nil i)
            (computes_litPosProg i) x
          exact (if_congr (by simp : (x i = true) ↔
            (!(Formula.input i).not.eval interpretation x = true)) rfl rfl).mp hx
        · simp only [ChannelSpec.length_chanVar, length_litPosProg, mul_one]
          have hpow : rd ^ (k + 1) ≤ rn ^ (k + 1) := Nat.pow_le_pow_left hr_le (k + 1)
          omega
      | or _ _ _ _ => exact absurd trivial hnotOr
      | @and C0 C1 hC0 hC1 hC0na hC1na =>
        have hdep_and : max (C0.depthWith binaryCost) (C1.depthWith binaryCost) + 1 + 1 ≤ d := by
          simpa only [Formula.depthWith_and, binaryCost_and] using hdep
        obtain ⟨hC0ne, hC0comp, _⟩ := ih_le hC0 (by omega)
        obtain ⟨hC1ne, hC1comp, _⟩ := ih_le hC1 (by omega)
        have hlitAnd : ∀ (h0len : (compileAltNNF C0).toList.length = 1)
            (h1len : (compileAltNNF C1).toList.length = 1)
            (hdef : compileAltAndChildNeg ch (C0.and C1) =
              ch.chanNot (ch.chanAnd2 (compileAltNNF C0) (compileAltNNF C1))),
            (compileAltAndChildNeg ch (C0.and C1)).toList ≠ [] ∧
            ChannelComputes (compileAltAndChildNeg ch (C0.and C1)) ch.zeroSet ch.oneSet
              (fun x => !(C0.and C1).eval interpretation x) ∧
            (d = 1 → (compileAltAndChildNeg ch (C0.and C1)).toList.length = 1) ∧
            (d = 2 → (compileAltAndChildNeg ch (C0.and C1)).toList.length ≤ 3) ∧
            (∀ k, d = k + 3 →
              rd ^ (k + 1) * (compileAltAndChildNeg ch (C0.and C1)).toList.length ≤
                2 * rn ^ (k + 1) + 8 * rd * rn ^ k) := by
          intro h0len h1len hdef
          rw [hdef]
          refine ⟨ch.toList_chanNot_ne_nil (ch.toList_chanAnd2_ne_nil hC0ne),
            ch.channelComputes_chanNot (ch.toList_chanAnd2_ne_nil hC0ne)
              (ch.channelComputes_chanAnd2 hC0ne hC1ne hC0comp hC1comp), fun _ => by omega,
            fun _ => by
              simp only [ChannelSpec.length_chanNot, ChannelSpec.length_chanAnd2, h0len, h1len]
              omega,
            fun k _ => by
              simp only [ChannelSpec.length_chanNot, ChannelSpec.length_chanAnd2, h0len, h1len]
              have := h3_bound k; omega⟩
        have hswapAnd : ∀ {A0 A1 : Formula signature n} (hA0 : IsConstFreeAltNNF A0)
            (hA1 : IsConstFreeAltNNF A1), C0 = A0.or A1 →
            compileAltAndChildNeg ch ((A0.or A1).and C1) =
              ch.chanNot (ch.chanAndOr2
                (compileAltNNF C1) (compileAltNNF A0) (compileAltNNF A1)) →
            (compileAltAndChildNeg ch (C0.and C1)).toList ≠ [] ∧
            ChannelComputes (compileAltAndChildNeg ch (C0.and C1)) ch.zeroSet ch.oneSet
              (fun x => !(C0.and C1).eval interpretation x) ∧
            (d = 1 → (compileAltAndChildNeg ch (C0.and C1)).toList.length = 1) ∧
            (d = 2 → (compileAltAndChildNeg ch (C0.and C1)).toList.length ≤ 3) ∧
            (∀ k, d = k + 3 →
              rd ^ (k + 1) * (compileAltAndChildNeg ch (C0.and C1)).toList.length ≤
                2 * rn ^ (k + 1) + 8 * rd * rn ^ k) := by
          intro A0 A1 hA0 hA1 hC0eq hdef
          subst hC0eq
          have hA0d : A0.depthWith binaryCost + 3 ≤ d := by
            simp only [Formula.depthWith_or, binaryCost_or] at hdep_and; omega
          have hA1d : A1.depthWith binaryCost + 3 ≤ d := by
            simp only [Formula.depthWith_or, binaryCost_or] at hdep_and; omega
          obtain ⟨hA0ne, hA0comp, _⟩ := ih_le hA0 (by omega)
          obtain ⟨hA1ne, hA1comp, _⟩ := ih_le hA1 (by omega)
          rw [hdef]
          refine ⟨ch.toList_chanNot_ne_nil (ch.toList_chanAndOr2_ne_nil hC1ne), fun x => ?_,
            fun _ => by omega, fun _ => by omega, fun k hdk => ?_⟩
          · have hx := ch.channelComputes_chanNot (ch.toList_chanAndOr2_ne_nil hC1ne)
              (ch.channelComputes_chanAndOr2 hC1ne hA0ne hA1ne hC1comp hA0comp hA1comp) x
            exact (if_congr (by simp [Bool.and_comm]) rfl rfl).mp hx
          · rw [ChannelSpec.length_chanNot, ChannelSpec.length_chanAndOr2]
            exact hbin3_len hC1 hA0 hA1 (by omega) hA0d hA1d k hdk
        cases hC1 with
        | @or A0 A1 hA0 hA1 _ _ =>
          have hA0d : A0.depthWith binaryCost + 3 ≤ d := by
            simp only [Formula.depthWith_or, binaryCost_or] at hdep_and; omega
          have hA1d : A1.depthWith binaryCost + 3 ≤ d := by
            simp only [Formula.depthWith_or, binaryCost_or] at hdep_and; omega
          obtain ⟨hA0ne, hA0comp, _⟩ := ih_le hA0 (by omega)
          obtain ⟨hA1ne, hA1comp, _⟩ := ih_le hA1 (by omega)
          have hdef : compileAltAndChildNeg ch (C0.and (A0.or A1)) =
              ch.chanNot (ch.chanAndOr2
                (compileAltNNF C0) (compileAltNNF A0) (compileAltNNF A1)) := rfl
          rw [hdef]
          refine ⟨ch.toList_chanNot_ne_nil (ch.toList_chanAndOr2_ne_nil hC0ne),
            ch.channelComputes_chanNot (ch.toList_chanAndOr2_ne_nil hC0ne)
              (ch.channelComputes_chanAndOr2 hC0ne hA0ne hA1ne hC0comp hA0comp hA1comp),
            fun _ => by omega, fun _ => by omega, fun k hdk => ?_⟩
          rw [ChannelSpec.length_chanNot, ChannelSpec.length_chanAndOr2]
          exact hbin3_len hC0 hA0 hA1 (by omega) hA0d hA1d k hdk
        | and _ _ _ _ => exact absurd trivial hC1na
        | input j1 =>
          cases hC0 with
          | @or A0 A1 hA0 hA1 _ _ => exact hswapAnd hA0 hA1 rfl rfl
          | and _ _ _ _ => exact absurd trivial hC0na
          | input j0 =>
            exact hlitAnd (by rw [compileAltNNF_input, length_litPosProg])
              (by rw [compileAltNNF_input, length_litPosProg]) rfl
          | not_input j0 =>
            exact hlitAnd (by rw [compileAltNNF_not_input, length_litNegProg])
              (by rw [compileAltNNF_input, length_litPosProg]) rfl
        | not_input j1 =>
          cases hC0 with
          | @or A0 A1 hA0 hA1 _ _ => exact hswapAnd hA0 hA1 rfl rfl
          | and _ _ _ _ => exact absurd trivial hC0na
          | input j0 =>
            exact hlitAnd (by rw [compileAltNNF_input, length_litPosProg])
              (by rw [compileAltNNF_not_input, length_litNegProg]) rfl
          | not_input j0 =>
            exact hlitAnd (by rw [compileAltNNF_not_input, length_litNegProg])
              (by rw [compileAltNNF_not_input, length_litNegProg]) rfl
    have hcombineBound : ∀ (uL uR : ℕ), 1 ≤ d →
        (d = 1 → uL = 1) → (d = 1 → uR = 1) →
        (d = 2 → uL ≤ 3) → (d = 2 → uR ≤ 3) →
        (∀ k, d = k + 3 → rd ^ (k + 1) * uL ≤ 2 * rn ^ (k + 1) + 8 * rd * rn ^ k) →
        (∀ k, d = k + 3 → rd ^ (k + 1) * uR ≤ 2 * rn ^ (k + 1) + 8 * rd * rn ^ k) →
        rd ^ d * (2 * uL + 2 * uR) ≤ 2 * rn ^ d := by
      intro uL uR hdpos h1L h1R h2L h2R h3L h3R
      match d with
      | 0 => omega
      | 1 =>
        rw [h1L rfl, h1R rfl, pow_one, pow_one]
        omega
      | 2 =>
        have hsum : 2 * uL + 2 * uR ≤ 12 := by have := h2L rfl; have := h2R rfl; omega
        calc rd ^ 2 * (2 * uL + 2 * uR)
            ≤ rd ^ 2 * 12 := Nat.mul_le_mul_left _ hsum
          _ ≤ rd ^ 2 * 18 := Nat.mul_le_mul_left _ (by decide)
          _ = 2 * (3 * rd) ^ 2 := by ring
          _ ≤ 2 * rn ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hr3 2)
      | k + 3 =>
        have bL := h3L k rfl
        have bR := h3R k rfl
        calc rd ^ (k + 3) * (2 * uL + 2 * uR)
            = 2 * rd ^ 2 * (rd ^ (k + 1) * uL + rd ^ (k + 1) * uR) := by
                rw [show k + 3 = (k + 1) + 2 by omega, pow_add]; ring
          _ ≤ 2 * rd ^ 2 * ((2 * rn ^ (k + 1) + 8 * rd * rn ^ k) +
                (2 * rn ^ (k + 1) + 8 * rd * rn ^ k)) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add bL bR)
          _ = 2 * (4 * rn * rd ^ 2 + 16 * rd ^ 3) * rn ^ k := by rw [pow_succ rn k]; ring
          _ ≤ 2 * rn ^ 3 * rn ^ k :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hcubic)
          _ = 2 * rn ^ (k + 3) := by rw [show k + 3 = k + 3 from rfl, pow_add]; ring
    intro F hF hdep
    cases hF with
    | input i =>
      have hd0 : d = 0 := by simpa using hdep.symm
      subst hd0
      rw [compileAltNNF_input]
      exact ⟨toList_litPosProg_ne_nil i, computes_litPosProg i, by simp⟩
    | not_input i =>
      have hd0 : d = 0 := by simpa using hdep.symm
      subst hd0
      rw [compileAltNNF_not_input]
      exact ⟨toList_litNegProg_ne_nil i, computes_litNegProg i, by simp⟩
    | @and F0 F1 hF0 hF1 hF0na hF1na =>
      have hmax : max (F0.depthWith binaryCost) (F1.depthWith binaryCost) + 1 = d := by
        simpa only [Formula.depthWith_and, binaryCost_and] using hdep
      obtain ⟨hLne, hLcomp, hL1, hL2, hL3⟩ := hsideOr leftChannel F0 hF0 hF0na (by omega)
      obtain ⟨hRne, hRcomp, hR1, hR2, hR3⟩ := hsideOr rightChannel F1 hF1 hF1na (by omega)
      rw [compileAltNNF_and]
      exact ⟨toList_combineChannels_ne_nil hLne,
        computes_combineChannels hLcomp hRcomp, by
          rw [length_combineChannels]
          exact hcombineBound _ _ (by omega) hL1 hR1 hL2 hR2 hL3 hR3⟩
    | @or F0 F1 hF0 hF1 hF0no hF1no =>
      have hmax : max (F0.depthWith binaryCost) (F1.depthWith binaryCost) + 1 = d := by
        simpa only [Formula.depthWith_or, binaryCost_or] using hdep
      obtain ⟨hLne, hLcomp, hL1, hL2, hL3⟩ := hsideAnd leftChannel F0 hF0 hF0no (by omega)
      obtain ⟨hRne, hRcomp, hR1, hR2, hR3⟩ := hsideAnd rightChannel F1 hF1 hF1no (by omega)
      rw [compileAltNNF_or]
      refine ⟨toList_negateA6_ne_nil (toList_combineChannels_ne_nil hLne), fun x => ?_, by
        rw [length_negateA6, length_combineChannels]
        exact hcombineBound _ _ (by omega) hL1 hR1 hL2 hR2 hL3 hR3⟩
      have hx := computes_negateA6 (toList_combineChannels_ne_nil hLne)
        (computes_combineChannels hLcomp hRcomp) x
      rw [hx]
      exact if_congr (by simp) rfl rfl

/-- **Theorem W3a (Computable `a₆`-target bound):** every constant-free alternating NNF formula
`F` of binary-gate depth `d` compiles via `compileAltNNF` to a non-empty `A₆`-program
`a₆`-computing `F` with `1000 ^ d * |P| ≤ 2 * 3043 ^ d`. -/
theorem compileAltNNF_spec {n : ℕ} {F : Formula signature n} (hF : IsConstFreeAltNNF F) :
    (compileAltNNF F).toList ≠ [] ∧
    (compileAltNNF F).Computes a6 (F.eval interpretation) ∧
    1000 ^ F.depthWith binaryCost * (compileAltNNF F).toList.length ≤
      2 * 3043 ^ F.depthWith binaryCost :=
  compileAltNNF_spec_parametric (by decide) (by decide) r6_cubic_upper_bracket.le _ F hF rfl

/-- **Theorem W3a (`A₆`, arbitrary target `σ ∈ C_{2,2}`):** for every constant-free alternating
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
  refine ⟨conjProg c (compileAltNNF F), toList_conjProg_ne_nil c hne, fun x => ?_, ?_⟩
  · have := hcomp.map (MulAut.conj c).toMonoidHom x
    simpa only [conjProg, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hc] using this
  · simpa only [length_conjProg] using hlen

/-- **Theorem W3a (Width-6 permutation branching programs `Equiv.Perm (Fin 6)`):** mapping the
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
  refine ⟨P.map (alternatingGroup (Fin 6)).subtype, ?_, hcomp.map _, ?_⟩
  · intro h
    have := MonoidProgram.length_map (alternatingGroup (Fin 6)).subtype P
    rw [h, List.length_nil] at this
    exact hne (List.eq_nil_of_length_eq_zero this.symm)
  · simpa only [MonoidProgram.length_map] using hlen

/-- Trivial standalone constant compilation note: `const false` compiles to length `0` (for all
`n`), and `const true` compiles to length `1` (requiring `[NeZero n]`). Constant-folding arbitrary
formulas with internal constants can break strict alternation. -/
theorem exists_a6_program_const_false (n : ℕ) (σ : A6) :
    ∃ P : MonoidProgram (Fin n) Bool A6,
      P.toList.length = 0 ∧ P.Computes σ (fun _ => false) :=
  ⟨1, rfl, fun _ => by simp⟩

/-- Standalone constant `true` compiles to length `1` over `[NeZero n]`. -/
theorem exists_a6_program_const_true (n : ℕ) [NeZero n] (σ : A6) :
    ∃ P : MonoidProgram (Fin n) Bool A6,
      P.toList.length = 1 ∧ P.Computes σ (fun _ => true) :=
  ⟨FreeMonoid.of (Instruction.const 0 σ), rfl, fun _ => by simp⟩

/-! ### Section 5: Balanced alternating lengths `d = 0..5` (`1, 4, 12, 32, 112, 320`) -/

/-- Exact balanced alternating formula family on `n` variables (`[NeZero n]`) indexed by root
connective (`isAnd = true` for `and`-rooted, `false` for `or`-rooted). -/
def balancedAltFormula {n : ℕ} [NeZero n] : ℕ → Bool → Formula signature n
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

/-- Exact recurrence `L(d + 3) = 4 * L(d + 1) + 16 * L(d)` for balanced alternating formulas. -/
theorem length_compileAltNNF_balanced_recurrence {n : ℕ} [NeZero n] (d : ℕ) :
    (compileAltNNF (balancedAltFormula (n := n) (d + 3) true)).toList.length =
      4 * (compileAltNNF (balancedAltFormula (n := n) (d + 1) true)).toList.length +
        16 * (compileAltNNF (balancedAltFormula (n := n) d false)).toList.length := by
  have hl : compileAltOrChild leftChannel (balancedAltFormula (n := n) (d + 2) false) =
      leftChannel.chanOrAnd2
        (compileAltNNF (balancedAltFormula (n := n) (d + 1) true))
        (compileAltNNF (balancedAltFormula (n := n) d false))
        (compileAltNNF (balancedAltFormula (n := n) d false)) := rfl
  have hr : compileAltOrChild rightChannel (balancedAltFormula (n := n) (d + 2) false) =
      rightChannel.chanOrAnd2
        (compileAltNNF (balancedAltFormula (n := n) (d + 1) true))
        (compileAltNNF (balancedAltFormula (n := n) d false))
        (compileAltNNF (balancedAltFormula (n := n) d false)) := rfl
  rw [balancedAltFormula, compileAltNNF_and, length_combineChannels, hl, hr,
    ChannelSpec.length_chanOrAnd2, ChannelSpec.length_chanOrAnd2]
  omega

/-- Dual balanced recurrence for `or`-rooted formulas. -/
theorem length_compileAltNNF_balanced_false_eq_true {n : ℕ} [NeZero n] :
    ∀ d, (compileAltNNF (balancedAltFormula (n := n) d false)).toList.length =
      (compileAltNNF (balancedAltFormula (n := n) d true)).toList.length
  | 0 => rfl
  | 1 => by
    simp [balancedAltFormula, compileAltNNF_or, compileAltNNF_and,
      compileAltAndChildNeg, compileAltOrChild]
  | 2 => by
    have hlo : compileAltAndChildNeg leftChannel (balancedAltFormula (n := n) 1 true) =
        leftChannel.chanNot
          (leftChannel.chanAnd2 (litPosProg (0 : Fin n)) (litPosProg (0 : Fin n))) := by
      change leftChannel.chanNot (leftChannel.chanAnd2
        (compileAltNNF (Formula.input (0 : Fin n)))
        (compileAltNNF (Formula.input (0 : Fin n)))) = _
      rw [compileAltNNF_input]
    have hro : compileAltAndChildNeg rightChannel (balancedAltFormula (n := n) 1 true) =
        rightChannel.chanNot
          (rightChannel.chanAnd2 (litPosProg (0 : Fin n)) (litPosProg (0 : Fin n))) := by
      change rightChannel.chanNot (rightChannel.chanAnd2
        (compileAltNNF (Formula.input (0 : Fin n)))
        (compileAltNNF (Formula.input (0 : Fin n)))) = _
      rw [compileAltNNF_input]
    have hla : compileAltOrChild leftChannel (balancedAltFormula (n := n) 1 false) =
        leftChannel.chanOr2 (litPosProg 0) (litPosProg 0) := by
      change leftChannel.chanOr2
        (compileAltNNF (Formula.input (0 : Fin n)))
        (compileAltNNF (Formula.input (0 : Fin n))) = _
      rw [compileAltNNF_input]
    have hra : compileAltOrChild rightChannel (balancedAltFormula (n := n) 1 false) =
        rightChannel.chanOr2 (litPosProg 0) (litPosProg 0) := by
      change rightChannel.chanOr2
        (compileAltNNF (Formula.input (0 : Fin n)))
        (compileAltNNF (Formula.input (0 : Fin n))) = _
      rw [compileAltNNF_input]
    change (compileAltNNF ((balancedAltFormula (n := n) 1 true).or
        (balancedAltFormula (n := n) 1 true))).toList.length =
      (compileAltNNF ((balancedAltFormula (n := n) 1 false).and
        (balancedAltFormula (n := n) 1 false))).toList.length
    rw [compileAltNNF_or, compileAltNNF_and,
      length_negateA6, length_combineChannels, length_combineChannels, hlo, hro, hla, hra]
    simp
  | d + 3 => by
    have h1 := length_compileAltNNF_balanced_false_eq_true (n := n) (d + 1)
    have h0 := length_compileAltNNF_balanced_false_eq_true (n := n) d
    have hlo : compileAltAndChildNeg leftChannel (balancedAltFormula (n := n) (d + 2) true) =
        leftChannel.chanNot (leftChannel.chanAndOr2
          (compileAltNNF (balancedAltFormula (n := n) (d + 1) false))
          (compileAltNNF (balancedAltFormula (n := n) d true))
          (compileAltNNF (balancedAltFormula (n := n) d true))) := rfl
    have hro : compileAltAndChildNeg rightChannel (balancedAltFormula (n := n) (d + 2) true) =
        rightChannel.chanNot (rightChannel.chanAndOr2
          (compileAltNNF (balancedAltFormula (n := n) (d + 1) false))
          (compileAltNNF (balancedAltFormula (n := n) d true))
          (compileAltNNF (balancedAltFormula (n := n) d true))) := rfl
    rw [length_compileAltNNF_balanced_recurrence (n := n) d]
    change (compileAltNNF ((balancedAltFormula (n := n) (d + 2) true).or
        (balancedAltFormula (n := n) (d + 2) true))).toList.length = _
    rw [compileAltNNF_or, length_negateA6, length_combineChannels, hlo, hro,
      ChannelSpec.length_chanNot, ChannelSpec.length_chanNot,
      ChannelSpec.length_chanAndOr2, ChannelSpec.length_chanAndOr2]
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
    simp [balancedAltFormula, compileAltNNF_input]
  have h1 : (compileAltNNF (balancedAltFormula (n := n) 1 true)).toList.length = 4 := by
    simp [balancedAltFormula, compileAltNNF_and, compileAltOrChild]
  have h2 : (compileAltNNF (balancedAltFormula (n := n) 2 true)).toList.length = 12 := by
    have hla : compileAltOrChild leftChannel (balancedAltFormula (n := n) 1 false) =
        leftChannel.chanOr2 (litPosProg 0) (litPosProg 0) := by
      change leftChannel.chanOr2
        (compileAltNNF (Formula.input (0 : Fin n)))
        (compileAltNNF (Formula.input (0 : Fin n))) = _
      rw [compileAltNNF_input]
    have hra : compileAltOrChild rightChannel (balancedAltFormula (n := n) 1 false) =
        rightChannel.chanOr2 (litPosProg 0) (litPosProg 0) := by
      change rightChannel.chanOr2
        (compileAltNNF (Formula.input (0 : Fin n)))
        (compileAltNNF (Formula.input (0 : Fin n))) = _
      rw [compileAltNNF_input]
    rw [balancedAltFormula, compileAltNNF_and, length_combineChannels, hla, hra]
    simp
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
def eval {n : ℕ} : NandFormula n → BitString n → Bool
  | .input i, x => x i
  | .nand l r, x => !(l.eval x && r.eval x)

/-- Gate depth of a `{NAND}`-only formula. -/
def depth {n : ℕ} : NandFormula n → ℕ
  | .input _ => 0
  | .nand l r => max l.depth r.depth + 1

/-- Convert a `{NAND}`-only formula (or its negation when `neg = true`) to a constant-free
alternating NNF De Morgan formula of the exact same binary-gate depth. -/
def toDeMorgan {n : ℕ} : NandFormula n → Bool → Formula signature n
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

theorem not_isOrRoot_toDeMorgan_true {n : ℕ} (F : NandFormula n) :
    ¬isOrRoot (F.toDeMorgan true) := by
  cases F <;> simp [toDeMorgan, isOrRoot, Formula.not, Formula.and]

theorem not_isAndRoot_toDeMorgan_false {n : ℕ} (F : NandFormula n) :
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

/-- **Forward `{NAND}`-only corollary of Theorem W3a:** every constant-free `{NAND}`-only formula
of depth `d` is `σ`-computed (for every `σ ∈ C_{2,2}`) by a non-empty `A₆`-program obeying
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
    · have := heval ![true, false]; simp [NandFormula.eval] at this
    · have := heval ![false, true]; simp [NandFormula.eval] at this
  | nand l r =>
    have hl : l.depth = 0 := by simp [NandFormula.depth] at hdep; omega
    have hr : r.depth = 0 := by simp [NandFormula.depth] at hdep; omega
    cases l with
    | nand _ _ => simp [NandFormula.depth] at hl
    | input i =>
      cases r with
      | nand _ _ => simp [NandFormula.depth] at hr
      | input j =>
        have h00 := heval ![false, false]
        fin_cases i <;> fin_cases j <;> simp [NandFormula.eval] at h00

end Cslib.Circuits.Boolean.BarringtonA6D8
