/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.LinearizedPolynomial
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Row and column domains for additive Reed–Solomon recursion

Split the evaluation space into the span of a family `b` and a disjoint subspace `V`.
Use the subspace polynomial of `b` for the vertical coordinate. Every row contains a
common subspace `W` extending the span of `b`, with one extra direction chosen from
the row label or a fixed fallback. This gives the enlarged rows of equation (6.3) and
the domain decomposition of [BenSassonSudan2008], Proposition 6.6.
-/

public section

namespace Cslib.PCP

open Module Polynomial

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- Enlarge the common row subspace by one direction, using a fixed direction when the label
is already in the common subspace. -/
noncomputable def reedSolomonRowSpace (W : Submodule (ZMod 2) F) (fallback label : F) :
    Submodule (ZMod 2) F :=
  open Classical in W ⊔ Submodule.span (ZMod 2) {if label ∈ W then fallback else label}

/-- The enlarged rows contain the graph of the subspace polynomial on the original evaluation
space. The images of distinct labels in `V` are distinct row addresses. Each such row is its
enlarged subspace, and each column at a point of `W` contains exactly the image of `V`.
Each enlarged row has one more dimension than `W`. -/
theorem reedSolomon_row_column_domains [FiniteDimensional (ZMod 2) F] {m : ℕ}
    (b : Fin m → F) (V W : Submodule (ZMod 2) F) (fallback : F)
    (hW : Submodule.span (ZMod 2) (Set.range b) ≤ W)
    (hdisjoint : Disjoint (Submodule.span (ZMod 2) (Set.range b)) V)
    (hfallback : fallback ∉ W) :
    let U := Submodule.span (ZMod 2) (Set.range b)
    let q := subspacePoly b
    let domain : Set (F × F) :=
      {p | ∃ label ∈ V, p.1 ∈ reedSolomonRowSpace W fallback label ∧ p.2 = q.eval label}
    Set.InjOn q.eval V ∧
      (∀ z ∈ U ⊔ V, (z, q.eval z) ∈ domain) ∧
      (∀ label ∈ V, {x | (x, q.eval label) ∈ domain} =
        (reedSolomonRowSpace W fallback label : Set F)) ∧
      (∀ x ∈ W, {y | (x, y) ∈ domain} = (q.eval '' (V : Set F))) ∧
      (∀ label ∈ V, finrank (ZMod 2) (reedSolomonRowSpace W fallback label) =
        finrank (ZMod 2) W + 1) := by
  classical
  dsimp only
  let φ := (isLinearized_subspacePoly b).toLinearMap
  have hker : LinearMap.ker φ = Submodule.span (ZMod 2) (Set.range b) := by
    ext z
    exact eval_subspacePoly_eq_zero_iff b z
  have hinj : Set.InjOn φ V :=
    LinearMap.disjoint_ker_iff_injOn.mp (hker ▸ hdisjoint.symm)
  have hkeep (label : F) : W ≤ reedSolomonRowSpace W fallback label := le_sup_left
  have hlabel (label : F) : label ∈ reedSolomonRowSpace W fallback label := by
    by_cases hm : label ∈ W
    · exact hkeep _ hm
    · unfold reedSolomonRowSpace
      rw [ite_eq_right hm]
      exact Submodule.mem_sup_right (Submodule.subset_span rfl)
  refine ⟨hinj, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨u, hu, label, hlabelV, rfl⟩ := Submodule.mem_sup.mp hz
    have hu0 : φ u = 0 := LinearMap.mem_ker.mp (hker ▸ hu)
    refine ⟨label, hlabelV, add_mem (hkeep _ (hW hu)) (hlabel _), ?_⟩
    change φ (u + label) = φ label
    rw [map_add, hu0, zero_add]
  · intro label hl
    ext x
    constructor
    · rintro ⟨other, ho, hx, he⟩
      have heq : label = other := hinj hl ho he
      subst other
      exact hx
    · intro hx
      exact ⟨label, hl, hx, rfl⟩
  · intro x hx
    ext y
    constructor
    · rintro ⟨label, hl, -, rfl⟩
      exact ⟨label, hl, rfl⟩
    · rintro ⟨label, hl, rfl⟩
      exact ⟨label, hl, hkeep _ hx, rfl⟩
  · intro label _
    let direction := if label ∈ W then fallback else label
    have hd : direction ∉ W := by
      dsimp only [direction]
      split_ifs with hm
      · exact hfallback
      · exact hm
    have hd0 : direction ≠ 0 := fun h => hd (h ▸ W.zero_mem)
    let line := Submodule.span (ZMod 2) {direction}
    have hline : Disjoint W line := Submodule.disjoint_span_singleton_of_notMem hd
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq W line
    rw [hline.eq_bot, finrank_bot, add_zero, finrank_span_singleton hd0] at hdim
    exact hdim

end Cslib.PCP
