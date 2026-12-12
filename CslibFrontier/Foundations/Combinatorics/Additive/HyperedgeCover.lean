/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Foundations.LinearAlgebra.SimultaneousCompression
import Mathlib.LinearAlgebra.Pi
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Covering products by sums along hyperedges

Edges in a uniform hypergraph have labels in `Z`. Edges of one label form a matching.
For each edge prescribe a subspace in its own label's coordinate, with any two prescribed
subspaces at the same label spanning the block. A vertex receives a single linear map,
shared across all its incidences.

## Main results

* `Cslib.exists_hyperedge_cover` realizes all but a bounded fraction of the prescribed
  cylinders exactly. It allows distinct labels' edges to intersect in all but one vertex.

This original construction extends the private-plane idea for pairs in sparse rulers to
uniform hypergraphs. The motivating case assigns the lines through zero of a finite plane
to the edges at a label. Together their cylinders cover the whole product at that label.
-/

open Finset

namespace Cslib

variable {K X Y B I J E Z : Type*} [Field K] [AddCommGroup B] [Module K B]
  [AddCommGroup Y] [Module K Y] [AddCommGroup X] [Module K X]

open scoped Classical in
private noncomputable def blockMap (z : E → Z) (edge : E → J ↪ I)
    (P : E → B →ₗ[K] B) (i : I) (w : Z) : B →ₗ[K] B :=
  if h : ∃ e, z e = w ∧ i ∈ Set.range (edge e) then P h.choose else LinearMap.id

private theorem blockMap_incident (z : E → Z) (edge : E → J ↪ I) (P : E → B →ₗ[K] B)
    (hmatch : ∀ e f, z e = z f → ∀ i, i ∈ Set.range (edge e) → i ∈ Set.range (edge f) → e = f)
    (e : E) (j : J) : blockMap z edge P (edge e j) (z e) = P e := by
  have h : ∃ f, z f = z e ∧ edge e j ∈ Set.range (edge f) := ⟨e, rfl, j, rfl⟩
  have he : blockMap z edge P (edge e j) (z e) = P h.choose := dite_eq_left h
  exact he.trans (congrArg P (hmatch _ e h.choose_spec.1 _ h.choose_spec.2 ⟨j, rfl⟩))

variable [Fintype J]

private theorem single_term (F : J → B →ₗ[K] B) (j : J) (x : B) :
    ∃ y : J → B, ∑ l, F l (y l) = F j x := by
  classical
  exact ⟨fun l => if l = j then x else 0, by simp [apply_ite]⟩

private theorem other_block [Nonempty J] (z : E → Z) (edge : E → J ↪ I) (P : E → B →ₗ[K] B)
    (hsep : ∀ e f, Set.range (edge e) ⊆ Set.range (edge f) → z e = z f)
    (hspan : ∀ e f, z e = z f → e ≠ f → ∀ b, ∃ u v, P e u + P f v = b)
    (e : E) (w : Z) (hw : z e ≠ w) (b : B) :
    ∃ y : J → B, ∑ j, blockMap z edge P (edge e j) w (y j) = b := by
  classical
  let F := fun j => blockMap z edge P (edge e j) w
  by_cases hall : ∀ j, ∃ f, z f = w ∧ edge e j ∈ Set.range (edge f)
  · let g := fun j => (hall j).choose
    have hg (j : J) : z (g j) = w ∧ edge e j ∈ Set.range (edge (g j)) := (hall j).choose_spec
    have hF (j : J) : F j = P (g j) := dite_eq_left (hall j)
    let j := Classical.arbitrary J
    have : ∃ l, g j ≠ g l := by
      by_contra! hn
      apply hw
      refine (hsep e (g j) ?_).trans (hg j).1
      rintro _ ⟨l, rfl⟩
      rw [hn l]
      exact (hg l).2
    obtain ⟨l, hl⟩ := this
    obtain ⟨u, v, huv⟩ := hspan _ _ ((hg j).1.trans (hg l).1.symm) hl b
    obtain ⟨a, ha⟩ := single_term F j u
    obtain ⟨c, hc⟩ := single_term F l v
    refine ⟨a + c, ?_⟩
    change ∑ i, F i ((a + c) i) = b
    simp only [Pi.add_apply, map_add, sum_add_distrib, ha, hc]
    rw [hF, hF, huv]
  · obtain ⟨j, hj⟩ := not_forall.mp hall
    obtain ⟨y, hy⟩ := single_term F j b
    have hF : F j = LinearMap.id := dite_eq_right hj
    exact ⟨y, hy.trans (by rw [hF]; rfl)⟩

private noncomputable def vertexMap (z : E → Z) (edge : E → J ↪ I)
    (P : E → B →ₗ[K] B) (i : I) : Y × (Z → B) →ₗ[K] Y × (Z → B) :=
  LinearMap.id.prodMap (LinearMap.piMap (blockMap z edge P i))

private theorem edge_range [Nonempty J] (z : E → Z) (edge : E → J ↪ I) (P : E → B →ₗ[K] B)
    (hmatch : ∀ e f, z e = z f → ∀ i, i ∈ Set.range (edge e) → i ∈ Set.range (edge f) → e = f)
    (hsep : ∀ e f, Set.range (edge e) ⊆ Set.range (edge f) → z e = z f)
    (hspan : ∀ e f, z e = z f → e ≠ f → ∀ b, ∃ u v, P e u + P f v = b)
    (e : E) :
    Set.range (fun x : J → Y × (Z → B) => ∑ j, vertexMap z edge P (edge e j) (x j)) =
      {v : Y × (Z → B) | v.2 (z e) ∈ (P e).range} := by
  classical
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    change (∑ j, vertexMap z edge P (edge e j) (x j)).2 (z e) ∈ (P e).range
    rw [Prod.snd_sum, Finset.sum_apply (M := fun _ : Z => B)]
    refine Submodule.sum_mem _ fun j _ => ?_
    change blockMap z edge P (edge e j) (z e) ((x j).2 (z e)) ∈ (P e).range
    rw [blockMap_incident z edge P hmatch]
    exact LinearMap.mem_range_self _ _
  · rintro ⟨b, hb⟩
    let j₀ := Classical.arbitrary J
    have h (w : Z) : ∃ y : J → B, ∑ j, blockMap z edge P (edge e j) w (y j) = v.2 w := by
      by_cases he : z e = w
      · subst w
        simp only [blockMap_incident z edge P hmatch, ← hb]
        exact single_term (fun _ : J => P e) j₀ b
      exact other_block z edge P hsep hspan e w he _
    choose y hy using h
    refine ⟨fun j => (if j = j₀ then v.1 else 0, fun w => y w j), Prod.ext ?_ ?_⟩
    · simp [Prod.fst_sum, vertexMap]
    · funext w
      rw [Prod.snd_sum, Finset.sum_apply (M := fun _ : Z => B)]
      exact hy w

/-- Let each label's edges be disjoint, with distinct supports across labels. Prescribe at
each edge `e` a cylinder restricting only block `z e` to the range of `P e`. Within a label,
any two block images must span. Each cylinder is at most as large as the input tuple space, and
the free factor `Y` must accommodate the tuples with a zero coordinate.

There is one linear map per vertex such that the sums along all but a `2 / (|K| - 1)`
fraction of edges realize their entire prescribed cylinders. -/
public theorem exists_hyperedge_cover
    [Finite K] [Finite E] [Finite Z] [Finite B] [Finite X] [Finite Y]
    (z : E → Z) (edge : E → J ↪ I) (P : E → B →ₗ[K] B)
    (hmatch : ∀ e f, z e = z f → ∀ i, i ∈ Set.range (edge e) → i ∈ Set.range (edge f) → e = f)
    (hsep : ∀ e f, Set.range (edge e) ⊆ Set.range (edge f) → z e = z f)
    (hspan : ∀ e f, z e = z f → e ≠ f → ∀ b, ∃ u v, P e u + P f v = b)
    (hsize : ∀ e, Nat.card {v : Y × (Z → B) // v.2 (z e) ∈ (P e).range} ≤ Nat.card (J → X))
    (hfree : Nat.card {x : J → X // ∃ j, x j = 0} ≤ Nat.card Y) :
    ∃ A : I → X →ₗ[K] Y × (Z → B), Nat.card {e : E //
      Set.range (fun x : J → X => ∑ j, A (edge e j) (x j)) ≠
        {v : Y × (Z → B) | v.2 (z e) ∈ (P e).range}} * (Nat.card K - 1) ≤
          2 * Nat.card E := by
  let M : I → Y × (Z → B) →ₗ[K] Y × (Z → B) := vertexMap z edge P
  have hr (e : E) : Set.range (fun x : J → Y × (Z → B) => ∑ j, M (edge e j) (x j)) =
      {v : Y × (Z → B) | v.2 (z e) ∈ (P e).range} := by
    rcases isEmpty_or_nonempty J with h | h
    · apply Set.Finite.eq_of_subset_of_card_le (Set.toFinite _)
      · rintro _ ⟨x, rfl⟩
        exact ⟨0, by simp⟩
      · exact (hsize e).trans (Nat.card_unique.le.trans Nat.card_pos)
    · exact edge_range z edge P hmatch hsep hspan e
  have hbig (i : I) : Nat.card {x : J → X // ∃ j, x j = 0} ≤ Nat.card (M i).range := by
    refine hfree.trans (Nat.card_le_card_of_injective
      (fun y : Y => ⟨M i (y, 0), LinearMap.mem_range_self _ _⟩) ?_)
    intro y u h
    exact congrArg (fun v : (M i).range => v.val.1) h
  obtain ⟨A, hA⟩ := exists_compression_preserving_edge_sums M edge
    (fun e => by rw [hr]; exact hsize e) (fun e j => hbig (edge e j))
  refine ⟨fun i => (M i).comp (A i), ?_⟩
  simp only [hr] at hA
  exact hA

end Cslib
