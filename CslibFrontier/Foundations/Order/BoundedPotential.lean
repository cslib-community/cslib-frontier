/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib/Order/BoundedPotential.lean)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Bounded potentials for real difference constraints

For arbitrary vertices and real edge weights, a potential between prescribed lower and upper
bounds exists exactly when every finite path respects the corresponding endpoint bound.
The construction takes the supremum of all lower-bound-plus-path-weight expressions ending
at a vertex. It is the pointwise least feasible potential. No finiteness, compactness, or
uniform boundedness of the vertex set is required.

This formulation of the standard path-potential argument is designed for bounded payment
repair in mechanism design. Paths may repeat vertices; length-zero paths check that the lower
bound does not exceed the upper bound.

## Main definitions

* `pathWeight`: the sum of edge weights along a finite path.
* `PathBound`: all finite paths respect the lower and upper endpoint bounds.
* `leastPotential`: the supremum construction.

## Main results

* `pathWeight_le`: edge constraints telescope along every finite path.
* `PathBound.leastPotential_spec`: the constructed potential satisfies both endpoint and edge
  constraints.
* `leastPotential_le`: every potential above the lower bound lies above the construction.
* `exists_potential_iff_pathBound`: exact feasibility criterion.
-/

public section

namespace Cslib.BoundedPotential

variable {α : Type*}

/-- Sum of the edge weights along the path `v 0, …, v (Fin.last n)`. Vertices may repeat. -/
@[expose] def pathWeight (w : α → α → ℝ) {n : ℕ} (v : Fin (n + 1) → α) : ℝ :=
  ∑ i : Fin n, w (v i.castSucc) (v i.succ)

/-- Every finite path fits between its starting lower bound and its ending upper bound.
Length-zero paths are included. -/
@[expose] def PathBound (w : α → α → ℝ) (lower upper : α → ℝ) : Prop :=
  ∀ (n : ℕ) (v : Fin (n + 1) → α),
    lower (v 0) + pathWeight w v ≤ upper (v (Fin.last n))

/-- Edgewise lower bounds on potential differences telescope along an arbitrary finite path. -/
theorem pathWeight_le {w : α → α → ℝ} {p : α → ℝ}
    (hp : ∀ a b, w a b ≤ p b - p a) {n : ℕ} (v : Fin (n + 1) → α) :
    pathWeight w v ≤ p (v (Fin.last n)) - p (v 0) := by
  have hs : pathWeight w v ≤
      ∑ i : Fin n, (p (v i.succ) - p (v i.castSucc)) :=
    Finset.sum_le_sum fun i _ => hp (v i.castSucc) (v i.succ)
  have htel := Fin.sum_univ_adjacent_differences (fun i => p (v i)) (fun i => p (v i))
  simp only [sub_self, Finset.sum_const_zero, zero_add] at htel
  exact hs.trans_eq htel

private def pathValues (w : α → α → ℝ) (lower : α → ℝ) (a : α) : Set ℝ :=
  {r | ∃ (n : ℕ) (v : Fin (n + 1) → α),
    v (Fin.last n) = a ∧ r = lower (v 0) + pathWeight w v}

private theorem lower_mem_pathValues (w : α → α → ℝ) (lower : α → ℝ) (a : α) :
    lower a ∈ pathValues w lower a :=
  ⟨0, fun _ => a, rfl, by simp [pathWeight]⟩

private theorem pathValues_nonempty (w : α → α → ℝ) (lower : α → ℝ) (a : α) :
    (pathValues w lower a).Nonempty :=
  ⟨lower a, lower_mem_pathValues w lower a⟩

private theorem pathWeight_snoc (w : α → α → ℝ) {n : ℕ}
    (v : Fin (n + 1) → α) (b : α) :
    pathWeight w (Fin.snoc v b) = pathWeight w v + w (v (Fin.last n)) b := by
  simp only [pathWeight, Fin.sum_univ_castSucc, ← Fin.castSucc_succ,
    Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

/-- Supremum of all lower-bound-plus-path-weight expressions ending at a vertex.
Under `PathBound w lower upper`, this is the pointwise least feasible potential. -/
noncomputable def leastPotential (w : α → α → ℝ) (lower : α → ℝ) (a : α) : ℝ :=
  sSup (pathValues w lower a)

/-- Every potential satisfying the lower and edge constraints dominates the supremum
construction; no upper bound needs to be supplied. -/
theorem leastPotential_le {w : α → α → ℝ} {lower p : α → ℝ}
    (hlower : ∀ a, lower a ≤ p a) (hp : ∀ a b, w a b ≤ p b - p a) (a : α) :
    leastPotential w lower a ≤ p a := by
  refine csSup_le (pathValues_nonempty w lower a) ?_
  rintro _ ⟨n, v, hv, rfl⟩
  have hpath := pathWeight_le hp v
  rw [hv] at hpath
  linarith [hlower (v 0)]

/-- The path condition constructs a potential inside the prescribed interval at every vertex
and satisfying every edge constraint. -/
theorem PathBound.leastPotential_spec {w : α → α → ℝ} {lower upper : α → ℝ}
    (h : PathBound w lower upper) :
    (∀ a, lower a ≤ leastPotential w lower a ∧ leastPotential w lower a ≤ upper a) ∧
      ∀ a b, w a b ≤ leastPotential w lower b - leastPotential w lower a := by
  have hupper : ∀ a r, r ∈ pathValues w lower a → r ≤ upper a := by
    rintro a _ ⟨n, v, hv, rfl⟩
    simpa only [hv] using h n v
  have hbdd (a : α) : BddAbove (pathValues w lower a) := ⟨upper a, hupper a⟩
  refine ⟨fun a => ⟨le_csSup (hbdd a) (lower_mem_pathValues w lower a),
    csSup_le (pathValues_nonempty w lower a) (hupper a)⟩, ?_⟩
  intro a b
  have hle : leastPotential w lower a ≤ leastPotential w lower b - w a b := by
    refine csSup_le (pathValues_nonempty w lower a) ?_
    rintro _ ⟨n, v, hv, rfl⟩
    have hmem : lower (v 0) + pathWeight w v + w a b ∈ pathValues w lower b := by
      refine ⟨n + 1, Fin.snoc v b, Fin.snoc_last _ _, ?_⟩
      simp only [Fin.snoc_apply_zero, pathWeight_snoc, hv, add_assoc]
    have hbound : lower (v 0) + pathWeight w v + w a b ≤ leastPotential w lower b :=
      le_csSup (hbdd b) hmem
    linarith
  linarith

/-- A real potential with prescribed pointwise lower and upper bounds exists exactly when
every finite path fits between those endpoint bounds. This includes arbitrary infinite vertex
types and paths with repeated vertices. -/
theorem exists_potential_iff_pathBound {w : α → α → ℝ} {lower upper : α → ℝ} :
    (∃ p : α → ℝ, (∀ a, lower a ≤ p a ∧ p a ≤ upper a) ∧
      ∀ a b, w a b ≤ p b - p a) ↔ PathBound w lower upper := by
  constructor
  · rintro ⟨p, hp, hedge⟩ n v
    have hpath := pathWeight_le hedge v
    linarith [(hp (v 0)).1, (hp (v (Fin.last n))).2]
  · intro h
    exact ⟨leastPotential w lower, h.leastPotential_spec⟩

end Cslib.BoundedPotential
