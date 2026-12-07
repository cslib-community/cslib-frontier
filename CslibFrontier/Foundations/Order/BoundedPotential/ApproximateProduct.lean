/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib/Order/BoundedPotential/ApproximateProduct.lean)

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Order.BoundedPotential.Repair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separating approximate repairs on products

Suppose an additive baseline on a product has a uniformly bounded repair that satisfies
additive difference constraints with an error of ε on every edge. On nonempty component
types, the error can be split as ε₁ + ε₂ = ε so that each component has a repair within
the same uniform radius. Adding these component repairs gives a separable repair at
the original error, with at most twice the original radius.

The component types may be infinite, and the kernels need not have zero diagonals.
The component errors are real numbers; zero diagonals force them to be nonnegative.

The proof sums joint edge inequalities over a rectangular grid of two paths. Telescoping
bounds the boundary terms. Taking the supremum of the resulting positive-length path
slopes supplies the error split, and the bounded-potential path criterion constructs the
component repairs.

## Main results

* `exists_approximate_components`: split the error and repair each nonempty component
  within the original radius.
* `exists_separable_approximate_repair`: a separable repair costs at most twice the
  radius of an arbitrary joint repair.
-/

public section

namespace Cslib.BoundedPotential

variable {α β : Type*}

private theorem sum_adjacent_le {n : ℕ} {f : Fin (n + 1) → ℝ} {δ : ℝ}
    (hf : ∀ i, |f i| ≤ δ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) ≤ 2 * δ := by
  have h := Fin.sum_univ_adjacent_differences f f
  simp only [sub_self, Finset.sum_const_zero, zero_add] at h
  rw [h]
  linarith [(abs_le.mp (hf (Fin.last n))).2, (abs_le.mp (hf 0)).1]

private theorem sum_grid_le {q : α × β → ℝ} {δ : ℝ}
    (hq : ∀ x, |q x| ≤ δ) {n m : ℕ}
    (v : Fin (n + 1) → α) (u : Fin (m + 1) → β) :
    (∑ i : Fin n, ∑ j : Fin m,
      (q (v i.succ, u j.succ) - q (v i.castSucc, u j.castSucc))) ≤
      2 * δ * ((n : ℝ) + (m : ℝ)) := by
  let a (i : Fin n) (j : Fin m) :=
    q (v i.succ, u j.succ) - q (v i.castSucc, u j.succ)
  let b (i : Fin n) (j : Fin m) :=
    q (v i.castSucc, u j.succ) - q (v i.castSucc, u j.castSucc)
  have hsplit :
      (∑ i : Fin n, ∑ j : Fin m,
        (q (v i.succ, u j.succ) - q (v i.castSucc, u j.castSucc))) =
        (∑ i : Fin n, ∑ j : Fin m, a i j) +
          ∑ i : Fin n, ∑ j : Fin m, b i j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [a, b]
    ring
  have ha : (∑ i : Fin n, ∑ j : Fin m, a i j) ≤ (m : ℝ) * (2 * δ) := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _ : Fin m, 2 * δ := by
        apply Finset.sum_le_sum
        intro j _
        exact sum_adjacent_le (fun i => hq (v i, u j.succ))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hb : (∑ i : Fin n, ∑ j : Fin m, b i j) ≤ (n : ℝ) * (2 * δ) := by
    calc
      _ ≤ ∑ _ : Fin n, 2 * δ := by
        apply Finset.sum_le_sum
        intro i _
        exact sum_adjacent_le (fun j => hq (v i.castSucc, u j))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsplit]
  nlinarith only [ha, hb]

private theorem path_grid_le {w₁ : α → α → ℝ} {w₂ : β → β → ℝ}
    {q : α × β → ℝ} {δ ε : ℝ}
    (hq : ∀ x, |q x| ≤ δ)
    (he : ∀ x y : α × β, w₁ x.1 y.1 + w₂ x.2 y.2 ≤ q y - q x + ε)
    {n m : ℕ} (v : Fin (n + 1) → α) (u : Fin (m + 1) → β) :
    (m : ℝ) * pathWeight w₁ v + (n : ℝ) * pathWeight w₂ u ≤
      (n : ℝ) * (m : ℝ) * ε + 2 * δ * ((n : ℝ) + (m : ℝ)) := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin n) _ =>
    Finset.sum_le_sum (s := Finset.univ) fun (j : Fin m) _ =>
      he (v i.castSucc, u j.castSucc) (v i.succ, u j.succ)
  have hweights :
      (∑ i : Fin n, ∑ j : Fin m,
        (w₁ (v i.castSucc) (v i.succ) + w₂ (u j.castSucc) (u j.succ))) =
        (m : ℝ) * pathWeight w₁ v + (n : ℝ) * pathWeight w₂ u := by
    simp only [pathWeight, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have herrors :
      (∑ i : Fin n, ∑ j : Fin m,
        (q (v i.succ, u j.succ) - q (v i.castSucc, u j.castSucc) + ε)) =
        (∑ i : Fin n, ∑ j : Fin m,
          (q (v i.succ, u j.succ) - q (v i.castSucc, u j.castSucc))) +
          (n : ℝ) * (m : ℝ) * ε := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  change (∑ i : Fin n, ∑ j : Fin m,
      (w₁ (v i.castSucc) (v i.succ) + w₂ (u j.castSucc) (u j.succ))) ≤
    (∑ i : Fin n, ∑ j : Fin m,
      (q (v i.succ, u j.succ) - q (v i.castSucc, u j.castSucc) + ε)) at hs
  rw [hweights, herrors] at hs
  linarith only [hs, sum_grid_le hq v u]

private def pathSlopes (w : α → α → ℝ) (δ : ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (v : Fin (n + 2) → α),
    r = (pathWeight w v - 2 * δ) / ((n + 1 : ℕ) : ℝ)}

private theorem pathSlopes_nonempty [Nonempty α] (w : α → α → ℝ) (δ : ℝ) :
    (pathSlopes w δ).Nonempty :=
  ⟨_, 0, fun _ => Classical.choice inferInstance, rfl⟩

private theorem pathSlopes_add_le {w₁ : α → α → ℝ} {w₂ : β → β → ℝ}
    {q : α × β → ℝ} {δ ε : ℝ}
    (hq : ∀ x, |q x| ≤ δ)
    (he : ∀ x y : α × β, w₁ x.1 y.1 + w₂ x.2 y.2 ≤ q y - q x + ε)
    {x y : ℝ} (hx : x ∈ pathSlopes w₁ δ) (hy : y ∈ pathSlopes w₂ δ) :
    x + y ≤ ε := by
  obtain ⟨n, v, rfl⟩ := hx
  obtain ⟨m, u, rfl⟩ := hy
  have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hm : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [div_add_div _ _ (ne_of_gt hn) (ne_of_gt hm)]
  apply (div_le_iff₀ (mul_pos hn hm)).2
  nlinarith only [path_grid_le hq he v u]

private theorem pathBound_sub_of_slope_le {w : α → α → ℝ} {δ ε : ℝ}
    (hδ : 0 ≤ δ)
    (h : ∀ (n : ℕ) (v : Fin (n + 2) → α),
      (pathWeight w v - 2 * δ) / ((n + 1 : ℕ) : ℝ) ≤ ε) :
    PathBound (fun a b => w a b - ε) (fun _ => 0) (fun _ => 0 + 2 * δ) := by
  intro n v
  cases n with
  | zero =>
    simpa [pathWeight] using (show 0 ≤ 2 * δ by linarith)
  | succ n =>
    have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hp := (div_le_iff₀ hn).mp (h n v)
    have hw : pathWeight (fun a b => w a b - ε) v =
        pathWeight w v - ((n + 1 : ℕ) : ℝ) * ε := by
      simp only [pathWeight, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change 0 + pathWeight (fun a b => w a b - ε) v ≤ 0 + 2 * δ
    simp only [zero_add, hw]
    linarith only [hp]

/-- A bounded joint approximate repair yields component repairs within the same radius,
with errors adding to the joint error. Nonemptiness prevents vacuous joint constraints
from hiding an infeasible nonempty component. No diagonal assumption is required. -/
theorem exists_approximate_components [Nonempty α] [Nonempty β]
    {w₁ : α → α → ℝ} {w₂ : β → β → ℝ} {p₁ : α → ℝ} {p₂ : β → ℝ}
    {q : α × β → ℝ} {δ ε : ℝ}
    (hb : ∀ x : α × β, |q x - (p₁ x.1 + p₂ x.2)| ≤ δ)
    (he : ∀ x y : α × β, w₁ x.1 y.1 + w₂ x.2 y.2 ≤ q y - q x + ε) :
    ∃ (ε₁ ε₂ : ℝ) (q₁ : α → ℝ) (q₂ : β → ℝ),
      ε₁ + ε₂ = ε ∧
      (∀ a, |q₁ a - p₁ a| ≤ δ) ∧
      (∀ b, |q₂ b - p₂ b| ≤ δ) ∧
      (∀ a a', w₁ a a' ≤ q₁ a' - q₁ a + ε₁) ∧
      ∀ b b', w₂ b b' ≤ q₂ b' - q₂ b + ε₂ := by
  let w₁' (a a' : α) := w₁ a a' - (p₁ a' - p₁ a)
  let w₂' (b b' : β) := w₂ b b' - (p₂ b' - p₂ b)
  let q' (x : α × β) := q x - (p₁ x.1 + p₂ x.2)
  have hq' : ∀ x, |q' x| ≤ δ := hb
  have he' (x y : α × β) :
      w₁' x.1 y.1 + w₂' x.2 y.2 ≤ q' y - q' x + ε := by
    dsimp only [w₁', w₂', q']
    linarith only [he x y]
  have hδ : 0 ≤ δ :=
    (abs_nonneg (q' (Classical.choice inferInstance))).trans (hq' _)
  have hcross {x y : ℝ} (hx : x ∈ pathSlopes w₁' δ) (hy : y ∈ pathSlopes w₂' δ) :
      x + y ≤ ε := pathSlopes_add_le hq' he' hx hy
  obtain ⟨y, hy⟩ := pathSlopes_nonempty w₂' δ
  have hbounded : BddAbove (pathSlopes w₁' δ) := by
    refine ⟨ε - y, ?_⟩
    intro x hx
    linarith only [hcross hx hy]
  let σ := sSup (pathSlopes w₁' δ)
  have hfirst (n : ℕ) (v : Fin (n + 2) → α) :
      (pathWeight w₁' v - 2 * δ) / ((n + 1 : ℕ) : ℝ) ≤ σ :=
    le_csSup hbounded ⟨n, v, rfl⟩
  have hsecond (m : ℕ) (u : Fin (m + 2) → β) :
      (pathWeight w₂' u - 2 * δ) / ((m + 1 : ℕ) : ℝ) ≤ ε - σ := by
    have hσ : σ ≤ ε - (pathWeight w₂' u - 2 * δ) / ((m + 1 : ℕ) : ℝ) := by
      apply csSup_le (pathSlopes_nonempty w₁' δ)
      intro x hx
      linarith only [hcross hx ⟨m, u, rfl⟩]
    linarith only [hσ]
  obtain ⟨r₁, hr₁, hw₁⟩ :=
    exists_repair_iff_pathBound.mpr (pathBound_sub_of_slope_le hδ hfirst)
  obtain ⟨r₂, hr₂, hw₂⟩ :=
    exists_repair_iff_pathBound.mpr (pathBound_sub_of_slope_le hδ hsecond)
  refine ⟨σ, ε - σ, fun a => p₁ a + r₁ a, fun b => p₂ b + r₂ b,
    by ring, ?_, ?_, ?_, ?_⟩
  · intro a
    simpa only [add_sub_cancel_left, sub_zero] using hr₁ a
  · intro b
    simpa only [add_sub_cancel_left, sub_zero] using hr₂ b
  · intro a a'
    have h := hw₁ a a'
    dsimp only [w₁'] at h
    linarith only [h]
  · intro b b'
    have h := hw₂ b b'
    dsimp only [w₂'] at h
    linarith only [h]

/-- At a fixed additive error, restricting a product repair to a sum of component
potentials increases its required uniform radius by at most a factor of two.
This statement also covers empty component types and negative radii. -/
theorem exists_separable_approximate_repair
    {w₁ : α → α → ℝ} {w₂ : β → β → ℝ} {p₁ : α → ℝ} {p₂ : β → ℝ}
    {q : α × β → ℝ} {δ ε : ℝ}
    (hb : ∀ x : α × β, |q x - (p₁ x.1 + p₂ x.2)| ≤ δ)
    (he : ∀ x y : α × β, w₁ x.1 y.1 + w₂ x.2 y.2 ≤ q y - q x + ε) :
    ∃ (q₁ : α → ℝ) (q₂ : β → ℝ),
      (∀ x : α × β,
        |q₁ x.1 + q₂ x.2 - (p₁ x.1 + p₂ x.2)| ≤ 2 * δ) ∧
      ∀ x y : α × β, w₁ x.1 y.1 + w₂ x.2 y.2 ≤
        (q₁ y.1 + q₂ y.2) - (q₁ x.1 + q₂ x.2) + ε := by
  cases isEmpty_or_nonempty (α × β) with
  | inl h =>
    let := h
    exact ⟨p₁, p₂, fun x => isEmptyElim x, fun x _ => isEmptyElim x⟩
  | inr h =>
    obtain ⟨x⟩ := h
    let : Nonempty α := ⟨x.1⟩
    let : Nonempty β := ⟨x.2⟩
    obtain ⟨ε₁, ε₂, q₁, q₂, hε, hb₁, hb₂, he₁, he₂⟩ :=
      exists_approximate_components hb he
    refine ⟨q₁, q₂, ?_, ?_⟩
    · intro x
      have h₁ := abs_le.mp (hb₁ x.1)
      have h₂ := abs_le.mp (hb₂ x.2)
      rw [abs_le]
      constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]
    · intro x y
      linarith only [he₁ x.1 y.1, he₂ x.2 y.2, hε]

end Cslib.BoundedPotential
