/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib/Order/BoundedPotential/Product.lean)

public import CslibFrontier.Foundations.Order.BoundedPotential.Repair
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Additive products of bounded potentials

The least feasible potential for additive edge weights and an additive lower bound on a
Cartesian product is the sum of the component least potentials. The component edge weights
must vanish on the diagonal: holding one coordinate fixed must contribute zero weight.
The proof applies the least-potential property twice to coordinate slices of a joint potential.
It does not restrict the joint potential to be additive.

In mechanism design this product represents independent coordinates of one agent's type and
one scalar payment, with additive valuations and a fixed product allocation rule.

## Main results

* `PathBound.prod`: component path bounds give a path bound on the additive product.
* `leastPotential_prod`: the least-potential construction commutes with additive products.
* `repair_prod`: canonical nearest repairs commute with additive products.
* `repairRadius_prod`: the optimal uniform repair radius is the sum of the component radii,
  even when competing joint repairs may depend on both coordinates arbitrarily.
-/

public section

namespace Cslib.BoundedPotential

open scoped Pointwise

variable {α β : Type*}

/-- Path bounds combine under addition of independent edge weights and endpoint bounds. -/
theorem PathBound.prod {w₁ : α → α → ℝ} {w₂ : β → β → ℝ}
    {lower₁ upper₁ : α → ℝ} {lower₂ upper₂ : β → ℝ}
    (h₁ : PathBound w₁ lower₁ upper₁) (h₂ : PathBound w₂ lower₂ upper₂) :
    PathBound (fun x y : α × β => w₁ x.1 y.1 + w₂ x.2 y.2)
      (fun x => lower₁ x.1 + lower₂ x.2) (fun x => upper₁ x.1 + upper₂ x.2) := by
  intro n v
  have hp₁ := h₁ n (fun i => (v i).1)
  have hp₂ := h₂ n (fun i => (v i).2)
  simp only [pathWeight, Finset.sum_add_distrib] at hp₁ hp₂ ⊢
  linarith

/-- With zero diagonal edge weights, the least potential above an additive lower bound is
additive. Joint competitors in the least-potential characterization may depend on both
coordinates arbitrarily. No finiteness assumption is required. -/
theorem leastPotential_prod {w₁ : α → α → ℝ} {w₂ : β → β → ℝ}
    {lower₁ upper₁ : α → ℝ} {lower₂ upper₂ : β → ℝ}
    (h₁ : PathBound w₁ lower₁ upper₁) (h₂ : PathBound w₂ lower₂ upper₂)
    (hdiag₁ : ∀ a, w₁ a a = 0) (hdiag₂ : ∀ b, w₂ b b = 0) (a : α) (b : β) :
    leastPotential (fun x y : α × β => w₁ x.1 y.1 + w₂ x.2 y.2)
      (fun x => lower₁ x.1 + lower₂ x.2) (a, b) =
      leastPotential w₁ lower₁ a + leastPotential w₂ lower₂ b := by
  let q := leastPotential (fun x y : α × β => w₁ x.1 y.1 + w₂ x.2 y.2)
    (fun x => lower₁ x.1 + lower₂ x.2)
  obtain ⟨hinterval, hedge⟩ := (h₁.prod h₂).leastPotential_spec
  change (∀ x, lower₁ x.1 + lower₂ x.2 ≤ q x ∧
    q x ≤ upper₁ x.1 + upper₂ x.2) at hinterval
  change (∀ x y : α × β, w₁ x.1 y.1 + w₂ x.2 y.2 ≤ q y - q x) at hedge
  apply le_antisymm
  · refine leastPotential_le (p := fun x : α × β =>
      leastPotential w₁ lower₁ x.1 + leastPotential w₂ lower₂ x.2) ?_ ?_ (a, b)
    · intro x
      exact add_le_add (h₁.leastPotential_spec.1 x.1).1
        (h₂.leastPotential_spec.1 x.2).1
    · intro x y
      linarith [h₁.leastPotential_spec.2 x.1 y.1, h₂.leastPotential_spec.2 x.2 y.2]
  · have hfirst (a' : α) (b' : β) :
        leastPotential w₁ lower₁ a' ≤ q (a', b') - lower₂ b' := by
      refine leastPotential_le (p := fun t => q (t, b') - lower₂ b') ?_ ?_ a'
      · intro t
        linarith [(hinterval (t, b')).1]
      · intro s t
        have h := hedge (s, b') (t, b')
        simp only [hdiag₂, add_zero] at h
        linarith
    have hsecond : leastPotential w₂ lower₂ b ≤
        q (a, b) - leastPotential w₁ lower₁ a := by
      refine leastPotential_le (p := fun t => q (a, t) - leastPotential w₁ lower₁ a)
        ?_ ?_ b
      · intro t
        linarith [hfirst a t]
      · intro s t
        have h := hedge (a, s) (a, t)
        simp only [hdiag₁, zero_add] at h
        linarith
    simpa only [add_comm] using le_sub_iff_add_le.mp hsecond

/-- The canonical midpoint repair of an additive input for an additive product is the sum
of the canonical component repairs. -/
theorem repair_prod {w₁ : α → α → ℝ} {w₂ : β → β → ℝ}
    {p₁ : α → ℝ} {p₂ : β → ℝ} {K₁ K₂ : ℝ}
    (h₁ : PathBound w₁ p₁ (fun a => p₁ a + K₁))
    (h₂ : PathBound w₂ p₂ (fun b => p₂ b + K₂))
    (hdiag₁ : ∀ a, w₁ a a = 0) (hdiag₂ : ∀ b, w₂ b b = 0) (a : α) (b : β) :
    repair (fun x y : α × β => w₁ x.1 y.1 + w₂ x.2 y.2)
      (fun x => p₁ x.1 + p₂ x.2) (a, b) = repair w₁ p₁ a + repair w₂ p₂ b := by
  have htranspose :
      leastPotential (Function.swap (fun x y : α × β => w₁ x.1 y.1 + w₂ x.2 y.2))
        (fun x => -(p₁ x.1 + p₂ x.2)) (a, b) =
        leastPotential (Function.swap w₁) (fun a => -p₁ a) a +
          leastPotential (Function.swap w₂) (fun b => -p₂ b) b := by
    simpa only [neg_add] using
      leastPotential_prod h₁.transpose h₂.transpose hdiag₁ hdiag₂ a b
  simp only [repair, leastPotential_prod h₁ h₂ hdiag₁ hdiag₂ a b, htranspose]
  ring

/-- The least uniform repair cost for an additive product is exactly the sum of the component
costs. By `repairRadius_le`, even arbitrary, nonadditive joint potentials cannot improve on
this sum; by `PathBound.repair_spec`, the optimum is attained. -/
theorem repairRadius_prod [Nonempty α] [Nonempty β]
    {w₁ : α → α → ℝ} {w₂ : β → β → ℝ} {p₁ : α → ℝ} {p₂ : β → ℝ}
    {K₁ K₂ : ℝ}
    (h₁ : PathBound w₁ p₁ (fun a => p₁ a + K₁))
    (h₂ : PathBound w₂ p₂ (fun b => p₂ b + K₂))
    (hdiag₁ : ∀ a, w₁ a a = 0) (hdiag₂ : ∀ b, w₂ b b = 0) :
    repairRadius (fun x y : α × β => w₁ x.1 y.1 + w₂ x.2 y.2)
      (fun x => p₁ x.1 + p₂ x.2) = repairRadius w₁ p₁ + repairRadius w₂ p₂ := by
  have hb₁ : BddAbove (Set.range fun a => leastPotential w₁ p₁ a - p₁ a) := by
    refine ⟨K₁, ?_⟩
    rintro _ ⟨a, rfl⟩
    linarith [(h₁.leastPotential_spec.1 a).2]
  have hb₂ : BddAbove (Set.range fun b => leastPotential w₂ p₂ b - p₂ b) := by
    refine ⟨K₂, ?_⟩
    rintro _ ⟨b, rfl⟩
    linarith [(h₂.leastPotential_spec.1 b).2]
  have hrange :
      (Set.range fun x : α × β =>
        leastPotential (fun s t : α × β => w₁ s.1 t.1 + w₂ s.2 t.2)
          (fun s => p₁ s.1 + p₂ s.2) x - (p₁ x.1 + p₂ x.2)) =
        (Set.range fun a => leastPotential w₁ p₁ a - p₁ a) +
          (Set.range fun b => leastPotential w₂ p₂ b - p₂ b) := by
    rw [← Set.image2_add, Set.image2_range]
    congr 1
    funext x
    rw [leastPotential_prod h₁ h₂ hdiag₁ hdiag₂ x.1 x.2]
    ring
  simp only [repairRadius, hrange,
    csSup_add (Set.range_nonempty _) hb₁ (Set.range_nonempty _) hb₂, add_div]

end Cslib.BoundedPotential
