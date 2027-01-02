/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/List/Basic.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card

/-!
# Stabilisation of growing list iterations

The iterates `f^[n] s` of a step `f : List α → List α` that depends only on the members of its
argument reach a fixed point once they stop growing. If they grow and have at most `B` distinct
members, this happens within `B + 1` steps. Forward chaining for Horn formulas and reachability by
neighbour expansion are such iterations.

## Main results

* `Cslib.ForMathlib.List.iterate_fixed_of_card_le`: a growing iteration with at most `B` distinct
  members is at a fixed point after `B + 1` steps.
-/

public section

namespace Cslib.ForMathlib.List

/-- **A growing list iteration stabilises.** If `f` depends only on the members of its argument,
the iterates `f^[n] s` grow, and each has at most `B` distinct members, then `f^[B + 1] s` is a
fixed point of `f`. -/
theorem iterate_fixed_of_card_le {α : Type*} [DecidableEq α] (f : List α → List α) (s : List α)
    {B : ℕ} (hcongr : ∀ t u : List α, (∀ v, v ∈ t ↔ v ∈ u) → f t = f u)
    (hgrow : ∀ n, f^[n] s ⊆ f^[n + 1] s) (hbound : ∀ n, (f^[n] s).toFinset.card ≤ B) :
    f (f^[B + 1] s) = f^[B + 1] s := by
  let c (n : ℕ) := (f^[n] s).toFinset
  have hincl (n : ℕ) : c n ⊆ c (n + 1) := fun v hv =>
    List.mem_toFinset.mpr (hgrow n (List.mem_toFinset.mp hv))
  have hnext (n : ℕ) (h : (c n).card = (c (n + 1)).card) : f^[n + 1] s = f^[n + 2] s := by
    have heq := Finset.eq_of_subset_of_card_le (hincl n) h.ge
    have hm (v : α) : v ∈ f^[n] s ↔ v ∈ f^[n + 1] s := by
      simpa only [c, List.mem_toFinset] using Finset.ext_iff.mp heq v
    simpa only [Function.iterate_succ_apply'] using hcongr _ _ hm
  have hc := Nat.stabilises_of_monotone
    (monotone_nat_of_le_succ fun n => Finset.card_le_card (hincl n)) hbound
    (fun n h => by simp only [c, hnext n h]) (n := B + 1) (by omega)
  simpa only [Function.iterate_succ_apply'] using (hnext B hc.symm).symm

end Cslib.ForMathlib.List
