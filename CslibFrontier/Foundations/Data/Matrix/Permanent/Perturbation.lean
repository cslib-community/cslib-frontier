/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.LinearAlgebra.Matrix.Permanent
import CslibFrontier.Foundations.Algebra.FiniteMagnitude
import Mathlib.Tactic.Ring

/-!
# Entrywise Perturbation Bound for Matrix Permanents

Provides an entrywise Lipschitz perturbation bound for matrix permanents on the hypercube
`[-1, 1]^{α × α}` over a strictly ordered commutative ring.

## Main results

* `Matrix.abs_permanent_sub_le`: if `A, B : Matrix α α R` satisfy `|A i j| ≤ 1`, `|B i j| ≤ 1`,
  and `|A i j - B i j| ≤ ε` for all `i, j`, then
  `|A.permanent - B.permanent| ≤ (Fintype.card α)! · (Fintype.card α) · ε`.
-/

public section

namespace Matrix

private theorem abs_prod_sub_prod_le {ι R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (s : Finset ι) (a b : ι → R) {ε : R}
    (ha : ∀ i ∈ s, |a i| ≤ 1) (hb : ∀ i ∈ s, |b i| ≤ 1) (hd : ∀ i ∈ s, |a i - b i| ≤ ε) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ (s.card : R) * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hmem {i} (hi : i ∈ s) : i ∈ insert x s := Finset.mem_insert_of_mem hi
    have hpa := ih (fun _ hi => ha _ (hmem hi)) (fun _ hi => hb _ (hmem hi))
      (fun _ hi => hd _ (hmem hi))
    have hpb : |∏ i ∈ s, b i| ≤ 1 := Finset.abs_prod_le_one s fun _ hi => hb _ (hmem hi)
    have h1 := (abs_mul (a x) _).trans_le <|
      (mul_le_of_le_one_left (abs_nonneg _) (ha x (Finset.mem_insert_self x s))).trans hpa
    have h2 := (abs_mul (a x - b x) _).trans_le <|
      (mul_le_of_le_one_right (abs_nonneg _) hpb).trans (hd x (Finset.mem_insert_self x s))
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    calc |a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i|
        = |a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a x - b x) * ∏ i ∈ s, b i| := by ring_nf
      _ ≤ |a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| + |(a x - b x) * ∏ i ∈ s, b i| := abs_add_le _ _
      _ ≤ (s.card : R) * ε + ε := add_le_add h1 h2
      _ = ((s.card + 1 : ℕ) : R) * ε := by push_cast; ring

/-- Entrywise permanent perturbation bound: if `A, B : Matrix α α R` satisfy `|A i j| ≤ 1`,
`|B i j| ≤ 1`, and `|A i j - B i j| ≤ ε` for all `i, j`, then
`|A.permanent - B.permanent| ≤ (Fintype.card α)! · (Fintype.card α) · ε`. -/
theorem abs_permanent_sub_le {α R : Type*} [Fintype α] [DecidableEq α]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (A B : Matrix α α R) {ε : R}
    (hA : ∀ i j, |A i j| ≤ 1) (hB : ∀ i j, |B i j| ≤ 1) (hd : ∀ i j, |A i j - B i j| ≤ ε) :
    |A.permanent - B.permanent| ≤ ((Fintype.card α).factorial : R) * (Fintype.card α : R) * ε := by
  rw [Matrix.permanent, Matrix.permanent, ← Finset.sum_sub_distrib]
  have hbound := Finset.abs_sum_le_card_mul (Finset.univ : Finset (Equiv.Perm α))
    (f := fun σ => ∏ i, A (σ i) i - ∏ i, B (σ i) i) (A := (Fintype.card α : R) * ε)
    fun σ _ => by
      simpa only [Finset.card_univ] using
        abs_prod_sub_prod_le Finset.univ (fun i => A (σ i) i) (fun i => B (σ i) i)
          (fun i _ => hA (σ i) i) (fun i _ => hB (σ i) i) (fun i _ => hd (σ i) i)
  simpa only [Finset.card_univ, Fintype.card_perm, mul_assoc] using hbound

end Matrix
