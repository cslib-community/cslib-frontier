/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Program
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Cslib.Computability.Circuit.Boolean.Complexity
import CslibFrontier.Computability.Circuit.Boolean.Combinators
import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Evaluation
import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Isolation
import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Masked
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.GCongr
import CslibFrontier.Foundations.Data.ZMod.Two
import Mathlib.Order.Interval.Finset.Nat

/-!
# Exact Boolean circuits for existential projection

A fixed collection of points and affine maps works simultaneously for every ordinary
input. A point test is inexpensive and a parity test can isolate one accepting witness.
The tests are combined by ordinary disjunction, so a failure to isolate on other maps
cannot cause a false negative. On an empty fiber every test necessarily returns zero.

`ProductProgram.complexity_project_le` leaves the cutoff and the point budget free.
It applies even when the ordinary dimension is much smaller than twice the number of
products. The condition on the two subset counts is vacuous if there are too few
witness bits for a parity test.
-/

public section

namespace Cslib.Circuits.Boolean.WitnessProjection

open BitString Finset

local notation "F" => ZMod 2

variable {n r k t b : ℕ}

private theorem exists_of_parity {α : Type*} [Fintype α] (f : α → F)
    (h : ∑ i, f i = 1) : ∃ i, f i = 1 := by
  by_contra! hnone
  have hz : ∀ i, f i = 0 := fun i => ZMod.ne_one_iff_eq_zero.mp (hnone i)
  simp [hz] at h

private theorem complexity_tests_le (V : (Fin n → Bool) → (Fin r → F) → F)
    {p c : ℕ} (hp : ∀ v, complexity interpretation (single fun x => decide (V x v = 1)) ≤ p)
    (hc : ∀ d, t ≤ d → d ≤ r → ∀ h : (Fin d → F) →ᵃ[F] (Fin r → F),
      complexity interpretation (single fun x => decide ((∑ u, V x (h u)) = 1)) ≤ c) :
    complexity interpretation (single fun x => decide (∃ v, V x v = 1)) ≤
      (8 * (n + 1) * 2 ^ t * (p + 1) + 1) +
        ((r + 1) * (16 * (n + 1) * (c + 1) + 1 + 1) + 1) + 1 := by
  classical
  obtain ⟨points, H, hP, hH, hit⟩ := exists_isolating_tests (t := t)
    (show Fintype.card (Fin n → Bool) ≤ 2 ^ n by simp) V
  let point := fun v x => decide (V x v = 1)
  let test (d : ℕ) (h : (Fin d → F) →ᵃ[F] (Fin r → F)) (x : Fin n → Bool) :=
    decide ((∑ u, V x (h u)) = 1)
  let anyPoint := fun x => decide (∃ v ∈ points, point v x = true)
  let group := fun d x => decide (∃ h ∈ H d, test d h x = true)
  let anyTest := fun x => decide (∃ d ∈ Icc t r, group d x = true)
  have he : (fun x => decide (∃ v, V x v = 1)) = fun x => anyPoint x || anyTest x := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, anyPoint, anyTest, group, point, test, decide_eq_true_eq, mem_Icc]
    constructor
    · intro hx
      rcases hit x hx with hp' | ⟨d, hd, hr, h, hh, hv, _⟩
      · exact Or.inl hp'
      · exact Or.inr ⟨d, ⟨hd, hr⟩, h, hh, hv⟩
    · rintro (⟨v, _, hv⟩ | ⟨d, _, h, _, hv⟩)
      · exact ⟨v, hv⟩
      · obtain ⟨u, hu⟩ := exists_of_parity (fun u => V x (h u)) hv
        exact ⟨h u, hu⟩
  have hg (d : ℕ) (hd : d ∈ Icc t r) :
      complexity interpretation (single (group d)) ≤ 16 * (n + 1) * (c + 1) + 1 := by
    obtain ⟨ht, hr⟩ := mem_Icc.mp hd
    exact (complexity_decide_exists_mem_le (H d) (test d) (fun h _ => hc d ht hr h)).trans
      (Nat.add_le_add (Nat.mul_le_mul_right _ (hH d)) le_rfl)
  rw [he]
  refine (complexity_or_le anyPoint anyTest).trans (Nat.add_le_add (Nat.add_le_add ?_ ?_) le_rfl)
  · exact (complexity_decide_exists_mem_le points point (fun v _ => hp v)).trans
      (Nat.add_le_add (Nat.mul_le_mul_right _ hP) le_rfl)
  · refine (complexity_decide_exists_mem_le (Icc t r) group hg).trans ?_
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by rw [Nat.card_Icc]; omega)) le_rfl

/-- Size of a projection on `n` ordinary bits and `r` witness bits with `k` products.
The two exponential quantities are `2 ^ t` for point tests and `b` for parity synthesis. -/
@[expose] def projectionCost (n r k t b : ℕ) : ℕ :=
  let p := k * ((n + k + 1) * 14 + 1) + (n + k + 1) * 7
  let c := b * ((k + 1) * ((n + 1) * 7 + 1) + 5 + (n + 6)) + 5
  (8 * (n + 1) * 2 ^ t * (p + 1) + 1) +
    ((r + 1) * (16 * (n + 1) * (c + 1) + 1 + 1) + 1) + 1

/-- Upper bounds on both input dimensions suffice for charging a normalized program. -/
theorem projectionCost_mono {n' r' : ℕ} (hn : n ≤ n') (hr : r ≤ r') :
    projectionCost n r k t b ≤ projectionCost n' r' k t b := by
  unfold projectionCost
  dsimp only
  gcongr

/-- Eliminate all witness bits in an affine input map to an ordered product program.
The free parameter `j` trades the number of explicit terms against the residual degree. -/
theorem ProductProgram.complexity_project_le {X : Type*} [AddCommGroup X] [Module F X]
    (P : ProductProgram X k) (a : (Fin n → F) × (Fin r → F) →ᵃ[F] X)
    (t j b : ℕ) (hb : t ≤ r → #{J : Finset (Fin k) | #J ≤ j} +
        #{S : Finset (Fin n) | #S ≤ k + 1 - t - j} ≤ b) :
    complexity interpretation (single fun x : Fin n → Bool =>
      decide (∃ v, P.eval (a ((fun i => bitVal F (x i)), v)) = 1)) ≤
      projectionCost n r k t b := by
  let V := fun (x : Fin n → Bool) v => P.eval (a ((fun i => bitVal F (x i)), v))
  unfold projectionCost
  apply complexity_tests_le V
  · intro v
    exact P.complexity_eval_le (a.comp ((AffineMap.id F _).prod (AffineMap.const F _ v)))
  · intro d ht hr h
    exact (P.complexity_masked_le (a.comp ((AffineMap.id F _).prodMap h)) j).trans
      (parityCost_le ht (hb (ht.trans hr)))

end Cslib.Circuits.Boolean.WitnessProjection
