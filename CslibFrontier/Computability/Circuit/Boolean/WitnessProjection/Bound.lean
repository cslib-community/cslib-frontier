/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Nondeterminism
public import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Projection
import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Offset
import CslibFrontier.Computability.Circuit.Boolean.WitnessProjection.Rate
import Mathlib.Algebra.Field.ZMod

/-!
# Compressing existential projection by the number of products

Suppose the verifier consists of an ordinary circuit with `N` outputs, an additive
linear witness input, and an ordered program with `k` products. Each factor is affine
in the program inputs and previous products. The number of ordinary inputs and the
number of witness bits are unrestricted.

* `complexity_existsGuess_le_of_products` charges the ordinary circuit once. For
  `N ≤ 2 * k + 1`, its additional cost is polynomial in `k + 1` times
  `2 ^ ⌈3679 * k / 5462⌉`. The dimension bound allows a separate offset for each
  of the two factors of every product and one for the final affine output.
* `ProductProgram.complexity_project_le_of_dim_le` improves the exponent to
  `2867 / 4351` if the ordinary dimension after normalization is at most `k`.

These are original, exact nonuniform De Morgan gate bounds. The first theorem takes
the factorization of the verifier as a hypothesis. It does not extract this factorization
from an arbitrary circuit or claim a running time for finding the compressed circuit.
-/

public section

namespace Cslib.Circuits.Boolean.WitnessProjection

open BitString Finset

local notation "F" => ZMod 2

private theorem budget_of_balance {n k t j b : ℕ}
    (h : 2 ^ t + #{S : Finset (Fin k) | #S ≤ j} + #{S : Finset (Fin n) | #S ≤ k + 1 - t - j} ≤ b) :
    #{J : Finset (Fin k) | #J ≤ j} + #{S : Finset (Fin n) | #S ≤ k - t - j} ≤ b := by
  have hsub : #{S : Finset (Fin n) | #S ≤ k - t - j} ≤
      #{S : Finset (Fin n) | #S ≤ k + 1 - t - j} :=
    card_le_card fun _ hs => mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hs).2; omega⟩
  rw [Nat.add_assoc] at h
  exact (Nat.add_le_add_left hsub _).trans ((Nat.le_add_left _ _).trans h)

/-- An ordered program with at most `2 * k + 1` independent inputs across the ordinary
and witness parts. The bound for the parity terms is needed only when `t ≤ r`. -/
theorem ProductProgram.complexity_project_le_of_total {X : Type*} [AddCommGroup X] [Module F X]
    {n r k : ℕ} (P : ProductProgram X k) (a : (Fin n → F) × (Fin r → F) →ᵃ[F] X)
    (hd : r + n ≤ 2 * k + 1) :
    let t := (3679 * k + 5461) / 5462
    complexity interpretation (single fun x : Fin n → Bool =>
      decide (∃ v, P.eval (a ((fun i => bitVal F (x i)), v)) = 1)) ≤
      projectionCost n r k t (15 * 2 ^ t) :=
  P.complexity_project_le a _ ((967 * k + 5461) / 5462) _
    fun ht => budget_of_balance (balance_le (k := k) (D := n) (by omega))

/-- When the ordinary dimension is at most the product count, the explicit terms and
the shared polynomial can use the same bound on the number of small subsets. -/
theorem ProductProgram.complexity_project_le_of_dim_le {X : Type*} [AddCommGroup X] [Module F X]
    {n r k : ℕ} (P : ProductProgram X k) (a : (Fin n → F) × (Fin r → F) →ᵃ[F] X)
    (hn : n ≤ k) :
    let t := (2867 * k + 4350) / 4351
    complexity interpretation (single fun x : Fin n → Bool =>
      decide (∃ v, P.eval (a ((fun i => bitVal F (x i)), v)) = 1)) ≤
      projectionCost n r k t (11 * 2 ^ t) :=
  P.complexity_project_le a _ ((742 * k + 4350) / 4351) _
    fun _ => budget_of_balance (balance_le_of_dim_le hn)

/-- Compress the disjunction over all guesses of a verifier with an ordinary offset
circuit `g`, a fixed linear witness map `M`, and `k` ordered products. The offset
is shared between all tests, including those for different mask dimensions. -/
theorem complexity_existsGuess_le_of_products {n m N k : ℕ} (f : BooleanFunction (n + m))
    (g : (Fin n → Bool) → Fin N → Bool) (P : ProductProgram (Fin N → F) k)
    (M : (Fin m → F) →ₗ[F] (Fin N → F)) (hN : N ≤ 2 * k + 1)
    (hf : ∀ x y, f (Fin.append x y) =
      decide (P.eval ((fun i => bitVal F (g x i)) + M (fun j => bitVal F (y j))) = 1)) :
    let t := (3679 * k + 5461) / 5462
    complexity interpretation (single (existsGuess (p := m) f)) ≤
      complexity interpretation g + (N * ((N + 1) * 7) + projectionCost N N k t (15 * 2 ^ t)) := by
  intro t
  refine complexity_existsGuess_of_offset_le f g P.eval M hf ?_
  intro r D h a
  exact (P.complexity_project_le_of_total a.toAffineMap (h.trans_le hN)).trans
    (projectionCost_mono (by omega) (by omega))

end Cslib.Circuits.Boolean.WitnessProjection
