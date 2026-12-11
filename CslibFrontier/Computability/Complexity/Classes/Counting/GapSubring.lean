/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Tactic.Ring

/-!
# Gap subring of a counting subsemiring

Given any subsemiring `S` of `ℕ`-valued functions `α → ℕ`, the set `gapSet S` of pointwise integer
differences `f₁ - f₂` forms a subring of `α → ℤ` (`gapSubring S`), and every element admits a
nonnegative representative in `S` modulo any fixed positive integer `k`
(`exists_emod_of_mem_gapSet`). This shares the algebraic closure layer across `GapP`,
`GapPWithOracle`, and `GapL` [Fenner, Fortnow and Kurtz][FennerFortnowKurtz1994].

## Main definitions

* `Cslib.Complexity.gapSet`: pointwise integer differences of functions in `S : Set (α → ℕ)`.
* `Cslib.Complexity.gapSubring`: `gapSet S` bundled as a `Subring (α → ℤ)` for a subsemiring `S`.

## Main results

* `Cslib.Complexity.exists_emod_of_mem_gapSet`: nonnegative representative in `S` modulo `k > 0`.

## References

* [S. Fenner, L. Fortnow, S. Kurtz, *Gap-definable counting classes*][FennerFortnowKurtz1994].
-/

public section

namespace Cslib.Complexity

/-- Pointwise integer differences of two `ℕ`-valued functions drawn from `S`. -/
@[expose] def gapSet {α : Type*} (S : Set (α → ℕ)) : Set (α → ℤ) :=
  {g | ∃ f₁ ∈ S, ∃ f₂ ∈ S, ∀ a, g a = (f₁ a : ℤ) - (f₂ a : ℤ)}

/-- The gap closure of a subsemiring `S` of `α → ℕ` as a subring of `α → ℤ`. -/
@[expose] def gapSubring {α : Type*} (S : Subsemiring (α → ℕ)) : Subring (α → ℤ) where
  carrier := gapSet (S : Set (α → ℕ))
  zero_mem' := ⟨0, S.zero_mem, 0, S.zero_mem, fun _ => by simp⟩
  one_mem' := ⟨1, S.one_mem, 0, S.zero_mem, fun _ => by simp⟩
  neg_mem' := fun ⟨f₁, h₁, f₂, h₂, hg⟩ =>
    ⟨f₂, h₂, f₁, h₁, fun a => by rw [Pi.neg_apply, hg a, neg_sub]⟩
  add_mem' := fun ⟨f₁, h₁, f₂, h₂, hg₁⟩ ⟨f₃, h₃, f₄, h₄, hg₂⟩ =>
    ⟨f₁ + f₃, S.add_mem h₁ h₃, f₂ + f₄, S.add_mem h₂ h₄, fun a => by
      simp only [Pi.add_apply, hg₁ a, hg₂ a, Nat.cast_add]
      ring⟩
  mul_mem' := fun ⟨f₁, h₁, f₂, h₂, hg₁⟩ ⟨f₃, h₃, f₄, h₄, hg₂⟩ =>
    ⟨f₁ * f₃ + f₂ * f₄, S.add_mem (S.mul_mem h₁ h₃) (S.mul_mem h₂ h₄),
      f₁ * f₄ + f₂ * f₃, S.add_mem (S.mul_mem h₁ h₄) (S.mul_mem h₂ h₃), fun a => by
        simp only [Pi.mul_apply, Pi.add_apply, hg₁ a, hg₂ a, Nat.cast_add, Nat.cast_mul]
        ring⟩

/-- For any positive modulus `k`, every difference `g ∈ gapSet S` agrees modulo `k` with an element
of `S`, namely `f₁ + (k - 1) • f₂`. -/
theorem exists_emod_of_mem_gapSet {α : Type*} (S : Subsemiring (α → ℕ)) {g : α → ℤ} {k : ℕ}
    (hg : g ∈ gapSet (S : Set (α → ℕ))) (hk : 0 < k) :
    ∃ f ∈ S, ∀ a, (f a : ℤ) % k = g a % k := by
  obtain ⟨f₁, h₁, f₂, h₂, hg⟩ := hg
  refine ⟨f₁ + (k - 1) • f₂, S.add_mem h₁ (nsmul_mem h₂ (k - 1)), fun a => ?_⟩
  have heq : ((f₁ a + (k - 1) * f₂ a : ℕ) : ℤ) = (f₁ a : ℤ) - f₂ a + k * f₂ a := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one]
    ring
  change ((f₁ a + (k - 1) * f₂ a : ℕ) : ℤ) % k = g a % k
  rw [heq, hg a, Int.add_mul_emod_self_left]

end Cslib.Complexity
