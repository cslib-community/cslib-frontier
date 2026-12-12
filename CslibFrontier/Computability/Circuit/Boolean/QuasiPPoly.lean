/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.Quasipolynomial

/-!
# Quasipolynomial-size non-uniform De Morgan circuits (`QP/poly`)

This lightweight module defines non-uniform quasipolynomial-size De Morgan circuit classes
(`Cslib.Circuits.Boolean.QuasiPPoly` and `QuasiPPolyOn`) mirroring
`CslibFrontier.Computability.Circuit.Boolean.PPoly`, so downstream circuit-lower-bound and
complexity modules can import `QP/poly` without pulling in Merlin–Arthur or `EXPSPACE` machinery.

## Main definitions

* `Cslib.Circuits.Boolean.QuasiPPoly`: languages over `Bool` with De Morgan circuits of size
  `c * 2 ^ ((Nat.log 2 (n + 2)) ^ k)`.
* `Cslib.Circuits.Boolean.QuasiPPolyOn`: decision problems with quasipolynomial-size circuits
  under an encoding `enc`.

## Main results

* `Cslib.Circuits.Boolean.PPoly_subset_QuasiPPoly`,
  `Cslib.Circuits.Boolean.PPolyOn_subset_QuasiPPolyOn`: `P/poly ⊆ QP/poly`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 6.1][AroraBarak09]
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM

/-- **Quasipolynomial-size non-uniform De Morgan circuits (`QP/poly`)**: languages over `Bool`
decided at every input length `n` by De Morgan circuits of size at most
`c * 2 ^ ((Nat.log 2 (n + 2)) ^ k)` for constants `c k : ℕ`. -/
@[expose] def QuasiPPoly : Set (Language Bool) :=
  {L | ∃ c k : ℕ, L ∈ SIZE fun n => c * 2 ^ (Nat.log 2 (n + 2)) ^ k}

/-- **Problems with quasipolynomial-size circuits (`QP/poly`)** under an encoding `enc`. -/
@[expose] def QuasiPPolyOn {α : Type*} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ L ∈ QuasiPPoly, ∀ a, a ∈ A ↔ enc a ∈ L}

/-- Over bitstrings (`encBits`), membership in `QuasiPPolyOn encBits` is `QuasiPPoly`. -/
@[simp] theorem mem_QuasiPPolyOn_encBits_iff {A : Language Bool} :
    (A : Set (List Bool)) ∈ QuasiPPolyOn encBits ↔ A ∈ QuasiPPoly :=
  ⟨fun ⟨L, hL, h⟩ => (Language.ext fun w => h w : A = L) ▸ hL,
    fun hA => ⟨A, hA, fun _ => Iff.rfl⟩⟩

/-- **`P/poly ⊆ QP/poly`**: polynomial-size circuits are quasipolynomial-size circuits. -/
theorem PPoly_subset_QuasiPPoly : PPoly ⊆ QuasiPPoly := by
  intro L hL
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.1 (mem_PPoly.1 hL)
  obtain ⟨C, hC⟩ := exists_mul_two_pow_log_pow_ge c (2 * d) 1
  refine ⟨C, 2, fun n => (hcd n).trans ?_⟩
  have hpow : (n + 1) ^ d ≤ 2 ^ (2 * d * (Nat.log 2 (n + 2)) ^ 1) := by
    simpa only [pow_one] using succ_pow_le_two_pow_two_mul_log n d
  exact (Nat.mul_le_mul_left c hpow).trans (hC n)

/-- **`PPolyOn enc ⊆ QuasiPPolyOn enc`**. -/
theorem PPolyOn_subset_QuasiPPolyOn {α : Type*} {enc : α ↪ List Bool} :
    PPolyOn enc ⊆ QuasiPPolyOn enc :=
  fun _ ⟨L, hL, h⟩ => ⟨L, PPoly_subset_QuasiPPoly hL, h⟩

end Cslib.Circuits.Boolean
