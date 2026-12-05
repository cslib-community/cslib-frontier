/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.StrassenRank
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Flattening
import CslibFrontier.Foundations.LinearAlgebra.Tensor.RestrictScalars
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Specialization
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The matrix multiplication exponent under change of field

A strict saving in the exponent over any field specializes to a strict saving over some finite
field. This gives [OpenAI][OpenAI2026MatrixExponentNineFourths], §2.3, Lemma 2.5, for the native
division-free formal circuit exponent and any real threshold. The finite-field lower bound at
`9 / 4` in Proposition 2.3 is a separate result.

For any field extension `L/K` the two exponents agree. A rank saving descends to a finite
extension, and taking tensor powers there absorbs the fixed cost of restriction of scalars.
The formal release of [OpenAI][OpenAI2026MatrixExponentNineFourths] proves `omega_extension`
in `OAI.LinearAlgebra.MatrixExponent.FieldExtension` (commit `3344da5999`, line 126).
Its circuits start with free field constants and may divide by nonzero rational functions.
Here additions, multiplications and constant gates each cost one, and the output must agree
with matrix multiplication as a polynomial identity. Both exponent proofs use the strict
rank criterion. The two-input expansion is `descendWeighted` in the release's `Descent` module.

Consequently fields of the same characteristic have the same exponent, and a strict saving over
any nontrivial commutative ring occurs over some prime field of positive characteristic.

## Main results

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.exists_finite_field_of_omega_lt`
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.le_omega_of_forall_finite_field`
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.omega_eq_of_algebra`
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.omega_eq_of_charP`
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.exists_prime_field_of_omega_lt`
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

open Cslib.Tensor

/-- **Finite specialization** ([OpenAI][OpenAI2026MatrixExponentNineFourths], §2.3,
Lemma 2.5, at `τ = 9 / 4`). A single strict rank saving for square matrix multiplication
specializes to a finite field. Here `omega` counts all gates of division-free formal circuits.
The argument works over every nontrivial commutative ring and at any real threshold. -/
theorem exists_finite_field_of_omega_lt {R : Type*} [CommRing R] [Nontrivial R] {τ : ℝ}
    (h : omega R < τ) : ∃ (k : Type) (_ : Field k) (_ : Finite k), omega k < τ := by
  obtain ⟨n, r, hn, hr, hτ⟩ := (omega_lt_iff_exists_rank R).mp h
  obtain ⟨k, _, _, hk⟩ := Rank.exists_finite_field (R := R) (mm n n n : Tensor ℤ _ _ _)
    (by rwa [map_mm])
  exact ⟨k, inferInstance, inferInstance, (omega_lt_iff_exists_rank k).mpr
    ⟨n, r, hn, by simpa only [map_mm] using hk, hτ⟩⟩

/-- A lower bound for the exponent over every finite field holds over every nontrivial
commutative ring. -/
theorem le_omega_of_forall_finite_field {τ : ℝ}
    (h : ∀ (k : Type) [Field k] [Finite k], τ ≤ omega k)
    (R : Type*) [CommRing R] [Nontrivial R] : τ ≤ omega R := by
  by_contra! hR
  obtain ⟨k, _, _, hk⟩ := exists_finite_field_of_omega_lt hR
  exact hk.not_ge (h k)

/-- The square matrix multiplication exponent is invariant under any field extension.
The circuit outputs are formal polynomial identities, including over finite fields. -/
theorem omega_eq_of_algebra (K L : Type*) [Field K] [Field L] [Algebra K L] :
    omega L = omega K := by
  apply le_antisymm
  · rw [omega_eq_rankExponent, omega_eq_rankExponent]
    refine rankExponent_le_of_rank fun n r hr => ?_
    simpa only [map_mm] using hr.map (algebraMap K L)
  · by_contra! h
    obtain ⟨n, r, hn, hr, hs⟩ := (omega_lt_iff_exists_rank L).mp h
    obtain ⟨E, _, _, _, hE⟩ := Rank.exists_finite_extension K (mm n n n : Tensor K _ _ _)
      (r := r) (L := L) (by rwa [map_mm])
    rw [map_mm] at hE
    have hrpos : (0 : ℝ) < r := by
      exact_mod_cast (Nat.mul_pos (by lia : 0 < n) (by lia : 0 < n)).trans_le
        (mul_self_le_of_rank_mm hr)
    have hratio := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hrpos).mpr hs)
    obtain ⟨m, hm, hbig⟩ := ((Filter.eventually_ge_atTop 1).and
      (hratio.eventually_gt_atTop ((Module.finrank K E : ℝ) ^ 2))).exists
    have hpow := Rank.of_isRestriction (isRestriction_mm_pow_tpow n m) (hE.tpow m)
    have hdesc := Rank.restrictScalars (K := K) (L := E) (T := mm (n ^ m) (n ^ m) (n ^ m))
      (by simpa only [map_mm] using hpow)
    apply (lt_irrefl (omega K)) ((omega_lt_iff_exists_rank K).mpr ⟨_, _, ?_, hdesc, ?_⟩)
    · exact hn.trans (by simpa using pow_le_pow_right₀ (by lia : 1 ≤ n) hm)
    · rw [div_pow, lt_div_iff₀ (pow_pos hrpos m)] at hbig
      push_cast
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg n), mul_comm (m : ℝ),
        Real.rpow_mul_natCast (Nat.cast_nonneg n), mul_comm]
      exact hbig

/-- The square matrix multiplication exponent depends only on the characteristic of a field. -/
theorem omega_eq_of_charP (K L : Type*) [Field K] [Field L] (p : ℕ) [CharP K p] [CharP L p] :
    omega K = omega L := by
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · have : Fact p.Prime := ⟨hp⟩
    let _ := ZMod.algebra K p
    let _ := ZMod.algebra L p
    exact (omega_eq_of_algebra (ZMod p) K).trans (omega_eq_of_algebra (ZMod p) L).symm
  · have := CharP.charP_to_charZero K
    have := CharP.charP_to_charZero L
    exact (omega_eq_of_algebra ℚ K).trans (omega_eq_of_algebra ℚ L).symm

/-- A strict saving in the formal circuit exponent over any nontrivial commutative ring is
achieved over some prime field of positive characteristic. The side length of a rank witness
may change. This is `prime_specialization` in `OAI.LinearAlgebra.MatrixExponent.PrimeFields` in
[OpenAI][OpenAI2026MatrixExponentNineFourths], generalized to rings. -/
theorem exists_prime_field_of_omega_lt {R : Type*} [CommRing R] [Nontrivial R] {τ : ℝ}
    (h : omega R < τ) : ∃ (p : ℕ) (_ : Fact p.Prime), omega (ZMod p) < τ := by
  obtain ⟨k, _, _, hk⟩ := exists_finite_field_of_omega_lt h
  let p := ringChar k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  exact ⟨p, inferInstance, (omega_eq_of_charP k (ZMod p) p) ▸ hk⟩

end Cslib.Circuits.Arithmetic.MatrixMultiplication
