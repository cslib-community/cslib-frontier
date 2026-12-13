/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.LWE.Module

/-!
# Shared Rank-1 Zero-Secret / Modulus-2 Nonvacuity Helpers

Shared test helpers for the BFV and BGV circular-security failing-instance tests at
`d = 1, q = 2`:

1. `zeroRank1Law`: point-mass zero secret/error family on `Fin 1 → Fin 1 → ZMod 2`.
2. `zeroSecret_sample_eq_zero`: scalar zero-secret, zero-error Module-LWE sample evaluation.
3. `uniform_rank1_mod2_prob_half`: uniform `(1 × 1)` pair probability `2⁻¹` for any Boolean
   predicate holding on 2 of the 4 elements.
-/

public section

namespace CslibFrontierTests.Crypto

open Cslib Cslib.Crypto Probability

/-- Point-mass zero secret/error law on `Fin 1 → Fin 1 → ZMod 2`. -/
@[expose] noncomputable def zeroRank1Law : ℕ → PMF (Fin 1 → Fin 1 → ZMod 2) :=
  fun _ => PMF.pure 0

/-- Any `(1 × 1)` Module-LWE sample over `ZMod 2` with zero secret and zero error is zero. -/
theorem zeroSecret_sample_eq_zero (A : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2)) :
    ModuleLWE.sample A (0 : Fin 1 → Fin 1 → ZMod 2) 0 = 0 := by
  ext i j
  simp [ModuleLWE.sample]

/-- A uniform draw over rank-1 `(1 × 1)` Module-LWE pairs modulo `2` satisfies any balanced
two-of-four Boolean predicate with probability `2⁻¹`. -/
theorem uniform_rank1_mod2_prob_half
    (pred : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2) × (Fin 1 → Fin 1 → ZMod 2) → Bool)
    (hcard : (Finset.univ.filter fun p => pred p = true).card = 2) :
    ((PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2) × (Fin 1 → Fin 1 → ZMod 2))).bind
        fun p => PMF.pure (pred p)) true = 2⁻¹ := by
  simp only [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  rw [← Finset.mul_sum]
  have htotal :
      Fintype.card (Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2) × (Fin 1 → Fin 1 → ZMod 2)) = 4 := by
    decide
  have hsum :
      (∑ p : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2) × (Fin 1 → Fin 1 → ZMod 2),
        PMF.pure (pred p) true) = 2 := by
    have h1 :
        (∑ p : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2) × (Fin 1 → Fin 1 → ZMod 2),
          PMF.pure (pred p) true) =
        ∑ p : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 2) × (Fin 1 → Fin 1 → ZMod 2),
          if pred p = true then (1 : ENNReal) else 0 :=
      Finset.sum_congr rfl fun p _ => by
        rw [PMF.pure_apply]
        cases pred p <;> simp
    rw [h1, Finset.sum_boole]
    exact_mod_cast hcard
  rw [htotal, hsum, Nat.cast_ofNat, show (4 : ENNReal) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)), mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by simp), mul_one]

end CslibFrontierTests.Crypto
