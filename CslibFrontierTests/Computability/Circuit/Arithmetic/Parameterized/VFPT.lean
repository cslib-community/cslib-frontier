/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Arithmetic.Parameterized.VFPT
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-! # Tests for parameterized Valiant's classes `VFPT` and `VW[t]` -/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.Parameterized.VFPT

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-- `2 ^ k * (n + 1) ^ 2` is fpt-bounded (exponential dependence on `k`, polynomial on `n`). -/
example : FptBounded (fun n k => 2 ^ k * (n + 1) ^ 2) :=
  (FptBounded.of_param (fun k => 2 ^ k)).mul
    ((FptBounded.add (FptBounded.of_poly PolynomiallyBounded.id) (FptBounded.const 1)).pow 2)

/-- `n ^ k` is not fpt-bounded: no `a k * b n` with polynomially bounded `b` dominates `n ^ k`. -/
example : ¬ FptBounded (fun n k => n ^ k) := by
  rintro ⟨a, b, hb, hab⟩
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.1 hb
  have hle : ∀ n : ℕ, n ^ (d + 1) ≤ a (d + 1) * (c * (n + 1) ^ d) := fun n =>
    (hab n (d + 1)).trans (Nat.mul_le_mul_left _ (hcd n))
  let M := a (d + 1) * c * 2 ^ d + 1
  have h1 : (M + 1) ^ d ≤ 2 ^ d * M ^ d := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) d
  have h2 : M ^ (d + 1) ≤ a (d + 1) * c * 2 ^ d * M ^ d :=
    calc M ^ (d + 1) ≤ a (d + 1) * (c * (M + 1) ^ d) := hle M
      _ ≤ a (d + 1) * (c * (2 ^ d * M ^ d)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
      _ = a (d + 1) * c * 2 ^ d * M ^ d := by ring
  have hMpos : 0 < M ^ d := Nat.pow_pos (by positivity)
  rw [Nat.pow_succ'] at h2
  have : M ≤ a (d + 1) * c * 2 ^ d := Nat.le_of_mul_le_mul_right h2 hMpos
  omega

/-- Concrete family `f_{n, k}(X_0) = X_0` in `VFPTDeg ℚ`, hence in `VWDeg ℚ 0` and `VWDeg ℚ 1`. -/
private noncomputable def linearVarFamily : ParamPolynomialFamily ℚ where
  vars _ := 1
  poly _ _ := X 0

example : linearVarFamily ∈ VWDeg ℚ 1 := by
  refine VWDeg_subset_VWDeg_succ 0 ?_
  rw [← VFPTDeg_eq_VWDeg_zero]
  have hdeg : linearVarFamily.IsDegreeParameterized := by
    refine ⟨fun _ => X (0 : Fin 1), fun _ => 1,
      ⟨PolynomiallyBounded.const 1, (PolynomiallyBounded.const 1).mono_of_le
        fun _ => totalDegree_X_le (R := ℚ) (0 : Fin 1)⟩, fun _ _ => ?_⟩
    change (X 0 : MvPolynomial (Fin 1) ℚ) = (X 0 : MvPolynomial (Fin 1) ℚ).homogeneousComponent 1
    simp [homogeneousComponent_of_mem (isHomogeneous_X ℚ (0 : Fin 1))]
  refine ⟨?_, hdeg⟩
  rw [mem_VFPT_iff_computedWithin]
  exact ⟨hdeg.isParamPFamily, fun _ _ => 1, FptBounded.const 1,
    fun _ _ => computedWithin_X (0 : Fin 1)⟩

/-- Concrete weight-`k` vector count: `⟨3, 2⟩` has `3` vectors. -/
example : (weightKVectors 3 2).card = 3 := by decide

end CslibFrontierTests.Computability.Circuit.Arithmetic.Parameterized.VFPT
