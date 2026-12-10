/-
Copyright (c) 2026 Edward Lockhart, Christian Reitwiessner, Vincent Liew. All rights reserved.
Copyright (c) 2026 Anthropic, PBC, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Christian Reitwiessner, Vincent Liew, Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
import CslibFrontier.Computability.Circuit.Arithmetic.Parameterized.VFPT
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.Preorder
import CslibFrontier.Foundations.Data.Matrix.HamiltonianCycle
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Fin

/-! # Tests for parameterized Valiant classes `VFPT`/`VW[t]`, Hamiltonian cycle boundaries, and
parse-table preorder verification -/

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

namespace CslibFrontierTests.HamiltonianCycle

open Cslib.Circuits.Arithmetic MvPolynomial

/-- On one vertex, the Hamiltonian cycle is the loop. -/
example (M : Matrix (Fin 1) (Fin 1) ℚ) : M.hamiltonianCycleSum = M 0 0 := by
  rw [Matrix.hamiltonianCycleSum_eq_sum_orders, Finset.sum_eq_single_of_mem 1 (by simp)
    fun π _ h => absurd (Equiv.ext fun i => Fin.ext (by omega)) h]
  simp

/-- On two vertices, the identity is not a Hamiltonian cycle. -/
example (M : Matrix (Fin 2) (Fin 2) ℚ) : M.hamiltonianCycleSum = M 0 1 * M 1 0 := by
  rw [Matrix.hamiltonianCycleSum_eq_sum_orders, Finset.sum_eq_single_of_mem 1 (by simp)]
  · simp [Fin.prod_univ_two]
  · intro π hπ h
    refine absurd (Equiv.ext fun i => ?_) h
    have h0 : π 0 = 0 := (Finset.mem_filter.1 hπ).2
    fin_cases i
    · exact h0
    · have h1 : π 1 ≠ 0 := fun h1 => absurd (π.injective (h1.trans h0.symm)) (by decide)
      have := (π 1).isLt
      rw [Ne, Fin.ext_iff] at h1
      exact Fin.ext (by simp at h1 ⊢; omega)

/-- No polynomial is computed within zero nodes. -/
example (P : MvPolynomial (Fin 2) ℚ) : ¬ ComputedWithin P 0 := fun h => by
  simpa using h.pos

end CslibFrontierTests.HamiltonianCycle

namespace CslibFrontierTests.ParseTablePreorder

open Cslib.Circuits.Arithmetic.ParseTable

example :
    let root : Param 1 1 2 := .inr (1, 2, 1, 0, 1)
    let leftLeaf : Param 1 1 2 := .inl (0, 0)
    let rightLeaf : Param 1 1 2 := .inl (1, 0)
    scan [⟨2, 1⟩] [root, leftLeaf, rightLeaf] = some [] ∧
      scan [⟨2, 1⟩] [root, rightLeaf, leftLeaf] = none := by
  decide

end CslibFrontierTests.ParseTablePreorder
