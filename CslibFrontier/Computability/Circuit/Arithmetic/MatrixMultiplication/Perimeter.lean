/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.WireExponent
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.StrassenRank
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.MatrixMultiplication

/-!
# The spectral perimeter lower bound for the matrix multiplication exponent

At three sites, let `P` be the sum of the three wire prices per bit and `D` the price per bit
of one label shared by all three. Then `P ≤ omega K * D`. For positive `D`, division gives
the ratio lower bound in [OpenAI][OpenAI2026MatrixExponentNineFourths], §1.3, p. 3, following
the displayed perimeter inequality.

The rates here are base-two logarithms of spectral values at binary wires and binary shared
labels. Changing their common price scale preserves the inequality. The paper uses additive
spectral points and formal circuits with division. Here spectral points are multiplicative and
subadditive under covers, and `omega` counts the gates of division-free formal circuits.
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

/-- The perimeter of three sites is at most the matrix multiplication exponent times the
shared-label rate. This includes coincident sites and zero shared-label rate. -/
theorem perimeter_le_omega_mul_unitExponent {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    (F : PartyTensor.SpectralPoint K I) (a b c : I) :
    F.wireExponent a c + F.wireExponent a b + F.wireExponent b c ≤
      omega K * F.unitExponent ![a, b, c] := by
  have : Nonempty I := ⟨a⟩
  let D := F.unitExponent ![a, b, c]
  -- Every exponent strictly above the infimum has a finite rank witness.
  apply ge_of_tendsto (x := nhdsWithin (omega K) (Set.Ioi (omega K)))
    (continuous_id.mul_const D).continuousWithinAt
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  obtain ⟨n, r, hn, hr, hcost⟩ := (omega_lt_iff_exists_rank K).mp hτ
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast hn
  have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
  apply (Real.rpow_le_rpow_left_iff hn₁).mp
  rw [Real.rpow_mul (zero_lt_one.trans hn₁).le]
  have hP := F.wireProduct_le_of_rank_mm a b c hn₀ hn₀ hn₀ hr
  rw [← Real.rpow_add (zero_lt_one.trans hn₁), ← Real.rpow_add (zero_lt_one.trans hn₁)] at hP
  exact hP.trans (Real.rpow_le_rpow (Nat.cast_nonneg r) hcost.le (F.unitExponent_nonneg _))

end Cslib.Circuits.Arithmetic.MatrixMultiplication
