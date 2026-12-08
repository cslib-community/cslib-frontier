/-
Copyright (c) 2026 Edward Lockhart, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Monotone two-dimensional prefix-supremum envelope

This module defines `Cslib.rectSup`, the supremum of a two-parameter function `f : ℕ → ℕ → ℕ`
over the finite rectangle `[0, M] × [0, T]`, together with its pointwise upper bound
(`Cslib.le_rectSup`) and monotonicity in both rectangle bounds (`Cslib.rectSup_mono`). Both
`CslibFrontier.Computability.Circuit.Arithmetic.Parameterized.VFPT` and concrete polynomial
runtime envelopes share this definition without widening the circuit library's import closure.

## Main definitions

* `Cslib.rectSup`: upper bound of `f n' k'` over `n' ≤ M` and `k' ≤ T`.

## Main results

* `Cslib.le_rectSup`: `f n' k' ≤ rectSup f M T` whenever `n' ≤ M` and `k' ≤ T`.
* `Cslib.rectSup_mono`: monotonicity of `rectSup f` in both rectangle bounds.
-/

public section

namespace Cslib

/-- Upper bound of `f n' k'` over the rectangle `n' ≤ M` and `k' ≤ T`. -/
@[expose] def rectSup (f : ℕ → ℕ → ℕ) (M T : ℕ) : ℕ :=
  (Finset.range (T + 1)).sup fun k' => (Finset.range (M + 1)).sup fun n' => f n' k'

/-- `f n' k'` is bounded by `rectSup f M T` whenever `n' ≤ M` and `k' ≤ T`. -/
theorem le_rectSup (f : ℕ → ℕ → ℕ) {n' M k' T : ℕ} (hn : n' ≤ M) (hk : k' ≤ T) :
    f n' k' ≤ rectSup f M T := by
  refine le_trans ?_ (Finset.le_sup
    (f := fun k => (Finset.range (M + 1)).sup fun n => f n k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  exact Finset.le_sup (f := fun n => f n k') (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

/-- `rectSup f` is monotone in both rectangle bounds. -/
theorem rectSup_mono (f : ℕ → ℕ → ℕ) {M₁ M₂ T₁ T₂ : ℕ} (hM : M₁ ≤ M₂) (hT : T₁ ≤ T₂) :
    rectSup f M₁ T₁ ≤ rectSup f M₂ T₂ := by
  refine Finset.sup_le fun k' hk' => Finset.sup_le fun n' hn' => ?_
  exact le_rectSup f (Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn')) hM)
    (Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk')) hT)

end Cslib
