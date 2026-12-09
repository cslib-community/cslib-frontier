/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.ShiftMixtureHellinger

/-!
# Randomly shifted Gaussian traces: coupling-bound clients

* A one-sample delay under a shift uniform on `16` of `32` positions, with two traces: every test
  has advantage at most `1/2`, whatever the signal (`delay_sixteen`).
* A spike of height `10` against its one-sample delay, with unit noise and two traces: the
  aligned-trace bound of the diagonal coupling is `√(1 - exp (-100))` under every shift law,
  above the `1/2` of `delay_sixteen` for the same spike. The Gaussian-floor bound of
  `Probability/ShiftMixture` is `10` there.
-/

set_option linter.privateModule false

namespace Cslib.Probability.ShiftMixtureHellingerTests

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **A strict gain.** A one-sample delay under a shift uniform on `16` positions: every test on
two traces has advantage at most `1/2`, whatever the signal `s`. -/
theorem delay_sixteen (s : Fin 32 → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {A : Set (Fin 2 → Fin 32 → ℝ)} (hA : MeasurableSet A) :
    |(Measure.pi fun _ : Fin 2 => gaussianMixture (uniformOn Set.univ)
          (fun (τ : Fin 16) k => s (k - Fin.castLE (by norm_num) τ)) v).real A -
        (Measure.pi fun _ : Fin 2 => gaussianMixture (uniformOn Set.univ)
          (fun (τ : Fin 16) k => s (k - Fin.castLE (by norm_num) τ - 1)) v).real A| ≤ 1 / 2 := by
  refine (abs_measureReal_pi_gaussianMixture_delay_sub_le (n := 15) (by norm_num) s hv
    hA).trans_eq ?_
  rw [show (2 : ℝ) * (2 : ℕ) * (1 / ((15 : ℕ) + 1)) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- The spike of height `10` at position `0`. -/
private noncomputable def spike : Fin 32 → ℝ := Pi.single 0 10

/-- **The spike.** With unit noise and two traces, the coupling of `delay_sixteen` gives `1/2`
for the spike against its one-sample delay, while the diagonal coupling gives
`√(1 - exp (-100))` under every shift law (the delayed spike is the spike at position `1`), and
`1/2 < √(1 - exp (-100))`. -/
example (π : Measure (Fin 32)) [IsProbabilityMeasure π] {A : Set (Fin 2 → Fin 32 → ℝ)}
    (hA : MeasurableSet A) :
    |(Measure.pi fun _ : Fin 2 => gaussianMixture (uniformOn Set.univ)
          (fun (τ : Fin 16) k => spike (k - Fin.castLE (by norm_num) τ)) 1).real A -
        (Measure.pi fun _ : Fin 2 => gaussianMixture (uniformOn Set.univ)
          (fun (τ : Fin 16) k => spike (k - Fin.castLE (by norm_num) τ - 1)) 1).real A| ≤
        1 / 2 ∧
      |(Measure.pi fun _ : Fin 2 => gaussianMixture π (fun τ k => spike (k - τ)) 1).real A -
        (Measure.pi fun _ : Fin 2 =>
          gaussianMixture π (fun τ k => spike (k - τ - 1)) 1).real A| ≤
        √(1 - Real.exp (-100)) ∧
      (1 / 2 : ℝ) < √(1 - Real.exp (-100)) := by
  refine ⟨delay_sixteen spike one_ne_zero hA, ?_, (Real.lt_sqrt (by norm_num)).2 ?_⟩
  · have hS : ∑ k : Fin 32, (spike k - spike (k - 1)) ^ 2 = 200 := by
      simp [spike, Fin.sum_univ_succ, Pi.single_apply, sub_eq_zero]
      norm_num
    refine (abs_measureReal_pi_gaussianMixture_cyclic_sub_le π spike (fun k => spike (k - 1))
      one_pos (by simp) hA).trans_eq ?_
    rw [hS]
    norm_num
  · have hmul : Real.exp (-100) * Real.exp 100 = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.add_one_le_exp (100 : ℝ), Real.exp_pos (-100 : ℝ)]

end Cslib.Probability.ShiftMixtureHellingerTests
