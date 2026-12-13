/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.SampledNoise
-- `import all` reads the netlist fixture `noise`, `noiseParsed`, `band`, `sources` and the floor
-- `noise_floor` of `CslibFrontierTests.NoiseFloor`, which that test module keeps private.
import all CslibFrontierTests.NoiseFloor

/-!
# From the netlist noise floor to an advantage bound

The client of `CslibFrontier.Languages.Electrical.SampledNoise` (issue #10769, milestone 4b),
on the netlist of `CslibFrontierTests.NoiseFloor`: the one-sided port density at the tap is at
least `7.5 · 10⁻¹² V² / Hz` for `|f| ≤ 1 MHz` over the operating box. An ADC samples the tap at
`f_s = 2 MS/s`, so the band reaches `f_s / 2` and the samples of a trace carry white noise of
variance at least `7.5 · 10⁻¹² · 2 · 10⁶ / 2 = 7.5 · 10⁻⁶ V²` (about `2.7 mV` RMS).

`noise_advantage`: if every trace is Gaussian with the covariance of the sampling model of the
port density at its own operating point in the box, and the mean traces of two secrets differ by
at most `10 µV` per trace in Euclidean norm, then `18750` traces give every test advantage at
most `1/4`. The Gaussian law and the sampling model are hypotheses; the floor is certified from
the netlist text.

`white_model`: the sampling model is satisfiable at the certified level: band-limited white noise
of density `7.5 · 10⁻¹² V² / Hz` on `(0, 1 MHz]` has the covariance `7.5 · 10⁻⁶ I`, exactly the
floor that `PsdFloor.posSemidef_sub` gives.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SampledNoise

open Set MeasureTheory ProbabilityTheory WithLp Cslib.Electrical CslibFrontierTests.NoiseFloor

/-- **An advantage bound from the netlist.** `18750` traces of `d` samples at `2 MS/s`, each with
Gaussian noise whose covariance follows the sampling model of the port density of `noiseText`
at an operating point `(T j, I j, A j)` of the box, and mean traces at most `10 µV` apart per
trace: every test has advantage at most `1/4`. -/
theorem noise_advantage {d : ℕ} {T I A : Fin 18750 → ℝ} (hT : ∀ j, 273 ≤ T j)
    (hI : ∀ j, 1 / 10000 ≤ |I j|) (hA : ∀ j, A j ∈ Icc 90 110)
    {K : Fin 18750 → Matrix (Fin d) (Fin d) ℝ}
    (hK : ∀ j, WienerKhinchin (portPSD
      (fun k s => noise.acResponse noiseParsed.parsed.probes
        (ParamNetlist.pt s fun _ => (A j : ℂ)) 0 k)
      (fun k _ => (sources k).psd (T j) (I j))) 2000000 (K j))
    {s₀ s₁ : Fin 18750 → Fin d → ℝ} (hs : ∀ j, ∑ k, (s₀ j k - s₁ j k) ^ 2 ≤ (1 / 100000) ^ 2)
    (B : Set (Fin 18750 → Fin d → ℝ)) :
    |(Measure.pi fun j => (multivariateGaussian (toLp 2 (s₀ j)) (K j)).map ofLp).real B -
        (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₁ j)) (K j)).map ofLp).real B| ≤
      1 / 4 := by
  refine (PsdFloor.abs_measureReal_pi_multivariateGaussian_sub_le (F := ⟨band, 75 / 10 ^ 13⟩)
    (by norm_num) (by norm_num) (by simp [band]) (by simp [band]; norm_num)
    (fun j => noise_floor (hT j) (hI j) (hA j)) hK hs B).trans (le_of_eq ?_)
  rw [show ((18750 : ℕ) : ℝ) * (1 / 100000) ^ 2 /
      (2 * (((75 / 10 ^ 13 : ℚ)) : ℝ) * 2000000) = (1 / 4) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- **The sampling model is satisfiable.** Band-limited white noise of density
`7.5 · 10⁻¹² V² / Hz` on `(0, 1 MHz]` is at least the level of `noise_floor` there and, at
`2 MS/s`, has the covariance `7.5 · 10⁻⁶ I`. -/
theorem white_model {d : ℕ} :
    (∀ f ∈ Ioc (0 : ℝ) (2000000 / 2), ((75 / 10 ^ 13 : ℚ) : ℝ) ≤
      (Ioc (0 : ℝ) (2000000 / 2)).indicator (fun _ => ((75 / 10 ^ 13 : ℚ) : ℝ)) f) ∧
    WienerKhinchin ((Ioc (0 : ℝ) (2000000 / 2)).indicator fun _ => ((75 / 10 ^ 13 : ℚ) : ℝ))
      2000000 ((75 / 10 ^ 7 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  refine ⟨fun f hf => by rw [indicator_of_mem hf], ?_⟩
  convert WienerKhinchin.bandLimited (d := d) (s := ((75 / 10 ^ 13 : ℚ) : ℝ)) (fs := 2000000)
    (by positivity) (by norm_num) using 2
  norm_num

end CslibFrontierTests.SampledNoise
