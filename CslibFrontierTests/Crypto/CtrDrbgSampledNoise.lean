/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.PRG.CtrDrbg.SampledNoise
-- `import all` reads the netlist fixture of `CslibFrontierTests.NoiseFloor` (the netlist, its
-- certificate, the source terms and their checks), which that test module keeps private.
import all CslibFrontierTests.NoiseFloor

/-!
# The CTR_DRBG reference design on the reference board

The client of `CslibFrontier.Crypto.Primitives.PRG.CtrDrbg.SampledNoise` (issue #10769): the
netlist `noiseText` of `CslibFrontierTests.NoiseFloor`, whose one-sided port density at the tap is
at least `7.5 · 10⁻¹² V² / Hz` for `|f| ≤ 1 MHz` over the operating box `T ≥ 273 K`,
`|I| ≥ 100 µA`, `A ∈ [90, 110]`. An ADC samples the tap at `f_s = 2 MS/s`, so every trace carries
white noise of variance at least `σ²_min = 7.5 · 10⁻¹² · 2 · 10⁶ / 2 = 7.5 · 10⁻⁶ V²`.

The condition `6 a² / σ²_min ≤ 4` of the reference design is `a² ≤ 5 · 10⁻⁶ V²`: the means of
two values of an AES call may differ by up to `√5 mV ≈ 2.24 mV` per trace in Euclidean norm
(`reference_board`, at that boundary). The signal bound, the Gaussian law, the independence of
the traces and the sampling model of each trace are hypotheses; the floor is certified from the
netlist text.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.CtrDrbgSampledNoise

open Set Cslib Cslib.CtrDrbg Cslib.Electrical CslibFrontierTests.NoiseFloor

/-- **The reference board.** CTR_DRBG with a `2^128`-element block and `2^40` requests, one
trace of `d` samples of the tap of `noiseText` at `2 MS/s` per AES call, Gaussian with a
covariance that follows the sampling model of the port density at an operating point
`(T t, I t, A t)` of the box, means of each call at most `5 · 10⁻⁶ V²` apart in squared
Euclidean norm, any measurable quantizer and any adversary with at most `2^80` cipher queries:
the next output is `2^-44`-close to a uniform block. -/
theorem reference_board {Block : Type} [Fintype Block] [DecidableEq Block] [Nonempty Block]
    (hB : Fintype.card Block = 2 ^ 128) {O α : Type} [MeasurableSpace O] [Countable O]
    [DiscreteMeasurableSpace O] (c : Counter Block) {d : ℕ} {T I A : Fin (2 ^ 40 * 4) → ℝ}
    (hT : ∀ t, 273 ≤ T t) (hI : ∀ t, 1 / 10000 ≤ |I t|) (hA : ∀ t, A t ∈ Icc 90 110)
    {K : Fin (2 ^ 40 * 4) → Matrix (Fin d) (Fin d) ℝ}
    (hK : ∀ t, WienerKhinchin (portPSD
      (fun k s => noise.acResponse noiseParsed.parsed.probes
        (ParamNetlist.pt s fun _ => (A t : ℂ)) 0 k)
      (fun k _ => (sources k).psd (T t) (I t))) 2000000 (K t))
    {μ : Fin (2 ^ 40) → Fin 4 → Call Block → Fin d → ℝ}
    (hμ : ∀ j i x x', ∑ k, (μ j i x k - μ j i x' k) ^ 2 ≤ 5 / 10 ^ 6)
    {Q : (Fin (2 ^ 40 * 4) → Fin d → ℝ) → O} (hQ : Measurable Q)
    (Adv : View (2 ^ 40) Block O → Block →
      ProbOracleComp (IdealCipher.Spec (Block × Block) Block) α)
    (hAdv : ∀ v ch, (Adv v ch).IsQueryBounded (2 ^ 80)) :
    Probability.CloseTo (nextOutput c (2 ^ 40) (corrLeak c μ K Q) Adv true)
      (nextOutput c (2 ^ 40) (corrLeak c μ K Q) Adv false) (ENNReal.ofReal (2⁻¹ ^ 44)) := by
  have ha : √(5 / 10 ^ 6 : ℝ) ^ 2 = 5 / 10 ^ 6 := Real.sq_sqrt (by norm_num)
  refine referenceDesign_closeTo_of_floorCheck hB c noise_check 0 noise_tfMatch noise_floorCheck
    (by norm_num) (by norm_num) (by simp [band]) (by simp [band]; norm_num) (fun t k f hf => ?_)
    (κ := A) hA hK (a := √(5 / 10 ^ 6)) (by rw [ha]; exact hμ) (by rw [ha]; norm_num) hQ Adv hAdv
  fin_cases k
  · exact NoiseSource.psdLo_le_psd (src := .thermal 100000) (tLo := 273)
      (fun _ h => by cases h; norm_num) (by simpa [NoiseSource.InBox] using hT t)
  · exact NoiseSource.psdLo_le_psd (src := .shot (1 / 10000)) (tLo := 273) (fun _ h => nomatch h)
      (by simpa [NoiseSource.InBox] using hI t)

end CslibFrontierTests.CtrDrbgSampledNoise
