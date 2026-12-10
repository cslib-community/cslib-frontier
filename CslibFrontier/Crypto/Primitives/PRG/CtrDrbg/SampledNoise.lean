/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRG.CtrDrbg.ReferenceDesign
public import CslibFrontier.Languages.Electrical.SampledNoise
import CslibFrontier.Privacy.DifferentialPrivacy.ExtraNoise

/-!
# The CTR_DRBG reference design from a netlist noise floor

`Cslib.CtrDrbg.referenceDesign_closeTo` assumes white Gaussian noise of variance at least `σ²` in
every sample of every trace. The noise at an ADC tap is correlated from sample to sample. This
module takes the trace of each AES call to be `d` samples of the tap, Gaussian with the mean of
the call and the covariance matrix `K t` in trace `t`, independent across traces
(`Cslib.CtrDrbg.corrTraceLaw`, `Cslib.CtrDrbg.corrLeak`): the trace model of
`Cslib.CtrDrbg.gaussLeak` with a correlated noise law, and the trace model of
`Cslib.Electrical.PsdFloor.abs_measureReal_pi_multivariateGaussian_sub_le`.

If every `K t - σ² I` is positive semidefinite, the record is the white record of variance `σ²`
plus independent noise (`Cslib.Probability.map_ofLp_multivariateGaussian_eq_pi_conv`), and
extra independent noise keeps pairwise closeness (`Cslib.Privacy.PairwiseClose.conv`). So the
per-key closeness of the white model holds (`Cslib.CtrDrbg.pairwiseClose_corrLeak`), and the
reference design is `2^-44`-close as soon as `6 a^2 / σ^2 ≤ 4`
(`Cslib.CtrDrbg.referenceDesign_closeTo_of_posSemidef`).

The end-to-end form (`Cslib.CtrDrbg.referenceDesign_closeTo_of_floorCheck`) takes `σ²` from the
netlist. If the adjugate certificate and the floor check of a netlist with one symbolic value
are accepted (`Cslib.Electrical.ParamCert.holds_portPSD_of_floorCheck`), on a band that contains
`[0, f_s / 2]`, and the covariance of each trace follows the sampling model
(`Cslib.Electrical.WienerKhinchin`) of the port density at an operating point of the box, then
`σ²_min = level · f_s / 2` (`Cslib.Electrical.PsdFloor.posSemidef_sub`). The reference design is
then `2^-44`-close whenever `6 a^2 / σ²_min ≤ 4`, that is `a^2 ≤ level · f_s / 3`. The sampling
model, the Gaussian law, the independence of the traces and the signal bound `a` are hypotheses;
the floor is checked by the kernel.

## Main definitions

* `Cslib.CtrDrbg.corrTraceLaw`, `Cslib.CtrDrbg.corrLeak`: the Gaussian trace record with the
  covariance `K t` in trace `t`, and its quantized observation.

## Main results

* `Cslib.CtrDrbg.pairwiseClose_corrLeak`: the per-key leakage hypothesis from a covariance floor.
* `Cslib.CtrDrbg.referenceDesign_closeTo_of_posSemidef`: the reference design under correlated
  Gaussian traces with `K t ⪰ σ² I`.
* `Cslib.CtrDrbg.referenceDesign_closeTo_of_floorCheck`: the reference design from a netlist
  floor check and the sampling model.
-/

open MeasureTheory ProbabilityTheory Cslib.Probability Matrix WithLp Cslib.Electrical Set
  Cslib.LinearAlgebra
open scoped ENNReal NNReal

public section

namespace Cslib.CtrDrbg

variable {Block : Type} {d : ℕ}

/-- The Gaussian trace record of a run with correlated noise: one trace of `d` samples per AES
call, with means `traceMean` and the covariance matrix `K t` in trace `t`, independent across
traces. -/
@[expose] noncomputable def corrTraceLaw (c : Counter Block) {T : ℕ}
    (μ : Fin T → Fin 4 → Call Block → Fin d → ℝ) (K : Fin (T * 4) → Matrix (Fin d) (Fin d) ℝ)
    (r : Run T Block) : Measure (Fin (T * 4) → Fin d → ℝ) :=
  Measure.pi fun t => (multivariateGaussian (toLp 2 (traceMean c μ r t)) (K t)).map ofLp

instance (c : Counter Block) {T : ℕ} (μ : Fin T → Fin 4 → Call Block → Fin d → ℝ)
    (K : Fin (T * 4) → Matrix (Fin d) (Fin d) ℝ) (r : Run T Block) :
    IsProbabilityMeasure (corrTraceLaw c μ K r) := by
  unfold corrTraceLaw
  infer_instance

/-- The observation of a run with correlated noise: its trace record pushed through the quantizer
`Q` into a countable discrete type. -/
@[expose] noncomputable def corrLeak {O : Type} [MeasurableSpace O] [Countable O]
    [DiscreteMeasurableSpace O] (c : Counter Block) {T : ℕ}
    (μ : Fin T → Fin 4 → Call Block → Fin d → ℝ) (K : Fin (T * 4) → Matrix (Fin d) (Fin d) ℝ)
    (Q : (Fin (T * 4) → Fin d → ℝ) → O) (r : Run T Block) : PMF O :=
  ((corrTraceLaw c μ K r).map Q).toPMF

/-- With `K t - v I` positive semidefinite in every trace, the correlated record is the white
record of variance `v` plus independent centered Gaussian noise with covariances `K t - v I`. -/
private theorem corrTraceLaw_eq_conv (c : Counter Block) {T : ℕ}
    (μ : Fin T → Fin 4 → Call Block → Fin d → ℝ) {K : Fin (T * 4) → Matrix (Fin d) (Fin d) ℝ}
    {v : ℝ≥0} (hK : ∀ t, (K t - (v : ℝ) • 1).PosSemidef) (r : Run T Block) :
    corrTraceLaw c μ K r = traceLaw c μ v r ∗
      Measure.pi fun t => (multivariateGaussian 0 (K t - (v : ℝ) • 1)).map ofLp := by
  simp_rw [corrTraceLaw, map_ofLp_multivariateGaussian_eq_pi_conv _ v (hK _)]
  exact pi_conv _ _

/-- **The per-key hypothesis from a covariance floor.** If the means of call `(j, i)` differ by
at most `a j i` and every `K t - σsq I` is positive semidefinite with `σsq > 0`, then for every
`δ > 0` the observation is `(keySignal a j / σsq + log (1 / δ), δ)`-pairwise close in the key of
state `j`, with every other value of the run fixed: the bound of `pairwiseClose_gaussLeak`. -/
theorem pairwiseClose_corrLeak {O : Type} [MeasurableSpace O] [Countable O]
    [DiscreteMeasurableSpace O] (c : Counter Block) {T : ℕ}
    {μ : Fin T → Fin 4 → Call Block → Fin d → ℝ} {K : Fin (T * 4) → Matrix (Fin d) (Fin d) ℝ}
    {σsq : ℝ} (hσ : 0 < σsq) (hK : ∀ t, (K t - σsq • 1).PosSemidef) {a : Fin T → Fin 4 → ℝ}
    (hμ : ∀ j i x x', ∑ k, (μ j i x k - μ j i x' k) ^ 2 ≤ a j i ^ 2)
    {Q : (Fin (T * 4) → Fin d → ℝ) → O} (hQ : Measurable Q) {δ : ℝ} (hδ : 0 < δ)
    (j : Fin (T + 1)) (r : Run T Block) :
    Privacy.PairwiseClose (fun K' => (corrLeak c μ K Q (r.setKey j K')).toMeasure)
      (keySignal a j / σsq + Real.log (1 / δ)) (ENNReal.ofReal δ) := by
  set v : ℝ≥0 := σsq.toNNReal
  have hv : (v : ℝ) = σsq := Real.coe_toNNReal _ hσ.le
  have hK' : ∀ t, (K t - (v : ℝ) • 1).PosSemidef := by simpa [hv] using hK
  have h := ((Privacy.pairwiseClose_pi_gaussianReal (fun K' => traceMean c μ (r.setKey j K'))
    hσ hv.ge (sum_sq_traceMean_setKey_le c hμ r j) hδ).conv
      (Measure.pi fun t => (multivariateGaussian 0 (K t - (v : ℝ) • 1)).map ofLp)).comp
    (Kernel.deterministic Q hQ)
  simp only [Measure.deterministic_comp_eq_map] at h
  simpa only [corrLeak, Measure.toPMF_toMeasure, corrTraceLaw_eq_conv c μ hK', traceLaw] using h

variable [Fintype Block] [DecidableEq Block] [Nonempty Block]

/-- **The reference design under correlated Gaussian traces.** CTR_DRBG with a `2^128`-element
block, `T = 2^40` requests, one Gaussian trace of `d` samples per AES call whose means differ by
at most `a` in Euclidean norm, noise covariance `K t` with `K t - σsq I` positive semidefinite in
every trace and `6 a^2 / σsq ≤ 4`, any measurable quantizer, and any adversary making at most
`2^80` forward or inverse cipher queries: the next output is `2^-44`-close to a uniform block. -/
theorem referenceDesign_closeTo_of_posSemidef (hB : Fintype.card Block = 2 ^ 128) {O α : Type}
    [MeasurableSpace O] [Countable O] [DiscreteMeasurableSpace O] (c : Counter Block)
    {μ : Fin (2 ^ 40) → Fin 4 → Call Block → Fin d → ℝ}
    {K : Fin (2 ^ 40 * 4) → Matrix (Fin d) (Fin d) ℝ} {σsq a : ℝ} (hσ : 0 < σsq)
    (hK : ∀ t, (K t - σsq • 1).PosSemidef)
    (hμ : ∀ j i x x', ∑ k, (μ j i x k - μ j i x' k) ^ 2 ≤ a ^ 2)
    (hs : 6 * (a ^ 2 / σsq) ≤ 4) {Q : (Fin (2 ^ 40 * 4) → Fin d → ℝ) → O} (hQ : Measurable Q)
    (A : View (2 ^ 40) Block O → Block → ProbOracleComp (IdealCipher.Spec (Block × Block) Block) α)
    (hA : ∀ v ch, (A v ch).IsQueryBounded (2 ^ 80)) :
    CloseTo (nextOutput c (2 ^ 40) (corrLeak c μ K Q) A true)
      (nextOutput c (2 ^ 40) (corrLeak c μ K Q) A false) (ENNReal.ofReal (2⁻¹ ^ 44)) := by
  refine (closeTo_nextOutput c _ A hA (pairwiseClose_corrLeak c hσ hK (a := fun _ _ => a) hμ hQ
    (δ := 2⁻¹ ^ 85) (by positivity))).mono ?_
  rw [hB]
  refine referenceDesign_bound_le_ennreal hs fun j => ?_
  have h : keySignal (fun _ _ => a) j / σsq ≤ 6 * a ^ 2 / σsq :=
    div_le_div_of_nonneg_right (keySignal_const_le a j) hσ.le
  rw [mul_div_assoc] at h
  linarith

/-- **The reference design from a netlist noise floor.** Let the adjugate certificate of a
netlist with one symbolic value be accepted, every source term's transfer function match it for
the probe `o`, and `floorCheck` accept the level `level > 0` on a band `B` that contains
`[0, fs / 2]` and the parameter interval `[k₁, k₂]`. Let trace `t` be `d` samples at the rate
`fs > 0` of the probe, Gaussian with covariance `K t` that follows the sampling model of the port
density at an operating point `κ t ∈ [k₁, k₂]` with source densities `S t k` at least the checked
floors on the band, independent across traces. If the means of the AES calls differ by at most
`a` in Euclidean norm and `6 a^2 / σ²_min ≤ 4` with `σ²_min = level · fs / 2`, then against any
adversary making at most `2^80` cipher queries, the next output of the reference design is
`2^-44`-close to a uniform block. -/
theorem referenceDesign_closeTo_of_floorCheck (hB : Fintype.card Block = 2 ^ 128) {O α : Type}
    [MeasurableSpace O] [Countable O] [DiscreteMeasurableSpace O] (c : Counter Block)
    {cert : ParamCert} {net : ParamNetlist} (hc : cert.check net = true) {probes : List Probe}
    (o : Fin probes.length) {terms : Fin net.netlist.inputs → NoiseTerm}
    (hm : ∀ k : Fin net.netlist.inputs, cert.tfMatch net probes o k (terms k).tf = true)
    {B : FreqBand} {k₁ k₂ level : ℚ} (hfl : floorCheck terms B k₁ k₂ level = true)
    (hl : 0 < level) {fs : ℝ} (hfs : 0 < fs) (hlo : B.lo ≤ 0) (hhi : ∀ b ∈ B.hi, fs / 2 ≤ (b : ℝ))
    {S : Fin (2 ^ 40 * 4) → Fin net.netlist.inputs → ℝ → ℝ}
    (hS : ∀ t k f, B.Mem f → ((terms k).psd : ℝ) ≤ S t k f) {κ : Fin (2 ^ 40 * 4) → ℝ}
    (hκ : ∀ t, κ t ∈ Icc (k₁ : ℝ) k₂) {K : Fin (2 ^ 40 * 4) → Matrix (Fin d) (Fin d) ℝ}
    (hK : ∀ t, WienerKhinchin (portPSD
      (fun k s => net.acResponse probes (ParamNetlist.pt s fun _ => (κ t : ℂ)) o k) (S t)) fs
        (K t))
    {μ : Fin (2 ^ 40) → Fin 4 → Call Block → Fin d → ℝ} {a : ℝ}
    (hμ : ∀ j i x x', ∑ k, (μ j i x k - μ j i x' k) ^ 2 ≤ a ^ 2)
    (hs : 6 * (a ^ 2 / (level * fs / 2)) ≤ 4) {Q : (Fin (2 ^ 40 * 4) → Fin d → ℝ) → O}
    (hQ : Measurable Q)
    (A : View (2 ^ 40) Block O → Block → ProbOracleComp (IdealCipher.Spec (Block × Block) Block) α)
    (hA : ∀ v ch, (A v ch).IsQueryBounded (2 ^ 80)) :
    CloseTo (nextOutput c (2 ^ 40) (corrLeak c μ K Q) A true)
      (nextOutput c (2 ^ 40) (corrLeak c μ K Q) A false) (ENNReal.ofReal (2⁻¹ ^ 44)) := by
  have hl' : (0 : ℝ) < level := by exact_mod_cast hl
  exact referenceDesign_closeTo_of_posSemidef hB c (by positivity)
    (fun t => PsdFloor.posSemidef_sub (ParamCert.holds_portPSD_of_floorCheck hc o hm hfl (hS t)
      (hκ t)) hfs hlo hhi (hK t)) hμ hs hQ A hA

end Cslib.CtrDrbg
