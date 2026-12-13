/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.ShiftMixture
public import Mathlib.MeasureTheory.Group.Convolution
public import Cslib.Probability.PMF

/-!
# Algorithmic noise from decoy cores

One real cipher core with key `k` and `m` decoy cores run in lock step on the same input `x`. Each
decoy draws a fresh uniform key for every operation, independent of `k`, of everything else and
across operations. Under a declared leakage function `L : X → 𝒦 → (Fin d → ℝ)` (the mean trace of
one core on input `x` with key `k`, as in `Probability/Distinguishing`), one trace is
`L x k + ∑ⱼ L x Kⱼ + Z`, with `Z` the Gaussian floor of variance `v` in each of the `d` samples.
Its law is `Cslib.Probability.decoyTraceLaw L m v x k`; `N` traces with inputs `x j` have the
product law `Measure.pi fun j => decoyTraceLaw L m v (x j) k`.

**The structural theorem** (`Cslib.Probability.decoyTraceLaw_eq_map_conv`): for each input, the
trace law under key `k` is the law of the decoy sum `Cslib.Probability.decoyLaw L m x`, convolved
with the Gaussian floor and shifted by `L x k`. The decoy sum is an additive dither whose law does
not depend on `k`, so every noise-model theorem for "signal plus independent dither plus floor"
applies with the decoy sum as the dither. Equivalently, the trace law is the Gaussian mixture of
`Probability/ShiftMixture` over the decoy keys
(`Cslib.Probability.decoyTraceLaw_eq_gaussianMixture`), the form the noise-model theorems take:
* `gaussian_floor`: under every decoy key tuple the mean traces of two keys differ by
  `L x k₀ - L x k₁`, so the bound `√(N a² / (4 σ²))` of `Probability/Distinguishing` holds with
  decoys present
  (`Cslib.Probability.abs_measureReal_pi_decoyTraceLaw_sub_le`, and the trace-count form
  `Cslib.Probability.four_mul_sq_mul_le_of_le_abs_measureReal_pi_decoyTraceLaw_sub`): the decoys
  never make the floor bound worse.
* `discrete_mixture`: the additive-dither bounds of `Probability/DitherMixture`
  (`Cslib.Probability.abs_measureReal_pi_ditherMixture_sub_le_sqrt` and
  `Cslib.Probability.abs_measureReal_pi_ditherMixture_sub_le_of_diag`) take the record law
  `Measure.pi fun j => gaussianMixture μ (fun t k => m_b j k + D t k) v`. For a fixed input `x`,
  the decoy record law is this with `t` the decoy key tuple, `μ` uniform,
  `D = Cslib.Probability.decoySum L x` and `m_b j = L x k_b`. Stating that instance here is a
  follow-up tracked in #10769.
* `fisher_bound`: the Fisher-information trace bound of `Probability/Divergence/FisherHellinger`
  (`Cslib.Probability.abs_measureReal_withDensity_prod_sub_le`) needs a density of Fisher
  information `J` for the noise of each sample, here the decoy sum convolved with the floor. The
  decoy sum is common to all `d` samples of one trace (one key tuple per operation), so the noise
  is correlated across the samples of a trace; the per-sample bound applies to one sample per
  trace, and several samples need a Fisher information matrix. This instance is a follow-up
  tracked in #10769.

**A concrete law** (`Cslib.Probability.decoyLaw_sboxLeak`). Under a declared leakage
`Cslib.Probability.sboxLeak S w c`, a core leaks `(∑ᵢ w (S (xᵢ + kᵢ))) • c` for a block of `n`
bytes, a bijective S-box `S` and a per-byte weight `w` (the Hamming weight, for the Hamming-weight
model), with `c` the current waveform of one unit of weight. Key addition is the addition of the
finite group `B` of bytes; for XOR take `B = Fin 8 → ZMod 2`. Each `S (xᵢ + Kⱼᵢ)` is then uniform
and independent across bytes and decoys, so the decoy sum has the law of `(∑ⱼ ∑ᵢ w (Uⱼᵢ)) • c`
for uniform independent bytes `U`, whatever `x` and `S` are. The same holds for any leakage of
the form `F (σ k)` with `σ` a bijection of the key space for each input
(`Cslib.Probability.decoyLaw_of_equiv`). For the Hamming weight on 8-bit bytes and `n = 16`, the
weight `∑ⱼ ∑ᵢ w (Uⱼᵢ)` counts the ones in `128 m` uniform bits, so it is `Binomial(128 m, 1/2)`;
this identification is standard and not proved here. The Hamming-weight model is an assumption
about the silicon; `Languages/Digital/DualRailLeakage` declares switching-count and capacitive
models of a netlist instead, which are not of this form.

**Scope.**
* The effective-noise statement, that the Fisher information of `Binomial(128 m, 1/2) • c`
  convolved with the floor is close to `1 / (σ² + 32 m c²)` (the variance of the decoy sum is
  `32 m c²`), needs either a certified bound on that Fisher information or a Gaussian
  approximation with an error term. It is not attempted here; it is tracked in #10769.
* Conditions (milestone 4b of #10769): the decoy keys must be fresh for every operation, since
  fixed decoy keys are `m` more keys to recover; they must not come from raw entropy that an
  attacker can control; and an electromagnetic probe can localize the real core, which this
  conducted-power model does not cover.
* As in `Probability/Distinguishing`, the tests are deterministic, non-adaptive tests on the whole
  record, and the inputs are fixed in advance.

## Main results

* `Cslib.Probability.decoyTraceLaw_eq_map_conv`: the structural theorem.
* `Cslib.Probability.decoyTraceLaw_eq_gaussianMixture`: the mixture form.
* `Cslib.Probability.abs_measureReal_pi_decoyTraceLaw_sub_le`,
  `Cslib.Probability.four_mul_sq_mul_le_of_le_abs_measureReal_pi_decoyTraceLaw_sub`: the
  `gaussian_floor` instance.
* `Cslib.Probability.decoyLaw_of_equiv`, `Cslib.Probability.decoyLaw_sboxLeak`: the decoy sum's
  law does not depend on the input.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {X 𝒦 : Type*} [Fintype 𝒦] [Nonempty 𝒦] [MeasurableSpace 𝒦] [MeasurableSingletonClass 𝒦]
  {d m : ℕ}

/-- The summed mean traces of the decoy cores on input `x` with keys `K`. -/
@[expose] def decoySum (L : X → 𝒦 → Fin d → ℝ) (x : X) (K : Fin m → 𝒦) : Fin d → ℝ :=
  ∑ i, L x (K i)

/-- The law of the decoy sum on input `x` when the `m` decoy keys are uniform and independent. -/
noncomputable def decoyLaw (L : X → 𝒦 → Fin d → ℝ) (m : ℕ) (x : X) : Measure (Fin d → ℝ) :=
  (PMF.uniformOfFintype (Fin m → 𝒦)).toMeasure.map (decoySum L x)

/-- The decoy-sum law is a probability measure. -/
instance (L : X → 𝒦 → Fin d → ℝ) (m : ℕ) (x : X) : IsProbabilityMeasure (decoyLaw L m x) := by
  unfold decoyLaw
  infer_instance

/-- **The decoy-core trace law.** The real core has key `k`, the `m` decoys have uniform independent
keys `K`, all on input `x`, and the Gaussian floor `Z` has variance `v` in each sample, independent
of `K`: the law of `L x k + decoySum L x K + Z`. -/
noncomputable def decoyTraceLaw (L : X → 𝒦 → Fin d → ℝ) (m : ℕ) (v : ℝ≥0) (x : X) (k : 𝒦) :
    Measure (Fin d → ℝ) :=
  ((PMF.uniformOfFintype (Fin m → 𝒦)).toMeasure.prod
      (Measure.pi fun _ : Fin d => gaussianReal 0 v)).map
    fun p => L x k + decoySum L x p.1 + p.2

/-- The decoy-core trace law is a probability measure. -/
instance (L : X → 𝒦 → Fin d → ℝ) (m : ℕ) (v : ℝ≥0) (x : X) (k : 𝒦) :
    IsProbabilityMeasure (decoyTraceLaw L m v x k) := by
  unfold decoyTraceLaw
  infer_instance

/-- **The decoy sum is an additive dither independent of the key.** The trace law under key `k` is
the law of the decoy sum convolved with the Gaussian floor, shifted by `L x k`; only the shift
depends on `k`. -/
theorem decoyTraceLaw_eq_map_conv (L : X → 𝒦 → Fin d → ℝ) (m : ℕ) (v : ℝ≥0) (x : X) (k : 𝒦) :
    decoyTraceLaw L m v x k =
      (decoyLaw L m x ∗ Measure.pi fun _ : Fin d => gaussianReal 0 v).map (L x k + ·) := by
  have hs : Measurable (decoySum L x : (Fin m → 𝒦) → Fin d → ℝ) := measurable_of_countable _
  have h := Measure.map_prod_map (PMF.uniformOfFintype (Fin m → 𝒦)).toMeasure
    (Measure.pi fun _ : Fin d => gaussianReal 0 v) hs measurable_id
  rw [Measure.map_id] at h
  rw [decoyTraceLaw, Measure.conv, decoyLaw, h, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  simp [add_assoc]

/-- The Gaussian floor shifted by a constant vector `c` is the Gaussian law with mean `c`. -/
private theorem map_const_add_pi_gaussianReal (c : Fin d → ℝ) (v : ℝ≥0) :
    (Measure.pi fun _ : Fin d => gaussianReal 0 v).map (c + ·) =
      Measure.pi fun i => gaussianReal (c i) v := by
  have h := Measure.pi_map_pi (μ := fun _ : Fin d => gaussianReal 0 v)
    (f := fun i (y : ℝ) => c i + y) fun i => (measurable_const_add (c i)).aemeasurable
  simp only [gaussianReal_map_const_add, zero_add] at h
  exact h

/-- **The mixture form.** The trace law is the Gaussian mixture of `Probability/ShiftMixture` over
the decoy key tuples, uniform, with mean `L x k + decoySum L x K` under the tuple `K`. -/
theorem decoyTraceLaw_eq_gaussianMixture (L : X → 𝒦 → Fin d → ℝ) (m : ℕ) (v : ℝ≥0) (x : X)
    (k : 𝒦) :
    decoyTraceLaw L m v x k =
      gaussianMixture (PMF.uniformOfFintype (Fin m → 𝒦)).toMeasure
        (fun K => L x k + decoySum L x K) v := by
  ext A hA
  have hf : Measurable fun p : (Fin m → 𝒦) × (Fin d → ℝ) => L x k + decoySum L x p.1 + p.2 :=
    ((measurable_of_countable fun K => L x k + decoySum L x K).comp measurable_fst).add
      measurable_snd
  rw [decoyTraceLaw, Measure.map_apply hf hA, Measure.prod_apply (hf hA), lintegral_fintype,
    gaussianMixture_eq_sum, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm,
    ← map_const_add_pi_gaussianReal (L x k + decoySum L x K),
    Measure.map_apply (measurable_const_add _) hA]
  rfl

variable {N : ℕ}

/-- **The `gaussian_floor` bound with decoys.** For `N` traces with inputs `x j`, if the mean
traces of the keys `k₀` and `k₁` differ by at most `|a|` in Euclidean norm on every input and the
floor has variance at least `σ² > 0`, every measurable test has advantage at most
`√(N a² / (4 σ²))`, the bound of `Cslib.Probability.abs_measureReal_pi_gaussianReal_sub_le`
without decoys. -/
theorem abs_measureReal_pi_decoyTraceLaw_sub_le (L : X → 𝒦 → Fin d → ℝ) (m : ℕ) {v : ℝ≥0}
    {x : Fin N → X} {k₀ k₁ : 𝒦} {a σsq : ℝ} (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hs : ∀ j, ∑ i, (L (x j) k₀ i - L (x j) k₁ i) ^ 2 ≤ a ^ 2) {A : Set (Fin N → Fin d → ℝ)}
    (hA : MeasurableSet A) :
    |(Measure.pi fun j => decoyTraceLaw L m v (x j) k₀).real A -
        (Measure.pi fun j => decoyTraceLaw L m v (x j) k₁).real A| ≤
      √(N * a ^ 2 / (4 * σsq)) := by
  simp only [decoyTraceLaw_eq_gaussianMixture]
  refine abs_measureReal_pi_gaussianMixture_sub_le _ hσ hv (fun j K => ?_) hA
  simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using hs j

/-- **Trace-count lower bound with decoys.** Under the hypotheses of
`Cslib.Probability.abs_measureReal_pi_decoyTraceLaw_sub_le`, a test of advantage at least
`δ ≥ 0` needs `4 δ² σ² ≤ N a²`. -/
theorem four_mul_sq_mul_le_of_le_abs_measureReal_pi_decoyTraceLaw_sub
    (L : X → 𝒦 → Fin d → ℝ) (m : ℕ) {v : ℝ≥0} {x : Fin N → X} {k₀ k₁ : 𝒦} {a σsq : ℝ}
    (hσ : 0 < σsq) (hv : σsq ≤ v) (hs : ∀ j, ∑ i, (L (x j) k₀ i - L (x j) k₁ i) ^ 2 ≤ a ^ 2)
    {A : Set (Fin N → Fin d → ℝ)} (hA : MeasurableSet A) {δ : ℝ} (hδ : 0 ≤ δ)
    (hadv : δ ≤ |(Measure.pi fun j => decoyTraceLaw L m v (x j) k₀).real A -
      (Measure.pi fun j => decoyTraceLaw L m v (x j) k₁).real A|) :
    4 * δ ^ 2 * σsq ≤ N * a ^ 2 := by
  simp only [decoyTraceLaw_eq_gaussianMixture] at hadv
  refine four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianMixture_sub _ hσ hv
    (fun j K => ?_) hA hδ hadv
  simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using hs j

/-- **The decoy sum's law does not depend on the input.** If on input `x` the leakage is
`F (σ k)` for a bijection `σ` of the key space, the decoy sum has the law of `∑ᵢ F (Uᵢ)` for
uniform independent `Uᵢ`, which involves neither `x` nor `σ`. -/
theorem decoyLaw_of_equiv {L : X → 𝒦 → Fin d → ℝ} {x : X} (σ : 𝒦 ≃ 𝒦) {F : 𝒦 → Fin d → ℝ}
    (hL : ∀ k, L x k = F (σ k)) (m : ℕ) :
    decoyLaw L m x =
      (PMF.uniformOfFintype (Fin m → 𝒦)).toMeasure.map fun U => ∑ i, F (U i) := by
  have hsum : decoySum L x = (fun U : Fin m → 𝒦 => ∑ i, F (U i)) ∘
      (Equiv.piCongrRight fun _ : Fin m => σ) := by
    funext K
    simp [decoySum, hL]
  rw [decoyLaw, _root_.PMF.toMeasure_map (hf := measurable_of_countable _),
    _root_.PMF.toMeasure_map (hf := measurable_of_countable _), hsum, ← _root_.PMF.map_comp,
    PMF.uniformOfFintype_map_equiv]

/-- **The S-box leakage model** (declared): on a block of `n` bytes of a finite group `B`, a core
with input `x` and key `k` leaks `(∑ᵢ w (S (xᵢ + kᵢ))) • c`, for an S-box `S`, a per-byte weight
`w` (the Hamming weight, for the Hamming-weight model) and the current waveform `c` of one unit of
weight. For key addition by XOR, take `B = Fin 8 → ZMod 2`. -/
@[expose] def sboxLeak {B : Type*} [Add B] {n : ℕ} (S : B ≃ B) (w : B → ℝ) (c : Fin d → ℝ)
    (x k : Fin n → B) : Fin d → ℝ :=
  (∑ i, w (S (x i + k i))) • c

/-- **The decoy sum under the S-box model.** With a bijective S-box and uniform fresh decoy keys,
the decoy sum has the law of `(∑ⱼ ∑ᵢ w (Uⱼᵢ)) • c` for uniform independent bytes `Uⱼᵢ`, whatever
the input and the S-box. -/
theorem decoyLaw_sboxLeak {B : Type*} [AddGroup B] [Fintype B] [MeasurableSpace B]
    [MeasurableSingletonClass B] {n : ℕ} (S : B ≃ B) (w : B → ℝ) (c : Fin d → ℝ) (m : ℕ)
    (x : Fin n → B) :
    decoyLaw (sboxLeak S w c) m x =
      (PMF.uniformOfFintype (Fin m → Fin n → B)).toMeasure.map
        fun U => (∑ j, ∑ i, w (U j i)) • c := by
  rw [decoyLaw_of_equiv (Equiv.piCongrRight fun i => (Equiv.addLeft (x i)).trans S)
    (F := fun u => (∑ i, w (u i)) • c) (fun k => rfl)]
  simp only [Finset.sum_smul]

end Cslib.Probability
