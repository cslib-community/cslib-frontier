/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MaskingWholeTrace
import CslibFrontier.Probability.MaskingAdvantageCheck

/-!
# Masked traces with public inputs and outputs

A masked circuit evaluates a function of a fixed secret key `k` and a public input `x j` that
changes from trace to trace (for a block cipher, the plaintext of block `j`); its public output is
`f k (x j)` (the ciphertext). The leakage components of trace `j` therefore depend on the
per-trace secret `(k, x j)`. If the component hypotheses of
`Cslib.Probability.abs_measureReal_pi_gaussianMixture_components_sub_le_perTrace` hold uniformly
over all keys and inputs, the traces add little to what the public data already reveals:

* **A simulator from public data**
  (`Cslib.Probability.abs_measureReal_pi_gaussianMixture_publicData_sub_le`). A test sees the
  public inputs, the public outputs and the `N` traces. Replacing the traces by traces under a fixed
  reference key `k₀` (same inputs, independent noise and randomness) while keeping the true
  outputs changes its acceptance probability by at most the whole-trace bound `t`. The simulated
  world depends on `k` only through the public outputs.
* **Traces versus black-box access**
  (`Cslib.Probability.abs_measureReal_pi_gaussianMixture_publicData_sub_le_add`). For two keys
  `k` and `k'`, the advantage of a test on (inputs, outputs, traces) is at most the advantage of
  the simulated test, which uses the public data only, plus `2 t`.

The inputs are fixed before the traces are taken (non-adaptive inputs). A test is a family of sets
of trace records indexed by the public data, so it may use the public data in any way.
The statements and proofs are ours.

## Main results

* `Cslib.Probability.abs_measureReal_pi_gaussianMixture_publicData_sub_le`
* `Cslib.Probability.abs_measureReal_pi_gaussianMixture_publicData_sub_le_add`
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal ENNReal

variable {K X Y ι : Type*} [Fintype ι] [DecidableEq ι] {U : ι → Type*} [∀ i, Fintype (U i)]
  [∀ i, MeasurableSpace (U i)] [∀ i, MeasurableSingletonClass (U i)]

/-- **A simulator from public data.** Trace `j` of `N` is taken under the key `k` and the public
input `x j`: its component views have the joint law `μ k (x j)` with single marginals
`ν k (x j) i`, and sample `n` is `∑ i, ℓ j i (x i) n` plus Gaussian noise of variance
`v ≥ σsq > 0`. The component hypotheses of
`abs_measureReal_pi_gaussianMixture_components_sub_le_perTrace` hold for all keys and inputs, and
`t` bounds `√(exp (N · residualCost R ε σsq) - 1) / 2` (for example through
`advantageBoundOk`). A test `B` sees the inputs `x`, the public outputs `f k (x j)` and the
traces. Replacing the traces by traces under a reference key `k₀` with the same inputs and
outputs changes its acceptance probability by at most `t`. -/
theorem abs_measureReal_pi_gaussianMixture_publicData_sub_le (μ : K → X → Measure (∀ i, U i))
    [∀ k x, IsProbabilityMeasure (μ k x)] (ν : K → X → ∀ i, U i → ℝ)
    (hμ : ∀ k x i (h : U i → ℝ), ∑ y, (μ k x).real {y} * h (y i) = ∑ u, ν k x i u * h u)
    {N d : ℕ} {ℓ : Fin N → ∀ i, U i → Fin d → ℝ} {A τ : ι → ℝ} {R ε σsq t : ℝ} {v : ℝ≥0}
    (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hA : ∀ k x j i u, ∑ n, (ℓ j i u n - ∑ u', ν k x i u' * ℓ j i u' n) ^ 2 ≤ A i ^ 2)
    {Z : ι → ℝ} {z : Fin N → ι → Fin d → ℝ} (hZ : ∀ j i u, ∑ n, (ℓ j i u n - z j i n) ^ 2 ≤ Z i ^ 2)
    (hτ : ∀ k x k' x' i, ∑ u, |ν k x i u - ν k' x' i u| ≤ 2 * τ i) (hR : ∑ i, |A i| ≤ R)
    (hε : ∑ i, 2 * |Z i| * τ i ≤ ε) (ht : √(exp (N * residualCost R ε σsq) - 1) / 2 ≤ t)
    (f : K → X → Y) (k k₀ : K) (x : Fin N → X)
    (B : (Fin N → X) → (Fin N → Y) → Set (Fin N → Fin d → ℝ)) :
    |(Measure.pi fun j => gaussianMixture (μ k (x j)) (fun y => ∑ i, ℓ j i (y i)) v).real
          (B x fun j => f k (x j)) -
        (Measure.pi fun j => gaussianMixture (μ k₀ (x j)) (fun y => ∑ i, ℓ j i (y i)) v).real
          (B x fun j => f k (x j))| ≤ t :=
  have : ∀ s : K × X, IsProbabilityMeasure (μ s.1 s.2) := fun _ => inferInstance
  (abs_measureReal_pi_gaussianMixture_components_sub_le_perTrace (fun s : K × X => μ s.1 s.2)
    (fun s => ν s.1 s.2) (fun s => hμ s.1 s.2) hσ hv (fun s => hA s.1 s.2) hZ
    (fun s s' => hτ s.1 s.2 s'.1 s'.2) hR hε (fun j => (k, x j)) (fun j => (k₀, x j))
    _).trans ht

/-- **Traces add at most `2 t` to black-box access.** In the setting of
`abs_measureReal_pi_gaussianMixture_publicData_sub_le`, the advantage of a test `B` on the public
inputs, the public outputs and the traces between keys `k` and `k'` is at most the advantage of
the simulated test plus `2 t`. The simulated test runs `B` on the true public data and on traces
under the reference key `k₀`, so it depends on the keys only through the public outputs; it
vanishes when the two keys give the same outputs on `x`. -/
theorem abs_measureReal_pi_gaussianMixture_publicData_sub_le_add (μ : K → X → Measure (∀ i, U i))
    [∀ k x, IsProbabilityMeasure (μ k x)] (ν : K → X → ∀ i, U i → ℝ)
    (hμ : ∀ k x i (h : U i → ℝ), ∑ y, (μ k x).real {y} * h (y i) = ∑ u, ν k x i u * h u)
    {N d : ℕ} {ℓ : Fin N → ∀ i, U i → Fin d → ℝ} {A τ : ι → ℝ} {R ε σsq t : ℝ} {v : ℝ≥0}
    (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hA : ∀ k x j i u, ∑ n, (ℓ j i u n - ∑ u', ν k x i u' * ℓ j i u' n) ^ 2 ≤ A i ^ 2)
    {Z : ι → ℝ} {z : Fin N → ι → Fin d → ℝ} (hZ : ∀ j i u, ∑ n, (ℓ j i u n - z j i n) ^ 2 ≤ Z i ^ 2)
    (hτ : ∀ k x k' x' i, ∑ u, |ν k x i u - ν k' x' i u| ≤ 2 * τ i) (hR : ∑ i, |A i| ≤ R)
    (hε : ∑ i, 2 * |Z i| * τ i ≤ ε) (ht : √(exp (N * residualCost R ε σsq) - 1) / 2 ≤ t)
    (f : K → X → Y) (k k' k₀ : K) (x : Fin N → X)
    (B : (Fin N → X) → (Fin N → Y) → Set (Fin N → Fin d → ℝ)) :
    |(Measure.pi fun j => gaussianMixture (μ k (x j)) (fun y => ∑ i, ℓ j i (y i)) v).real
          (B x fun j => f k (x j)) -
        (Measure.pi fun j => gaussianMixture (μ k' (x j)) (fun y => ∑ i, ℓ j i (y i)) v).real
          (B x fun j => f k' (x j))| ≤
      |(Measure.pi fun j => gaussianMixture (μ k₀ (x j)) (fun y => ∑ i, ℓ j i (y i)) v).real
          (B x fun j => f k (x j)) -
        (Measure.pi fun j => gaussianMixture (μ k₀ (x j)) (fun y => ∑ i, ℓ j i (y i)) v).real
          (B x fun j => f k' (x j))| + 2 * t := by
  have key (a b a₀ b₀ : ℝ) (ha : |a - a₀| ≤ t) (hb : |b - b₀| ≤ t) :
      |a - b| ≤ |a₀ - b₀| + 2 * t := by
    linarith [abs_sub_le a a₀ b, abs_sub_le a₀ b₀ b, abs_sub_comm b b₀]
  have h := abs_measureReal_pi_gaussianMixture_publicData_sub_le μ ν hμ hσ hv hA hZ hτ hR hε ht f
  exact key _ _ _ _ (h k k₀ x B) (h k' k₀ x B)

/-! ### A synthetic client: a masked one-time pad with public inputs -/

/-- The two Boolean shares `(r, b ⊕ r)` of a bit `b` under the mask `r`. -/
private def padShares (b r : Bool) : Bool → Bool :=
  fun i => cond i (xor b r) r

/-- The share views of the masked value `k ⊕ x` (key `k`, public input `x`), with a uniform
mask. -/
private noncomputable def padLaw (k x : Bool) : Measure (Bool → Bool) :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac (padShares (xor k x) false) +
    Measure.dirac (padShares (xor k x) true))

private instance (k x : Bool) : IsProbabilityMeasure (padLaw k x) :=
  ⟨by simp [padLaw, ← two_mul, ENNReal.mul_inv_cancel]⟩

/-- Every single share is uniform, whatever the key and the input: average over the law as an
integral. -/
private theorem padLaw_marginal (k x i : Bool) (h : Bool → ℝ) :
    ∑ y, (padLaw k x).real {y} * h (y i) =
      ∑ u : Bool, (fun _ _ _ _ => (1 / 2 : ℝ)) k x i u * h u := by
  have e := integral_fintype (μ := padLaw k x) (f := fun y : Bool → Bool => h (y i))
    Integrable.of_finite
  simp only [smul_eq_mul] at e
  rw [← e, padLaw, integral_smul_measure, integral_add_measure Integrable.of_finite
    Integrable.of_finite, integral_dirac, integral_dirac]
  cases i <;> cases xor k x <;> simp [padShares] <;> ring

/-- Each share leaks its value in one sample. -/
private def padLeak {N : ℕ} (_ : Fin N) (_ : Bool) (u : Bool) : Fin 1 → ℝ :=
  fun _ => if u then 1 else 0

/-- A masked one-time pad `k ⊕ x j` under a fixed key bit `k` with a public input bit `x j` per
trace, both shares leaking into one sample with noise variance `100`. The output `k ⊕ x j` is
public. Over `100` traces, any test on the inputs, outputs and traces gains at most `1 / 8` over
the same test run on traces under a reference key (`decide +kernel` through
`advantageBoundOk`). -/
private example (k k' k₀ : Bool) (x : Fin 100 → Bool)
    (B : (Fin 100 → Bool) → (Fin 100 → Bool) → Set (Fin 100 → Fin 1 → ℝ)) :
    |(Measure.pi fun j => gaussianMixture (padLaw k (x j)) (fun y => ∑ i, padLeak j i (y i))
          100).real (B x fun j => xor k (x j)) -
        (Measure.pi fun j => gaussianMixture (padLaw k' (x j)) (fun y => ∑ i, padLeak j i (y i))
          100).real (B x fun j => xor k' (x j))| ≤
      |(Measure.pi fun j => gaussianMixture (padLaw k₀ (x j)) (fun y => ∑ i, padLeak j i (y i))
          100).real (B x fun j => xor k (x j)) -
        (Measure.pi fun j => gaussianMixture (padLaw k₀ (x j)) (fun y => ∑ i, padLeak j i (y i))
          100).real (B x fun j => xor k' (x j))| + 2 * ((1 / 16 : ℚ) : ℝ) := by
  have hok : advantageBoundOk (2 ^ 64) 30 1 0 100 100 (1 / 16) = true := by decide +kernel
  refine abs_measureReal_pi_gaussianMixture_publicData_sub_le_add padLaw _ padLaw_marginal
    (A := fun _ => 1 / 2) (τ := fun _ => 0) (R := ((1 : ℚ) : ℝ)) (ε := ((0 : ℚ) : ℝ))
    (σsq := ((100 : ℚ) : ℝ)) (Z := fun _ => 1 / 2) (z := fun _ _ _ => 1 / 2) (by norm_num)
    (by norm_num) (fun _ _ _ _ u => ?_) (fun _ _ u => ?_) (fun _ _ _ _ _ => by simp)
    (by norm_num) (by norm_num) (sqrt_exp_mul_residualCost_le_of_advantageBoundOk hok) _ _ _ _ _ _
  · cases u <;> norm_num [padLeak]
  · cases u <;> norm_num [padLeak]

end Cslib.Probability
