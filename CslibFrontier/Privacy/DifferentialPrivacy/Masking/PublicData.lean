/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Masking.Chain
public import CslibFrontier.Privacy.DifferentialPrivacy.Masking.WholeTrace
import CslibFrontier.Privacy.DifferentialPrivacy.Masking.AdvantageCheck

/-!
# Masked traces with public inputs and outputs

A masked circuit evaluates a function of a fixed secret key `k` and a public input `x j` that
changes from trace to trace (for a block cipher, the plaintext of block `j`); its public output is
`f k (x j)` (the ciphertext). The leakage components of trace `j` therefore depend on the
per-trace secret `(k, x j)`, and
`Cslib.Probability.abs_measureReal_pi_gaussianMixture_components_sub_le` (with secrets `K × X`)
compares the traces under two keys input by input:

* **A simulator from public data**
  (`Cslib.Probability.abs_measureReal_pi_gaussianMixture_publicData_sub_le`). Replacing the traces
  under the key `k` by traces under a fixed reference key `k₀`, with the same inputs and
  independent noise and randomness, changes the acceptance probability of any test on the traces
  by at most `t = √(exp (N · residualCost R ε σsq) - 1) / 2`. The component hypotheses compare the
  two keys at the same input `x j` only, so a component that carries the public input itself (or
  any function of it alone) is exact, `τ i = 0`.
* **Traces versus black-box access**
  (`Cslib.Probability.abs_measureReal_pi_gaussianMixture_publicData_sub_le_add`). A test sees the
  public inputs, the public outputs and the `N` traces. For two keys `k` and `k'`, its advantage is
  at most the advantage of the simulated test, which runs it on the true public data and on traces
  under `k₀` and so depends on the keys only through the public outputs, plus `2 t`.

* **One-dependent records**
  (`Cslib.Probability.abs_measureReal_chainTraceLaw_publicData_sub_le_add`, kernel-checked form
  `Cslib.Probability.abs_measureReal_chainTraceLaw_publicData_sub_le_add_of_chainAdvantageOk`).
  The same comparison for the records of `Cslib.Probability.abs_measureReal_chainTraceLaw_sub_le`,
  where record `j` may read the randomness of the block before it (for a block cipher, state
  carried from one block to the next): with that theorem's hypotheses for every pair of keys at the
  fixed inputs, traces add at most `2 t` to the simulated test, with `t` the one-dependent bound.

A component that carries an unmasked value depending on the key, such as the public output
`f k (x j)` itself, is not exact: its marginals under `k` and `k₀` differ, and its total variation
`τ i` enters the mean shift `ε`. The inputs are fixed before the traces are taken (non-adaptive
inputs). A test is a family of sets of trace records indexed by the public data, so it may use
the public data in any way. The statements and proofs are ours.

## Main results

* `Cslib.Probability.abs_measureReal_pi_gaussianMixture_publicData_sub_le`
* `Cslib.Probability.abs_measureReal_pi_gaussianMixture_publicData_sub_le_add`
* `Cslib.Probability.abs_measureReal_chainTraceLaw_publicData_sub_le_add`
* `Cslib.Probability.abs_measureReal_chainTraceLaw_publicData_sub_le_add_of_chainAdvantageOk`
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal ENNReal

variable {K X Y ι : Type*} [Fintype ι] [DecidableEq ι] {U : ι → Type*} [∀ i, Fintype (U i)]
  [∀ i, MeasurableSpace (U i)] [∀ i, MeasurableSingletonClass (U i)]

/-- **A simulator from public data.** Trace `j` of `N` is taken under the key `k` and the public
input `x j`: its component views have the joint law `μ k (x j)` with single marginals
`ν k (x j) i`, and sample `n` is `∑ i, ℓ j i (y i) n` plus Gaussian noise of variance
`v ≥ σsq > 0`. If, at every input `x j`, the components satisfy the hypotheses of
`abs_measureReal_pi_gaussianMixture_components_sub_le` for the key `k` against a reference key
`k₀`, then replacing the traces by traces under `k₀` with the same inputs changes the acceptance
probability of any test `B` by at most `√(exp (N · residualCost R ε σsq) - 1) / 2`. -/
theorem abs_measureReal_pi_gaussianMixture_publicData_sub_le (μ : K → X → Measure (∀ i, U i))
    [∀ k x, IsProbabilityMeasure (μ k x)] (ν : K → X → ∀ i, U i → ℝ)
    (hμ : ∀ k x i (h : U i → ℝ), ∑ y, (μ k x).real {y} * h (y i) = ∑ u, ν k x i u * h u)
    {N d : ℕ} {ℓ : Fin N → ∀ i, U i → Fin d → ℝ} {A τ : ι → ℝ} {R ε σsq : ℝ} {v : ℝ≥0}
    (hσ : 0 < σsq) (hv : σsq ≤ v) (k k₀ : K) (x : Fin N → X)
    (hA : ∀ j i u, ∑ n, (ℓ j i u n - ∑ u', ν k (x j) i u' * ℓ j i u' n) ^ 2 ≤ A i ^ 2)
    (hA₀ : ∀ j i u, ∑ n, (ℓ j i u n - ∑ u', ν k₀ (x j) i u' * ℓ j i u' n) ^ 2 ≤ A i ^ 2)
    {Z : ι → ℝ} {z : Fin N → ι → Fin d → ℝ} (hZ : ∀ j i u, ∑ n, (ℓ j i u n - z j i n) ^ 2 ≤ Z i ^ 2)
    (hτ : ∀ j i, ∑ u, |ν k (x j) i u - ν k₀ (x j) i u| ≤ 2 * τ i) (hR : ∑ i, |A i| ≤ R)
    (hε : ∑ i, 2 * |Z i| * τ i ≤ ε) (B : Set (Fin N → Fin d → ℝ)) :
    |(Measure.pi fun j => gaussianMixture (μ k (x j)) (fun y => ∑ i, ℓ j i (y i)) v).real B -
        (Measure.pi fun j => gaussianMixture (μ k₀ (x j)) (fun y => ∑ i, ℓ j i (y i)) v).real B| ≤
      √(exp (N * residualCost R ε σsq) - 1) / 2 :=
  have : ∀ s : K × X, IsProbabilityMeasure (μ s.1 s.2) := fun _ => inferInstance
  abs_measureReal_pi_gaussianMixture_components_sub_le (fun s : K × X => μ s.1 s.2)
    (fun s => ν s.1 s.2) (fun s => hμ s.1 s.2) hσ hv (fun j => (k, x j)) (fun j => (k₀, x j))
    hA hA₀ hZ hτ hR hε B

/-- **Traces add at most `2 t` to black-box access.** In the setting of
`abs_measureReal_pi_gaussianMixture_publicData_sub_le`, with the hypotheses for every key against
the reference key `k₀` at the inputs `x`, the advantage of a test `B` on the public inputs, the
public outputs and the traces between keys `k` and `k'` is at most the advantage of the simulated
test plus `2 t`, `t = √(exp (N · residualCost R ε σsq) - 1) / 2`. The simulated test runs `B` on
the true public data and on traces under `k₀`, so it depends on the keys only through the public
outputs; it vanishes when the two keys give the same outputs on `x`. -/
theorem abs_measureReal_pi_gaussianMixture_publicData_sub_le_add (μ : K → X → Measure (∀ i, U i))
    [∀ k x, IsProbabilityMeasure (μ k x)] (ν : K → X → ∀ i, U i → ℝ)
    (hμ : ∀ k x i (h : U i → ℝ), ∑ y, (μ k x).real {y} * h (y i) = ∑ u, ν k x i u * h u)
    {N d : ℕ} {ℓ : Fin N → ∀ i, U i → Fin d → ℝ} {A τ : ι → ℝ} {R ε σsq : ℝ} {v : ℝ≥0}
    (hσ : 0 < σsq) (hv : σsq ≤ v) (k k' k₀ : K) (x : Fin N → X)
    (hA : ∀ k j i u, ∑ n, (ℓ j i u n - ∑ u', ν k (x j) i u' * ℓ j i u' n) ^ 2 ≤ A i ^ 2)
    {Z : ι → ℝ} {z : Fin N → ι → Fin d → ℝ} (hZ : ∀ j i u, ∑ n, (ℓ j i u n - z j i n) ^ 2 ≤ Z i ^ 2)
    (hτ : ∀ k j i, ∑ u, |ν k (x j) i u - ν k₀ (x j) i u| ≤ 2 * τ i) (hR : ∑ i, |A i| ≤ R)
    (hε : ∑ i, 2 * |Z i| * τ i ≤ ε) (f : K → X → Y)
    (B : (Fin N → X) → (Fin N → Y) → Set (Fin N → Fin d → ℝ)) :
    |(Measure.pi fun j => gaussianMixture (μ k (x j)) (fun y => ∑ i, ℓ j i (y i)) v).real
          (B x fun j => f k (x j)) -
        (Measure.pi fun j => gaussianMixture (μ k' (x j)) (fun y => ∑ i, ℓ j i (y i)) v).real
          (B x fun j => f k' (x j))| ≤
      |(Measure.pi fun j => gaussianMixture (μ k₀ (x j)) (fun y => ∑ i, ℓ j i (y i)) v).real
          (B x fun j => f k (x j)) -
        (Measure.pi fun j => gaussianMixture (μ k₀ (x j)) (fun y => ∑ i, ℓ j i (y i)) v).real
          (B x fun j => f k' (x j))| + √(exp (N * residualCost R ε σsq) - 1) := by
  have h (k : K) := abs_measureReal_pi_gaussianMixture_publicData_sub_le μ ν hμ hσ hv k k₀ x
    (hA k) (hA k₀) hZ (hτ k) hR hε
  have h1 := h k (B x fun j => f k (x j))
  have h2 := h k' (B x fun j => f k' (x j))
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [le_abs_self ((Measure.pi fun j => gaussianMixture (μ k₀ (x j))
    (fun y => ∑ i, ℓ j i (y i)) v).real (B x fun j => f k (x j)) - (Measure.pi fun j =>
      gaussianMixture (μ k₀ (x j)) (fun y => ∑ i, ℓ j i (y i)) v).real (B x fun j => f k' (x j))),
    neg_abs_le ((Measure.pi fun j => gaussianMixture (μ k₀ (x j))
    (fun y => ∑ i, ℓ j i (y i)) v).real (B x fun j => f k (x j)) - (Measure.pi fun j =>
      gaussianMixture (μ k₀ (x j)) (fun y => ∑ i, ℓ j i (y i)) v).real (B x fun j => f k' (x j)))]

/-! ### A synthetic client: a masked one-time pad with a leaking public input -/

/-- The views of the masked value `b` under the mask `r` with public input `x`: the input itself
(`none`) and the two Boolean shares `r`, `b ⊕ r` (`some false`, `some true`). -/
private def padShares (b r x : Bool) : Option Bool → Bool :=
  fun i => i.elim x fun i => cond i (xor b r) r

/-- The views of the masked value `k ⊕ x` (key `k`, public input `x`), with a uniform mask. -/
private noncomputable def padLaw (k x : Bool) : Measure (Option Bool → Bool) :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac (padShares (xor k x) false x) +
    Measure.dirac (padShares (xor k x) true x))

private instance (k x : Bool) : IsProbabilityMeasure (padLaw k x) :=
  ⟨by simp [padLaw, ← two_mul, ENNReal.mul_inv_cancel]⟩

/-- The single marginals: the input view is the input, every share is uniform. -/
private noncomputable def padMarginal (x : Bool) (i : Option Bool) (u : Bool) : ℝ :=
  i.elim (if u = x then 1 else 0) fun _ => 1 / 2

/-- The single marginals of `padLaw k x` depend on the input only: average over the law as an
integral. -/
private theorem padLaw_marginal (k x : Bool) (i : Option Bool) (h : Bool → ℝ) :
    ∑ y, (padLaw k x).real {y} * h (y i) = ∑ u, padMarginal x i u * h u := by
  have e := integral_fintype (μ := padLaw k x) (f := fun y : Option Bool → Bool => h (y i))
    Integrable.of_finite
  simp only [smul_eq_mul] at e
  rw [← e, padLaw, integral_smul_measure, integral_add_measure Integrable.of_finite
    Integrable.of_finite, integral_dirac, integral_dirac]
  rcases i with _ | i <;> cases x <;> cases k <;> (try cases i) <;>
    simp [padShares, padMarginal] <;> ring

/-- Every view leaks its value in one sample. -/
private def padLeak {N : ℕ} (_ : Fin N) (_ : Option Bool) (u : Bool) : Fin 1 → ℝ :=
  fun _ => if u then 1 else 0

/-- A masked one-time pad `k ⊕ x j` under a fixed key bit `k` with a public input bit `x j` per
trace: the input and both shares leak into one sample with noise variance `400`, and the output
`k ⊕ x j` is public. The input component is exact (`τ = 0`) because the simulator sees the same
input. Over `100` traces, any test on the inputs, outputs and traces gains at most `1 / 8` over
the same test run on traces under a reference key (`decide +kernel` through
`advantageBoundOk`). -/
private example (k k' k₀ : Bool) (x : Fin 100 → Bool)
    (B : (Fin 100 → Bool) → (Fin 100 → Bool) → Set (Fin 100 → Fin 1 → ℝ)) :
    |(Measure.pi fun j => gaussianMixture (padLaw k (x j)) (fun y => ∑ i, padLeak j i (y i))
          400).real (B x fun j => xor k (x j)) -
        (Measure.pi fun j => gaussianMixture (padLaw k' (x j)) (fun y => ∑ i, padLeak j i (y i))
          400).real (B x fun j => xor k' (x j))| ≤
      |(Measure.pi fun j => gaussianMixture (padLaw k₀ (x j)) (fun y => ∑ i, padLeak j i (y i))
          400).real (B x fun j => xor k (x j)) -
        (Measure.pi fun j => gaussianMixture (padLaw k₀ (x j)) (fun y => ∑ i, padLeak j i (y i))
          400).real (B x fun j => xor k' (x j))| + 1 / 8 := by
  have hok : advantageBoundOk (2 ^ 64) 30 2 0 400 100 (1 / 16) = true := by decide +kernel
  have ht := sqrt_exp_mul_residualCost_le_of_advantageBoundOk hok
  refine (abs_measureReal_pi_gaussianMixture_publicData_sub_le_add padLaw
    (fun _ => padMarginal) (fun k => padLaw_marginal k)
    (A := fun i => i.elim 1 fun _ => 1 / 2) (τ := fun _ => 0) (R := ((2 : ℚ) : ℝ))
    (ε := ((0 : ℚ) : ℝ)) (σsq := ((400 : ℚ) : ℝ)) (v := 400) (Z := fun _ => 1 / 2)
    (z := fun _ _ _ => 1 / 2) (by norm_num) (by norm_num) k k' k₀ x (fun _ j i u => ?_)
    (fun _ _ u => ?_) (fun _ _ _ => by simp) (by norm_num [Fintype.sum_option])
    (by norm_num) xor B).trans ?_
  · rcases i with _ | i <;> cases u <;> cases x j <;> norm_num [padLeak, padMarginal]
  · cases u <;> norm_num [padLeak]
  · push_cast at ht
    linarith

/-! ### One-dependent records -/

/-- The triangle step behind the black-box comparisons: if the law under every key is within `t`
of the law under `k₀` on every set, a test that also sees the public outputs gains at most `2 t`
over the same test run under `k₀`. -/
private theorem abs_real_sub_le_add_of_simulator {K Y Ω : Type*} [MeasurableSpace Ω]
    (P : K → Measure Ω) {t : ℝ} (k₀ : K) (hP : ∀ k A, |(P k).real A - (P k₀).real A| ≤ t)
    (k k' : K) (o : K → Y) (B : Y → Set Ω) :
    |(P k).real (B (o k)) - (P k').real (B (o k'))| ≤
      |(P k₀).real (B (o k)) - (P k₀).real (B (o k'))| + 2 * t := by
  have h1 := hP k (B (o k))
  have h2 := hP k' (B (o k'))
  set D := (P k₀).real (B (o k)) - (P k₀).real (B (o k'))
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [le_abs_self D, neg_abs_le D]

/-- **Traces add at most `2 t` to black-box access, for one-dependent records.** The records of
`abs_measureReal_chainTraceLaw_sub_le` are taken under the key `k` at public inputs `x` fixed in
advance, so the block weights `p k` and the records `L k` may depend on `x`: record `j` may read
the state that the block before it carries over. With that theorem's hypotheses for every pair
of keys at these inputs, the advantage of a test `B` on the public inputs, the public outputs
`f k (x j)` and the `q` records between keys `k` and `k'` is at most the advantage of the
simulated test, which runs `B` on the true public data and on records under a reference key `k₀`
(so it depends on the keys only through the public outputs), plus `2 t` with
`t = √(exp (q (κ - 1)) - 1) + √(exp (q ε² / σsq) - 1) / 2`. -/
theorem abs_measureReal_chainTraceLaw_publicData_sub_le_add {K X Y W : Type*} [Fintype W]
    {q d : ℕ} (p : K → Fin (q + 1) → W → ℝ) (hp : ∀ k i w, 0 ≤ p k i w)
    (hp1 : ∀ k i, ∑ w, p k i w = 1) (L : K → Fin q → W → W → Fin d → ℝ)
    {m : K → Fin q → Fin d → ℝ}
    (hm : ∀ k j n, ∑ a, ∑ b, p k j.castSucc a * p k j.succ b * L k j a b n = m k j n)
    {R ε σsq κ θ : ℝ} {v : ℝ≥0} (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hR : ∀ k j a b, ∑ n, (L k j a b n - m k j n) ^ 2 ≤ R ^ 2)
    (hε : ∀ k k' j, ∑ n, (m k j n - m k' j n) ^ 2 ≤ ε ^ 2) (hθ : 0 ≤ θ)
    (hκ : cosh (R ^ 2 / σsq) + sinh (R ^ 2 / σsq) * θ ≤ κ)
    (hκθ : sinh (R ^ 2 / σsq) * (1 + 2 * θ) ≤ θ * κ) (k k' k₀ : K) (x : Fin q → X)
    (f : K → X → Y) (B : (Fin q → X) → (Fin q → Y) → Set (Fin q × Fin d → ℝ)) :
    |(chainTraceLaw (p k) (L k) v).real (B x fun j => f k (x j)) -
        (chainTraceLaw (p k') (L k') v).real (B x fun j => f k' (x j))| ≤
      |(chainTraceLaw (p k₀) (L k₀) v).real (B x fun j => f k (x j)) -
          (chainTraceLaw (p k₀) (L k₀) v).real (B x fun j => f k' (x j))| +
        2 * (√(exp (q * (κ - 1)) - 1) + √(exp (q * ε ^ 2 / σsq) - 1) / 2) :=
  abs_real_sub_le_add_of_simulator (fun k => chainTraceLaw (p k) (L k) v) k₀
    (fun k => abs_measureReal_chainTraceLaw_sub_le p hp hp1 L hm hσ hv hR hε hθ hκ hκθ k k₀) k k'
    (fun k j => f k (x j)) (B x)

/-- **The kernel-checked form.** In the setting of
`abs_measureReal_chainTraceLaw_publicData_sub_le_add` with rational parameters, if
`chainAdvantageOk D r R ε σsq κ θ q t₁ t₂` holds, traces add at most `2 (t₁ + t₂)` to the
simulated test. -/
theorem abs_measureReal_chainTraceLaw_publicData_sub_le_add_of_chainAdvantageOk
    {K X Y W : Type*} [Fintype W] {q d : ℕ} (p : K → Fin (q + 1) → W → ℝ)
    (hp : ∀ k i w, 0 ≤ p k i w) (hp1 : ∀ k i, ∑ w, p k i w = 1)
    (L : K → Fin q → W → W → Fin d → ℝ) {m : K → Fin q → Fin d → ℝ}
    (hm : ∀ k j n, ∑ a, ∑ b, p k j.castSucc a * p k j.succ b * L k j a b n = m k j n)
    {R ε σsq κ θ t₁ t₂ : ℚ} {D r : ℕ} (hok : chainAdvantageOk D r R ε σsq κ θ q t₁ t₂ = true)
    {v : ℝ≥0} (hv : (σsq : ℝ) ≤ v)
    (hR : ∀ k j a b, ∑ n, (L k j a b n - m k j n) ^ 2 ≤ (R : ℝ) ^ 2)
    (hε : ∀ k k' j, ∑ n, (m k j n - m k' j n) ^ 2 ≤ (ε : ℝ) ^ 2) (k k' k₀ : K) (x : Fin q → X)
    (f : K → X → Y) (B : (Fin q → X) → (Fin q → Y) → Set (Fin q × Fin d → ℝ)) :
    |(chainTraceLaw (p k) (L k) v).real (B x fun j => f k (x j)) -
        (chainTraceLaw (p k') (L k') v).real (B x fun j => f k' (x j))| ≤
      |(chainTraceLaw (p k₀) (L k₀) v).real (B x fun j => f k (x j)) -
          (chainTraceLaw (p k₀) (L k₀) v).real (B x fun j => f k' (x j))| +
        2 * ((t₁ : ℝ) + t₂) :=
  abs_real_sub_le_add_of_simulator (fun k => chainTraceLaw (p k) (L k) v) k₀
    (fun k => abs_measureReal_chainTraceLaw_sub_le_of_chainAdvantageOk p hp hp1 L hm hok hv hR hε
      k k₀) k k' (fun k j => f k (x j)) (B x)

/-! ### A synthetic client: a masked pad carried across blocks -/

/-- Record `j` of a masked pad `k ⊕ x j` (key bit `k`, public input bit `x j`): the data share
`k ⊕ x j ⊕ a` under the mask `a` of the block before it, and the fresh mask `b` of its own block,
leaked as the sum of their bits in one sample. Consecutive records share a mask. -/
private noncomputable def padChainLeak {q : ℕ} (x : Fin q → Bool) (k : Bool) (j : Fin q)
    (a b : Bool) (_ : Fin 1) : ℝ :=
  (if xor (xor k (x j)) a then 1 else 0) + if b then 1 else 0

private theorem padChainLeak_mean {q : ℕ} (x : Fin q → Bool) (k : Bool) (j : Fin q)
    (n : Fin 1) : ∑ a, ∑ b, (1 / 2 : ℝ) * (1 / 2) * padChainLeak x k j a b n = 1 := by
  cases k <;> cases h : x j <;> simp [padChainLeak, h] <;> norm_num

private theorem padChainLeak_dev {q : ℕ} (x : Fin q → Bool) (k : Bool) (j : Fin q)
    (a b : Bool) : ∑ n, (padChainLeak x k j a b n - 1) ^ 2 ≤ (1 : ℝ) ^ 2 := by
  cases k <;> cases h : x j <;> cases a <;> cases b <;> simp [padChainLeak, h]

/-- `10⁶` records of the carried masked pad at noise variance `10⁴`, with the public inputs and
the public outputs `k ⊕ x j`: any test on all of them gains at most `0.302` over the same test
run on records under a reference key (`decide +kernel` through `chainAdvantageOk`). -/
private example (k k' k₀ : Bool) (x : Fin 1000000 → Bool)
    (B : (Fin 1000000 → Bool) → (Fin 1000000 → Bool) → Set (Fin 1000000 × Fin 1 → ℝ)) :
    |(chainTraceLaw (fun _ _ => (1 / 2 : ℝ)) (padChainLeak x k) 10000).real
          (B x fun j => xor k (x j)) -
        (chainTraceLaw (fun _ _ => (1 / 2 : ℝ)) (padChainLeak x k') 10000).real
          (B x fun j => xor k' (x j))| ≤
      |(chainTraceLaw (fun _ _ => (1 / 2 : ℝ)) (padChainLeak x k₀) 10000).real
          (B x fun j => xor k (x j)) -
        (chainTraceLaw (fun _ _ => (1 / 2 : ℝ)) (padChainLeak x k₀) 10000).real
          (B x fun j => xor k' (x j))| + 302 / 1000 := by
  have hok : chainAdvantageOk (2 ^ 64) 30 1 0 10000 (1 + 1 / 50000000) (11 / 100000) 1000000
      (3 / 20) (1 / 1000) = true := by
    decide +kernel
  have h := abs_measureReal_chainTraceLaw_publicData_sub_le_add_of_chainAdvantageOk
    (fun _ _ _ => (1 / 2 : ℝ)) (fun _ _ _ => by norm_num) (fun _ _ => by simp) (padChainLeak x)
    (m := fun _ _ _ => 1) (fun k j n => padChainLeak_mean x k j n) hok (v := 10000)
    (by norm_num) (fun k j a b => by simpa using padChainLeak_dev x k j a b)
    (fun _ _ _ => by simp) k k' k₀ x xor B
  norm_num at h ⊢
  linarith

end Cslib.Probability
