/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Masking.Chain

/-!
# One-dependent records that are sums of view components

`Cslib.Probability.abs_measureReal_chainTraceLaw_sub_le` bounds the advantage of every test on
`q` one-dependent records from two numbers: the radius `R` of every record around its mean and
the distance `ε` of the means of two secrets. This file computes both when every record is a sum
of finitely many **components**, component `i` a fixed vector `ℓ i u` of a **view**
`u = V s j i a b` with finitely many values, read from the blocks `a`, `b` the record spans.

**Setting.** Under secret `s`, block `i` of `q + 1` blocks has value `w i` with weight
`p s i (w i)`, independently across blocks, and record `j` is
`∑ i, ℓ i (V s j i (w j) (w (j + 1)))` (`Cslib.Probability.componentRecord`). The law of the view
of component `i` in record `j` is `Cslib.Probability.chainViewWeight p V s j i`.

**The bounds.** If every `ℓ i u` is within `Z i` (Euclidean norm) of a centre `c i`:
* every record is within `R = ∑ i, 2 |Z i|` of its mean
  (`Cslib.Probability.sum_sq_componentRecord_sub_le`): the record is the mean under a point mass,
  whose total variation from any law is at most `1`;
* if the view laws of component `i` under two secrets are within total variation `τ i`
  (`∑ u, |ν u - ν' u| ≤ 2 τ i`), the means are within `ε = ∑ i, 2 |Z i| τ i`
  (`Cslib.Probability.sum_sq_componentMean_sub_le`, from
  `Cslib.Probability.sum_sq_mean_sub_le_of_tv`).

Only the single view laws enter, not the joint law of the views of one record: the radius is
the triangle inequality over the components, as in
`Cslib.Probability.pairwiseClose_pi_gaussianMixture_components_wholeTrace` for independent
traces. A view may read both blocks, so components that straddle the boundary between two
records are allowed.

The statements and proofs are ours.

## Main definitions

* `Cslib.Probability.chainViewWeight`: the law of a component's view in a record.
* `Cslib.Probability.componentRecord`, `Cslib.Probability.componentMean`: the record and its
  mean.

## Main results

* `Cslib.Probability.abs_measureReal_chainTraceLaw_components_sub_le`: the advantage bound with
  `R = ∑ i, 2 |Z i|` and `ε = ∑ i, 2 |Z i| τ i`.
* `Cslib.Probability.abs_measureReal_chainTraceLaw_components_sub_le_of_chainAdvantageOk`: its
  kernel-checked form.
-/

public section

namespace Cslib.Probability

open MeasureTheory Finset Real
open scoped NNReal

variable {S W ι : Type*} [Fintype W] [Fintype ι] {U : ι → Type*} [∀ i, Fintype (U i)]
  [∀ i, DecidableEq (U i)] {q d : ℕ}

/-- **The law of a component's view**: the weight of value `u` of the view `V s j i` of record
`j` under secret `s`. -/
@[expose] noncomputable def chainViewWeight (p : S → Fin (q + 1) → W → ℝ)
    (V : S → Fin q → ∀ i, W → W → U i) (s : S) (j : Fin q) (i : ι) (u : U i) : ℝ :=
  ∑ a, ∑ b, p s j.castSucc a * p s j.succ b * if V s j i a b = u then 1 else 0

/-- **The component-sum record**: record `j` under `s` on blocks `a`, `b`. -/
@[expose] noncomputable def componentRecord (V : S → Fin q → ∀ i, W → W → U i)
    (ℓ : ∀ i, U i → Fin d → ℝ) (s : S) (j : Fin q) (a b : W) (k : Fin d) : ℝ :=
  ∑ i, ℓ i (V s j i a b) k

/-- **Its mean**, component by component through the view laws. -/
@[expose] noncomputable def componentMean (p : S → Fin (q + 1) → W → ℝ)
    (V : S → Fin q → ∀ i, W → W → U i) (ℓ : ∀ i, U i → Fin d → ℝ) (s : S) (j : Fin q)
    (k : Fin d) : ℝ :=
  ∑ i, ∑ u, chainViewWeight p V s j i u * ℓ i u k

/-- A sum over the values of a view picks the value taken. -/
private theorem sum_ite_mul {α : Type*} [Fintype α] [DecidableEq α] (v : α) (g : α → ℝ) :
    ∑ u, (if v = u then (1 : ℝ) else 0) * g u = g v := by
  simp

theorem sum_sum_mul_componentRecord (p : S → Fin (q + 1) → W → ℝ)
    (V : S → Fin q → ∀ i, W → W → U i) (ℓ : ∀ i, U i → Fin d → ℝ) (s : S) (j : Fin q)
    (k : Fin d) :
    ∑ a, ∑ b, p s j.castSucc a * p s j.succ b * componentRecord V ℓ s j a b k =
      componentMean p V ℓ s j k := by
  have lhs : ∑ a, ∑ b, p s j.castSucc a * p s j.succ b * componentRecord V ℓ s j a b k =
      ∑ i, ∑ a, ∑ b, p s j.castSucc a * p s j.succ b * ℓ i (V s j i a b) k := by
    simp only [componentRecord, mul_sum]
    calc _ = ∑ a, ∑ i, ∑ b, p s j.castSucc a * p s j.succ b * ℓ i (V s j i a b) k :=
          sum_congr rfl fun a _ => sum_comm
      _ = _ := sum_comm
  rw [lhs, componentMean]
  refine sum_congr rfl fun i _ => ?_
  calc ∑ a, ∑ b, p s j.castSucc a * p s j.succ b * ℓ i (V s j i a b) k
      = ∑ a, ∑ b, ∑ u, p s j.castSucc a * p s j.succ b *
          (if V s j i a b = u then 1 else 0) * ℓ i u k :=
        sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
          rw [← sum_ite_mul (V s j i a b) (fun u => ℓ i u k), mul_sum]
          exact sum_congr rfl fun u _ => by ring
    _ = ∑ a, ∑ u, ∑ b, p s j.castSucc a * p s j.succ b *
          (if V s j i a b = u then 1 else 0) * ℓ i u k := sum_congr rfl fun a _ => sum_comm
    _ = ∑ u, ∑ a, ∑ b, p s j.castSucc a * p s j.succ b *
          (if V s j i a b = u then 1 else 0) * ℓ i u k := sum_comm
    _ = _ := by simp only [chainViewWeight, sum_mul]

omit [Fintype ι] in
theorem sum_chainViewWeight {p : S → Fin (q + 1) → W → ℝ} (hp1 : ∀ s i, ∑ w, p s i w = 1)
    (V : S → Fin q → ∀ i, W → W → U i) (s : S) (j : Fin q) (i : ι) :
    ∑ u, chainViewWeight p V s j i u = 1 := by
  simp only [chainViewWeight]
  rw [sum_comm]
  calc _ = ∑ a, ∑ b, p s j.castSucc a * p s j.succ b := by
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_
        rw [← mul_sum]
        simp
    _ = 1 := by simp [← mul_sum, hp1]

/-- **Every record is within `∑ i, 2 |Z i|` of its mean.** -/
theorem sum_sq_componentRecord_sub_le {p : S → Fin (q + 1) → W → ℝ}
    (hp1 : ∀ s i, ∑ w, p s i w = 1) (hp : ∀ s i w, 0 ≤ p s i w)
    (V : S → Fin q → ∀ i, W → W → U i) (ℓ : ∀ i, U i → Fin d → ℝ) (c : ι → Fin d → ℝ)
    {Z : ι → ℝ} (hZ : ∀ i u, ∑ k, (ℓ i u k - c i k) ^ 2 ≤ Z i ^ 2) (s : S) (j : Fin q)
    (a b : W) :
    ∑ k, (componentRecord V ℓ s j a b k - componentMean p V ℓ s j k) ^ 2 ≤
      (∑ i, 2 * |Z i|) ^ 2 := by
  have hν0 (i : ι) (u : U i) : 0 ≤ chainViewWeight p V s j i u :=
    sum_nonneg fun a _ => sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (hp _ _ _) (hp _ _ _)) (by split_ifs <;> norm_num)
  have h := sum_sq_mean_sub_le_of_tv (ν := fun i u => if V s j i a b = u then (1 : ℝ) else 0)
    (ν' := chainViewWeight p V s j) (ℓ := ℓ) (c := c) (Z := Z) (τ := fun _ => 1)
    (fun i => by simp) (sum_chainViewWeight hp1 V s j) hZ fun i => ?_
  · simp only [mul_one] at h
    refine le_of_eq_of_le ?_ h
    refine sum_congr rfl fun k _ => ?_
    simp only [componentRecord, componentMean, sum_ite_mul]
  · calc ∑ u, |(if V s j i a b = u then (1 : ℝ) else 0) - chainViewWeight p V s j i u|
        ≤ ∑ u, ((if V s j i a b = u then (1 : ℝ) else 0) + chainViewWeight p V s j i u) :=
          sum_le_sum fun u _ => (abs_sub _ _).trans (by
            rw [abs_of_nonneg (by split_ifs <;> norm_num), abs_of_nonneg (hν0 i u)])
      _ = 2 * 1 := by
          rw [sum_add_distrib, sum_chainViewWeight hp1 V s j i]
          simp
          norm_num

/-- **The means move by at most `∑ i, 2 |Z i| τ i`.** -/
theorem sum_sq_componentMean_sub_le {p : S → Fin (q + 1) → W → ℝ}
    (hp1 : ∀ s i, ∑ w, p s i w = 1) (V : S → Fin q → ∀ i, W → W → U i)
    (ℓ : ∀ i, U i → Fin d → ℝ) (c : ι → Fin d → ℝ) {Z τ : ι → ℝ}
    (hZ : ∀ i u, ∑ k, (ℓ i u k - c i k) ^ 2 ≤ Z i ^ 2)
    (hτ : ∀ s s' j i, ∑ u, |chainViewWeight p V s j i u - chainViewWeight p V s' j i u| ≤
      2 * τ i) (s s' : S) (j : Fin q) :
    ∑ k, (componentMean p V ℓ s j k - componentMean p V ℓ s' j k) ^ 2 ≤
      (∑ i, 2 * |Z i| * τ i) ^ 2 :=
  sum_sq_mean_sub_le_of_tv (sum_chainViewWeight hp1 V s j) (sum_chainViewWeight hp1 V s' j) hZ
    (hτ s s' j)

/-- **The advantage of one-dependent component-sum records.** In the setting of
`abs_measureReal_chainTraceLaw_sub_le`, if record `j` is `∑ i, ℓ i (V s j i a b)`, every `ℓ i u`
is within `Z i` of a centre and the view laws of component `i` of every record are within total
variation `τ i` between any two secrets, then every test on all `q` records has advantage at most
`√(exp (q (κ - 1)) - 1) + √(exp (q ε² / σsq) - 1) / 2` with `ε = ∑ i, 2 |Z i| τ i` and
`R = ∑ i, 2 |Z i|` in the conditions on `κ`, `θ`. -/
theorem abs_measureReal_chainTraceLaw_components_sub_le (p : S → Fin (q + 1) → W → ℝ)
    (hp : ∀ s i w, 0 ≤ p s i w) (hp1 : ∀ s i, ∑ w, p s i w = 1)
    (V : S → Fin q → ∀ i, W → W → U i) (ℓ : ∀ i, U i → Fin d → ℝ) (c : ι → Fin d → ℝ)
    {Z τ : ι → ℝ} (hZ : ∀ i u, ∑ k, (ℓ i u k - c i k) ^ 2 ≤ Z i ^ 2)
    (hτ : ∀ s s' j i, ∑ u, |chainViewWeight p V s j i u - chainViewWeight p V s' j i u| ≤
      2 * τ i) {σsq κ θ : ℝ} {v : ℝ≥0} (hσ : 0 < σsq) (hv : σsq ≤ v) (hθ : 0 ≤ θ)
    (hκ : cosh ((∑ i, 2 * |Z i|) ^ 2 / σsq) + sinh ((∑ i, 2 * |Z i|) ^ 2 / σsq) * θ ≤ κ)
    (hκθ : sinh ((∑ i, 2 * |Z i|) ^ 2 / σsq) * (1 + 2 * θ) ≤ θ * κ) (s s' : S)
    (A : Set (Fin q × Fin d → ℝ)) :
    |(chainTraceLaw (p s) (componentRecord V ℓ s) v).real A -
        (chainTraceLaw (p s') (componentRecord V ℓ s') v).real A| ≤
      √(exp (q * (κ - 1)) - 1) + √(exp (q * (∑ i, 2 * |Z i| * τ i) ^ 2 / σsq) - 1) / 2 :=
  abs_measureReal_chainTraceLaw_sub_le p hp hp1 (componentRecord V ℓ) (m := componentMean p V ℓ)
    (sum_sum_mul_componentRecord p V ℓ) hσ hv (sum_sq_componentRecord_sub_le hp1 hp V ℓ c hZ)
    (sum_sq_componentMean_sub_le hp1 V ℓ c hZ hτ) hθ hκ hκθ s s' A

/-- **The kernel-checked form**, with rational `R ≥ ∑ i, 2 |Z i|` and `ε ≥ ∑ i, 2 |Z i| τ i`: if
`chainAdvantageOk D r R ε σsq κ θ q t₁ t₂` holds, every test on the `q` component-sum records has
advantage at most `t₁ + t₂`. -/
theorem abs_measureReal_chainTraceLaw_components_sub_le_of_chainAdvantageOk
    (p : S → Fin (q + 1) → W → ℝ) (hp : ∀ s i w, 0 ≤ p s i w) (hp1 : ∀ s i, ∑ w, p s i w = 1)
    (V : S → Fin q → ∀ i, W → W → U i) (ℓ : ∀ i, U i → Fin d → ℝ) (c : ι → Fin d → ℝ)
    {Z τ : ι → ℝ} (hZ : ∀ i u, ∑ k, (ℓ i u k - c i k) ^ 2 ≤ Z i ^ 2)
    (hτ : ∀ s s' j i, ∑ u, |chainViewWeight p V s j i u - chainViewWeight p V s' j i u| ≤
      2 * τ i) (hτ0 : ∀ i, 0 ≤ τ i) {R ε σsq κ θ t₁ t₂ : ℚ} {D r : ℕ}
    (hok : chainAdvantageOk D r R ε σsq κ θ q t₁ t₂ = true) {v : ℝ≥0} (hv : (σsq : ℝ) ≤ v)
    (hRZ : ∑ i, 2 * |Z i| ≤ R) (hεZ : ∑ i, 2 * |Z i| * τ i ≤ ε) (s s' : S)
    (A : Set (Fin q × Fin d → ℝ)) :
    |(chainTraceLaw (p s) (componentRecord V ℓ s) v).real A -
        (chainTraceLaw (p s') (componentRecord V ℓ s') v).real A| ≤ t₁ + t₂ := by
  have hR0 : 0 ≤ ∑ i, 2 * |Z i| := sum_nonneg fun i _ => by positivity
  have hε0 : 0 ≤ ∑ i, 2 * |Z i| * τ i :=
    sum_nonneg fun i _ => mul_nonneg (by positivity) (hτ0 i)
  exact abs_measureReal_chainTraceLaw_sub_le_of_chainAdvantageOk p hp hp1 (componentRecord V ℓ)
    (m := componentMean p V ℓ) (sum_sum_mul_componentRecord p V ℓ) hok hv
    (fun s j a b => (sum_sq_componentRecord_sub_le hp1 hp V ℓ c hZ s j a b).trans
      (pow_le_pow_left₀ hR0 hRZ 2))
    (fun s s' j => (sum_sq_componentMean_sub_le hp1 V ℓ c hZ hτ s s' j).trans
      (pow_le_pow_left₀ hε0 hεZ 2)) s s' A

/-! ### A synthetic client: a masked pad carried across blocks, in two components -/

/-- The two views of record `j`: the data share `s ⊕ x j ⊕ a` under the mask `a` of the block
before it, and the fresh mask `b` of its own block. -/
private def padView {q : ℕ} (x : Fin q → Bool) (s : Bool) (j : Fin q) (i : Fin 2) (a b : Bool) :
    Bool :=
  if i = 0 then xor (xor s (x j)) a else b

/-- Each view leaks its bit. -/
private noncomputable def padLeak (_ : Fin 2) (u : Bool) (_ : Fin 1) : ℝ := if u then 1 else 0

private theorem padLeak_dev (i : Fin 2) (u : Bool) :
    ∑ k, (padLeak i u k - 1 / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
  cases u <;> norm_num [padLeak]

/-- Both views are uniform bits under every secret. -/
private theorem padView_weight {q : ℕ} (x : Fin q → Bool) (s : Bool) (j : Fin q) (i : Fin 2)
    (u : Bool) :
    chainViewWeight (U := fun _ => Bool) (fun _ _ _ => (1 / 2 : ℝ)) (fun s => padView x s) s j
      i u = 1 / 2 := by
  fin_cases i <;> cases s <;> cases h : x j <;> cases u <;>
    simp [chainViewWeight, padView, h]

/-- `10⁵` records of the carried masked pad in two components at noise variance `10⁴`: every test
has advantage at most `0.201` (`decide +kernel` through `chainAdvantageOk`). -/
private example (s s' : Bool) (x : Fin 100000 → Bool) (A : Set (Fin 100000 × Fin 1 → ℝ)) :
    |(chainTraceLaw (fun _ _ => (1 / 2 : ℝ))
          (componentRecord (U := fun _ => Bool) (fun s => padView x s) padLeak s) 10000).real A -
        (chainTraceLaw (fun _ _ => (1 / 2 : ℝ))
          (componentRecord (U := fun _ => Bool) (fun s => padView x s) padLeak s') 10000).real
          A| ≤ 201 / 1000 := by
  have hok : chainAdvantageOk (2 ^ 64) 30 2 0 10000 (1 + 1 / 4000000) (41 / 100000) 100000
      (1 / 5) (1 / 1000) = true := by
    decide +kernel
  have h := abs_measureReal_chainTraceLaw_components_sub_le_of_chainAdvantageOk
    (S := Bool) (U := fun _ => Bool) (fun _ _ _ => (1 / 2 : ℝ)) (fun _ _ _ => by norm_num)
    (fun _ _ => by simp)
    (fun s => padView x s) padLeak (fun _ _ => 1 / 2) (Z := fun _ => 1 / 2) (τ := fun _ => 0)
    (fun i u => padLeak_dev i u) (fun s s' j i => by
      simp only [padView_weight, sub_self, abs_zero, sum_const_zero]; norm_num) (fun _ => le_rfl)
    hok (v := 10000) (by norm_num) (by norm_num) (by simp) s s' A
  norm_num at h ⊢
  linarith

end Cslib.Probability
