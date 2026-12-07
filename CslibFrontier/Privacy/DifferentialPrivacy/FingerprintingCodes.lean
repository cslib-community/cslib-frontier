/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Privacy.DifferentialPrivacy.Packing
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Probability.Azuma
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite beta-binomial fingerprinting codes and correlation lemmas

This module develops the exact finite-distribution fingerprinting-code machinery underlying the
**Bun–Ullman–Vadhan** [BunUllmanVadhan2018] and **Steinke–Ullman** [SteinkeUllman2017] approximate
`(ε, δ)`-differential privacy lower bounds for one-way marginals (building on Tardos's
probabilistic fingerprinting codes [Tardos2008]):

1. **Exact finite Beta-binomial column law (`fingerprintingColPMF`):**
   Integrating `m` i.i.d. `Bernoulli(p)` draws against the uniform prior `p ~ Uniform([0, 1])`
   yields the exact finite exchangeable distribution
   `Pr[v] = 1 / ((m + 1) · C(m, weight v))` on `BitString m`, avoiding any continuous-integral
   machinery. Marginalizing the last coordinate preserves the family
   (`fingerprintingColPMF_map_init`), and the conditional bias satisfies Laplace's rule of
   succession.
2. **Exact single-column fingerprinting lemma (`fingerprintingColPMF_sum_correlation_eq`,
   `fingerprintingColPMF_sum_true_marginal`, `fingerprinting_col_lower_bound`):**
   For every estimator `g : BitString n → ℝ` (`1 ≤ n`),
   `𝔼[(∑ i, (X_i - Z)) · g(X)] = 𝔼[((2 · weight X - n) / (n + 2)) · g(X)]`, which equals `1 / 6`
   identically for the true marginal `g(X) = weight X / n`, giving correlation at least
   `1 / 6 - γ / 2` whenever `g` tracks the true marginal within `γ`.
3. **Multi-column fingerprinting code distribution (`fingerprintingCodePMF`):**
   Taking `κ` independent columns from `fingerprintingColPMF (n + 2)` gives an `n`-row dataset
   `fingerprintingDataset V`, a fresh replacement row `fingerprintingFreshRow V`, and an
   independent shadow row `fingerprintingShadowRow V`. Swapping row `i` with the shadow row
   preserves the code law and fixes the adjacent replaced dataset `fingerprintingReplaced V i`,
   giving exact out-of-sample sign symmetry (`fingerprintingCodePMF_replaced_pos_eq_neg`) and
   second-moment bound `≤ |κ|` (`fingerprintingCodePMF_replaced_sq_le`,
   `fingerprintingCodePMF_replaced_abs_le_sqrt`), while any mechanism answering all `|κ|`
   one-way marginals within expected error `γ` attains total in-sample correlation at least
   `|κ| · (1 / 6 - γ / 2)` (`fingerprintingCodePMF_sum_score_ge`).
4. **Bounded real expectation shift under `(ε, δ)`-DP (`DifferentiallyPrivate.tsum_toReal_mul_le`,
   `DifferentiallyPrivate.tsum_toReal_mul_signed_le`):**
   Lifts `DifferentiallyPrivate.tsum_mul_le` to bounded real-valued statistics `|f r| ≤ B`.

## Main definitions

* `Cslib.Privacy.fingerprintingColPMF`: exact Beta-binomial (`p ~ Uniform([0, 1])`) column law.
* `Cslib.Privacy.fingerprintingCodePMF`: independent `κ`-column fingerprinting code distribution.
* `Cslib.Privacy.fingerprintingDataset`, `Cslib.Privacy.fingerprintingFreshRow`,
  `Cslib.Privacy.fingerprintingShadowRow`, `Cslib.Privacy.fingerprintingReplaced`: dataset and
  shadow/replacement row views of a fingerprinting code draw.
* `Cslib.Privacy.fingerprintingScore`: per-user inner-product tracing score against the shadow row.

## Main results

* `Cslib.Privacy.fingerprintingColPMF_comp_equiv`, `Cslib.Privacy.fingerprintingColPMF_map_init`:
  exchangeability and marginalization of the finite column law.
* `Cslib.Privacy.fingerprintingColPMF_sum_correlation_eq`,
  `Cslib.Privacy.fingerprintingColPMF_sum_true_marginal`,
  `Cslib.Privacy.fingerprinting_col_lower_bound`: exact single-column fingerprinting lemma.
* `Cslib.Privacy.fingerprintingCodePMF_sum_score_ge`: multi-column in-sample correlation lower
  bound for arbitrary mechanisms.
* `Cslib.Privacy.fingerprintingCodePMF_replaced_pos_eq_neg`,
  `Cslib.Privacy.fingerprintingCodePMF_replaced_sq_le`,
  `Cslib.Privacy.fingerprintingCodePMF_replaced_abs_le_sqrt`: out-of-sample symmetry, second-moment,
  and `L¹` bounds.
* `Cslib.Privacy.DifferentiallyPrivate.tsum_toReal_mul_le`,
  `Cslib.Privacy.DifferentiallyPrivate.tsum_toReal_mul_signed_le`: bounded real expectation shift
  under `(ε, δ)`-differential privacy.

## References

* [M. Bun, J. Ullman, S. Vadhan, *Fingerprinting Codes and the Price of Approximate Differential
  Privacy*][BunUllmanVadhan2018]
* [T. Steinke, J. Ullman, *Between Pure and Approximate Differential Privacy*][SteinkeUllman2017]
* [G. Tardos, *Optimal Probabilistic Fingerprint Codes*][Tardos2008]
-/

open scoped ENNReal BigOperators

public section

namespace Cslib.Privacy

/-! ### Bounded real expectations under `(ε, δ)`-differential privacy -/

section BoundedExpectation

private theorem abs_toNat_sub_toNat_le_one (a b : Bool) :
    |(a.toNat : ℝ) - (b.toNat : ℝ)| ≤ 1 := by
  cases a <;> cases b <;> norm_num

private theorem abs_tsum_pmf_toReal_mul_le {R : Type*} (μ : PMF R) {f : R → ℝ} {C : ℝ}
    (hC : ∀ r, |f r| ≤ C) :
    |∑' r, (μ r).toReal * f r| ≤ ∑' r, (μ r).toReal * |f r| := by
  have hsum : Summable fun r => (μ r).toReal * |f r| :=
    Probability.PMF.summable_toReal_mul_of_abs_le μ (fun r => |f r|) (C := C) fun r _ => by
      rw [abs_abs]; exact hC r
  have hnorm : Summable fun r => ‖(μ r).toReal * f r‖ := by
    convert hsum using 1
    ext r
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using
    norm_tsum_le_tsum_norm hnorm

private theorem sq_tsum_pmf_toReal_mul_le {α : Type*} (μ : PMF α) {f : α → ℝ} {C : ℝ}
    (h0 : ∀ a, 0 ≤ f a) (hC : ∀ a, f a ≤ C) :
    (∑' a, (μ a).toReal * f a) ^ 2 ≤ ∑' a, (μ a).toReal * f a ^ 2 := by
  obtain ⟨a₀, _⟩ := μ.support_nonempty
  rcases eq_or_lt_of_le ((h0 a₀).trans (hC a₀)) with hC0 | hCpos
  · have hf0 : ∀ a, f a = 0 := fun a => le_antisymm ((hC a).trans_eq hC0.symm) (h0 a)
    simp [hf0]
  · have h := Probability.PMF.sq_tsum_le_tsum_sq μ (g := fun a => f a / C)
      (fun a => div_nonneg (h0 a) hCpos.le) (fun a => (div_le_one hCpos).mpr (hC a))
    have h1 : (∑' a, (μ a).toReal * (f a / C)) = (∑' a, (μ a).toReal * f a) / C := by
      simp_rw [← mul_div_assoc, tsum_div_const]
    have h2 : (∑' a, (μ a).toReal * (f a / C) ^ 2) =
        (∑' a, (μ a).toReal * f a ^ 2) / C ^ 2 := by
      simp_rw [div_pow, ← mul_div_assoc, tsum_div_const]
    rw [h1, h2, div_pow, div_le_div_iff_of_pos_right (sq_pos_of_pos hCpos)] at h
    exact h

/-- Bounded real expectation of a nonnegative score `0 ≤ f r ≤ B` under `(ε, δ)`-differential
privacy: `𝔼_{M x}[f] ≤ exp ε · 𝔼_{M y}[f] + δ · B`. -/
theorem DifferentiallyPrivate.tsum_toReal_mul_le
    {D R : Type*} {Adj : D → D → Prop} {M : D → PMF R} {ε : ℝ} {δ : ℝ≥0∞}
    (hM : DifferentiallyPrivate Adj M ε δ) (hδ : δ ≠ ⊤)
    {x y : D} (hxy : Adj x y) {f : R → ℝ} {B : ℝ}
    (hf0 : ∀ r, 0 ≤ f r) (hfB : ∀ r, f r ≤ B) :
    ∑' r, (M x r).toReal * f r ≤
      Real.exp ε * (∑' r, (M y r).toReal * f r) + δ.toReal * B := by
  have hB_nn : 0 ≤ B := by
    obtain ⟨r₀, _⟩ := (M x).support_nonempty
    exact (hf0 r₀).trans (hfB r₀)
  rcases eq_or_lt_of_le hB_nn with rfl | hB_pos
  · have hf_zero : ∀ r, f r = 0 := fun r => le_antisymm (hfB r) (hf0 r)
    simp [hf_zero]
  · let g : R → ℝ≥0∞ := fun r => ENNReal.ofReal (f r / B)
    have hg : ∀ r, g r ≤ 1 := fun r => by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((div_le_one hB_pos).mpr (hfB r))
    have hdp := hM.tsum_mul_le hxy hg
    have hsum_le_one (z : D) : ∑' r, M z r * g r ≤ 1 := by
      calc ∑' r, M z r * g r
          ≤ ∑' r, M z r * 1 := tsum_le_tsum fun r => mul_le_mul_of_nonneg_left (hg r) zero_le
        _ = 1 := by simp [(M z).tsum_coe]
    have hne_top_y : (∑' r, M y r * g r) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (hsum_le_one y)
    have hrhs_ne_top : ENNReal.ofReal (Real.exp ε) * (∑' r, M y r * g r) + δ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne_top_y, hδ⟩
    have hreal := ENNReal.toReal_mono hrhs_ne_top hdp
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne_top_y) hδ,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos ε).le] at hreal
    have htoReal (z : D) :
        (∑' r, M z r * g r).toReal = (∑' r, (M z r).toReal * f r) / B := by
      rw [ENNReal.tsum_toReal_eq (fun r => ENNReal.mul_ne_top ((M z).apply_ne_top r)
        ENNReal.ofReal_ne_top)]
      rw [← tsum_div_const]
      refine tsum_congr fun r => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (hf0 r) hB_pos.le),
        mul_div_assoc]
    rw [htoReal x, htoReal y] at hreal
    have hmul := mul_le_mul_of_nonneg_right hreal hB_pos.le
    rw [div_mul_cancel₀ _ hB_pos.ne', add_mul, mul_assoc, div_mul_cancel₀ _ hB_pos.ne'] at hmul
    exact hmul

/-- Signed bounded real expectation shift under `(ε, δ)`-differential privacy for symmetric
adjacency: splitting `f = max f 0 - max (-f) 0` yields
`𝔼_{M x}[f] ≤ exp ε · 𝔼_{M y}[max f 0] - exp (-ε) · 𝔼_{M y}[max (-f) 0] + (1 + exp (-ε)) δ B`. -/
theorem DifferentiallyPrivate.tsum_toReal_mul_signed_le
    {D R : Type*} {Adj : D → D → Prop} {M : D → PMF R} {ε : ℝ} {δ : ℝ≥0∞}
    (hM : DifferentiallyPrivate Adj M ε δ) (hδ : δ ≠ ⊤)
    {x y : D} (hxy : Adj x y) (hyx : Adj y x) {f : R → ℝ} {B : ℝ}
    (hfB : ∀ r, |f r| ≤ B) :
    ∑' r, (M x r).toReal * f r ≤
      Real.exp ε * (∑' r, (M y r).toReal * max (f r) 0) -
        Real.exp (-ε) * (∑' r, (M y r).toReal * max (-f r) 0) +
        (1 + Real.exp (-ε)) * δ.toReal * B := by
  have hB_nn : 0 ≤ B := by
    obtain ⟨r₀, _⟩ := (M x).support_nonempty
    exact (abs_nonneg (f r₀)).trans (hfB r₀)
  have hpos_le : ∑' r, (M x r).toReal * max (f r) 0 ≤
      Real.exp ε * (∑' r, (M y r).toReal * max (f r) 0) + δ.toReal * B :=
    hM.tsum_toReal_mul_le hδ hxy (fun _ => le_max_right _ _)
      (fun r => max_le ((le_abs_self (f r)).trans (hfB r)) hB_nn)
  have hneg_le : ∑' r, (M y r).toReal * max (-f r) 0 ≤
      Real.exp ε * (∑' r, (M x r).toReal * max (-f r) 0) + δ.toReal * B :=
    hM.tsum_toReal_mul_le hδ hyx (fun _ => le_max_right _ _)
      (fun r => max_le ((neg_le_abs (f r)).trans (hfB r)) hB_nn)
  have hneg_mul := mul_le_mul_of_nonneg_left hneg_le (Real.exp_pos (-ε)).le
  rw [mul_add, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hneg_mul
  have hsum_pos : Summable fun r => (M x r).toReal * max (f r) 0 :=
    Probability.PMF.summable_toReal_mul_of_abs_le (M x) (fun r => max (f r) 0) (C := B)
      fun r _ => by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le ((le_abs_self (f r)).trans (hfB r)) hB_nn
  have hsum_neg : Summable fun r => (M x r).toReal * max (-f r) 0 :=
    Probability.PMF.summable_toReal_mul_of_abs_le (M x) (fun r => max (-f r) 0) (C := B)
      fun r _ => by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le ((neg_le_abs (f r)).trans (hfB r)) hB_nn
  have hsplit : ∑' r, (M x r).toReal * f r =
      (∑' r, (M x r).toReal * max (f r) 0) - (∑' r, (M x r).toReal * max (-f r) 0) := by
    rw [← hsum_pos.tsum_sub hsum_neg]
    refine tsum_congr fun r => ?_
    rw [← mul_sub]
    congr 1
    rcases le_total 0 (f r) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  rw [hsplit]
  linarith

end BoundedExpectation

/-! ### Exact finite Beta-binomial column distribution -/

section SingleColumn

private theorem fingerprintingColPMF_sum_eq_one (m : ℕ) :
    ∑ v : BitString m,
        (((m + 1 : ℕ) * m.choose (BitString.weight v) : ℕ) : ℝ≥0∞)⁻¹ = 1 := by
  have hpart : ∑ v : BitString m,
      (((m + 1 : ℕ) * m.choose (BitString.weight v) : ℕ) : ℝ≥0∞)⁻¹ =
      ∑ s ∈ Finset.range (m + 1),
        ∑ v ∈ BitString.weightLayer m s,
          (((m + 1 : ℕ) * m.choose (BitString.weight v) : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := BitString.weight)
      (t := Finset.range (m + 1))
      (fun v _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (BitString.weight_le_length v)))]
    rfl
  rw [hpart]
  have hlayer : ∀ s ∈ Finset.range (m + 1),
      ∑ v ∈ BitString.weightLayer m s,
        (((m + 1 : ℕ) * m.choose (BitString.weight v) : ℕ) : ℝ≥0∞)⁻¹ =
        ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro s hs
    have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hch_ne : (m.choose s : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hsm).ne'
    calc ∑ v ∈ BitString.weightLayer m s,
            (((m + 1 : ℕ) * m.choose (BitString.weight v) : ℕ) : ℝ≥0∞)⁻¹
        = ∑ _v ∈ BitString.weightLayer m s,
            (((m + 1 : ℕ) * m.choose s : ℕ) : ℝ≥0∞)⁻¹ := by
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [BitString.mem_weightLayer.mp hv]
      _ = (m.choose s : ℝ≥0∞) * (((m + 1 : ℕ) : ℝ≥0∞) * (m.choose s : ℝ≥0∞))⁻¹ := by
          rw [Finset.sum_const, BitString.card_weightLayer, nsmul_eq_mul, Nat.cast_mul]
      _ = ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)))
            (Or.inl (ENNReal.natCast_ne_top _)),
            mul_comm ((m + 1 : ℕ) : ℝ≥0∞)⁻¹, ← mul_assoc,
            ENNReal.mul_inv_cancel hch_ne (ENNReal.natCast_ne_top _), one_mul]
  rw [Finset.sum_congr rfl hlayer, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) (ENNReal.natCast_ne_top _)]

/-- Exact finite Beta-binomial column distribution on `BitString m`: the exact marginal of `m`
i.i.d. `Bernoulli(p)` bits with uniform prior `p ~ Uniform([0, 1])`, assigning mass
`((m + 1) · C(m, weight v))⁻¹` to each `v : BitString m` [SteinkeUllman2017]. -/
noncomputable def fingerprintingColPMF (m : ℕ) : PMF (BitString m) :=
  PMF.ofFintype
    (fun v => (((m + 1 : ℕ) * m.choose (BitString.weight v) : ℕ) : ℝ≥0∞)⁻¹)
    (fingerprintingColPMF_sum_eq_one m)

/-- Mass formula for `fingerprintingColPMF`. -/
@[simp] theorem fingerprintingColPMF_apply (m : ℕ) (v : BitString m) :
    fingerprintingColPMF m v =
      (((m + 1 : ℕ) * m.choose (BitString.weight v) : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [fingerprintingColPMF]
  rfl

/-- Real-valued mass formula for `fingerprintingColPMF`. -/
theorem fingerprintingColPMF_apply_toReal (m : ℕ) (v : BitString m) :
    (fingerprintingColPMF m v).toReal =
      (((m : ℝ) + 1) * (m.choose (BitString.weight v) : ℝ))⁻¹ := by
  rw [fingerprintingColPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]

/-- `fingerprintingColPMF` is exchangeable: permuting coordinates preserves every mass. -/
theorem fingerprintingColPMF_comp_equiv {m : ℕ} (e : Fin m ≃ Fin m) (v : BitString m) :
    fingerprintingColPMF m (v ∘ e) = fingerprintingColPMF m v := by
  simp only [fingerprintingColPMF_apply, BitString.weight_comp_equiv]

private theorem fingerprintingColPMF_sum_weight_fn (m : ℕ) (F : ℕ → ℝ) :
    ∑ x : BitString m, (fingerprintingColPMF m x).toReal * F (BitString.weight x) =
      (∑ s ∈ Finset.range (m + 1), F s) / ((m : ℝ) + 1) := by
  have hpart : ∑ x : BitString m, (fingerprintingColPMF m x).toReal * F (BitString.weight x) =
      ∑ s ∈ Finset.range (m + 1),
        ∑ x ∈ BitString.weightLayer m s,
          (fingerprintingColPMF m x).toReal * F (BitString.weight x) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := BitString.weight) (t := Finset.range (m + 1))
      (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (BitString.weight_le_length x)))]
    rfl
  rw [hpart, Finset.sum_div]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hch_ne : (m.choose s : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hsm)).ne'
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  calc ∑ x ∈ BitString.weightLayer m s, (fingerprintingColPMF m x).toReal * F (BitString.weight x)
      = ∑ _x ∈ BitString.weightLayer m s,
          ((((m : ℝ) + 1) * (m.choose s : ℝ))⁻¹ * F s) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [fingerprintingColPMF_apply_toReal, BitString.mem_weightLayer.mp hx]
    _ = (m.choose s : ℝ) * ((((m : ℝ) + 1) * (m.choose s : ℝ))⁻¹ * F s) := by
        rw [Finset.sum_const, BitString.card_weightLayer, nsmul_eq_mul]
    _ = F s / ((m : ℝ) + 1) := by field_simp [hch_ne, hm1]

private theorem weight_snoc {m : ℕ} (u : BitString m) (b : Bool) :
    BitString.weight (Fin.snoc (α := fun _ => Bool) u b) = BitString.weight u + b.toNat := by
  rw [BitString.weight_eq_sum_toNat, BitString.weight_eq_sum_toNat, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

private theorem fingerprintingColPMF_snoc_toReal_true (m : ℕ) (u : BitString m) :
    (fingerprintingColPMF (m + 1) (Fin.snoc (α := fun _ => Bool) u true)).toReal =
      (fingerprintingColPMF m u).toReal * (((BitString.weight u : ℝ) + 1) / ((m : ℝ) + 2)) := by
  have hw : BitString.weight u ≤ m := BitString.weight_le_length u
  have hch_pos : (0 : ℝ) < (m.choose (BitString.weight u) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hw)
  have hch1_pos : (0 : ℝ) < ((m + 1).choose (BitString.weight u + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hsucc : ((m + 1).choose (BitString.weight u + 1) : ℝ) * ((BitString.weight u : ℝ) + 1) =
      ((m : ℝ) + 1) * (m.choose (BitString.weight u) : ℝ) := by
    have hcast := congrArg ((↑) : ℕ → ℝ) (Nat.add_one_mul_choose_eq m (BitString.weight u)).symm
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hcast
  rw [fingerprintingColPMF_apply_toReal, fingerprintingColPMF_apply_toReal, weight_snoc,
    Bool.toNat_true]
  push_cast
  have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (BitString.weight u : ℝ) + 1 ≠ 0 := by positivity
  field_simp [h1, h2, h3, hch_pos.ne', hch1_pos.ne']
  nlinarith

private theorem fingerprintingColPMF_snoc_toReal_false (m : ℕ) (u : BitString m) :
    (fingerprintingColPMF (m + 1) (Fin.snoc (α := fun _ => Bool) u false)).toReal =
      (fingerprintingColPMF m u).toReal *
        (((m : ℝ) - (BitString.weight u : ℝ) + 1) / ((m : ℝ) + 2)) := by
  have hw : BitString.weight u ≤ m := BitString.weight_le_length u
  have hch_pos : (0 : ℝ) < (m.choose (BitString.weight u) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hw)
  have hch0_pos : (0 : ℝ) < ((m + 1).choose (BitString.weight u) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hsucc : ((m + 1).choose (BitString.weight u) : ℝ) *
      ((m : ℝ) - (BitString.weight u : ℝ) + 1) =
      ((m : ℝ) + 1) * (m.choose (BitString.weight u) : ℝ) := by
    have hnat : (m + 1).choose (BitString.weight u) * (m + 1 - BitString.weight u) =
        (m + 1) * m.choose (BitString.weight u) := by
      have hsym1 : (m + 1).choose (m + 1 - BitString.weight u) =
          (m + 1).choose (BitString.weight u) := Nat.choose_symm (by omega)
      have hsym2 : m.choose (m - BitString.weight u) = m.choose (BitString.weight u) :=
        Nat.choose_symm hw
      have hsub : m + 1 - BitString.weight u = (m - BitString.weight u) + 1 := by omega
      have h2 := Nat.add_one_mul_choose_eq m (m - BitString.weight u)
      rw [← hsub, hsym1, hsym2] at h2
      linarith
    have hcast := congrArg ((↑) : ℕ → ℝ) hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : BitString.weight u ≤ m + 1),
      Nat.cast_add, Nat.cast_one] at hcast
    linarith
  rw [fingerprintingColPMF_apply_toReal, fingerprintingColPMF_apply_toReal, weight_snoc,
    Bool.toNat_false, add_zero]
  push_cast
  have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (m : ℝ) - (BitString.weight u : ℝ) + 1 ≠ 0 :=
    (by cast_linarith [hw] : (0 : ℝ) < (m : ℝ) - (BitString.weight u : ℝ) + 1).ne'
  field_simp [h1, h2, h3, hch_pos.ne', hch0_pos.ne']
  nlinarith

private theorem fingerprintingColPMF_snoc_sum (m : ℕ) (u : BitString m) :
    fingerprintingColPMF (m + 1) (Fin.snoc (α := fun _ => Bool) u false) +
        fingerprintingColPMF (m + 1) (Fin.snoc (α := fun _ => Bool) u true) =
      fingerprintingColPMF m u := by
  have hne_f : fingerprintingColPMF (m + 1) (Fin.snoc (α := fun _ => Bool) u false) ≠ ⊤ :=
    (fingerprintingColPMF (m + 1)).apply_ne_top _
  have hne_t : fingerprintingColPMF (m + 1) (Fin.snoc (α := fun _ => Bool) u true) ≠ ⊤ :=
    (fingerprintingColPMF (m + 1)).apply_ne_top _
  have hne_u : fingerprintingColPMF m u ≠ ⊤ := (fingerprintingColPMF m).apply_ne_top u
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨hne_f, hne_t⟩) hne_u,
    ENNReal.toReal_add hne_f hne_t, fingerprintingColPMF_snoc_toReal_false,
    fingerprintingColPMF_snoc_toReal_true]
  have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h2]
  ring

private def snocEquiv (m : ℕ) : BitString m × Bool ≃ BitString (m + 1) :=
  (Equiv.prodComm (BitString m) Bool).trans (Fin.snocEquiv fun _ => Bool)

/-- Marginalizing the last coordinate of `fingerprintingColPMF (m + 1)` gives
`fingerprintingColPMF m`. -/
theorem fingerprintingColPMF_map_init (m : ℕ) :
    (fingerprintingColPMF (m + 1)).map Fin.init = fingerprintingColPMF m := by
  ext u
  rw [PMF.map_apply, tsum_fintype]
  have heq : ∑ v : BitString (m + 1),
      (if u = Fin.init v then fingerprintingColPMF (m + 1) v else 0) =
      fingerprintingColPMF (m + 1) (Fin.snoc (α := fun _ => Bool) u false) +
        fingerprintingColPMF (m + 1) (Fin.snoc (α := fun _ => Bool) u true) := by
    rw [← Fintype.sum_equiv (snocEquiv m)
      (fun p => if u = p.1 then fingerprintingColPMF (m + 1) (snocEquiv m p) else 0) _
      (fun ⟨x, b⟩ => by
        simp only [snocEquiv, Equiv.trans_apply, Equiv.prodComm_apply, Fin.snocEquiv_apply,
          Prod.fst_swap, Prod.snd_swap, Fin.init_snoc])]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, snocEquiv, Equiv.trans_apply, Equiv.prodComm_apply, Fin.snocEquiv_apply,
      Prod.fst_swap, Prod.snd_swap]
    rw [add_comm]
  convert heq.trans (fingerprintingColPMF_snoc_sum m u)

/-- **Exact single-column fingerprinting correlation identity** [SteinkeUllman2017]:
for every `g : BitString n → ℝ`,
`𝔼[(∑ i, (X_i - Z)) · g(X)] = 𝔼[((2 · weight X - n) / (n + 2)) · g(X)]`. -/
theorem fingerprintingColPMF_sum_correlation_eq (n : ℕ) (g : BitString n → ℝ) :
    ∑ v : BitString (n + 1), (fingerprintingColPMF (n + 1) v).toReal *
        ((∑ i : Fin n, (((v i.castSucc).toNat : ℝ) - ((v (Fin.last n)).toNat : ℝ))) *
          g (Fin.init v)) =
      ∑ x : BitString n, (fingerprintingColPMF n x).toReal *
        (((2 * (BitString.weight x : ℝ) - (n : ℝ)) / ((n : ℝ) + 2)) * g x) := by
  rw [← Fintype.sum_equiv (snocEquiv n)
    (fun p => (fingerprintingColPMF (n + 1) (snocEquiv n p)).toReal *
      ((∑ i : Fin n, (((p.1 i).toNat : ℝ) - ((p.2).toNat : ℝ))) * g p.1)) _
    (fun p => by
      simp only [snocEquiv, Equiv.trans_apply, Equiv.prodComm_apply, Fin.snocEquiv_apply,
        Prod.fst_swap, Prod.snd_swap, Fin.snoc_castSucc, Fin.snoc_last, Fin.init_snoc])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_bool]
  simp only [snocEquiv, Equiv.trans_apply, Equiv.prodComm_apply, Fin.snocEquiv_apply,
    Prod.fst_swap, Prod.snd_swap, Bool.toNat_true, Bool.toNat_false, Nat.cast_one,
    Nat.cast_zero, sub_zero, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hwt : ∑ i : Fin n, ((x i).toNat : ℝ) = (BitString.weight x : ℝ) := by
    rw [BitString.weight_eq_sum_toNat, Nat.cast_sum]
  rw [hwt, fingerprintingColPMF_snoc_toReal_true, fingerprintingColPMF_snoc_toReal_false]
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h2]
  ring

private theorem sum_range_mul_two_mul_sub (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), (s : ℝ) * (2 * (s : ℝ) - (n : ℝ)) =
      (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 6 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hlin : ∑ s ∈ Finset.range (k + 1), (s : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
      have hnat : (∑ s ∈ Finset.range (k + 1), s) * 2 = (k + 1) * k := by
        simpa [Nat.add_sub_cancel] using Finset.sum_range_id_mul_two (k + 1)
      cast_nlinarith [hnat]
    rw [Finset.sum_range_succ]
    have hsplit : ∑ s ∈ Finset.range (k + 1), (s : ℝ) * (2 * (s : ℝ) - ((k + 1 : ℕ) : ℝ)) =
        (∑ s ∈ Finset.range (k + 1), (s : ℝ) * (2 * (s : ℝ) - (k : ℝ))) -
          ∑ s ∈ Finset.range (k + 1), (s : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      push_cast
      ring
    rw [hsplit, ih, hlin]
    push_cast
    ring

/-- **Exact `1 / 6` fingerprinting benchmark**: for every `1 ≤ n`, the true normalized marginal
`weight x / n` satisfies `𝔼[((2 · weight X - n) / (n + 2)) · (weight X / n)] = 1 / 6`. -/
theorem fingerprintingColPMF_sum_true_marginal {n : ℕ} (hn : 1 ≤ n) :
    ∑ x : BitString n, (fingerprintingColPMF n x).toReal *
        (((2 * (BitString.weight x : ℝ) - (n : ℝ)) / ((n : ℝ) + 2)) *
          ((BitString.weight x : ℝ) / (n : ℝ))) = 1 / 6 := by
  rw [fingerprintingColPMF_sum_weight_fn n
    (fun s => ((2 * (s : ℝ) - (n : ℝ)) / ((n : ℝ) + 2)) * ((s : ℝ) / (n : ℝ)))]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ s ∈ Finset.range (n + 1),
        ((2 * (s : ℝ) - (n : ℝ)) / ((n : ℝ) + 2)) * ((s : ℝ) / (n : ℝ)) =
      (∑ s ∈ Finset.range (n + 1), (s : ℝ) * (2 * (s : ℝ) - (n : ℝ))) /
        (((n : ℝ) + 2) * (n : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => by rw [div_mul_div_comm, mul_comm (s : ℝ)]
  rw [hsum, sum_range_mul_two_mul_sub]
  field_simp [hn1, hn2, hn0]

private theorem two_mul_sum_range_abs_two_mul_sub_le :
    ∀ n : ℕ, 2 * ∑ s ∈ Finset.range (n + 1), |2 * (s : ℝ) - (n : ℝ)| ≤
      ((n : ℝ) + 1) * ((n : ℝ) + 2)
  | 0 => by norm_num
  | 1 => by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
  | n + 2 => by
      have ih := two_mul_sum_range_abs_two_mul_sub_le n
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have h0 : |2 * (0 : ℝ) - ((n + 2 : ℕ) : ℝ)| = (n : ℝ) + 2 := by
        rw [mul_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
        push_cast; ring
      have hlast : |2 * ((n + 2 : ℕ) : ℝ) - ((n + 2 : ℕ) : ℝ)| = (n : ℝ) + 2 := by
        have : 2 * ((n + 2 : ℕ) : ℝ) - ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
        rw [this, abs_of_nonneg (by positivity)]
      have hmid : ∑ s ∈ Finset.range (n + 1),
          |2 * ((s + 1 : ℕ) : ℝ) - ((n + 2 : ℕ) : ℝ)| =
          ∑ s ∈ Finset.range (n + 1), |2 * (s : ℝ) - (n : ℝ)| := by
        refine Finset.sum_congr rfl fun s _ => ?_
        congr 1
        push_cast
        ring
      rw [Nat.cast_zero, h0, hlast, hmid]
      cast_nlinarith [ih]

private theorem fingerprintingColPMF_sum_abs_weight_le (n : ℕ) :
    ∑ x : BitString n, (fingerprintingColPMF n x).toReal *
        (|2 * (BitString.weight x : ℝ) - (n : ℝ)| / ((n : ℝ) + 2)) ≤ 1 / 2 := by
  rw [fingerprintingColPMF_sum_weight_fn n
    (fun s => |2 * (s : ℝ) - (n : ℝ)| / ((n : ℝ) + 2)), ← Finset.sum_div, div_div]
  have hden : (0 : ℝ) < ((n : ℝ) + 2) * ((n : ℝ) + 1) := by positivity
  rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
  linarith [two_mul_sum_range_abs_two_mul_sub_le n]

/-- **Single-column fingerprinting lemma** [SteinkeUllman2017] [BunUllmanVadhan2018]:
if `g : BitString n → ℝ` (`1 ≤ n`) approximates the true normalized marginal `weight x / n`
within `γ` on every column `x`, then
`1 / 6 - γ / 2 ≤ 𝔼[(∑ i, (X_i - Z)) · g(X)]`. -/
theorem fingerprinting_col_lower_bound {n : ℕ} (hn : 1 ≤ n) (g : BitString n → ℝ)
    {γ : ℝ} (hγ : ∀ x, |g x - (BitString.weight x : ℝ) / (n : ℝ)| ≤ γ) :
    1 / 6 - γ / 2 ≤
      ∑ v : BitString (n + 1), (fingerprintingColPMF (n + 1) v).toReal *
        ((∑ i : Fin n, (((v i.castSucc).toNat : ℝ) - ((v (Fin.last n)).toNat : ℝ))) *
          g (Fin.init v)) := by
  rw [fingerprintingColPMF_sum_correlation_eq]
  have hdiff : ∑ x : BitString n, (fingerprintingColPMF n x).toReal *
      (((2 * (BitString.weight x : ℝ) - (n : ℝ)) / ((n : ℝ) + 2)) *
        ((BitString.weight x : ℝ) / (n : ℝ) - g x)) ≤ γ / 2 := by
    calc ∑ x : BitString n, (fingerprintingColPMF n x).toReal *
          (((2 * (BitString.weight x : ℝ) - (n : ℝ)) / ((n : ℝ) + 2)) *
            ((BitString.weight x : ℝ) / (n : ℝ) - g x))
        ≤ ∑ x : BitString n, (fingerprintingColPMF n x).toReal *
            ((|2 * (BitString.weight x : ℝ) - (n : ℝ)| / ((n : ℝ) + 2)) * γ) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          calc ((2 * (BitString.weight x : ℝ) - (n : ℝ)) / ((n : ℝ) + 2)) *
                ((BitString.weight x : ℝ) / (n : ℝ) - g x)
              ≤ |((2 * (BitString.weight x : ℝ) - (n : ℝ)) / ((n : ℝ) + 2)) *
                  ((BitString.weight x : ℝ) / (n : ℝ) - g x)| := le_abs_self _
            _ = (|2 * (BitString.weight x : ℝ) - (n : ℝ)| / ((n : ℝ) + 2)) *
                  |g x - (BitString.weight x : ℝ) / (n : ℝ)| := by
                rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2),
                  abs_sub_comm ((BitString.weight x : ℝ) / (n : ℝ)) (g x)]
            _ ≤ (|2 * (BitString.weight x : ℝ) - (n : ℝ)| / ((n : ℝ) + 2)) * γ :=
                mul_le_mul_of_nonneg_left (hγ x) (by positivity)
      _ = (∑ x : BitString n, (fingerprintingColPMF n x).toReal *
            (|2 * (BitString.weight x : ℝ) - (n : ℝ)| / ((n : ℝ) + 2))) * γ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ (1 / 2) * γ := by
          have hγ_nn : 0 ≤ γ := (abs_nonneg _).trans (hγ fun _ => false)
          exact mul_le_mul_of_nonneg_right (fingerprintingColPMF_sum_abs_weight_le n) hγ_nn
      _ = γ / 2 := by ring
  have hsub : (1 / 6 : ℝ) -
      ∑ x : BitString n, (fingerprintingColPMF n x).toReal *
        (((2 * (BitString.weight x : ℝ) - (n : ℝ)) / ((n : ℝ) + 2)) * g x) =
      ∑ x : BitString n, (fingerprintingColPMF n x).toReal *
        (((2 * (BitString.weight x : ℝ) - (n : ℝ)) / ((n : ℝ) + 2)) *
          ((BitString.weight x : ℝ) / (n : ℝ) - g x)) := by
    rw [← fingerprintingColPMF_sum_true_marginal hn, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  linarith

private def swapLastTwo (n : ℕ) : Fin (n + 2) ≃ Fin (n + 2) :=
  Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))

private theorem swapLastTwo_castSucc_castSucc {n : ℕ} (i : Fin n) :
    swapLastTwo n i.castSucc.castSucc = i.castSucc.castSucc := by
  have h1 : i.castSucc.castSucc ≠ (Fin.last n).castSucc := fun h => by
    have := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_last] at this
    omega
  have h2 : i.castSucc.castSucc ≠ Fin.last (n + 1) := fun h => by
    have := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_last] at this
    omega
  exact Equiv.swap_apply_of_ne_of_ne h1 h2

private theorem fingerprinting_col_lower_bound_two_extra {n : ℕ} (hn : 1 ≤ n) (g : BitString n → ℝ)
    {γ : ℝ} (hγ : ∀ x, |g x - (BitString.weight x : ℝ) / (n : ℝ)| ≤ γ) :
    1 / 6 - γ / 2 ≤
      ∑ v : BitString (n + 2), (fingerprintingColPMF (n + 2) v).toReal *
        ((∑ i : Fin n, (((v i.castSucc.castSucc).toNat : ℝ) -
            ((v (Fin.last (n + 1))).toNat : ℝ))) *
          g (fun i => v i.castSucc.castSucc)) := by
  have hbase := fingerprinting_col_lower_bound hn g hγ
  have hstep1 : ∑ v : BitString (n + 1), (fingerprintingColPMF (n + 1) v).toReal *
        ((∑ i : Fin n, (((v i.castSucc).toNat : ℝ) - ((v (Fin.last n)).toNat : ℝ))) *
          g (Fin.init v)) =
      ∑ w : BitString (n + 2), (fingerprintingColPMF (n + 2) w).toReal *
        ((∑ i : Fin n, (((w i.castSucc.castSucc).toNat : ℝ) -
            ((w (Fin.last n).castSucc).toNat : ℝ))) *
          g (fun i => w i.castSucc.castSucc)) := by
    rw [← fingerprintingColPMF_map_init (n + 1), Probability.PMF.sum_map_mul]
    rfl
  let e : BitString (n + 2) ≃ BitString (n + 2) :=
    Equiv.arrowCongr (swapLastTwo n) (Equiv.refl Bool)
  have hstep2 : ∑ w : BitString (n + 2), (fingerprintingColPMF (n + 2) w).toReal *
        ((∑ i : Fin n, (((w i.castSucc.castSucc).toNat : ℝ) -
            ((w (Fin.last n).castSucc).toNat : ℝ))) *
          g (fun i => w i.castSucc.castSucc)) =
      ∑ v : BitString (n + 2), (fingerprintingColPMF (n + 2) v).toReal *
        ((∑ i : Fin n, (((v i.castSucc.castSucc).toNat : ℝ) -
            ((v (Fin.last (n + 1))).toNat : ℝ))) *
          g (fun i => v i.castSucc.castSucc)) := by
    refine Fintype.sum_equiv e _ _ fun w => ?_
    have he_apply : ∀ t, e w t = w (swapLastTwo n t) := fun t => by
      simp only [e, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, swapLastTwo,
        Equiv.symm_swap]
    have hpmf : fingerprintingColPMF (n + 2) (e w) = fingerprintingColPMF (n + 2) w := by
      have : e w = w ∘ swapLastTwo n := funext he_apply
      rw [this, fingerprintingColPMF_comp_equiv]
    rw [hpmf]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [he_apply, he_apply, swapLastTwo_castSucc_castSucc]
      simp [swapLastTwo]
    · congr 1
      funext i
      rw [he_apply, swapLastTwo_castSucc_castSucc]
  linarith

end SingleColumn

/-! ### Multi-column fingerprinting code distribution and tracing statistics -/

section MultiColumn

variable {n : ℕ} {κ : Type*}

/-- Multi-column fingerprinting code distribution: `κ` independent columns, each drawn from
`fingerprintingColPMF (n + 2)` [BunUllmanVadhan2018] [SteinkeUllman2017]. -/
noncomputable def fingerprintingCodePMF (n : ℕ) (κ : Type*) [Fintype κ] :
    PMF (κ → BitString (n + 2)) :=
  Probability.PMF.pi (fun _ : κ => fingerprintingColPMF (n + 2))

/-- Product mass formula for `fingerprintingCodePMF`. -/
@[simp] theorem fingerprintingCodePMF_apply [Fintype κ] (V : κ → BitString (n + 2)) :
    fingerprintingCodePMF n κ V = ∏ j : κ, fingerprintingColPMF (n + 2) (V j) :=
  Probability.PMF.pi_apply _ _

/-- The `n`-row dataset extracted from the first `n` coordinates of each column of `V`. -/
@[expose] def fingerprintingDataset (V : κ → BitString (n + 2)) : Fin n → κ → Bool :=
  fun i j => V j i.castSucc.castSucc

/-- The fresh replacement row extracted from coordinate `n` of each column of `V`. -/
@[expose] def fingerprintingFreshRow (V : κ → BitString (n + 2)) : κ → Bool :=
  fun j => V j (Fin.last n).castSucc

/-- The shadow reference row extracted from coordinate `n + 1` of each column of `V`. -/
@[expose] def fingerprintingShadowRow (V : κ → BitString (n + 2)) : κ → Bool :=
  fun j => V j (Fin.last (n + 1))

/-- Adjacent dataset obtained by replacing user `i` with `fingerprintingFreshRow V`. -/
@[expose] def fingerprintingReplaced (V : κ → BitString (n + 2)) (i : Fin n) :
    Fin n → κ → Bool :=
  Function.update (fingerprintingDataset V) i (fingerprintingFreshRow V)

/-- Per-user correlation tracing score `∑ j, (X_{i, j} - Z_j) · a_j` against the shadow row. -/
@[expose] def fingerprintingScore [Fintype κ] (V : κ → BitString (n + 2)) (i : Fin n)
    (a : κ → ℝ) : ℝ :=
  ∑ j : κ, (((fingerprintingDataset V i j).toNat : ℝ) -
    ((fingerprintingShadowRow V j).toNat : ℝ)) * a j

/-- `fingerprintingDataset V` and `fingerprintingReplaced V i` are Hamming-adjacent. -/
theorem hammingAdjacent_fingerprintingDataset_replaced (V : κ → BitString (n + 2)) (i : Fin n) :
    HammingAdjacent (fingerprintingDataset V) (fingerprintingReplaced V i) :=
  hammingAdjacent_update (fingerprintingDataset V) i (fingerprintingFreshRow V)

/-- For every `a` bounded in `[-1, 1]^κ`, `|fingerprintingScore V i a| ≤ |κ|`. -/
theorem abs_fingerprintingScore_le [Fintype κ] (V : κ → BitString (n + 2)) (i : Fin n)
    {a : κ → ℝ} (ha : ∀ j, |a j| ≤ 1) :
    |fingerprintingScore V i a| ≤ (Fintype.card κ : ℝ) := by
  calc |fingerprintingScore V i a|
      ≤ ∑ j : κ, |(((fingerprintingDataset V i j).toNat : ℝ) -
          ((fingerprintingShadowRow V j).toNat : ℝ)) * a j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : κ, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        calc |((fingerprintingDataset V i j).toNat : ℝ) -
              ((fingerprintingShadowRow V j).toNat : ℝ)| * |a j|
            ≤ 1 * 1 := mul_le_mul (abs_toNat_sub_toNat_le_one _ _) (ha j) (abs_nonneg _)
              zero_le_one
          _ = 1 := one_mul 1
    _ = (Fintype.card κ : ℝ) := by simp

private def swapRowShadow (i : Fin n) : Fin (n + 2) ≃ Fin (n + 2) :=
  Equiv.swap i.castSucc.castSucc (Fin.last (n + 1))

private theorem swapRowShadow_apply_ne {i r : Fin n} (hr : r ≠ i) :
    swapRowShadow i r.castSucc.castSucc = r.castSucc.castSucc := by
  have h1 : r.castSucc.castSucc ≠ i.castSucc.castSucc := fun h =>
    hr (Fin.ext (by simpa using congrArg Fin.val h))
  have h2 : r.castSucc.castSucc ≠ Fin.last (n + 1) := fun h => by
    have := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_last] at this
    omega
  exact Equiv.swap_apply_of_ne_of_ne h1 h2

private theorem swapRowShadow_apply_fresh (i : Fin n) :
    swapRowShadow i (Fin.last n).castSucc = (Fin.last n).castSucc := by
  have h1 : (Fin.last n).castSucc ≠ i.castSucc.castSucc := fun h => by
    have := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_last] at this
    omega
  have h2 : (Fin.last n).castSucc ≠ Fin.last (n + 1) := fun h => by
    have := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_last] at this
    omega
  exact Equiv.swap_apply_of_ne_of_ne h1 h2

private def flipAllCols (i : Fin n) :
    (κ → BitString (n + 2)) ≃ (κ → BitString (n + 2)) where
  toFun V j := V j ∘ swapRowShadow i
  invFun V j := V j ∘ swapRowShadow i
  left_inv V := by funext j t; simp [swapRowShadow]
  right_inv V := by funext j t; simp [swapRowShadow]

private theorem fingerprintingCodePMF_flipAllCols [Fintype κ] (i : Fin n)
    (V : κ → BitString (n + 2)) :
    fingerprintingCodePMF n κ (flipAllCols i V) = fingerprintingCodePMF n κ V := by
  simp only [fingerprintingCodePMF_apply]
  refine Finset.prod_congr rfl fun j _ =>
    fingerprintingColPMF_comp_equiv (swapRowShadow i) (V j)

private theorem fingerprintingReplaced_flipAllCols (i : Fin n) (V : κ → BitString (n + 2)) :
    fingerprintingReplaced (flipAllCols i V) i = fingerprintingReplaced V i := by
  funext r j
  rcases eq_or_ne r i with rfl | hri
  · simp [fingerprintingReplaced, fingerprintingFreshRow, flipAllCols, swapRowShadow_apply_fresh]
  · simp [fingerprintingReplaced, fingerprintingDataset, flipAllCols, Function.update_of_ne hri,
      swapRowShadow_apply_ne hri]

private theorem fingerprintingScore_flipAllCols [Fintype κ] (i : Fin n)
    (V : κ → BitString (n + 2)) (a : κ → ℝ) :
    fingerprintingScore (flipAllCols i V) i a = -fingerprintingScore V i a := by
  rw [fingerprintingScore, fingerprintingScore, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [fingerprintingDataset, fingerprintingShadowRow, flipAllCols, Equiv.coe_fn_mk,
    Function.comp_apply, swapRowShadow, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

private def flipOneCol [DecidableEq κ] (i : Fin n) (j₀ : κ) :
    (κ → BitString (n + 2)) ≃ (κ → BitString (n + 2)) where
  toFun V j := if j = j₀ then V j ∘ swapRowShadow i else V j
  invFun V j := if j = j₀ then V j ∘ swapRowShadow i else V j
  left_inv V := by funext j t; by_cases hj : j = j₀ <;> simp [hj, swapRowShadow]
  right_inv V := by funext j t; by_cases hj : j = j₀ <;> simp [hj, swapRowShadow]

private theorem fingerprintingCodePMF_flipOneCol [Fintype κ] [DecidableEq κ] (i : Fin n) (j₀ : κ)
    (V : κ → BitString (n + 2)) :
    fingerprintingCodePMF n κ (flipOneCol i j₀ V) = fingerprintingCodePMF n κ V := by
  simp only [fingerprintingCodePMF_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = j₀
  · simp only [flipOneCol, Equiv.coe_fn_mk, hj, ↓reduceIte]
    exact fingerprintingColPMF_comp_equiv (swapRowShadow i) (V j₀)
  · simp only [flipOneCol, Equiv.coe_fn_mk, hj, ↓reduceIte]

private theorem fingerprintingReplaced_flipOneCol [DecidableEq κ] (i : Fin n) (j₀ : κ)
    (V : κ → BitString (n + 2)) :
    fingerprintingReplaced (flipOneCol i j₀ V) i = fingerprintingReplaced V i := by
  funext r j
  rcases eq_or_ne r i with rfl | hri
  · by_cases hj : j = j₀ <;>
      simp [fingerprintingReplaced, fingerprintingFreshRow, flipOneCol, hj,
        swapRowShadow_apply_fresh]
  · by_cases hj : j = j₀ <;>
      simp [fingerprintingReplaced, fingerprintingDataset, flipOneCol, Function.update_of_ne hri,
        hj, swapRowShadow_apply_ne hri]

/-- **Out-of-sample sign symmetry**: replacing user `i` by `fingerprintingFreshRow V` leaves the
positive and negative parts of `fingerprintingScore V i` with identical expectation. -/
theorem fingerprintingCodePMF_replaced_pos_eq_neg [Fintype κ] [DecidableEq κ] {R : Type*}
    (M : (Fin n → κ → Bool) → PMF R) (proj : R → κ → ℝ) (i : Fin n) :
    ∑ V : κ → BitString (n + 2), (fingerprintingCodePMF n κ V).toReal *
        (∑' r, (M (fingerprintingReplaced V i) r).toReal *
          max (fingerprintingScore V i (proj r)) 0) =
      ∑ V : κ → BitString (n + 2), (fingerprintingCodePMF n κ V).toReal *
        (∑' r, (M (fingerprintingReplaced V i) r).toReal *
          max (-fingerprintingScore V i (proj r)) 0) := by
  refine Fintype.sum_equiv (flipAllCols i) _ _ fun V => ?_
  rw [fingerprintingCodePMF_flipAllCols, fingerprintingReplaced_flipAllCols]
  congr 1
  refine tsum_congr fun r => ?_
  rw [fingerprintingScore_flipAllCols, neg_neg]

private def fingerprintingColTerm (V : κ → BitString (n + 2)) (i : Fin n) {R : Type*}
    (proj : R → κ → ℝ) (j : κ) (r : R) : ℝ :=
  (((fingerprintingDataset V i j).toNat : ℝ) - ((fingerprintingShadowRow V j).toNat : ℝ)) *
    proj r j

private theorem abs_fingerprintingColTerm_le {R : Type*} (V : κ → BitString (n + 2)) (i : Fin n)
    (proj : R → κ → ℝ) (hproj : ∀ r j, |proj r j| ≤ 1) (j : κ) (r : R) :
    |fingerprintingColTerm V i proj j r| ≤ 1 := by
  rw [fingerprintingColTerm, abs_mul]
  calc _ ≤ 1 * 1 := mul_le_mul (abs_toNat_sub_toNat_le_one _ _) (hproj r j) (abs_nonneg _)
        zero_le_one
    _ = 1 := one_mul 1

private theorem summable_replaced_mul_colTerm_prod {R : Type*}
    (M : (Fin n → κ → Bool) → PMF R) (proj : R → κ → ℝ)
    (hproj : ∀ r j, |proj r j| ≤ 1) (i : Fin n)
    (V : κ → BitString (n + 2)) (j₁ j₂ : κ) :
    Summable fun r => (M (fingerprintingReplaced V i) r).toReal *
      (fingerprintingColTerm V i proj j₁ r * fingerprintingColTerm V i proj j₂ r) :=
  Probability.PMF.summable_toReal_mul_of_abs_le _ _ (C := 1) fun r _ => by
    rw [abs_mul]
    calc _ ≤ 1 * 1 := mul_le_mul (abs_fingerprintingColTerm_le V i proj hproj j₁ r)
          (abs_fingerprintingColTerm_le V i proj hproj j₂ r) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private theorem fingerprintingCodePMF_replaced_cross_eq_zero [Fintype κ] [DecidableEq κ] {R : Type*}
    (M : (Fin n → κ → Bool) → PMF R) (proj : R → κ → ℝ) (i : Fin n)
    {j₁ j₂ : κ} (hne : j₁ ≠ j₂) :
    ∑ V : κ → BitString (n + 2), (fingerprintingCodePMF n κ V).toReal *
        (∑' r, (M (fingerprintingReplaced V i) r).toReal *
          (fingerprintingColTerm V i proj j₁ r * fingerprintingColTerm V i proj j₂ r)) = 0 := by
  have hneg :
      ∑ V : κ → BitString (n + 2), (fingerprintingCodePMF n κ V).toReal *
        (∑' r, (M (fingerprintingReplaced V i) r).toReal *
          (fingerprintingColTerm V i proj j₁ r * fingerprintingColTerm V i proj j₂ r)) =
      -(∑ V : κ → BitString (n + 2), (fingerprintingCodePMF n κ V).toReal *
        (∑' r, (M (fingerprintingReplaced V i) r).toReal *
          (fingerprintingColTerm V i proj j₁ r * fingerprintingColTerm V i proj j₂ r))) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (flipOneCol i j₁) _ _ fun V => ?_
    rw [fingerprintingCodePMF_flipOneCol, fingerprintingReplaced_flipOneCol, ← mul_neg, ← tsum_neg]
    congr 1
    refine tsum_congr fun r => ?_
    have ht1 : fingerprintingColTerm (flipOneCol i j₁ V) i proj j₁ r =
        -fingerprintingColTerm V i proj j₁ r := by
      simp only [fingerprintingColTerm, fingerprintingDataset, fingerprintingShadowRow,
        flipOneCol, Equiv.coe_fn_mk, ↓reduceIte, Function.comp_apply, swapRowShadow,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring
    have ht2 : fingerprintingColTerm (flipOneCol i j₁ V) i proj j₂ r =
        fingerprintingColTerm V i proj j₂ r := by
      simp only [fingerprintingColTerm, fingerprintingDataset, fingerprintingShadowRow,
        flipOneCol, Equiv.coe_fn_mk, hne.symm, ↓reduceIte]
    rw [ht1, ht2]
    ring
  linarith

private theorem fingerprintingCodePMF_replaced_diag_le_one [Fintype κ] [DecidableEq κ] {R : Type*}
    (M : (Fin n → κ → Bool) → PMF R) (proj : R → κ → ℝ)
    (hproj : ∀ r j, |proj r j| ≤ 1) (i : Fin n) (j : κ) :
    ∑ V : κ → BitString (n + 2), (fingerprintingCodePMF n κ V).toReal *
        (∑' r, (M (fingerprintingReplaced V i) r).toReal *
          (fingerprintingColTerm V i proj j r * fingerprintingColTerm V i proj j r)) ≤ 1 := by
  calc ∑ V : κ → BitString (n + 2), (fingerprintingCodePMF n κ V).toReal *
          (∑' r, (M (fingerprintingReplaced V i) r).toReal *
            (fingerprintingColTerm V i proj j r * fingerprintingColTerm V i proj j r))
      ≤ ∑ V : κ → BitString (n + 2), (fingerprintingCodePMF n κ V).toReal * 1 := by
        refine Finset.sum_le_sum fun V _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        calc ∑' r, (M (fingerprintingReplaced V i) r).toReal *
                (fingerprintingColTerm V i proj j r * fingerprintingColTerm V i proj j r)
            ≤ ∑' r, (M (fingerprintingReplaced V i) r).toReal * 1 := by
              refine Summable.tsum_le_tsum (fun r => mul_le_mul_of_nonneg_left ?_
                  ENNReal.toReal_nonneg) (summable_replaced_mul_colTerm_prod M proj hproj i V j j)
                ((Probability.PMF.summable_toReal _).mul_right 1)
              have h1 := abs_le.mp (abs_fingerprintingColTerm_le V i proj hproj j r)
              nlinarith
          _ = 1 := by rw [tsum_mul_right, Probability.PMF.tsum_toReal, one_mul]
    _ = 1 := by
        simp_rw [mul_one]
        exact Probability.PMF.sum_toReal (fingerprintingCodePMF n κ)

/-- **Out-of-sample second-moment bound**: for every mechanism `M` and bounded projection
`|proj r j| ≤ 1`, the expected squared tracing score on the replaced dataset is at most `|κ|`. -/
theorem fingerprintingCodePMF_replaced_sq_le [Fintype κ] [DecidableEq κ] {R : Type*}
    (M : (Fin n → κ → Bool) → PMF R) (proj : R → κ → ℝ)
    (hproj : ∀ r j, |proj r j| ≤ 1) (i : Fin n) :
    ∑ V : κ → BitString (n + 2), (fingerprintingCodePMF n κ V).toReal *
        (∑' r, (M (fingerprintingReplaced V i) r).toReal *
          (fingerprintingScore V i (proj r)) ^ 2) ≤
      (Fintype.card κ : ℝ) := by
  have hexpand : ∀ V,
      ∑' r, (M (fingerprintingReplaced V i) r).toReal * (fingerprintingScore V i (proj r)) ^ 2 =
      ∑ j₁ : κ, ∑ j₂ : κ, ∑' r, (M (fingerprintingReplaced V i) r).toReal *
        (fingerprintingColTerm V i proj j₁ r * fingerprintingColTerm V i proj j₂ r) := fun V => by
    have hsq : ∀ r, (fingerprintingScore V i (proj r)) ^ 2 =
        ∑ j₁ : κ, ∑ j₂ : κ,
          fingerprintingColTerm V i proj j₁ r * fingerprintingColTerm V i proj j₂ r := fun r => by
      rw [sq, fingerprintingScore, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.mul_sum _ _ _
    simp_rw [hsq, Finset.mul_sum]
    rw [Summable.tsum_finsetSum fun j₁ _ =>
      summable_sum fun j₂ _ => summable_replaced_mul_colTerm_prod M proj hproj i V j₁ j₂]
    exact Finset.sum_congr rfl fun j₁ _ =>
      Summable.tsum_finsetSum fun j₂ _ => summable_replaced_mul_colTerm_prod M proj hproj i V j₁ j₂
  simp_rw [hexpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : ∀ j₁ : κ,
      ∑ V : κ → BitString (n + 2), ∑ j₂ : κ, (fingerprintingCodePMF n κ V).toReal *
        (∑' r, (M (fingerprintingReplaced V i) r).toReal *
          (fingerprintingColTerm V i proj j₁ r * fingerprintingColTerm V i proj j₂ r)) =
      ∑ j₂ : κ, ∑ V : κ → BitString (n + 2), (fingerprintingCodePMF n κ V).toReal *
        (∑' r, (M (fingerprintingReplaced V i) r).toReal *
          (fingerprintingColTerm V i proj j₁ r * fingerprintingColTerm V i proj j₂ r)) :=
    fun _ => Finset.sum_comm
  simp_rw [hswap]
  calc ∑ j₁ : κ, ∑ j₂ : κ,
          ∑ V : κ → BitString (n + 2), (fingerprintingCodePMF n κ V).toReal *
            (∑' r, (M (fingerprintingReplaced V i) r).toReal *
              (fingerprintingColTerm V i proj j₁ r * fingerprintingColTerm V i proj j₂ r))
      = ∑ j₁ : κ, ∑ V : κ → BitString (n + 2), (fingerprintingCodePMF n κ V).toReal *
          (∑' r, (M (fingerprintingReplaced V i) r).toReal *
            (fingerprintingColTerm V i proj j₁ r * fingerprintingColTerm V i proj j₁ r)) := by
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_eq_single j₁
          (fun j₂ _ hne => fingerprintingCodePMF_replaced_cross_eq_zero M proj i hne.symm)
          (fun h => absurd (Finset.mem_univ j₁) h)
    _ ≤ ∑ _j₁ : κ, (1 : ℝ) :=
        Finset.sum_le_sum fun j₁ _ => fingerprintingCodePMF_replaced_diag_le_one M proj hproj i j₁
    _ = (Fintype.card κ : ℝ) := by simp

/-- **Out-of-sample `L¹` bound**: by Jensen's inequality and `fingerprintingCodePMF_replaced_sq_le`,
the expected absolute tracing score on the replaced dataset is at most `√|κ|`. -/
theorem fingerprintingCodePMF_replaced_abs_le_sqrt [Fintype κ] [DecidableEq κ] {R : Type*}
    (M : (Fin n → κ → Bool) → PMF R) (proj : R → κ → ℝ)
    (hproj : ∀ r j, |proj r j| ≤ 1) (i : Fin n) :
    ∑ V : κ → BitString (n + 2), (fingerprintingCodePMF n κ V).toReal *
        (∑' r, (M (fingerprintingReplaced V i) r).toReal *
          |fingerprintingScore V i (proj r)|) ≤
      Real.sqrt (Fintype.card κ : ℝ) := by
  let f (V : κ → BitString (n + 2)) : ℝ :=
    ∑' r, (M (fingerprintingReplaced V i) r).toReal * |fingerprintingScore V i (proj r)|
  have hf0 : ∀ V, 0 ≤ f V := fun V =>
    tsum_nonneg fun r => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
  have hfC : ∀ V, f V ≤ (Fintype.card κ : ℝ) := fun V => by
    calc f V ≤ ∑' r, (M (fingerprintingReplaced V i) r).toReal * (Fintype.card κ : ℝ) :=
          Summable.tsum_le_tsum
            (fun r => mul_le_mul_of_nonneg_left (abs_fingerprintingScore_le V i (hproj r))
              ENNReal.toReal_nonneg)
            (Probability.PMF.summable_toReal_mul_of_abs_le _ _ (C := (Fintype.card κ : ℝ))
              fun r _ => by rw [abs_abs]; exact abs_fingerprintingScore_le V i (hproj r))
            ((Probability.PMF.summable_toReal _).mul_right _)
      _ = (Fintype.card κ : ℝ) := by rw [tsum_mul_right, Probability.PMF.tsum_toReal, one_mul]
  have houter : (∑ V, (fingerprintingCodePMF n κ V).toReal * f V) ^ 2 ≤
      ∑ V, (fingerprintingCodePMF n κ V).toReal * f V ^ 2 := by
    simpa only [tsum_fintype] using
      sq_tsum_pmf_toReal_mul_le (fingerprintingCodePMF n κ) hf0 hfC
  have hinner : ∀ V, f V ^ 2 ≤
      ∑' r, (M (fingerprintingReplaced V i) r).toReal * (fingerprintingScore V i (proj r)) ^ 2 :=
    fun V => by
      simpa only [sq_abs] using sq_tsum_pmf_toReal_mul_le (M (fingerprintingReplaced V i))
        (fun _ => abs_nonneg _) (fun r => abs_fingerprintingScore_le V i (hproj r))
  have hsq : (∑ V, (fingerprintingCodePMF n κ V).toReal * f V) ^ 2 ≤ (Fintype.card κ : ℝ) :=
    houter.trans <| (Finset.sum_le_sum fun V _ =>
      mul_le_mul_of_nonneg_left (hinner V) ENNReal.toReal_nonneg).trans
      (fingerprintingCodePMF_replaced_sq_le M proj hproj i)
  have hE_nn : 0 ≤ ∑ V, (fingerprintingCodePMF n κ V).toReal * f V :=
    Finset.sum_nonneg fun V _ => mul_nonneg ENNReal.toReal_nonneg (hf0 V)
  exact (Real.sqrt_sq hE_nn).symm.trans_le (Real.sqrt_le_sqrt hsq)

private theorem fingerprintingCodePMF_sum_score_eq_col_sum [Fintype κ] [DecidableEq κ] {R : Type*}
    (M : (Fin n → κ → Bool) → PMF R) (proj : R → κ → ℝ)
    (hproj : ∀ r j, |proj r j| ≤ 1) :
    ∑ i : Fin n, ∑ V : κ → BitString (n + 2),
        (fingerprintingCodePMF n κ V).toReal *
          (∑' r, (M (fingerprintingDataset V) r).toReal * fingerprintingScore V i (proj r)) =
      ∑ j : κ, ∑ V : κ → BitString (n + 2), (fingerprintingCodePMF n κ V).toReal *
        ((∑ i : Fin n, (((V j i.castSucc.castSucc).toNat : ℝ) -
            ((V j (Fin.last (n + 1))).toNat : ℝ))) *
          (∑' r, (M (fingerprintingDataset V) r).toReal * proj r j)) := by
  rw [Finset.sum_comm]
  have hpt : ∀ V,
      ∑ i : Fin n, (fingerprintingCodePMF n κ V).toReal *
          (∑' r, (M (fingerprintingDataset V) r).toReal * fingerprintingScore V i (proj r)) =
      ∑ j : κ, (fingerprintingCodePMF n κ V).toReal *
        ((∑ i : Fin n, (((V j i.castSucc.castSucc).toNat : ℝ) -
            ((V j (Fin.last (n + 1))).toNat : ℝ))) *
          (∑' r, (M (fingerprintingDataset V) r).toReal * proj r j)) := fun V => by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    have htsum_j : ∀ i : Fin n,
        ∑' r, (M (fingerprintingDataset V) r).toReal * fingerprintingScore V i (proj r) =
        ∑ j : κ, (((V j i.castSucc.castSucc).toNat : ℝ) -
            ((V j (Fin.last (n + 1))).toNat : ℝ)) *
          (∑' r, (M (fingerprintingDataset V) r).toReal * proj r j) := fun i => by
      simp_rw [fingerprintingScore, Finset.mul_sum]
      rw [Summable.tsum_finsetSum fun j _ =>
        Probability.PMF.summable_toReal_mul_of_abs_le _ _ (C := 1) fun r _ => by
          simpa only [fingerprintingColTerm] using abs_fingerprintingColTerm_le V i proj hproj j r]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun r => ?_
      simp only [fingerprintingDataset, fingerprintingShadowRow]
      ring
    simp_rw [htsum_j]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  simp_rw [hpt]
  exact Finset.sum_comm

private def splitColEquiv [DecidableEq κ] (j : κ) :
    (BitString (n + 2) × ({k : κ // k ≠ j} → BitString (n + 2))) ≃ (κ → BitString (n + 2)) where
  toFun p k := if hk : k = j then p.1 else p.2 ⟨k, hk⟩
  invFun V := (V j, fun k => V k.val)
  left_inv := fun ⟨_, _⟩ => Prod.ext (by simp) (funext fun ⟨k, hk⟩ => by simp [hk])
  right_inv V := funext fun k => by by_cases hk : k = j <;> simp [hk]

private theorem fingerprintingCodePMF_splitCol [Fintype κ] [DecidableEq κ] (j : κ)
    (v : BitString (n + 2)) (rest : {k : κ // k ≠ j} → BitString (n + 2)) :
    (fingerprintingCodePMF n κ (splitColEquiv j (v, rest))).toReal =
      (∏ k : {k : κ // k ≠ j}, (fingerprintingColPMF (n + 2) (rest k)).toReal) *
        (fingerprintingColPMF (n + 2) v).toReal := by
  rw [fingerprintingCodePMF_apply, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_comm]
  congr 1
  · symm
    refine Finset.prod_bij (fun k _ => k.val)
      (fun k _ => Finset.mem_erase.mpr ⟨k.property, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun k hk => ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩)
      (fun k _ => by simp only [splitColEquiv, Equiv.coe_fn_mk, k.property, ↓reduceDIte])
  · simp only [splitColEquiv, Equiv.coe_fn_mk, ↓reduceDIte]

private theorem fingerprintingCodePMF_per_col_ge {n : ℕ} (hn : 1 ≤ n)
    {κ R : Type*} [Fintype κ] [DecidableEq κ]
    (M : (Fin n → κ → Bool) → PMF R) (proj : R → κ → ℝ) (hproj : ∀ r j, |proj r j| ≤ 1)
    {γ : ℝ} (hγ : ∀ x j,
      ∑' r, (M x r).toReal * |proj r j - oneWayMarginals x j / (n : ℝ)| ≤ γ) (j : κ) :
    1 / 6 - γ / 2 ≤
      ∑ V : κ → BitString (n + 2), (fingerprintingCodePMF n κ V).toReal *
        ((∑ i : Fin n, (((V j i.castSucc.castSucc).toNat : ℝ) -
            ((V j (Fin.last (n + 1))).toNat : ℝ))) *
          (∑' r, (M (fingerprintingDataset V) r).toReal * proj r j)) := by
  let restType := {k : κ // k ≠ j} → BitString (n + 2)
  rw [← Fintype.sum_equiv (splitColEquiv j)
    (fun p => (fingerprintingCodePMF n κ (splitColEquiv j p)).toReal *
      ((∑ i : Fin n, (((p.1 i.castSucc.castSucc).toNat : ℝ) -
          ((p.1 (Fin.last (n + 1))).toNat : ℝ))) *
        (∑' r, (M (fingerprintingDataset (splitColEquiv j p)) r).toReal * proj r j))) _
    (fun p => by simp only [splitColEquiv, Equiv.coe_fn_mk, ↓reduceDIte]),
    Fintype.sum_prod_type_right]
  let pRest : restType → ℝ := fun rest =>
    ∏ k : {k : κ // k ≠ j}, (fingerprintingColPMF (n + 2) (rest k)).toReal
  have hpRest_sum : ∑ rest : restType, pRest rest = 1 := by
    rw [← Fintype.prod_sum (fun (_k : {k : κ // k ≠ j}) (v : BitString (n + 2)) =>
      (fingerprintingColPMF (n + 2) v).toReal)]
    simp only [Probability.PMF.sum_toReal, Finset.prod_const_one]
  calc 1 / 6 - γ / 2
      = ∑ rest : restType, pRest rest * (1 / 6 - γ / 2) := by
        rw [← Finset.sum_mul, hpRest_sum, one_mul]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun rest _ => ?_
        simp_rw [fingerprintingCodePMF_splitCol, mul_assoc, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
        let mkData (x : BitString n) : Fin n → κ → Bool :=
          fun i k => if hk : k = j then x i else rest ⟨k, hk⟩ i.castSucc.castSucc
        let g (x : BitString n) : ℝ := ∑' r, (M (mkData x) r).toReal * proj r j
        have hg_eq : ∀ v : BitString (n + 2),
            fingerprintingDataset (splitColEquiv j (v, rest)) =
              mkData (fun i => v i.castSucc.castSucc) := fun v => by
          funext i k
          by_cases hk : k = j <;> simp [fingerprintingDataset, splitColEquiv, mkData, hk]
        simp_rw [hg_eq]
        refine fingerprinting_col_lower_bound_two_extra hn g fun x => ?_
        have hmarg : oneWayMarginals (mkData x) j = (BitString.weight x : ℝ) := by
          rw [oneWayMarginals_apply, BitString.weight]
          congr 2
          ext i
          simp [mkData]
        have hdiff : g x - (BitString.weight x : ℝ) / (n : ℝ) =
            ∑' r, (M (mkData x) r).toReal *
              (proj r j - oneWayMarginals (mkData x) j / (n : ℝ)) := by
          have hconst : (BitString.weight x : ℝ) / (n : ℝ) =
              ∑' r, (M (mkData x) r).toReal * (oneWayMarginals (mkData x) j / (n : ℝ)) := by
            rw [tsum_mul_right, Probability.PMF.tsum_toReal, one_mul, hmarg]
          rw [hconst]
          dsimp only [g]
          rw [← (Probability.PMF.summable_toReal_mul_of_abs_le _ _ (C := 1)
            fun r _ => hproj r j).tsum_sub ((Probability.PMF.summable_toReal _).mul_right _)]
          exact tsum_congr fun r => by ring
        rw [hdiff]
        have hbound : ∀ r, |proj r j - oneWayMarginals (mkData x) j / (n : ℝ)| ≤
            1 + |oneWayMarginals (mkData x) j / (n : ℝ)| := fun r => by
          linarith [abs_sub (proj r j) (oneWayMarginals (mkData x) j / (n : ℝ)), hproj r j]
        exact (abs_tsum_pmf_toReal_mul_le _ hbound).trans (hγ (mkData x) j)

/-- **Multi-column in-sample fingerprinting correlation lower bound**
[BunUllmanVadhan2018] [SteinkeUllman2017]: if a mechanism `M` (with bounded projection
`|proj r j| ≤ 1`) answers every one-way marginal `oneWayMarginals x j / n` within expected error
`γ` on every dataset `x`, then the total expected tracing score across all `n` users is at least
`|κ| · (1 / 6 - γ / 2)`. -/
theorem fingerprintingCodePMF_sum_score_ge {n : ℕ} (hn : 1 ≤ n)
    {κ R : Type*} [Fintype κ] [DecidableEq κ]
    (M : (Fin n → κ → Bool) → PMF R) (proj : R → κ → ℝ)
    (hproj : ∀ r j, |proj r j| ≤ 1)
    {γ : ℝ} (hγ : ∀ x j,
      ∑' r, (M x r).toReal * |proj r j - oneWayMarginals x j / (n : ℝ)| ≤ γ) :
    (Fintype.card κ : ℝ) * (1 / 6 - γ / 2) ≤
      ∑ i : Fin n, ∑ V : κ → BitString (n + 2),
        (fingerprintingCodePMF n κ V).toReal *
          (∑' r, (M (fingerprintingDataset V) r).toReal *
            fingerprintingScore V i (proj r)) := by
  rw [fingerprintingCodePMF_sum_score_eq_col_sum M proj hproj]
  calc (Fintype.card κ : ℝ) * (1 / 6 - γ / 2)
      = ∑ _j : κ, (1 / 6 - γ / 2) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun j _ => fingerprintingCodePMF_per_col_ge hn M proj hproj hγ j

end MultiColumn

end Cslib.Privacy
