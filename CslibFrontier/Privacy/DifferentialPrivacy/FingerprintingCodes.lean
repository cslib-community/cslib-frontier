/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Fingerprinting.Column
public import CslibFrontier.Privacy.DifferentialPrivacy.Packing
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Ring

/-!
# Multi-column Beta-binomial fingerprinting codes and tracing correlation bounds

This module builds on the exact single-column Beta-binomial law in
`CslibFrontier.Privacy.DifferentialPrivacy.Fingerprinting.Column` (publicly re-exported here) to
establish the multi-column fingerprinting-code machinery underlying the **Bun–Ullman–Vadhan**
[BunUllmanVadhan2018] and **Steinke–Ullman** [SteinkeUllman2017] approximate `(ε, δ)`-differential
privacy lower bounds for one-way marginals (building on Tardos [Tardos2008]):

1. **Multi-column fingerprinting code distribution (`fingerprintingCodePMF`):**
   Taking `κ` independent columns from `fingerprintingColPMF (n + 2)` gives an `n`-row dataset
   `fingerprintingDataset V`, a fresh replacement row `fingerprintingFreshRow V`, and an
   independent shadow row `fingerprintingShadowRow V`. Swapping row `i` with the shadow row across
   arbitrary column subsets (`flipCols`) preserves the code law and fixes the adjacent replaced
   dataset `fingerprintingReplaced V i`, giving exact out-of-sample sign symmetry
   (`fingerprintingCodePMF_replaced_pos_eq_neg`) and second-moment bound `≤ |κ|`
   (`fingerprintingCodePMF_replaced_sq_le`, `fingerprintingCodePMF_replaced_abs_le_sqrt`), while
   any mechanism answering all `|κ|` one-way marginals within expected error `γ` attains total
   in-sample correlation at least `|κ| · (1 / 6 - γ / 2)` (`fingerprintingCodePMF_sum_score_ge`).
2. **Bounded real expectation shift under `(ε, δ)`-DP (`DifferentiallyPrivate.tsum_toReal_mul_le`,
   `DifferentiallyPrivate.tsum_toReal_mul_signed_le`):**
   Lifts `DifferentiallyPrivate.tsum_mul_le` to bounded real-valued statistics `|f r| ≤ B`.

## Main definitions

* `Cslib.Privacy.fingerprintingCodePMF`: independent `κ`-column fingerprinting code distribution.
* `Cslib.Privacy.fingerprintingDataset`, `Cslib.Privacy.fingerprintingFreshRow`,
  `Cslib.Privacy.fingerprintingShadowRow`, `Cslib.Privacy.fingerprintingReplaced`: dataset and
  shadow/replacement row views of a fingerprinting code draw.
* `Cslib.Privacy.fingerprintingScore`: per-user inner-product tracing score against the shadow row.

## Main results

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
    have hg_toReal (r : R) : (g r).toReal = f r / B :=
      ENNReal.toReal_ofReal (div_nonneg (hf0 r) hB_pos.le)
    ennreal_to_real at hdp
    simp only [hg_toReal, ← mul_div_assoc, tsum_div_const] at hdp
    have hmul := mul_le_mul_of_nonneg_right hdp hB_pos.le
    rw [div_mul_cancel₀ _ hB_pos.ne', add_mul, div_mul_cancel₀ _ hB_pos.ne'] at hmul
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
  rw [Probability.PMF.tsum_toReal_mul_eq_pos_sub_neg (M x) fun r _ => hfB r]
  linarith

end BoundedExpectation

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
    swapRowShadow i r.castSucc.castSucc = r.castSucc.castSucc :=
  Equiv.swap_apply_of_ne_of_ne (by fin_index) (by fin_index)

private theorem swapRowShadow_apply_fresh (i : Fin n) :
    swapRowShadow i (Fin.last n).castSucc = (Fin.last n).castSucc :=
  Equiv.swap_apply_of_ne_of_ne (by fin_index) (by fin_index)

/-- Involution swapping user `i` with the shadow row on every column satisfying `P`. -/
private def flipCols (P : κ → Prop) [DecidablePred P] (i : Fin n) :
    (κ → BitString (n + 2)) ≃ (κ → BitString (n + 2)) where
  toFun V j := if P j then V j ∘ swapRowShadow i else V j
  invFun V j := if P j then V j ∘ swapRowShadow i else V j
  left_inv V := by funext j t; by_cases hj : P j <;> simp [hj, swapRowShadow]
  right_inv V := by funext j t; by_cases hj : P j <;> simp [hj, swapRowShadow]

private theorem fingerprintingCodePMF_flipCols [Fintype κ] (P : κ → Prop) [DecidablePred P]
    (i : Fin n) (V : κ → BitString (n + 2)) :
    fingerprintingCodePMF n κ (flipCols P i V) = fingerprintingCodePMF n κ V := by
  simp only [fingerprintingCodePMF_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : P j
  · simp only [flipCols, Equiv.coe_fn_mk, hj, ↓reduceIte]
    exact fingerprintingColPMF_comp_equiv (swapRowShadow i) (V j)
  · simp only [flipCols, Equiv.coe_fn_mk, hj, ↓reduceIte]

private theorem fingerprintingReplaced_flipCols (P : κ → Prop) [DecidablePred P] (i : Fin n)
    (V : κ → BitString (n + 2)) :
    fingerprintingReplaced (flipCols P i V) i = fingerprintingReplaced V i := by
  funext r j
  rcases eq_or_ne r i with rfl | hri
  · by_cases hj : P j <;>
      simp [fingerprintingReplaced, fingerprintingFreshRow, flipCols, hj, swapRowShadow_apply_fresh]
  · by_cases hj : P j <;>
      simp [fingerprintingReplaced, fingerprintingDataset, flipCols, Function.update_of_ne hri,
        hj, swapRowShadow_apply_ne hri]

private def fingerprintingColTerm (V : κ → BitString (n + 2)) (i : Fin n) {R : Type*}
    (proj : R → κ → ℝ) (j : κ) (r : R) : ℝ :=
  (((fingerprintingDataset V i j).toNat : ℝ) - ((fingerprintingShadowRow V j).toNat : ℝ)) *
    proj r j

private theorem fingerprintingColTerm_flipCols (P : κ → Prop) [DecidablePred P] (i : Fin n)
    {R : Type*} (proj : R → κ → ℝ) (V : κ → BitString (n + 2)) (j : κ) (r : R) :
    fingerprintingColTerm (flipCols P i V) i proj j r =
      if P j then -fingerprintingColTerm V i proj j r else fingerprintingColTerm V i proj j r := by
  by_cases hj : P j
  · simp only [fingerprintingColTerm, fingerprintingDataset, fingerprintingShadowRow,
      flipCols, Equiv.coe_fn_mk, hj, ↓reduceIte, Function.comp_apply, swapRowShadow,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  · simp only [fingerprintingColTerm, fingerprintingDataset, fingerprintingShadowRow,
      flipCols, Equiv.coe_fn_mk, hj, ↓reduceIte]

private theorem fingerprintingScore_flipAllCols [Fintype κ] (i : Fin n)
    (V : κ → BitString (n + 2)) (a : κ → ℝ) :
    fingerprintingScore (flipCols (fun _ => True) i V) i a = -fingerprintingScore V i a := by
  simp only [fingerprintingScore, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa only [fingerprintingColTerm, ↓reduceIte] using
    fingerprintingColTerm_flipCols (fun _ => True) i (fun _ => a) V j ()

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
  refine Fintype.sum_equiv (flipCols (fun _ => True) i) _ _ fun V => ?_
  rw [fingerprintingCodePMF_flipCols, fingerprintingReplaced_flipCols]
  congr 1
  refine tsum_congr fun r => ?_
  rw [fingerprintingScore_flipAllCols, neg_neg]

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
    refine Fintype.sum_equiv (flipCols (· = j₁) i) _ _ fun V => ?_
    rw [fingerprintingCodePMF_flipCols, fingerprintingReplaced_flipCols, ← mul_neg, ← tsum_neg]
    congr 1
    refine tsum_congr fun r => ?_
    rw [fingerprintingColTerm_flipCols, fingerprintingColTerm_flipCols]
    simp only [↓reduceIte, hne.symm]
    ring
  linarith

private theorem fingerprintingCodePMF_replaced_diag_le_one [Fintype κ] [DecidableEq κ] {R : Type*}
    (M : (Fin n → κ → Bool) → PMF R) (proj : R → κ → ℝ)
    (hproj : ∀ r j, |proj r j| ≤ 1) (i : Fin n) (j : κ) :
    ∑ V : κ → BitString (n + 2), (fingerprintingCodePMF n κ V).toReal *
        (∑' r, (M (fingerprintingReplaced V i) r).toReal *
          (fingerprintingColTerm V i proj j r * fingerprintingColTerm V i proj j r)) ≤ 1 := by
  refine Probability.PMF.sum_toReal_mul_le_of_support (fingerprintingCodePMF n κ) fun V _ =>
    Probability.PMF.tsum_toReal_mul_le_of_support _
      (summable_replaced_mul_colTerm_prod M proj hproj i V j j) fun r _ => ?_
  have h1 := abs_le.mp (abs_fingerprintingColTerm_le V i proj hproj j r)
  nlinarith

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
      sum_ring [fingerprintingScore, fingerprintingColTerm]
    simp_rw [hsq, Finset.mul_sum]
    rw [Summable.tsum_finsetSum fun j₁ _ =>
      summable_sum fun j₂ _ => summable_replaced_mul_colTerm_prod M proj hproj i V j₁ j₂]
    exact Finset.sum_congr rfl fun j₁ _ =>
      Summable.tsum_finsetSum fun j₂ _ => summable_replaced_mul_colTerm_prod M proj hproj i V j₁ j₂
  calc ∑ V : κ → BitString (n + 2), (fingerprintingCodePMF n κ V).toReal *
          (∑' r, (M (fingerprintingReplaced V i) r).toReal *
            (fingerprintingScore V i (proj r)) ^ 2)
      = ∑ j₁ : κ, ∑ j₂ : κ,
          ∑ V : κ → BitString (n + 2), (fingerprintingCodePMF n κ V).toReal *
            (∑' r, (M (fingerprintingReplaced V i) r).toReal *
              (fingerprintingColTerm V i proj j₁ r * fingerprintingColTerm V i proj j₂ r)) := by
        sum_ring [hexpand]
    _ = ∑ j₁ : κ, ∑ V : κ → BitString (n + 2), (fingerprintingCodePMF n κ V).toReal *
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
    Probability.PMF.tsum_toReal_mul_nonneg _ fun _ _ => abs_nonneg _
  have hfC : ∀ V, f V ≤ (Fintype.card κ : ℝ) := fun V =>
    Probability.PMF.tsum_toReal_mul_le_of_support _
      (Probability.PMF.summable_toReal_mul_of_abs_le _ _ (C := (Fintype.card κ : ℝ))
        fun r _ => (abs_abs _).trans_le (abs_fingerprintingScore_le V i (hproj r)))
      fun r _ => abs_fingerprintingScore_le V i (hproj r)
  have houter : (∑ V, (fingerprintingCodePMF n κ V).toReal * f V) ^ 2 ≤
      ∑ V, (fingerprintingCodePMF n κ V).toReal * f V ^ 2 := by
    simpa only [tsum_fintype] using
      Probability.PMF.sq_tsum_toReal_mul_le (fingerprintingCodePMF n κ) (C := (Fintype.card κ : ℝ))
        fun V _ => (abs_of_nonneg (hf0 V)).trans_le (hfC V)
  have hinner : ∀ V, f V ^ 2 ≤
      ∑' r, (M (fingerprintingReplaced V i) r).toReal * (fingerprintingScore V i (proj r)) ^ 2 :=
    fun V => by
      simpa only [sq_abs] using Probability.PMF.sq_tsum_toReal_mul_le
        (M (fingerprintingReplaced V i)) (C := (Fintype.card κ : ℝ))
        fun r _ => (abs_abs _).trans_le (abs_fingerprintingScore_le V i (hproj r))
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
  have htsum_j : ∀ (V : κ → BitString (n + 2)) (i : Fin n),
      ∑' r, (M (fingerprintingDataset V) r).toReal * fingerprintingScore V i (proj r) =
      ∑ j : κ, (((V j i.castSucc.castSucc).toNat : ℝ) -
          ((V j (Fin.last (n + 1))).toNat : ℝ)) *
        (∑' r, (M (fingerprintingDataset V) r).toReal * proj r j) := fun V i => by
    simp_rw [fingerprintingScore, Finset.mul_sum]
    rw [Summable.tsum_finsetSum fun j _ =>
      Probability.PMF.summable_toReal_mul_of_abs_le _ _ (C := 1) fun r _ => by
        simpa only [fingerprintingColTerm] using abs_fingerprintingColTerm_le V i proj hproj j r]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun r => ?_
    simp only [fingerprintingDataset, fingerprintingShadowRow]
    ring
  sum_ring [htsum_j]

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
        have hg_eq (v : BitString (n + 2)) :
            fingerprintingDataset (splitColEquiv j (v, rest)) =
              mkData (fun i => v i.castSucc.castSucc) := funext fun i => funext fun k => by
          by_cases hk : k = j <;> simp [fingerprintingDataset, splitColEquiv, mkData, hk]
        simp_rw [hg_eq]
        refine fingerprinting_col_lower_bound_two_extra hn
          (fun x => ∑' r, (M (mkData x) r).toReal * proj r j) fun x => ?_
        have hmarg : oneWayMarginals (mkData x) j = (BitString.weight x : ℝ) := by
          rw [oneWayMarginals_apply, BitString.weight]
          congr 2; ext i; simp [mkData]
        rw [← hmarg]
        exact (Probability.PMF.abs_tsum_toReal_mul_sub_le (M (mkData x))
          (fun r _ => hproj r j) _).trans (hγ (mkData x) j)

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
