/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CoreEngine
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CountingHelpers
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Mutual Correlated Agreement and Universal Relaxed Ceiling for Curves

Establishes the positive curve proximity-gap theorems for general linear codes over arbitrary
fields using the discrete-Jensen Lagrange collinearity engine from
`CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CoreEngine`:

1. `weighted_mca_curve_linear` (Theorem 1): weighted Mutual Correlated Agreement for degree-`r`
   curves up to `(A_thr / (B * n))^(r + 2) > 1 - d / n` with exception count at most
   `curveMcaBound n d r B A_thr`.
2. `unweighted_mca_line_beyond_unique` (Corollary 2): affine-line (`r = 1`) specialization up to
   `(1 - e / n)^3 > 1 - d / n`, strictly beating `δ / 3` for all `δ ∈ (0, 1)` and strictly
   exceeding the unique-decoding radius `δ / 2` whenever `δ > 3 - √5`.
3. `relaxed_correlatedAgreement_curve_universal` (Theorem 7): universal relaxed correlated
   agreement ceiling above `θ_{r + 2}(δ)` holding for every linear code without any minimum
   distance assumption.

## Main results

* `Cslib.Code.LinearCodeIOPP.weighted_mca_curve_linear`: weighted Mutual Correlated Agreement for
  degree-`r` curves in arbitrary linear codes.
* `Cslib.Code.LinearCodeIOPP.unweighted_mca_line_beyond_unique`: unweighted affine-line MCA up to
  `1 - (1 - δ)^(1/3)`.
* `Cslib.Code.LinearCodeIOPP.relaxed_correlatedAgreement_curve_universal`: universal relaxed
  correlated-agreement ceiling approaching `1 - (1 - θ)^(r + 1)`.
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- **Theorem 1 (Weighted Mutual Correlated Agreement for Degree-`r` Curves in General Linear
Codes).** For every linear code `C` with `d ≤ minDist C` over any field `F`, any degree `r ≥ 1`,
any `B`-bounded integer weight function `w : ι → {0, …, B}`, and any weighted agreement threshold
`A_thr ≤ B * n` satisfying `(A_thr / (B * n))^(r + 2) > 1 - d / n`, every finite set `S ⊆ F` of
Mutual Correlated Agreement exceptions on the degree-`r` curve `∑ β^j u_j` has cardinality at most
`curveMcaBound n d r B A_thr`. -/
theorem weighted_mca_curve_linear
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d r B A_thr : ℕ}
    (hn : 0 < Fintype.card ι) (hd : 0 < d) (hdn : d ≤ Fintype.card ι)
    (hr : 1 ≤ r) (hB : 0 < B) (hA : A_thr ≤ B * Fintype.card ι)
    (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (w : ι → ℕ) (hw : ∀ i, w i ≤ B)
    (hη : 0 < ((A_thr : ℝ) / (B * Fintype.card ι)) ^ (r + 2) - (1 - (d : ℝ) / Fintype.card ι))
    (u : Fin (r + 1) → ι → F) (S : Finset F)
    (hS : ∀ β ∈ S, ∃ c ∈ C, A_thr ≤ wtAgree w (curveEval u β) c ∧
      ∀ v : Fin (r + 1) → ι → F, IsCorrAgreeWt C w A_thr u v → c ≠ curveEval v β) :
    (S.card : ℝ) ≤ curveMcaBound (Fintype.card ι) d r B A_thr := by
  classical
  by_contra hgt
  push Not at hgt
  set n := Fintype.card ι
  set M := S.card
  set α : ℝ := (A_thr : ℝ) / ((B : ℝ) * n)
  set δ : ℝ := (d : ℝ) / n
  set η : ℝ := α ^ (r + 2) - (1 - δ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hδ_pos : 0 < δ := div_pos hd_pos hn_pos
  have hη_pos : 0 < η := by simpa only [α, δ, η, n] using hη
  have hMgt : (r + 1 : ℝ) +
      (2 * δ * r * ((B * n - A_thr + 1 : ℕ) : ℝ) + 2 * (r + 1 : ℝ) * (r + 2 : ℝ)) / η <
      (M : ℝ) := by
    simpa only [curveMcaBound, α, δ, η, n, M] using hgt
  have hM_split : (2 * δ * r * ((B * n - A_thr + 1 : ℕ) : ℝ)) / η +
      (2 * (r + 1 : ℝ) * (r + 2 : ℝ)) / η < (M : ℝ) - (r + 1 : ℝ) := by
    rw [← add_div]
    linarith
  have hM2 : 2 * (r + 1 : ℝ) * (r + 2 : ℝ) / η < (M : ℝ) - (r + 1 : ℝ) := by
    have : 0 ≤ 2 * δ * r * ((B * n - A_thr + 1 : ℕ) : ℝ) / η := by positivity
    linarith
  have hM_ge_r2 : r + 2 ≤ M := by
    have hpos : (0 : ℝ) < 2 * (r + 1 : ℝ) * (r + 2 : ℝ) / η := by positivity
    have h1 : ((r + 1 : ℕ) : ℝ) < (M : ℝ) := by
      push_cast
      linarith
    have h2 : r + 1 < M := Nat.cast_lt.mp h1
    omega
  choose c_wit hc_mem hc_agree hc_unexp using hS
  let c : F → ι → F := fun β => if h : β ∈ S then c_wit β h else 0
  have hc_mem' : ∀ β ∈ S, c β ∈ C := fun β hβ => by
    simp only [c, hβ, ↓reduceDIte]
    exact hc_mem β hβ
  have hc_agree' : ∀ β ∈ S, A_thr ≤ wtAgree w (curveEval u β) (c β) := fun β hβ => by
    simp only [c, hβ, ↓reduceDIte]
    exact hc_agree β hβ
  have hc_unexp' : ∀ β ∈ S, ∀ v : Fin (r + 1) → ι → F,
      IsCorrAgreeWt C w A_thr u v → c β ≠ curveEval v β := fun β hβ => by
    simp only [c, hβ, ↓reduceDIte]
    exact hc_unexp β hβ
  let GoodT := (S.powersetCard (r + 2)).filter (fun T =>
    n - d < (Finset.univ.filter (fun i : ι => ∀ β ∈ T, curveEval u β i = c β i)).card)
  have hGoodT_lb := card_goodTuples_ge_of_jensen hn hd hdn hB hA w hw u c S hc_agree'
    hη_pos hM_ge_r2 hM2
  obtain ⟨R, hRPR, hRext⟩ := exists_good_extension_base S r hM_ge_r2 GoodT
    (Finset.filter_subset _ _) hGoodT_lb
  have hKgt : r * (B * n - A_thr + 1) <
      r + 1 + (S.filter (fun β => β ∉ R ∧ insert β R ∈ GoodT)).card := by
    have hM1 : (2 * δ / η) * (r * ((B * n - A_thr + 1 : ℕ) : ℝ)) < (M : ℝ) - (r + 1 : ℝ) := by
      have : 0 < 2 * (r + 1 : ℝ) * (r + 2 : ℝ) / η := by positivity
      have heq : (2 * δ * r * ((B * n - A_thr + 1 : ℕ) : ℝ)) / η =
          (2 * δ / η) * (r * ((B * n - A_thr + 1 : ℕ) : ℝ)) := by ring
      linarith
    have hmul := mul_lt_mul_of_pos_left hM1 (div_pos hη_pos (by positivity : 0 < 2 * δ))
    have hcancel : (η / (2 * δ)) * ((2 * δ / η) * ((r : ℝ) * ((B * n - A_thr + 1 : ℕ) : ℝ))) =
        (r : ℝ) * ((B * n - A_thr + 1 : ℕ) : ℝ) := by
      field_simp [hη_pos.ne', hδ_pos.ne']
    have hRext' : (η / (2 * δ)) * ((M : ℝ) - (r + 1 : ℝ)) ≤
        ((S.filter (fun β => β ∉ R ∧ insert β R ∈ GoodT)).card : ℝ) := hRext
    have hreal : ((r * (B * n - A_thr + 1) : ℕ) : ℝ) <
        ((r + 1 + (S.filter (fun β => β ∉ R ∧ insert β R ∈ GoodT)).card : ℕ) : ℝ) := by
      push_cast at hmul hcancel ⊢
      linarith
    exact_mod_cast hreal
  obtain ⟨hRS, hRcard⟩ := Finset.mem_powersetCard.mp hRPR
  obtain ⟨hcorr, hRcoll⟩ := corrAgreeWt_of_good_extensions hmin w hw u c S R hRS hRcard
    hc_mem' hc_agree' GoodT
    (fun T hT => ⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1,
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2, (Finset.mem_filter.mp hT).2⟩)
    hKgt
  obtain ⟨β₀, hβ₀⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
  exact hc_unexp' β₀ (hRS hβ₀) _ hcorr (hRcoll β₀ hβ₀)

/-- **Corollary 2 (Affine-Line MCA Beyond `δ/3` and Past the Unique-Decoding Radius `δ/2`).**
Instantiating Theorem 1 at `r = 1`, `B = 1`, `w ≡ 1` yields full unweighted Mutual Correlated
Agreement for affine lines in every linear code up to `(1 - e/n)^3 > 1 - d/n`, strictly beating
`δ/3` for all `δ ∈ (0, 1)` and strictly exceeding `δ/2` for all `δ > 3 - √5`. -/
theorem unweighted_mca_line_beyond_unique
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d e : ℕ}
    (hn : 0 < Fintype.card ι) (hd : 0 < d) (hdn : d ≤ Fintype.card ι)
    (he : e ≤ Fintype.card ι) (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (hη : 0 < (1 - (e : ℝ) / Fintype.card ι) ^ 3 - (1 - (d : ℝ) / Fintype.card ι))
    (u : Fin 2 → ι → F) (S : Finset F)
    (hS : ∀ β ∈ S, ∃ c ∈ C, hammingDist (curveEval u β) c ≤ e ∧
      ∀ v : Fin 2 → ι → F, IsCorrAgree C e u v → c ≠ curveEval v β) :
    (S.card : ℝ) ≤ curveMcaBound (Fintype.card ι) d 1 1 (Fintype.card ι - e) := by
  have hη' : 0 < (((Fintype.card ι - e : ℕ) : ℝ) / ((1 : ℕ) * Fintype.card ι)) ^ (1 + 2) -
      (1 - (d : ℝ) / Fintype.card ι) := by
    rw [unitWeight_gap_eq hn he]
    exact hη
  refine weighted_mca_curve_linear hn hd hdn le_rfl one_pos (by omega) hmin
    (fun _ => 1) (fun _ => le_rfl) hη' u S (fun β hβ => ?_)
  rcases hS β hβ with ⟨c, hcC, hdist, hunexp⟩
  refine ⟨c, hcC, ?_, fun v hv => hunexp v (isCorrAgree_of_wt_one he hv)⟩
  have hcompl := wtAgree_one_add_hammingDist (curveEval u β) c
  omega

/-- **Theorem 7 (Universal Relaxed Correlated-Agreement Ceiling Above `θ_{r+2}(δ)`).**
For any linear code `C` (without any minimum-distance assumption) and any `M ≥ r + 1` points
`S ⊆ F` where `curveEval u β` lies within distance `e` of `C`, there exists a codeword tuple
`v : Fin (r + 1) → ι → F` in `C` whose correlated disagreement fraction is at most
`1 - (∏_{j=0}^r max 0 (M * (1 - e/n) - j)) / (∏_{j=0}^r (M - j))`. -/
theorem relaxed_correlatedAgreement_curve_universal
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {r e : ℕ}
    (hn : 0 < Fintype.card ι) (he : e ≤ Fintype.card ι)
    (u : Fin (r + 1) → ι → F) (S : Finset F) (hM : r + 1 ≤ S.card)
    (hS : ∀ β ∈ S, ∃ c ∈ C, hammingDist (curveEval u β) c ≤ e) :
    ∃ v : Fin (r + 1) → ι → F, (∀ j, v j ∈ C) ∧
      ((Finset.univ.filter (fun i => ∃ j, u j i ≠ v j i)).card : ℝ) / (Fintype.card ι : ℝ) ≤
        1 - (∏ j ∈ Finset.range (r + 1),
              max (0 : ℝ) ((S.card : ℝ) * (1 - (e : ℝ) / Fintype.card ι) - (j : ℝ))) /
            (∏ j ∈ Finset.range (r + 1), ((S.card : ℝ) - (j : ℝ))) := by
  classical
  set n := Fintype.card ι
  set M := S.card
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  choose c_wit hc_mem hc_dist using hS
  let c : F → ι → F := fun β => if h : β ∈ S then c_wit β h else 0
  have hc_mem' : ∀ β ∈ S, c β ∈ C := fun β hβ => by
    simp only [c, hβ, ↓reduceDIte]
    exact hc_mem β hβ
  have hc_wt : ∀ β ∈ S, n - e ≤ wtAgree (fun _ => 1) (curveEval u β) (c β) := fun β hβ => by
    have hcompl := wtAgree_one_add_hammingDist (curveEval u β) (c β)
    have hdist : hammingDist (curveEval u β) (c β) ≤ e := by
      simp only [c, hβ, ↓reduceDIte]
      exact hc_dist β hβ
    omega
  let g : ι → ℕ := fun i => (S.filter (fun β => curveEval u β i = c β i)).card
  have hsum_g : (M : ℝ) * (1 - (e : ℝ) / n) ≤ (∑ i : ι, (g i : ℝ)) / n := by
    have havg := weighted_avg_agree_le hn one_pos (fun _ => 1) (fun _ => le_rfl) u c S hc_wt
    rwa [Nat.cast_one, one_mul, ← one_sub_natDiv_eq_sub_div hn he] at havg
  have hjensen := jensen_choose_sum hn (r + 1) g ((M : ℝ) * (1 - (e : ℝ) / n)) hsum_g
  let PR := S.powersetCard (r + 1)
  let sharedAgree : Finset F → ℕ :=
    fun R => (Finset.univ.filter (fun i : ι => ∀ β ∈ R, curveEval u β i = c β i)).card
  have hPR_card : PR.card = Nat.choose M (r + 1) := Finset.card_powersetCard _ _
  have hPR_pos : 0 < PR.card := by
    rw [hPR_card]
    exact Nat.choose_pos hM
  have hprod_M : (∏ j ∈ Finset.range (r + 1), ((M : ℝ) - (j : ℝ))) =
      ((Nat.factorial (r + 1) : ℕ) : ℝ) * (PR.card : ℝ) := by
    rw [hPR_card, ← fallingMax_natCast (r + 1) M, fallingMax_natCast_eq_prod hM]
  have hsum_ge : (PR.card : ℝ) * ((n : ℝ) * fallingMax (r + 1) ((M : ℝ) * (1 - (e : ℝ) / n)) /
      (∏ j ∈ Finset.range (r + 1), ((M : ℝ) - (j : ℝ)))) ≤
      ∑ R ∈ PR, (sharedAgree R : ℝ) := by
    have hfact_pos : (0 : ℝ) < ((Nat.factorial (r + 1) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hPR_ne : (PR.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hPR_pos).ne'
    have hcast : ∑ R ∈ PR, (sharedAgree R : ℝ) =
        ∑ i : ι, ((Nat.choose (g i) (r + 1) : ℕ) : ℝ) := by
      exact_mod_cast sum_sharedAgree_powersetCard u c S
    rw [hcast, hprod_M,
      show (PR.card : ℝ) * ((n : ℝ) * fallingMax (r + 1) ((M : ℝ) * (1 - (e : ℝ) / n)) /
          (((Nat.factorial (r + 1) : ℕ) : ℝ) * (PR.card : ℝ))) =
        (n : ℝ) * fallingMax (r + 1) ((M : ℝ) * (1 - (e : ℝ) / n)) /
          ((Nat.factorial (r + 1) : ℕ) : ℝ) by field_simp [hfact_pos.ne', hPR_ne]]
    exact (div_le_iff₀' hfact_pos).mpr hjensen
  obtain ⟨R, hRPR, hRagr⟩ :=
    Finset.exists_le_of_card_mul_le_sum (Finset.card_pos.mp hPR_pos) hsum_ge
  obtain ⟨hRS, hRcard⟩ := Finset.mem_powersetCard.mp hRPR
  let v := lagrangeCodeTuple (r := r) R c
  refine ⟨v, fun j => lagrangeCodeTuple_mem R c (fun β hβ => hc_mem' β (hRS hβ)) j, ?_⟩
  have hcard_agr : sharedAgree R ≤
      (Finset.univ.filter (fun i : ι => ∀ j : Fin (r + 1), u j i = v j i)).card := by
    refine Finset.card_le_card (fun i hi => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lagrange_coeff_eq_of_agree hRcard u c i hi
  have hcompl :
      (Finset.univ.filter (fun i : ι => ∀ j : Fin (r + 1), u j i = v j i)).card +
        (Finset.univ.filter (fun i : ι => ∃ j : Fin (r + 1), u j i ≠ v j i)).card = n := by
    convert card_disagree_add_agree u v
  have hdis_real :
      ((Finset.univ.filter (fun i : ι => ∃ j : Fin (r + 1), u j i ≠ v j i)).card : ℝ) ≤
      (n : ℝ) - (sharedAgree R : ℝ) := by
    have hle_nat : (Finset.univ.filter (fun i : ι => ∃ j : Fin (r + 1), u j i ≠ v j i)).card +
        sharedAgree R ≤ n := by omega
    have hcast :
        ((Finset.univ.filter (fun i : ι => ∃ j : Fin (r + 1), u j i ≠ v j i)).card : ℝ) +
        (sharedAgree R : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle_nat
    linarith
  rw [div_le_iff₀ hn_pos]
  have hRHS_eq : (1 - fallingMax (r + 1) ((M : ℝ) * (1 - (e : ℝ) / n)) /
      (∏ j ∈ Finset.range (r + 1), ((M : ℝ) - (j : ℝ)))) * (n : ℝ) =
      (n : ℝ) - (n : ℝ) * fallingMax (r + 1) ((M : ℝ) * (1 - (e : ℝ) / n)) /
        (∏ j ∈ Finset.range (r + 1), ((M : ℝ) - (j : ℝ))) := by ring
  have hbound :
      ((Finset.univ.filter (fun i : ι => ∃ j : Fin (r + 1), u j i ≠ v j i)).card : ℝ) ≤
        (1 - fallingMax (r + 1) ((M : ℝ) * (1 - (e : ℝ) / n)) /
          (∏ j ∈ Finset.range (r + 1), ((M : ℝ) - (j : ℝ)))) * (n : ℝ) := by
    rw [hRHS_eq]
    linarith
  simpa only [fallingMax, M, n] using hbound

end Cslib.Code.LinearCodeIOPP
