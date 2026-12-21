/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.AffineSubspaceHelpers
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.AffineSubspaceMCA
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CountingHelpers
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Beyond-`δ₂/3` Soundness of 2D Tensor-Code Proximity Testing

Proves Theorem 10 (`tensorCode_proximity_test_soundness`): for arbitrary linear codes
`C₁ ≤ (ι₁ → F)` and `C₂ ≤ (ι₂ → F)` over any finite field `F` with `e < |F|`, `2 * e < d₂`, and
`(1 - e / n₂)^3 > 1 - d₂ / n₂`, if a matrix `W` has column-Hamming distance `> e` from
`tensorCode C₁ C₂`, then the 2-round tensor-code proximity verifier accepts at most a fraction
`max ((1 - (e + 1) / n₂)^t + (curveMcaBound n₂ d₂ 1 1 (n₂ - e) + 2) / |F|, (1 - (d₂ - e) / n₂)^t)`
of `(r, q) ∈ (ι₁ → F) × (Fin t → ι₂)`. In particular, whenever `δ₂ > 3 - √5`, testing soundness
reaches the exact information-theoretic optimum `δ₂ / 2`.

## Main results

* `Cslib.Code.LinearCodeIOPP.tensorCode_proximity_test_soundness`: 2-round tensor-code proximity
  testing soundness up to `min (δ₂/2, θ₃(δ₂))`.

## References

* [S. Ames, C. Hazay, Y. Ishai, M. Venkitasubramaniam, *Ligero: Lightweight Sublinear Arguments
  Without a Trusted Setup*][AmesHazayIshaiVenkitasubramaniam2017]
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- Row-close branch of 2-round tensor-code proximity testing soundness: if `W` is `> e`
columns far from `tensorCode C₁ C₂` yet within `e` columns of a matrix `U` whose rows all lie in
`C₂`, then at most `n₂ - (d₂ - e)` columns of `W` lie in `C₁`, bounding the verifier acceptance
rate by `(1 - (d₂ - e) / n₂)^t`. -/
private lemma tensorCode_soundness_of_close_rows
    {F ι₁ ι₂ : Type*} [Field F] [Fintype F] [Fintype ι₁] [Fintype ι₂] [DecidableEq F]
    {C₁ : Submodule F (ι₁ → F)} {C₂ : Submodule F (ι₂ → F)} {d₂ e t : ℕ}
    (hn₂ : 0 < Fintype.card ι₂) (hdn₂ : d₂ ≤ Fintype.card ι₂)
    (hmin₂ : (d₂ : ℕ∞) ≤ minDist (C₂ : Set (ι₂ → F)))
    (W U : ι₁ → ι₂ → F) (hUrows : ∀ i₁, U i₁ ∈ C₂)
    (hUdis : (Finset.univ.filter (fun i₂ => ∃ i₁, W i₁ i₂ ≠ U i₁ i₂)).card ≤ e)
    (hfar : ∀ U' ∈ tensorCode C₁ C₂,
      e < (Finset.univ.filter (fun i₂ => ∃ i₁, W i₁ i₂ ≠ U' i₁ i₂)).card)
    (prover : (ι₁ → F) → (ι₂ → F))
    (Acc : Finset ((ι₁ → F) × (Fin t → ι₂)))
    (hAcc : ∀ p ∈ Acc, tensorVerifierAccepts C₁ C₂ W prover p.fst p.snd) :
    (Acc.card : ℝ) / ((Fintype.card F : ℝ) ^ Fintype.card ι₁ * (Fintype.card ι₂ : ℝ) ^ t) ≤
      (1 - ((d₂ - e : ℕ) : ℝ) / Fintype.card ι₂) ^ t := by
  classical
  set n₁ := Fintype.card ι₁
  set n₂ := Fintype.card ι₂
  set q := Fintype.card F
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  have hn₂_pos : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
  have hden_pos : (0 : ℝ) < (q : ℝ) ^ n₁ * (n₂ : ℝ) ^ t :=
    mul_pos (pow_pos hq_pos n₁) (pow_pos hn₂_pos t)
  let J : Finset ι₂ := Finset.univ.filter (fun i₂ => ∀ i₁, W i₁ i₂ = U i₁ i₂)
  let K : Finset ι₂ := J.filter (fun i₂ => (fun i₁ => W i₁ i₂) ∈ C₁)
  have hK_le : K.card ≤ n₂ - d₂ := by
    by_contra hgt
    push Not at hgt
    have hUcols : ∀ k ∈ K, (fun i₁ => U i₁ k) ∈ C₁ := by
      intro k hk
      have hkJ : k ∈ J := (Finset.mem_filter.mp hk).1
      have hkC1 : (fun i₁ => W i₁ k) ∈ C₁ := (Finset.mem_filter.mp hk).2
      have heq : (fun i₁ => U i₁ k) = (fun i₁ => W i₁ k) :=
        funext (fun i₁ => ((Finset.mem_filter.mp hkJ).2 i₁).symm)
      rwa [heq]
    have hfarU := hfar U (mem_tensorCode_of_many_cols_mem hmin₂ U hUrows K hgt hUcols)
    omega
  let GoodCols : Finset ι₂ := Finset.univ.filter (fun i₂ => (fun i₁ => W i₁ i₂) ∈ C₁)
  have hGood_le : GoodCols.card ≤ n₂ - (d₂ - e) := by
    have hsub : GoodCols ⊆ K ∪ Finset.univ.filter (fun i₂ => ∃ i₁, W i₁ i₂ ≠ U i₁ i₂) := by
      intro i₂ hi₂
      by_cases hi₂J : i₂ ∈ J
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hi₂J, (Finset.mem_filter.mp hi₂).2⟩)
      · apply Finset.mem_union_right
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hi₂J ⊢
        exact hi₂J
    have hGood_n₂ : GoodCols.card ≤ n₂ := by
      simpa only [Finset.card_univ] using Finset.card_filter_le (Finset.univ : Finset ι₂) _
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  have hAcc_sub : Acc ⊆ Finset.univ ×ˢ Fintype.piFinset (fun _ : Fin t => GoodCols) := by
    rintro ⟨r, qs⟩ hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr
      (fun ℓ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hAcc ⟨r, qs⟩ hp).2.2 ℓ⟩)⟩
  have hcard_le : Acc.card ≤ q ^ n₁ * (n₂ - (d₂ - e)) ^ t := by
    calc Acc.card
        ≤ (Finset.univ ×ˢ Fintype.piFinset (fun _ : Fin t => GoodCols)).card :=
          Finset.card_le_card hAcc_sub
      _ = q ^ n₁ * GoodCols.card ^ t := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_piFinset_const]
      _ ≤ q ^ n₁ * (n₂ - (d₂ - e)) ^ t :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hGood_le t)
  have hreal : (Acc.card : ℝ) ≤ (q : ℝ) ^ n₁ * ((n₂ - (d₂ - e) : ℕ) : ℝ) ^ t := by
    exact_mod_cast hcard_le
  rw [div_le_iff₀ hden_pos, one_sub_natDiv_eq_sub_div hn₂ (by omega), div_pow]
  have hcancel :
      ((n₂ - (d₂ - e) : ℕ) : ℝ) ^ t / (n₂ : ℝ) ^ t * ((q : ℝ) ^ n₁ * (n₂ : ℝ) ^ t) =
      (q : ℝ) ^ n₁ * ((n₂ - (d₂ - e) : ℕ) : ℝ) ^ t := by
    field_simp [(pow_pos hn₂_pos t).ne']
  linarith

/-- **Theorem 10 (Beyond-`δ₂/3` Soundness of 2D Tensor-Code Proximity Testing).**
For arbitrary linear codes `C₁ ≤ (ι₁ → F)` and `C₂ ≤ (ι₂ → F)` over any finite field `F` with
`d₂ ≤ minDist C₂`, `e < |F|`, `2 * e < d₂`, and `(1 - e / n₂)^3 > 1 - d₂ / n₂`, if a matrix `W`
has column-Hamming distance `> e` from `tensorCode C₁ C₂`, then for every `t ≥ 1` the fraction of
`(r, q) ∈ (ι₁ → F) × (Fin t → ι₂)` accepted by the 2-round tensor proximity verifier is at most
`max ((1 - (e + 1)/n₂)^t + (curveMcaBound n₂ d₂ 1 1 (n₂ - e) + 2) / |F|, (1 - (d₂ - e)/n₂)^t)`. -/
theorem tensorCode_proximity_test_soundness
    {F ι₁ ι₂ : Type*} [Field F] [Fintype F] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq F]
    {C₁ : Submodule F (ι₁ → F)} {C₂ : Submodule F (ι₂ → F)} {d₂ e t : ℕ}
    (hn₁ : 0 < Fintype.card ι₁) (hn₂ : 0 < Fintype.card ι₂)
    (hd₂ : 0 < d₂) (hdn₂ : d₂ ≤ Fintype.card ι₂)
    (h2e : 2 * e < d₂) (hq : e < Fintype.card F) (ht : 1 ≤ t)
    (hmin₂ : (d₂ : ℕ∞) ≤ minDist (C₂ : Set (ι₂ → F)))
    (hη : 0 < (1 - (e : ℝ) / Fintype.card ι₂) ^ 3 - (1 - (d₂ : ℝ) / Fintype.card ι₂))
    (W : ι₁ → ι₂ → F)
    (hfar : ∀ U ∈ tensorCode C₁ C₂,
      e < (Finset.univ.filter (fun i₂ => ∃ i₁, W i₁ i₂ ≠ U i₁ i₂)).card)
    (prover : (ι₁ → F) → (ι₂ → F))
    (Acc : Finset ((ι₁ → F) × (Fin t → ι₂)))
    (hAcc : ∀ p ∈ Acc, tensorVerifierAccepts C₁ C₂ W prover p.fst p.snd) :
    (Acc.card : ℝ) / ((Fintype.card F : ℝ) ^ Fintype.card ι₁ * (Fintype.card ι₂ : ℝ) ^ t) ≤
      max ((1 - ((e + 1 : ℕ) : ℝ) / Fintype.card ι₂) ^ t +
            (curveMcaBound (Fintype.card ι₂) d₂ 1 1 (Fintype.card ι₂ - e) + 2) /
              (Fintype.card F : ℝ))
          ((1 - ((d₂ - e : ℕ) : ℝ) / Fintype.card ι₂) ^ t) := by
  classical
  have _ := ht
  by_cases hrow : ∃ U : ι₁ → ι₂ → F, (∀ i₁, U i₁ ∈ C₂) ∧
      (Finset.univ.filter (fun i₂ => ∃ i₁, W i₁ i₂ ≠ U i₁ i₂)).card ≤ e
  · rcases hrow with ⟨U, hUrows, hUdis⟩
    exact le_trans
      (tensorCode_soundness_of_close_rows hn₂ hdn₂ hmin₂ W U hUrows hUdis hfar prover Acc hAcc)
      (le_max_right _ _)
  · refine le_trans ?_ (le_max_left _ _)
    set n₁ := Fintype.card ι₁
    set n₂ := Fintype.card ι₂
    set q := Fintype.card F
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
    have hn₂_pos : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
    have hden_pos : (0 : ℝ) < (q : ℝ) ^ n₁ * (n₂ : ℝ) ^ t :=
      mul_pos (pow_pos hq_pos n₁) (pow_pos hn₂_pos t)
    let e₁ : ι₁ ≃ Fin n₁ := Fintype.equivFin ι₁
    let u_fin : Fin n₁ → ι₂ → F := fun j => W (e₁.symm j)
    let BadR : Finset (ι₁ → F) :=
      Finset.univ.filter (fun r => ∃ c ∈ C₂, hammingDist (rowBatch W r) c ≤ e)
    let BadR_fin : Finset (Fin n₁ → F) := BadR.image (fun r j => r (e₁.symm j))
    have hBadR_card : BadR_fin.card = BadR.card :=
      Finset.card_image_of_injective _ (fun _ _ heq => funext fun i₁ => by
        simpa only [Equiv.symm_apply_apply] using congr_fun heq (e₁ i₁))
    have hBadR_prop : ∀ x ∈ BadR_fin, ∃ c ∈ C₂, hammingDist (affineEval 0 u_fin x) c ≤ e := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
      rcases (Finset.mem_filter.mp hr).2 with ⟨c, hcC, hdist⟩
      have hev : affineEval 0 u_fin (fun j => r (e₁.symm j)) = rowBatch W r := funext fun i₂ => by
        simp only [affineEval, Pi.zero_apply, zero_add, u_fin, rowBatch]
        exact Equiv.sum_comp e₁.symm (fun i₁ => r i₁ * W i₁ i₂)
      exact ⟨c, hcC, hev.symm ▸ hdist⟩
    have hBadR_density : (BadR.card : ℝ) / (q : ℝ) ^ n₁ ≤
        (curveMcaBound n₂ d₂ 1 1 (n₂ - e) + 2) / (q : ℝ) := by
      rcases affineSubspace_mca_dimIndependent hn₂ hd₂ hdn₂ hn₁ h2e hq hmin₂ hη 0 u_fin
          BadR_fin hBadR_prop with ⟨_, v, haff, _⟩ | hbound
      · exfalso
        apply hrow
        refine ⟨fun i₁ => v (e₁ i₁), fun i₁ => haff.2.1 (e₁ i₁),
          (Finset.card_le_card (fun i₂ hi₂ => ?_)).trans haff.2.2⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₂ ⊢
        rcases hi₂ with ⟨i₁, hi₁⟩
        exact Or.inr ⟨e₁ i₁, by simpa only [u_fin, Equiv.symm_apply_apply] using hi₁⟩
      · rwa [hBadR_card] at hbound
    have hAcc_le_nat : Acc.card ≤ BadR.card * n₂ ^ t + q ^ n₁ * (n₂ - (e + 1)) ^ t := by
      have htail := card_acc_le_bad_add_good_pow (M := n₂ - (e + 1)) Acc BadR (fun r hr => by
        by_cases hpr : prover r ∈ C₂
        · have hgt_e : e + 1 ≤ hammingDist (rowBatch W r) (prover r) := by
            by_contra hle
            push Not at hle
            exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, prover r, hpr, by omega⟩)
          let Agr : Finset ι₂ := Finset.univ.filter (fun i₂ => rowBatch W r i₂ = prover r i₂)
          have hAgr_le : Agr.card ≤ n₂ - (e + 1) := by
            have hcompl := card_filter_eq_add_hammingDist (rowBatch W r) (prover r)
            dsimp only [Agr]
            omega
          exact card_filter_pi_le_pow _ Agr hAgr_le (fun qs hqs ℓ =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hAcc (r, qs) hqs).2.1 ℓ⟩)
        · have hemp : Finset.univ.filter (fun qs : Fin t → ι₂ => (r, qs) ∈ Acc) = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr (fun qs hqs =>
              hpr (hAcc (r, qs) (Finset.mem_filter.mp hqs).2).1)
          rw [hemp, Finset.card_empty]
          exact Nat.zero_le _)
      simpa only [Fintype.card_fun] using htail
    have hreal_nat : (Acc.card : ℝ) ≤
        (BadR.card : ℝ) * (n₂ : ℝ) ^ t + (q : ℝ) ^ n₁ * ((n₂ - (e + 1) : ℕ) : ℝ) ^ t := by
      exact_mod_cast hAcc_le_nat
    rw [one_sub_natDiv_eq_sub_div hn₂ (by omega), div_pow, div_le_iff₀ hden_pos]
    have hBadR_mul : (BadR.card : ℝ) ≤
        ((curveMcaBound n₂ d₂ 1 1 (n₂ - e) + 2) / (q : ℝ)) * (q : ℝ) ^ n₁ :=
      (div_le_iff₀ (pow_pos hq_pos n₁)).mp hBadR_density
    have h1 : (BadR.card : ℝ) * (n₂ : ℝ) ^ t ≤
        ((curveMcaBound n₂ d₂ 1 1 (n₂ - e) + 2) / (q : ℝ)) * ((q : ℝ) ^ n₁ * (n₂ : ℝ) ^ t) := by
      have := mul_le_mul_of_nonneg_right hBadR_mul (pow_pos hn₂_pos t).le
      linarith
    have h2 : (q : ℝ) ^ n₁ * ((n₂ - (e + 1) : ℕ) : ℝ) ^ t =
        (((n₂ - (e + 1) : ℕ) : ℝ) ^ t / (n₂ : ℝ) ^ t) * ((q : ℝ) ^ n₁ * (n₂ : ℝ) ^ t) := by
      field_simp [(pow_pos hn₂_pos t).ne']
    linarith

end Cslib.Code.LinearCodeIOPP
