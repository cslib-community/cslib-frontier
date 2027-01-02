/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy.CrossEntropy
public import Mathlib.Analysis.Convex.Basic
import CslibFrontier.Probability.Entropy.Minimax
import CslibFrontier.Probability.Entropy.Infinite
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Mix

/-!
# A feasible minimax law need not maximize entropy

A counterexample to the last sentence of [PolyanskiyWu2025], CUP prepublication
2024-08-16, Corollary 5.10, p. 99. Block `n` has mass `2^(-n-1)` distributed
uniformly across `2^(n²)` points. Allow a single bit of extra expected log loss.
Putting a vanishing amount of mass on a distant block nearly gains this bit
of entropy, while the minimax law remains the original model.

The construction is original.
-/

public section

namespace Cslib.Probability.PMF

open MeasureTheory Set
open scoped ENNReal unitInterval

private abbrev Block (n : ℕ) := Fin (2 ^ (n ^ 2))

private noncomputable def blockLaw (n : ℕ) : PMF (Block n) :=
  PMF.uniformOfFintype _

private noncomputable def model : PMF (Σ n, Block n) :=
  (geometric (1/2) (by norm_num) (by norm_num)).bind fun n => (blockLaw n).map (Sigma.mk n)

private lemma block_entropy (n : ℕ) :
    extendedEntropy (blockLaw n) = ENNReal.ofReal ((n : ℝ) ^ 2) := by
  rw [extendedEntropy_eq_ofReal, blockLaw, entropy_uniform, Fintype.card_fin]
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  norm_cast

private lemma model_finite : extendedEntropy model ≠ ⊤ := by
  rw [model, extendedEntropy_bind_sigma, extendedEntropy_geometric]
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ?_⟩
  simp only [geometric_apply, block_entropy, ← ENNReal.ofReal_mul (by positivity :
    0 ≤ (1 - 1 / 2 : ℝ) * (1 / 2) ^ (_ : ℕ))]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)]
  · exact ENNReal.ofReal_ne_top
  have h := (summable_pow_mul_geometric_of_norm_lt_one 2
    (r := (1/2 : ℝ)) (by norm_num)).mul_left (1 - 1/2)
  exact h.congr fun n => by ring

private lemma block_loss (n : ℕ) :
    crossEntropy ((blockLaw n).map (Sigma.mk n)) model =
      ENNReal.ofReal ((n : ℝ) ^ 2 + n + 1) := by
  rw [crossEntropy, tsum_map_mul]
  have hm (x : Block n) : (model ⟨n, x⟩).toReal =
      (1 - 1 / 2) * (1 / 2) ^ n * ((2 : ℝ) ^ (n ^ 2))⁻¹ := by
    rw [model, bind_sigma_apply, ENNReal.toReal_mul, geometric_apply_toReal,
      blockLaw, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_fin]
    push_cast
    rfl
  have hs (x : Block n) : surprisal model ⟨n, x⟩ = (n : ℝ) ^ 2 + n + 1 := by
    rw [surprisal, hm, Real.logb, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num,
      one_div, Real.log_inv, Real.log_pow, Real.log_inv, Real.log_inv, Real.log_pow]
    push_cast
    field_simp [(Real.log_pos one_lt_two).ne']
    ring
  have hn (x : Block n) : model ⟨n, x⟩ ≠ 0 := by
    have h : 0 < (model ⟨n, x⟩).toReal := by rw [hm]; positivity
    exact fun he => by simp [he] at h
  simp only [ite_eq_right (hn _), hs, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private lemma loss_affine {X : Type*} {p q r : PMF X} (s : PMF X) {a b : ℝ≥0∞}
    (h : ∀ x, r x = a * p x + b * q x) :
    crossEntropy r s = a * crossEntropy p s + b * crossEntropy q s := by
  simp only [crossEntropy, h, add_mul, mul_assoc, tsum_add, ENNReal.tsum_mul_left]

private lemma convex_loss {X : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] (q : PMF X) (c : ℝ≥0∞) :
    Convex ℝ≥0∞ ((fun p : PMF X => p.toMeasure) '' {p | crossEntropy p q ≤ c}) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨r, hr, rfl⟩ a b _ _ hab
  let μ := a • p.toMeasure + b • r.toMeasure
  have : IsProbabilityMeasure μ := ⟨by simp [μ, hab]⟩
  refine ⟨μ.toPMF, ?_, Measure.toPMF_toMeasure μ⟩
  change crossEntropy μ.toPMF q ≤ c
  have he (x : X) : μ.toPMF x = a * p x + b * r x := by
    simp [Measure.toPMF_apply, μ, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [loss_affine q he]
  exact (add_le_add (mul_le_mul_of_nonneg_left hp zero_le)
    (mul_le_mul_of_nonneg_left hr zero_le)).trans_eq (by rw [← add_mul, hab, one_mul])

private lemma loss_sup :
    (⨆ p ∈ {p | crossEntropy p model ≤ extendedEntropy model + 1}, extendedEntropy p) =
      extendedEntropy model + 1 := by
  let H := (extendedEntropy model).toReal
  let S := {p | crossEntropy p model ≤ extendedEntropy model + 1}
  let C := ⨆ p ∈ S, extendedEntropy p
  have hC : C ≤ extendedEntropy model + 1 :=
    iSup_le fun p => iSup_le fun hp => (extendedEntropy_le_crossEntropy p model).trans hp
  have hf := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨model_finite, ENNReal.one_ne_top⟩) hC
  have hh : 0 ≤ H := ENNReal.toReal_nonneg
  have he : ENNReal.ofReal H = extendedEntropy model := ENNReal.ofReal_toReal model_finite
  have bound (n : ℕ) :
      (n : ℝ) ^ 2 + (n ^ 2 + (n : ℝ)) * H ≤ (n ^ 2 + (n : ℝ) + 1) * C.toReal := by
    let d := (n : ℝ) ^ 2 + n + 1
    have hd : 0 < d := by unfold d; positivity
    let t : I := ⟨1 / d, div_nonneg zero_le_one hd.le,
      (div_le_iff₀ hd).mpr (by unfold d; nlinarith)⟩
    let r := (blockLaw n).map (Sigma.mk n)
    have hr : mix t r model ∈ S := by
      change crossEntropy (mix t r model) model ≤ _
      rw [loss_affine model (mix_apply t r model), crossEntropy_self, block_loss]
      have htd : ENNReal.ofReal (t : ℝ) * ENNReal.ofReal d = 1 := by
        rw [← ENNReal.ofReal_mul t.property.1, show (t : ℝ) * d = 1 from
          one_div_mul_cancel hd.ne', ENNReal.ofReal_one]
      rw [htd, add_comm]
      exact add_le_add (mul_le_of_le_one_left' (by simp [t.property.1])) le_rfl
    have ht : ENNReal.ofReal ((t : ℝ) * (n : ℝ) ^ 2 + (1 - t) * H) ≤ C := by
      refine le_trans ?_ (le_iSup_of_le (mix t r model) (le_iSup_of_le hr le_rfl) :
        extendedEntropy (mix t r model) ≤ C)
      have hb := tsum_mul_extendedEntropy_le_extendedEntropy_bind (coin t)
        (fun b => if b then r else model)
      rw [tsum_bool, ← mix_eq_coin_bind] at hb
      have hu : extendedEntropy r = ENNReal.ofReal ((n : ℝ) ^ 2) :=
        (extendedEntropy_map_of_injOn (blockLaw n) (f := Sigma.mk n)
          (fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2)).trans (block_entropy n)
      have hn := sub_nonneg.mpr t.property.2
      rw [ENNReal.ofReal_add (by positivity) (mul_nonneg hn hh),
        ENNReal.ofReal_mul t.property.1, ENNReal.ofReal_mul hn, he]
      simpa only [coin_apply, Bool.false_eq_true, ↓reduceIte, hu, add_comm] using hb
    have hl := (ENNReal.ofReal_le_iff_le_toReal hf).mp ht
    change 1 / d * (n : ℝ) ^ 2 + (1 - 1 / d) * H ≤ C.toReal at hl
    field_simp at hl
    unfold d at hl
    nlinarith
  refine le_antisymm hC ?_
  change extendedEntropy model + 1 ≤ C
  rw [← he, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add hh zero_le_one,
    ENNReal.ofReal_le_iff_le_toReal hf]
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * C.toReal + 1) / (H + 1 - C.toReal))
  have hn' := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
  have hnn := ENNReal.toReal_nonneg (a := C)
  have hn1 : 1 ≤ (n : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (show n ≠ 0 by rintro rfl; norm_num at hn'; linarith)
  nlinarith [bound n, mul_lt_mul_of_pos_left hn' (by linarith : 0 < (n : ℝ)),
    mul_nonneg (sub_nonneg.mpr hn1) hnn]

/-- Counterexample to countable attainment in Corollary 5.10. A convex family
with bounded entropy can contain its unique minimax law and yet have no
entropy maximizer. The alphabet is a countable union of finite blocks. -/
theorem exists_minimax_mem_without_entropy_maximizer :
    ∃ S : Set (PMF (Σ n : ℕ, Fin (2 ^ (n ^ 2)))),
      Convex ℝ≥0∞ ((fun p => p.toMeasure) '' S) ∧
      (⨆ p ∈ S, extendedEntropy p) ≠ ⊤ ∧
      (∃ q ∈ S, (⨆ p ∈ S, crossEntropy p q) = ⨆ p ∈ S, extendedEntropy p) ∧
      ¬ ∃ p ∈ S, IsMaxOn extendedEntropy S p := by
  have : MeasurableSingletonClass (Σ n, Block n) := by
    constructor
    intro x
    exact MeasurableSpace.measurableSet_iInf.mpr fun n =>
      (Set.to_countable (Sigma.mk n ⁻¹' {x})).measurableSet
  let S := {p | crossEntropy p model ≤ extendedEntropy model + 1}
  have hm : model ∈ S := by
    change crossEntropy model model ≤ _
    rw [crossEntropy_self]
    exact le_self_add
  have hf : (⨆ p ∈ S, extendedEntropy p) ≠ ⊤ :=
    loss_sup.trans_ne (ENNReal.add_ne_top.mpr ⟨model_finite, ENNReal.one_ne_top⟩)
  have he : (⨆ p ∈ S, crossEntropy p model) = ⨆ p ∈ S, extendedEntropy p :=
    le_antisymm (le_trans (b := extendedEntropy model + 1)
      (iSup_le fun _ => iSup_le fun hp => hp) loss_sup.ge)
      (iSup₂_mono fun p _ => extendedEntropy_le_crossEntropy p model)
  refine ⟨S, convex_loss model _, hf, ⟨model, hm, he⟩, ?_⟩
  rintro ⟨p, hp, hmax⟩
  have h := eq_minimax_of_isMaxOn_extendedEntropy hp hf he hmax
  subst p
  have hle : extendedEntropy model + 1 ≤ extendedEntropy model :=
    loss_sup.ge.trans (iSup_le fun _ => iSup_le fun hr => hmax hr)
  exact (ENNReal.lt_add_right model_finite one_ne_zero).not_ge hle

end Cslib.Probability.PMF
