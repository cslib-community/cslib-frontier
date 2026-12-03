/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent
public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.BatchVolume
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Compression
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Comparing tensor-power compression with element-distinctness volume

This conditional form of [OpenAI2026MatrixExponentNineFourths, Proposition 2.3] takes the
one-step estimate of Theorem 2.1 and the joint-batch lower bound of Theorem 2.2 as inputs.
A concrete sorting circuit supplies the initial upper bound. The argument chooses a fixed
number of rounds before choosing a width, checks the size condition at each round, and keeps
the total batch count at most `2 ^ w` throughout.

The analytic argument adapts OpenAI's `OAI.LinearAlgebra.MatrixExponent.Iteration` at the
cited release. Here the iteration bounds the native minimum volume. Each compressed network
bounds that minimum after regrouping its exterior bits and charging its internal wires.
-/

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

open Filter Frontier Frontier.OpenBitNetwork Boolean Boolean.ElementDistinctness

private abbrev listBits (w : ℕ) := 2 ^ w * (2 * w)

private theorem tendsto_listBits : Tendsto listBits atTop atTop :=
  tendsto_atTop_mono (fun w => (show w ≤ 2 * w by lia).trans
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos w))) tendsto_id

/-- Flatten two independently indexed batch coordinates into one. The output graph may have
arbitrary edges between the copies. -/
private theorem batchVolume_le_of_power {K V E V' E' : Type} [CommSemiring K]
    [Fintype V] [Fintype E] [DecidableEq E] [Fintype V'] [Fintype E'] [DecidableEq E']
    {w t d : ℕ} (N : OpenBitNetwork K (Fin t × Fin (listBits w)) V E)
    (M : OpenBitNetwork K (Fin d × (Fin t × Fin (listBits w))) V' E') (hM : M.Trivalent)
    (hN : ∀ z, N.contraction z = ∏ i : Fin t,
      if elementDistinctness (2 ^ w) (2 * w) (fun q => z (i, q)) then 1 else 0)
    (hpow : ∀ x, M.contraction x = ∏ i : Fin d, N.contraction (fun a => x (i, a))) :
    batchVolume K w (d * t) ≤ M.volume := by
  let e : Fin (d * t) × Fin (listBits w) ≃ Fin d × (Fin t × Fin (listBits w)) :=
    (finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  obtain ⟨P, ht, hv, hp⟩ := M.exists_reindex hM e
  rw [← hv]
  apply minTrivalentVolume_le _ P ht
  intro x
  rw [hp, hpow]
  simp only [hN]
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  rfl

/-- Apply an arbitrary tensor-power compression to a minimum-volume batch. Independent copies of
a batch can be regrouped, so the compression gives a one-step inequality on the same minimum. -/
private theorem compressed_batch {K : Type} [CommSemiring K]
    (compress : HasTensorPowerCompression K) {η : ℝ} (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ w : ℕ in atTop, ∀ t : ℕ, 0 < t →
      let n := listBits w
      let h : ℝ := Nat.clog 2 n
      (batchVolume K w t : ℝ) ≤ (n : ℝ) ^ (21 / 20 : ℝ) →
      ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ (n : ℝ) ^ δ ∧
        (batchVolume K w (d * t) : ℝ) ≤ d * (3 * ((batchVolume K w t : ℝ) * h ^ (-γ) +
          ((t : ℝ) * n) * h ^ η)) := by
  obtain ⟨γ, hg, step⟩ := compress η hη
  refine ⟨γ, hg, fun δ hδ => ?_⟩
  filter_upwards [tendsto_listBits.eventually (step δ hδ)] with w hc
  intro t ht n h hadmit
  obtain ⟨_, _, _, _, _, N, htN, hN, hv⟩ := exists_network_eq_batchVolume K w t
  have hNv : (N.size : ℝ) ≤ batchVolume K w t := Nat.cast_le.mpr (N.size_le_volume.trans_eq hv)
  have he : Nat.card (Fin t × Fin (listBits w)) = t * n := by simp [n]
  obtain ⟨d, hd, hdδ, _, _, _, _, _, M, htM, hM, hcost⟩ := hc _ _ _ N htN
    (he.symm ▸ Nat.le_mul_of_pos_left _ ht) (hNv.trans hadmit)
  refine ⟨d, hd, hdδ, ?_⟩
  have cost : (M.size : ℝ) ≤ d * ((N.size : ℝ) * h ^ (-γ) + (t : ℝ) * n * h ^ η) := by
    simpa only [he, Nat.cast_mul] using hcost
  calc
    (batchVolume K w (d * t) : ℝ) ≤ M.volume :=
      Nat.cast_le.mpr (batchVolume_le_of_power N M htM hN hM)
    _ ≤ 3 * (M.size : ℝ) := by exact_mod_cast htM.volume_le_three_mul_size
    _ ≤ 3 * (d * ((batchVolume K w t : ℝ) * h ^ (-γ) + (t : ℝ) * n * h ^ η)) :=
      mul_le_mul_of_nonneg_left (cost.trans (by gcongr)) (by norm_num)
    _ = _ := by ring

private theorem width_bounds {w : ℕ} (hw : 2 ≤ w) :
    w ≤ Nat.clog 2 (listBits w) ∧ Nat.clog 2 (listBits w) ≤ w ^ 2 ∧
    listBits w ≤ (2 ^ w) ^ 2 := by
  have h : 2 * w ≤ 2 ^ w := by
    have hpred := Nat.lt_two_pow_self (n := w - 1)
    rw [← Nat.two_pow_pred_add_two_pow_pred (by lia : 0 < w)]
    lia
  have hbits : listBits w ≤ (2 ^ w) ^ 2 := by
    simpa only [sq] using Nat.mul_le_mul_left (2 ^ w) h
  refine ⟨?_, ?_, hbits⟩
  · have hh := Nat.clog_mono_right 2
      (show 2 ^ w ≤ listBits w from Nat.le_mul_of_pos_right _ (by lia))
    rwa [Nat.clog_pow 2 w (by decide)] at hh
  · apply le_trans (b := w + w) _ (by nlinarith)
    apply Nat.clog_le_of_le_pow
    simpa only [pow_add, sq] using hbits

private theorem large_width {b : ℝ} (hb : 0 < b) :
    ∀ᶠ w : ℕ in atTop, 128 ≤ w ∧ 6 ≤ (w : ℝ) ^ b ∧
      (w : ℝ) ^ (3 : ℝ) ≤ (listBits w : ℝ) ^ (1 / 40 : ℝ) := by
  have ht : Tendsto (fun w : ℕ => (w : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he := isLittleO_rpow_exp_pos_mul_atTop 3 (by positivity : 0 < Real.log 2 / 40)
  filter_upwards [eventually_ge_atTop 128, ((tendsto_rpow_atTop hb).comp ht).eventually_ge_atTop 6,
    ht.eventually he.eventuallyLE] with w hw hb' he'
  refine ⟨hw, hb', ?_⟩
  calc
    (w : ℝ) ^ (3 : ℝ) ≤ Real.exp (Real.log 2 / 40 * w) := by
      simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ (w : ℝ) ^ (3 : ℝ)),
        Real.norm_of_nonneg (Real.exp_nonneg _)] using he'
    _ = ((2 : ℝ) ^ w) ^ (1 / 40 : ℝ) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      exact_mod_cast (show 2 ^ w ≤ listBits w from Nat.le_mul_of_pos_right _ (by lia))

/-- The lower bound absorbs the additive exterior charge at each compression. The factor
three converts the compressed graph's size to volume. -/
private theorem compression_saves {w h e m γ σ b : ℝ} (hw : 1 ≤ w)
    (hh : w ≤ h) (hh' : h ≤ w ^ 2) (hm : 0 ≤ m) (he : 0 ≤ e)
    (hlarge : 6 ≤ w ^ b) (hb : 0 < b) (hg : 2 * b ≤ γ) (hs : 2 * b ≤ σ / 2)
    (hlower : e * w ^ σ ≤ m) :
    3 * (m * h ^ (-γ) + e * h ^ (σ / 4)) ≤ m * w ^ (-b) := by
  have hw' : 0 < w := zero_lt_one.trans_le hw
  have hleft : m * h ^ (-γ) ≤ m * w ^ (-(2 * b)) :=
    mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_nonpos hw' hh (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hw (neg_le_neg hg))) hm
  have hright : e * h ^ (σ / 4) ≤ m * w ^ (-(2 * b)) := by
    calc
      _ ≤ e * (w ^ 2) ^ (σ / 4) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hw'.le.trans hh) hh' (by linarith)) he
      _ = (e * w ^ σ) * w ^ (-(σ / 2)) := by
        rw [← Real.rpow_natCast_mul hw'.le, mul_assoc, ← Real.rpow_add hw']
        congr 2
        ring
      _ ≤ m * w ^ (-(σ / 2)) := mul_le_mul_of_nonneg_right hlower (by positivity)
      _ ≤ m * w ^ (-(2 * b)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw (neg_le_neg hs)) hm
  calc
    _ ≤ 6 * (m * w ^ (-(2 * b))) := by linarith
    _ ≤ w ^ b * (m * w ^ (-(2 * b))) := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = m * w ^ (-b) := by
      rw [mul_left_comm, ← Real.rpow_add hw', show b + -(2 * b) = -b by ring]

/-- Conditional fixed-width comparison from [OpenAI2026MatrixExponentNineFourths, Proposition
2.3]. Here `omega K` is the exponent for division-free circuits computing formal polynomial
identities. The paper also allows division by a nonzero rational function. The one-step
tensor-power compression estimate below `9/4` and the strict joint element-distinctness volume
lower bound for `1 ≤ t ≤ 2 ^ w` remain open in
[#9127](https://github.com/cslib-community/cslib-frontier/issues/9127). From these premises the
theorem constructs the sorting seed and verifies every compression in a fixed number of rounds. -/
public theorem nine_quarters_le_omega_of_network_bounds (K : Type) [Field K]
    (compress : omega K < 9 / 4 → HasTensorPowerCompression K)
    (hard : ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ w : ℕ in atTop, ∀ t : ℕ, 0 < t → t ≤ 2 ^ w →
      (t * (2 ^ w * (2 * w)) : ℕ) * (w : ℝ) ^ σ < batchVolume K w t) :
    9 / 4 ≤ omega K := by
  by_contra! hω
  obtain ⟨σ, hs, lower⟩ := hard
  obtain ⟨γ, hg, step⟩ := compressed_batch (compress hω) (η := σ / 4) (by positivity)
  let b := min γ (σ / 2) / 2
  have hb : 0 < b := half_pos (lt_min hg (half_pos hs))
  have hbg : 2 * b ≤ γ := by dsimp [b]; linarith [min_le_left γ (σ / 2)]
  have hbs : 2 * b ≤ σ / 2 := by dsimp [b]; linarith [min_le_right γ (σ / 2)]
  obtain ⟨J, hJ⟩ := exists_nat_gt (3 / b)
  have hstop : 3 < (J : ℝ) * b := (div_lt_iff₀ hb).mp hJ
  have hJpos : 0 < (J : ℝ) := lt_trans (by positivity) hJ
  let δ := (1 / 40 : ℝ) / J
  have hδ : 0 < δ := div_pos (by norm_num) hJpos
  obtain ⟨w, ⟨hw, hbpow, hcube⟩, hl, hc⟩ :=
    ((large_width hb).and (lower.and (step δ hδ))).exists
  let n := listBits w
  let h : ℝ := Nat.clog 2 n
  have hw₁ : 1 ≤ (w : ℝ) := by exact_mod_cast (by lia : 1 ≤ w)
  have hw₀ : 0 < (w : ℝ) := zero_lt_one.trans_le hw₁
  obtain ⟨hlo, hhi, hcap⟩ := width_bounds (show 2 ≤ w by lia)
  have hh : (w : ℝ) ≤ h := by dsimp [h, n]; exact_mod_cast hlo
  have hh' : h ≤ (w : ℝ) ^ 2 := by dsimp [h, n]; exact_mod_cast hhi
  have hn : 0 < n := by dsimp [n, listBits]; positivity
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  have copies {j t : ℕ} (hj : j ≤ J) (ht : (t : ℝ) ≤ (n : ℝ) ^ ((j : ℝ) * δ)) :
      (t : ℝ) ≤ (n : ℝ) ^ (1 / 40 : ℝ) := by
    apply ht.trans (Real.rpow_le_rpow_of_exponent_le hn₁ ?_)
    calc
      _ ≤ (J : ℝ) * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hδ.le
      _ = 1 / 40 := by dsimp [δ]; field_simp
  have within {t : ℕ} (ht : (t : ℝ) ≤ (n : ℝ) ^ (1 / 40 : ℝ)) : t ≤ 2 ^ w := by
    have hncap : (n : ℝ) ≤ ((2 : ℝ) ^ w) ^ 2 := by exact_mod_cast hcap
    have hcap' : (n : ℝ) ^ (1 / 40 : ℝ) ≤ (2 : ℝ) ^ w := calc
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
      _ ≤ (((2 : ℝ) ^ w) ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hn₀.le hncap (by norm_num)
      _ = (2 : ℝ) ^ w := by rw [← Real.rpow_natCast_mul (by positivity)]; norm_num
    exact_mod_cast ht.trans hcap'
  have iterate (j : ℕ) (hj : j ≤ J) :
      ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ (n : ℝ) ^ ((j : ℝ) * δ) ∧
        (batchVolume K w t : ℝ) ≤ (t : ℝ) * n * (w : ℝ) ^ (3 - j * b) := by
    induction j with
    | zero =>
      refine ⟨1, by decide, by simp, ?_⟩
      simp only [Nat.cast_zero, Nat.cast_one, zero_mul, sub_zero, one_mul]
      have hseed := batchVolume_le_sorting K (show 0 < w by lia) 1
      have hC : (128 : ℝ) ≤ w := by exact_mod_cast hw
      calc
        _ ≤ 128 * (n : ℝ) * (w : ℝ) ^ 2 := by exact_mod_cast hseed.trans_eq (one_mul _)
        _ ≤ (w : ℝ) * n * (w : ℝ) ^ 2 := by gcongr
        _ = (n : ℝ) * (w : ℝ) ^ (3 : ℝ) := by norm_num; ring
    | succ j ih =>
      have hj' : j ≤ J := Nat.le_of_succ_le hj
      obtain ⟨t, ht, htj, hmj⟩ := ih hj'
      have ht' := copies hj' htj
      have hper : (w : ℝ) ^ (3 - j * b) ≤ (n : ℝ) ^ (1 / 40 : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hw₁ (sub_le_self _ (by positivity))).trans hcube
      have hsize : (batchVolume K w t : ℝ) ≤ (n : ℝ) ^ (21 / 20 : ℝ) := by
        calc
          _ ≤ (t : ℝ) * n * (w : ℝ) ^ (3 - j * b) := hmj
          _ ≤ (n : ℝ) ^ (1 / 40 : ℝ) * n * (n : ℝ) ^ (1 / 40 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right ht' hn₀.le) hper (by positivity) (by positivity)
          _ = (n : ℝ) ^ (21 / 20 : ℝ) := by
            rw [show (21 / 20 : ℝ) = 1 / 40 + 1 + 1 / 40 by norm_num,
              Real.rpow_add hn₀, Real.rpow_add hn₀, Real.rpow_one]
      obtain ⟨d, hd, hdδ, hcost⟩ := hc t ht hsize
      refine ⟨d * t, Nat.mul_pos hd ht, ?_, ?_⟩
      · rw [Nat.cast_mul, Nat.cast_succ, add_mul, one_mul, Real.rpow_add hn₀, mul_comm (d : ℝ)]
        exact mul_le_mul htj hdδ (by positivity) (by positivity)
      · have hlower : (t : ℝ) * n * (w : ℝ) ^ σ ≤ batchVolume K w t := by
          exact_mod_cast (hl t ht (within ht')).le
        calc
          (batchVolume K w (d * t) : ℝ) ≤ d * (3 * ((batchVolume K w t : ℝ) * h ^ (-γ) +
            (t : ℝ) * n * h ^ (σ / 4))) := hcost
          _ ≤ (d : ℝ) * ((batchVolume K w t : ℝ) * (w : ℝ) ^ (-b)) :=
            mul_le_mul_of_nonneg_left
              (compression_saves hw₁ hh hh' (by positivity) (by positivity) hbpow hb hbg hbs hlower)
              (by positivity)
          _ ≤ (d : ℝ) * ((t : ℝ) * n * (w : ℝ) ^ (3 - j * b) * (w : ℝ) ^ (-b)) := by gcongr
          _ = ((d * t : ℕ) : ℝ) * n * (w : ℝ) ^ (3 - (j.succ : ℝ) * b) := by
            rw [Nat.cast_mul d t, Nat.cast_succ, show 3 - ((j : ℝ) + 1) * b =
              (3 - (j : ℝ) * b) + -b by ring, Real.rpow_add hw₀]
            ring
  obtain ⟨t, ht, htJ, hmJ⟩ := iterate J le_rfl
  have hfinal : (batchVolume K w t : ℝ) ≤ (t : ℝ) * n :=
    hmJ.trans (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hw₁ (by linarith)))
  have hlower : (t : ℝ) * n * (w : ℝ) ^ σ < batchVolume K w t := by
    exact_mod_cast hl t ht (within (copies le_rfl htJ))
  exact hlower.not_ge (hfinal.trans (le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow hw₁ hs.le)))

end Cslib.Circuits.Arithmetic.MatrixMultiplication
