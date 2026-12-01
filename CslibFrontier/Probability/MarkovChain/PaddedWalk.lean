/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MarkovChain.PairLaw

/-!
# Padded pair laws

The padded walks in the proof of [OpenAI2026HamiltonianPermanent, Lemma 7.3]. For pair weights `f`
and `g` on `W × W`, the padded law `Cslib.Probability.MarkovChain.Padded.pad f g` is one half `f`
plus one half the diagonal law of the marginal of `g`. The padded laws `pad f g` and `pad g f` have
the same marginal (`Cslib.Probability.MarkovChain.Padded.map_fst_lawOf_pad_comm`), and the
conditional entropy of the second coordinate under `pad g f` is at least half that under `g`, minus
one bit (`Cslib.Probability.MarkovChain.Padded.conditionalEntropy_pad_ge`).

## Main definitions

* `Cslib.Probability.MarkovChain.Padded.lawOf`: the law with given real weights.
* `Cslib.Probability.MarkovChain.Padded.pad`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of
  Lemma 7.3][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Real
open scoped BigOperators

namespace Cslib.Probability.MarkovChain.Padded

open Cslib.Probability.PMF

variable {W : Type*} [Fintype W]

/-- Real pair weights that form a law. -/
structure IsLaw (f : W → W → ℝ) : Prop where
  nonneg : ∀ u v, 0 ≤ f u v
  sum_eq : ∑ u, ∑ v, f u v = 1

/-- The law with given real pair weights. -/
@[expose] noncomputable def lawOf (f : W → W → ℝ) (hf : IsLaw f) : PMF (W × W) :=
  PMF.ofFintype (fun p => ENNReal.ofReal (f p.1 p.2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => hf.nonneg p.1 p.2, Fintype.sum_prod_type,
      hf.sum_eq, ENNReal.ofReal_one])

theorem toReal_lawOf (f : W → W → ℝ) (hf : IsLaw f) (u v : W) :
    (lawOf f hf (u, v)).toReal = f u v := by
  simp [lawOf, ENNReal.toReal_ofReal (hf.nonneg u v)]

/-- The marginal of pair weights. -/
@[expose] def marg (f : W → W → ℝ) (u : W) : ℝ := ∑ v, f u v

theorem toReal_map_fst_lawOf (f : W → W → ℝ) (hf : IsLaw f) (u : W) :
    (((lawOf f hf).map Prod.fst) u).toReal = marg f u := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
    split_ifs <;> simp [PMF.apply_ne_top]), Fintype.sum_prod_type]
  simp only [apply_ite ENNReal.toReal, ENNReal.toReal_zero]
  rw [sum_eq_single u (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd (mem_univ u) h)]
  simp only [↓reduceIte]
  exact sum_congr rfl fun v _ => toReal_lawOf f hf u v

theorem marg_nonneg {f : W → W → ℝ} (hf : IsLaw f) (u : W) : 0 ≤ marg f u :=
  sum_nonneg fun v _ => hf.nonneg u v

variable [DecidableEq W]

/-- The padded weights: one half `f` plus one half the diagonal law of the marginal of `g`. -/
@[expose] noncomputable def pad (f g : W → W → ℝ) (u v : W) : ℝ :=
  (f u v + if u = v then marg g u else 0) / 2

theorem isLaw_pad {f g : W → W → ℝ} (hf : IsLaw f) (hg : IsLaw g) : IsLaw (pad f g) where
  nonneg u v := by
    unfold pad
    have := hf.nonneg u v
    split_ifs <;> linarith [marg_nonneg hg u]
  sum_eq := by
    simp only [pad, ← sum_div, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, hf.sum_eq]
    rw [show ∑ u, marg g u = 1 from hg.sum_eq]
    norm_num

theorem marg_pad (f g : W → W → ℝ) (u : W) : marg (pad f g) u = (marg f u + marg g u) / 2 := by
  simp only [marg, pad, ← sum_div, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]

theorem pad_symm {f g : W → W → ℝ} (hf : ∀ u v, f u v = f v u) (u v : W) :
    pad f g u v = pad f g v u := by
  unfold pad
  rw [hf u v]
  by_cases h : u = v
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- **The two padded laws have the same marginal.** -/
theorem map_fst_lawOf_pad_comm {f g : W → W → ℝ} (hf : IsLaw f) (hg : IsLaw g) :
    (lawOf (pad f g) (isLaw_pad hf hg)).map Prod.fst =
      (lawOf (pad g f) (isLaw_pad hg hf)).map Prod.fst := by
  ext u
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    toReal_map_fst_lawOf, toReal_map_fst_lawOf, marg_pad, marg_pad, add_comm]

/-! ### Entropies -/

omit [DecidableEq W] in
theorem entropy_lawOf (f : W → W → ℝ) (hf : IsLaw f) :
    entropy (lawOf f hf) = (∑ u, ∑ v, negMulLog (f u v)) / Real.log 2 := by
  rw [entropy_eq_sum, Fintype.sum_prod_type]
  simp only [toReal_lawOf]

omit [DecidableEq W] in
theorem entropy_map_fst_lawOf (f : W → W → ℝ) (hf : IsLaw f) :
    entropy ((lawOf f hf).map Prod.fst) = (∑ u, negMulLog (marg f u)) / Real.log 2 := by
  rw [entropy_eq_sum]
  simp only [toReal_map_fst_lawOf]

/-- Concavity of `x ↦ -x log x` at the midpoint. -/
theorem negMulLog_mid_ge {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (negMulLog x + negMulLog y) / 2 ≤ negMulLog ((x + y) / 2) := by
  have h := concaveOn_negMulLog.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  convert h using 1 <;> ring_nf

/-- The midpoint costs at most one bit over the average. -/
theorem negMulLog_mid_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    negMulLog ((x + y) / 2) ≤ (negMulLog x + negMulLog y) / 2 + (x + y) / 2 * Real.log 2 := by
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      -(a / 2 * Real.log ((a + b) / 2)) ≤ negMulLog a / 2 + a / 2 * Real.log 2 := by
    intro a b ha hb
    rcases ha.lt_or_eq with ha | ha
    · have hlog : Real.log (a / 2) ≤ Real.log ((a + b) / 2) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_div ha.ne' (by norm_num)] at hlog
      rw [negMulLog]
      nlinarith
    · subst ha; simp
  have h1 := key x y hx hy
  have h2 := key y x hy hx
  rw [add_comm y x] at h2
  rw [negMulLog]
  nlinarith

/-- **The conditional entropy under a padded law** is at least half the conditional entropy under
the unpadded law, minus one bit. -/
theorem conditionalEntropy_pad_ge {f g : W → W → ℝ} (hf : IsLaw f) (hg : IsLaw g) :
    ((∑ u, ∑ v, negMulLog (g u v)) - ∑ u, negMulLog (marg g u)) / Real.log 2 / 2 - 1 ≤
      conditionalEntropy (lawOf (pad g f) (isLaw_pad hg hf)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [conditionalEntropy, entropy_lawOf, entropy_map_fst_lawOf]
  -- The joint entropy.
  have hjoint : (∑ u, ∑ v, negMulLog (g u v)) / 2 + (∑ u, negMulLog (marg f u)) / 2 ≤
      ∑ u, ∑ v, negMulLog (pad g f u v) := by
    have : ∀ u v, (negMulLog (g u v) + negMulLog (if u = v then marg f u else 0)) / 2 ≤
        negMulLog (pad g f u v) := fun u v => by
      unfold pad
      exact negMulLog_mid_ge (hg.nonneg u v) (by split_ifs <;> simp [marg_nonneg hf u])
    calc (∑ u, ∑ v, negMulLog (g u v)) / 2 + (∑ u, negMulLog (marg f u)) / 2
        = ∑ u, ∑ v, (negMulLog (g u v) + negMulLog (if u = v then marg f u else 0)) / 2 := by
          simp only [← sum_div, sum_add_distrib, apply_ite negMulLog, negMulLog_zero,
            sum_ite_eq, mem_univ, ite_true]
          ring
      _ ≤ _ := sum_le_sum fun u _ => sum_le_sum fun v _ => this u v
  -- The marginal entropy.
  have hmarg : ∑ u, negMulLog (marg (pad g f) u) ≤
      (∑ u, negMulLog (marg g u)) / 2 + (∑ u, negMulLog (marg f u)) / 2 + Real.log 2 := by
    simp only [marg_pad]
    calc ∑ u, negMulLog ((marg g u + marg f u) / 2)
        ≤ ∑ u, ((negMulLog (marg g u) + negMulLog (marg f u)) / 2 +
            (marg g u + marg f u) / 2 * Real.log 2) :=
          sum_le_sum fun u _ => negMulLog_mid_le (marg_nonneg hg u) (marg_nonneg hf u)
      _ = _ := by
          simp only [sum_add_distrib, ← sum_div, ← sum_mul]
          rw [show ∑ u, marg g u = 1 from hg.sum_eq, show ∑ u, marg f u = 1 from hf.sum_eq]
          ring
  rw [div_sub_div_same, le_div_iff₀ hlog2]
  have : (((∑ u, ∑ v, negMulLog (g u v)) - ∑ u, negMulLog (marg g u)) / Real.log 2 / 2 - 1) *
      Real.log 2 = ((∑ u, ∑ v, negMulLog (g u v)) - ∑ u, negMulLog (marg g u)) / 2 -
        Real.log 2 := by field_simp
  rw [this]
  linarith

end Cslib.Probability.MarkovChain.Padded
