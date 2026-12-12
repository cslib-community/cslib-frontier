/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Approximation
import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.LowerBound
import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.FirstOrderHierarchy
import Mathlib.Tactic.NormNum

/-!
# Endpoint tests for Rossman (2008) clique lower bound and `FO^v[arb]` hierarchy

Concrete witnesses covering:
* `d = 0` base-case sanity check and genuine `d = 1` `ParamsLayerBudget` witness
  (`Approximation`);
* `cliqueTwoCircuit` positive (planted edge) and negative (empty graph) evaluations (`LowerBound`);
* `HasClique 3` positive (`K₃`) and negative (`⊥`) graph witnesses (`FirstOrderHierarchy`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.LowerBound

open Finset Cslib.BitString.Graph Cslib.Combinatorics.BernoulliSubset Cslib.Circuits
  Cslib.Circuits.Boolean Cslib.Circuits.Boolean.RossmanClique

/-! ### Base-case `d = 0` `ParamsLayerBudget` sanity check (`n = 16, k = 3`) -/

private noncomputable def sampleParams : ApproxParams where
  k := 3; d := 0; s := 1; p := 1 / 16; q := 1 / 4
  γ := 1 / 2; γShrunk := 1 / 2; τ := 1 / 2; L := 1; βStep := 1 / 2; m := 1

private theorem sampleBudget : ParamsLayerBudget 16 0 sampleParams 100 := by
  have h16 : ((16 : ℕ) : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    rw [show ((16 : ℕ) : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hα : cliqueAlpha 3 = 1 := by unfold cliqueAlpha; norm_num
  have h0 : ∀ ℓ < sampleParams.d, False := fun _ h => Nat.not_lt_zero _ h
  exact
    { hk := by decide
      hs := by decide
      hn := by decide
      hp0 := by norm_num [sampleParams]
      hp1 := by norm_num [sampleParams]
      hq0 := by norm_num [sampleParams]
      hq1 := by norm_num [sampleParams]
      hγ0 := by norm_num [sampleParams]
      hγ1 := by norm_num [sampleParams]
      hpγ := by norm_num [sampleParams]
      hγsh0 := by norm_num [sampleParams]
      hτ0 := by norm_num [sampleParams]
      hτ1 := by norm_num [sampleParams]
      hL1 := by norm_num [sampleParams]
      hβ0 := by norm_num [sampleParams]
      hγ_clean := fun ℓ h => (h0 ℓ h).elim
      hγ_sh_sm := fun ℓ h => (h0 ℓ h).elim
      hγ_sh_out := fun ℓ h => (h0 ℓ h).elim
      hp_eq := by dsimp only [sampleParams]; rw [hα, Real.rpow_neg_one]; norm_num
      hq_eq := by dsimp only [sampleParams]; rw [Real.rpow_neg (by norm_num), h16]; norm_num
      hδ_pos := by norm_num
      hsize_beta := by dsimp only [sampleParams]; rw [h16]; norm_num
      hk_small := by unfold sizeThresh; dsimp only [sampleParams]; norm_num
      hsize_tail := by unfold sizeThresh; dsimp only [sampleParams]; norm_num
      hbatch_params := fun ℓ h => (h0 ℓ h).elim
      hshrink_err := fun ℓ h => (h0 ℓ h).elim
      hraw_eval_err := fun ℓ h => (h0 ℓ h).elim
      hrestr_eval_err := fun ℓ h => (h0 ℓ h).elim
      hraw_small_err := fun ℓ h => (h0 ℓ h).elim
      hrestr_small_err := fun ℓ h => (h0 ℓ h).elim }

example :
    StateValid (n := 16) (Program.empty (σ := Unbounded.signature) (inputCount := edgeCount 16))
      sampleParams univ ∅ (baseApproxState Program.empty) :=
  (baseApproxState_valid_agree_small Program.empty sampleBudget.toParamsStepOK ∅ ∅).1

/-! ### Genuine `d = 1` `ParamsLayerBudget` witness (`n = 2 ^ 10^24, k = 3, s = 10`) -/

private theorem pow2_exists (k : ℕ) : ∃ x : ℕ, x = 2 ^ k := ⟨2 ^ k, rfl⟩

private noncomputable def nD1 : ℕ :=
  Classical.choose (pow2_exists 1000000000000000000000000)

private theorem nD1_eq : nD1 = 2 ^ 1000000000000000000000000 :=
  Classical.choose_spec (pow2_exists 1000000000000000000000000)

private theorem nD1_ge_three : 3 ≤ nD1 := by
  have hpow : ∀ k : ℕ, 2 ≤ k → 3 ≤ 2 ^ k := fun k hk =>
    (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hk)
  rw [nD1_eq]
  exact hpow _ (by norm_num)

private theorem two_zpow_le {a b : ℤ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  zpow_le_zpow_right₀ (by norm_num) h

private theorem two_zpow_le_one {a : ℤ} (h : a ≤ 0) : (2 : ℝ) ^ a ≤ 1 :=
  (two_zpow_le h).trans_eq (zpow_zero 2)

private theorem two_zpow_add (a b : ℤ) : (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ (a + b) :=
  (zpow_add₀ (by norm_num) a b).symm

private theorem two_zpow_pow (a : ℤ) (k : ℕ) : ((2 : ℝ) ^ a) ^ k = (2 : ℝ) ^ (a * (k : ℤ)) := by
  rw [← zpow_natCast, ← zpow_mul]

private theorem one_add_two_zpow_le {e : ℤ} (he : 0 ≤ e) : 1 + (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (e + 1) := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ e := one_le_zpow₀ (by norm_num) (by exact_mod_cast he)
  calc 1 + (2 : ℝ) ^ e ≤ (2 : ℝ) ^ e + (2 : ℝ) ^ e := by linarith
    _ = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ e := by ring
    _ = (2 : ℝ) ^ (e + 1) := by rw [two_zpow_add]; ring_nf

private theorem two_zpow_sum3_le {a b c d : ℤ} (ha : a + 2 ≤ d) (hb : b + 2 ≤ d) (hc : c + 2 ≤ d) :
    (2 : ℝ) ^ a + (2 : ℝ) ^ b + (2 : ℝ) ^ c ≤ (2 : ℝ) ^ d := by
  have hsub : 4 * (2 : ℝ) ^ (d - 2) = (2 : ℝ) ^ d := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, two_zpow_add]; ring_nf
  have h1 := two_zpow_le (by omega : a ≤ d - 2)
  have h2 := two_zpow_le (by omega : b ≤ d - 2)
  have h3 := two_zpow_le (by omega : c ≤ d - 2)
  have hp : 0 ≤ (2 : ℝ) ^ (d - 2) := by positivity
  linarith

private theorem nD1_rpow_eq {r : ℝ} {e : ℤ} (h : (1000000000000000000000000 : ℝ) * r = e) :
    (nD1 : ℝ) ^ r = (2 : ℝ) ^ e := by
  have hn : (nD1 : ℝ) = (2 : ℝ) ^ (1000000000000000000000000 : ℤ) := by
    rw [nD1_eq, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]
    rfl
  rw [hn, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), Int.cast_ofNat, h, Real.rpow_intCast]

private theorem exp_neg_div_le_two_zpow {x d : ℝ} {K : ℕ} (hd0 : 0 < d)
    (hd : d ≤ (2 : ℝ) ^ (18 : ℤ)) (hK : (K : ℝ) * (2 : ℝ) ^ (18 : ℤ) ≤ x) :
    Real.exp (-x / d) ≤ (2 : ℝ) ^ (-(K : ℤ)) := by
  have hge : (K : ℝ) ≤ x / d := (le_div_iff₀ hd0).mpr (le_trans (by gcongr) hK)
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ K ≤ Real.exp (x / d) := calc
    (2 : ℝ) ^ K ≤ (Real.exp 1) ^ K := pow_le_pow_left₀ (by norm_num) h2e K
    _ = Real.exp (K : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
    _ ≤ Real.exp (x / d) := Real.exp_le_exp.mpr hge
  rw [neg_div, Real.exp_neg, zpow_neg, zpow_natCast]
  exact inv_anti₀ (by positivity) hpow

private noncomputable def sampleParamsD1 : ApproxParams where
  k := 3; d := 1; s := 10
  p := (nD1 : ℝ) ^ (-cliqueAlpha 3)
  q := (nD1 : ℝ) ^ (-(1 / 8 : ℝ))
  γ := (2 : ℝ) ^ (-80000000000000000000000 : ℤ)
  γShrunk := (2 : ℝ) ^ (-80000000000000001000000 : ℤ)
  τ := (2 : ℝ) ^ (-500000000000000 : ℤ)
  L := (2 : ℝ) ^ (1000000000000000 : ℤ)
  βStep := 1 / 8; m := 1000000000000

private theorem sampleD1_p_eq :
    sampleParamsD1.p = (2 : ℝ) ^ (-1000000000000000000000000 : ℤ) := by
  have hα : cliqueAlpha 3 = 1 := by unfold cliqueAlpha; norm_num
  exact nD1_rpow_eq (by rw [hα]; norm_num)

private theorem sampleD1_q_eq :
    sampleParamsD1.q = (2 : ℝ) ^ (-125000000000000000000000 : ℤ) :=
  nD1_rpow_eq (by norm_num)

private theorem sampleStepOKD1 : ParamsStepOK nD1 sampleParamsD1 := by
  have hL1 : 1 ≤ sampleParamsD1.L := one_le_zpow₀ (by norm_num) (by norm_num)
  refine
    { hk := le_rfl
      hs := by decide
      hn := nD1_ge_three
      hp0 := by rw [sampleD1_p_eq]; positivity
      hp1 := by rw [sampleD1_p_eq]; exact two_zpow_le_one (by norm_num)
      hq0 := by rw [sampleD1_q_eq]; positivity
      hq1 := by rw [sampleD1_q_eq]; exact two_zpow_le_one (by norm_num)
      hγ0 := by dsimp only [sampleParamsD1]; positivity
      hγ1 := two_zpow_le_one (by norm_num)
      hpγ := by rw [sampleD1_p_eq]; exact two_zpow_le (by norm_num)
      hγsh0 := by dsimp only [sampleParamsD1]; positivity
      hτ0 := by dsimp only [sampleParamsD1]; positivity
      hτ1 := two_zpow_le_one (by norm_num)
      hL1 := hL1
      hβ0 := by norm_num [sampleParamsD1]
      hγ_clean := fun ℓ h => ?_
      hγ_sh_sm := fun ℓ h => ?_
      hγ_sh_out := fun ℓ h => ?_ }
  · obtain rfl : ℓ = 0 := Nat.lt_one_iff.mp h
    dsimp only [sampleParamsD1]
    rw [show widthAt 10 0 = 1 from rfl, inv_pow, two_zpow_pow, ← zpow_neg, neg_mul,
      neg_neg, ← zpow_natCast (2 : ℝ), two_zpow_add, two_zpow_add]
    exact two_zpow_le_one (by norm_num)
  · obtain rfl : ℓ = 0 := Nat.lt_one_iff.mp h
    dsimp only [sampleParamsD1]
    rw [show rRaw 10 (widthAt 10 0) = 130 by decide, ← zpow_natCast (2 : ℝ), two_zpow_pow,
      two_zpow_add]
    exact two_zpow_le_one (by norm_num)
  · obtain rfl : ℓ = 0 := Nat.lt_one_iff.mp h
    dsimp only [sampleParamsD1]
    rw [show rRaw 10 (widthAt 10 0) = 130 by decide, ← zpow_natCast (2 : ℝ),
      ← zpow_natCast (2 : ℝ), two_zpow_pow, two_zpow_pow, two_zpow_add, two_zpow_add]
    exact two_zpow_le (by norm_num)

private theorem sampleBudgetD1 : ParamsLayerBudget nD1 1 sampleParamsD1 1 := by
  have hp := sampleD1_p_eq
  have hq := sampleD1_q_eq
  have hn2 : (nD1 : ℝ) ^ 2 + 1 ≤ (2 : ℝ) ^ (2000000000000000000000001 : ℤ) := by
    rw [← Real.rpow_two, nD1_rpow_eq (e := 2000000000000000000000000) (by norm_num), add_comm]
    exact (one_add_two_zpow_le (by norm_num)).trans (two_zpow_le (by norm_num))
  have hM : cleanSpreadBound 11 (sampleParamsD1.thresh 0 + 1) ≤
      (2 : ℝ) ^ (1730300000000000000200 : ℤ) := by
    dsimp only [cleanSpreadBound, ApproxParams.thresh, sampleParamsD1]
    rw [show rPosMax 10 1 = 157300 by decide, Nat.sub_zero, two_zpow_pow]
    have ht1 : (2 : ℝ) ^ (1000000000000000 * (157300 : ℤ)) + 1 ≤
        (2 : ℝ) ^ (157300000000000000001 : ℤ) := by
      rw [add_comm]
      calc 1 + (2 : ℝ) ^ (1000000000000000 * (157300 : ℤ))
          ≤ 1 + (2 : ℝ) ^ (157300000000000000000 : ℤ) :=
            add_le_add le_rfl (two_zpow_le (by norm_num))
        _ ≤ (2 : ℝ) ^ (157300000000000000001 : ℤ) :=
            (one_add_two_zpow_le (by norm_num)).trans (two_zpow_le (by norm_num))
    rw [show (11 + 3 : ℕ) = 14 by decide, ← zpow_natCast (2 : ℝ), show ((14 : ℕ) : ℤ) = 14 from rfl]
    calc (11 : ℝ) * ((2 : ℝ) ^ (14 : ℤ) * ((2 : ℝ) ^ (1000000000000000 * (157300 : ℤ)) + 1)) ^ 11
        ≤ (2 : ℝ) ^ (4 : ℤ) * ((2 : ℝ) ^ (14 : ℤ) *
            (2 : ℝ) ^ (157300000000000000001 : ℤ)) ^ 11 := by
          gcongr
          norm_num
      _ ≤ (2 : ℝ) ^ (1730300000000000000200 : ℤ) := by
          rw [two_zpow_add, two_zpow_pow, two_zpow_add]; exact two_zpow_le (by norm_num)
  have hD0W : 1 + sampleParamsD1.γ * ((2 : ℝ) ^ (2 * 10 * 1 + 1)) ^ 10 ≤ (2 : ℝ) ^ (1 : ℤ) := by
    dsimp only [sampleParamsD1]
    have hle1 : (2 : ℝ) ^ (-80000000000000000000000 : ℤ) * ((2 : ℝ) ^ (21 : ℤ)) ^ 10 ≤ 1 := by
      rw [two_zpow_pow, two_zpow_add]; exact two_zpow_le_one (by norm_num)
    calc 1 + (2 : ℝ) ^ (-80000000000000000000000 : ℤ) * ((2 : ℝ) ^ (2 * 10 * 1 + 1)) ^ 10
        ≤ 1 + 1 := add_le_add le_rfl (by simpa using hle1)
      _ = (2 : ℝ) ^ (1 : ℤ) := by norm_num
  refine
    { toParamsStepOK := sampleStepOKD1
      hp_eq := rfl
      hq_eq := rfl
      hδ_pos := by norm_num
      hsize_beta := ?_
      hk_small := ?_
      hsize_tail := ?_
      hbatch_params := fun ℓ h => ?_
      hshrink_err := fun ℓ h => ?_
      hraw_eval_err := fun ℓ h => ?_
      hrestr_eval_err := fun ℓ h => ?_
      hraw_small_err := fun ℓ h => ?_
      hrestr_small_err := fun ℓ h => ?_ }
  · rw [show sampleParamsD1.βStep = (1 / 8 : ℝ) from rfl,
      nD1_rpow_eq (e := 125000000000000000000000) (by norm_num)]
    dsimp only [sampleParamsD1]
    exact (by norm_num : (2 : ℝ) * 4 ^ 1 ≤ (2 : ℝ) ^ (3 : ℤ)).trans (two_zpow_le (by norm_num))
  · dsimp only [sampleParamsD1, sizeThresh]
    rw [nD1_rpow_eq (e := 875000000000000000000000) (by norm_num),
      show (1 / 4 : ℝ) ^ 1 = (2 : ℝ) ^ (-2 : ℤ) by norm_num, two_zpow_add]
    exact (by norm_num : 4 * (3 : ℝ) ≤ (2 : ℝ) ^ (4 : ℤ)).trans (two_zpow_le (by norm_num))
  · dsimp only [sizeThresh]
    rw [hq, nD1_rpow_eq (e := 875000000000000000000000) (by dsimp [sampleParamsD1]; norm_num),
      show (1 / 4 : ℝ) ^ sampleParamsD1.d = (2 : ℝ) ^ (-2 : ℤ) by dsimp [sampleParamsD1]; norm_num,
      two_zpow_add, two_zpow_add, div_le_iff₀ (by positivity)]
    exact (by norm_num : (8 : ℝ) ≤ 1 / 12 * (2 : ℝ) ^ (8 : ℤ)).trans
      (mul_le_mul_of_nonneg_left (two_zpow_le (by norm_num)) (by norm_num))
  · obtain rfl : ℓ = 0 := Nat.lt_one_iff.mp h
    dsimp only [sampleParamsD1]
    rw [show widthAt 10 0 = 1 from rfl, show rRaw 10 1 = 130 by decide]
    refine ⟨?_, ?_⟩
    · refine (by norm_num : _ ≤ (2 : ℝ) ^ (4 : ℤ)).trans ?_
      rw [two_zpow_add]
      exact two_zpow_le (by norm_num)
    rw [← zpow_natCast (2 : ℝ), inv_pow, two_zpow_pow, ← zpow_neg, neg_mul, neg_neg,
      two_zpow_add, two_zpow_add]
    exact two_zpow_le (by norm_num)
  · obtain rfl : ℓ = 0 := Nat.lt_one_iff.mp h
    rw [show sampleParamsD1.γ = (2 : ℝ) ^ (-80000000000000000000000 : ℤ) from rfl] at hD0W
    rw [show sampleParamsD1.d = 1 from rfl, show sampleParamsD1.s = 10 from rfl,
      show sampleParamsD1.k = 3 from rfl, show sampleParamsD1.m = 1000000000000 from rfl,
      show sampleParamsD1.γ = (2 : ℝ) ^ (-80000000000000000000000 : ℤ) from rfl,
      show sampleParamsD1.γShrunk = (2 : ℝ) ^ (-80000000000000001000000 : ℤ) from rfl,
      Nat.cast_one, show widthAt 10 0 = 1 from rfl]
    dsimp only
    rw [show rRaw 10 1 = 130 by decide]
    set M := cleanSpreadBound ((10 + 1) * 1) (ApproxParams.thresh sampleParamsD1 0 + 1)
    set D0W := 1 + (2 : ℝ) ^ (-80000000000000000000000 : ℤ) * ((2 : ℝ) ^ (2 * 10 * 1 + 1)) ^ 10
    have hM0 : 0 ≤ M :=
      cleanSpreadBound_nonneg _ (by dsimp only [ApproxParams.thresh, sampleParamsD1]; positivity)
    have hD0W0 : 0 ≤ D0W := by dsimp only [D0W]; positivity
    have hM01 : 0 ≤ 1 + M := add_nonneg zero_le_one hM0
    have hM1 : 1 + M ≤ (2 : ℝ) ^ (1730300000000000000201 : ℤ) :=
      (add_le_add le_rfl hM).trans
        ((one_add_two_zpow_le (by norm_num)).trans (two_zpow_le (by norm_num)))
    set Mb := max (max ((2 : ℝ) ^ (-80000000000000000000000 : ℤ))
        (((2 : ℝ) ^ (2 * (2 * 130) + 2) * (1 + M)) ^ 10 * ((2 : ℝ) ^ (130 : ℕ) * D0W)))
        (max ((2 : ℝ) ^ (-80000000000000000000000 : ℤ)) M)
    have hMb0 : 0 ≤ Mb := le_max_of_le_right (le_max_of_le_right hM0)
    have hMb01 : 0 ≤ 1 + Mb := add_nonneg zero_le_one hMb0
    have hMb : Mb ≤ (2 : ℝ) ^ (17303000000000000007500 : ℤ) := by
      refine max_le (max_le (two_zpow_le (by norm_num)) ?_)
        (max_le (two_zpow_le (by norm_num)) (hM.trans (two_zpow_le (by norm_num))))
      calc ((2 : ℝ) ^ (522 : ℤ) * (1 + M)) ^ 10 * ((2 : ℝ) ^ (130 : ℤ) * D0W)
          ≤ ((2 : ℝ) ^ (522 : ℤ) * (2 : ℝ) ^ (1730300000000000000201 : ℤ)) ^ 10 *
              ((2 : ℝ) ^ (130 : ℤ) * (2 : ℝ) ^ (1 : ℤ)) :=
            mul_le_mul
              (pow_le_pow_left₀ (mul_nonneg (by positivity) hM01)
                (mul_le_mul_of_nonneg_left hM1 (by positivity)) 10)
              (mul_le_mul_of_nonneg_left hD0W (by positivity))
              (mul_nonneg (by positivity) hD0W0) (by positivity)
        _ ≤ (2 : ℝ) ^ (17303000000000000007500 : ℤ) := by
            rw [two_zpow_add, two_zpow_pow, two_zpow_add, two_zpow_add]
            exact two_zpow_le (by norm_num)
    have hMb1 : 1 + Mb ≤ (2 : ℝ) ^ (17303000000000000007501 : ℤ) :=
      (add_le_add le_rfl hMb).trans
        ((one_add_two_zpow_le (by norm_num)).trans (two_zpow_le (by norm_num)))
    have hshC : (shrinkConst 1000000000000 130 : ℝ) ≤ (2 : ℝ) ^ (130000000000230 : ℤ) := by
      dsimp only [shrinkConst]
      have hch : (1 + ((2 * (1000000000000 + 1) * 130).choose 2 : ℝ)) ≤ (2 : ℝ) ^ (98 : ℤ) := by
        rw [Nat.choose_two_right]; norm_num
      calc (2 : ℝ) ^ (1000000000000 * 130 + 130) * _
          ≤ (2 : ℝ) ^ ((1000000000000 * 130 + 130 : ℕ) : ℤ) * (2 : ℝ) ^ (98 : ℤ) := by
            rw [← zpow_natCast]; exact mul_le_mul_of_nonneg_left hch (by positivity)
        _ ≤ (2 : ℝ) ^ (130000000000230 : ℤ) := by rw [two_zpow_add]; exact two_zpow_le (by norm_num)
    have hshC0 : 0 ≤ (shrinkConst 1000000000000 130 : ℝ) := by
      dsimp only [shrinkConst]; positivity
    have hq_Mb : (sampleParamsD1.q * Mb + sampleParamsD1.p * (1 + Mb)) /
        (2 : ℝ) ^ (-80000000000000001000000 : ℤ) ≤
        (2 : ℝ) ^ (-27696999000000000000000 : ℤ) := by
      rw [div_eq_mul_inv, ← zpow_neg]
      calc (sampleParamsD1.q * Mb + sampleParamsD1.p * (1 + Mb)) *
            (2 : ℝ) ^ (80000000000000001000000 : ℤ)
          ≤ ((2 : ℝ) ^ (-125000000000000000000000 : ℤ) * (2 : ℝ) ^ (17303000000000000007500 : ℤ) +
              (2 : ℝ) ^ (-1000000000000000000000000 : ℤ) *
                (2 : ℝ) ^ (17303000000000000007501 : ℤ)) *
              (2 : ℝ) ^ (80000000000000001000000 : ℤ) := by
            gcongr
            · exact hq.le
            · exact hp.le
        _ ≤ ((2 : ℝ) ^ (-107696999999999999992500 : ℤ) +
              (2 : ℝ) ^ (-107696999999999999992500 : ℤ)) *
              (2 : ℝ) ^ (80000000000000001000000 : ℤ) := by
            rw [two_zpow_add, two_zpow_add]
            exact mul_le_mul_of_nonneg_right
              (add_le_add (two_zpow_le (by norm_num)) (two_zpow_le (by norm_num))) (by positivity)
        _ = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-107696999999999999992500 : ℤ) *
              (2 : ℝ) ^ (80000000000000001000000 : ℤ) := by ring
        _ ≤ (2 : ℝ) ^ (-27696999000000000000000 : ℤ) := by
            rw [two_zpow_add, two_zpow_add]; exact two_zpow_le (by norm_num)
    have hpow_sh : (shrinkConst 1000000000000 130 *
        (sampleParamsD1.q * Mb + sampleParamsD1.p * (1 + Mb)) /
        (2 : ℝ) ^ (-80000000000000001000000 : ℤ)) ^ 1000000000000 ≤
        (2 : ℝ) ^ (-27696990000000000000000000000000000 : ℤ) := by
      rw [mul_div_assoc]
      have harg0 : 0 ≤ (sampleParamsD1.q * Mb + sampleParamsD1.p * (1 + Mb)) /
          (2 : ℝ) ^ (-80000000000000001000000 : ℤ) := by
        rw [hp, hq]; positivity
      calc ((shrinkConst 1000000000000 130 : ℝ) *
            ((sampleParamsD1.q * Mb + sampleParamsD1.p * (1 + Mb)) /
              (2 : ℝ) ^ (-80000000000000001000000 : ℤ))) ^ 1000000000000
          ≤ ((2 : ℝ) ^ (130000000000230 : ℤ) *
              (2 : ℝ) ^ (-27696999000000000000000 : ℤ)) ^ 1000000000000 :=
            pow_le_pow_left₀ (mul_nonneg hshC0 harg0) (mul_le_mul hshC hq_Mb harg0 (by positivity))
              1000000000000
        _ ≤ (2 : ℝ) ^ (-27696990000000000000000000000000000 : ℤ) := by
            rw [two_zpow_add, two_zpow_pow]; exact two_zpow_le (by norm_num)
    have hshProb : (1 : ℝ) * (1 + ((nD1 ^ 2 + 1 : ℝ) ^ 130)) * ((nD1 ^ 2 + 1 : ℝ) ^ 130) *
        (shrinkConst 1000000000000 130 * (sampleParamsD1.q * Mb + sampleParamsD1.p * (1 + Mb)) /
          (2 : ℝ) ^ (-80000000000000001000000 : ℤ)) ^ 1000000000000 ≤
        (2 : ℝ) ^ (-27696989479999999999999999999999000 : ℤ) := by
      have hnp : (nD1 ^ 2 + 1 : ℝ) ^ 130 ≤ (2 : ℝ) ^ (260000000000000000000000130 : ℤ) := by
        calc (nD1 ^ 2 + 1 : ℝ) ^ 130 ≤ ((2 : ℝ) ^ (2000000000000000000000001 : ℤ)) ^ 130 := by
              gcongr
          _ ≤ (2 : ℝ) ^ (260000000000000000000000130 : ℤ) := by
              rw [two_zpow_pow]; exact two_zpow_le (by norm_num)
      have h1np : 1 + (nD1 ^ 2 + 1 : ℝ) ^ 130 ≤ (2 : ℝ) ^ (260000000000000000000000131 : ℤ) :=
        (add_le_add le_rfl hnp).trans
          ((one_add_two_zpow_le (by norm_num)).trans (two_zpow_le (by norm_num)))
      calc _ ≤ (2 : ℝ) ^ (260000000000000000000000131 : ℤ) *
              (2 : ℝ) ^ (260000000000000000000000130 : ℤ) *
              (2 : ℝ) ^ (-27696990000000000000000000000000000 : ℤ) := by
            rw [one_mul]; gcongr
        _ ≤ (2 : ℝ) ^ (-27696989479999999999999999999999000 : ℤ) := by
            rw [two_zpow_add, two_zpow_add]; exact two_zpow_le (by norm_num)
    refine ⟨?_, ?_⟩
    · refine hshProb.trans ((two_zpow_le (by norm_num : _ ≤ (-4 : ℤ))).trans ?_)
      norm_num
    have hch1 : (1 : ℝ) ≤ (nD1.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos nD1_ge_three
    have hpow3 : (nD1 : ℝ) ^ 3 = (2 : ℝ) ^ (3000000000000000000000000 : ℤ) := by
      rw [← Real.rpow_natCast, Nat.cast_ofNat,
        nD1_rpow_eq (e := 3000000000000000000000000) (by norm_num)]
    calc (nD1 : ℝ) ^ 3 * _ ≤ (2 : ℝ) ^ (3000000000000000000000000 : ℤ) *
            (2 : ℝ) ^ (-27696989479999999999999999999999000 : ℤ) := by
          rw [hpow3]; exact mul_le_mul_of_nonneg_left hshProb (by positivity)
      _ ≤ (1 / 12 : ℝ) * (((sampleParamsD1.q ^ 3) ^ 1) * 1) := by
          rw [two_zpow_add, hq, two_zpow_pow, pow_one, mul_one, one_div, inv_mul_eq_div,
            le_div_iff₀' (by norm_num : (0 : ℝ) < 12)]
          exact (mul_le_mul_of_nonneg_right (by norm_num : (12 : ℝ) ≤ (2 : ℝ) ^ (4 : ℤ))
            (by positivity)).trans (by rw [two_zpow_add]; exact two_zpow_le (by norm_num))
      _ ≤ (1 / 12 : ℝ) * (((sampleParamsD1.q ^ 3) ^ 1) * (nD1.choose 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hch1 (by rw [hq]; positivity))
            (by norm_num)
  · obtain rfl : ℓ = 0 := Nat.lt_one_iff.mp h
    rw [show sampleParamsD1.γ = (2 : ℝ) ^ (-80000000000000000000000 : ℤ) from rfl] at hD0W
    rw [show sampleParamsD1.d = 1 from rfl, show sampleParamsD1.s = 10 from rfl,
      show sampleParamsD1.k = 3 from rfl, show sampleParamsD1.m = 1000000000000 from rfl,
      show sampleParamsD1.γ = (2 : ℝ) ^ (-80000000000000000000000 : ℤ) from rfl,
      show sampleParamsD1.τ = (2 : ℝ) ^ (-500000000000000 : ℤ) from rfl,
      show sampleParamsD1.L = (2 : ℝ) ^ (1000000000000000 : ℤ) from rfl,
      show sampleParamsD1.βStep = (1 / 8 : ℝ) from rfl,
      Nat.cast_one, show widthAt 10 0 = 1 from rfl]
    dsimp only
    rw [show rRaw 10 1 = 130 by decide]
    set M := cleanSpreadBound ((10 + 1) * 1) (ApproxParams.thresh sampleParamsD1 0 + 1)
    set D0W := 1 + (2 : ℝ) ^ (-80000000000000000000000 : ℤ) * ((2 : ℝ) ^ (2 * 10 * 1 + 1)) ^ 10
    set W := (1 + M) * (2 : ℝ) ^ (10 * 1 + 10 * ((10 + 1) * 1 + 1) + (10 + 1) * 1) *
        (2 : ℝ) ^ (-80000000000000000000000 : ℤ) *
        ((2 : ℝ) ^ (-500000000000000 : ℤ))⁻¹ ^ ((10 + 1) * 1)
    set trW := (2 : ℝ) ^ (-80000000000000000000000 : ℤ) *
          ((2 : ℝ) ^ ((10 + 1) * 1) * (2 : ℝ) ^ (-80000000000000000000000 : ℤ)) ^ 10 +
        ((2 : ℝ) ^ (10 * 1) * (2 : ℝ) ^ (-80000000000000000000000 : ℤ)) ^ 10 +
        D0W * W ^ 10
    set bCnt := ((nD1 ^ 2 + 1 : ℝ) ^ 130) * ((nD1 ^ 2 + 1 : ℝ) ^ ((10 + 1) * 1))
    set bErr := 2 * Real.exp (-(2 : ℝ) ^ (1000000000000000 : ℤ) /
          (8 * (((10 + 1) * 1 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ ((10 + 1) * 1)))) +
        ((2 : ℝ) ^ (2 * (1000000000000 * ((10 + 1) * 1 + 1) + Nat.choose 3 2) + 4) *
          (2 : ℝ) ^ (-500000000000000 : ℤ)) ^ 1000000000000 +
        ((nD1 ^ 2 + 1 : ℝ) ^ 1) * Real.exp (-((2 : ℝ) ^ (-500000000000000 : ℤ) *
          (2 : ℝ) ^ (1000000000000000 : ℤ)) /
          (8 * (((10 + 1) * 1 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ ((10 + 1) * 1))))
    have hM0 : 0 ≤ M :=
      cleanSpreadBound_nonneg _ (by dsimp only [ApproxParams.thresh, sampleParamsD1]; positivity)
    have hD0W0 : 0 ≤ D0W := by dsimp only [D0W]; positivity
    have hM01 : 0 ≤ 1 + M := add_nonneg zero_le_one hM0
    have hW0 : 0 ≤ W := by dsimp only [W]; positivity
    have htrW0 : 0 ≤ trW := by dsimp only [trW]; positivity
    have hbCnt0 : 0 ≤ bCnt := by dsimp only [bCnt]; positivity
    have hbErr0 : 0 ≤ bErr := by dsimp only [bErr]; positivity
    have hM1 : 1 + M ≤ (2 : ℝ) ^ (1730300000000000000201 : ℤ) :=
      (add_le_add le_rfl hM).trans
        ((one_add_two_zpow_le (by norm_num)).trans (two_zpow_le (by norm_num)))
    have hW : W ≤ (2 : ℝ) ^ (-78269690000000000000000 : ℤ) := by
      dsimp only [W]
      rw [show (10 * 1 + 10 * ((10 + 1) * 1 + 1) + (10 + 1) * 1 : ℕ) = 141 by decide,
        ← zpow_natCast (2 : ℝ), show ((141 : ℕ) : ℤ) = 141 from rfl,
        inv_pow, show ((10 + 1) * 1 : ℕ) = 11 by decide,
        two_zpow_pow, ← zpow_neg, neg_mul, neg_neg, show ((11 : ℕ) : ℤ) = 11 from rfl]
      calc _ ≤ (2 : ℝ) ^ (1730300000000000000201 : ℤ) * (2 : ℝ) ^ (141 : ℤ) *
              (2 : ℝ) ^ (-80000000000000000000000 : ℤ) *
              (2 : ℝ) ^ (500000000000000 * (11 : ℤ)) := by
            gcongr
        _ ≤ (2 : ℝ) ^ (-78269690000000000000000 : ℤ) := by
            rw [two_zpow_add, two_zpow_add, two_zpow_add]; exact two_zpow_le (by norm_num)
    have htrW : trW ≤ (2 : ℝ) ^ (-782696899999999999999980 : ℤ) := by
      have ht1 : (2 : ℝ) ^ (-80000000000000000000000 : ℤ) *
          ((2 : ℝ) ^ ((10 + 1) * 1) * (2 : ℝ) ^ (-80000000000000000000000 : ℤ)) ^ 10 ≤
          (2 : ℝ) ^ (-782696899999999999999990 : ℤ) := by
        rw [← zpow_natCast (2 : ℝ), two_zpow_add, two_zpow_pow, two_zpow_add]
        exact two_zpow_le (by norm_num)
      have ht2 : ((2 : ℝ) ^ (10 * 1) * (2 : ℝ) ^ (-80000000000000000000000 : ℤ)) ^ 10 ≤
          (2 : ℝ) ^ (-782696899999999999999990 : ℤ) := by
        rw [← zpow_natCast (2 : ℝ), two_zpow_add, two_zpow_pow]; exact two_zpow_le (by norm_num)
      have ht3 : D0W * W ^ 10 ≤ (2 : ℝ) ^ (-782696899999999999999990 : ℤ) := by
        calc D0W * W ^ 10
              ≤ (2 : ℝ) ^ (1 : ℤ) * ((2 : ℝ) ^ (-78269690000000000000000 : ℤ)) ^ 10 := by
              gcongr
          _ ≤ (2 : ℝ) ^ (-782696899999999999999990 : ℤ) := by
              rw [two_zpow_pow, two_zpow_add]; exact two_zpow_le (by norm_num)
      exact (add_le_add (add_le_add ht1 ht2) ht3).trans
        (two_zpow_sum3_le (by norm_num) (by norm_num) (by norm_num))
    have htr_term : (1 : ℝ) * (2 : ℝ) ^ 130 * (2 * (3 : ℝ)) ^ 3 *
        (nD1 : ℝ) ^ ((((1 + 1 : ℕ) : ℝ) * (1 / 8 : ℝ)) * (3 : ℝ)) * trW ≤ 1 / 24 := by
      rw [one_mul, nD1_rpow_eq (e := 750000000000000000000000) (by norm_num)]
      calc _ ≤ (2 : ℝ) ^ (130 : ℤ) * (2 : ℝ) ^ (8 : ℤ) * (2 : ℝ) ^ (750000000000000000000000 : ℤ) *
              (2 : ℝ) ^ (-782696899999999999999980 : ℤ) := by
            gcongr
            · norm_num
            · norm_num
        _ ≤ 1 / 24 := by
            rw [two_zpow_add, two_zpow_add, two_zpow_add]
            exact (two_zpow_le (by norm_num : _ ≤ (-5 : ℤ))).trans (by norm_num)
    have hbCnt : bCnt ≤ (2 : ℝ) ^ (282000000000000000000000200 : ℤ) := by
      dsimp only [bCnt]
      calc _ ≤ ((2 : ℝ) ^ (2000000000000000000000001 : ℤ)) ^ 130 *
              ((2 : ℝ) ^ (2000000000000000000000001 : ℤ)) ^ 11 := by gcongr
        _ ≤ (2 : ℝ) ^ (282000000000000000000000200 : ℤ) := by
            rw [two_zpow_pow, two_zpow_pow, two_zpow_add]; exact two_zpow_le (by norm_num)
    have hden_le : (8 * (((10 + 1) * 1 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ ((10 + 1) * 1))) ≤
        (2 : ℝ) ^ (18 : ℤ) := by norm_num
    have hb1 : 2 * Real.exp (-(2 : ℝ) ^ (1000000000000000 : ℤ) /
          (8 * (((10 + 1) * 1 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ ((10 + 1) * 1)))) ≤
        (2 : ℝ) ^ (-299999999999999999999999999 : ℤ) := by
      have hge1 : (300000000000000000000000000 : ℝ) * (2 : ℝ) ^ (18 : ℤ) ≤
          (2 : ℝ) ^ (1000000000000000 : ℤ) :=
        (mul_le_mul_of_nonneg_right (by norm_num : (300000000000000000000000000 : ℝ) ≤
          (2 : ℝ) ^ (90 : ℤ)) (by positivity)).trans
          (by rw [two_zpow_add]; exact two_zpow_le (by norm_num))
      have he1 := exp_neg_div_le_two_zpow (x := (2 : ℝ) ^ (1000000000000000 : ℤ))
        (K := 300000000000000000000000000) (by positivity) hden_le hge1
      calc 2 * Real.exp _ ≤ 2 * (2 : ℝ) ^ (-300000000000000000000000000 : ℤ) :=
            mul_le_mul_of_nonneg_left he1 (by norm_num)
        _ = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-300000000000000000000000000 : ℤ) := by rw [zpow_one]
        _ ≤ (2 : ℝ) ^ (-299999999999999999999999999 : ℤ) := by
            rw [two_zpow_add]; exact two_zpow_le (by norm_num)
    have hb2 : ((2 : ℝ) ^ (2 * (1000000000000 * ((10 + 1) * 1 + 1) + Nat.choose 3 2) + 4) *
          (2 : ℝ) ^ (-500000000000000 : ℤ)) ^ 1000000000000 ≤
        (2 : ℝ) ^ (-299999999999999999999999999 : ℤ) := by
      rw [show (Nat.choose 3 2 : ℕ) = 3 by decide, ← zpow_natCast (2 : ℝ),
        two_zpow_add, two_zpow_pow]
      exact two_zpow_le (by norm_num)
    have hb3 : ((nD1 ^ 2 + 1 : ℝ) ^ 1) * Real.exp (-((2 : ℝ) ^ (-500000000000000 : ℤ) *
          (2 : ℝ) ^ (1000000000000000 : ℤ)) /
          (8 * (((10 + 1) * 1 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ ((10 + 1) * 1)))) ≤
        (2 : ℝ) ^ (-297999999999999999999999998 : ℤ) := by
      have hge : (300000000000000000000000000 : ℝ) * (2 : ℝ) ^ (18 : ℤ) ≤
          (2 : ℝ) ^ (-500000000000000 : ℤ) * (2 : ℝ) ^ (1000000000000000 : ℤ) :=
        (mul_le_mul_of_nonneg_right (by norm_num : (300000000000000000000000000 : ℝ) ≤
          (2 : ℝ) ^ (90 : ℤ)) (by positivity)).trans
          (by rw [two_zpow_add, two_zpow_add]; exact two_zpow_le (by norm_num))
      have he2 := exp_neg_div_le_two_zpow
        (x := (2 : ℝ) ^ (-500000000000000 : ℤ) * (2 : ℝ) ^ (1000000000000000 : ℤ))
        (K := 300000000000000000000000000) (by positivity) hden_le hge
      rw [pow_one]
      calc (nD1 ^ 2 + 1 : ℝ) * Real.exp _ ≤
            (2 : ℝ) ^ (2000000000000000000000001 : ℤ) *
              (2 : ℝ) ^ (-300000000000000000000000000 : ℤ) :=
            mul_le_mul (by simpa using hn2) he2 (by positivity) (by positivity)
        _ ≤ (2 : ℝ) ^ (-297999999999999999999999998 : ℤ) := by
            rw [two_zpow_add]; exact two_zpow_le (by norm_num)
    have hb_term : (1 : ℝ) * bCnt * bErr ≤ 1 / 24 := by
      have hbErr : bErr ≤ (2 : ℝ) ^ (-297999999999999999999999996 : ℤ) :=
        (add_le_add (add_le_add hb1 hb2) hb3).trans
          (two_zpow_sum3_le (by norm_num) (by norm_num) (by norm_num))
      calc (1 : ℝ) * bCnt * bErr ≤
            (2 : ℝ) ^ (282000000000000000000000200 : ℤ) *
              (2 : ℝ) ^ (-297999999999999999999999996 : ℤ) := by rw [one_mul]; gcongr
        _ ≤ 1 / 24 := by
            rw [two_zpow_add]
            exact (two_zpow_le (by norm_num : _ ≤ (-5 : ℤ))).trans (by norm_num)
    exact (add_le_add htr_term hb_term).trans (by norm_num)
  · obtain rfl : ℓ = 0 := Nat.lt_one_iff.mp h
    rw [show sampleParamsD1.d = 1 from rfl, show sampleParamsD1.s = 10 from rfl,
      show sampleParamsD1.k = 3 from rfl, show sampleParamsD1.βStep = (1 / 8 : ℝ) from rfl,
      show sampleParamsD1.γShrunk = (2 : ℝ) ^ (-80000000000000001000000 : ℤ) from rfl,
      Nat.cast_one, show widthAt 10 0 = 1 from rfl]
    dsimp only
    rw [show rRaw 10 1 = 130 by decide, show widthAt 10 1 = 14300 by decide,
      show (10 * 130 : ℕ) = 1300 by decide, show (2 * 10 * 130 + 1 : ℕ) = 2601 by decide]
    set γ₁ := (2 : ℝ) ^ (-80000000000000001000000 : ℤ) * ((2 : ℝ) ^ (2601 : ℕ)) ^ 10
    have hγ1 : γ₁ ≤ (2 : ℝ) ^ (-79999999999999990000000 : ℤ) := by
      dsimp only [γ₁]
      rw [← zpow_natCast (2 : ℝ), two_zpow_pow, two_zpow_add]; exact two_zpow_le (by norm_num)
    set trW := (2 : ℝ) ^ (-80000000000000001000000 : ℤ) *
          ((2 : ℝ) ^ (1300 : ℕ) * (2 : ℝ) ^ (-80000000000000001000000 : ℤ)) ^ 10 +
        ((2 : ℝ) ^ (1300 : ℕ) * (2 : ℝ) ^ (-80000000000000001000000 : ℤ)) ^ 10 +
        γ₁ * ((2 : ℝ) ^ (14300 : ℕ) * γ₁) ^ 10
    have htrW : trW ≤ (2 : ℝ) ^ (-799999999999999799999998 : ℤ) := by
      have ha : (2 : ℝ) ^ (-80000000000000001000000 : ℤ) *
          ((2 : ℝ) ^ (1300 : ℕ) * (2 : ℝ) ^ (-80000000000000001000000 : ℤ)) ^ 10 ≤
          (2 : ℝ) ^ (-799999999999999800000000 : ℤ) := by
        rw [← zpow_natCast (2 : ℝ), two_zpow_add, two_zpow_pow, two_zpow_add]
        exact two_zpow_le (by norm_num)
      have hb : ((2 : ℝ) ^ (1300 : ℕ) * (2 : ℝ) ^ (-80000000000000001000000 : ℤ)) ^ 10 ≤
          (2 : ℝ) ^ (-799999999999999800000000 : ℤ) := by
        rw [← zpow_natCast (2 : ℝ), two_zpow_add, two_zpow_pow]; exact two_zpow_le (by norm_num)
      have hc : γ₁ * ((2 : ℝ) ^ (14300 : ℕ) * γ₁) ^ 10 ≤
          (2 : ℝ) ^ (-799999999999999800000000 : ℤ) := by
        have hγ10 : 0 ≤ γ₁ := by dsimp only [γ₁]; positivity
        have h143g : 0 ≤ (2 : ℝ) ^ (14300 : ℕ) * γ₁ := by positivity
        calc γ₁ * ((2 : ℝ) ^ (14300 : ℕ) * γ₁) ^ 10 ≤ (2 : ℝ) ^ (-79999999999999990000000 : ℤ) *
                ((2 : ℝ) ^ (14300 : ℤ) * (2 : ℝ) ^ (-79999999999999990000000 : ℤ)) ^ 10 := by
              refine mul_le_mul hγ1 (pow_le_pow_left₀ h143g ?_ 10) (by positivity) (by positivity)
              rw [← zpow_natCast (2 : ℝ), show ((14300 : ℕ) : ℤ) = 14300 from rfl]
              exact mul_le_mul_of_nonneg_left hγ1 (by positivity)
          _ ≤ (2 : ℝ) ^ (-799999999999999800000000 : ℤ) := by
              rw [two_zpow_add, two_zpow_pow, two_zpow_add]; exact two_zpow_le (by norm_num)
      exact (add_le_add (add_le_add ha hb) hc).trans
        (two_zpow_sum3_le (by norm_num) (by norm_num) (by norm_num))
    rw [one_mul, nD1_rpow_eq (e := 750000000000000000000000) (by norm_num)]
    have hlead : (2 : ℝ) ^ (14300 : ℕ) * (2 * (3 : ℝ)) ^ 3 ≤
        (2 : ℝ) ^ (14300 : ℤ) * (2 : ℝ) ^ (8 : ℤ) := by
      rw [← zpow_natCast (2 : ℝ), show ((14300 : ℕ) : ℤ) = 14300 from rfl]
      exact mul_le_mul le_rfl (by norm_num) (by positivity) (by positivity)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hlead (by positivity)) htrW
      (by dsimp only [trW, γ₁]; positivity) (by positivity)).trans (by
        rw [two_zpow_add, two_zpow_add, two_zpow_add]
        exact (two_zpow_le (by norm_num : _ ≤ (-4 : ℤ))).trans (by norm_num))
  · obtain rfl : ℓ = 0 := Nat.lt_one_iff.mp h
    dsimp only [sampleParamsD1] at hM hD0W ⊢
    rw [show widthAt 10 0 = 1 from rfl, show rRaw 10 1 = 130 by decide]
    set M := cleanSpreadBound ((10 + 1) * 1) (ApproxParams.thresh sampleParamsD1 0 + 1)
    set D0W := 1 + (2 : ℝ) ^ (-80000000000000000000000 : ℤ) * ((2 : ℝ) ^ (2 * 10 * 1 + 1)) ^ 10
    have hM0 : 0 ≤ M :=
      cleanSpreadBound_nonneg _ (by dsimp only [ApproxParams.thresh, sampleParamsD1]; positivity)
    have hD0W0 : 0 ≤ D0W := by dsimp only [D0W]; positivity
    have hM01 : 0 ≤ 1 + M := add_nonneg zero_le_one hM0
    have hM1 : 1 + M ≤ (2 : ℝ) ^ (1730300000000000000201 : ℤ) :=
      (add_le_add le_rfl hM).trans
        ((one_add_two_zpow_le (by norm_num)).trans (two_zpow_le (by norm_num)))
    have hW1 : 1 + (1 + M) * (2 : ℝ) ^ (10 * 1 + 10 * ((10 + 1) * 1 + 1) + (10 + 1) * 1) *
        (2 : ℝ) ^ (-80000000000000000000000 : ℤ) *
        ((2 : ℝ) ^ (-500000000000000 : ℤ))⁻¹ ^ ((10 + 1) * 1) ≤ (2 : ℝ) ^ (1 : ℤ) := by
      have hWle : (1 + M) * (2 : ℝ) ^ (141 : ℤ) * (2 : ℝ) ^ (-80000000000000000000000 : ℤ) *
          (2 : ℝ) ^ (5500000000000000 : ℤ) ≤ 1 := by
        calc _ ≤ (2 : ℝ) ^ (1730300000000000000201 : ℤ) * (2 : ℝ) ^ (141 : ℤ) *
                (2 : ℝ) ^ (-80000000000000000000000 : ℤ) *
                (2 : ℝ) ^ (5500000000000000 : ℤ) := by gcongr
          _ ≤ 1 := by
              rw [two_zpow_add, two_zpow_add, two_zpow_add]; exact two_zpow_le_one (by norm_num)
      rw [show (10 * 1 + 10 * ((10 + 1) * 1 + 1) + (10 + 1) * 1 : ℕ) = 141 by decide,
        ← zpow_natCast (2 : ℝ), show ((141 : ℕ) : ℤ) = 141 from rfl,
        inv_pow, show ((10 + 1) * 1 : ℕ) = 11 by decide,
        two_zpow_pow, ← zpow_neg, show ((11 : ℕ) : ℤ) = 11 from rfl,
        show -((-500000000000000 : ℤ) * (11 : ℤ)) = 5500000000000000 by norm_num]
      exact (add_le_add le_rfl hWle).trans (by norm_num)
    rw [Nat.cast_one, one_mul, nD1_rpow_eq (e := -250000000000000000000000) (by norm_num)]
    have h12 : (2 : ℝ) ^ (-80000000000000000000000 : ℤ) *
        (1 + (2 : ℝ) ^ ((10 + 1) * 1) * (2 : ℝ) ^ (-80000000000000000000000 : ℤ)) ^ 10 ≤
        (2 : ℝ) ^ (100 : ℤ) := by
      have hi : (2 : ℝ) ^ ((10 + 1) * 1) * (2 : ℝ) ^ (-80000000000000000000000 : ℤ) ≤ 1 := by
        rw [← zpow_natCast (2 : ℝ), two_zpow_add]; exact two_zpow_le_one (by norm_num)
      calc _ ≤ (2 : ℝ) ^ (0 : ℤ) * (2 : ℝ) ^ (10 : ℕ) :=
            mul_le_mul (two_zpow_le (by norm_num))
              (pow_le_pow_left₀ (by positivity) ((add_le_add le_rfl hi).trans (by norm_num)) 10)
              (by positivity) (by positivity)
        _ ≤ (2 : ℝ) ^ (100 : ℤ) := by
            rw [← zpow_natCast, two_zpow_add]; exact two_zpow_le (by norm_num)
    have h22 : (1 + (2 : ℝ) ^ (10 * 1) * (2 : ℝ) ^ (-80000000000000000000000 : ℤ)) ^ 10 ≤
        (2 : ℝ) ^ (100 : ℤ) := by
      have hi : (2 : ℝ) ^ (10 * 1) * (2 : ℝ) ^ (-80000000000000000000000 : ℤ) ≤ 1 := by
        rw [← zpow_natCast (2 : ℝ), two_zpow_add]; exact two_zpow_le_one (by norm_num)
      calc _ ≤ (2 : ℝ) ^ (10 : ℕ) :=
            pow_le_pow_left₀ (by positivity) ((add_le_add le_rfl hi).trans (by norm_num)) 10
        _ ≤ (2 : ℝ) ^ (100 : ℤ) := by rw [← zpow_natCast]; exact two_zpow_le (by norm_num)
    have hndW : (2 : ℝ) ^ (-80000000000000000000000 : ℤ) *
          (1 + (2 : ℝ) ^ ((10 + 1) * 1) * (2 : ℝ) ^ (-80000000000000000000000 : ℤ)) ^ 10 +
        (1 + (2 : ℝ) ^ (10 * 1) * (2 : ℝ) ^ (-80000000000000000000000 : ℤ)) ^ 10 +
        D0W * ((1 + M) *
          (1 + (1 + M) * (2 : ℝ) ^ (10 * 1 + 10 * ((10 + 1) * 1 + 1) + (10 + 1) * 1) *
            (2 : ℝ) ^ (-80000000000000000000000 : ℤ) *
            ((2 : ℝ) ^ (-500000000000000 : ℤ))⁻¹ ^ ((10 + 1) * 1)) ^ 10) ≤
        (2 : ℝ) ^ (1730300000000000000220 : ℤ) := by
      have h32 : D0W * ((1 + M) * (1 + (1 + M) *
          (2 : ℝ) ^ (10 * 1 + 10 * ((10 + 1) * 1 + 1) + (10 + 1) * 1) *
          (2 : ℝ) ^ (-80000000000000000000000 : ℤ) *
          ((2 : ℝ) ^ (-500000000000000 : ℤ))⁻¹ ^ ((10 + 1) * 1)) ^ 10) ≤
          (2 : ℝ) ^ (1730300000000000000212 : ℤ) := by
        have h1W0 : 0 ≤ 1 + (1 + M) *
            (2 : ℝ) ^ (10 * 1 + 10 * ((10 + 1) * 1 + 1) + (10 + 1) * 1) *
            (2 : ℝ) ^ (-80000000000000000000000 : ℤ) *
            ((2 : ℝ) ^ (-500000000000000 : ℤ))⁻¹ ^ ((10 + 1) * 1) := by positivity
        calc _ ≤ (2 : ℝ) ^ (1 : ℤ) * ((2 : ℝ) ^ (1730300000000000000201 : ℤ) *
                ((2 : ℝ) ^ (1 : ℤ)) ^ 10) :=
              mul_le_mul hD0W
                (mul_le_mul hM1 (pow_le_pow_left₀ h1W0 hW1 10) (by positivity) (by positivity))
                (mul_nonneg hM01 (by positivity)) (by positivity)
          _ ≤ (2 : ℝ) ^ (1730300000000000000212 : ℤ) := by
              rw [two_zpow_pow, two_zpow_add, two_zpow_add]; exact two_zpow_le (by norm_num)
      exact (add_le_add
        (add_le_add
          (h12.trans (two_zpow_le (by norm_num : (100 : ℤ) ≤ 1730300000000000000212)))
          (h22.trans (two_zpow_le (by norm_num : (100 : ℤ) ≤ 1730300000000000000212))))
        h32).trans
        (two_zpow_sum3_le (by norm_num) (by norm_num) (by norm_num))
    have hndW0 : 0 ≤ (2 : ℝ) ^ (-80000000000000000000000 : ℤ) *
          (1 + (2 : ℝ) ^ ((10 + 1) * 1) * (2 : ℝ) ^ (-80000000000000000000000 : ℤ)) ^ 10 +
        (1 + (2 : ℝ) ^ (10 * 1) * (2 : ℝ) ^ (-80000000000000000000000 : ℤ)) ^ 10 +
        D0W * ((1 + M) *
          (1 + (1 + M) * (2 : ℝ) ^ (10 * 1 + 10 * ((10 + 1) * 1 + 1) + (10 + 1) * 1) *
            (2 : ℝ) ^ (-80000000000000000000000 : ℤ) *
            ((2 : ℝ) ^ (-500000000000000 : ℤ))⁻¹ ^ ((10 + 1) * 1)) ^ 10) := by positivity
    calc _ ≤ ((2 : ℝ) ^ (130 : ℤ) * (2 : ℝ) ^ (8 : ℤ) * (2 : ℝ) ^ (-250000000000000000000000 : ℤ)) *
            (2 : ℝ) ^ (1730300000000000000220 : ℤ) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul (by rw [← zpow_natCast (2 : ℝ)]; exact le_rfl) (by norm_num)
                (by positivity) (by positivity))
              (by positivity))
            hndW hndW0 (by positivity)
      _ ≤ 1 / 12 := by
          rw [two_zpow_add, two_zpow_add, two_zpow_add]
          exact (two_zpow_le (by norm_num : _ ≤ (-4 : ℤ))).trans (by norm_num)
  · obtain rfl : ℓ = 0 := Nat.lt_one_iff.mp h
    dsimp only [sampleParamsD1]
    rw [show widthAt 10 0 = 1 from rfl, show rRaw 10 1 = 130 by decide,
      show widthAt 10 1 = 14300 by decide,
      show (10 * 130 : ℕ) = 1300 by decide, show (2 * 10 * 130 + 1 : ℕ) = 2601 by decide]
    have hγ1 : (2 : ℝ) ^ (-80000000000000001000000 : ℤ) * ((2 : ℝ) ^ (2601 : ℕ)) ^ 10 ≤
        (2 : ℝ) ^ (-20000 : ℤ) := by
      rw [← zpow_natCast (2 : ℝ), two_zpow_pow, two_zpow_add]; exact two_zpow_le (by norm_num)
    have h1i_b : (2 : ℝ) ^ (1300 : ℕ) * (2 : ℝ) ^ (-80000000000000001000000 : ℤ) ≤ 1 := by
      rw [← zpow_natCast (2 : ℝ), two_zpow_add]; exact two_zpow_le_one (by norm_num)
    have h1i : (2 : ℝ) ^ (14300 : ℕ) *
        ((2 : ℝ) ^ (-80000000000000001000000 : ℤ) * ((2 : ℝ) ^ (2601 : ℕ)) ^ 10) ≤ 1 := by
      have hle : (2 : ℝ) ^ (14300 : ℕ) *
          ((2 : ℝ) ^ (-80000000000000001000000 : ℤ) * ((2 : ℝ) ^ (2601 : ℕ)) ^ 10) ≤
          (2 : ℝ) ^ (14300 : ℤ) * (2 : ℝ) ^ (-20000 : ℤ) := by
        rw [← zpow_natCast (2 : ℝ) 14300]; exact mul_le_mul_of_nonneg_left hγ1 (by positivity)
      exact hle.trans (by rw [two_zpow_add]; exact two_zpow_le_one (by norm_num))
    have ha : (2 : ℝ) ^ (-80000000000000001000000 : ℤ) *
        (1 + (2 : ℝ) ^ (1300 : ℕ) * (2 : ℝ) ^ (-80000000000000001000000 : ℤ)) ^ 10 ≤
        (2 : ℝ) ^ (11 : ℤ) := by
      calc _ ≤ (2 : ℝ) ^ (0 : ℤ) * (2 : ℝ) ^ (10 : ℕ) :=
            mul_le_mul (two_zpow_le (by norm_num))
              (pow_le_pow_left₀ (by positivity) ((add_le_add le_rfl h1i_b).trans (by norm_num)) 10)
              (by positivity) (by positivity)
        _ ≤ (2 : ℝ) ^ (11 : ℤ) := by
            rw [← zpow_natCast, two_zpow_add]; exact two_zpow_le (by norm_num)
    have hb : (1 + (2 : ℝ) ^ (1300 : ℕ) * (2 : ℝ) ^ (-80000000000000001000000 : ℤ)) ^ 10 ≤
        (2 : ℝ) ^ (11 : ℤ) := by
      calc _ ≤ (2 : ℝ) ^ (10 : ℕ) :=
            pow_le_pow_left₀ (by positivity) ((add_le_add le_rfl h1i_b).trans (by norm_num)) 10
        _ ≤ (2 : ℝ) ^ (11 : ℤ) := by rw [← zpow_natCast]; exact two_zpow_le (by norm_num)
    have hc : ((2 : ℝ) ^ (-80000000000000001000000 : ℤ) * ((2 : ℝ) ^ (2601 : ℕ)) ^ 10) *
        (1 + (2 : ℝ) ^ (14300 : ℕ) *
          ((2 : ℝ) ^ (-80000000000000001000000 : ℤ) * ((2 : ℝ) ^ (2601 : ℕ)) ^ 10)) ^ 10 ≤
        (2 : ℝ) ^ (11 : ℤ) := by
      calc _ ≤ (2 : ℝ) ^ (-20000 : ℤ) * (2 : ℝ) ^ (10 : ℕ) :=
            mul_le_mul hγ1
              (pow_le_pow_left₀ (by positivity) ((add_le_add le_rfl h1i).trans (by norm_num)) 10)
              (by positivity) (by positivity)
        _ ≤ (2 : ℝ) ^ (11 : ℤ) := by
            rw [← zpow_natCast, two_zpow_add]; exact two_zpow_le (by norm_num)
    have hndW : (2 : ℝ) ^ (-80000000000000001000000 : ℤ) *
          (1 + (2 : ℝ) ^ (1300 : ℕ) * (2 : ℝ) ^ (-80000000000000001000000 : ℤ)) ^ 10 +
        (1 + (2 : ℝ) ^ (1300 : ℕ) * (2 : ℝ) ^ (-80000000000000001000000 : ℤ)) ^ 10 +
        ((2 : ℝ) ^ (-80000000000000001000000 : ℤ) * ((2 : ℝ) ^ (2601 : ℕ)) ^ 10) *
          (1 + (2 : ℝ) ^ (14300 : ℕ) *
            ((2 : ℝ) ^ (-80000000000000001000000 : ℤ) * ((2 : ℝ) ^ (2601 : ℕ)) ^ 10)) ^ 10 ≤
        (2 : ℝ) ^ (20 : ℤ) :=
      (add_le_add (add_le_add ha hb) hc).trans
        (two_zpow_sum3_le (d := 20) (by norm_num) (by norm_num) (by norm_num))
    rw [Nat.cast_one, one_mul, nD1_rpow_eq (e := -250000000000000000000000) (by norm_num)]
    have hlead : (2 : ℝ) ^ (14300 : ℕ) * (2 * (3 : ℝ)) ^ 3 ≤
        (2 : ℝ) ^ (14300 : ℤ) * (2 : ℝ) ^ (8 : ℤ) := by
      rw [← zpow_natCast (2 : ℝ), show ((14300 : ℕ) : ℤ) = 14300 from rfl]
      exact mul_le_mul le_rfl (by norm_num) (by positivity) (by positivity)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hlead (by positivity)) hndW
      (by positivity) (by positivity)).trans (by
        rw [two_zpow_add, two_zpow_add, two_zpow_add]
        exact (two_zpow_le (by norm_num : _ ≤ (-4 : ℤ))).trans (by norm_num))

example :
    StateValid (n := nD1) (cliqueTwoCircuit nD1).program sampleParamsD1 univ ∅
        (baseApproxState (cliqueTwoCircuit nD1).program) ∧
      (cliqueTwoCircuit nD1).size = 1 ∧
      (cliqueTwoCircuit nD1).depthWith Unbounded.andOrCost = sampleParamsD1.d ∧
      ((2 : ℝ) ^ 141 * sampleParamsD1.γ * sampleParamsD1.τ⁻¹ ^ 11 ≤ sampleParamsD1.τ) := by
  refine ⟨(baseApproxState_valid_agree_small (cliqueTwoCircuit nD1).program
      sampleBudgetD1.toParamsStepOK ∅ ∅).1,
    (clique_two_depth_one_size_one nD1).1,
    (clique_two_depth_one_size_one nD1).2.1, ?_⟩
  have hb := (sampleBudgetD1.hbatch_params 0 (by decide)).2
  dsimp only [sampleParamsD1] at hb ⊢
  rwa [show widthAt 10 0 = 1 from rfl, show rRaw 10 1 = 130 by decide] at hb

/-! ### `cliqueTwoCircuit` and `HasClique` positive and negative witnesses -/

example :
    (cliqueTwoCircuit 3).eval Unbounded.interpretation
      (toBitString (plantClique (∅ : Finset (Edge 3)) ({0, 1} : Finset (Fin 3)))) 0 = true ∧
    (cliqueTwoCircuit 3).eval Unbounded.interpretation
      (toBitString (∅ : Finset (Edge 3))) 0 = false ∧
    HasClique 3 3 (⊤ : SimpleGraph (Fin 3)) ∧
    ¬ HasClique 3 3 (⊥ : SimpleGraph (Fin 3)) := by
  refine ⟨?_, ?_, ⟨Finset.univ, fun _ _ _ _ huv => huv, by simp⟩, ?_⟩
  · have h := congrFun ((clique_two_depth_one_size_one 3).2.2
      (toBitString (plantClique (∅ : Finset (Edge 3)) ({0, 1} : Finset (Fin 3))))) 0
    rw [h, single_apply]
    exact clique_toBitString_plantClique ∅ (by decide : ({0, 1} : Finset (Fin 3)).card = 2)
  · have h := congrFun ((clique_two_depth_one_size_one 3).2.2
      (toBitString (∅ : Finset (Edge 3)))) 0
    rw [h, single_apply, Bool.eq_false_iff]
    intro ht
    obtain ⟨X, hX, hsub⟩ := (clique_toBitString_iff (∅ : Finset (Edge 3))).mp ht
    have hce : (cliqueEdges X).card = 1 := by
      rw [card_cliqueEdges, (mem_powersetCard.mp hX).2]; decide
    have hle := card_le_card hsub
    simp only [card_empty, hce] at hle
    omega
  · rintro ⟨s, hcl, hcard⟩
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
    exact hcl hu hv huv

end CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.LowerBound
