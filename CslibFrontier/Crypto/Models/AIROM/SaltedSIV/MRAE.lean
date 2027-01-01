/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSIV.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSIV.MRAECoupling
import CslibFrontier.Crypto.Models.AIROM.SaltedSIV.Planting
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Deterministic SIV MRAE and DAE Security in `BF-ROM` and `AI-ROM`

This module proves concrete and asymptotic real-or-random misuse-resistant authenticated
encryption (MRAE) distinguishing bounds for salted deterministic SIV in the bit-fixing and
auxiliary-input random oracle models, together with the `qd = 0` nonce-free DAE confidentiality
specializations.

## Main results

* `Cslib.Crypto.AIROM.SaltedSIV.bfrom_saltedSivMrae_le`: concrete `(P, T)`-`BF-ROM` bound
  `P / (|Salt| * |K|) + (qe + qd + 1) * T / |K| + qe * (qe - 1) / (2 * 2 ^ ivLen) + qd / 2 ^ ivLen`
  (valid for all `P, qe, qd, T : Nat`).
* `Cslib.Crypto.AIROM.SaltedSIV.bfrom_saltedSivDae_le`: `qd = 0` DAE confidentiality bound.
* `Cslib.Crypto.AIROM.SaltedSIV.airom_saltedSivMrae_le`,
  `Cslib.Crypto.AIROM.SaltedSIV.airom_saltedSivDae_le`: concrete `(S, T)`-`AI-ROM` bounds
  (valid for all `1 <= P` and `0 <= slack`).
* `Cslib.Crypto.AIROM.SaltedSIV.negligible_airom_saltedSivMrae`,
  `Cslib.Crypto.AIROM.SaltedSIV.negligible_airom_saltedSivDae`: asymptotic `Negligible` security
  under `Filter.Eventually` bounds accepting canonical `Salt n = K n = BitString n`, `ivLen n = n`.
-/

namespace Cslib.Crypto.AIROM.SaltedSIV

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Main `BF-ROM` and `AI-ROM` MRAE / DAE Bounds -/

private theorem mrae_good_key_pointwise_le {Salt K AD State : Type} {ivLen msgLen : ℕ}
    [Fintype AD] [DecidableEq Salt] [DecidableEq K] [DecidableEq AD]
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (a : Salt) (k : K) (qe qd : ℕ)
    (B : Salt × Option (State × SivMraeReply ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivMraeAction AD ivLen msgLen State)) :
    |(∑ f, (uniformOracle _ _ f).toReal *
        Pr[(saltedSivMraeRealLoop a k B qe qd [] [] none).run
          fun x => pure (plantOracle a k H f x)]) -
      Pr[blindIdealLoop H a B qe qd [] [] none]| ≤
      (((qe : ℝ) * ((qe : ℝ) - 1)) / (2 * (2 : ℝ) ^ ivLen) + (qd : ℝ) / (2 : ℝ) ^ ivLen) +
        ∑ f, (uniformOracle _ _ f).toReal * Pr[hitMraeLoop H f a k B qe qd [] [] none] := by
  let f0 (f : ((AD × BitString msgLen) ⊕ BitString ivLen) → SivCiphertext ivLen msgLen) :=
    fun x => (f (.inl x)).1
  let f1 (f : ((AD × BitString msgLen) ⊕ BitString ivLen) → SivCiphertext ivLen msgLen) :=
    fun iv => (f (.inr iv)).2
  let O0 : BitFixingOracle (AD × BitString msgLen) (BitString ivLen) 0 :=
    ⟨∅, le_rfl, fun _ _ => false⟩
  let O1 : BitFixingOracle (BitString ivLen) (BitString msgLen) 0 :=
    ⟨∅, le_rfl, fun _ _ => false⟩
  have h1 : |(∑ f, (uniformOracle _ _ f).toReal *
        Pr[(saltedSivMraeRealLoop a k B qe qd [] [] none).run
          fun x => pure (plantOracle a k H f x)]) -
      ∑ f, (uniformOracle _ _ f).toReal *
        Pr[blindMraeLoop H (f0 f) (f1 f) a true B qe qd [] [] none]| ≤
      ∑ f, (uniformOracle _ _ f).toReal * Pr[hitMraeLoop H f a k B qe qd [] [] none] := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left
      (abs_mraeReal_plant_sub_blind_le H f a k B qe qd [] [] none) ENNReal.toReal_nonneg
  have h2 : |(∑ f, (uniformOracle _ _ f).toReal *
        Pr[blindMraeLoop H (f0 f) (f1 f) a true B qe qd [] [] none]) -
      ∑ f, (uniformOracle _ _ f).toReal *
        Pr[blindMraeLoop H (f0 f) (f1 f) a false B qe qd [] [] none]| ≤
      (qd : ℝ) / (2 : ℝ) ^ ivLen := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun f => (uniformOracle _ _ f).toReal *
      Pr[blindBadDecLoop H (f0 f) (f1 f) a B qe qd [] [] none]) fun f _ => ?_).trans ?_
    · rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left
        (abs_blindMrae_sub_decNone_le H (f0 f) (f1 f) a B qe qd [] [] none) ENNReal.toReal_nonneg
    · dsimp only [f0, f1]
      rw [sum_uniformOracle_sivSplit
        (g := fun g0 g1 => Pr[blindBadDecLoop H g0 g1 a B qe qd [] [] none])]
      simpa only [O0, O1, toPMF_emptyOracle] using
        prob_blindBadDecLoop_le H a B qe qd O0 O1 [] [] none (by simp [O0])
          (by simp [SivCacheInv, O0])
  have h3 : |(∑ f, (uniformOracle _ _ f).toReal *
        Pr[blindMraeLoop H (f0 f) (f1 f) a false B qe qd [] [] none]) -
      Pr[blindIdealLoop H a B qe qd [] [] none]| ≤
      ((qe : ℝ) * ((qe : ℝ) - 1)) / (2 * (2 : ℝ) ^ ivLen) := by
    dsimp only [f0, f1]
    rw [sum_uniformOracle_sivSplit
      (g := fun g0 g1 => Pr[blindMraeLoop H g0 g1 a false B qe qd [] [] none])]
    have hb := abs_decNone_sub_ideal_le H a B qe qd O0 O1 [] [] none (by simp [O0])
    simpa only [O0, O1, toPMF_emptyOracle, Finset.card_empty, Nat.cast_zero, mul_zero,
      zero_add] using hb
  exact (abs_sub_le _ _ _).trans
    ((add_le_add h1 ((abs_sub_le _ _ _).trans (add_le_add h2 h3))).trans_eq (by ring))

private theorem bfrom_mrae_avg_abs_le {Salt K AD State : Type} {ivLen msgLen P qe qd : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype AD] [DecidableEq AD]
    (O : BitFixingOracle (SivDomain Salt K AD ivLen msgLen) (SivCiphertext ivLen msgLen) P)
    (B : Salt × Option (State × SivMraeReply ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivMraeAction AD ivLen msgLen State)) :
    open scoped Classical in
    (Game.advantage (bfromGame O (saltedSivMraeRealExp qe qd) B)
      (bfromGame O (saltedSivMraeIdealExp qe qd) B) : ℝ) ≤
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        |(∑ H, (O.toPMF H).toReal *
            Pr[(saltedSivMraeRealLoop a k B qe qd [] [] none).run fun x => pure (H x)]) -
          ∑ H, (O.toPMF H).toReal * Pr[blindIdealLoop H a B qe qd [] [] none]| := by
  classical
  have hreal :
      (Game.succProbability (bfromGame O (saltedSivMraeRealExp qe qd) B) : ℝ) =
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
          ∑ H, (O.toPMF H).toReal *
            Pr[(saltedSivMraeRealLoop a k B qe qd [] [] none).run fun x => pure (H x)] := by
    rw [Game.coe_succProbability, bfromGame_eq, evalAgainstOracle,
      Probability.PMF.bind_apply_toReal]
    simp_rw [saltedSivMraeRealExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun H _ => by ring)
  have hideal :
      (Game.succProbability (bfromGame O (saltedSivMraeIdealExp qe qd) B) : ℝ) =
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ _k : K,
          ∑ H, (O.toPMF H).toReal * Pr[blindIdealLoop H a B qe qd [] [] none] := by
    rw [Game.coe_succProbability, bfromGame_eq, evalAgainstOracle,
      Probability.PMF.bind_apply_toReal]
    simp_rw [saltedSivMraeIdealExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal,
      run_saltedSivMraeIdealLoop_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
    have hK : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact Finset.sum_congr rfl fun H _ => by field_simp [hK]
  rw [Game.coe_advantage, hreal, hideal, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ => ?_)) (by positivity)
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

private theorem mrae_good_key_score_le {Salt K AD State : Type} {ivLen msgLen P qe qd : ℕ}
    [Fintype Salt] [Fintype K] [Fintype AD] [DecidableEq AD]
    (O : BitFixingOracle (SivDomain Salt K AD ivLen msgLen) (SivCiphertext ivLen msgLen) P)
    (B : Salt × Option (State × SivMraeReply ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivMraeAction AD ivLen msgLen State))
    (a : Salt) (k : K) (hfree : ∀ x, (a, k, x) ∉ O.fixed) :
    open scoped Classical in
    |(∑ H, (O.toPMF H).toReal *
        Pr[(saltedSivMraeRealLoop a k B qe qd [] [] none).run fun x => pure (H x)]) -
      ∑ H, (O.toPMF H).toReal * Pr[blindIdealLoop H a B qe qd [] [] none]| ≤
      (((qe : ℝ) * ((qe : ℝ) - 1)) / (2 * (2 : ℝ) ^ ivLen) + (qd : ℝ) / (2 : ℝ) ^ ivLen) +
        ∑ H, (O.toPMF H).toReal * ∑ f, (uniformOracle _ _ f).toReal *
          Pr[hitMraeLoop H f a k B qe qd [] [] none] := by
  classical
  set err : ℝ := ((qe : ℝ) * ((qe : ℝ) - 1)) / (2 * (2 : ℝ) ^ ivLen) + (qd : ℝ) / (2 : ℝ) ^ ivLen
  rw [sum_toPMF_plant_eq O a k hfree, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun H => (O.toPMF H).toReal * (err +
    ∑ f, (uniformOracle _ _ f).toReal * Pr[hitMraeLoop H f a k B qe qd [] [] none]))
    fun H _ => ?_).trans_eq ?_
  · rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (mrae_good_key_pointwise_le H a k qe qd B)
      ENNReal.toReal_nonneg
  · simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Probability.PMF.sum_toReal,
      one_mul]

private theorem mrae_score_le_one {Salt K AD State : Type} {ivLen msgLen P qe qd : ℕ}
    [Fintype Salt] [Fintype K] [Fintype AD] [DecidableEq AD]
    (O : BitFixingOracle (SivDomain Salt K AD ivLen msgLen) (SivCiphertext ivLen msgLen) P)
    (B : Salt × Option (State × SivMraeReply ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivMraeAction AD ivLen msgLen State)) (a : Salt) (k : K) :
    open scoped Classical in
    |(∑ H, (O.toPMF H).toReal *
        Pr[(saltedSivMraeRealLoop a k B qe qd [] [] none).run fun x => pure (H x)]) -
      ∑ H, (O.toPMF H).toReal * Pr[blindIdealLoop H a B qe qd [] [] none]| ≤ 1 := by
  open scoped Classical in
  have hbound {p : (SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen) → ℝ}
      (h0 : ∀ H, 0 ≤ p H) (h1 : ∀ H, p H ≤ 1) :
      0 ≤ ∑ H, (O.toPMF H).toReal * p H ∧ ∑ H, (O.toPMF H).toReal * p H ≤ 1 :=
    ⟨Finset.sum_nonneg fun H _ => mul_nonneg ENNReal.toReal_nonneg (h0 H),
      (Finset.sum_le_sum fun H _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (h1 H)).trans_eq
        (Probability.PMF.sum_toReal _)⟩
  have hb1 := hbound (p := fun H => Pr[(saltedSivMraeRealLoop a k B qe qd [] [] none).run
    fun x => pure (H x)]) (fun _ => ENNReal.toReal_nonneg)
    (fun _ => Probability.PMF.toReal_apply_le_one _ _)
  have hb2 := hbound (p := fun H => Pr[blindIdealLoop H a B qe qd [] [] none])
    (fun _ => ENNReal.toReal_nonneg) (fun _ => Probability.PMF.toReal_apply_le_one _ _)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **BF-ROM Salted SIV MRAE Bound.** Against any `P`-bit-fixing oracle `O`, every adaptive
adversary issuing at most `qe` encryption queries, `qd` decryption queries, and `T` random-oracle
queries per round achieves MRAE distinguishing advantage at most
`P / (|Salt| * |K|) + (qe + qd + 1) * T / |K| + qe * (qe - 1) / (2 * 2 ^ ivLen) + qd / 2 ^ ivLen`.
Valid unconditionally for all `P, qe, qd, T : Nat`. -/
public theorem bfrom_saltedSivMrae_le {Salt K AD State : Type} {ivLen msgLen P qe qd T : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype AD] [DecidableEq AD]
    (O : BitFixingOracle (SivDomain Salt K AD ivLen msgLen) (SivCiphertext ivLen msgLen) P)
    (B : Salt × Option (State × SivMraeReply ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivMraeAction AD ivLen msgLen State))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    open scoped Classical in
    (Game.advantage (bfromGame O (saltedSivMraeRealExp qe qd) B)
      (bfromGame O (saltedSivMraeIdealExp qe qd) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((qe + qd + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((qe : ℝ) * ((qe : ℝ) - 1)) / (2 * (2 : ℝ) ^ ivLen) +
        (qd : ℝ) / (2 : ℝ) ^ ivLen := by
  open scoped Classical in
  have herr : 0 ≤ ((qe : ℝ) * ((qe : ℝ) - 1)) / (2 * (2 : ℝ) ^ ivLen) +
      (qd : ℝ) / (2 : ℝ) ^ ivLen := by
    have hq : 0 ≤ (qe : ℝ) * ((qe : ℝ) - 1) := by
      cases qe with
      | zero => simp
      | succ n =>
        push_cast
        nlinarith
    positivity
  have havg := bfrom_mrae_avg_abs_le (qe := qe) (qd := qd) O B
  have hkey := bfrom_key_avg_le O
    (fun a k => |(∑ H, (O.toPMF H).toReal *
        Pr[(saltedSivMraeRealLoop a k B qe qd [] [] none).run fun x => pure (H x)]) -
      ∑ H, (O.toPMF H).toReal * Pr[blindIdealLoop H a B qe qd [] [] none]|)
    (fun H f a k => Pr[hitMraeLoop H f a k B qe qd [] [] none]) herr
    (fun a k => mrae_score_le_one O B a k)
    (fun _ _ _ _ => ENNReal.toReal_nonneg)
    (fun a k hfree => by
      have h := mrae_good_key_score_le (qe := qe) (qd := qd) O B a k hfree
      convert h using 2
      refine Finset.sum_bij (fun H _ => H) (fun _ _ => by simp)
        (fun _ _ _ _ heq => heq) (fun H _ => ⟨H, by simp, rfl⟩)
        fun H _ => ?_
      have h1 : ∀ (d1 d2 : DecidableEq (SivDomain Salt K AD ivLen msgLen)),
          @BitFixingOracle.toPMF _ _ _ d1 _ _ _ O H =
            @BitFixingOracle.toPMF _ _ _ d2 _ _ _ O H := by
        intro d1 d2
        cases Subsingleton.elim d1 d2
        rfl
      simp only [h1 _ (Classical.decEq _)])
    (fun a H f => sum_hitMraeLoop_le H f a hB qe qd [] [] none)
  exact havg.trans (hkey.trans_eq (by ring))

/-- **BF-ROM Salted SIV DAE Confidentiality Bound (`qd = 0`).** Pseudorandom ciphertexts on up to
`qe` distinct `(ad, m)` pairs with no external nonce. -/
public theorem bfrom_saltedSivDae_le {Salt K AD State : Type} {ivLen msgLen P qe T : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype AD] [DecidableEq AD]
    (O : BitFixingOracle (SivDomain Salt K AD ivLen msgLen) (SivCiphertext ivLen msgLen) P)
    (B : Salt × Option (State × SivMraeReply ivLen msgLen) →
      ProbOracleComp (fun _ : SivDomain Salt K AD ivLen msgLen => SivCiphertext ivLen msgLen)
        (SivMraeAction AD ivLen msgLen State))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    open scoped Classical in
    (Game.advantage (bfromGame O (saltedSivMraeRealExp qe 0) B)
      (bfromGame O (saltedSivMraeIdealExp qe 0) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((qe + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((qe : ℝ) * ((qe : ℝ) - 1)) / (2 * (2 : ℝ) ^ ivLen) := by
  simpa only [add_zero, Nat.cast_zero, zero_div] using bfrom_saltedSivMrae_le (qd := 0) O B hB

/-- **AI-ROM Salted SIV MRAE Bound.** Valid for all `1 <= P` and `0 <= slack` (at `slack = 0`,
`2 ^ (-0) = 1` closes the bound via `Game.advantage_le_one`). -/
public theorem airom_saltedSivMrae_le {Salt K AD State : Type} {ivLen msgLen S qe qd T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype AD] [DecidableEq AD]
    (A : AIROMAdversary (SivDomain Salt K AD ivLen msgLen) (SivCiphertext ivLen msgLen) S
      (Salt × Option (State × SivMraeReply ivLen msgLen))
      (SivMraeAction AD ivLen msgLen State))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 ≤ slack) :
    (Game.advantage (saltedSivMraeRealGame qe qd A) (saltedSivMraeIdealGame qe qd A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((qe + qd + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((qe : ℝ) * ((qe : ℝ) - 1)) / (2 * (2 : ℝ) ^ ivLen) +
        (qd : ℝ) / (2 : ℝ) ^ ivLen +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((qe + qd + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  classical
  rcases hslack.eq_or_lt with rfl | hpos
  · have h1 : (Game.advantage (saltedSivMraeRealGame qe qd A)
        (saltedSivMraeIdealGame qe qd A) : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr (Game.advantage_le_one _ _)
    have hq : 0 ≤ (qe : ℝ) * ((qe : ℝ) - 1) := by
      cases qe with
      | zero => simp
      | succ n =>
        push_cast
        nlinarith
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    simp only [neg_zero, Real.rpow_zero, add_zero]
    linarith [show 0 ≤ (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
      (((qe + qd + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
      ((qe : ℝ) * ((qe : ℝ) - 1)) / (2 * (2 : ℝ) ^ ivLen) +
      (qd : ℝ) / (2 : ℝ) ^ ivLen +
      2 * Real.log 2 * (S : ℝ) * (((qe + qd + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ) by positivity]
  · exact airom_to_bfrom_distinguish_of_le (saltedSivMraeRealExp qe qd)
      (saltedSivMraeIdealExp qe qd)
      (fun _ hB => isQueryBounded_saltedSivMraeRealExp hB)
      (fun _ hB => isQueryBounded_saltedSivMraeIdealExp hB)
      A hA hP hpos fun O σ => bfrom_saltedSivMrae_le O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted SIV DAE Confidentiality Bound (`qd = 0`).** Valid for all `1 <= P` and
`0 <= slack`. -/
public theorem airom_saltedSivDae_le {Salt K AD State : Type} {ivLen msgLen S qe T P : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype AD] [DecidableEq AD]
    (A : AIROMAdversary (SivDomain Salt K AD ivLen msgLen) (SivCiphertext ivLen msgLen) S
      (Salt × Option (State × SivMraeReply ivLen msgLen))
      (SivMraeAction AD ivLen msgLen State))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 ≤ slack) :
    (Game.advantage (saltedSivMraeRealGame qe 0 A) (saltedSivMraeIdealGame qe 0 A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((qe + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((qe : ℝ) * ((qe : ℝ) - 1)) / (2 * (2 : ℝ) ^ ivLen) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((qe + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  simpa only [add_zero, Nat.cast_zero, zero_div] using
    airom_saltedSivMrae_le (qd := 0) A hA hP hslack

private theorem airom_mrae_terms_le {n cardSK cardK iv s qe qd t : ℕ}
    (hSK : 2 ^ (2 * n) ≤ cardSK) (hK : 2 ^ n ≤ cardK) (hIV : n ≤ iv) :
    let tExp := (qe + qd + 1) * (t + 2)
    let P := (s + n + 1) * tExp * 2 ^ n
    (P : ℝ) / (cardSK : ℝ) + (((qe + qd + 1) * t : ℕ) : ℝ) / (cardK : ℝ) +
        ((qe : ℝ) * ((qe : ℝ) - 1)) / (2 * (2 : ℝ) ^ iv) + (qd : ℝ) / (2 : ℝ) ^ iv +
        2 * Real.log 2 * ((s : ℝ) + ((n + 1 : ℕ) : ℝ)) * (tExp : ℝ) / (P : ℝ) ≤
      (((s + n + 1) * tExp + tExp + qe * qe + qd + 2 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
  intro tExp P
  have hSK' : (2 : ℝ) ^ n * (2 : ℝ) ^ n ≤ (cardSK : ℝ) := by
    have : 2 ^ n * 2 ^ n = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
    exact_mod_cast this ▸ hSK
  have hK' : (2 : ℝ) ^ n ≤ (cardK : ℝ) := by exact_mod_cast hK
  have hIV' : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ iv := pow_le_pow_right₀ (by norm_num) hIV
  have ht1 : (P : ℝ) / (cardSK : ℝ) ≤ (((s + n + 1) * tExp : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hSK').trans_eq ?_
    dsimp only [P]
    push_cast
    field_simp
  have ht2 : (((qe + qd + 1) * t : ℕ) : ℝ) / (cardK : ℝ) ≤ (tExp : ℝ) / (2 : ℝ) ^ n := by
    have h1 : (((qe + qd + 1) * t : ℕ) : ℝ) / (cardK : ℝ) ≤ (tExp : ℝ) / (cardK : ℝ) := by
      gcongr
      dsimp only [tExp]
      nlinarith
    exact h1.trans (by gcongr)
  have ht3 : ((qe : ℝ) * ((qe : ℝ) - 1)) / (2 * (2 : ℝ) ^ iv) ≤
      ((qe * qe : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ iv by positivity]))
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) qe]
  have ht4 : (qd : ℝ) / (2 : ℝ) ^ iv ≤ (qd : ℝ) / (2 : ℝ) ^ n := by gcongr
  have ht5 : 2 * Real.log 2 * ((s : ℝ) + ((n + 1 : ℕ) : ℝ)) * (tExp : ℝ) / (P : ℝ) ≤
      2 / (2 : ℝ) ^ n := by
    have hlog := Real.log_two_lt_one.le
    refine (show _ ≤ 2 * 1 * ((s : ℝ) + ((n + 1 : ℕ) : ℝ)) * (tExp : ℝ) / (P : ℝ) by
      gcongr).trans_eq ?_
    dsimp only [P, tExp]
    push_cast
    field_simp [show ((s : ℝ) + (n : ℝ) + 1) ≠ 0 by positivity,
      show ((qe : ℝ) + (qd : ℝ) + 1) * ((t : ℝ) + 2) ≠ 0 by positivity,
      show ((2 : ℝ) ^ n) ≠ 0 by positivity]
    ring
  push_cast at ht1 ht2 ht3 ht4 ht5 ⊢
  linarith [show (((s : ℝ) + n + 1) * tExp + tExp + qe * qe + qd + 2) / (2 : ℝ) ^ n =
      ((s : ℝ) + n + 1) * tExp / (2 : ℝ) ^ n + tExp / (2 : ℝ) ^ n +
      (qe : ℝ) * qe / (2 : ℝ) ^ n + qd / (2 : ℝ) ^ n + 2 / (2 : ℝ) ^ n by ring]

/-- **Asymptotic `AI-ROM` Salted SIV MRAE Security.** For polynomially bounded `(S, qe, qd, T)`
and `Filter.Eventually` bounds `2 ^ (2 * n) <= |Salt n| * |K n|`, `2 ^ n <= |K n|`, and
`n <= ivLen n` (accepting canonical `Salt n = K n = BitString n`, `ivLen n = n` directly), every
`(S n, T n)`-`AI-ROM` adversary family has negligible MRAE distinguishing advantage. -/
public theorem negligible_airom_saltedSivMrae
    {Salt K AD State : ℕ → Type} {ivLen msgLen : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, Fintype (AD n)] [∀ n, DecidableEq (AD n)]
    {S qe qd T : ℕ → ℕ}
    (hS : PolynomiallyBounded S) (hqe : PolynomiallyBounded qe)
    (hqd : PolynomiallyBounded qd) (hT : PolynomiallyBounded T)
    (hSK : ∀ᶠ n in Filter.atTop, 2 ^ (2 * n) ≤ Fintype.card (Salt n) * Fintype.card (K n))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hIV : ∀ᶠ n in Filter.atTop, n ≤ ivLen n)
    (A : ∀ n, AIROMAdversary (SivDomain (Salt n) (K n) (AD n) (ivLen n) (msgLen n))
      (SivCiphertext (ivLen n) (msgLen n)) (S n)
      (Salt n × Option (State n × SivMraeReply (ivLen n) (msgLen n)))
      (SivMraeAction (AD n) (ivLen n) (msgLen n) (State n)))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedSivMraeRealGame (qe n) (qd n) (A n))
      (saltedSivMraeIdealGame (qe n) (qd n) (A n))) := by
  let tExp : ℕ → ℕ := fun n => (qe n + qd n + 1) * (T n + 2)
  let poly : ℕ → ℕ := fun n =>
    (S n + n + 1) * tExp n + tExp n + qe n * qe n + qd n + 2
  have htExp : PolynomiallyBounded tExp :=
    ((hqe.add hqd).add (.const 1)).mul (hT.add (.const 2))
  have hpoly : PolynomiallyBounded poly :=
    (((((hS.add .id).add (.const 1)).mul htExp).add htExp).add (hqe.mul hqe)).add hqd |>.add
      (.const 2)
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (saltedSivMraeRealGame (qe n) (qd n) (A n))
        (saltedSivMraeIdealGame (qe n) (qd n) (A n)) : ℝ) ≤
        (poly n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hSK, hK, hIV] with n hSKn hKn hIVn
    set P : ℕ := (S n + n + 1) * tExp n * 2 ^ n
    have hP : 1 ≤ P := Nat.mul_pos (Nat.mul_pos (by omega) (by
        dsimp only [tExp]
        positivity))
      (Nat.two_pow_pos n)
    have hb := airom_saltedSivMrae_le (qe := qe n) (qd := qd n) (A n) (hA n) hP
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hterms := airom_mrae_terms_le (s := S n) (qe := qe n) (qd := qd n) (t := T n)
      hSKn hKn hIVn
    dsimp only [tExp, poly, P] at hb hterms ⊢
    push_cast at hb hterms ⊢
    linarith
  negligible eventually hle

/-- **Asymptotic `AI-ROM` Salted SIV DAE Confidentiality (`qd = 0`).** Accepts canonical
`Salt n = K n = BitString n`, `ivLen n = n` directly. -/
public theorem negligible_airom_saltedSivDae
    {Salt K AD State : ℕ → Type} {ivLen msgLen : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, Fintype (AD n)] [∀ n, DecidableEq (AD n)]
    {S qe T : ℕ → ℕ}
    (hS : PolynomiallyBounded S) (hqe : PolynomiallyBounded qe) (hT : PolynomiallyBounded T)
    (hSK : ∀ᶠ n in Filter.atTop, 2 ^ (2 * n) ≤ Fintype.card (Salt n) * Fintype.card (K n))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hIV : ∀ᶠ n in Filter.atTop, n ≤ ivLen n)
    (A : ∀ n, AIROMAdversary (SivDomain (Salt n) (K n) (AD n) (ivLen n) (msgLen n))
      (SivCiphertext (ivLen n) (msgLen n)) (S n)
      (Salt n × Option (State n × SivMraeReply (ivLen n) (msgLen n)))
      (SivMraeAction (AD n) (ivLen n) (msgLen n) (State n)))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedSivMraeRealGame (qe n) 0 (A n))
      (saltedSivMraeIdealGame (qe n) 0 (A n))) :=
  negligible_airom_saltedSivMrae hS hqe (.const 0) hT hSK hK hIV A hA

end Cslib.Crypto.AIROM.SaltedSIV
