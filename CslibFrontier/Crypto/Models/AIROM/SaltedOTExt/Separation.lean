/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.Asymptotic
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith

/-!
# Unsalted Separations, Negative Witnesses, and Non-Vacuity Examples for Salted IKNP OT Extension

Proves that salting is strictly necessary against preprocessing advice in the `AI-ROM` for both
correlation robustness (`saltedCRRealGame` vs `saltedCRIdealGame`) and extended-sender message
hiding (`saltedOTExtMsgGame`):

* With `Salt = Unit`, `k = 2`, `m = 1`, and a single bit of advice (`S >= 1`), zero-RO-query
  preprocessing adversaries storing the majority first bit across three of the four keys in
  `BitString 2` achieve exact advantage `3 / 16` in correlation robustness and exact advantage
  `3 / 8` in extended-sender left-vs-right message hiding for every positive `msgLen + 1`.
* In contrast, with `Salt = BitString 12`, every `(1, 0)`-`AI-ROM` adversary has correlation
  robustness advantage strictly below `1 / 8`; with `Salt = BitString 14`, every `(1, 0)`-`AI-ROM`
  adversary has extended-sender message hiding advantage strictly below `1 / 3`.

Also includes closed negative witnesses for every game defined in
`CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.Defs` and closed `T = 1` concrete and asymptotic
non-vacuity examples.
-/

namespace Cslib.Crypto.AIROM.SaltedOTExt

open Cslib.Crypto.AIROM
open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Majority-Bit Unsalted Preprocessing Adversaries -/

private def threeKey (i : Fin 3) : BitString 2 :=
  fun b => match i.val, b.val with
    | 1, 0 => true
    | 2, 1 => true
    | _, _ => false

private theorem threeKey_injective : Function.Injective threeKey := by
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd (congrFun h 0) (by decide)
  · exact absurd (congrFun h 1) (by decide)
  · exact absurd (congrFun h 0) (by decide)
  · rfl
  · exact absurd (congrFun h 0) (by decide)
  · exact absurd (congrFun h 1) (by decide)
  · exact absurd (congrFun h 0) (by decide)
  · rfl

private def threeKeyEmb : Fin 3 ↪ SaltedOTExtDomain Unit 2 1 :=
  ⟨fun i => ((), threeKey i, 0), fun _ _ h =>
    threeKey_injective (congrArg (fun (_, qk, _) => qk) h)⟩

private def fourthKey : BitString 2 := fun _ => true

private theorem bitString2_sum_eq (f : BitString 2 → ℝ) :
    ∑ s : BitString 2, f s = (∑ i : Fin 3, f (threeKey i)) + f fourthKey := by
  let S3 : Finset (BitString 2) := Finset.univ.image threeKey
  have hnot : fourthKey ∉ S3 := by decide
  have huniv : Finset.univ = insert fourthKey S3 := by
    ext s
    have : s ∈ insert fourthKey S3 := by
      revert s
      decide
    exact ⟨fun _ => this, fun _ => Finset.mem_univ s⟩
  rw [huniv, Finset.sum_insert hnot, Finset.sum_image (fun _ _ _ _ h => threeKey_injective h),
    add_comm]

private theorem sum_uniform_first_bit_beq_eq {msgLen : ℕ} (b : Bool) :
    ∑ u : BitString (msgLen + 1),
      (PMF.uniformOfFintype (BitString (msgLen + 1)) u).toReal *
        (if (u 0 == b) then (1 : ℝ) else 0) = 1 / 2 := by
  have hb := congrArg ENNReal.toReal (pmf_uniform_first_bit_beq (mLen := msgLen) b)
  rw [Probability.PMF.bind_apply_toReal] at hb
  simpa only [Probability.PMF.uniformOfFintype_apply_toReal, BitString.card,
    Nat.cast_pow, Nat.cast_ofNat, PMF.pure_apply, apply_ite ENNReal.toReal,
    ENNReal.toReal_one, ENNReal.toReal_zero, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    mul_ite, mul_one, mul_zero, eq_comm, one_div] using hb

private theorem prob_uniformOracle_fourthKey_agree {msgLen : ℕ} (side : Bool) :
    ∑ H : SaltedOTExtDomain Unit 2 1 → BitString (msgLen + 1),
      (uniformOracle (SaltedOTExtDomain Unit 2 1) (BitString (msgLen + 1)) H).toReal *
        (if (xor side (H ((), fourthKey, 0) 0) ==
            Cslib.majority 3 fun i => H ((), threeKey i, 0) 0) then (1 : ℝ) else 0) = 1 / 2 := by
  let p4 : SaltedOTExtDomain Unit 2 1 := ((), fourthKey, 0)
  have hnot : ∀ i : Fin 3, ((), threeKey i, (0 : Fin 1)) ≠ p4 := fun i heq => by
    have hk : threeKey i = fourthKey := by
      simpa [p4] using congrArg (fun (_, qk, _) => qk) heq
    fin_cases i
    · exact absurd (congrFun hk 0) (by decide)
    · exact absurd (congrFun hk 1) (by decide)
    · exact absurd (congrFun hk 0) (by decide)
  have hupd := congrArg (fun ν : PMF (SaltedOTExtDomain Unit 2 1 → BitString (msgLen + 1)) =>
    ∑ H, (ν H).toReal * (if (xor side (H p4 0) ==
        Cslib.majority 3 fun i => H ((), threeKey i, 0) 0) then (1 : ℝ) else 0))
    (Probability.PMF.uniformOfFintype_update (ι := SaltedOTExtDomain Unit 2 1)
      (γ := BitString (msgLen + 1)) p4).symm
  simp only [Probability.PMF.sum_bind_mul, Probability.PMF.sum_map_mul] at hupd
  unfold uniformOracle
  rw [hupd]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc _ = ∑ H : SaltedOTExtDomain Unit 2 1 → BitString (msgLen + 1),
        (PMF.uniformOfFintype (SaltedOTExtDomain Unit 2 1 → BitString (msgLen + 1)) H).toReal *
          ∑ u : BitString (msgLen + 1), (PMF.uniformOfFintype (BitString (msgLen + 1)) u).toReal *
            (if (u 0 == xor side (Cslib.majority 3 fun i => H ((), threeKey i, 0) 0))
              then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun H _ => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hmaj : (fun i => Function.update H p4 u ((), threeKey i, 0) 0) =
            fun i => H ((), threeKey i, 0) 0 := funext fun i => by
          simp [Function.update_of_ne (hnot i)]
        have hcmp : (xor side (u 0) == Cslib.majority 3 fun i => H ((), threeKey i, 0) 0) =
            (u 0 == xor side (Cslib.majority 3 fun i => H ((), threeKey i, 0) 0)) := by
          cases side <;> cases u 0 <;>
            cases Cslib.majority 3 (fun i => H ((), threeKey i, 0) 0) <;> rfl
        simp only [Function.update_self, hmaj, hcmp]
        ring
    _ = 1 / 2 := by
      simp_rw [sum_uniform_first_bit_beq_eq, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

private theorem prob_uniformOracle_majBit4_agree {msgLen : ℕ} (side : Bool) :
    ∑ H : SaltedOTExtDomain Unit 2 1 → BitString (msgLen + 1),
      (uniformOracle (SaltedOTExtDomain Unit 2 1) (BitString (msgLen + 1)) H).toReal *
        ((4 : ℝ)⁻¹ * ∑ s : BitString 2,
          if (xor side (H ((), s, 0) 0) == Cslib.majority 3 fun i => H ((), threeKey i, 0) 0)
          then (1 : ℝ) else 0) =
      if side then 5 / 16 else 11 / 16 := by
  let e3 : Fin 3 ↪ SaltedOTExtDomain Unit 2 1 := threeKeyEmb
  have h3 := prob_uniformOracle_majBit_agree (mLen := msgLen) e3 side
  have h4 := prob_uniformOracle_fourthKey_agree (msgLen := msgLen) side
  have hsplit : ∑ H : SaltedOTExtDomain Unit 2 1 → BitString (msgLen + 1),
      (uniformOracle (SaltedOTExtDomain Unit 2 1) (BitString (msgLen + 1)) H).toReal *
        ((4 : ℝ)⁻¹ * ∑ s : BitString 2,
          if (xor side (H ((), s, 0) 0) == Cslib.majority 3 fun i => H ((), threeKey i, 0) 0)
          then (1 : ℝ) else 0) =
      (3 / 4) * (∑ H,
        (uniformOracle (SaltedOTExtDomain Unit 2 1) (BitString (msgLen + 1)) H).toReal *
        ((3 : ℝ)⁻¹ * ∑ i : Fin 3,
          if (xor side (H (e3 i) 0) == Cslib.majority 3 fun i' => H (e3 i') 0)
          then (1 : ℝ) else 0)) +
      (1 / 4) * (∑ H,
        (uniformOracle (SaltedOTExtDomain Unit 2 1) (BitString (msgLen + 1)) H).toReal *
        (if (xor side (H ((), fourthKey, 0) 0) ==
            Cslib.majority 3 fun i' => H ((), threeKey i', 0) 0) then (1 : ℝ) else 0)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun H _ => ?_
    have he3 (i : Fin 3) : e3 i = ((), threeKey i, 0) := rfl
    rw [bitString2_sum_eq]
    simp_rw [he3]
    ring
  rw [hsplit, h3, h4]
  cases side <;> norm_num

private noncomputable def otExtMajAdvice {msgLen S : ℕ}
    (H : SaltedOTExtDomain Unit 2 1 → BitString (msgLen + 1)) : BitString S :=
  fun i => if i.val = 0 then Cslib.majority 3 fun j : Fin 3 => H ((), threeKey j, 0) 0 else false

/-- Zero-RO-query 1-bit majority preprocessing adversary against unsalted (`Salt = Unit`, `k = 2`,
`m = 1`) salted correlation robustness. -/
public noncomputable def unsaltedCRMajAdversary {msgLen S : ℕ} (hS : 1 ≤ S) :
    SaltedCRAdversary Unit Unit 2 1 (msgLen + 1) S where
  preprocess H := otExtMajAdvice H
  online σ c := match c with
    | .inl _ => pure (.inl ⟨fun _ _ => false, ()⟩)
    | .inr (_, _, y) => pure (.inr (y 0 0 == σ ⟨0, hS⟩))

/-- `unsaltedCRMajAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedCRMajAdversary {msgLen S : ℕ} (hS : 1 ≤ S) :
    (unsaltedCRMajAdversary (msgLen := msgLen) hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by cases c <;> exact .pure _ 0

/-- Exact correlation-robustness advantage `3 / 16` for `unsaltedCRMajAdversary` on `Salt = Unit`,
`k = 2`, `m = 1`, `S >= 1`, and every positive message length `msgLen + 1`. -/
public theorem advantage_unsaltedCRMajAdversary_eq {msgLen S : ℕ} (hS : 1 ≤ S) :
    (Game.advantage (saltedCRRealGame (unsaltedCRMajAdversary (msgLen := msgLen) hS))
      (saltedCRIdealGame (unsaltedCRMajAdversary (msgLen := msgLen) hS)) : ℝ) = 3 / 16 := by
  have hreal : (Game.succProbability
      (saltedCRRealGame (unsaltedCRMajAdversary (msgLen := msgLen) hS)) : ℝ) = 11 / 16 := by
    rw [Game.coe_succProbability, saltedCRRealGame, airomGame, Probability.PMF.bind_apply_toReal]
    have hpt (H : SaltedOTExtDomain Unit 2 1 → BitString (msgLen + 1)) :
        Pr[(saltedCRRealExp ((unsaltedCRMajAdversary (msgLen := msgLen) hS).online
            ((unsaltedCRMajAdversary (msgLen := msgLen) hS).preprocess H))).run
            fun x => pure (H x)] =
          (4 : ℝ)⁻¹ * ∑ s : BitString 2,
            if (xor false (H ((), s, 0) 0) ==
                Cslib.majority 3 fun i => H ((), threeKey i, 0) 0) then (1 : ℝ) else 0 := by
      simp only [saltedCRRealExp, unsaltedCRMajAdversary, otExtMajAdvice, run_bind, run_sample,
        run_queryVec, run_pure, pure_bind, ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, BitString.card,
        Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, inv_one, one_mul, Finset.univ_unique,
        PUnit.default_eq_unit, Finset.sum_singleton, ↓reduceIte, Bool.false_xor]
      rw [show ((2 : ℝ) ^ 2)⁻¹ = (4 : ℝ)⁻¹ by norm_num, ← Finset.mul_sum]
      refine congrArg ((4 : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun s _ => ?_)
      have hs0 : (fun _ : Fin 2 => false) + s = s := zero_add s
      rw [hs0]
      by_cases hcmp : (H ((), s, 0) 0 == Cslib.majority 3 fun i => H ((), threeKey i, 0) 0) = true
      · simp [hcmp, ProbComp.eval_pure]
      · simp [hcmp, ProbComp.eval_pure]
    simp_rw [hpt]
    simpa using prob_uniformOracle_majBit4_agree (msgLen := msgLen) false
  have hideal : (Game.succProbability
      (saltedCRIdealGame (unsaltedCRMajAdversary (msgLen := msgLen) hS)) : ℝ) = 1 / 2 := by
    rw [Game.coe_succProbability, saltedCRIdealGame, airomGame, Probability.PMF.bind_apply_toReal]
    have hpt (H : SaltedOTExtDomain Unit 2 1 → BitString (msgLen + 1)) :
        Pr[(saltedCRIdealExp ((unsaltedCRMajAdversary (msgLen := msgLen) hS).online
            ((unsaltedCRMajAdversary (msgLen := msgLen) hS).preprocess H))).run
            fun x => pure (H x)] = 1 / 2 := by
      simp only [saltedCRIdealExp, unsaltedCRMajAdversary, otExtMajAdvice, run_bind, run_sample,
        run_pure, pure_bind, ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
        one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, ↓reduceIte]
      have h1eq : ∑ y : Fin 1 → BitString (msgLen + 1),
          (Fintype.card (Fin 1 → BitString (msgLen + 1)) : ℝ)⁻¹ *
            Pr[pure (y 0 0 == Cslib.majority 3 fun i => H ((), threeKey i, 0) 0)] =
          ∑ u : BitString (msgLen + 1),
            (Fintype.card (BitString (msgLen + 1)) : ℝ)⁻¹ *
              Pr[pure (u 0 == Cslib.majority 3 fun i => H ((), threeKey i, 0) 0)] :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) (BitString (msgLen + 1))) _ _ fun y => by
          simp only [Fintype.card_fun, Fintype.card_fin, pow_one, Equiv.funUnique_apply,
            Fin.default_eq_zero]
      rw [h1eq]
      have hmid := sum_uniform_first_bit_beq_eq (msgLen := msgLen)
        (Cslib.majority 3 fun i => H ((), threeKey i, 0) 0)
      rw [← hmid]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Probability.PMF.uniformOfFintype_apply_toReal]
      cases (u 0 == Cslib.majority 3 fun i => H ((), threeKey i, 0) 0) <;>
        simp [ProbComp.eval_pure]
    simp_rw [hpt, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  rw [Game.coe_advantage, hreal, hideal]
  norm_num

/-- **Salted vs. Unsalted Correlation-Robustness Separation.** At `k = 2`, `m = 1`, `msgLen = 1`,
`S = 1`, `T = 0`, unsalted (`Salt = Unit`) correlation robustness is broken with exact advantage
`3 / 16`, whereas every `(1, 0)`-`AI-ROM` adversary against `Salt = BitString 12` has advantage
strictly below `1 / 8`. -/
public theorem salted_vs_unsalted_cr_separation :
    (∃ (hS : 1 ≤ 1),
      (unsaltedCRMajAdversary (msgLen := 0) hS).IsQueryBounded 0 ∧
      (Game.advantage (saltedCRRealGame (unsaltedCRMajAdversary (msgLen := 0) hS))
        (saltedCRIdealGame (unsaltedCRMajAdversary (msgLen := 0) hS)) : ℝ) = 3 / 16) ∧
    (∀ {State : Type} (A : SaltedCRAdversary (BitString 12) State 2 1 1 1),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedCRRealGame A) (saltedCRIdealGame A) : ℝ) < 1 / 8) := by
  refine ⟨⟨le_rfl, isQueryBounded_unsaltedCRMajAdversary le_rfl,
    advantage_unsaltedCRMajAdversary_eq le_rfl⟩, fun A hA => ?_⟩
  have h := airom_saltedCR_le_linear (P := 256) A hA (by norm_num) (slack := 5) (by norm_num)
  have hSalt : Fintype.card (BitString 12) = 4096 := by
    rw [BitString.card]
    norm_num
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have h2pow : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, h2pow] at h
  have hlin : 2 * Real.log 2 * ((1 : ℝ) + 5) * ((2 * 0 + 1 : ℕ) : ℝ) / (256 : ℝ) ≤ 12 / 256 := by
    have hm := mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 2 * 6 * 1 / 256)
    push_cast
    linarith
  norm_num at h hlin
  change dist (saltedCRRealGame A).succProbability (saltedCRIdealGame A).succProbability < 1 / 8
  linarith

/-- Zero-RO-query 1-bit majority preprocessing adversary against unsalted (`Salt = Unit`, `k = 2`,
`m = 1`) extended-sender left-vs-right message hiding. -/
public noncomputable def unsaltedOTExtMsgMajAdversary {msgLen S : ℕ} (hS : 1 ≤ S) :
    SaltedOTExtMsgAdversary Unit Unit 2 1 (msgLen + 1) S where
  preprocess H := otExtMajAdvice H
  online σ c := match c with
    | .inl _ => pure (.inl ⟨fun _ => false, fun _ _ => false, fun _ _ => false,
        fun _ _ => false, fun _ _ => true, ()⟩)
    | .inr (_, _, ct) => pure (.inr (ct 0 true 0 == σ ⟨0, hS⟩))

/-- `unsaltedOTExtMsgMajAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedOTExtMsgMajAdversary {msgLen S : ℕ} (hS : 1 ≤ S) :
    (unsaltedOTExtMsgMajAdversary (msgLen := msgLen) hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by cases c <;> exact .pure _ 0

/-- Exact extended-sender left-vs-right advantage `3 / 8` for `unsaltedOTExtMsgMajAdversary` on
`Salt = Unit`, `k = 2`, `m = 1`, `S >= 1`, and every positive message length `msgLen + 1`. -/
public theorem advantage_unsaltedOTExtMsgMajAdversary_eq {msgLen S : ℕ} (hS : 1 ≤ S) :
    (Game.advantage (saltedOTExtMsgGame false (unsaltedOTExtMsgMajAdversary (msgLen := msgLen) hS))
      (saltedOTExtMsgGame true (unsaltedOTExtMsgMajAdversary (msgLen := msgLen) hS)) : ℝ) =
      3 / 8 := by
  have hside (side : Bool) :
      (Game.succProbability
        (saltedOTExtMsgGame side (unsaltedOTExtMsgMajAdversary (msgLen := msgLen) hS)) : ℝ) =
      if side then 5 / 16 else 11 / 16 := by
    rw [Game.coe_succProbability, saltedOTExtMsgGame, airomGame,
      Probability.PMF.bind_apply_toReal]
    have hpt (H : SaltedOTExtDomain Unit 2 1 → BitString (msgLen + 1)) :
        Pr[(saltedOTExtMsgExp side ((unsaltedOTExtMsgMajAdversary (msgLen := msgLen) hS).online
            ((unsaltedOTExtMsgMajAdversary (msgLen := msgLen) hS).preprocess H))).run
            fun x => pure (H x)] =
          (4 : ℝ)⁻¹ * ∑ s : BitString 2,
            if (xor side (H ((), s, 0) 0) ==
                Cslib.majority 3 fun i => H ((), threeKey i, 0) 0) then (1 : ℝ) else 0 := by
      simp only [saltedOTExtMsgExp, unsaltedOTExtMsgMajAdversary, otExtMajAdvice, run_bind,
        run_sample, run_saltedIKNPSendComp, run_pure, pure_bind, ProbComp.probability_bind,
        ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique,
        BitString.card, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, inv_one, one_mul,
        Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, ↓reduceIte]
      rw [show ((2 : ℝ) ^ 2)⁻¹ = (4 : ℝ)⁻¹ by norm_num, ← Finset.mul_sum]
      refine congrArg ((4 : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun s _ => ?_)
      have hs0 : (fun _ : Fin 2 => false) + s = s := zero_add s
      have hct : saltedIKNPSend PUnit.unit H
            (fun (j : Fin 1) (b : Bool) =>
              if b = false then (fun _ => false)
              else (if side then (fun _ _ => true) else (fun _ _ => false)) j) s
            (fun i => saltedIKNPColumns (fun _ => false) (fun _ _ => false) i (s i)) 0 true 0 =
          xor side (H ((), s, 0) 0) := by
        rw [saltedIKNPSend_eq_branches]
        cases side <;> simp [hs0]
        · rfl
        · cases H (PUnit.unit, s, 0) 0 <;> rfl
      rw [hct]
      by_cases hcmp :
          (xor side (H ((), s, 0) 0) == Cslib.majority 3 fun i => H ((), threeKey i, 0) 0) = true
      · simp [hcmp, ProbComp.eval_pure]
      · simp [hcmp, ProbComp.eval_pure]
    simp_rw [hpt]
    exact prob_uniformOracle_majBit4_agree side
  rw [Game.coe_advantage, hside false, hside true]
  norm_num

/-- **Salted vs. Unsalted Extended-Sender Message Hiding Separation.** At `k = 2`, `m = 1`,
`msgLen = 1`, `S = 1`, `T = 0`, unsalted (`Salt = Unit`) extended-sender message hiding is broken
with exact advantage `3 / 8`, whereas every `(1, 0)`-`AI-ROM` adversary against
`Salt = BitString 14` has advantage strictly below `1 / 3`. -/
public theorem salted_vs_unsalted_ot_ext_msg_separation :
    (∃ (hS : 1 ≤ 1),
      (unsaltedOTExtMsgMajAdversary (msgLen := 0) hS).IsQueryBounded 0 ∧
      (Game.advantage
        (saltedOTExtMsgGame false (unsaltedOTExtMsgMajAdversary (msgLen := 0) hS))
        (saltedOTExtMsgGame true (unsaltedOTExtMsgMajAdversary (msgLen := 0) hS)) : ℝ) = 3 / 8) ∧
    (∀ {State : Type} (A : SaltedOTExtMsgAdversary (BitString 14) State 2 1 1 1),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedOTExtMsgGame false A) (saltedOTExtMsgGame true A) : ℝ) < 1 / 3) := by
  refine ⟨⟨le_rfl, isQueryBounded_unsaltedOTExtMsgMajAdversary le_rfl,
    advantage_unsaltedOTExtMsgMajAdversary_eq le_rfl⟩, fun A hA => ?_⟩
  have h := airom_saltedOTExtMsg_le_linear (P := 1024) A hA (by norm_num) (slack := 6) (by norm_num)
  have hSalt : Fintype.card (BitString 14) = 16384 := by
    rw [BitString.card]
    norm_num
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have h2pow : (2 : ℝ) ^ (-(6 : ℝ)) = 1 / 64 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, h2pow] at h
  have hlin : 2 * Real.log 2 * ((1 : ℝ) + 6) * ((2 * 0 + 2 * 1 : ℕ) : ℝ) / (1024 : ℝ) ≤
      28 / 1024 := by
    have hm := mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 2 * 7 * 2 / 1024)
    push_cast
    linarith
  norm_num at h hlin
  change dist (saltedOTExtMsgGame false A).succProbability
    (saltedOTExtMsgGame true A).succProbability < 1 / 3
  linarith

/-! ### Negative Witnesses for Every Security Game -/

private theorem succProb_airom_const_true {D R γ α : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] {S : ℕ}
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (A : AIROMAdversary D R S γ α)
    (hrun : ∀ H, ProbComp.eval ((exp (A.online (A.preprocess H))).run fun x => pure (H x)) =
      PMF.pure true) :
    Game.succProbability (airomGame exp A) = 1 := by
  have hg : airomGame exp A = PMF.pure true := by
    unfold airomGame
    simp_rw [hrun, PMF.bind_const]
  rw [hg]
  simp [Game.succProbability]

private example :
    let A : SaltedOTExtRecvPrivAdversary Unit Unit 2 1 1 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ _ => pure (.inr true) }
    Game.succProbability (saltedOTExtRecvPrivGame false A) = 1 ∧
      Game.succProbability (saltedOTExtRecvPrivGame true A) = 1 := by
  intro A
  constructor <;> exact succProb_airom_const_true _ A fun H => by
    simp [saltedOTExtRecvPrivExp, A, run_sample, PMF.map, Function.comp_def, PMF.bind_const]

private example :
    let A : SaltedCRAdversary Unit Unit 2 1 1 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ _ => pure (.inr true) }
    Game.succProbability (saltedCRRealGame A) = 1 ∧
      Game.succProbability (saltedCRIdealGame A) = 1 := by
  intro A
  constructor
  · exact succProb_airom_const_true _ A fun H => by
      simp [saltedCRRealExp, A, run_sample, PMF.map, Function.comp_def, PMF.bind_const]
  · exact succProb_airom_const_true _ A fun H => by
      simp [saltedCRIdealExp, A, run_sample, PMF.map, Function.comp_def, PMF.bind_const]

private example :
    let A : SaltedOTExtAdversary Unit Unit 2 1 1 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ _ => pure (.inr true) }
    Game.succProbability (saltedOTExtRealGame A) = 1 ∧
      Game.succProbability (saltedOTExtIdealGame A) = 1 := by
  intro A
  constructor
  · exact succProb_airom_const_true _ A fun H => by
      simp [saltedOTExtRealExp, A, run_sample, PMF.map, Function.comp_def, PMF.bind_const]
  · exact succProb_airom_const_true _ A fun H => by
      simp [saltedOTExtIdealExp, A, run_sample, PMF.map, Function.comp_def, PMF.bind_const]

private example :
    let A : SaltedOTExtMsgAdversary Unit Unit 2 1 1 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ _ => pure (.inr true) }
    Game.succProbability (saltedOTExtMsgGame false A) = 1 ∧
      Game.succProbability (saltedOTExtMsgGame true A) = 1 := by
  intro A
  constructor <;> exact succProb_airom_const_true _ A fun H => by
    simp [saltedOTExtMsgExp, A, run_sample, PMF.map, Function.comp_def, PMF.bind_const]

private example :
    let B : SaltedOTExtRecvPrivOnline Unit Unit 2 1 1 := fun _ => pure (.inr true)
    Game.succProbability (evalAgainstOracle (uniformOracle (SaltedOTExtDomain Unit 2 1)
      (BitString 1)) (saltedOTExtRecvPrivExp false B)) = 1 := by
  intro B
  have hg : evalAgainstOracle (uniformOracle (SaltedOTExtDomain Unit 2 1) (BitString 1))
      (saltedOTExtRecvPrivExp false B) = PMF.pure true := by
    simp [evalAgainstOracle, saltedOTExtRecvPrivExp, B, run_sample, PMF.map, Function.comp_def,
    PMF.bind_const]
  rw [hg]
  simp [Game.succProbability]

private example :
    let B : SaltedCROnline Unit Unit 2 1 1 := fun _ => pure (.inr true)
    Game.succProbability (evalAgainstOracle (uniformOracle (SaltedOTExtDomain Unit 2 1)
      (BitString 1)) (saltedCRRealExp B)) = 1 ∧
      Game.succProbability (evalAgainstOracle (uniformOracle (SaltedOTExtDomain Unit 2 1)
        (BitString 1)) (saltedCRIdealExp B)) = 1 := by
  intro B
  constructor
  · have hg : evalAgainstOracle (uniformOracle (SaltedOTExtDomain Unit 2 1) (BitString 1))
        (saltedCRRealExp B) = PMF.pure true := by
      simp [evalAgainstOracle, saltedCRRealExp, B, run_sample, PMF.map, Function.comp_def,
    PMF.bind_const]
    rw [hg]
    simp [Game.succProbability]
  · have hg : evalAgainstOracle (uniformOracle (SaltedOTExtDomain Unit 2 1) (BitString 1))
        (saltedCRIdealExp B) = PMF.pure true := by
      simp [evalAgainstOracle, saltedCRIdealExp, B, run_sample, PMF.map, Function.comp_def,
    PMF.bind_const]
    rw [hg]
    simp [Game.succProbability]

private example :
    let B : SaltedOTExtOnline Unit Unit 2 1 1 := fun _ => pure (.inr true)
    Game.succProbability (evalAgainstOracle (uniformOracle (SaltedOTExtDomain Unit 2 1)
      (BitString 1)) (saltedOTExtRealExp B)) = 1 ∧
      Game.succProbability (evalAgainstOracle (uniformOracle (SaltedOTExtDomain Unit 2 1)
        (BitString 1)) (saltedOTExtIdealExp B)) = 1 := by
  intro B
  constructor
  · have hg : evalAgainstOracle (uniformOracle (SaltedOTExtDomain Unit 2 1) (BitString 1))
        (saltedOTExtRealExp B) = PMF.pure true := by
      simp [evalAgainstOracle, saltedOTExtRealExp, B, run_sample, PMF.map, Function.comp_def,
    PMF.bind_const]
    rw [hg]
    simp [Game.succProbability]
  · have hg : evalAgainstOracle (uniformOracle (SaltedOTExtDomain Unit 2 1) (BitString 1))
        (saltedOTExtIdealExp B) = PMF.pure true := by
      simp [evalAgainstOracle, saltedOTExtIdealExp, B, run_sample, PMF.map, Function.comp_def,
    PMF.bind_const]
    rw [hg]
    simp [Game.succProbability]

private example :
    let B : SaltedOTExtMsgOnline Unit Unit 2 1 1 := fun _ => pure (.inr true)
    Game.succProbability (evalAgainstOracle (uniformOracle (SaltedOTExtDomain Unit 2 1)
      (BitString 1)) (saltedOTExtMsgExp false B)) = 1 := by
  intro B
  have hg : evalAgainstOracle (uniformOracle (SaltedOTExtDomain Unit 2 1) (BitString 1))
      (saltedOTExtMsgExp false B) = PMF.pure true := by
    simp [evalAgainstOracle, saltedOTExtMsgExp, B, run_sample, PMF.map, Function.comp_def,
    PMF.bind_const]
  rw [hg]
  simp [Game.succProbability]

/-! ### Closed `T = 1` Concrete and Asymptotic Non-Vacuity Examples -/

private example :
    let O : BitFixingOracle (SaltedOTExtDomain (BitString 8) 8 2) (BitString 4) 4 :=
      { fixed := ∅, card_le := by simp, vals := fun _ _ => false }
    let B : SaltedCROnline (BitString 8) Unit 8 2 4 := fun
      | .inl a => ProbOracleComp.query (a, fun _ => false, 0) >>= fun _ =>
          pure (.inl ⟨fun _ _ => false, ()⟩)
      | .inr _ => pure (.inr false)
    (Game.advantage (bfromGame O saltedCRRealExp B) (bfromGame O saltedCRIdealExp B) : ℝ) ≤
      4 / (256 * 256) + 2 / 256 := by
  intro O B
  refine (bfrom_saltedCR_le (T := 1) O B fun c => ?_).trans_eq ?_
  · cases c
    · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
    · exact .pure _ 1
  · simp [BitString]
    norm_num

private example :
    let O : BitFixingOracle (SaltedOTExtDomain (BitString 8) 8 2) (BitString 4) 4 :=
      { fixed := ∅, card_le := by simp, vals := fun _ _ => false }
    let B : SaltedOTExtMsgOnline (BitString 8) Unit 8 2 4 := fun
      | .inl a => ProbOracleComp.query (a, fun _ => false, 0) >>= fun _ =>
          pure (.inl ⟨fun _ => false, fun _ _ => false, fun _ _ => false,
            fun _ _ => false, fun _ _ => true, ()⟩)
      | .inr _ => pure (.inr false)
    (Game.advantage (bfromGame O (saltedOTExtMsgExp false) B)
      (bfromGame O (saltedOTExtMsgExp true) B) : ℝ) ≤ 4 / (256 * 256) + 4 / 256 := by
  intro O B
  refine (bfrom_saltedOTExtMsg_le (T := 1) O B fun c => ?_).trans_eq ?_
  · cases c
    · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
    · exact .pure _ 1
  · simp [BitString]
    norm_num

private example :
    let A : ∀ n, SaltedOTExtMsgAdversary Unit Unit n 1 1 0 := fun _ =>
      { preprocess := fun _ => Fin.elim0
        online := fun _ c => match c with
          | .inl _ => pure (.inl ⟨fun _ => false, fun _ _ => false, fun _ _ => false,
              fun _ _ => false, fun _ _ => true, ()⟩)
          | .inr _ => pure (.inr false) }
    Negligible (fun n => Game.advantage (saltedOTExtMsgGame false (A n))
      (saltedOTExtMsgGame true (A n))) :=
  negligible_airom_saltedOTExtMsg (Salt := fun _ => Unit) (k := fun n => n) (m := fun _ => 1)
    (T := fun _ => 0) (.const 1) (.const 0) (by simp) (.of_forall fun _ => le_rfl) _
    (.of_forall fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ c => by
      cases c <;> exact .pure _ 0)

private example :
    let A : ∀ n, SaltedCRAdversary Unit Unit n 1 1 0 := fun _ =>
      { preprocess := fun _ => Fin.elim0
        online := fun _ c => match c with
          | .inl a => ProbOracleComp.query (a, fun _ => false, 0) >>= fun _ =>
              pure (.inl ⟨fun _ _ => false, ()⟩)
          | .inr _ => pure (.inr false) }
    Negligible (fun n => Game.advantage (saltedCRRealGame (A n)) (saltedCRIdealGame (A n))) :=
  negligible_airom_saltedCR (Salt := fun _ => Unit) (k := fun n => n) (m := fun _ => 1)
    (T := fun _ => 1) (.const 1) (.const 1) (by simp) (.of_forall fun _ => le_rfl) _
    (.of_forall fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ c => by
      cases c
      · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
      · exact .pure _ 1)

private example :
    let A : ∀ n, SaltedOTExtAdversary Unit Unit n 1 1 0 := fun _ =>
      { preprocess := fun _ => Fin.elim0
        online := fun _ c => match c with
          | .inl a => ProbOracleComp.query (a, fun _ => false, 0) >>= fun _ =>
              pure (.inl ⟨fun _ => false, fun _ _ => false, fun _ _ => false,
                fun _ _ => true, ()⟩)
          | .inr _ => pure (.inr false) }
    Negligible (fun n => Game.advantage (saltedOTExtRealGame (A n))
      (saltedOTExtIdealGame (A n))) :=
  negligible_airom_saltedOTExt (Salt := fun _ => Unit) (k := fun n => n) (m := fun _ => 1)
    (T := fun _ => 1) (.const 1) (.const 1) (by simp) (.of_forall fun _ => le_rfl) _
    (.of_forall fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ c => by
      cases c
      · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
      · exact .pure _ 1)

end Cslib.Crypto.AIROM.SaltedOTExt
