/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Soundness
public import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.ZeroKnowledge
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Unsalted Preprocessing Attacks and Salted-vs-Unsalted Separation for Fiat-Shamir NIZK

This module gives a concrete complete, special-sound, `SpecialHVZK`, commitment-unpredictable
Sigma protocol `xorSigma k` (`Stmt = Bool`, `Com = Chal = Resp = Rnd = BitString k`) and proves
that salting is necessary against large preprocessing advice for **both** soundness and zero
knowledge:

* **Unsalted soundness break (`Salt = Unit`, `S = k`, `T = 0`)**: an offline-precomputed challenge
  collision yields an accepting proof of `false` with zero online RO queries with probability
  `1 - (1 - 1 / 2 ^ k) ^ (2 ^ k) >= 3 / 5`, whereas salting with `Salt = BitString 16` keeps all
  `(6, 1)`-`AI-ROM` provers below `1 / 4`.
* **Unsalted zero-knowledge break (`Salt = Unit`, `q = 1`, `T = 0`)**: when `|(BitString k ->
  BitString k)| <= 2 ^ S`, storing the unsalted challenge table in `S` advice bits distinguishes
  real proofs from simulated proofs with exact advantage `1 - 1 / 2 ^ k` (`31 / 32` at `k = 5,
  S = 160`), whereas salting with `Salt = BitString 24` keeps all `(160, 1)`-`AI-ROM`
  distinguishers below `1 / 4`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedNIZK.xorSigma`, `Cslib.Crypto.AIROM.SaltedNIZK.xorSim`: concrete
  XOR-mask Sigma protocol and its `SpecialHVZK` simulator.
* `Cslib.Crypto.AIROM.SaltedNIZK.unsaltedNizkSoundAdversary`,
  `Cslib.Crypto.AIROM.SaltedNIZK.unsaltedNizkZkAdversary`: zero-RO-query unsalted preprocessing
  adversaries.

## Main results

* `Cslib.Crypto.AIROM.SaltedNIZK.salted_vs_unsalted_nizkSound_separation`: concrete soundness
  separation (`>= 3 / 5` unsalted at `T = 0` vs `< 1 / 4` salted at `T = 0` and `T = 1`).
* `Cslib.Crypto.AIROM.SaltedNIZK.salted_vs_unsalted_nizkZk_separation`: concrete zero-knowledge
  separation (`= 31 / 32` unsalted at `T = 0` vs `< 1 / 4` salted at `T = 0` and `T = 1`).
-/

namespace Cslib.Crypto.AIROM.SaltedNIZK

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Concrete XOR-Mask Sigma Protocol -/

/-- Concrete Sigma protocol on `BitString k` (`Stmt = Bool`, `Wit = Unit`, `Com = Chal = Resp = Rnd
= BitString k`): `rel x _ := x = true`, `commit _ _ rho := rho`, `respond _ _ rho c := rho + c`,
and `verify x com c resp := decide (resp = com + c) && (x || decide (c = 0))`. -/
@[expose] public def xorSigma (k : ℕ) :
    SigmaProtocol Bool Unit (BitString k) (BitString k) (BitString k) (BitString k) where
  rel x _ := x = true
  commit _ _ ρ := ρ
  respond _ _ ρ c := ρ + c
  verify x com c resp := decide (resp = com + c) && (x || decide (c = fun _ => false))

/-- Witness-free `SpecialHVZK` simulator for `xorSigma k`. -/
@[expose] public noncomputable def xorSim (k : ℕ) (_ : Bool) (c : BitString k) :
    ProbComp (BitString k × BitString k) := do
  let ρ ← $ᵗ BitString k
  return (ρ, ρ + c)

/-- `xorSigma k` is perfectly complete. -/
public theorem xorSigma_isComplete (k : ℕ) : (xorSigma k).IsComplete := by
  intro x w ρ c h
  simp only [xorSigma] at h ⊢
  simp [h]

/-- `xorSigma k` has unique bad challenge `0` on the false statement `false`. -/
public theorem xorSigma_uniqueBadChallenge (k : ℕ) :
    (xorSigma k).UniqueBadChallenge {x | x = true} fun _ _ => fun _ => false := by
  intro x com c resp hx h
  simp only [Set.mem_ofPred_eq, Bool.not_eq_true] at hx
  simp only [xorSigma, hx, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- `xorSim k` satisfies `SpecialHVZK` for `xorSigma k`. -/
public theorem xorSigma_specialHVZK (k : ℕ) : (xorSigma k).SpecialHVZK (xorSim k) := by
  intro x w c _
  dsimp only [xorSigma, xorSim]
  rw [ProbComp.eval_bind, ProbComp.eval_uniform, ← PMF.bind_pure_comp]
  rfl

/-- `xorSigma k` has `1 / 2 ^ k`-unpredictable commitments. -/
public theorem xorSigma_unpredictableCommitments (k : ℕ) :
    (xorSigma k).UnpredictableCommitments (((Fintype.card (BitString k) : ℝ≥0))⁻¹) := by
  intro x w com _
  dsimp only [xorSigma]
  rw [show {ρ : BitString k | ρ = com} = {com} from rfl, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, NNReal.coe_inv,
    NNReal.coe_natCast]

/-! ### Unsalted Zero-RO-Query Soundness Attack -/

private noncomputable def comEmb (k S : ℕ) (hS : k ≤ S) : BitString k ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le
    (by simpa [BitString.card] using Nat.pow_le_pow_right two_pos hS))

/-- Zero-RO-query preprocessing soundness attacker against unsalted (`Salt = Unit`) `xorSigma k`
when `k <= S`. -/
public noncomputable def unsaltedNizkSoundAdversary (k S : ℕ) (hS : k ≤ S) :
    AIROMAdversary (Unit × (Bool × BitString k)) (BitString k) S Unit
      (Bool × BitString k × BitString k) where
  preprocess H :=
    open scoped Classical in
    let com : BitString k :=
      if h : ∃ c : BitString k, H ((), (false, c)) = fun _ => false then
        Classical.choose h
      else fun _ => false
    comEmb k S hS com
  online σ _ :=
    let com := Function.invFun (comEmb k S hS) σ
    pure (false, com, com)

/-- `unsaltedNizkSoundAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedNizkSoundAdversary (k S : ℕ) (hS : k ≤ S) :
    (unsaltedNizkSoundAdversary k S hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => OracleComp.IsCostBounded.pure _ 0

/-- Exact unsalted soundness break probability `1 - (1 - 1 / 2 ^ k) ^ (2 ^ k)`. -/
public theorem succProbability_unsaltedNizkSound_eq (k S : ℕ) (hS : k ≤ S) :
    (Game.succProbability (nizkSoundGame (xorSigma k) {x | x = true}
      (unsaltedNizkSoundAdversary k S hS)) : ℝ) =
      1 - (1 - 1 / (2 ^ k : ℝ)) ^ (2 ^ k) := by
  classical
  let D := Unit × (Bool × BitString k)
  let emb : BitString k ↪ D :=
    ⟨fun c => ((), (false, c)), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2⟩
  have hrun (H : D → BitString k) :
      Pr[(nizkSoundExp (xorSigma k) {x | x = true}
        ((unsaltedNizkSoundAdversary k S hS).online
          ((unsaltedNizkSoundAdversary k S hS).preprocess H))).run fun q => pure (H q)] =
        if ∃ c : BitString k, H ((), (false, c)) = fun _ => false then (1 : ℝ) else 0 := by
    simp only [nizkSoundExp, corrHit, unsaltedNizkSoundAdversary, run_bind, run_sample, run_query,
      run_pure, pure_bind, ProbComp.probability_bind, ProbComp.eval_uniform, Finset.univ_unique,
      Finset.sum_singleton]
    rw [Function.leftInverse_invFun (comEmb k S hS).injective]
    by_cases hex : ∃ c : BitString k, H ((), (false, c)) = fun _ => false
    · have hc : H ((), (false, Classical.choose hex)) = fun _ => false := Classical.choose_spec hex
      have h0 : (Classical.choose hex : BitString k) + (fun _ : Fin k => false) =
          Classical.choose hex := add_zero _
      simp [hex, forgeWin, forgeKey, xorSigma, hc, h0]
    · have hne : H ((), (false, fun _ : Fin k => false)) ≠ fun _ => false := fun hc => hex ⟨_, hc⟩
      simp [hex, forgeWin, forgeKey, xorSigma, hne]
  have hbind := Probability.PMF.bind_apply_toReal (uniformOracle D (BitString k))
    (fun H => ProbComp.eval ((nizkSoundExp (xorSigma k) {x | x = true}
      ((unsaltedNizkSoundAdversary k S hS).online
        ((unsaltedNizkSoundAdversary k S hS).preprocess H))).run fun q => pure (H q))) true
  rw [Game.coe_succProbability, nizkSoundGame, airomGame, hbind]
  simp only [hrun]
  have hprob := prob_uniformOracle_exists_eq emb (fun _ : Fin k => false)
  rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat] at hprob
  exact (Finset.sum_congr rfl fun H _ => congrArg _ (if_congr Iff.rfl rfl rfl)).trans hprob

/-- For every `k <= S`, the unsalted zero-RO-query soundness attacker succeeds with probability at
least `3 / 5`. -/
public theorem three_fifths_le_unsaltedNizkSound (k S : ℕ) (hS : k ≤ S) :
    (3 / 5 : ℝ) ≤
      (Game.succProbability (nizkSoundGame (xorSigma k) {x | x = true}
        (unsaltedNizkSoundAdversary k S hS)) : ℝ) := by
  rw [succProbability_unsaltedNizkSound_eq k S hS]
  have hle := one_sub_inv_pow_le_two_fifths (n := 2 ^ k) (Nat.one_le_pow k 2 two_pos)
  push_cast at hle
  linarith

/-! ### Unsalted Zero-RO-Query Zero-Knowledge Attack -/

/-- Zero-RO-query preprocessing zero-knowledge distinguisher against unsalted (`Salt = Unit`)
`xorSigma k` when `|(BitString k -> BitString k)| <= 2 ^ S`. -/
public noncomputable def unsaltedNizkZkAdversary (k S : ℕ)
    (hS : Fintype.card (BitString k → BitString k) ≤ 2 ^ S) :
    NizkZkAdversary Unit Bool Unit (BitString k) (BitString k) (BitString k) Unit S where
  preprocess H := tableEmb hS fun com => H ((), (true, com))
  online σ inp :=
    match inp.2 with
    | none => pure (.prove true () ())
    | some ((), some (com, resp)) =>
      pure (.done (decide (resp = com + Function.invFun (tableEmb hS) σ com)))
    | some ((), none) => pure (.done false)

/-- `unsaltedNizkZkAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedNizkZkAdversary (k S : ℕ)
    (hS : Fintype.card (BitString k → BitString k) ≤ 2 ^ S) :
    (unsaltedNizkZkAdversary k S hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ inp => by
    dsimp only [unsaltedNizkZkAdversary]
    rcases inp with ⟨_, none | ⟨⟨⟩, none | ⟨_, _⟩⟩⟩
    · exact OracleComp.IsCostBounded.pure _ 0
    · exact OracleComp.IsCostBounded.pure _ 0
    · exact OracleComp.IsCostBounded.pure _ 0

private theorem unsaltedNizkZk_real_eq_one (k S : ℕ)
    (hS : Fintype.card (BitString k → BitString k) ≤ 2 ^ S) :
    (Game.succProbability
      (nizkZkRealGame (xorSigma k) (fun x _ => x) 1 (unsaltedNizkZkAdversary k S hS)) : ℝ) = 1 := by
  let A := unsaltedNizkZkAdversary k S hS
  have hrun (H : Unit × (Bool × BitString k) → BitString k) :
      ProbComp.eval ((nizkZkRealExp (xorSigma k) (fun x _ => x) 1 (A.online (A.preprocess H))).run
        fun q => pure (H q)) = PMF.pure true := by
    simp only [nizkZkRealExp, nizkZkRealLoop, A, unsaltedNizkZkAdversary, run_bind, run_sample,
      run_query, run_pure, pure_bind, xorSigma, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    rw [Function.leftInverse_invFun (tableEmb hS).injective]
    simp [ProbComp.eval_pure, PMF.bind_const]
  have hgame : nizkZkRealGame (xorSigma k) (fun x _ => x) 1 A = PMF.pure true := by
    rw [nizkZkRealGame, airomGame]
    simp [hrun, PMF.bind_const]
  rw [Game.coe_succProbability, hgame]
  simp

private theorem unsaltedNizkZk_sim_eq_inv (k S : ℕ)
    (hS : Fintype.card (BitString k → BitString k) ≤ 2 ^ S) :
    (Game.succProbability
      (nizkZkSimGame (fun x _ => x) (xorSim k) 1 (unsaltedNizkZkAdversary k S hS)) : ℝ) =
      1 / (2 ^ k : ℝ) := by
  let A := unsaltedNizkZkAdversary k S hS
  have hrun (H : Unit × (Bool × BitString k) → BitString k) :
      ProbComp.eval ((nizkZkSimExp (fun x _ => x) (xorSim k) 1
        (A.online (A.preprocess H))).run fun q => pure (H q)) true =
        (Fintype.card (BitString k) : ℝ≥0∞)⁻¹ := by
    simp only [nizkZkSimExp, nizkZkSimLoop, simulateState_pure, StateT.run_pure, run_pure,
      run_bind, run_sample, pure_bind, A, unsaltedNizkZkAdversary, ↓reduceIte, xorSim,
      ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_apply]
    rw [Function.leftInverse_invFun (tableEmb hS).injective]
    simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit,
      PMF.uniformOfFintype_apply, Fintype.card_unique, Nat.cast_one, inv_one, one_mul,
      Finset.mul_sum, ProbComp.eval_pure, PMF.pure_apply]
    have hsum :
        (∑ _a_1 : BitString k,
          (Fintype.card (BitString k) : ℝ≥0∞)⁻¹ * (Fintype.card (BitString k) : ℝ≥0∞)⁻¹) =
          (Fintype.card (BitString k) : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _),
        one_mul]
    simp only [Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      enter [2, a]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr (M := ℝ≥0∞) rfl fun a_1 _ => ?_) hsum
    rw [Finset.sum_eq_single (H ((), true, a_1))]
    · rw [Finset.sum_eq_single (a_1, a_1 + H ((), true, a_1))]
      · simp
      · intro i _ hne
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · intro a _ hne
      rw [Finset.sum_eq_single (a_1, a_1 + a)]
      · simp [hne]
      · intro i _ hne2
        simp [hne2]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have htrue : nizkZkSimGame (fun x _ => x) (xorSim k) 1 A true =
      (Fintype.card (BitString k) : ℝ≥0∞)⁻¹ := by
    rw [nizkZkSimGame, airomGame, PMF.bind_apply]
    simp_rw [hrun, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability, htrue, ENNReal.toReal_inv, ENNReal.toReal_natCast, BitString.card,
    Nat.cast_pow, Nat.cast_ofNat, one_div]

/-- Exact unsalted zero-knowledge distinguishing advantage `1 - 1 / 2 ^ k` at `q = 1`, `T = 0`. -/
public theorem advantage_unsaltedNizkZk_eq (k S : ℕ)
    (hS : Fintype.card (BitString k → BitString k) ≤ 2 ^ S) :
    (Game.advantage
      (nizkZkRealGame (xorSigma k) (fun x _ => x) 1 (unsaltedNizkZkAdversary k S hS))
      (nizkZkSimGame (fun x _ => x) (xorSim k) 1 (unsaltedNizkZkAdversary k S hS)) : ℝ) =
      1 - 1 / (2 ^ k : ℝ) := by
  rw [Game.coe_advantage, unsaltedNizkZk_real_eq_one k S hS, unsaltedNizkZk_sim_eq_inv k S hS,
    abs_of_nonneg]
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  linarith [one_div_le_one_div_of_le one_pos hpow |>.trans_eq one_div_one]

/-! ### Concrete Salted-vs-Unsalted Separation Witnesses -/

/-- **Concrete Soundness Separation (`xorSigma 6`, `S = 6`).** An unsalted (`Salt = Unit`)
`(6, 0)`-`AI-ROM` prover wins with probability at least `3 / 5`, whereas with `Salt = BitString 16`
every `(6, 1)`-`AI-ROM` prover wins with probability strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_nizkSound_separation :
    (∃ A : AIROMAdversary (Unit × (Bool × BitString 6)) (BitString 6) 6 Unit
        (Bool × BitString 6 × BitString 6),
      A.IsQueryBounded 0 ∧
        (3 / 5 : ℝ) ≤ (Game.succProbability (nizkSoundGame (xorSigma 6) {x | x = true} A) : ℝ)) ∧
    (∀ A : AIROMAdversary (BitString 16 × (Bool × BitString 6)) (BitString 6) 6 (BitString 16)
        (Bool × BitString 6 × BitString 6),
      A.IsQueryBounded 1 →
        (Game.succProbability (nizkSoundGame (xorSigma 6) {x | x = true} A) : ℝ) < 1 / 4) := by
  refine ⟨⟨unsaltedNizkSoundAdversary 6 6 le_rfl,
    isQueryBounded_unsaltedNizkSoundAdversary 6 6 le_rfl,
    three_fifths_le_unsaltedNizkSound 6 6 le_rfl⟩, fun A hA => ?_⟩
  have hbd := airom_nizkSound_le (xorSigma_uniqueBadChallenge 6) A hA (P := 200) (by omega)
    (slack := (4 : ℝ)) (by norm_num)
  have hlog : Real.exp (Real.log 2 * ((6 : ℝ) + 4) * ((1 + 1 : ℕ) : ℝ) / (200 : ℝ)) ≤ 2 := by
    have hle : Real.log 2 * ((6 : ℝ) + 4) * ((1 + 1 : ℕ) : ℝ) / (200 : ℝ) ≤ Real.log 2 := by
      have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    exact (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log two_pos)
  have hnonneg : (0 : ℝ) ≤ (200 : ℝ) / (Fintype.card (BitString 16) : ℝ) +
      ((1 + 1 : ℕ) : ℝ) / (Fintype.card (BitString 6) : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hlog hnonneg
  rw [BitString.card, BitString.card] at hbd hmul
  rw [Real.rpow_neg zero_le_two] at hbd
  norm_num at hbd hmul ⊢
  linarith

/-- **Concrete Zero-Knowledge Separation (`xorSigma 5`, `S = 160`, `q = 1`).** An unsalted
(`Salt = Unit`) `(160, 0)`-`AI-ROM` distinguisher achieves advantage `31 / 32`, whereas with
`Salt = BitString 24` every `(160, 1)`-`AI-ROM` distinguisher has advantage strictly below `1 / 4`.
-/
public theorem salted_vs_unsalted_nizkZk_separation {State : Type} :
    (∃ A : NizkZkAdversary Unit Bool Unit (BitString 5) (BitString 5) (BitString 5) Unit 160,
      A.IsQueryBounded 0 ∧
        (Game.advantage
          (nizkZkRealGame (xorSigma 5) (fun x _ => x) 1 A)
          (nizkZkSimGame (fun x _ => x) (xorSim 5) 1 A) : ℝ) = 31 / 32) ∧
    (∀ A : NizkZkAdversary (BitString 24) Bool Unit (BitString 5) (BitString 5) (BitString 5)
        State 160,
      A.IsQueryBounded 1 →
        (Game.advantage
          (nizkZkRealGame (xorSigma 5) (fun x _ => x) 1 A)
          (nizkZkSimGame (fun x _ => x) (xorSim 5) 1 A) : ℝ) < 1 / 4) := by
  have hS : Fintype.card (BitString 5 → BitString 5) ≤ 2 ^ 160 := by
    rw [Fintype.card_fun, BitString.card]
    norm_num
  refine ⟨⟨unsaltedNizkZkAdversary 5 160 hS, isQueryBounded_unsaltedNizkZkAdversary 5 160 hS, ?_⟩,
    fun A hA => ?_⟩
  · rw [advantage_unsaltedNizkZk_eq 5 160 hS]
    norm_num
  · have hbd := airom_nizkZk_le (q := 1) (xorSigma 5) (fun x _ => x) (fun _ _ h => h) (xorSim 5)
      (xorSigma_specialHVZK 5) (xorSigma_unpredictableCommitments 5) A hA (P := 16384)
      (by omega) (slack := (4 : ℝ)) (by norm_num)
    have hch : Nat.choose 1 2 = 0 := rfl
    rw [BitString.card, BitString.card, Real.rpow_neg zero_le_two, hch] at hbd
    refine hbd.trans_lt ?_
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    calc (16384 : ℝ) / ((2 ^ 24 : ℕ) : ℝ) +
          ((1 * ((1 + 1) * 1) + 0 : ℕ) : ℝ) * (((((2 ^ 5 : ℕ) : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) +
          2 * Real.log 2 * ((160 : ℝ) + 4) * (((1 + 1) * 1 + 1 : ℕ) : ℝ) / (16384 : ℝ) +
          ((2 : ℝ) ^ (4 : ℕ))⁻¹
        ≤ (16384 : ℝ) / ((2 ^ 24 : ℕ) : ℝ) +
          ((1 * ((1 + 1) * 1) + 0 : ℕ) : ℝ) * (((((2 ^ 5 : ℕ) : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) +
          2 * 1 * ((160 : ℝ) + 4) * (((1 + 1) * 1 + 1 : ℕ) : ℝ) / (16384 : ℝ) +
          ((2 : ℝ) ^ (4 : ℕ))⁻¹ := by gcongr
      _ < 1 / 4 := by norm_num

end Cslib.Crypto.AIROM.SaltedNIZK
