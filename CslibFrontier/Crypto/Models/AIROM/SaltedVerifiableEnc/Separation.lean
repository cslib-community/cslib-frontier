/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.Games
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformPi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unsalted Preprocessing Attacks and Salted-vs-Unsalted Separation

This module establishes two concrete salted-vs-unsalted separations for salted random-oracle
verifiable encryption (`CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc`), showing that
per-instance salting is necessary for both secrecy and soundness against preprocessing:

1. **Secrecy separation (`salted_vs_unsalted_venc_secrecy_separation`)**: at `q = 2`, `G = ZMod 2`,
   `g = 1`, `kappa = 1`, `Lbl = Unit`, `S = 8`, `T = 0`, the zero-query preprocessing distinguisher
   `unsaltedVEncSecAdversary` stores all 8 single-bit encryption masks
   `(H ((), .enc pkT eph (eph * pkT) () 0 b)).1` and achieves exact advantage `1 / 2` in `IND$-CPA`
   and `1` in left-vs-right `IND-CPA` when `Salt = Unit`. With `Salt = BitString 12`, every
   `(8, 0)`-`AI-ROM` adversary achieves advantage strictly below `1 / 4` in both games.
2. **Soundness separation (`salted_vs_unsalted_venc_soundness_separation`)**: at `q = 2`,
   `G = ZMod 2`, `g = 1`, `kappa = 4`, `Lbl = Fin 32`, `S = 26`, `T = 0`, the zero-query
   preprocessing forger `unsaltedVEncSoundAdversary` grinds over the 32 labels during preprocessing
   to find a cheating commitment on `stmt = 1` that hashes to challenge `(0, fun _ => false)` while
   decrypting to `none` in every slot, winning `saltedVEncSoundGame` with probability at least
   `3 / 5` when `Salt = Unit`. With `Salt = BitString 16`, every `(26, 0)`-`AI-ROM` adversary wins
   with probability strictly below `1 / 4`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.unsaltedVEncSecAdversary`: zero-query unsalted secrecy
  preprocessing adversary (`S = 8`).
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.unsaltedVEncSoundAdversary`: zero-query unsalted
  soundness preprocessing adversary (`S = 26`).

## Main results

* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.advantage_unsaltedVEncSec_realRand_eq`: exact unsalted
  `IND$-CPA` advantage `1 / 2`.
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.advantage_unsaltedVEncSec_lr_eq`: exact unsalted
  `IND-CPA` advantage `1`.
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.salted_vs_unsalted_venc_secrecy_separation`: concrete
  salted-vs-unsalted secrecy separation (`1 / 2` and `1` unsalted vs `< 1 / 4` salted).
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.succProb_unsaltedVEncSound_ge`: unsalted soundness-break
  probability at least `3 / 5`.
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.salted_vs_unsalted_venc_soundness_separation`: concrete
  salted-vs-unsalted soundness separation (`>= 3 / 5` unsalted vs `< 1 / 4` salted).
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableEnc

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Unsalted Secrecy Table Attack (`q = 2, kappa = 1, S = 8, T = 0`) -/

section SecrecyAttack

private theorem zmod2_smul_one (x : ZMod 2) : x • (1 : ZMod 2) = x := by
  rw [smul_eq_mul, mul_one]

private theorem injective_smul_one_2 : Function.Injective (fun k : ZMod 2 => k • (1 : ZMod 2)) := by
  intro x y h
  simpa only [zmod2_smul_one] using h

private noncomputable def secTableEnc : (ZMod 2 × ZMod 2 × Bool → ZMod 2) ↪ BitString 8 :=
  Cslib.BitString.fintypeEncodingOfCardLe (ZMod 2 × ZMod 2 × Bool → ZMod 2) (S := 8) (by
    simp [Fintype.card_prod, ZMod.card])

private noncomputable def secMaskTable
    (H : VEncDomain Unit (ZMod 2) Unit 2 1 → VEncRange 2 1) :
    ZMod 2 × ZMod 2 × Bool → ZMod 2 :=
  fun (pkT, eph, b) => (H ((), .enc pkT eph (eph * pkT) () 0 b)).1

/-- Zero-query `8`-bit preprocessing adversary against unsalted (`Salt = Unit`) verifiable
encryption at `q = 2, G = ZMod 2, g = 1, kappa = 1, Lbl = Unit`. -/
public noncomputable def unsaltedVEncSecAdversary {Req : Type} (req : Req) :
    VEncAdversary Unit (ZMod 2) Unit (ZMod 2) Req 2 1 8 where
  preprocess H := secTableEnc (secMaskTable H)
  online σ
    | ⟨_, pkT, none⟩ => pure (.challenge req pkT)
    | ⟨_, _, some (pkT, ct)⟩ =>
      let tbl := Function.invFun secTableEnc σ
      let m0 := tbl (pkT, (ct.left 0).eph, false)
      let m1 := tbl (pkT, (ct.right 0).eph, true)
      pure (.guess (decide (((ct.left 0).body - m0) + ((ct.right 0).body - m1) = 0)))

/-- `unsaltedVEncSecAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedVEncSecAdversary {Req : Type} (req : Req) :
    (unsaltedVEncSecAdversary req).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedVEncSecAdversary]
    rcases c with ⟨_, _, ch⟩
    cases ch with
    | none => exact OracleComp.IsCostBounded.pure _ 0
    | some _ => exact OracleComp.IsCostBounded.pure _ 0

private theorem succProb_unsaltedVEncSec_real_eq {Req : Type}
    (selWitness : Req → ZMod 2) (req : Req) :
    (Game.succProbability (airomGame
      (saltedVEncRealExp (Salt := Unit) (Lbl := Unit) (1 : ZMod 2) (fun _ => ()) selWitness)
      (unsaltedVEncSecAdversary req)) : ℝ) =
      if selWitness req = 0 then 1 else 0 := by
  have hinv (H : VEncDomain Unit (ZMod 2) Unit 2 1 → VEncRange 2 1) :
      Function.invFun secTableEnc (secTableEnc (secMaskTable H)) = secMaskTable H :=
    Function.leftInverse_invFun secTableEnc.injective (secMaskTable H)
  have hloop (H : VEncDomain Unit (ZMod 2) Unit 2 1 → VEncRange 2 1) (u : Unit) (skT : ZMod 2)
      (w0 r0 r1 : Fin 1 → ZMod 2) :
      Pr[(saltedVEncRealLoop (1 : ZMod 2) (fun _ => ()) selWitness u skT w0 r0 r1
        ((unsaltedVEncSecAdversary req).online (secTableEnc (secMaskTable H)))).run
          fun d => pure (H d)] =
        if selWitness req = 0 then 1 else 0 := by
    cases u
    have hz2 : ∀ z : ZMod 2, z + z = 0 := by decide
    simp only [saltedVEncRealLoop, unsaltedVEncSecAdversary, run_bind, run_queryFin, run_pure,
      pure_bind, hinv, secMaskTable, smul_eq_mul, ProbComp.eval_pure, PMF.pure_apply]
    by_cases hw : selWitness req = 0
    · simp [hw, hz2]
    · simp [hw]
  have hinner (H : VEncDomain Unit (ZMod 2) Unit 2 1 → VEncRange 2 1) :
      Pr[(saltedVEncRealExp (1 : ZMod 2) (fun _ => ()) selWitness
        ((unsaltedVEncSecAdversary req).online (secTableEnc (secMaskTable H)))).run
          fun d => pure (H d)] =
        if selWitness req = 0 then 1 else 0 := by
    simp only [saltedVEncRealExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, hloop H, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  rw [Game.coe_succProbability, airomGame, Probability.PMF.bind_apply_toReal]
  have hcongr : ∑ H, (uniformOracle (VEncDomain Unit (ZMod 2) Unit 2 1) (VEncRange 2 1) H).toReal *
        Pr[(saltedVEncRealExp (1 : ZMod 2) (fun _ => ()) selWitness
          ((unsaltedVEncSecAdversary req).online (secTableEnc (secMaskTable H)))).run
            fun d => pure (H d)] =
      ∑ H, (uniformOracle (VEncDomain Unit (ZMod 2) Unit 2 1) (VEncRange 2 1) H).toReal *
        (if selWitness req = 0 then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun H _ => by rw [hinner H]
  exact hcongr.trans (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])

/-- **Unsalted `IND$-CPA` Break.** Exact advantage `1 / 2` with `S = 8` advice bits and `T = 0`
random-oracle queries. -/
public theorem advantage_unsaltedVEncSec_realRand_eq :
    (Game.advantage
      (saltedVEncRealGame (Salt := Unit) (Lbl := Unit) (1 : ZMod 2)
        (unsaltedVEncSecAdversary ((), (0 : ZMod 2))))
      (saltedVEncRandGame (Salt := Unit) (Lbl := Unit) (1 : ZMod 2)
        (unsaltedVEncSecAdversary ((), (0 : ZMod 2)))) : ℝ) = 1 / 2 := by
  let A := unsaltedVEncSecAdversary ((), (0 : ZMod 2))
  have hreal : (Game.succProbability (saltedVEncRealGame (1 : ZMod 2) A) : ℝ) = 1 := by
    simpa only [saltedVEncRealGame, ↓reduceIte] using
      succProb_unsaltedVEncSec_real_eq Prod.snd ((), (0 : ZMod 2))
  have hrand : (Game.succProbability (saltedVEncRandGame (1 : ZMod 2) A) : ℝ) = 1 / 2 := by
    have hloop (H : VEncDomain Unit (ZMod 2) Unit 2 1 → VEncRange 2 1) (u : Unit) (skT : ZMod 2)
        (r0 r1 : Fin 1 → ZMod 2) :
        ProbComp.eval ((saltedVEncRandLoop (1 : ZMod 2) u skT r0 r1
          (A.online (A.preprocess H))).run fun d => pure (H d)) true = 2⁻¹ := by
      unfold saltedVEncRandLoop
      dsimp only [A, unsaltedVEncSecAdversary]
      simp only [run_bind, run_sample, run_pure, pure_bind, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure]
      let tbl := Function.invFun secTableEnc (secTableEnc (secMaskTable H))
      let m0 := tbl (skT • (1 : ZMod 2), r0 0 • (1 : ZMod 2), false)
      let m1 := tbl (skT • (1 : ZMod 2), r1 0 • (1 : ZMod 2), true)
      change ((PMF.uniformOfFintype (Fin 1 → ZMod 2)).bind fun u0 =>
        (PMF.uniformOfFintype (Fin 1 → ZMod 2)).bind fun u1 =>
          PMF.pure (decide (u0 0 - m0 + (u1 0 - m1) = 0))) true = 2⁻¹
      have hinner_u0 (u0 : Fin 1 → ZMod 2) :
          ((PMF.uniformOfFintype (Fin 1 → ZMod 2)).bind fun u1 =>
            PMF.pure (decide (u0 0 - m0 + (u1 0 - m1) = 0))) true = 2⁻¹ := by
        let target : ZMod 2 := m1 - (u0 0 - m0)
        have heq : (fun u1 : Fin 1 → ZMod 2 => PMF.pure (decide (u0 0 - m0 + (u1 0 - m1) = 0))) =
            fun u1 => PMF.pure (decide (target = u1 0)) := funext fun u1 =>
          congrArg PMF.pure (decide_eq_decide.mpr (by
            dsimp only [target]
            constructor
            · intro h
              linear_combination -h
            · intro h
              linear_combination -h))
        rw [heq]
        simpa only [ZMod.card, Nat.cast_ofNat] using
          Probability.PMF.eval_uniformOfFintype_pi_eq_const (ι := Fin 1) (α := ZMod 2) 0 target
      rw [PMF.bind_apply]
      simp_rw [hinner_u0]
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have hinner (H : VEncDomain Unit (ZMod 2) Unit 2 1 → VEncRange 2 1) :
        ProbComp.eval ((saltedVEncRandExp (1 : ZMod 2) (A.online (A.preprocess H))).run
          fun d => pure (H d)) true = 2⁻¹ := by
      simp only [saltedVEncRandExp, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
        PMF.bind_apply, hloop H, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [Game.coe_succProbability, saltedVEncRandGame, airomGame, PMF.bind_apply]
    simp_rw [hinner]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  rw [Game.coe_advantage, hreal, hrand]
  norm_num

/-- **Unsalted Left-vs-Right `IND-CPA` Break.** Exact advantage `1` with `S = 8` advice bits and
`T = 0` random-oracle queries. -/
public theorem advantage_unsaltedVEncSec_lr_eq :
    let req : VEncLRReq Unit 2 := ⟨(), 0, 1⟩
    (Game.advantage
      (saltedVEncLRGame (Salt := Unit) (Lbl := Unit) (1 : ZMod 2) false
        (unsaltedVEncSecAdversary req))
      (saltedVEncLRGame (Salt := Unit) (Lbl := Unit) (1 : ZMod 2) true
        (unsaltedVEncSecAdversary req)) : ℝ) = 1 := by
  intro req
  have hlbl : (VEncLRReq.lbl : VEncLRReq Unit 2 → Unit) = fun _ => () := funext fun _ => rfl
  have hLexp : saltedVEncLRExp (Salt := Unit) (Lbl := Unit) (State := ZMod 2) (q := 2) (κ := 1)
      (1 : ZMod 2) false = saltedVEncRealExp (1 : ZMod 2) (fun _ => ()) VEncLRReq.left :=
    funext fun _ => by simp only [saltedVEncLRExp, Bool.false_eq_true, ↓reduceIte, hlbl]
  have hRexp : saltedVEncLRExp (Salt := Unit) (Lbl := Unit) (State := ZMod 2) (q := 2) (κ := 1)
      (1 : ZMod 2) true = saltedVEncRealExp (1 : ZMod 2) (fun _ => ()) VEncLRReq.right :=
    funext fun _ => by simp only [saltedVEncLRExp, ↓reduceIte, hlbl]
  have hL : (Game.succProbability (saltedVEncLRGame (1 : ZMod 2) false
      (unsaltedVEncSecAdversary req)) : ℝ) = 1 := by
    simpa only [saltedVEncLRGame, hLexp, ↓reduceIte, req] using
      succProb_unsaltedVEncSec_real_eq VEncLRReq.left req
  have hR : (Game.succProbability (saltedVEncLRGame (1 : ZMod 2) true
      (unsaltedVEncSecAdversary req)) : ℝ) = 0 := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simpa only [saltedVEncLRGame, hRexp, ↓reduceIte, h10, req] using
      succProb_unsaltedVEncSec_real_eq VEncLRReq.right req
  rw [Game.coe_advantage, hL, hR]
  norm_num

/-- **Salted vs. Unsalted Secrecy Separation Witness.**
At `q = 2, G = ZMod 2, g = 1, kappa = 1, Lbl = Unit, S = 8, T = 0`: unsalted achieves exact
advantage `1 / 2` (`IND$-CPA`) and `1` (`IND-CPA`), whereas every `(8, 0)`-`AI-ROM` adversary
against `Salt = BitString 12` achieves advantage strictly below `1 / 4` in both games. -/
public theorem salted_vs_unsalted_venc_secrecy_separation :
    ((unsaltedVEncSecAdversary ((), (0 : ZMod 2))).IsQueryBounded 0 ∧
      (Game.advantage
        (saltedVEncRealGame (Salt := Unit) (Lbl := Unit) (1 : ZMod 2)
          (unsaltedVEncSecAdversary ((), (0 : ZMod 2))))
        (saltedVEncRandGame (Salt := Unit) (Lbl := Unit) (1 : ZMod 2)
          (unsaltedVEncSecAdversary ((), (0 : ZMod 2)))) : ℝ) = 1 / 2 ∧
      (Game.advantage
        (saltedVEncLRGame (Salt := Unit) (Lbl := Unit) (1 : ZMod 2) false
          (unsaltedVEncSecAdversary (⟨(), 0, 1⟩ : VEncLRReq Unit 2)))
        (saltedVEncLRGame (Salt := Unit) (Lbl := Unit) (1 : ZMod 2) true
          (unsaltedVEncSecAdversary (⟨(), 0, 1⟩ : VEncLRReq Unit 2))) : ℝ) = 1) ∧
    (∀ {State : Type}
      (A : VEncAdversary (BitString 12) (ZMod 2) Unit State (Unit × ZMod 2) 2 1 8),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedVEncRealGame (1 : ZMod 2) A)
        (saltedVEncRandGame (1 : ZMod 2) A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : VEncAdversary (BitString 12) (ZMod 2) Unit State (VEncLRReq Unit 2) 2 1 8),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedVEncLRGame (1 : ZMod 2) false A)
        (saltedVEncLRGame (1 : ZMod 2) true A) : ℝ) < 1 / 4) := by
  have haux {adv : ℝ}
      (h : adv ≤ (1024 : ℝ) / ((Fintype.card (BitString 12) : ℝ) * (2 : ℝ) ^ 2) +
        2 * (1 - Real.exp (-(Real.log 2 * ((8 : ℝ) + 4) * (2 : ℝ) / (1024 : ℝ)))) +
        (2 : ℝ) ^ (-(4 : ℝ))) : adv < 1 / 4 := by
    have hSalt : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
    have hlin := Real.add_one_le_exp (-(Real.log 2 * ((8 : ℝ) + 4) * (2 : ℝ) / (1024 : ℝ)))
    have hlog : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, h2pow] at h
    linarith
  refine ⟨⟨isQueryBounded_unsaltedVEncSecAdversary _, advantage_unsaltedVEncSec_realRand_eq,
    advantage_unsaltedVEncSec_lr_eq⟩, ?_, ?_⟩
  · intro State A hA
    have h := airom_saltedVEncRealRand_of_cdh_le (1 : ZMod 2) injective_smul_one_2 A hA (P := 1024)
      (by norm_num) (slack := 4) (by norm_num) (ε := 1) fun _ _ =>
        NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.cast_ofNat] at h
    exact haux h
  · intro State A hA
    have h := airom_saltedVEncLR_of_cdh_le (1 : ZMod 2) injective_smul_one_2 A hA (P := 1024)
      (by norm_num) (slack := 4) (by norm_num) (ε := 1) fun _ _ =>
        NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.cast_ofNat] at h
    exact haux h

end SecrecyAttack

/-! ### Unsalted Soundness Grinding Attack (`q = 2, kappa = 4, Lbl = Fin 32, S = 26, T = 0`) -/

section SoundnessAttack

private def cheatCt (m0 m1 : Fin 4 → ZMod 2) : VEncCiphertext (ZMod 2) 2 4 where
  left i := ⟨0, m0 i⟩
  right i := ⟨0, m1 i⟩

private def cheatCom (m0 m1 : Fin 4 → ZMod 2) : VEncCommit (ZMod 2) 2 4 where
  schnorrCom := 0
  shareImg _ := 0
  ct := cheatCt m0 m1

private def cheatProof : VEncProof (ZMod 2) 2 4 where
  schnorrCom := 0
  shareImg _ := 0
  resp := ⟨0, fun _ => 0, fun _ => 0⟩

private def encM0 (H : VEncDomain Unit (ZMod 2) (Fin 32) 2 4 → VEncRange 2 4)
    (pkT : ZMod 2) (lbl : Fin 32) : Fin 4 → ZMod 2 :=
  fun i => (H ((), .enc pkT 0 0 lbl i false)).1

private def encM1 (H : VEncDomain Unit (ZMod 2) (Fin 32) 2 4 → VEncRange 2 4)
    (pkT : ZMod 2) (lbl : Fin 32) : Fin 4 → ZMod 2 :=
  fun i => (H ((), .enc pkT 0 0 lbl i true)).1

private abbrev CheatEntry := Fin 32 × (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)

private noncomputable def cheatTableEnc : (ZMod 2 → CheatEntry) ↪ BitString 26 :=
  Cslib.BitString.fintypeEncodingOfCardLe (ZMod 2 → CheatEntry) (S := 26) (by
    simp [CheatEntry, Fintype.card_prod, ZMod.card])

private noncomputable def cheatTable
    (H : VEncDomain Unit (ZMod 2) (Fin 32) 2 4 → VEncRange 2 4) : ZMod 2 → CheatEntry :=
  open scoped Classical in
  fun pkT =>
    let lbl :=
      if h : ∃ l : Fin 32,
          H ((), .proof pkT l 1 (cheatCom (encM0 H pkT l) (encM1 H pkT l))) = (0, fun _ => false)
      then h.choose else 0
    (lbl, encM0 H pkT lbl, encM1 H pkT lbl)

/-- Zero-query `26`-bit preprocessing soundness forger against unsalted (`Salt = Unit`) verifiable
encryption at `q = 2, G = ZMod 2, g = 1, kappa = 4, Lbl = Fin 32`. -/
public noncomputable def unsaltedVEncSoundAdversary :
    VEncSoundAdversary Unit (ZMod 2) (Fin 32) 2 4 26 where
  preprocess H := cheatTableEnc (cheatTable H)
  online σ inp :=
    let (lbl, m0, m1) := Function.invFun cheatTableEnc σ inp.pkT
    pure ⟨lbl, 1, cheatCt m0 m1, cheatProof⟩

/-- `unsaltedVEncSoundAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedVEncSoundAdversary :
    unsaltedVEncSoundAdversary.IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => OracleComp.IsCostBounded.pure _ 0

private abbrev SoundDom := VEncDomain Unit (ZMod 2) (Fin 32) 2 4

private structure SoundEncDom where
  pkT : ZMod 2
  eph : ZMod 2
  dh : ZMod 2
  lbl : Fin 32
  slot : Fin 4
  br : Bool
deriving DecidableEq

private instance : Fintype SoundEncDom :=
  Fintype.ofEquiv ((ZMod 2 × ZMod 2 × ZMod 2) × (Fin 32 × Fin 4 × Bool))
    ⟨fun | ((pkT, eph, dh), (lbl, slot, br)) => ⟨pkT, eph, dh, lbl, slot, br⟩,
      fun x => ((x.pkT, x.eph, x.dh), (x.lbl, x.slot, x.br)), fun _ => rfl, fun _ => rfl⟩

private structure SoundProofDom where
  pkT : ZMod 2
  lbl : Fin 32
  stmt : ZMod 2
  com : VEncCommit (ZMod 2) 2 4
deriving DecidableEq

private instance : Fintype SoundProofDom :=
  Fintype.ofEquiv ((ZMod 2 × Fin 32) × (ZMod 2 × VEncCommit (ZMod 2) 2 4))
    ⟨fun | ((pkT, lbl), (stmt, com)) => ⟨pkT, lbl, stmt, com⟩,
      fun x => ((x.pkT, x.lbl), (x.stmt, x.com)), fun _ => rfl, fun _ => rfl⟩

private def hasCheatLbl (H : SoundDom → VEncRange 2 4) (skT : ZMod 2) : Prop :=
  ∃ l : Fin 32, H ((), .proof (skT • (1 : ZMod 2)) l 1
    (cheatCom (encM0 H (skT • (1 : ZMod 2)) l) (encM1 H (skT • (1 : ZMod 2)) l))) =
      (0, fun _ => false)

private def soundProdEquiv :
    (SoundEncDom → VEncRange 2 4) × (SoundProofDom → VEncRange 2 4) ≃
      (SoundDom → VEncRange 2 4) where
  toFun
    | (fE, fP) => fun
      | ((), .enc pkT eph dh lbl i b) => fE ⟨pkT, eph, dh, lbl, i, b⟩
      | ((), .proof pkT lbl stmt com) => fP ⟨pkT, lbl, stmt, com⟩
  invFun H :=
    (fun x => H ((), .enc x.pkT x.eph x.dh x.lbl x.slot x.br),
     fun x => H ((), .proof x.pkT x.lbl x.stmt x.com))
  left_inv
    | (_, _) => rfl
  right_inv _ := funext fun
    | ((), .enc _ _ _ _ _ _) => rfl
    | ((), .proof _ _ _ _) => rfl

open scoped Classical in
private theorem prob_exists_cheat_lbl_eq (skT : ZMod 2) :
    ∑ H : SoundDom → VEncRange 2 4,
      (uniformOracle SoundDom (VEncRange 2 4) H).toReal *
        (if hasCheatLbl H skT then (1 : ℝ) else 0) =
      1 - (1 - 1 / (32 : ℝ)) ^ 32 := by
  have hmap : (PMF.uniformOfFintype
      ((SoundEncDom → VEncRange 2 4) × (SoundProofDom → VEncRange 2 4))).map soundProdEquiv =
      uniformOracle SoundDom (VEncRange 2 4) := by
    simpa only [uniformOracle] using Probability.PMF.uniformOfFintype_map_equiv soundProdEquiv
  rw [← hmap, Probability.PMF.sum_map_mul, Fintype.sum_prod_type]
  have hinner (fE : SoundEncDom → VEncRange 2 4) :
      ∑ fP : SoundProofDom → VEncRange 2 4,
        (uniformOracle SoundProofDom (VEncRange 2 4) fP).toReal *
          (if hasCheatLbl (soundProdEquiv (fE, fP)) skT then (1 : ℝ) else 0) =
        1 - (1 - 1 / (32 : ℝ)) ^ 32 := by
    let emb : Fin 32 ↪ SoundProofDom :=
      ⟨fun l => ⟨skT • (1 : ZMod 2), l, 1,
          cheatCom (fun i => (fE ⟨skT • (1 : ZMod 2), 0, 0, l, i, false⟩).1)
            (fun i => (fE ⟨skT • (1 : ZMod 2), 0, 0, l, i, true⟩).1)⟩,
        fun _ _ h => congrArg SoundProofDom.lbl h⟩
    have hcardR : Fintype.card (VEncRange 2 4) = 32 := by
      simp [VEncRange, BitString, Fintype.card_prod, ZMod.card]
    have hq := prob_uniformOracle_exists_eq (R := VEncRange 2 4) emb
      ((0 : ZMod 2), fun _ : Fin 4 => false)
    rw [hcardR, Fintype.card_fin, Nat.cast_ofNat] at hq
    refine Eq.trans ?_ hq
    exact Finset.sum_congr rfl fun fP _ =>
      congrArg₂ (· * ·)
        (by simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal])
        (by
          by_cases h : ∃ l : Fin 32, fP (emb l) = (0, fun _ => false)
          · exact (ite_eq_left h).trans (ite_eq_left h).symm
          · exact (ite_eq_right h).trans (ite_eq_right h).symm)
  have hsplit (fE : SoundEncDom → VEncRange 2 4) (fP : SoundProofDom → VEncRange 2 4) :
      (PMF.uniformOfFintype ((SoundEncDom → VEncRange 2 4) × (SoundProofDom → VEncRange 2 4))
        (fE, fP)).toReal =
      (uniformOracle SoundEncDom (VEncRange 2 4) fE).toReal *
        (uniformOracle SoundProofDom (VEncRange 2 4) fP).toReal := by
    simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_prod,
      Nat.cast_mul, mul_inv]
  simp_rw [hsplit, mul_assoc, ← Finset.mul_sum, hinner, ← Finset.sum_mul,
    Probability.PMF.sum_toReal, one_mul]

open scoped Classical in
/-- **Unsalted Soundness Break.** `unsaltedVEncSoundAdversary` breaks soundness of the unsalted
(`Salt = Unit`) verifiable encryption scheme with probability at least `3 / 5` using `S = 26`
advice bits and `T = 0` online random-oracle queries. -/
public theorem succProb_unsaltedVEncSound_ge :
    (3 / 5 : ℝ) ≤
      (Game.succProbability (saltedVEncSoundGame (Salt := Unit) (Lbl := Fin 32) (1 : ZMod 2)
        unsaltedVEncSoundAdversary) : ℝ) := by
  have hinv (H : SoundDom → VEncRange 2 4) :
      Function.invFun cheatTableEnc (cheatTableEnc (cheatTable H)) = cheatTable H :=
    Function.leftInverse_invFun cheatTableEnc.injective (cheatTable H)
  rw [Game.coe_succProbability, saltedVEncSoundGame, airomGame, Probability.PMF.bind_apply_toReal]
  have hge_pt (H : SoundDom → VEncRange 2 4) :
      (2 : ℝ)⁻¹ * ∑ skT : ZMod 2, (if hasCheatLbl H skT then (1 : ℝ) else 0) ≤
      Pr[(saltedVEncSoundExp (1 : ZMod 2)
        (unsaltedVEncSoundAdversary.online (cheatTableEnc (cheatTable H)))).run
          fun d => pure (H d)] := by
    simp only [saltedVEncSoundExp, unsaltedVEncSoundAdversary, run_bind, run_sample, run_query,
      run_queryFin, run_pure, pure_bind, hinv, ProbComp.probability_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, Fintype.sum_unique, Probability.PMF.uniformOfFintype_apply_toReal,
      Fintype.card_unique, Nat.cast_one, inv_one, one_mul, ZMod.card, Nat.cast_ofNat,
      ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun skT _ => ?_) (by positivity)
    by_cases hex : hasCheatLbl H skT
    · rw [ite_eq_left hex]
      have hex' : ∃ l : Fin 32, H ((), .proof (skT • (1 : ZMod 2)) l 1
          (cheatCom (encM0 H (skT • (1 : ZMod 2)) l) (encM1 H (skT • (1 : ZMod 2)) l))) =
            (0, fun _ => false) := hex
      simp only [cheatTable, dite_eq_left hex', cheatProof]
      have hcom : (⟨0, fun _ => 0, cheatCt (encM0 H (skT • (1 : ZMod 2)) hex'.choose)
          (encM1 H (skT • (1 : ZMod 2)) hex'.choose)⟩ : VEncCommit (ZMod 2) 2 4) =
          cheatCom (encM0 H (skT • (1 : ZMod 2)) hex'.choose)
            (encM1 H (skT • (1 : ZMod 2)) hex'.choose) := rfl
      rw [hcom, hex'.choose_spec]
      simp [cheatCom, cheatCt, encM0, encM1]
    · rw [ite_eq_right hex]
      exact ENNReal.toReal_nonneg
  have hlhs : ∑ H : SoundDom → VEncRange 2 4, (uniformOracle SoundDom (VEncRange 2 4) H).toReal *
        ((2 : ℝ)⁻¹ * ∑ skT : ZMod 2, if hasCheatLbl H skT then (1 : ℝ) else 0) =
      1 - (1 - 1 / (32 : ℝ)) ^ 32 := by
    have hswap : ∑ H : SoundDom → VEncRange 2 4, (uniformOracle SoundDom (VEncRange 2 4) H).toReal *
          ((2 : ℝ)⁻¹ * ∑ skT : ZMod 2, if hasCheatLbl H skT then (1 : ℝ) else 0) =
        (2 : ℝ)⁻¹ * ∑ skT : ZMod 2, ∑ H : SoundDom → VEncRange 2 4,
          (uniformOracle SoundDom (VEncRange 2 4) H).toReal *
            (if hasCheatLbl H skT then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun H _ => by rw [mul_left_comm, Finset.mul_sum]
    rw [hswap]
    simp_rw [prob_exists_cheat_lbl_eq, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      Nat.cast_ofNat]
    ring
  refine le_trans ?_ (Finset.sum_le_sum fun H _ =>
    mul_le_mul_of_nonneg_left (hge_pt H) ENNReal.toReal_nonneg)
  rw [hlhs]
  have h25 : (1 - 1 / (32 : ℝ)) ^ 32 ≤ 2 / 5 := by
    simpa only [Nat.cast_ofNat] using one_sub_inv_pow_le_two_fifths (n := 32) (by norm_num)
  linarith

/-- **Salted vs. Unsalted Soundness Separation Witness.**
At `q = 2, G = ZMod 2, g = 1, kappa = 4, Lbl = Fin 32, S = 26, T = 0`: unsalted soundness is
broken with probability at least `3 / 5` (`> 1 / 2`), whereas every `(26, 0)`-`AI-ROM` adversary
against `Salt = BitString 16` wins with probability strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_venc_soundness_separation :
    (unsaltedVEncSoundAdversary.IsQueryBounded 0 ∧
      (3 / 5 : ℝ) ≤ (Game.succProbability
        (saltedVEncSoundGame (Salt := Unit) (Lbl := Fin 32) (1 : ZMod 2)
          unsaltedVEncSoundAdversary) : ℝ)) ∧
    (∀ (A : VEncSoundAdversary (BitString 16) (ZMod 2) (Fin 32) 2 4 26),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedVEncSoundGame (1 : ZMod 2) A) : ℝ) < 1 / 4) := by
  refine ⟨⟨isQueryBounded_unsaltedVEncSoundAdversary, succProb_unsaltedVEncSound_ge⟩, ?_⟩
  intro A hA
  have hreg : ((26 : ℝ) + 5) * ((0 + 2 * 4 + 1 : ℕ) : ℝ) ≤ (1024 : ℝ) := by norm_num
  have h := airom_saltedVEncSound_le_two (1 : ZMod 2) injective_smul_one_2 A hA
    (P := 1024) (slack := 5) (by norm_num) hreg
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, h2pow] at h
  norm_num at h ⊢
  linarith

end SoundnessAttack

end Cslib.Crypto.AIROM.SaltedVerifiableEnc
