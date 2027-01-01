/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.UnsaltedAttacks
import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.AIROM
import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.AnonBFROM
import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Asymptotic
import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.TraceBFROM
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete Salted-vs-Unsalted Separation and Non-Vacuity for Salted Group Signatures

This module proves the concrete salted-vs-unsalted separation theorem
`salted_vs_unsalted_groupSig_separation` on `bitStringGroupSigSpec 4 6`, `S = 32`, and `q = 1`:

* Unsalted (`Salt = Unit`): zero-RO-query preprocessing adversaries break Left-vs-Right anonymity
  with exact advantage `1`, Real-vs-Ideal anonymity with exact advantage `1 / 2`, and adaptive
  traceability with exact probability `1`.
* Salted (`Salt = BitString 24`): every `(32, 0)`-`AI-ROM` adversary has LR anonymity advantage
  `< 1 / 4` and traceability probability `< 1 / 4` unconditionally, and every `(32, 1)`-`AI-ROM`
  adversary with `P = 8192` opener-inversion probability `<= 1 / 64` (resp. `P = 216` extraction
  probability `<= 1 / 32`) has LR anonymity advantage `< 1 / 4` (resp. traceability `< 1 / 4`).

Closed `T = 1` non-vacuity examples exercise concrete `BF-ROM`, junk-free `S = 0` pure-ROM,
concrete `AI-ROM`, and sharp asymptotic `AI-ROM` `Negligible` theorems for both anonymity and
traceability.

## Main results

* `Cslib.Crypto.AIROM.salted_vs_unsalted_groupSig_separation`
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Concrete Salted-vs-Unsalted Separation Witness -/

private theorem anon_sep_arith {T : ℕ} {ε adv : ℝ} (hT : T ≤ 1) (hε : ε ≤ 1 / 64)
    (h : adv ≤ (8192 : ℝ) /
        ((Fintype.card (BitString 24) : ℝ) * (Fintype.card (BitString 4) : ℝ)) +
      2 * ((8192 : ℝ) / ((Fintype.card (BitString 24) : ℝ) * (2 : ℝ) ^ 6)) +
      2 * ((T : ℝ) / (2 : ℝ) ^ 6) + 2 * ε +
      2 * Real.log 2 * ((32 : ℝ) + 4) * ((2 * T + 2 : ℕ) : ℝ) / (8192 : ℝ) +
      (2 : ℝ) ^ (-(4 : ℝ))) : adv < 1 / 4 := by
  have hS : Fintype.card (BitString 24) = 2 ^ 24 := BitString.card
  have hR : Fintype.card (BitString 4) = 16 := by norm_num [BitString.card]
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
  have hTreal : (T : ℝ) ≤ 1 := by exact_mod_cast hT
  have hTexp : ((2 * T + 2 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : 2 * T + 2 ≤ 4)
  have hterm : 2 * Real.log 2 * ((32 : ℝ) + 4) * ((2 * T + 2 : ℕ) : ℝ) / (8192 : ℝ) ≤
      2 * 1 * (32 + 4) * 4 / 8192 := by
    have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    gcongr
  rw [hS, hR, h2pow] at h
  norm_num at h hterm ⊢
  linarith

private theorem trace_sep_arith {ε p : ℝ} (hε : ε ≤ 1 / 32)
    (h : p ≤ 2 * ((216 : ℝ) / (Fintype.card (BitString 24) : ℝ) + 1 / (2 : ℝ) ^ 6 + ε) +
      (2 : ℝ) ^ (-(4 : ℝ))) : p < 1 / 4 := by
  have hS : Fintype.card (BitString 24) = 2 ^ 24 := BitString.card
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
  rw [hS, h2pow] at h
  norm_num at h ⊢
  linarith

/-- **Salted vs. Unsalted Group Signature Separation Witness.** On `bitStringGroupSigSpec 4 6`,
`S = 32`, and `q = 1`:
1. Unsalted (`Salt = Unit`): zero-RO-query preprocessing adversaries break Left-vs-Right anonymity
   with exact advantage `1`, Real-vs-Ideal anonymity with exact advantage `1 / 2`, and adaptive
   traceability with exact probability `1`.
2. Salted (`Salt = BitString 24`): every `(32, 0)`-`AI-ROM` adversary has LR anonymity advantage
   `< 1 / 4` and traceability probability `< 1 / 4` unconditionally, and every `(32, 1)`-`AI-ROM`
   adversary with `P = 8192` opener-inversion probability `<= 1 / 64` (resp. `P = 216` extraction
   probability `<= 1 / 32`) has LR anonymity advantage `< 1 / 4` (resp. traceability `< 1 / 4`). -/
public theorem salted_vs_unsalted_groupSig_separation :
    let spec := bitStringGroupSigSpec 4 6
    (∃ (hSa : Fintype.card (Bool × BitString 4 → Bool) ≤ 2 ^ 32)
        (hSt : Fintype.card (Bool → BitString 6) ≤ 2 ^ 32),
      (unsaltedGroupSigAnonTableAdversary spec (by omega) false hSa).IsQueryBounded 0 ∧
      (Game.advantage
        (saltedGroupSigAnonRealGame (Salt := Unit) spec ($ᵗ Bool) ($ᵗ Bool) false
          (unsaltedGroupSigAnonTableAdversary spec (by omega) false hSa))
        (saltedGroupSigAnonRealGame (Salt := Unit) spec ($ᵗ Bool) ($ᵗ Bool) true
          (unsaltedGroupSigAnonTableAdversary spec (by omega) false hSa)) : ℝ) = 1 ∧
      (Game.advantage
        (saltedGroupSigAnonRealGame (Salt := Unit) spec ($ᵗ Bool) ($ᵗ Bool) false
          (unsaltedGroupSigAnonTableAdversary spec (by omega) false hSa))
        (saltedGroupSigAnonIdealGame (Salt := Unit) spec ($ᵗ Bool) ($ᵗ Bool)
          (unsaltedGroupSigAnonTableAdversary spec (by omega) false hSa)) : ℝ) = 1 / 2 ∧
      (unsaltedGroupSigTraceTableAdversary (rLen := 4) hSt).IsQueryBounded 0 ∧
      (Game.succProbability
        (saltedGroupSigTraceGame (Salt := Unit) spec ($ᵗ Bool) ($ᵗ Bool) 1
          (unsaltedGroupSigTraceTableAdversary (rLen := 4) hSt)) : ℝ) = 1) ∧
    (∀ {State : Type}
      (A : SaltedGroupSigAnonAdversary (BitString 24) Bool Bool Bool (BitString 4) (BitString 4)
        Bool (BitString 6) (BitString 6) State 6 32),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedGroupSigAnonRealGame spec ($ᵗ Bool) ($ᵗ Bool) false A)
        (saltedGroupSigAnonRealGame spec ($ᵗ Bool) ($ᵗ Bool) true A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : SaltedGroupSigAnonAdversary (BitString 24) Bool Bool Bool (BitString 4) (BitString 4)
        Bool (BitString 6) (BitString 6) State 6 32),
      A.IsQueryBounded 1 →
      (∀ (O : BitFixingOracle (SaltedGroupSigDomain (BitString 24) Bool (BitString 4) Bool
            (BitString 4) Bool (BitString 6) 6) (BitString 6) 8192) (σ : BitString 32),
        (Game.succProbability (bfromGame O
          (saltedGroupSigAnonInvertExperiment spec ($ᵗ Bool) ($ᵗ Bool)) (A.online σ)) : ℝ) ≤
          1 / 64) →
      (Game.advantage (saltedGroupSigAnonRealGame spec ($ᵗ Bool) ($ᵗ Bool) false A)
        (saltedGroupSigAnonRealGame spec ($ᵗ Bool) ($ᵗ Bool) true A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : SaltedGroupSigTraceAdversary (BitString 24) Bool Bool Bool (BitString 6) (BitString 4)
        (BitString 4) Bool (BitString 6) (BitString 6) State 6 32),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedGroupSigTraceGame spec ($ᵗ Bool) ($ᵗ Bool) 1 A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : SaltedGroupSigTraceAdversary (BitString 24) Bool Bool Bool (BitString 6) (BitString 4)
        (BitString 4) Bool (BitString 6) (BitString 6) State 6 32),
      A.IsQueryBounded 1 →
      (∀ (O : BitFixingOracle (SaltedGroupSigDomain (BitString 24) Bool (BitString 4) Bool
            (BitString 4) Bool (BitString 6) 6) (BitString 6) 216) (σ : BitString 32),
        (Game.succProbability (bfromGame O
          (saltedGroupSigTraceExtractExperiment spec ($ᵗ Bool) ($ᵗ Bool) 1) (A.online σ)) : ℝ) ≤
          1 / 32) →
      (Game.succProbability (saltedGroupSigTraceGame spec ($ᵗ Bool) ($ᵗ Bool) 1 A) : ℝ) <
        1 / 4) := by
  intro spec
  have hSa : Fintype.card (Bool × BitString 4 → Bool) ≤ 2 ^ 32 := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, BitString.card]
    norm_num
  have hSt : Fintype.card (Bool → BitString 6) ≤ 2 ^ 32 := by
    rw [Fintype.card_fun, Fintype.card_bool, BitString.card]
    norm_num
  refine ⟨⟨hSa, hSt, isQueryBounded_unsaltedGroupSigAnonTableAdversary spec (by omega) false hSa,
      advantage_unsaltedGroupSigAnonLR_eq spec ($ᵗ Bool) ($ᵗ Bool) (by omega) false hSa,
      advantage_unsaltedGroupSigAnonRealIdeal_eq spec ($ᵗ Bool) ($ᵗ Bool) (by omega) false hSa
        false,
      isQueryBounded_unsaltedGroupSigTraceTableAdversary hSt,
      succProbability_unsaltedGroupSigTraceTableAdversary_eq ($ᵗ Bool) ($ᵗ Bool) 1 hSt⟩,
    fun A hA => anon_sep_arith (T := 0) (ε := 0) (by omega) (by norm_num) <| by
      simpa only [Nat.cast_ofNat] using airom_saltedGroupSigAnonLR_le (P := 8192) (ε := 0)
        spec ($ᵗ Bool) ($ᵗ Bool) A hA (by norm_num) (slack := 4) (by norm_num) fun O σ => by
          rw [succProbability_saltedGroupSigAnonHit_eq_zero_of_zero_queries O spec ($ᵗ Bool)
            ($ᵗ Bool) (hA.online_bounded σ)]
          simp,
    fun A hA hOW => anon_sep_arith (T := 1) (ε := 1 / 64) le_rfl le_rfl <| by
      simpa only [Nat.cast_ofNat] using airom_saltedGroupSigAnonLR_le_invert (P := 8192)
        (ε := 1 / 64) spec ($ᵗ Bool) ($ᵗ Bool) A hA (by norm_num) (slack := 4) (by norm_num) hOW,
    fun A hA => trace_sep_arith (ε := 0) (by norm_num) <| by
      simpa only [Nat.cast_ofNat] using airom_saltedGroupSigTrace_le_two (P := 216) (ε := 0)
        spec ($ᵗ Bool) ($ᵗ Bool) A hA (slack := 4) (by norm_num) (by norm_num) fun O σ => by
          rw [succProbability_saltedGroupSigTraceExtract_eq_zero_of_zero_queries O spec ($ᵗ Bool)
            ($ᵗ Bool) (hA.online_bounded σ)]
          simp,
    fun A hA hExt => trace_sep_arith (ε := 1 / 32) le_rfl <| by
      simpa only [Nat.cast_ofNat] using airom_saltedGroupSigTrace_le_two (P := 216) (ε := 1 / 32)
        spec ($ᵗ Bool) ($ᵗ Bool) A hA (slack := 4) (by norm_num) (by norm_num) hExt⟩

/-! ### Closed `T = 1` Non-Vacuity Witnesses -/

/-- `1`-RO-query signer-anonymity adversary making a `.sig` query in stage 1 (never `.enc`), so its
opener-seed-hitting probability is identically `0`. -/
private noncomputable def probeAnonOnline (rLen kLen : ℕ) {Salt : Type} :
    SaltedGroupSigAnonOnline Salt Bool Bool Bool (BitString rLen) (BitString rLen)
      Bool (BitString kLen) (BitString kLen) Unit kLen :=
  fun inp =>
    let (a, msk, _, st) := inp
    match st with
    | none =>
      ProbOracleComp.query (a, .sig msk ⟨0, 0⟩ false 0) >>= fun _ =>
        pure (.inl (⟨0, fun _ => true, false⟩, ()))
    | some _ => pure (.inr false)

private theorem probeAnonOnline_isQueryBounded (rLen kLen : ℕ) {Salt : Type} :
    ∀ c, (probeAnonOnline rLen kLen (Salt := Salt) c).IsQueryBounded 1 := fun c => by
  rcases c with ⟨a, msk, opk, none | _⟩
  · exact ((IsQueryBounded.query (a, SaltedGroupSigInput.sig msk ⟨0, 0⟩ false 0)).bind (m := 0)
      fun _ => .pure _ 0).mono (by omega)
  · exact .pure _ 1

private theorem succProb_probeAnon_hit_eq_zero {Salt : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] {rLen kLen P : ℕ}
    (O : BitFixingOracle (SaltedGroupSigDomain Salt Bool (BitString rLen) Bool (BitString rLen)
      Bool (BitString kLen) kLen) (BitString kLen) P) :
    Game.succProbability (bfromGame O
      (saltedGroupSigAnonHitExperiment (bitStringGroupSigSpec rLen kLen) ($ᵗ Bool) ($ᵗ Bool))
      (probeAnonOnline rLen kLen)) = 0 := by
  have hgame : bfromGame O
      (saltedGroupSigAnonHitExperiment (bitStringGroupSigSpec rLen kLen) ($ᵗ Bool) ($ᵗ Bool))
      (probeAnonOnline rLen kLen) = PMF.pure false := by
    simp only [bfromGame, evalAgainstOracle, saltedGroupSigAnonHitExperiment, run_bind, run_sample,
      run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support O.toPMF _ (fun _ => PMF.pure false) fun H _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun a _ =>
        (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun msk _ =>
          (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun osk _ =>
            (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun r _ =>
              ?_).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans
          (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    have hlog : (((simulateState logHandler (saltedGroupSigAnonIdealBody
        (bitStringGroupSigSpec rLen kLen) (probeAnonOnline rLen kLen) a msk
          ((bitStringGroupSigSpec rLen kLen).opkOf osk)
          ((bitStringGroupSigSpec rLen kLen).encHead ((bitStringGroupSigSpec rLen kLen).opkOf osk)
            r))).run []).run fun d => pure (H d)) =
        ($ᵗ BitString kLen) >>= fun _ => ($ᵗ BitString kLen) >>= fun _ =>
          ($ᵗ BitString kLen) >>= fun _ =>
            pure (false, [((a, .sig msk ⟨0, 0⟩ false 0), H (a, .sig msk ⟨0, 0⟩ false 0))]) := by
      rw [run_simulateState]
      simp only [saltedGroupSigAnonIdealBody, saltedGroupSigAnonStage2, probeAnonOnline,
        bitStringGroupSigSpec, simulate_pure, runState_bind, runState_query, runState_sample,
        runState_pure, logHandler, StateT.run, run_bind, run_query, run_pure, pure_bind,
        bind_assoc, id_eq]
      rfl
    rw [hlog]
    simp only [ProbComp.eval_bind, PMF.bind_bind]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun _ _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun _ _ =>
        (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun _ _ => by
          simp [ProbComp.eval_pure]).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans
      (PMF.bind_const _ _)
  simp [hgame, Game.succProbability]

/-- `1`-RO-query traceability adversary making one `.enc` query (never `.sig`) and then outputting
a dummy forgery, so its `.sig`-coordinate extraction probability is identically `0`. -/
private noncomputable def probeTraceOnline (rLen kLen : ℕ) {Salt : Type} :
    SaltedGroupSigTraceOnline Salt Bool Bool Bool (BitString kLen) (BitString rLen)
      (BitString rLen) Bool (BitString kLen) (BitString kLen) Unit kLen :=
  fun inp =>
    let (a, _, _, _) := inp
    ProbOracleComp.query (a, .enc false 0) >>= fun _ => pure (.forge false ⟨⟨0, 0⟩, 0, 0⟩)

private theorem probeTraceOnline_isQueryBounded (rLen kLen : ℕ) {Salt : Type} :
    ∀ c, (probeTraceOnline rLen kLen (Salt := Salt) c).IsQueryBounded 1 := fun c => by
  rcases c with ⟨a, _, _, _⟩
  exact ((IsQueryBounded.query (a, SaltedGroupSigInput.enc false 0)).bind (m := 0)
    fun _ => .pure _ 0).mono (by omega)

private theorem succProb_probeTrace_ext_eq_zero {Salt : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] {rLen kLen q P : ℕ}
    (O : BitFixingOracle (SaltedGroupSigDomain Salt Bool (BitString rLen) Bool (BitString rLen)
      Bool (BitString kLen) kLen) (BitString kLen) P) :
    Game.succProbability (bfromGame O
      (saltedGroupSigTraceExtractExperiment (bitStringGroupSigSpec rLen kLen) ($ᵗ Bool) ($ᵗ Bool) q)
      (probeTraceOnline rLen kLen)) = 0 := by
  have hgame : bfromGame O
      (saltedGroupSigTraceExtractExperiment (bitStringGroupSigSpec rLen kLen) ($ᵗ Bool) ($ᵗ Bool) q)
      (probeTraceOnline rLen kLen) = PMF.pure false := by
    simp only [bfromGame, evalAgainstOracle, saltedGroupSigTraceExtractExperiment, run_bind,
      run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support O.toPMF _ (fun _ => PMF.pure false) fun H _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun a _ =>
        (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun msk _ =>
          (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun osk _ =>
            ?_).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    have hlog : ((simulateState logHandler (probeTraceOnline rLen kLen
        (a, (bitStringGroupSigSpec rLen kLen).mpkOf msk, osk, none))).run []).run
          (fun x => pure (H x)) =
        pure (.forge false ⟨⟨0, 0⟩, 0, 0⟩, [((a, .enc false 0), H (a, .enc false 0))]) := by
      rw [run_simulateState]
      simp only [probeTraceOnline, runState_bind, runState_query, runState_pure, StateT.run_bind,
        StateT.run_pure]
      simp only [logHandler, StateT.run, run_bind, run_query, run_pure, pure_bind, List.nil_append]
    unfold saltedGroupSigTraceExtractLoop
    rw [run_bind, ProbComp.eval_bind, hlog, ProbComp.eval_pure, PMF.pure_bind]
    simp [PMF.map, Function.comp_def, PMF.bind_const]
  simp [hgame, Game.succProbability]

/-- Non-vacuity check 1: concrete `T = 1` `BF-ROM` and `S = 0` pure-ROM bounds for signer-anonymity
and traceability. -/
private example :
    let spec := bitStringGroupSigSpec 4 6
    let O : BitFixingOracle (SaltedGroupSigDomain (BitString 8) Bool (BitString 4) Bool
        (BitString 4) Bool (BitString 6) 6) (BitString 6) 2 :=
      { fixed := ∅, card_le := Nat.zero_le 2, vals := fun _ _ => false }
    let A0 : SaltedGroupSigAnonAdversary (BitString 8) Bool Bool Bool (BitString 4) (BitString 4)
        Bool (BitString 6) (BitString 6) Unit 6 0 :=
      { preprocess := fun _ _ => false, online := fun _ => probeAnonOnline 4 6 }
    let T0 : SaltedGroupSigTraceAdversary (BitString 8) Bool Bool Bool (BitString 6) (BitString 4)
        (BitString 4) Bool (BitString 6) (BitString 6) Unit 6 0 :=
      { preprocess := fun _ _ => false, online := fun _ => probeTraceOnline 4 6 }
    (Game.advantage (bfromGame O (saltedGroupSigAnonRealExperiment spec ($ᵗ Bool) ($ᵗ Bool) false)
        (probeAnonOnline 4 6))
      (bfromGame O (saltedGroupSigAnonRealExperiment spec ($ᵗ Bool) ($ᵗ Bool) true)
        (probeAnonOnline 4 6)) : ℝ) < 1 / 16 ∧
    (Game.succProbability (bfromGame O
      (saltedGroupSigTraceExperiment spec ($ᵗ Bool) ($ᵗ Bool) 1)
      (probeTraceOnline 4 6)) : ℝ) < 1 / 16 ∧
    (Game.advantage (saltedGroupSigAnonRealGame spec ($ᵗ Bool) ($ᵗ Bool) false A0)
      (saltedGroupSigAnonRealGame spec ($ᵗ Bool) ($ᵗ Bool) true A0) : ℝ) ≤ 1 / 32 ∧
    (Game.succProbability (saltedGroupSigTraceGame spec ($ᵗ Bool) ($ᵗ Bool) 1 T0) : ℝ) ≤
      1 / 64 := by
  intro spec O A0 T0
  have ha := bfrom_saltedGroupSigAnonLR_le O spec ($ᵗ Bool) ($ᵗ Bool)
    (probeAnonOnline_isQueryBounded 4 6)
  rw [succProb_probeAnon_hit_eq_zero O, NNReal.coe_zero, BitString.card, BitString.card] at ha
  have ht := bfrom_saltedGroupSigTrace_le_of_injective O spec Function.injective_id ($ᵗ Bool)
    (q := 1) (probeTraceOnline 4 6)
  rw [succProb_probeTrace_ext_eq_zero O, NNReal.coe_zero, BitString.card, Fintype.card_bool] at ht
  have ha0 := airom_saltedGroupSigAnonLR_le_of_zero_advice spec ($ᵗ Bool) ($ᵗ Bool) A0
    (AIROMAdversary.isQueryBounded_of_forall fun _ => probeAnonOnline_isQueryBounded 4 6)
  rw [airomGame_zero_advice_eq_bfromGame (P := 0) _ A0 (fun _ _ => false) (fun _ => false),
    succProb_probeAnon_hit_eq_zero, NNReal.coe_zero] at ha0
  have ht0 := airom_saltedGroupSigTrace_le_of_zero_advice (q := 1) spec ($ᵗ Bool) ($ᵗ Bool) T0
  rw [airomGame_zero_advice_eq_bfromGame (P := 0) _ T0 (fun _ _ => false) (fun _ => false),
    succProb_probeTrace_ext_eq_zero, NNReal.coe_zero] at ht0
  norm_num at ha ht ha0 ht0 ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Non-vacuity check 2: closed asymptotic `AI-ROM` `Negligible` instantiation (`S n = n + 1`,
`T n = 1`, `q n = 1`) for both Left-vs-Right signer-anonymity and adaptive traceability. -/
private example :
    let AnonA : ∀ n, SaltedGroupSigAnonAdversary (BitString n) Bool Bool Bool (BitString n)
        (BitString n) Bool (BitString n) (BitString n) Unit n (n + 1) := fun n =>
      { preprocess := fun _ _ => false, online := fun _ => probeAnonOnline n n }
    let TraceA : ∀ n, SaltedGroupSigTraceAdversary (BitString n) Bool Bool Bool (BitString n)
        (BitString n) (BitString n) Bool (BitString n) (BitString n) Unit n (n + 1) := fun n =>
      { preprocess := fun _ _ => false, online := fun _ => probeTraceOnline n n }
    (Negligible fun n =>
      Game.advantage
        (saltedGroupSigAnonRealGame (bitStringGroupSigSpec n n) ($ᵗ Bool) ($ᵗ Bool) false
          (AnonA n))
        (saltedGroupSigAnonRealGame (bitStringGroupSigSpec n n) ($ᵗ Bool) ($ᵗ Bool) true
          (AnonA n))) ∧
    (Negligible fun n =>
      Game.succProbability
        (saltedGroupSigTraceGame (bitStringGroupSigSpec n n) ($ᵗ Bool) ($ᵗ Bool) 1
          (TraceA n))) := by
  intro AnonA TraceA
  have hpow : Negligible fun n => ((n + 1 : ℕ) : ℝ≥0) / ((2 : ℝ≥0) ^ n * (2 : ℝ≥0) ^ n) := by
    have hle : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0) / ((2 : ℝ≥0) ^ n * (2 : ℝ≥0) ^ n) ≤
        ((n + 1 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ := fun n => by
      simp only [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))) (Nat.cast_nonneg _)
    negligible using hle
  refine ⟨?_, ?_⟩
  · refine negligible_airom_saltedGroupSigAnonLR (fun n => bitStringGroupSigSpec n n)
      (fun _ => $ᵗ Bool) (fun _ => $ᵗ Bool) (PolynomiallyBounded.const 1)
      (by simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using hpow)
      (by simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using hpow)
      (by negligible) (ε := fun _ _ => 0) (fun _ => by negligible) AnonA
      (.of_forall fun n => AIROMAdversary.isQueryBounded_of_forall fun _ =>
        probeAnonOnline_isQueryBounded n n)
      fun _ => .of_forall fun n O _ => by rw [succProb_probeAnon_hit_eq_zero O]
  · refine negligible_airom_saltedGroupSigTrace (fun n => bitStringGroupSigSpec n n)
      (fun _ => $ᵗ Bool) (fun _ => $ᵗ Bool) (PolynomiallyBounded.const 1)
      (PolynomiallyBounded.const 1)
      (by simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
        (by negligible : Negligible fun n => ((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n))
      (by simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
        (by negligible : Negligible fun n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n))
      (by negligible) (ε := fun _ => 0) (by negligible) TraceA
      (.of_forall fun n => AIROMAdversary.isQueryBounded_of_forall fun _ =>
        probeTraceOnline_isQueryBounded n n)
      (.of_forall fun n O _ => by rw [succProb_probeTrace_ext_eq_zero O])

/-- Non-vacuity check 3: exact verification, selective opening, and key-dependent certificates on
`bitStringGroupSigSpec 4 6`. -/
private example
    (H : SaltedGroupSigDomain (BitString 8) Bool (BitString 4) Bool (BitString 4) Bool
      (BitString 6) 6 → BitString 6)
    (a : BitString 8) (id : BitString 6) (r : BitString 4) (rho : BitString 6) :
    let spec := bitStringGroupSigSpec 4 6
    let sig := saltedGroupSigSign spec (spec.mpkOf true) (spec.opkOf true) a H id
      (spec.issue true id) r rho true
    spec.issue false id ≠ spec.issue true id ∧
      saltedGroupSigVerify spec (spec.mpkOf true) (spec.opkOf true) a H true sig = true ∧
      saltedGroupSigOpen spec (spec.mpkOf true) true a H true sig = some id := by
  intro spec sig
  refine ⟨fun h => ?_, saltedGroupSigVerify_sign spec true (spec.opkOf true) a H id r rho true,
    saltedGroupSigOpen_sign spec true true a H id r rho true⟩
  have h0 := congrFun h 0
  change id 0 = (id 0 ^^ true) at h0
  cases hid : id 0 with
  | false => simp [hid] at h0
  | true => simp [hid] at h0

end Cslib.Crypto.AIROM
