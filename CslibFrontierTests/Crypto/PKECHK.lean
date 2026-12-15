/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Encryption.PublicKeyCPA.Concrete
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.PKE.TagCHK
import CslibFrontier.Crypto.Protocols.PKE.TagCHK.Word
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Checked witnesses for the Canetti–Halevi–Katz / Kiltz transform

Exercises `TagPKE`, `CHKCiphertext`, `TagPKE.cca2_correct`, and `TagPKE.cca2Advantage_le` across
non-degenerate schemes and boundary cases:

1. **Correctness and signature-tamper rejection**: `xorTagPKE` and `parityOTS` are both correct,
   `cca2_correct` recovers `some μ` on every honest ciphertext, and flipping the signature makes
   `cca2Decrypt` reject with `none`.
2. **Strong-vs-existential one-time forgery separation and live Phase-2 malleability**: against
   `malleableOTS` (which accepts both `false` and `true` as signatures on any message), a Phase-2
   adversary flipping `c.sig` achieves `cca2Advantage = 1 / 2`, and `cca2ToForger` achieves
   `oneTimeSufCmaExperiment.succProbability = 1` while its existential forgery probability
   `oneTimeEufCmaExperiment.succProbability = 0`.
3. **Live Phase-1 attack and zero-query Phase-1 forgery**: `leakTagPKE` reveals its secret key via
   a Phase-1 decryption query on tag `false`, giving `cca2Advantage = 1 / 2` and
   `selTagAdvantage (cca2ToSelTag ...) = 1 / 2` with zero Phase-2 queries; a Phase-1 adversary
   submitting a valid signature under `vk*` triggers `cca2ToForger`'s zero-signing-query branch
   with `oneTimeSufCmaExperiment.succProbability = 1`.
4. **Non-injective `encodeVK` counterexample and zero-advantage CHK bound**: a constant `encodeVK`
   breaks oracle simulation (`cca2Decrypt` answers where `restrictedDec` refuses), while on a
   hiding `TagPKE` with the correct `parityOTS`, `Game.uniform_bool_bind_map_beq_const` gives
   `selTagAdvantage = 0`, `oneTimeSufCmaExperiment.succProbability = 0`, and `cca2Advantage = 0`.
5. **Typed `PKE` CPA and CPA-oracle separation (absorbed from `PKEScheme`)**: `maskPKE` is correct
   and its challenge bits are separated with advantage `1` in both `PKE.cpaExperiment` (via
   `unmask`) and `PKE.cpaOracleExperiment` / `oracleUnmask.toTwoStage` (via
   `PKE.cpaOracleExperiment_eq_cpaExperiment`).
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability
open scoped NNReal

private theorem stateT_pure_apply {σ α : Type} (a : α) (s : σ) :
    (pure a : StateT σ ProbComp α) s = pure (a, s) := rfl

private theorem guessingAdvantage_pure_true :
    Game.guessingAdvantage (PMF.pure true) = 1 / 2 := by
  apply NNReal.coe_injective
  rw [Game.coe_guessingAdvantage]
  simp [Game.succProbability]
  norm_num

private abbrev xorTagPKE : TagPKE Bool Bool Bool Bool where
  keyGen := pure (true, true)
  encrypt pk tag μ := pure (μ ^^ pk ^^ tag)
  decrypt sk _ tag ct := some (ct ^^ sk ^^ tag)

private abbrev parityOTS : Signature.Scheme Bool Bool Bool Bool where
  keyGen := pure (true, true)
  sign sk m := pure (m ^^ sk)
  verify vk m σ := σ == (m ^^ vk)

private theorem xorTagPKE_correct : xorTagPKE.Correct := by
  intro keys hkeys tag μ ct hct
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hct
  subst hkeys hct
  cases tag <;> cases μ <;> decide

private theorem parityOTS_correct : parityOTS.Correct := by
  intro keys hkeys m σ hσ
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hσ
  subst hkeys hσ
  cases m <;> decide

/-- Honest CHK ciphertexts under `xorTagPKE` and `parityOTS` decrypt to `some μ` via
`TagPKE.cca2_correct`, and flipping the signature bit causes `cca2Decrypt` to reject (`none`). -/
example :
    (∀ μ, ∀ c ∈ (ProbComp.eval (xorTagPKE.cca2Encrypt (OTS := parityOTS) id true μ)).support,
      xorTagPKE.cca2Decrypt (OTS := parityOTS) id true true c = some μ) ∧
    xorTagPKE.cca2Decrypt (OTS := parityOTS) id true true ⟨true, true, false⟩ = some true ∧
    xorTagPKE.cca2Decrypt (OTS := parityOTS) id true true ⟨true, true, true⟩ = none := by
  have hk : (true, true) ∈ (ProbComp.eval xorTagPKE.keyGen).support := by
    simp [ProbComp.eval_pure]
  exact ⟨fun μ _ hc => TagPKE.cca2_correct (S := xorTagPKE) (OTS := parityOTS) id
      xorTagPKE_correct parityOTS_correct hk μ hc,
    by simp [TagPKE.cca2Decrypt], by simp [TagPKE.cca2Decrypt]⟩

/-! ### Strong vs. existential OTS separation and Phase-2 malleability -/

private abbrev malleableOTS : Signature.Scheme Bool Unit Bool Bool where
  keyGen := pure (true, ())
  sign _ _ := pure false
  verify vk _ _ := vk

private def malleableAdv : BitCCA2Adversary Bool (CHKCiphertext Bool Bool Bool) where
  St := Unit
  phase1 _ := pure ()
  phase2 _ c := do
    let ans ← ProbOracleComp.query ⟨c.vk, c.ct, !c.sig⟩
    return ans.getD false

private theorem malleable_forge_eval (fresh : Bool → Bool → List (Bool × Bool) → Bool) (r : Bool)
    (hfresh : ∀ μ : Bool, fresh μ true [(μ, false)] = r) :
    ProbComp.eval (forgeExperiment malleableOTS.keyGen
      (Signer.ofSign malleableOTS.sign).oneTime (fun vk _ => malleableOTS.verify vk) fresh
      (xorTagPKE.cca2ToForger (OTS := malleableOTS) id malleableAdv)) = PMF.pure r := by
  simp only [eval_forgeExperiment_eq, TagPKE.cca2ToForger, malleableAdv, ProbOracleComp.runLogWith,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
    ProbOracleComp.runState_query, StateT.run_bind, StateT.run_lift, StateT.run_pure,
    ProbOracleComp.logOracle_run, Signer.oneTime_nil, Signer.ofSign_apply, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_bind, pmf_norm, PMF.map, Function.comp_def]
  drop_uniform with μ
  cases μ
  · dsimp only [StateT.run]
    simp [stateT_pure_apply, ProbComp.eval_pure, PMF.pure_bind, hfresh false]
  · dsimp only [StateT.run]
    simp [stateT_pure_apply, ProbComp.eval_pure, PMF.pure_bind, hfresh true]

/-- Flipping `c.sig` breaks IND-CCA2 against `malleableOTS` (`cca2Advantage = 1 / 2`), and
`cca2ToForger` achieves strong forgery probability `1` while its existential forgery probability is
`0` (witnessing why strong OTS is required). -/
example :
    xorTagPKE.cca2Advantage (OTS := malleableOTS) id malleableAdv = 1 / 2 ∧
    (malleableOTS.oneTimeSufCmaExperiment
      (xorTagPKE.cca2ToForger (OTS := malleableOTS) id malleableAdv)).succProbability = 1 ∧
    (malleableOTS.oneTimeEufCmaExperiment
      (xorTagPKE.cca2ToForger (OTS := malleableOTS) id malleableAdv)).succProbability = 0 := by
  have hcca : ProbComp.eval (xorTagPKE.cca2Game (OTS := malleableOTS) id malleableAdv) =
      PMF.pure true := by
    simp only [TagPKE.cca2Game, TagPKE.cca2Encrypt, TagPKE.cca2Decrypt, malleableAdv,
      ProbOracleComp.run_pure, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    drop_uniform with μ
    cases μ <;> simp
  have hsuf : ProbComp.eval (malleableOTS.oneTimeSufCmaExperiment
      (xorTagPKE.cca2ToForger (OTS := malleableOTS) id malleableAdv)) = PMF.pure true :=
    malleable_forge_eval freshPair true (fun μ => by cases μ <;> simp [freshPair])
  have heuf : ProbComp.eval (malleableOTS.oneTimeEufCmaExperiment
      (xorTagPKE.cca2ToForger (OTS := malleableOTS) id malleableAdv)) = PMF.pure false :=
    malleable_forge_eval freshMessage false (fun μ => by cases μ <;> simp [freshMessage])
  refine ⟨?_, ?_, ?_⟩
  · rw [TagPKE.cca2Advantage, hcca, guessingAdvantage_pure_true]
  · rw [Experiment.succProbability, hsuf]
    simp [Game.succProbability]
  · rw [Experiment.succProbability, heuf]
    simp [Game.succProbability]

/-! ### Live Phase-1 decryption query and zero-signing-query Phase-1 forgery -/

private noncomputable abbrev leakTagPKE : TagPKE Bool Bool Bool Bool where
  keyGen := (fun k => (k, k)) <$> ProbComp.uniform Bool
  encrypt pk _ μ := pure (μ ^^ pk)
  decrypt sk _ tag ct := if tag = false then some sk else some (ct ^^ sk)

private def phase1LeakAdv : BitCCA2Adversary Bool (CHKCiphertext Bool Bool Bool) where
  St := Bool
  phase1 _ := do
    let ans ← ProbOracleComp.query ⟨false, false, false⟩
    return ans.getD false
  phase2 sk c := pure (c.ct ^^ sk)

private def phase1ForgeAdv : BitCCA2Adversary Bool (CHKCiphertext Bool Bool Bool) where
  St := Unit
  phase1 _ := do
    let _ ← ProbOracleComp.query ⟨true, false, true⟩
    return ()
  phase2 _ _ := pure false

/-- Phase 1 decryption queries are live in both `cca2Game` and `selTagGame`: `phase1LeakAdv` makes
one Phase-1 query on tag `false` and zero Phase-2 queries, achieving `cca2Advantage = 1 / 2` and
`selTagAdvantage (cca2ToSelTag ...) = 1 / 2`. In addition, `phase1ForgeAdv` submits a valid
signature under `vk* = true` in Phase 1, triggering `cca2ToForger`'s zero-signing-query branch with
strong forgery probability `1`. -/
example :
    leakTagPKE.cca2Advantage (OTS := parityOTS) id phase1LeakAdv = 1 / 2 ∧
    leakTagPKE.selTagAdvantage (TagPKE.cca2ToSelTag (OTS := parityOTS) id phase1LeakAdv) = 1 / 2 ∧
    (parityOTS.oneTimeSufCmaExperiment
      (leakTagPKE.cca2ToForger (OTS := parityOTS) id phase1ForgeAdv)).succProbability = 1 := by
  have hcca : ProbComp.eval (leakTagPKE.cca2Game (OTS := parityOTS) id phase1LeakAdv) =
      PMF.pure true := by
    simp only [TagPKE.cca2Game, TagPKE.cca2Encrypt, TagPKE.cca2Decrypt, phase1LeakAdv,
      ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
      ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, pmf_norm, Function.comp_def]
    drop_uniform with k
    drop_uniform with μ
    cases k <;> cases μ <;> simp
  have hsel : ProbComp.eval
      (leakTagPKE.selTagGame (TagPKE.cca2ToSelTag (OTS := parityOTS) id phase1LeakAdv)) =
      PMF.pure true := by
    simp only [TagPKE.selTagGame, TagPKE.cca2ToSelTag, TagPKE.restrictedDec, phase1LeakAdv,
      ProbOracleComp.run_bind, ProbOracleComp.run_pure, ProbOracleComp.run_simulate,
      ProbOracleComp.run_query, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      pmf_norm, Function.comp_def]
    drop_uniform with k
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, beq_self_eq_true,
      ProbOracleComp.run_query, ProbComp.eval_pure, PMF.pure_bind]
    drop_uniform with μ
    cases k <;> cases μ <;> simp
  have hforge : ProbComp.eval (parityOTS.oneTimeSufCmaExperiment
      (leakTagPKE.cca2ToForger (OTS := parityOTS) id phase1ForgeAdv)) = PMF.pure true := by
    simp only [Signature.Scheme.oneTimeSufCmaExperiment, eval_forgeExperiment_eq,
      TagPKE.cca2ToForger, phase1ForgeAdv, ProbOracleComp.runLogWith, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_sample, ProbOracleComp.runState_pure, ProbOracleComp.runState_query,
      StateT.run_bind, StateT.run_lift, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, PMF.pure_bind, pmf_norm, PMF.map, Function.comp_def, freshPair]
    drop_uniform with k
    cases k
    · dsimp only [StateT.run]
      simp [stateT_pure_apply, ProbComp.eval_pure, PMF.pure_bind]
    · dsimp only [StateT.run]
      simp [stateT_pure_apply, ProbComp.eval_pure, PMF.pure_bind]
  refine ⟨?_, ?_, ?_⟩
  · rw [TagPKE.cca2Advantage, hcca, guessingAdvantage_pure_true]
  · rw [TagPKE.selTagAdvantage, hsel, guessingAdvantage_pure_true]
  · rw [Experiment.succProbability, hforge]
    simp [Game.succProbability]

/-! ### Non-injective `encodeVK` counterexample and zero-advantage CHK bound -/

/-- When `encodeVK` is not injective (`fun _ => false`), `cca2Decrypt` answers a valid ciphertext
under `vk' = false ≠ true = vk*` while `restrictedDec` refuses tag `encodeVK false = encodeVK true`,
witnessing why `Function.Injective encodeVK` is required in `cca2Advantage_le`. -/
example :
    let enc : Bool → Bool := fun _ => false
    let c' : CHKCiphertext Bool Bool Bool := ⟨false, false, false⟩
    c'.vk ≠ true ∧
    xorTagPKE.cca2Decrypt (OTS := parityOTS) enc true true c' = some true ∧
    xorTagPKE.restrictedDec true true (enc true) (enc c'.vk, c'.ct) = none :=
  ⟨by decide, by simp [TagPKE.cca2Decrypt], by simp [TagPKE.restrictedDec]⟩

private noncomputable abbrev hidingTagPKE : TagPKE Unit Unit Bool Bool where
  keyGen := pure ((), ())
  encrypt _ _ _ := ProbComp.uniform Bool
  decrypt _ _ _ _ := none

private abbrev benignAdv : BitCCA2Adversary Unit (CHKCiphertext Bool Bool Bool) where
  St := Unit
  phase1 _ := do
    let _ ← ProbOracleComp.query ⟨false, false, false⟩
    return ()
  phase2 _ _ := do
    let _ ← ProbOracleComp.query ⟨false, true, true⟩
    return false

private theorem hidingTagPKE_selTagAdvantage_eq_zero (A : TagPKE.SelTagAdversary Unit Bool Bool) :
    hidingTagPKE.selTagAdvantage A = 0 := by
  simp only [TagPKE.selTagAdvantage, Game.guessingAdvantage, TagPKE.selTagGame,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.pure_bind]
  have hinner (st1 : A.St) (tag : Bool) :
      ((PMF.uniformOfFintype Bool).bind fun μ =>
        (PMF.uniformOfFintype Bool).bind fun ct =>
          (ProbComp.eval ((A.phase2 st1 ct).run fun q =>
            pure (hidingTagPKE.restrictedDec () () tag q))).bind fun μ' => PMF.pure (μ' == μ)) =
      PMF.uniformOfFintype Bool := by
    have hmap : ∀ μ : Bool,
        ((PMF.uniformOfFintype Bool).bind fun ct =>
          (ProbComp.eval ((A.phase2 st1 ct).run fun q =>
            pure (hidingTagPKE.restrictedDec () () tag q))).bind fun μ' => PMF.pure (μ' == μ)) =
        ((PMF.uniformOfFintype Bool).bind fun ct =>
          ProbComp.eval ((A.phase2 st1 ct).run fun q =>
            pure (hidingTagPKE.restrictedDec () () tag q))).map (· == μ) := by
      intro μ
      simp only [PMF.map, PMF.bind_bind]
      rfl
    simp_rw [hmap]
    exact Game.uniform_bool_bind_map_beq_const _
  simp only [hinner, PMF.bind_const, Game.advantage_self]

/-- On `hidingTagPKE` with the correct `parityOTS`, `benignAdv` queries only `vk' = false ≠ vk*`,
so `selTagAdvantage = 0` (via `Game.uniform_bool_bind_map_beq_const`), `cca2ToForger` achieves
forging probability `0`, and `cca2Advantage_le` yields `cca2Advantage = 0`. -/
example :
    hidingTagPKE.selTagAdvantage (TagPKE.cca2ToSelTag (OTS := parityOTS) id benignAdv) = 0 ∧
    (parityOTS.oneTimeSufCmaExperiment
      (hidingTagPKE.cca2ToForger (OTS := parityOTS) id benignAdv)).succProbability = 0 ∧
    hidingTagPKE.cca2Advantage (OTS := parityOTS) id benignAdv = 0 := by
  have hsel := hidingTagPKE_selTagAdvantage_eq_zero
    (TagPKE.cca2ToSelTag (OTS := parityOTS) id benignAdv)
  have hforge : (parityOTS.oneTimeSufCmaExperiment
      (hidingTagPKE.cca2ToForger (OTS := parityOTS) id benignAdv)).succProbability = 0 := by
    have heval : ProbComp.eval (parityOTS.oneTimeSufCmaExperiment
        (hidingTagPKE.cca2ToForger (OTS := parityOTS) id benignAdv)) = PMF.pure false := by
      have hstep (q : CHKCiphertext Bool Bool Bool)
          (O : CHKCiphertext Bool Bool Bool →
            StateT (Option (Bool × Bool)) ProbComp (Option Bool))
          (hO : O q none = pure (none, none)) :
          ProbComp.eval (((ProbOracleComp.query q).runState O).run none) =
            PMF.pure (none, none) := by
        rw [ProbOracleComp.runState_query]
        exact congrArg ProbComp.eval hO
      simp only [Signature.Scheme.oneTimeSufCmaExperiment, eval_forgeExperiment_eq,
        TagPKE.cca2ToForger, ProbOracleComp.runLogWith, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_sample, StateT.run_bind, StateT.run_lift, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.pure_bind, pmf_norm, PMF.map, Function.comp_def, freshPair]
      rw [hstep _ _ (by simp)]
      simp only [PMF.pure_bind, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
        ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_query,
        StateT.run_bind, StateT.run_lift, ProbOracleComp.logOracle_run, Signer.oneTime_nil,
        Signer.ofSign_apply, ProbComp.eval_bind, ProbComp.eval_map, pmf_norm]
      drop_uniform with μ
      drop_uniform with ct
      cases ct
      · dsimp only [StateT.run]
        simp [stateT_pure_apply, ProbComp.eval_pure, PMF.pure_bind]
      · dsimp only [StateT.run]
        simp [stateT_pure_apply, ProbComp.eval_pure, PMF.pure_bind]
    rw [Experiment.succProbability, heval]
    simp [Game.succProbability]
  have hle : hidingTagPKE.cca2Advantage (OTS := parityOTS) id benignAdv ≤ 0 := by
    calc hidingTagPKE.cca2Advantage (OTS := parityOTS) id benignAdv
        ≤ hidingTagPKE.selTagAdvantage (TagPKE.cca2ToSelTag (OTS := parityOTS) id benignAdv) +
            (parityOTS.oneTimeSufCmaExperiment
              (hidingTagPKE.cca2ToForger (OTS := parityOTS) id benignAdv)).succProbability :=
          hidingTagPKE.cca2Advantage_le (OTS := parityOTS) id Function.injective_id benignAdv
      _ = 0 := by rw [hsel, hforge, add_zero]
  exact ⟨hsel, hforge, le_antisymm hle zero_le⟩

/-! ### Typed `PKE` CPA and CPA-oracle separation witness -/

private noncomputable def maskPKE : PKE Bool Bool Bool Bool where
  keyGen := do
    let key ← ProbComp.uniform Bool
    pure (key, key)
  encrypt pk m := pure (m ^^ pk)
  decrypt sk c := some (c ^^ sk)

example : maskPKE.Correct := by
  intro keys hkeys m c hc
  simp only [maskPKE, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hkeys hc
  obtain ⟨key, -, rfl⟩ := hkeys
  simp [maskPKE, hc]

private def unmask : TwoStage Bool (MessagePair Bool) Bool Bool Bool where
  choose pk := pure (⟨false, true⟩, pk)
  guess pk c := pure (c ^^ pk)

private def oracleUnmask : PKE.CPAOracleAdversary Bool Bool Bool Bool where
  choose _ := do
    let mask ← ProbOracleComp.query false
    pure (⟨false, true⟩, mask)
  guess mask c := pure (c ^^ mask)

/-- `maskPKE` separates the two challenge bits with advantage `1` in both `cpaExperiment` and
`cpaOracleExperiment` (and via `oracleUnmask.toTwoStage`). -/
example :
    Experiment.advantage (maskPKE.cpaExperiment (fun _ _ _ => true) unmask false)
        (maskPKE.cpaExperiment (fun _ _ _ => true) unmask true) = 1 ∧
      Experiment.advantage
        (maskPKE.cpaExperiment (fun _ _ _ => true) (oracleUnmask.toTwoStage maskPKE) false)
        (maskPKE.cpaExperiment (fun _ _ _ => true) (oracleUnmask.toTwoStage maskPKE) true) = 1 := by
  have hconst (c : Bool) : (PMF.uniformOfFintype Bool).map (fun _ => c) = PMF.pure c :=
    PMF.map_const _ _
  have h1 (b : Bool) :
      ProbComp.eval (maskPKE.cpaExperiment (fun _ _ _ => true) unmask b) = PMF.pure b := by
    cases b <;> simp [PKE.cpaExperiment, lrExperiment, maskPKE, unmask, hconst]
  have h2 (b : Bool) :
      ProbComp.eval (maskPKE.cpaOracleExperiment (fun _ _ _ => true) oracleUnmask b) =
        PMF.pure b := by
    cases b <;> simp [PKE.cpaOracleExperiment, maskPKE, oracleUnmask, hconst]
  refine ⟨?_, ?_⟩
  · rw [Experiment.advantage, h1, h1]
    simp [Game.advantage, Game.succProbability]
  · rw [← PKE.cpaOracleExperiment_eq_cpaExperiment, ← PKE.cpaOracleExperiment_eq_cpaExperiment,
      Experiment.advantage, h2, h2]
    simp [Game.advantage, Game.succProbability]

/-! ### Word-level CHK non-vacuity and canonical-framing boundary witnesses -/

private def plaintextTagPKE : WordTagPKE where
  keyGen _ := pure ([], [])
  encrypt _ _ _ μ := pure [μ]
  decrypt _ _ _ _ ct := match ct with | [b] => some b | _ => none

private theorem plaintextTagPKE_correct : plaintextTagPKE.Correct := by
  intro n keys _ tag μ ct hct
  simp only [plaintextTagPKE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
  subst hct
  rfl

private def trivialWordOTS : WordSignatureScheme where
  keyGen _ := pure ([], [])
  sign _ _ := pure []
  verify _ _ _ := true
  keyGen_ppt := by realize_ppt
  sign_ppt := by realize_ppt
  verify_polyTime := by realize_ppt
  verify_sign := fun _ _ _ _ _ _ _ => rfl

private def leakSelTagAdv : WordSelTagAdversary where
  commit _ := pure ([], [])
  phase1 _ st _ := pure st
  phase2 _ _ ct := pure (ct.headD false)

private theorem isPPT_leakSelTagAdv : leakSelTagAdv.IsPPT where
  commit := by realize_ppt [leakSelTagAdv]
  phase1 := by realize_ppt [leakSelTagAdv]
  phase2 := by realize_ppt [leakSelTagAdv]

/-- Non-vacuity witness for `WordTagPKE.SelTagCCA`: the plaintext-exposing tag-based scheme
`plaintextTagPKE` fails `SelTagCCA` against the strict oracle-PPT adversary `leakSelTagAdv`
(guessing advantage `1 / 2` at every security parameter). -/
theorem not_selTagCCA_plaintextTagPKE : ¬ plaintextTagPKE.SelTagCCA := by
  intro h
  have hneg := h.negligible leakSelTagAdv isPPT_leakSelTagAdv
  have hval : (fun n => Game.guessingAdvantage (ProbComp.eval (plaintextTagPKE.selTagGame
      leakSelTagAdv n))) = fun _ => (1 : ℝ≥0) / 2 := funext fun n => by
    have heval : ProbComp.eval (plaintextTagPKE.selTagGame leakSelTagAdv n) = PMF.pure true := by
      simp only [WordTagPKE.selTagGame, plaintextTagPKE, leakSelTagAdv, OracleComp.interpret_pure,
        StateT.run_pure, pmf_norm, List.headD_cons, beq_self_eq_true]
      exact PMF.bind_const (ProbComp.eval (ProbComp.uniform Bool)) (PMF.pure true)
    apply NNReal.coe_injective
    rw [heval, Game.coe_guessingAdvantage]
    simp [Game.succProbability]
    norm_num
  rw [hval] at hneg
  exact not_negligible_const (by positivity) hneg

/-- Boundary witness: `TagPKE.wordDecrypt` recovers honestly encrypted bits via
`TagPKE.word_correct` on canonically framed ciphertexts and rejects malformed framing (`[]`,
lacking delimiters) even when the signature verifier always accepts (`trivialWordOTS`). -/
example :
    (∀ μ : Bool,
      ∀ cWord ∈ (ProbComp.eval
          (TagPKE.wordEncrypt plaintextTagPKE trivialWordOTS (fun _ vk => vk) 0 [] μ)).support,
        TagPKE.wordDecrypt plaintextTagPKE trivialWordOTS (fun _ vk => vk) 0
          (Cslib.Encoding.delimit [] ++ []) cWord = some μ) ∧
    TagPKE.wordDecrypt plaintextTagPKE trivialWordOTS (fun _ vk => vk) 0
      (Cslib.Encoding.delimit [] ++ []) [] = none := by
  have hk : ([], Cslib.Encoding.delimit [] ++ []) ∈
      (ProbComp.eval (TagPKE.wordKeyGen plaintextTagPKE 0)).support := by
    simp [TagPKE.wordKeyGen, plaintextTagPKE, ProbComp.eval_pure]
  exact ⟨fun μ cWord hc => TagPKE.word_correct trivialWordOTS (fun _ vk => vk)
      plaintextTagPKE_correct 0 ([], Cslib.Encoding.delimit [] ++ []) hk μ cWord hc,
    by decide⟩

/-! ### 6. Concrete Public-Key CPA Bounds, Clocked Transfers, and Separations -/

section PublicKeyCPAConcreteTests

/-- Typed `PKE.advantage_cpaOracleExperiment_eq` and `1`-query `PKE.detOracleAdversary` break on a
deterministic Boolean PKE scheme (`0`-loss equality vs. exact advantage `1`). -/
example :
    let detBoolPKE : PKE Bool Bool Bool Bool :=
      { keyGen := pure (true, true)
        encrypt := fun pk m => pure (m ^^ pk)
        decrypt := fun sk ct => some (ct ^^ sk) }
    let valid : Bool → Bool → Bool → Bool := fun _ _ _ => true
    let adv := PKE.detOracleAdversary (PK := Bool) (C := Bool) false true
    Experiment.advantage (detBoolPKE.cpaOracleExperiment valid adv false)
        (detBoolPKE.cpaOracleExperiment valid adv true) =
      Experiment.advantage (detBoolPKE.cpaExperiment valid (adv.toTwoStage detBoolPKE) false)
        (detBoolPKE.cpaExperiment valid (adv.toTwoStage detBoolPKE) true) ∧
    ProbComp.eval (detBoolPKE.cpaOracleExperiment valid adv false) = PMF.pure false ∧
    ProbComp.eval (detBoolPKE.cpaOracleExperiment valid adv true) = PMF.pure true ∧
    Experiment.advantage (detBoolPKE.cpaOracleExperiment valid adv false)
        (detBoolPKE.cpaOracleExperiment valid adv true) = 1 := by
  intro detBoolPKE valid adv
  refine ⟨PKE.advantage_cpaOracleExperiment_eq detBoolPKE valid adv, ?_, ?_, ?_⟩
  · refine PKE.eval_cpaOracleExperiment_detOracleAdversary_false detBoolPKE valid
      fun keys hkeys => ?_
    simp only [detBoolPKE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys
    subst hkeys
    exact ⟨true, rfl⟩
  · refine PKE.eval_cpaOracleExperiment_detOracleAdversary_true detBoolPKE valid
      (fun _ _ => rfl) fun keys hkeys c₁ hc₁ hc₀ => ?_
    simp only [detBoolPKE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hc₁ hc₀
    subst hkeys hc₁
    simp at hc₀
  · refine PKE.advantage_cpaOracleExperiment_detOracleAdversary detBoolPKE valid
      (fun _ _ => rfl)
      (fun keys hkeys => by
        simp only [detBoolPKE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys
        subst hkeys
        exact ⟨true, rfl⟩)
      (fun keys hkeys c₁ hc₁ hc₀ => by
        simp only [detBoolPKE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hc₁ hc₀
        subst hkeys hc₁
        simp at hc₀)

/-- Word-level lossless advantage identities, `0`-query embedding (`toWordCPAAdversary`) and
elimination (`toPureAdversary`), and concrete `< 1` unbounded transfer. -/
example
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (decrypt : List Bool → List Bool → Option (List Bool))
    (A : Encryption.WordCPAAdversary) (A₀ : Encryption.WordAdversary)
    (hA₀ : A₀.IsPPT)
    (n : ℕ)
    (hc : ∀ pk, (A.choose n pk).IsQueryBounded 0)
    (hg : ∀ st ct, (A.guess n st ct).IsQueryBounded 0)
    {εu : ℕ → Unit → ℝ≥0}
    (hE : Game.IndistinguishableWithin
      (fun X m => ProbComp.eval (Encryption.gameOn valid keyGen encrypt X false m))
      (fun X m => ProbComp.eval (Encryption.gameOn valid keyGen encrypt X true m))
      (fun _ (_ : Unit) _ => True) εu)
    (hεu : εu n () < 1)
    (hsec : Encryption.WordINDCPAOracleOn valid keyGen encrypt) :
    Game.advantage (ProbComp.eval (Encryption.cpaOracleGameOn valid keyGen encrypt A false n))
        (ProbComp.eval (Encryption.cpaOracleGameOn valid keyGen encrypt A true n)) =
      Game.advantage
        (ProbComp.eval (Encryption.gameOn valid keyGen encrypt (A.toAdversary encrypt) false n))
        (ProbComp.eval
          (Encryption.gameOn valid keyGen encrypt (A.toAdversary encrypt) true n)) ∧
    ProbComp.eval (Encryption.gameOn valid keyGen encrypt (A.toAdversary encrypt) false n) =
      ProbComp.eval ((PKE.mk (keyGen n) (encrypt n) decrypt).cpaExperiment (valid n)
        ((A.toCPAOracleAdversary n).toTwoStage
          (PKE.mk (keyGen n) (encrypt n) decrypt)) false) ∧
    Game.advantage (ProbComp.eval (Encryption.cpaOracleGameOn valid keyGen encrypt A false n))
        (ProbComp.eval (Encryption.cpaOracleGameOn valid keyGen encrypt A true n)) =
      Experiment.advantage
        ((PKE.mk (keyGen n) (encrypt n) decrypt).cpaOracleExperiment (valid n)
          (A.toCPAOracleAdversary n) false)
        ((PKE.mk (keyGen n) (encrypt n) decrypt).cpaOracleExperiment (valid n)
          (A.toCPAOracleAdversary n) true) ∧
    ((A₀.toWordCPAAdversary.choose n []).IsQueryBounded 0 ∧
      (A₀.toWordCPAAdversary.guess n [] []).IsQueryBounded 0) ∧
    A₀.toWordCPAAdversary.IsPPT ∧
    ProbComp.eval
        (Encryption.cpaOracleGameOn valid keyGen encrypt A₀.toWordCPAAdversary true n) =
      ProbComp.eval (Encryption.gameOn valid keyGen encrypt A₀ true n) ∧
    Game.advantage
        (ProbComp.eval
          (Encryption.cpaOracleGameOn valid keyGen encrypt A₀.toWordCPAAdversary false n))
        (ProbComp.eval
          (Encryption.cpaOracleGameOn valid keyGen encrypt A₀.toWordCPAAdversary true n)) =
      Game.advantage (ProbComp.eval (Encryption.gameOn valid keyGen encrypt A₀ false n))
        (ProbComp.eval (Encryption.gameOn valid keyGen encrypt A₀ true n)) ∧
    ProbComp.eval (Encryption.cpaOracleGameOn valid keyGen encrypt A false n) =
      ProbComp.eval (Encryption.gameOn valid keyGen encrypt A.toPureAdversary false n) ∧
    ProbComp.eval (Encryption.runWithEncryption encrypt n [] (A.choose n [])) =
      ProbComp.eval (Encryption.runWithEncryption (fun _ _ _ => pure []) n [] (A.choose n [])) ∧
    Game.advantage (ProbComp.eval (Encryption.cpaOracleGameOn valid keyGen encrypt A false n))
        (ProbComp.eval (Encryption.cpaOracleGameOn valid keyGen encrypt A true n)) < 1 ∧
    Encryption.INDCPAOn valid Encoding.encBits keyGen encrypt := by
  refine ⟨Encryption.advantage_cpaOracleGameOn_eq_gameOn valid keyGen encrypt A n,
    Encryption.eval_gameOn_toAdversary_eq_cpaExperiment valid keyGen encrypt decrypt A false n,
    Encryption.advantage_cpaOracleGameOn_eq_cpaOracleExperiment valid keyGen encrypt decrypt A n,
    Encryption.isQueryBounded_toWordCPAAdversary A₀ n [] [] [],
    Encryption.WordAdversary.isPPT_toWordCPAAdversary hA₀,
    Encryption.eval_cpaOracleGameOn_toWordCPAAdversary valid keyGen encrypt A₀ true n,
    Encryption.advantage_cpaOracleGameOn_toWordCPAAdversary valid keyGen encrypt A₀ n,
    Encryption.eval_cpaOracleGameOn_eq_gameOn_toPureAdversary valid keyGen encrypt A false n hc
      hg,
    Encryption.eval_runWithEncryption_eq_of_isQueryBounded_zero encrypt (fun _ _ _ => pure [])
      (hc []),
    lt_of_le_of_lt
      (Encryption.cpaOracleGameOn_indistinguishableWithin_unbounded valid keyGen encrypt hE n () A
        trivial)
      hεu,
    Encryption.wordINDCPAOracleOn_implies_indcpaOn hsec⟩

/-- Explicit clocked `MultiTapePTM.runOracle` reduction (`clockedCPAToWordAdversary`), `< 1`
advantage bound, and asymptotic `WordINDCPAOracleOn` / `WordINDCPAOracle` recovery. -/
example
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hencrypt : IsPPTOn Encryption.encEncryptInput Encoding.encBits
      (fun p => encrypt p.1 p.2.1 p.2.2))
    {kC kG : ℕ} {ControlC ControlG : Type} [Finite ControlC] [Finite ControlG]
    (machineChoose : _root_.Turing.MultiTapePTM kC Bool ControlC Unit)
    (machineGuess : _root_.Turing.MultiTapePTM kG Bool ControlG Unit)
    (clockChoose : ℕ → List Bool → ℕ)
    (clockGuess : ℕ → List Bool → List Bool → ℕ)
    (hclockC : _root_.Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool => clockChoose p.1 p.2)
      (Encoding.encProd _root_.Turing.MultiTapeTM.encUnary Encoding.encBits)
      _root_.Turing.MultiTapeTM.encUnary)
    (hclockG : _root_.Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => clockGuess p.1 p.2.1 p.2.2)
      (Encoding.encProd _root_.Turing.MultiTapeTM.encUnary
        (Encoding.encProd Encoding.encBits Encoding.encBits))
      _root_.Turing.MultiTapeTM.encUnary)
    (adversary : Encryption.WordCPAAdversary)
    {tChoose : ℕ × List Bool → ℕ} {tGuess : ℕ × List Bool × List Bool → ℕ}
    (hchoose : ComputesOracleInTimeOn
      (Encoding.encProd _root_.Turing.MultiTapeTM.encUnary Encoding.encBits)
      (Encryption.encChoiceOut Encoding.encBits) tChoose
      (fun p => adversary.choose p.1 p.2))
    (hguess : ComputesOracleInTimeOn
      (Encoding.encProd _root_.Turing.MultiTapeTM.encUnary
        (Encoding.encProd Encoding.encBits Encoding.encBits))
      Encoding.encBool tGuess (fun p => adversary.guess p.1 p.2.1 p.2.2))
    (hleC : ∀ n pk, tChoose (n, pk) ≤ clockChoose n pk)
    (hleG : ∀ n st ct, tGuess (n, st, ct) ≤ clockGuess n st ct)
    {ε : ℕ → Encryption.StageControlProfile → ℝ≥0}
    (hEneg : Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (Encryption.gameOn valid keyGen encrypt A false m))
      (fun A m => ProbComp.eval (Encryption.gameOn valid keyGen encrypt A true m))
      (Encryption.WithinStageControl Encoding.encBits) ε)
    (hneg : ∀ B : Encryption.StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
      Negligible fun n => ε n B)
    (hEeq : Game.IndistinguishableWithin
      (fun A m => ProbComp.eval (Encryption.gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        keyGen encrypt A false m))
      (fun A m => ProbComp.eval (Encryption.gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        keyGen encrypt A true m))
      (Encryption.WithinStageControl Encoding.encBits) ε)
    (n : ℕ)
    (hε : ∀ B : Encryption.StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile → ε n B < 1)
    (hrunC : ∀ pk (State : Type)
      (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle
          (Encryption.encChoiceOut Encoding.encBits <$> adversary.choose n pk) s =
        ProbOracleComp.runWith oracle
          (machineChoose.runOracle (clockChoose n pk)
            (Encoding.encProd _root_.Turing.MultiTapeTM.encUnary Encoding.encBits (n, pk))) s ∧
      ∀ final ∈ (ProbOracleComp.runWith oracle
          (machineChoose.runOracleConfigFrom (clockChoose n pk)
            (machineChoose.initialConfig
              (Encoding.encProd _root_.Turing.MultiTapeTM.encUnary
                Encoding.encBits (n, pk)))) s).support,
        final.1.tapes.state = none)
    (hrunG : ∀ st ct (State : Type)
      (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle
          (Encoding.encBool <$> adversary.guess n st ct) s =
        ProbOracleComp.runWith oracle
          (machineGuess.runOracle (clockGuess n st ct)
            (Encoding.encProd _root_.Turing.MultiTapeTM.encUnary
              (Encoding.encProd Encoding.encBits Encoding.encBits) (n, st, ct))) s ∧
      ∀ final ∈ (ProbOracleComp.runWith oracle
          (machineGuess.runOracleConfigFrom (clockGuess n st ct)
            (machineGuess.initialConfig
              (Encoding.encProd _root_.Turing.MultiTapeTM.encUnary
                (Encoding.encProd Encoding.encBits Encoding.encBits) (n, st, ct)))) s).support,
        final.1.tapes.state = none) :
    let W := Encryption.clockedCPAToWordAdversary encrypt machineChoose machineGuess
      clockChoose clockGuess
    W.IsPPT ∧
    (∃ B, PolynomiallyBounded B.choose.profile ∧ PolynomiallyBounded B.guess.profile ∧
      ∀ m, Encryption.WithinStageControl Encoding.encBits m B W) ∧
    ProbComp.eval (Encryption.gameOn valid keyGen encrypt W false n) =
      ProbComp.eval (Encryption.cpaOracleGameOn valid keyGen encrypt adversary false n) ∧
    Game.advantage
        (ProbComp.eval (Encryption.cpaOracleGameOn valid keyGen encrypt adversary false n))
        (ProbComp.eval (Encryption.cpaOracleGameOn valid keyGen encrypt adversary true n)) < 1 ∧
    (∃ (A : Encryption.WordAdversary) (B : Encryption.StageControlProfile),
      A.IsPPT ∧ PolynomiallyBounded B.choose.profile ∧ PolynomiallyBounded B.guess.profile ∧
      (∀ m, Encryption.WithinStageControl Encoding.encBits m B A) ∧
      ∀ v kg bit m,
        ProbComp.eval (Encryption.gameOn v kg encrypt A bit m) =
          ProbComp.eval (Encryption.cpaOracleGameOn v kg encrypt adversary bit m)) ∧
    Encryption.INDCPAOn valid Encoding.encBits keyGen encrypt ∧
    Encryption.WordINDCPAOracleOn valid keyGen encrypt ∧
    Encryption.WordINDCPAOracle keyGen encrypt := by
  intro W
  obtain ⟨B, hBc, hBg, hB⟩ :=
    Encryption.exists_withinStageControl_clockedCPAToWordAdversary machineChoose machineGuess
      hencrypt hclockC hclockG
  refine ⟨Encryption.isPPT_clockedCPAToWordAdversary machineChoose machineGuess hencrypt hclockC
      hclockG,
    Encryption.exists_withinStageControl_clockedCPAToWordAdversary machineChoose machineGuess
      hencrypt hclockC hclockG,
    Encryption.eval_gameOn_clockedCPAToWordAdversary valid keyGen encrypt machineChoose machineGuess
      clockChoose clockGuess adversary (fun pk => clockChoose n pk)
      (fun st ct => clockGuess n st ct) false n hrunC (fun _ => le_rfl) hrunG (fun _ _ => le_rfl),
    lt_of_le_of_lt
      (Encryption.advantage_cpaOracleGameOn_le_of_runOracle hEneg machineChoose machineGuess
        clockChoose clockGuess adversary (fun pk => clockChoose n pk)
        (fun st ct => clockGuess n st ct) n hrunC (fun _ => le_rfl) hrunG (fun _ _ => le_rfl)
        (hB n))
      (hε B hBc hBg),
    Encryption.exists_uniform_wordAdversary_of_computesOracleInTime hencrypt hchoose hguess hclockC
      hleC hclockG hleG,
    Encryption.indcpaOn_of_withinStageControl hEneg hneg,
    Encryption.wordINDCPAOracleOn_of_eavesdrop_controlWithin hencrypt hEneg hneg,
    Encryption.wordINDCPAOracle_of_eavesdrop_controlWithin hencrypt hEeq hneg⟩

/-- Concrete `1`-query deterministic CPA break (`detCPAOracleAdversary`), `parityMask` correctness
and PPT realization, and `3 * n + 1`-step vs. `10`-step separation (`= 0` vs. `= 1`). -/
example (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval (Encryption.parityMaskKeyGen n)).support)
    (b : Bool) (ct : List Bool)
    (hct : ct ∈ (ProbComp.eval (Encryption.parityMaskEncrypt n keys.1 [b])).support)
    (A : Encryption.WordAdversary) {t : ℕ × List Bool → ℕ}
    (hcomp : ComputesInTimeOn
      (Encoding.encProd _root_.Turing.MultiTapeTM.encUnary Encoding.encBits)
      (Encryption.encChoiceOut Encoding.encBits) t
      (fun p => A.choose p.1 p.2))
    (hle : ∀ pk : List Bool, pk.length = n + 1 → t (n, pk) ≤ 3 * n + 1)
    (B : Encryption.StageControlProfile)
    (hAB : Encryption.WithinStageControl Encoding.encBits n B A)
    (hleB : B.choose.profile (3 * n + 2) ≤ 3 * n + 1) :
    Encryption.parityMaskDecrypt n keys.2 ct = some [b] ∧
    IsPPTOn _root_.Turing.MultiTapeTM.encUnary
      (Encoding.encProd Encoding.encBits Encoding.encBits)
      Encryption.parityMaskKeyGen ∧
    IsPPTOn Encryption.encEncryptInput Encoding.encBits
      (fun p => Encryption.parityMaskEncrypt p.1 p.2.1 p.2.2) ∧
    (((Encryption.detCPAOracleAdversary (fun _ => [false]) (fun _ => [true])).choose n
        []).IsQueryBounded 0 ∧
      ((Encryption.detCPAOracleAdversary (fun _ => [false]) (fun _ => [true])).guess n []
        []).IsQueryBounded 1) ∧
    (Encryption.detCPAOracleAdversary (fun _ => [false]) (fun _ => [true])).IsPPT ∧
    ComputesOracleInTimeOn
      (Encoding.encProd _root_.Turing.MultiTapeTM.encUnary Encoding.encBits)
      (Encryption.encChoiceOut Encoding.encBits)
      (fun _ => 10)
      (fun p => (Encryption.detCPAOracleAdversary (fun _ => [false])
        (fun _ => [true])).choose p.1 p.2) ∧
    ProbComp.eval (Encryption.cpaOracleGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
      Encryption.parityMaskKeyGen Encryption.parityMaskEncrypt
      (Encryption.detCPAOracleAdversary (fun _ => [false]) (fun _ => [true])) false n) =
      PMF.pure false ∧
    ProbComp.eval (Encryption.cpaOracleGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
      Encryption.parityMaskKeyGen Encryption.parityMaskEncrypt
      (Encryption.detCPAOracleAdversary (fun _ => [false]) (fun _ => [true])) true n) =
      PMF.pure true ∧
    Game.advantage
        (ProbComp.eval (Encryption.cpaOracleGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
          Encryption.parityMaskKeyGen Encryption.parityMaskEncrypt
          (Encryption.detCPAOracleAdversary (fun _ => [false]) (fun _ => [true])) false n))
        (ProbComp.eval (Encryption.cpaOracleGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
          Encryption.parityMaskKeyGen Encryption.parityMaskEncrypt
          (Encryption.detCPAOracleAdversary (fun _ => [false]) (fun _ => [true])) true n)) =
      1 ∧
    Game.advantage
        (ProbComp.eval (Encryption.game Encryption.parityMaskKeyGen
          Encryption.parityMaskEncrypt A false n))
        (ProbComp.eval (Encryption.game Encryption.parityMaskKeyGen
          Encryption.parityMaskEncrypt A true n)) = 0 ∧
    ¬ Game.IndistinguishableWithin
      (fun X m => ProbComp.eval (Encryption.cpaOracleGameOn
        (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        Encryption.parityMaskKeyGen Encryption.parityMaskEncrypt X false m))
      (fun X m => ProbComp.eval (Encryption.cpaOracleGameOn
        (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        Encryption.parityMaskKeyGen Encryption.parityMaskEncrypt X true m))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) ∧
    ¬ Encryption.WordINDCPAOracleOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
      Encryption.parityMaskKeyGen Encryption.parityMaskEncrypt ∧
    ¬ Encryption.WordINDCPAOracle Encryption.parityMaskKeyGen Encryption.parityMaskEncrypt := by
  have hm₀ : _root_.Turing.MultiTapeTM.ComputableInPolyTime (fun _ : ℕ => [false])
      _root_.Turing.MultiTapeTM.encUnary Encoding.encBits :=
    _root_.Turing.MultiTapeTM.ComputableInPolyTime.const [false]
  have hm₁ : _root_.Turing.MultiTapeTM.ComputableInPolyTime (fun _ : ℕ => [true])
      _root_.Turing.MultiTapeTM.encUnary Encoding.encBits :=
    _root_.Turing.MultiTapeTM.ComputableInPolyTime.const [true]
  refine ⟨Encryption.parityMask_correct n keys hkeys b ct hct,
    Encryption.isPPTOn_parityMaskKeyGen,
    Encryption.isPPTOn_parityMaskEncrypt,
    Encryption.isQueryBounded_detCPAOracleAdversary _ _ n [] [] [],
    Encryption.isPPT_detCPAOracleAdversary hm₀ hm₁,
    Encryption.computesOracleInTimeOn_detCPAOracle_choose,
    Encryption.eval_cpaOracleGameOn_detCPAOracleAdversary_false _ _ _ _ _ n fun k _ =>
      ⟨[false ^^ BitString.wordParity k.1], by simp [Encryption.parityMaskEncrypt]⟩,
    Encryption.eval_cpaOracleGameOn_detCPAOracleAdversary_true _ _ _ _ _ n (fun _ _ => rfl)
      fun k _ c₁ hc₁ hc₀ => by
        simp only [Encryption.parityMaskEncrypt, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hc₁ hc₀
        subst hc₁
        cases BitString.wordParity k.1 <;> simp at hc₀,
    Encryption.advantage_cpaOracleGameOn_parityMask_detCPAOracleAdversary n,
    ?_,
    Encryption.not_indistinguishableWithin_cpaOracle_parityMask (n := n) (r := ()) trivial
      (by norm_num),
    Encryption.not_wordINDCPAOracleOn_of_deterministic _ _ _ 0 hm₀ hm₁ (fun _ _ _ _ => rfl)
      (fun _ _ k _ => ⟨[false ^^ BitString.wordParity k.1], by simp [Encryption.parityMaskEncrypt]⟩)
      (fun _ _ k _ c₁ hc₁ hc₀ => by
        simp only [Encryption.parityMaskEncrypt, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hc₁ hc₀
        subst hc₁
        cases BitString.wordParity k.1 <;> simp at hc₀),
    Encryption.not_wordINDCPAOracle_parityMask⟩
  have hzero := Encryption.advantage_game_parityMask_eq_zero_of_steps_le A n hcomp hle
  have _ := Encryption.advantage_game_parityMask_withinStageControl_eq_zero A B n hAB hleB
  exact hzero

/-- Direct `advantage_cpaOracleGameOn_detCPAOracleAdversary` equality check. -/
example (n : ℕ) :
    Game.advantage
        (ProbComp.eval (Encryption.cpaOracleGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
          Encryption.parityMaskKeyGen Encryption.parityMaskEncrypt
          (Encryption.detCPAOracleAdversary (fun _ => [false]) (fun _ => [true])) false n))
        (ProbComp.eval (Encryption.cpaOracleGameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
          Encryption.parityMaskKeyGen Encryption.parityMaskEncrypt
          (Encryption.detCPAOracleAdversary (fun _ => [false]) (fun _ => [true])) true n)) =
      1 :=
  Encryption.advantage_cpaOracleGameOn_detCPAOracleAdversary
    (fun _ _ m₀ m₁ => m₀.length == m₁.length) Encryption.parityMaskKeyGen
    Encryption.parityMaskEncrypt (fun _ => [false]) (fun _ => [true]) n
    (fun _ _ => rfl)
    (fun k _ => ⟨[false ^^ BitString.wordParity k.1], by simp [Encryption.parityMaskEncrypt]⟩)
    (fun k _ c₁ hc₁ hc₀ => by
      simp only [Encryption.parityMaskEncrypt, List.headD_cons, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hc₁ hc₀
      subst hc₁
      cases BitString.wordParity k.1 <;> simp at hc₀)

end PublicKeyCPAConcreteTests
