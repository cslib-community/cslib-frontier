/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DesignatedVerifierSig.Scheme
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.ForkingReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
import CslibFrontier.Computability.Probabilistic.OracleSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT

/-!
# One native pass of the DVS forking reduction

This module realizes one native pass (`dvsForkPass`) of `ForkingReduction.program` for a native
DVS word forger (`savedWordReplay`), proves that the pass is uniform strict PPT in its full
input, and establishes exact agreement (`eval_dvsForkPass`) with `OracleComp.forkingAlgorithm`
over `ForkingReduction.program`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.DVSWordTranscript`, `DVSForkEntry`, `DVSForkState`,
  `DVSForkBanks`, `DVSForkPassInput`: `enc_structure`-encoded data structures of one native pass.
* `Cslib.Crypto.PrimeOrderGroupFamily.dvsForkStep`, `dvsForkRun`, `dvsForkFinish`, `dvsForkPass`:
  the step handler, guarded saved-coin replay run, final check, and combined native pass.
* `Cslib.Crypto.PrimeOrderGroupFamily.DVSForkTranscript`, `dvsSigner`, `dvsCheck`,
  `dvsDecodedForger`: typed `ForkingReduction` components matching `dvsForkPass`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_dvsForkStep`,
  `isPPTOn_dvsForkRun`, `computableInPolyTime_dvsForkFinish`, `isPPTOn_dvsForkPass`:
  polynomial-time and uniform strict-PPT certificates for every replay machine.
* `Cslib.Crypto.PrimeOrderGroupFamily.dvsRejectsProgrammed`: programmed oracle queries are never
  fresh once their message is logged.
* `Cslib.Crypto.PrimeOrderGroupFamily.eval_dvsForkPass`: exact agreement between `dvsForkPass` and
  `OracleComp.forkingAlgorithm` on `ForkingReduction.program`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 19.6.1.
* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Lemma 1.
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.SigmaProtocol Protocols.ROMSignature
open scoped ENNReal NNReal

/-! ### 1. Native pass structures and `enc_structure` encodings -/

/-- Simulated transcript stored in a native DVS pass: commitment words, challenge, and signature. -/
structure DVSWordTranscript where
  /-- Encoded signer-branch commitment `R₁`. -/
  r1Word : List Bool
  /-- Encoded verifier-branch commitment `R₂`. -/
  r2Word : List Bool
  /-- Simulated challenge word. -/
  challengeWord : List Bool
  /-- Encoded DVS signature `encDVSSigWord`. -/
  sigWord : List Bool

/-- Encoding of `DVSWordTranscript` as framed word components. -/
enc_structure encDVSWordTranscript : DVSWordTranscript where
  r1Word : encBits, r2Word : encBits, challengeWord : encBits, sigWord : encBits

/-- Table entry in a native DVS forking pass. -/
structure DVSForkEntry where
  /-- Encoded `DVSHashQuery` hash point. -/
  point : List Bool
  /-- Challenge word at `point`. -/
  challenge : List Bool
  /-- `0` when programmed by signing; `i + 1` for the pass's own hash query number `i`. -/
  tag : ℕ

/-- Encoding of `DVSForkEntry`, with `tag` in unary. -/
enc_structure encDVSForkEntry : DVSForkEntry where
  point : encBits, challenge : encBits, tag : encUnary

/-- State of a native DVS forking pass. -/
structure DVSForkState where
  /-- Oracle table, newest entry first. -/
  table : List DVSForkEntry
  /-- Signed message words, newest first. -/
  log : List (List Bool)
  /-- Number of the pass's own hash queries. -/
  count : ℕ
  /-- Number of handled calls (and consumed transcripts). -/
  used : ℕ

/-- Encoding of `DVSForkState`, with counters in unary. -/
enc_structure encDVSForkState : DVSForkState where
  table : (encList encDVSForkEntry), log : (encList encBits), count : encUnary, used : encUnary

/-- Presampled values and fixed public-key words of a native DVS pass. -/
structure DVSForkBanks where
  /-- Encoded signer public key `pkS`. -/
  pkSWord : List Bool
  /-- Encoded designated-verifier public key `pkV`. -/
  pkVWord : List Bool
  /-- Simulated transcripts, one consumed per call. -/
  transcripts : List DVSWordTranscript
  /-- Challenge answers, one consumed per own hash query. -/
  answers : List (List Bool)

/-- Encoding of `DVSForkBanks`. -/
enc_structure encDVSForkBanks : DVSForkBanks where
  pkSWord : encBits, pkVWord : encBits, transcripts : (encList encDVSWordTranscript),
  answers : (encList encBits)

/-- Input of one native DVS forking pass. -/
structure DVSForkPassInput where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Encoded `DVSPublicKey` passed to the forger. -/
  publicKey : List Bool
  /-- Saved coin tape. -/
  tape : List Bool
  /-- Fixed key words and presampled transcripts/answers. -/
  banks : DVSForkBanks

/-- Encoding of `DVSForkPassInput`. -/
enc_structure encDVSForkPassInput : DVSForkPassInput where
  secParam : encUnary, publicKey : encBits, tape : encBits, banks : encDVSForkBanks

/-! ### 2. Native step and strict-PPT run certificate -/

/-- One raw step of the native DVS pass. Signing consumes `transcripts[used]` and programs
`encDVSHashQuery ⟨pkSWord, pkVWord, r1Word, r2Word, word⟩`; hashing hits `table` or draws the
next answer from `banks.answers`. -/
def dvsForkStep (banks : DVSForkBanks) (request : Bool × List Bool) (state : DVSForkState) :
    List Bool × DVSForkState :=
  let (hash, word) := request
  if hash then
    match state.table.find? (fun entry => entry.point == word) with
    | some entry => (entry.challenge, { state with used := state.used + 1 })
    | none =>
      match banks.answers[state.count]? with
      | some challenge =>
        (challenge, ⟨⟨word, challenge, state.count + 1⟩ :: state.table, state.log,
          state.count + 1, state.used + 1⟩)
      | none => ([], { state with used := state.used + 1 })
  else
    let tr := banks.transcripts.getD state.used ⟨[], [], [], []⟩
    let pt := encDVSHashQuery ⟨banks.pkSWord, banks.pkVWord, tr.r1Word, tr.r2Word, word⟩
    (tr.sigWord,
      ⟨⟨pt, tr.challengeWord, 0⟩ :: state.table, word :: state.log, state.count, state.used + 1⟩)

private abbrev DVSStepInput := DVSForkBanks × (Bool × List Bool) × DVSForkState

private abbrev encDVSStepInput : DVSStepInput ↪ List Bool :=
  encProd encDVSForkBanks (encProd (encProd encBool encBits) encDVSForkState)

@[fun_prop]
private theorem computableInPolyTime_encDVSHashQuery {α : Type} {enc : α ↪ List Bool}
    {f : α → DVSHashQuery} (hf : ComputableInPolyTime f enc encDVSHashQuery) :
    ComputableInPolyTime (fun a => encDVSHashQuery (f a)) enc encBits :=
  hf.encoding_comp

private def dvsForkSignFrom (p : DVSStepInput × DVSWordTranscript) : List Bool × DVSForkState :=
  let pt := encDVSHashQuery ⟨p.1.1.pkSWord, p.1.1.pkVWord, p.2.r1Word, p.2.r2Word, p.1.2.1.2⟩
  (p.2.sigWord,
    ⟨⟨pt, p.2.challengeWord, 0⟩ :: p.1.2.2.table, p.1.2.1.2 :: p.1.2.2.log, p.1.2.2.count,
      p.1.2.2.used + 1⟩)

private def dvsForkFreshFrom (p : DVSStepInput × List Bool) : List Bool × DVSForkState :=
  (p.2, ⟨⟨p.1.2.1.2, p.2, p.1.2.2.count + 1⟩ :: p.1.2.2.table, p.1.2.2.log,
    p.1.2.2.count + 1, p.1.2.2.used + 1⟩)

private def dvsForkSkipWith (p : DVSStepInput × List Bool) : List Bool × DVSForkState :=
  (p.2, { p.1.2.2 with used := p.1.2.2.used + 1 })

private def dvsForkStepProj (x : DVSStepInput) : List Bool × DVSForkState :=
  if x.2.1.1 then
    (x.2.2.table.find? (fun entry => entry.point == x.2.1.2)).elim
      ((x.1.answers[x.2.2.count]?).elim (dvsForkSkipWith (x, [])) fun c =>
        dvsForkFreshFrom (x, c))
      fun entry => dvsForkSkipWith (x, entry.challenge)
  else dvsForkSignFrom (x, x.1.transcripts.getD x.2.2.used ⟨[], [], [], []⟩)

private theorem dvsForkStep_eq_proj (x : DVSStepInput) :
    dvsForkStep x.1 x.2.1 x.2.2 = dvsForkStepProj x := by
  obtain ⟨banks, ⟨hash, word⟩, state⟩ := x
  cases hash
  · rfl
  · simp only [dvsForkStep, dvsForkStepProj, ite_true]
    cases state.table.find? (fun entry => entry.point == word) with
    | some _ => rfl
    | none => cases banks.answers[state.count]? <;> rfl

/-- `dvsForkStep` is computable in polynomial time. -/
theorem computableInPolyTime_dvsForkStep :
    ComputableInPolyTime (fun (banks, request, state) => dvsForkStep banks request state)
      (encProd encDVSForkBanks (encProd (encProd encBool encBits) encDVSForkState))
      (encProd encBits encDVSForkState) := by
  have h : (fun (banks, request, state) => dvsForkStep banks request state) = dvsForkStepProj :=
    funext dvsForkStep_eq_proj
  rw [h]
  have hsign : ComputableInPolyTime dvsForkSignFrom
      (encProd encDVSStepInput encDVSWordTranscript) (encProd encBits encDVSForkState) := by
    unfold dvsForkSignFrom
    fun_prop
  have hfresh : ComputableInPolyTime dvsForkFreshFrom (encProd encDVSStepInput encBits)
      (encProd encBits encDVSForkState) := by
    unfold dvsForkFreshFrom; fun_prop
  have hskip : ComputableInPolyTime dvsForkSkipWith (encProd encDVSStepInput encBits)
      (encProd encBits encDVSForkState) := by
    unfold dvsForkSkipWith; fun_prop
  have hid : ComputableInPolyTime (fun x : DVSStepInput => x) encDVSStepInput encDVSStepInput := by
    fun_prop
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun x (entry : DVSForkEntry) => entry.point == x.2.1.2)
    (show ComputableInPolyTime (fun x : DVSStepInput => x.2.2.table) encDVSStepInput
      (encList encDVSForkEntry) by fun_prop) (by fun_prop)
  have hanswer := ComputableInPolyTime.getElem? (encA := encBits)
    (show ComputableInPolyTime (fun x : DVSStepInput => x.1.answers) encDVSStepInput
      (encList encBits) by fun_prop)
    (show ComputableInPolyTime (fun x : DVSStepInput => x.2.2.count) encDVSStepInput
      encUnary by fun_prop)
  have hmiss := ComputableInPolyTime.optionElimWithInput hanswer
    (hskip.comp (hid.prod (ComputableInPolyTime.const [])))
    (body := fun x c => dvsForkFreshFrom (x, c)) hfresh
  have hhash := ComputableInPolyTime.optionElimWithInput hfind hmiss
    (body := fun x entry => dvsForkSkipWith (x, entry.challenge)) (hskip.comp (by fun_prop))
  have hread := ComputableInPolyTime.listGetDWithInput
    (show ComputableInPolyTime (fun x : DVSStepInput => x.1.transcripts) encDVSStepInput
      (encList encDVSWordTranscript) by fun_prop)
    (show ComputableInPolyTime (fun x : DVSStepInput => x.2.2.used) encDVSStepInput
      encUnary by fun_prop) ⟨[], [], [], []⟩
  exact ComputableInPolyTime.ite'
    (show ComputableInPolyTime (fun x : DVSStepInput => x.2.1.1) encDVSStepInput encBool by
      fun_prop)
    hhash (hsign.comp (hid.prod hread))

/-- Run a guarded saved-coin replay of a native forger against `dvsForkStep`. -/
noncomputable def dvsForkRun {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (input : DVSForkPassInput) : ProbComp ((List Bool × List Bool) × DVSForkState) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (fun request state => pure (dvsForkStep input.banks request state)))
    (savedWordReplay machine (fun op word => ProbOracleComp.query (op, word)) c e keyC keyD
      (input.secParam, input.publicKey, input.tape))).run ⟨[], [], 0, 0⟩

private def DVSForkInvariant (banks : DVSForkBanks) (state : DVSForkState) : Prop :=
  ∀ entry ∈ state.table, entry.challenge.length ≤ (encDVSForkBanks banks).length

private theorem dvsForkStep_invariant_false (banks : DVSForkBanks) (word : List Bool)
    (state : DVSForkState) (h : DVSForkInvariant banks state) :
    DVSForkInvariant banks (dvsForkStep banks (false, word) state).2 ∧
      (dvsForkStep banks (false, word) state).1.length ≤ 128 * (encDVSForkBanks banks).length + 1 ∧
      (encDVSForkState (dvsForkStep banks (false, word) state).2).length ≤
        (encDVSForkState state).length +
          128 * ((encDVSForkBanks banks).length + word.length + 1) := by
  obtain ⟨pkS, pkV, trs, ans⟩ := banks
  obtain ⟨table, log, count, used⟩ := state
  have hbanks : pkS.length + pkV.length +
      (encList encDVSWordTranscript trs).length + (encList encBits ans).length ≤
      (encDVSForkBanks ⟨pkS, pkV, trs, ans⟩).length := by
    enc_len [encDVSForkBanks_apply]
  have hmem : (encDVSWordTranscript (trs.getD used ⟨[], [], [], []⟩)).length ≤
      (encList encDVSWordTranscript trs).length + 4 := by
    rw [List.getD_eq_getElem?_getD]
    cases hget : trs[used]? with
    | none => simp [encDVSWordTranscript_apply]
    | some tr =>
      have htr := length_le_encList_of_mem encDVSWordTranscript (List.mem_of_getElem? hget)
      simp only [Option.getD_some]; omega
  simp only [dvsForkStep, Bool.false_eq_true, ite_false]
  generalize trs.getD used ⟨[], [], [], []⟩ = tr at hmem ⊢
  obtain ⟨r1, r2, ch, sw⟩ := tr
  refine ⟨?_, ?_, ?_⟩
  · intro entry hentry
    rcases List.mem_cons.mp hentry with rfl | hentry
    · dsimp only; enc_len [encDVSWordTranscript_apply] at hmem hbanks ⊢
    · exact h entry hentry
  · enc_len [encDVSWordTranscript_apply] at hmem hbanks ⊢
  · enc_len [encDVSForkState_apply, encDVSForkEntry_apply, encDVSHashQuery_apply,
      encDVSWordTranscript_apply] at hmem hbanks ⊢

private theorem dvsForkStep_invariant_true (banks : DVSForkBanks) (word : List Bool)
    (state : DVSForkState) (h : DVSForkInvariant banks state) :
    DVSForkInvariant banks (dvsForkStep banks (true, word) state).2 ∧
      (dvsForkStep banks (true, word) state).1.length ≤ 128 * (encDVSForkBanks banks).length + 1 ∧
      (encDVSForkState (dvsForkStep banks (true, word) state).2).length ≤
        (encDVSForkState state).length +
          128 * ((encDVSForkBanks banks).length + word.length + 1) := by
  obtain ⟨pkS, pkV, trs, ans⟩ := banks
  obtain ⟨table, log, count, used⟩ := state
  simp only [dvsForkStep, ite_true]
  cases hfind : table.find? (fun entry => entry.point == word) with
  | some entry =>
    have hch := h _ (List.mem_of_find?_eq_some hfind)
    refine ⟨h, by dsimp only at hch ⊢; omega, ?_⟩
    enc_len [encDVSForkState_apply]
  | none =>
    cases hget : ans[count]? with
    | none => exact ⟨h, by simp, by enc_len [encDVSForkState_apply]⟩
    | some ch =>
      have hch := length_le_encList_of_mem encBits (List.mem_of_getElem? hget)
      simp only [encBits_apply] at hch
      have hcount : count < ans.length := (List.getElem?_eq_some_iff.mp hget).1
      have hlen := length_le_length_encList encBits ans
      have hbanks : (encList encBits ans).length ≤
          (encDVSForkBanks ⟨pkS, pkV, trs, ans⟩).length := by
        enc_len [encDVSForkBanks_apply]
      refine ⟨?_, ?_, ?_⟩
      · intro entry hentry
        rcases List.mem_cons.mp hentry with rfl | hentry
        · dsimp only; omega
        · exact h entry hentry
      · dsimp only; omega
      · enc_len [encDVSForkState_apply, encDVSForkEntry_apply] at hch ⊢

/-- `dvsForkRun` is uniformly strict PPT in `encDVSForkPassInput`. -/
theorem isPPTOn_dvsForkRun {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn encDVSForkPassInput (encProd (encProd encBits encBits) encDVSForkState)
      (dvsForkRun machine c e keyC keyD) := by
  have hhandler : IsPPTOn
      (encProd encDVSForkPassInput (encProd (encProd encBool encBits) encDVSForkState))
      (encProd encBits encDVSForkState)
      (fun (caller, request, state) => pure (dvsForkStep caller.banks request state)) :=
    (computableInPolyTime_dvsForkStep.comp
      (show ComputableInPolyTime
        (fun x : DVSForkPassInput × (Bool × List Bool) × DVSForkState =>
          (x.1.banks, x.2.1, x.2.2)) _ _ by fun_prop)).isPPTOn
  refine (isOraclePPTOn_savedWordReplay machine c e keyC keyD).run_interpret_preprocess
    (input := encDVSForkPassInput) (operationEncoding := encBool)
    (stateEncoding := encDVSForkState)
    (handler := fun caller request state => pure (dvsForkStep caller.banks request state))
    (prepare := fun caller : DVSForkPassInput =>
      (caller.secParam, caller.publicKey, caller.tape))
    (initial := fun _ => (⟨[], [], 0, 0⟩ : DVSForkState))
    (resources := fun caller word =>
      128 * ((encDVSForkPassInput caller).length + word.length + 1))
    (by fun_prop) hhandler (ComputableInPolyTime.const _)
    (fun caller state => DVSForkInvariant caller.banks state) (fun _ _ => by simp)
    (by fun_prop) ?_
  intro caller request state hstate result hresult
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hresult
  subst hresult
  have hbanks : (encDVSForkBanks caller.banks).length ≤
      (encDVSForkPassInput caller).length := by
    enc_len [encDVSForkPassInput_apply]
  obtain ⟨op, w⟩ := request
  cases op with
  | false =>
    have hstep := dvsForkStep_invariant_false caller.banks w state hstate
    exact ⟨hstep.1, by dsimp only; omega, by dsimp only; omega⟩
  | true =>
    have hstep := dvsForkStep_invariant_true caller.banks w state hstate
    exact ⟨hstep.1, by dsimp only; omega, by dsimp only; omega⟩

/-! ### 3. Final check and native pass -/

variable (F : PrimeOrderGroupFamily)

/-- Final check of one native DVS pass: decodes `(pkWord, sigWord)`, recovers `(R₁, R₂)` via
`dvsCommitWords`, looks up `encDVSHashQuery ⟨pkS, pkV, R₁, R₂, msg⟩` in `state.table` or reads
`answers[state.count]?`, verifies `dvsVerifyBits`, checks freshness `!state.log.contains msg`,
and returns `(tagOrZero, challenge, sigWord)`. -/
def dvsForkFinish (d : F.Desc) (pkWord : List Bool) (answers : List (List Bool))
    (out : (List Bool × List Bool) × DVSForkState) : ℕ × List Bool × List Bool :=
  let ((msg, sigWord), state) := out
  let pk := dvsPKDecoder.decode pkWord
  let sw := dvsSigWordDecoder.decode sigWord
  let r := F.dvsCommitWords d pk.pkSWord pk.pkVWord sw
  let pt := encDVSHashQuery ⟨pk.pkSWord, pk.pkVWord, r.1, r.2, msg⟩
  let (challenge, tag, queries) :=
    (state.table.find? (fun entry => entry.point == pt)).elim
      (answers.getD state.count [], state.count + 1, state.count + 1)
      fun entry => (entry.challenge, entry.tag, state.count)
  let won := F.dvsVerifyBits d sigWord challenge && !state.log.contains msg
  (if won && 0 < tag && tag ≤ answers.length && tag ≤ queries then tag else 0, challenge, sigWord)

private abbrev DVSFinishInput (F : PrimeOrderGroupFamily) :=
  (F.Desc × List Bool × List (List Bool)) × ((List Bool × List Bool) × DVSForkState)

private abbrev encDVSFinishInput : DVSFinishInput F ↪ List Bool :=
  encProd (encProd F.encDesc (encProd encBits (encList encBits)))
    (encProd (encProd encBits encBits) encDVSForkState)

private def dvsFinishPoint (x : DVSFinishInput F) : List Bool :=
  let pk := dvsPKDecoder.decode x.1.2.1
  let sw := dvsSigWordDecoder.decode x.2.1.2
  let r := F.dvsCommitWords x.1.1 pk.pkSWord pk.pkVWord sw
  encDVSHashQuery ⟨pk.pkSWord, pk.pkVWord, r.1, r.2, x.2.1.1⟩

private def dvsForkFinishLookup (x : DVSFinishInput F) : List Bool × ℕ × ℕ :=
  (x.2.2.table.find? (fun entry => entry.point == dvsFinishPoint F x)).elim
    (x.1.2.2.getD x.2.2.count [], x.2.2.count + 1, x.2.2.count + 1)
    fun entry => (entry.challenge, entry.tag, x.2.2.count)

private def dvsForkFinishFrom (p : DVSFinishInput F × (List Bool × ℕ × ℕ)) :
    ℕ × List Bool × List Bool :=
  (if (F.dvsVerifyBits p.1.1.1 p.1.2.1.2 p.2.1 &&
      !p.1.2.2.log.contains p.1.2.1.1) && decide (0 < p.2.2.1) &&
      decide (p.2.2.1 ≤ p.1.1.2.2.length) && decide (p.2.2.1 ≤ p.2.2.2) then p.2.2.1 else 0,
    p.2.1, p.1.2.1.2)

private theorem dvsForkFinish_eq_proj (x : DVSFinishInput F) :
    F.dvsForkFinish x.1.1 x.1.2.1 x.1.2.2 x.2 =
      dvsForkFinishFrom F (x, dvsForkFinishLookup F x) := by
  obtain ⟨⟨d, pk, answers⟩, ⟨msg, sig⟩, state⟩ := x
  rfl

private theorem computableInPolyTime_dvsForkFinish_proj :
    ComputableInPolyTime
      (fun x : DVSFinishInput F => F.dvsForkFinish x.1.1 x.1.2.1 x.1.2.2 x.2)
      (encDVSFinishInput F) (encProd encUnary (encProd encBits encBits)) := by
  rw [show (fun x : DVSFinishInput F => F.dvsForkFinish x.1.1 x.1.2.1 x.1.2.2 x.2) =
      fun x => dvsForkFinishFrom F (x, dvsForkFinishLookup F x) from
      funext (dvsForkFinish_eq_proj F)]
  have hpoint : ComputableInPolyTime (dvsFinishPoint F) (encDVSFinishInput F) encBits := by
    unfold dvsFinishPoint; fun_prop
  have htable : ComputableInPolyTime (fun x : DVSFinishInput F => x.2.2.table)
      (encDVSFinishInput F) (encList encDVSForkEntry) := by fun_prop
  have htest : ComputableInPolyTime
      (fun p : DVSFinishInput F × DVSForkEntry => p.2.point == dvsFinishPoint F p.1)
      (encProd (encDVSFinishInput F) encDVSForkEntry) encBool :=
    (show ComputableInPolyTime (fun p : DVSFinishInput F × DVSForkEntry => p.2.point) _ encBits
      by fun_prop).beq (hpoint.comp (by fun_prop))
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun x (entry : DVSForkEntry) => entry.point == dvsFinishPoint F x) htable htest
  have hfresh := ComputableInPolyTime.listGetDWithInput
    (show ComputableInPolyTime (fun x : DVSFinishInput F => x.1.2.2) (encDVSFinishInput F)
      (encList encBits) by fun_prop)
    (show ComputableInPolyTime (fun x : DVSFinishInput F => x.2.2.count) (encDVSFinishInput F)
      encUnary by fun_prop) []
  have hmiss : ComputableInPolyTime
      (fun x : DVSFinishInput F => (x.1.2.2.getD x.2.2.count [], x.2.2.count + 1, x.2.2.count + 1))
      (encDVSFinishInput F) (encProd encBits (encProd encUnary encUnary)) := by fun_prop
  have hhit : ComputableInPolyTime
      (fun p : DVSFinishInput F × DVSForkEntry => (p.2.challenge, p.2.tag, p.1.2.2.count))
      (encProd (encDVSFinishInput F) encDVSForkEntry)
      (encProd encBits (encProd encUnary encUnary)) := by fun_prop
  have hlookup : ComputableInPolyTime (dvsForkFinishLookup F) (encDVSFinishInput F)
      (encProd encBits (encProd encUnary encUnary)) := by
    unfold dvsForkFinishLookup
    exact ComputableInPolyTime.optionElimWithInput hfind hmiss
      (body := fun x entry => (entry.challenge, entry.tag, x.2.2.count)) hhit
  have hfrom : ComputableInPolyTime (dvsForkFinishFrom F)
      (encProd (encDVSFinishInput F) (encProd encBits (encProd encUnary encUnary)))
      (encProd encUnary (encProd encBits encBits)) := by
    unfold dvsForkFinishFrom; fun_prop
  exact hfrom.comp ((by fun_prop : ComputableInPolyTime (fun x : DVSFinishInput F => x)
    (encDVSFinishInput F) (encDVSFinishInput F)).prod hlookup)

/-- `dvsForkFinish` is computable in polynomial time. -/
theorem computableInPolyTime_dvsForkFinish :
    ComputableInPolyTime (fun ((d, pk, answers), out) => F.dvsForkFinish d pk answers out)
      (encProd (encProd F.encDesc (encProd encBits (encList encBits)))
        (encProd (encProd encBits encBits) encDVSForkState))
      (encProd encUnary (encProd encBits encBits)) :=
  computableInPolyTime_dvsForkFinish_proj F

/-- **One native pass of the DVS forking reduction**. -/
noncomputable def dvsForkPass {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) (d : F.Desc)
    (input : DVSForkPassInput) : ProbComp (ℕ × List Bool × List Bool) :=
  F.dvsForkFinish d input.publicKey input.banks.answers <$>
    dvsForkRun machine c e keyC keyD input

/-- **One native DVS forking pass is uniform strict PPT**. -/
theorem isPPTOn_dvsForkPass {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn (encProd F.encDesc encDVSForkPassInput) (encProd encUnary (encProd encBits encBits))
      (fun (d, input) => F.dvsForkPass machine c e keyC keyD d input) := by
  have hrun := (isPPTOn_dvsForkRun machine c e keyC keyD).preprocess
    (input := encProd F.encDesc encDVSForkPassInput)
    (prepare := fun x : F.Desc × DVSForkPassInput => x.2) (by fun_prop)
  have hprep : ComputableInPolyTime
      (fun p : (F.Desc × DVSForkPassInput) × ((List Bool × List Bool) × DVSForkState) =>
        ((p.1.1, p.1.2.publicKey, p.1.2.banks.answers), p.2))
      (encProd (encProd F.encDesc encDVSForkPassInput)
        (encProd (encProd encBits encBits) encDVSForkState))
      (encDVSFinishInput F) := by fun_prop
  exact (hrun.map_with ((computableInPolyTime_dvsForkFinish_proj F).comp hprep)).congr
    fun _ => rfl

/-! ### 4. Typed `ForkingReduction` components and agreement law -/

/-- Typed presampled transcript carrying key words and `m`-bit challenge for
`ForkingReduction`. -/
structure DVSForkTranscript (m : ℕ) where
  /-- Signer public-key word. -/
  pkSWord : List Bool
  /-- Designated-verifier public-key word. -/
  pkVWord : List Bool
  /-- Signer-branch commitment word `R₁`. -/
  r1Word : List Bool
  /-- Verifier-branch commitment word `R₂`. -/
  r2Word : List Bool
  /-- Simulated `m`-bit challenge. -/
  challenge : BitString m
  /-- Encoded DVS signature `encDVSSigWord`. -/
  sigWord : List Bool

/-- Project a typed `DVSForkTranscript` to the native `DVSWordTranscript`. -/
def DVSForkTranscript.toWord {m : ℕ} (tr : DVSForkTranscript m) : DVSWordTranscript :=
  ⟨tr.r1Word, tr.r2Word, List.ofFn tr.challenge, tr.sigWord⟩

/-- `ForkingReduction.Signer` for DVS simulated transcripts. -/
def dvsSigner (m : ℕ) :
    ForkingReduction.Signer (List Bool) (List Bool) (List Bool) (BitString m) (List Bool)
      (DVSForkTranscript m) where
  fallback := ⟨[], [], [], [], fun _ => false, []⟩
  step tr msg :=
    (tr.sigWord,
      some (encDVSHashQuery ⟨tr.pkSWord, tr.pkVWord, tr.r1Word, tr.r2Word, msg⟩,
        tr.challenge, msg))

/-- `ForkingReduction.Check` for a DVS public key `pkWord` and recovered commitment pair. -/
def dvsCheck (d : F.Desc) (m : ℕ) (pkWord : List Bool) :
    ForkingReduction.Check (List Bool) (List Bool × List Bool) (BitString m) (List Bool)
      (List Bool) (List Bool) where
  point msg r :=
    let pk := dvsPKDecoder.decode pkWord
    encDVSHashQuery ⟨pk.pkSWord, pk.pkVWord, r.1, r.2, msg⟩
  accepts _ r c sigWord :=
    let pk := dvsPKDecoder.decode pkWord
    let sw := dvsSigWordDecoder.decode sigWord
    (F.dvsCommitWords d pk.pkSWord pk.pkVWord sw == r) && F.dvsVerifyBits d sigWord (List.ofFn c)
  fresh msg _ signed := !signed.contains msg

/-- Any hash point programmed by `dvsSigner` embeds the signed message `msg`, so `dvsCheck`
always rejects candidates on previously signed messages. -/
theorem dvsRejectsProgrammed (d : F.Desc) (m : ℕ) (pkWord : List Bool) :
    ForkingReduction.RejectsProgrammed (dvsSigner m) (F.dvsCheck d m pkWord) := by
  intro tr q x c l hr msg r log hpt hl
  simp only [dvsSigner, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, -, rfl⟩ := hr
  simp only [dvsCheck] at hpt ⊢
  have hinj := encDVSHashQuery.injective hpt
  have hmsg : msg = q := congrArg DVSHashQuery.message hinj
  simp [hmsg ▸ hl]

/-- Adapt a native DVS word forger to `ForkingReduction` by decoding its forged signature's
commitment pair `(R₁, R₂)` via `F.dvsCommitWords`. -/
def dvsDecodedForger (d : F.Desc) {Digest : Type}
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) Digest)
    (pkWord : List Bool) (coins : A.Coins) :
    OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) Digest)
      (List Bool × ((List Bool × List Bool) × List Bool)) :=
  let pk := dvsPKDecoder.decode pkWord
  Prod.map id (fun sigWord =>
    (F.dvsCommitWords d pk.pkSWord pk.pkVWord (dvsSigWordDecoder.decode sigWord), sigWord)) <$>
    A.forge pkWord coins

/-- Preserves both call budgets of `A`. -/
theorem callBounded_dvsDecodedForger (d : F.Desc) {Digest : Type}
    {A : Forger (List Bool) (List Bool) (List Bool) (List Bool) Digest} {Qs Qro : ℕ}
    (hA : A.CallBounded Qs Qro) (pkWord : List Bool) (coins : A.Coins) :
    OracleComp.IsCostBounded signingCost (F.dvsDecodedForger d A pkWord coins) Qs ∧
      OracleComp.IsCostBounded hashCost (F.dvsDecodedForger d A pkWord coins) Qro :=
  ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (hA pkWord coins).1,
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (hA pkWord coins).2⟩

section Agreement

open OracleComp

private abbrev DVSTypedState (m : ℕ) :=
  ForkingReduction.State (List Bool) (BitString m) (List Bool) (DVSForkTranscript m)

private def dvsPosTag : Option ℕ → ℕ
  | none => 0
  | some i => i + 1

private def dvsNativeEntry {m : ℕ} : List Bool × BitString m × Option ℕ → DVSForkEntry
  | (x, c, position) => ⟨x, List.ofFn c, dvsPosTag position⟩

private def dvsNativeState {m : ℕ} (st : DVSTypedState m) (used : ℕ) : DVSForkState :=
  ⟨st.table.map dvsNativeEntry, st.log, st.count, used⟩

private noncomputable def dvsTypedRawStep {m : ℕ} (request : Bool × List Bool) :
    StateT (DVSTypedState m) (OracleComp (fun _ : List Bool => BitString m)) (List Bool) :=
  interpret (ForkingReduction.handler (dvsSigner m))
    (wordQuery (encBitString m) request.1 request.2)

private theorem dvsTypedRawStep_false {m : ℕ} (word : List Bool) :
    dvsTypedRawStep (m := m) (false, word) =
      ForkingReduction.handler (dvsSigner m) (Sum.inl word) := by
  simp only [dvsTypedRawStep, wordQuery, interp_norm]

private theorem dvsTypedRawStep_true {m : ℕ} (word : List Bool) :
    dvsTypedRawStep (m := m) (true, word) =
      List.ofFn <$> ForkingReduction.handler (dvsSigner m) (Sum.inr word) := by
  simp only [dvsTypedRawStep, wordQuery, interp_norm]; rfl

private theorem find?_dvsNativeTable {m : ℕ} (table : List (List Bool × BitString m × Option ℕ))
    (word : List Bool) :
    (table.map dvsNativeEntry).find? (fun entry => entry.point == word) =
      (@List.lookup _ _ instBEqOfDecidableEq word table).map
        fun (c, position) => dvsNativeEntry (word, c, position) := by
  induction table with
  | nil => rfl
  | cons entry table ih =>
    obtain ⟨x, c, position⟩ := entry
    by_cases hx : x = word
    · subst hx; simp [dvsNativeEntry]
    · have hx' : @BEq.beq _ instBEqOfDecidableEq word x = false := by simpa using Ne.symm hx
      simp [dvsNativeEntry, List.lookup_cons, hx, hx', ih]

private theorem dvsForkStep_nativeState {m : ℕ} (pkS pkV : List Bool)
    (trs : List (DVSForkTranscript m))
    (htrsPk : ∀ tr ∈ trs, tr.pkSWord = pkS ∧ tr.pkVWord = pkV)
    (answers : List (BitString m)) (default : BitString m) (st : DVSTypedState m) (used : ℕ)
    (hsamples : st.samples = trs.drop used) (hused : used < trs.length)
    (hcount : st.count < answers.length) (request : Bool × List Bool) :
    let run := runWithAnswers default ((dvsTypedRawStep request).run st) (answers.drop st.count)
    dvsForkStep ⟨pkS, pkV, trs.map DVSForkTranscript.toWord, answers.map List.ofFn⟩
        request (dvsNativeState st used) =
      (run.1.1, dvsNativeState run.1.2 (used + 1)) ∧ run.1.2.samples = trs.drop (used + 1) ∧
      run.1.2.count = st.count + run.2.length ∧ run.2.length ≤ 1 := by
  obtain ⟨tr, htr⟩ : ∃ tr, trs[used]? = some tr := ⟨trs[used], List.getElem?_eq_getElem hused⟩
  obtain ⟨hpkS, hpkV⟩ := htrsPk tr (List.mem_of_getElem? htr)
  have hhead : st.samples.headD (dvsSigner m).fallback = tr := by
    rw [hsamples, List.headD_eq_head?_getD, List.head?_drop, htr, Option.getD_some]
  have htail : st.samples.tail = trs.drop (used + 1) := by rw [hsamples, List.tail_drop]
  obtain ⟨answer, hanswer⟩ : ∃ answer, answers[st.count]? = some answer :=
    ⟨answers[st.count], List.getElem?_eq_getElem hcount⟩
  have hnext : (answers.drop st.count).headD default = answer := by
    rw [List.headD_eq_head?_getD, List.head?_drop, hanswer, Option.getD_some]
  obtain ⟨op, word⟩ := request
  cases op with
  | false =>
    have hget : (trs.map DVSForkTranscript.toWord).getD used ⟨[], [], [], []⟩ = tr.toWord := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, htr]; rfl
    dsimp only [dvsSigner] at hhead
    simp only [dvsTypedRawStep_false, ForkingReduction.handler, StateT.run, runWithAnswers_pure,
      dvsSigner, hhead, ForkingReduction.State.record]
    refine ⟨?_, htail, by simp, by simp⟩
    simp only [dvsForkStep, Bool.false_eq_true, ite_false, dvsNativeState, hget,
      DVSForkTranscript.toWord, hpkS, hpkV, List.map_cons, dvsNativeEntry, dvsPosTag]
  | true =>
    simp only [dvsTypedRawStep_true, StateT.run_map, OracleComp.runWithAnswers_map]
    have hfind := find?_dvsNativeTable st.table word
    cases hlookup : @List.lookup _ _ instBEqOfDecidableEq word st.table with
    | some entry =>
      obtain ⟨c', position⟩ := entry
      have hrun : (ForkingReduction.handler (dvsSigner m) (Sum.inr word)).run st =
          pure (c', { st with samples := st.samples.tail }) := by
        simp only [ForkingReduction.handler, StateT.run, hlookup]
      rw [hrun, runWithAnswers_pure]
      refine ⟨?_, htail, by simp, by simp⟩
      rw [hlookup] at hfind
      simp only [dvsForkStep, ite_true, dvsNativeState, hfind, Option.map_some, dvsNativeEntry]
    | none =>
      have hrun : (ForkingReduction.handler (dvsSigner m) (Sum.inr word)).run st =
          (fun c => (c, ⟨(word, c, some st.count) :: st.table, st.log, st.count + 1,
            st.samples.tail⟩)) <$> OracleComp.query word := by
        simp only [ForkingReduction.handler, StateT.run, hlookup]
      rw [hrun, runWithAnswers_map_query, hnext]
      refine ⟨?_, htail, by simp, by simp⟩
      rw [hlookup] at hfind
      have hget : (answers.map List.ofFn)[st.count]? = some (List.ofFn answer) := by
        rw [List.getElem?_map, hanswer]; rfl
      simp only [dvsForkStep, ite_true, dvsNativeState, hfind, Option.map_none, hget,
        List.map_cons, dvsNativeEntry, dvsPosTag]

private abbrev dvsNativeHandler (banks : DVSForkBanks) (request : Bool × List Bool) :
    StateT DVSForkState ProbComp (List Bool) :=
  fun state => pure (dvsForkStep banks request state)

private theorem run_dvsNativeHandler {m : ℕ} (pkS pkV : List Bool)
    (trs : List (DVSForkTranscript m))
    (htrsPk : ∀ tr ∈ trs, tr.pkSWord = pkS ∧ tr.pkVWord = pkV)
    (answers : List (BitString m)) (default : BitString m) {α : Type}
    {program : OracleComp RawWordSpec α} {k : ℕ} (hk : IsQueryBounded program k)
    (st : DVSTypedState m) (used : ℕ) (hsamples : st.samples = trs.drop used)
    (hused : used + k ≤ trs.length) (hcount : st.count + k ≤ answers.length) :
    let run := runWithAnswers default ((interpret dvsTypedRawStep program).run st)
      (answers.drop st.count)
    ∃ used', ProbComp.eval ((interpret (dvsNativeHandler
        ⟨pkS, pkV, trs.map DVSForkTranscript.toWord, answers.map List.ofFn⟩) program).run
        (dvsNativeState st used)) = PMF.pure (run.1.1, dvsNativeState run.1.2 used') ∧
      run.1.2.samples = trs.drop used' ∧ run.1.2.count = st.count + run.2.length ∧
      run.2.length ≤ k := by
  induction hk generalizing st used with
  | pure a n =>
    exact ⟨used, by simp [ProbComp.eval_pure], hsamples, by simp, by simp⟩
  | liftBind q cont n hcont ih =>
    obtain ⟨hstep, hsamples₁, hcount₁, hlen₁⟩ := dvsForkStep_nativeState pkS pkV trs htrsPk
      answers default st used hsamples (by omega) (by omega) q
    generalize hrun₁ : runWithAnswers default ((dvsTypedRawStep q).run st)
      (answers.drop st.count) = run₁ at hstep hsamples₁ hcount₁ hlen₁
    obtain ⟨⟨reply, st₁⟩, queries₁⟩ := run₁
    dsimp only at hstep hsamples₁ hcount₁ hlen₁
    obtain ⟨used', heval, hsamples', hcount', hlen'⟩ := ih reply st₁ (used + 1) hsamples₁
      (by omega) (by omega)
    refine ⟨used', ?_, ?_, ?_, ?_⟩
    · have hq : (dvsNativeHandler ⟨pkS, pkV, trs.map DVSForkTranscript.toWord,
          answers.map List.ofFn⟩ q).run (dvsNativeState st used) =
          pure (reply, dvsNativeState st₁ (used + 1)) := by
        rw [← hstep]; rfl
      simp only [interp_norm, pmf_norm, hq]; rw [heval]
      simp only [runWithAnswers_bind, hrun₁, List.drop_drop, hcount₁]
    · simpa only [interp_norm, runWithAnswers_bind, hrun₁, List.drop_drop, hcount₁,
        Nat.add_comm] using hsamples'
    · simp only [interp_norm, runWithAnswers_bind, hrun₁, List.drop_drop, List.length_append]
      rw [Nat.add_comm queries₁.length, ← hcount₁, hcount']; omega
    · simp only [interp_norm, runWithAnswers_bind, hrun₁, List.drop_drop, List.length_append]
      rw [Nat.add_comm queries₁.length, ← hcount₁]; omega

private abbrev dvsRawReplay {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (input : ℕ × List Bool × List Bool) : OracleComp RawWordSpec (List Bool × List Bool) :=
  savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
    c e keyC keyD input

private theorem run_interpret_dvsHandler_forge {m k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (d : F.Desc) (pkWord : List Bool) (coins : List Bool) (st : DVSTypedState m) :
    (interpret (ForkingReduction.handler (dvsSigner m))
      (F.dvsDecodedForger d (savedCoinForger machine (encBitString m)
        c e keyC keyD n) pkWord coins)).run st =
      Prod.map (Prod.map id (fun sigWord =>
        let pk := dvsPKDecoder.decode pkWord
        (F.dvsCommitWords d pk.pkSWord pk.pkVWord (dvsSigWordDecoder.decode sigWord),
          sigWord))) id <$>
        (interpret dvsTypedRawStep
          (dvsRawReplay machine c e keyC keyD (n, pkWord, coins))).run st := by
  simp only [dvsDecodedForger, savedCoinForger, dvsRawReplay]
  rw [savedWordReplay_eq_interpret, interpret_map, interpret_interpret, StateT.run_map]
  rfl

private theorem dvsPosTag_validIndex (q count j : ℕ) (won : Bool) :
    dvsPosTag (OracleComp.validIndex q count (if won = true then some j else none)) =
      if (won && decide (0 < j + 1) && decide (j + 1 ≤ q) && decide (j + 1 ≤ count)) = true
      then j + 1 else 0 := by
  cases won
  · simp [OracleComp.validIndex, dvsPosTag]
  · by_cases h : j < q ∧ j < count <;> simp [OracleComp.validIndex, dvsPosTag, h]

private theorem dvsForkFinish_nativeState {m : ℕ} (d : F.Desc) (pkWord : List Bool)
    (answers : List (BitString m)) (default : BitString m)
    (msg sig : List Bool) (st : DVSTypedState m) (used : ℕ) (queries : List (List Bool))
    (hcount : st.count = queries.length) (hlt : st.count < answers.length) :
    let pk := dvsPKDecoder.decode pkWord
    let r := F.dvsCommitWords d pk.pkSWord pk.pkVWord (dvsSigWordDecoder.decode sig)
    let fin := OracleComp.runWithAnswers default
      (ForkingReduction.finish (F.dvsCheck d m pkWord) ((msg, (r, sig)), st))
      (answers.drop queries.length)
    F.dvsForkFinish d pkWord (answers.map List.ofFn) ((msg, sig), dvsNativeState st used) =
      (dvsPosTag (OracleComp.validIndex answers.length (queries ++ fin.2).length fin.1.1),
        List.ofFn fin.1.2.challenge, fin.1.2.response) := by
  dsimp only
  let pk := dvsPKDecoder.decode pkWord
  let r := F.dvsCommitWords d pk.pkSWord pk.pkVWord (dvsSigWordDecoder.decode sig)
  let pt := encDVSHashQuery ⟨pk.pkSWord, pk.pkVWord, r.1, r.2, msg⟩
  have hfind := find?_dvsNativeTable st.table pt
  have hpt : (F.dvsCheck d m pkWord).point msg r = pt := rfl
  dsimp only [dvsForkFinish, dvsNativeState]
  dsimp only [pt, r, pk] at hfind ⊢
  cases hlookup : @List.lookup _ _ instBEqOfDecidableEq pt st.table with
  | some entry =>
    obtain ⟨ch, position⟩ := entry
    rw [hlookup] at hfind
    have hrun : ForkingReduction.finish (F.dvsCheck d m pkWord) ((msg, (r, sig)), st) =
        pure (ForkingReduction.verdict (F.dvsCheck d m pkWord) ((msg, (r, sig)), st)
          ch position) := by
      simp only [ForkingReduction.finish, hpt, hlookup]
    dsimp only [r, pk] at hrun
    rw [hfind, hrun]
    simp only [Option.map_some, Option.elim_some, dvsNativeEntry,
      OracleComp.runWithAnswers_pure, List.append_nil, ForkingReduction.verdict, dvsCheck,
      beq_self_eq_true, Bool.true_and]
    cases position with
    | none => simp [dvsPosTag, OracleComp.validIndex]
    | some j =>
      simp only [List.length_map, ← hcount, dvsPosTag_validIndex]
      rfl
  | none =>
    rw [hlookup] at hfind
    obtain ⟨answer, hanswer⟩ : ∃ answer, answers[st.count]? = some answer :=
      ⟨answers[st.count], List.getElem?_eq_getElem hlt⟩
    have hnext : (answers.drop st.count).headD default = answer := by
      rw [List.headD_eq_head?_getD, List.head?_drop, hanswer, Option.getD_some]
    have hget : (answers.map List.ofFn).getD st.count [] = List.ofFn answer := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hanswer]; rfl
    have hrun : ForkingReduction.finish (F.dvsCheck d m pkWord) ((msg, (r, sig)), st) =
        (fun c => ForkingReduction.verdict (F.dvsCheck d m pkWord) ((msg, (r, sig)), st)
          c (some st.count)) <$> OracleComp.query pt := by
      simp only [ForkingReduction.finish, hpt, hlookup]
    dsimp only [pt, r, pk] at hrun
    rw [hfind, hrun, ← hcount]
    simp only [Option.map_none, Option.elim_none, OracleComp.runWithAnswers_map_query,
      hnext, hget, ForkingReduction.verdict, dvsCheck, beq_self_eq_true, Bool.true_and,
      List.length_map, List.length_append, List.length_singleton, ← hcount,
      dvsPosTag_validIndex]

/-- Native summary tuple of one run of `OracleComp.forkingAlgorithm` over
`ForkingReduction.program`: `(tagCode, challengeWord, sigWord)`. -/
def dvsForkRunWords {q m : ℕ} :
    Option (Fin q) ×
      ((Option ℕ × ForkingReduction.Outcome (List Bool) (List Bool × List Bool)
        (BitString m) (List Bool)) × List (List Bool)) → ℕ × List Bool × List Bool
  | (index, (_, outcome), _) =>
    (index.elim 0 fun i => i.val + 1, List.ofFn outcome.challenge, outcome.response)

/-- **One native DVS pass agrees with `OracleComp.forkingAlgorithm` over
`ForkingReduction.program`**. -/
theorem eval_dvsForkPass {m k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (d : F.Desc) (pkWord : List Bool) (coins : List Bool)
    (trs : List (DVSForkTranscript m))
    (htrsPk : ∀ tr ∈ trs,
      tr.pkSWord = (dvsPKDecoder.decode pkWord).pkSWord ∧
      tr.pkVWord = (dvsPKDecoder.decode pkWord).pkVWord)
    (htrsLen : savedCoinBudget c e keyC keyD n ≤ trs.length)
    (answers : Fin (savedCoinBudget c e keyC keyD n + 1) → BitString m) (default : BitString m) :
    let pk := dvsPKDecoder.decode pkWord
    ProbComp.eval (F.dvsForkPass machine c e keyC keyD d
        ⟨n, pkWord, coins, ⟨pk.pkSWord, pk.pkVWord, trs.map DVSForkTranscript.toWord,
          (List.ofFn answers).map List.ofFn⟩⟩) =
      PMF.pure (dvsForkRunWords (OracleComp.forkingAlgorithm default
        (savedCoinBudget c e keyC keyD n + 1)
        (ForkingReduction.program (dvsSigner m) (F.dvsCheck d m pkWord)
          (F.dvsDecodedForger d (savedCoinForger machine (encBitString m)
            c e keyC keyD n) pkWord coins))
        trs answers)) := by
  dsimp only
  set pk := dvsPKDecoder.decode pkWord
  have hR := isQueryBounded_savedWordReplay machine
    (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
    (fun _ _ => OracleComp.IsCostBounded.query _) c e keyC keyD n pkWord coins
  let st₀ : DVSTypedState m := ⟨[], [], 0, trs⟩
  obtain ⟨used, heval, -, hcount, hlen⟩ := run_dvsNativeHandler pk.pkSWord pk.pkVWord trs htrsPk
    (List.ofFn answers) default hR st₀ 0 (by simp [st₀]) (by simpa using htrsLen) (by simp [st₀])
  generalize hrun : OracleComp.runWithAnswers default
    ((OracleComp.interpret dvsTypedRawStep
      (dvsRawReplay machine c e keyC keyD (n, pkWord, coins))).run st₀)
    ((List.ofFn answers).drop st₀.count) = run at heval hcount hlen
  obtain ⟨⟨⟨msg, sig⟩, st⟩, queries⟩ := run
  dsimp only at heval hcount hlen
  have hnative : ProbComp.eval (F.dvsForkPass machine c e keyC keyD d
      ⟨n, pkWord, coins, ⟨pk.pkSWord, pk.pkVWord, trs.map DVSForkTranscript.toWord,
        (List.ofFn answers).map List.ofFn⟩⟩) =
      PMF.pure (F.dvsForkFinish d pkWord ((List.ofFn answers).map List.ofFn)
        ((msg, sig), dvsNativeState st used)) := by
    simp only [dvsForkPass, ProbComp.eval_map, dvsForkRun, interpret_sumHandler_savedWordReplay]
    rw [show (⟨[], [], 0, 0⟩ : DVSForkState) = dvsNativeState st₀ 0 from rfl, heval, PMF.pure_map]
  rw [hnative]
  simp only [OracleComp.forkingAlgorithm, ForkingReduction.program,
    OracleComp.runWithAnswers_bind, run_interpret_dvsHandler_forge, OracleComp.runWithAnswers_map]
  simp only [st₀, List.drop_zero] at hrun
  rw [hrun]
  simp only [st₀, Nat.zero_add] at hcount
  have hfinish := dvsForkFinish_nativeState F d pkWord (List.ofFn answers) default msg sig st
    used queries hcount (by rw [List.length_ofFn]; omega)
  rw [List.length_ofFn] at hfinish
  rw [hfinish]
  simp only [Prod.map, id, OracleComp.forkNamedPosition, OracleComp.runWithAnswersOutput,
    dvsForkRunWords]
  cases OracleComp.validIndex (savedCoinBudget c e keyC keyD n + 1) _ _ <;> rfl

end Agreement

end Cslib.Crypto.PrimeOrderGroupFamily
