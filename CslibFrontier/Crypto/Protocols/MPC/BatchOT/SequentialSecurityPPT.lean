/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.BatchOT.SequentialPPT
public import CslibFrontier.Crypto.Protocols.MPC.Composition.HybridPPT
public import CslibFrontier.Probability.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Protocols.MPC.Composition.HybridPPT.WordMachinery

/-!
# PPT security and round-environment reductions for sequential batched OT

This file proves the asymptotic semi-honest composition theorem for the sequential batched
oblivious transfer protocol `seqBatchOT`, and resolves the `composeSeqBatchOTRoundEnv`
reduction witness with a certified strict-PPT single-OT environment
(`SeqBatchOTSystem.composeSeqBatchOTRoundEnvToSubEnv`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.SeqBatchOTSubRealPPT`: uniform strict-PPT certificate for joint real
  execution of a single-OT protocol family.
* `Cslib.Crypto.Protocols.MPC.seqBatchOTSubEnv`: a strict-PPT single-OT environment that
  samples a uniform transfer coordinate via `sampleDyadicIndex` and runs a sequential batched-OT
  environment in the corresponding hybrid.
* `Cslib.Crypto.Protocols.MPC.SeqBatchOTSystem`: a two-level sequential batched-OT composition
  system packaging an outer protocol calling `batchOTSpec` over a single-OT protocol family.
* `Cslib.Crypto.Protocols.MPC.SeqBatchOTSystem.composeSeqBatchOTRoundEnvToSubEnv`: the certified
  strict-PPT single-OT environment for outer oracle round `i` and a uniformly sampled inner
  transfer `j` of `composeSeqBatchOTRoundEnv`.

## Main results

* `Cslib.Crypto.Protocols.MPC.isPPT_seqBatchOTSubEnv`: PPT certificate for `seqBatchOTSubEnv`.
* `Cslib.Crypto.Protocols.MPC.eval_seqBatchOTSubEnv_eq`: distributional equivalence between
  `seqBatchOTSubEnv` and a uniformly sampled sequential batched-OT hybrid.
* `Cslib.Crypto.Protocols.MPC.advantage_seqBatchOT_le_mul`: concrete advantage bound comparing
  `seqBatchOT` with `seqBatchOTSubEnv`.
* `Cslib.Crypto.Protocols.MPC.ProtocolFamily.SemiHonestSecure.seqBatchOT`: asymptotic
  semi-honest security of sequentially composed `seqBatchOT`.
* `Cslib.Crypto.Protocols.MPC.SeqBatchOTSystem.isPPT_composeSeqBatchOTRoundEnvToSubEnv`: PPT
  certificate for `composeSeqBatchOTRoundEnvToSubEnv`.
* `Cslib.Crypto.Protocols.MPC.SeqBatchOTSystem.eval_composeSeqBatchOTRoundEnvToSubEnv_eq`:
  exact PMF equivalence linking `composeSeqBatchOTRoundEnvToSubEnv` to
  `composeSeqBatchOTRoundEnv`.
* `Cslib.Crypto.Protocols.MPC.ProtocolFamily.SemiHonestSecure.compose_seqBatchOT_fixedSchedule`:
  asymptotic semi-honest composition for fixed-schedule outer protocols calling sequential
  batched OT.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Encoding Cslib.Probability Cslib.ProbComp Cslib.Crypto
open Turing.MultiTapeTM

section SeqBatchOTSubEnv

private structure SeqBatchOTSubSaved where
  valid : Bool
  idx : ℕ
  q0Word : List Bool
  q1Word : List Bool
  zState : List Bool

private def seqBatchOTSubSavedEquiv :
    SeqBatchOTSubSaved ≃ Bool × ℕ × List Bool × List Bool × List Bool where
  toFun s := (s.valid, s.idx, s.q0Word, s.q1Word, s.zState)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv | ⟨_, _, _, _, _⟩ => rfl
  right_inv | (_, _, _, _, _) => rfl

private abbrev encSubSavedTuple :=
  encProd encBool (encProd encUnary (encProd encBits (encProd encBits encBits)))

private abbrev encSeqBatchOTSubSaved : SeqBatchOTSubSaved ↪ List Bool :=
  seqBatchOTSubSavedEquiv.toEmbedding.trans encSubSavedTuple

private def decSeqBatchOTSubSaved : Decoder encSeqBatchOTSubSaved :=
  (Decoder.bool.pair
    (Decoder.unary.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)))).mapEquiv
    seqBatchOTSubSavedEquiv

private theorem seqBatchOTSubSaved_mk_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {valid : γ → Bool} {idx : γ → ℕ} {q0Word q1Word zState : γ → List Bool}
    (hv : ComputableInPolyTime valid encIn encBool) (hi : ComputableInPolyTime idx encIn encUnary)
    (hq0 : ComputableInPolyTime q0Word encIn encBits)
    (hq1 : ComputableInPolyTime q1Word encIn encBits)
    (hz : ComputableInPolyTime zState encIn encBits) :
    ComputableInPolyTime (fun a => ⟨valid a, idx a, q0Word a, q1Word a, zState a⟩)
      encIn encSeqBatchOTSubSaved :=
  (hv.prod (hi.prod (hq0.prod (hq1.prod hz)))).of_enc_eq fun _ => rfl

private theorem seqBatchOTSubSaved_proj_polyTime : ComputableInPolyTime
      (fun s : SeqBatchOTSubSaved => (s.valid, s.idx, s.q0Word, s.q1Word, s.zState))
      encSeqBatchOTSubSaved encSubSavedTuple := ComputableInPolyTime.of_eq fun _ => rfl

private theorem seqBatchOTSubSaved_idx_polyTime :
    ComputableInPolyTime SeqBatchOTSubSaved.idx encSeqBatchOTSubSaved encUnary :=
  ((ComputableInPolyTime.fst encUnary _).comp (ComputableInPolyTime.snd encBool _)).comp
    seqBatchOTSubSaved_proj_polyTime

private theorem seqBatchOTSubSaved_q0Word_polyTime :
    ComputableInPolyTime SeqBatchOTSubSaved.q0Word encSeqBatchOTSubSaved encBits :=
  ((ComputableInPolyTime.fst encBits _).comp ((ComputableInPolyTime.snd encUnary _).comp
    (ComputableInPolyTime.snd encBool _))).comp seqBatchOTSubSaved_proj_polyTime

private theorem seqBatchOTSubSaved_q1Word_polyTime :
    ComputableInPolyTime SeqBatchOTSubSaved.q1Word encSeqBatchOTSubSaved encBits :=
  ((ComputableInPolyTime.fst encBits _).comp ((ComputableInPolyTime.snd encBits _).comp
    ((ComputableInPolyTime.snd encUnary _).comp (ComputableInPolyTime.snd encBool _)))).comp
    seqBatchOTSubSaved_proj_polyTime

section PrivatePPTSub

variable {Desc : Type} {encDesc : Desc ↪ List Bool} {M : ℕ → Desc → Type}
  {spec₂ : ℕ → Desc → MultiOracleSpec} {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
  {Coins₂ : ℕ → Desc → Fin 2 → Type}

private noncomputable def optSingleSimExt (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d))}
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) {I : Finset (Fin 2)}
    (S₂ : Option (SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I)) :
    List Bool → ProbComp (List Bool) := let := Classical.propDecidable
  match S₂ with
  | none => fun _ => pure []
  | some S =>
    if hS : SimulatorFamily.IsPPT (otSubEncoding mEnc coins₂ received₂).toEncoding S then
      pptWordExt (hS.map ComputableInPolyTime.id'.encoding_comp)
    else fun _ => pure []

private theorem isPPTOn_optSingleSimExt (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d))}
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) {I : Finset (Fin 2)}
    (S₂ : Option (SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I)) :
    IsPPTOn encBits encBits (optSingleSimExt mEnc coins₂ received₂ S₂) := by
  let := Classical.propDecidable
  cases S₂ with
  | none => exact (ComputableInPolyTime.const []).isPPTOn
  | some S =>
    dsimp only [optSingleSimExt]
    split_ifs with hS
    · exact isPPTOn_pptWordExt (hS.map ComputableInPolyTime.id'.encoding_comp)
    · exact (ComputableInPolyTime.const []).isPPTOn

private theorem optSingleSimExt_some (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d))}
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) {I : Finset (Fin 2)}
    (S : SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I)
    (hS : SimulatorFamily.IsPPT (otSubEncoding mEnc coins₂ received₂).toEncoding S) :
    optSingleSimExt mEnc coins₂ received₂ (some S) =
      pptWordExt (hS.map ComputableInPolyTime.id'.encoding_comp) :=
  let := Classical.propDecidable
  dite_eq_left hS

private noncomputable def seqBatchOTSubChoose (k : ℕ → ℕ)
    (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d))}
    {I : Finset (Fin 2)} (Z : Environment (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) I)
    (n : ℕ) (d : Desc) :
    ProbComp (InputChoice (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) n d) := do
  let ch ← Z.choose n d
  let idx ← sampleDyadicIndex (k n)
  if hidx : idx < k n then
    let t : Fin (k n) := ⟨idx, hidx⟩
    pure {
      inputs := Fin.cases (ch.inputs 0 t false, ch.inputs 0 t true) (fun _ => ch.inputs 1 t),
      state := encSeqBatchOTSubSaved ⟨true, idx,
        ((batchQueryEncoding k mEnc).enc 0) ((batchQueryEncoding k mEnc).rep n d 0 (ch.inputs 0)),
        ((batchQueryEncoding k mEnc).enc 1) ((batchQueryEncoding k mEnc).rep n d 1 (ch.inputs 1)),
        ch.state⟩ }
  else
    pure { inputs := defaultOTIn mEnc n d, state := encSeqBatchOTSubSaved ⟨false, idx, [], [], []⟩ }

private theorem decode_batchQueryWords_pair (k : ℕ → ℕ)
    (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d))}
    (n : ℕ) (d : Desc) (ch : InputChoice (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) n d) :
    ((Decoder.bits.pair Decoder.bits).list.decode (((batchQueryEncoding k mEnc).enc 0)
        ((batchQueryEncoding k mEnc).rep n d 0 (ch.inputs 0))) =
      List.ofFn fun t : Fin (k n) => (mEnc.enc (mEnc.rep n d (ch.inputs 0 t false)),
        mEnc.enc (mEnc.rep n d (ch.inputs 0 t true)))) ∧
    (((batchQueryEncoding k mEnc).enc 1) ((batchQueryEncoding k mEnc).rep n d 1 (ch.inputs 1)) =
      List.ofFn (ch.inputs 1 : Fin (k n) → Bool)) := by
  have hdec := decode_batchQueryWords k mEnc n d ch.inputs
  have hi (i : Fin 2) : (Decoder.bits.pi (Index := Fin 2)).decode
      (((batchQueryEncoding k mEnc).encAll n d) ch.inputs) i = ((batchQueryEncoding k mEnc).enc i)
        ((batchQueryEncoding k mEnc).rep n d i (ch.inputs i)) := by
    rw [Detail.encAll_eq_encPi]
    exact congrFun ((Decoder.bits.pi (Index := Fin 2)).decode_enc _) i
  rw [hi 0, hi 1] at hdec
  exact hdec

private theorem isPPTOn_seqBatchOTSubChoose (k : ℕ → ℕ)
    (hk : ComputableInPolyTime k encUnary encUnary) (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d))}
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) {I : Finset (Fin 2)}
    (Z : Environment (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) I)
    (hZ : Environment.IsPPT (batchSubEncoding k mEnc coins₂ received₂).toEncoding Z) :
    IsPPTOn (encProd encUnary encDesc) (encProd (encDPi (otInEncoding mEnc).enc) encBits)
      (fun x => (fun c => (fun i => (otInEncoding mEnc).rep x.1 x.2 i (c.inputs i), c.state)) <$>
        seqBatchOTSubChoose k mEnc Z x.1 x.2) := by
  let encPair := encProd encUnary encDesc
  let encCh := encProd (encDPi (batchQueryEncoding k mEnc).enc) encBits
  let hsamp := (isPPTOn_sampleDyadicIndex (hk.comp (ComputableInPolyTime.fst encUnary
    encDesc))).preprocess (ComputableInPolyTime.fst encPair encCh)
  let Mid := (ℕ × Desc) × (((s : Fin 2) → (batchQueryEncoding k mEnc).Rep s) × List Bool) × ℕ
  let encMid := encProd encPair (encProd encCh encUnary)
  let hP := ComputableInPolyTime.fst encPair (encProd encCh encUnary)
  let hC := (ComputableInPolyTime.fst encCh encUnary).comp (ComputableInPolyTime.snd encPair _)
  let hIdx := (ComputableInPolyTime.snd encCh encUnary).comp (ComputableInPolyTime.snd encPair _)
  let hWords : ComputableInPolyTime
      (fun p : Mid => fun s : Fin 2 => (batchQueryEncoding k mEnc).enc s (p.2.1.1 s))
      encMid (encPi encBits) :=
    ((ComputableInPolyTime.fst _ encBits).comp hC).of_enc_eq fun _ => rfl
  let hq0W := (ComputableInPolyTime.pi_apply encBits (0 : Fin 2)).comp hWords
  let hq1W := (ComputableInPolyTime.pi_apply encBits (1 : Fin 2)).comp hWords
  let hValid := ComputableInPolyTime.unary_lt.comp
    (hIdx.prod (hk.comp ((ComputableInPolyTime.fst encUnary encDesc).comp hP)))
  let hDef := mEnc.default_polyTime.comp hP
  let out0Fn (p : Mid) := if decide (p.2.2 < k p.1.1) = true then
      ((Decoder.bits.pair Decoder.bits).list.decode
        ((batchQueryEncoding k mEnc).enc 0 (p.2.1.1 0))).getD p.2.2 ([], [])
    else (mEnc.enc (mEnc.rep p.1.1 p.1.2 (mEnc.default p.1.1 p.1.2)),
      mEnc.enc (mEnc.rep p.1.1 p.1.2 (mEnc.default p.1.1 p.1.2)))
  let out1Fn (p : Mid) := if decide (p.2.2 < k p.1.1) = true then
    ((batchQueryEncoding k mEnc).enc 1 (p.2.1.1 1)).getD p.2.2 false else false
  let savedFn (p : Mid) := encSeqBatchOTSubSaved ⟨decide (p.2.2 < k p.1.1), p.2.2,
    if decide (p.2.2 < k p.1.1) = true then (batchQueryEncoding k mEnc).enc 0 (p.2.1.1 0) else [],
    if decide (p.2.2 < k p.1.1) = true then (batchQueryEncoding k mEnc).enc 1 (p.2.1.1 1) else [],
    if decide (p.2.2 < k p.1.1) = true then p.2.1.2 else []⟩
  have hOut0 := hValid.ite (ComputableInPolyTime.listGetDWithInput
    ((Decoder.bits.pair Decoder.bits).list.computableInPolyTime.comp hq0W) hIdx ([], []))
    (hDef.prod hDef)
  have hOut1 := hValid.ite (ComputableInPolyTime.bitsGetDWithInput hq1W hIdx false)
    (ComputableInPolyTime.const false)
  have hSaved : ComputableInPolyTime savedFn encMid encBits :=
    (seqBatchOTSubSaved_mk_polyTime hValid hIdx (hValid.ite hq0W (ComputableInPolyTime.const []))
      (hValid.ite hq1W (ComputableInPolyTime.const []))
      (hValid.ite ((ComputableInPolyTime.snd _ encBits).comp hC)
        (ComputableInPolyTime.const []))).of_enc_eq fun _ => rfl
  have hVec : ComputableInPolyTime (fun p => (Fin.cases (encProd encBits encBits (out0Fn p))
      (fun _ => encBool (out1Fn p)) : Fin 2 → List Bool)) encMid (encPi encBits) := by
    refine ComputableInPolyTime.pi fun s => ?_
    fin_cases s
    · exact hOut0.of_enc_eq fun _ => rfl
    · exact hOut1.of_enc_eq fun _ => rfl
  let fstMid := ComputableInPolyTime.fst (encProd encPair encCh) encUnary
  let hSwap := ((ComputableInPolyTime.fst encPair encCh).comp fstMid).prod
    (((ComputableInPolyTime.snd encPair encCh).comp fstMid).prod
      (ComputableInPolyTime.snd (encProd encPair encCh) encUnary))
  have hWordPPT : IsPPTOn encPair (encProd (encPi encBits) encBits) (fun x => do
      let cw ← (fun c => (fun i => (batchQueryEncoding k mEnc).rep x.1 x.2 i (c.inputs i),
        c.state)) <$> Z.choose x.1 x.2
      let idx ← sampleDyadicIndex (k x.1)
      pure ((Fin.cases (encProd encBits encBits (out0Fn (x, cw, idx)))
        (fun _ => encBool (out1Fn (x, cw, idx))) : Fin 2 → List Bool), savedFn (x, cw, idx))) :=
    hZ.choose.bind_with (hsamp.bind_with ((hVec.prod hSaved).comp hSwap).isPPTOn)
  refine isPPTOn_iff_encoded.mpr ((isPPTOn_iff_encoded.mp hWordPPT).congr fun x => ?_)
  dsimp only [seqBatchOTSubChoose, out0Fn, out1Fn, savedFn]
  simp only [ProbComp.eval_map, ProbComp.eval_bind, Functor.map_map, bind_map_left, PMF.map_bind]
  refine congrArg (Z.choose x.1 x.2).eval.bind (funext fun ch =>
    congrArg (sampleDyadicIndex (k x.1)).eval.bind (funext fun idx => ?_))
  have hPureDPi {f : Fin 2 → List Bool} {g : (s : Fin 2) → (otInEncoding mEnc).Rep s}
      {w : List Bool} (hf : ∀ s, f s = (otInEncoding mEnc).enc s (g s)) :
      PMF.pure (encProd (encPi encBits) encBits (f, w)) =
        PMF.pure (encProd (encDPi (otInEncoding mEnc).enc) encBits (g, w)) :=
    congrArg PMF.pure ((encProd_apply _ _ _).trans ((congrArg (fun a => delimit a ++ w)
      ((congrArg (encPi encBits) (funext hf)).trans (encDPi_apply _ g).symm)).trans
      (encProd_apply (encDPi (otInEncoding mEnc).enc) encBits (g, w)).symm))
  by_cases hidx : idx < k x.1
  · have hdec := decode_batchQueryWords_pair k mEnc x.1 x.2 ch
    simp only [hidx, ↓reduceDIte, ProbComp.eval_pure, PMF.pure_map, decide_true, ↓reduceIte]
    refine hPureDPi fun s => ?_
    fin_cases s
    · change encProd encBits encBits _ = encProd mEnc.enc mEnc.enc
          (mEnc.rep x.1 x.2 (ch.inputs 0 ⟨idx, hidx⟩ false),
            mEnc.rep x.1 x.2 (ch.inputs 0 ⟨idx, hidx⟩ true))
      rw [Turing.MultiTapeTM.encProd_apply, Turing.MultiTapeTM.encProd_apply, hdec.1,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hidx])]
      simp [Turing.MultiTapeTM.encBits_apply]
    · change encBool _ = encBool (ch.inputs 1 ⟨idx, hidx⟩)
      let f : Fin (k x.1) → Bool := ch.inputs 1
      have hdec2 : ((batchQueryEncoding k mEnc).enc 1)
          ((batchQueryEncoding k mEnc).rep x.1 x.2 1 (ch.inputs 1)) = List.ofFn f := hdec.2
      rw [hdec2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hidx]),
        Option.getD_some, List.getElem_ofFn]
  · simp only [hidx, ↓reduceDIte, ProbComp.eval_pure, PMF.pure_map,
      decide_false, Bool.false_eq_true, ↓reduceIte, defaultOTIn]
    exact hPureDPi fun s => by fin_cases s <;> rfl

private def seqBatchOTSubPrefItems (state : List Bool) : List ((List Bool × List Bool) × Bool) :=
  let saved := decSeqBatchOTSubSaved.decode state
  let q0List := (Decoder.bits.pair Decoder.bits).list.decode saved.q0Word
  (q0List.take saved.idx).zip (saved.q1Word.take saved.idx)

private def seqBatchOTSubSuffPairs (state : List Bool) : List ((List Bool × List Bool) × Bool) :=
  let saved := decSeqBatchOTSubSaved.decode state
  let q0List := (Decoder.bits.pair Decoder.bits).list.decode saved.q0Word
  (q0List.drop (saved.idx + 1)).zip (saved.q1Word.drop (saved.idx + 1))

private def seqBatchOTSubSuffItems (state : List Bool) :
    List ((List Bool × List Bool) × Bool × List Bool) :=
  (seqBatchOTSubSuffPairs state).map fun p => (p.1, p.2, cond p.2 p.1.2 p.1.1)

private noncomputable def seqBatchOTSubGuessArg (I : Finset (Fin 2)) (n : ℕ) (d : List Bool)
    (state : List Bool) (subCoins subRecv : ↥I → List Bool) (out1Word : List Bool)
    (prefRes : List (TransferStepResult Finset.univ))
    (suffRes : List (SimStepResult I)) : List Bool :=
  let saved := decSeqBatchOTSubSaved.decode state
  let viewWord : ↥I → List Bool := fun i =>
    let cList := prefRes.map (fun res => res.coinsJ ⟨i.val, Finset.mem_univ _⟩) ++
      subCoins i :: suffRes.map (fun res => res.coinsJ i)
    let rList := prefRes.map (fun res => res.recvJ ⟨i.val, Finset.mem_univ _⟩) ++
      subRecv i :: suffRes.map (fun res => res.recvJ i)
    encSubViewWords ⟨if i.val = 0 then saved.q0Word else saved.q1Word,
      encList encBits cList, encList encBits rList⟩
  let out1List := prefRes.map (fun res => res.out1) ++
    out1Word :: (seqBatchOTSubSuffPairs state).map fun p => cond p.2 p.1.2 p.1.1
  let outputsWord := (encPi encBits)
    ((Fin.cases (encUnit ()) fun _ => encList encBits out1List) : Fin 2 → List Bool)
  (encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits))))
    (n, d, saved.zState, (encPi encBits) viewWord, outputsWord)

private theorem seqBatchOTSubPrefItems_polyTime :
    ComputableInPolyTime seqBatchOTSubPrefItems encBits
      (encList (encProd (encProd encBits encBits) encBool)) := by
  let hS := decSeqBatchOTSubSaved.computableInPolyTime
  let hIdx := seqBatchOTSubSaved_idx_polyTime.comp hS
  let hq0 := (Decoder.bits.pair Decoder.bits).list.computableInPolyTime.comp
    (seqBatchOTSubSaved_q0Word_polyTime.comp hS)
  let hq1 := (bits_encList_polyTime encBool).1.comp (seqBatchOTSubSaved_q1Word_polyTime.comp hS)
  exact (ComputableInPolyTime.zip (encProd encBits encBits) encBool).comp
    ((ComputableInPolyTime.listTakeWithInput hq0 hIdx).prod
      (ComputableInPolyTime.listTakeWithInput hq1 hIdx))

private theorem seqBatchOTSubSuffPairs_polyTime :
    ComputableInPolyTime seqBatchOTSubSuffPairs encBits
      (encList (encProd (encProd encBits encBits) encBool)) := by
  let hS := decSeqBatchOTSubSaved.computableInPolyTime
  let hIdx1 := ComputableInPolyTime.unary_succ.comp (seqBatchOTSubSaved_idx_polyTime.comp hS)
  let hq0 := (Decoder.bits.pair Decoder.bits).list.computableInPolyTime.comp
    (seqBatchOTSubSaved_q0Word_polyTime.comp hS)
  let hq1 := (bits_encList_polyTime encBool).1.comp (seqBatchOTSubSaved_q1Word_polyTime.comp hS)
  exact (ComputableInPolyTime.zip (encProd encBits encBits) encBool).comp
    ((ComputableInPolyTime.listDropWithInput hq0 hIdx1).prod
      (ComputableInPolyTime.listDropWithInput hq1 hIdx1))

private theorem seqBatchOTSubPick_polyTime :
    ComputableInPolyTime
      (fun q : Unit × ((List Bool × List Bool) × Bool) => cond q.2.2 q.2.1.2 q.2.1.1)
      (encProd encUnit (encProd (encProd encBits encBits) encBool)) encBits := by
  let q2 := ComputableInPolyTime.snd encUnit (encProd (encProd encBits encBits) encBool)
  let q21 := (ComputableInPolyTime.fst (encProd encBits encBits) encBool).comp q2
  simpa only [Function.comp_def, Bool.cond_eq_ite] using
    ((ComputableInPolyTime.snd (encProd encBits encBits) encBool).comp q2).ite
      ((ComputableInPolyTime.snd encBits encBits).comp q21)
      ((ComputableInPolyTime.fst encBits encBits).comp q21)

private theorem seqBatchOTSubSuffItems_polyTime :
    ComputableInPolyTime seqBatchOTSubSuffItems encBits
      (encList (encProd (encProd encBits encBits) (encProd encBool encBits))) := by
  let encPairB := encProd (encProd encBits encBits) encBool
  let q2 := ComputableInPolyTime.snd encUnit encPairB
  let hMap := ((ComputableInPolyTime.fst (encProd encBits encBits) encBool).comp q2).prod
    (((ComputableInPolyTime.snd (encProd encBits encBits) encBool).comp q2).prod
      seqBatchOTSubPick_polyTime)
  exact ComputableInPolyTime.mapWith hMap (ComputableInPolyTime.const ())
    seqBatchOTSubSuffPairs_polyTime

private theorem seqBatchOTSubGuessArg_polyTime (I : Finset (Fin 2)) :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool × (↥I → List Bool) × (↥I → List Bool) × List Bool) ×
          List (TransferStepResult Finset.univ) × List (SimStepResult I) =>
        seqBatchOTSubGuessArg I p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1
          p.1.2.2.2.2.2 p.2.1 p.2.2)
      (encProd
        (encProd encUnary (encProd encBits (encProd encBits
          (encProd (encPi encBits) (encProd (encPi encBits) encBits)))))
        (encProd (encList (encTransferStepResult Finset.univ)) (encList (encSimStepResult I))))
      encBits := by
  let encH := encProd encUnary (encProd encBits (encProd encBits
    (encProd (encPi (Index := ↥I) encBits) (encProd (encPi (Index := ↥I) encBits) encBits))))
  let encT := encList (encTransferStepResult Finset.univ)
  let encS := encList (encSimStepResult I)
  let encIn := encProd encH (encProd encT encS)
  let hH := ComputableInPolyTime.fst encH (encProd encT encS)
  let hPR := (ComputableInPolyTime.fst encT encS).comp (ComputableInPolyTime.snd encH _)
  let hSR := (ComputableInPolyTime.snd encT encS).comp (ComputableInPolyTime.snd encH _)
  let hN := (ComputableInPolyTime.fst encUnary _).comp hH
  let hS1 := (ComputableInPolyTime.snd encUnary _).comp hH
  let hD := (ComputableInPolyTime.fst encBits _).comp hS1
  let hS2 := (ComputableInPolyTime.snd encBits _).comp hS1
  let hSt := (ComputableInPolyTime.fst encBits _).comp hS2
  let hS3 := (ComputableInPolyTime.snd encBits _).comp hS2
  let hSubC := (ComputableInPolyTime.fst (encPi encBits) _).comp hS3
  let hS4 := (ComputableInPolyTime.snd (encPi encBits) _).comp hS3
  let hSubR := (ComputableInPolyTime.fst (encPi encBits) _).comp hS4
  let hO1 := (ComputableInPolyTime.snd (encPi encBits) _).comp hS4
  let hSaved := decSeqBatchOTSubSaved.computableInPolyTime.comp hSt
  have hViewVec : ComputableInPolyTime (fun (p :
        (ℕ × List Bool × List Bool × (↥I → List Bool) × (↥I → List Bool) × List Bool) ×
        List (TransferStepResult Finset.univ) × List (SimStepResult I)) (i : ↥I) =>
      let saved := decSeqBatchOTSubSaved.decode p.1.2.2.1
      encSubViewWords ⟨if i.val = 0 then saved.q0Word else saved.q1Word,
        encList encBits (p.2.1.map (fun res => res.coinsJ ⟨i.val, Finset.mem_univ _⟩) ++
          p.1.2.2.2.1 i :: p.2.2.map (fun res => res.coinsJ i)),
        encList encBits (p.2.1.map (fun res => res.recvJ ⟨i.val, Finset.mem_univ _⟩) ++
          p.1.2.2.2.2.1 i :: p.2.2.map (fun res => res.recvJ i))⟩) encIn (encPi encBits) := by
    refine ComputableInPolyTime.pi fun i => ?_
    let ui : ↥(Finset.univ : Finset (Fin 2)) := ⟨i.val, Finset.mem_univ _⟩
    let hCL := (ComputableInPolyTime.listAppend encBits).comp
      ((ComputableInPolyTime.mapWith ((ComputableInPolyTime.pi_apply encBits ui).comp
        (transferStepResult_coinsJ_polyTime (ComputableInPolyTime.snd encUnit _)))
        (ComputableInPolyTime.const ()) hPR).prod ((ComputableInPolyTime.cons encBits).comp
        (((ComputableInPolyTime.pi_apply encBits i).comp hSubC).prod
          (ComputableInPolyTime.mapWith ((ComputableInPolyTime.pi_apply encBits i).comp
            (simStepResult_coinsJ_polyTime (ComputableInPolyTime.snd encUnit _)))
            (ComputableInPolyTime.const ()) hSR))))
    let hRL := (ComputableInPolyTime.listAppend encBits).comp
      ((ComputableInPolyTime.mapWith ((ComputableInPolyTime.pi_apply encBits ui).comp
        (transferStepResult_recvJ_polyTime (ComputableInPolyTime.snd encUnit _)))
        (ComputableInPolyTime.const ()) hPR).prod ((ComputableInPolyTime.cons encBits).comp
        (((ComputableInPolyTime.pi_apply encBits i).comp hSubR).prod
          (ComputableInPolyTime.mapWith ((ComputableInPolyTime.pi_apply encBits i).comp
            (simStepResult_recvJ_polyTime (ComputableInPolyTime.snd encUnit _)))
            (ComputableInPolyTime.const ()) hSR))))
    have hIn : ComputableInPolyTime (fun p => if i.val = 0 then
        (decSeqBatchOTSubSaved.decode p.1.2.2.1).q0Word
        else (decSeqBatchOTSubSaved.decode p.1.2.2.1).q1Word) encIn encBits := by
      by_cases hi0 : i.val = 0 <;> simp only [hi0, ↓reduceIte]
      · exact seqBatchOTSubSaved_q0Word_polyTime.comp hSaved
      · exact seqBatchOTSubSaved_q1Word_polyTime.comp hSaved
    exact (hIn.prod ((hCL.of_enc_eq fun _ => rfl).prod
      (hRL.of_enc_eq fun _ => rfl))).of_enc_eq fun _ => rfl
  have hOut1L := (ComputableInPolyTime.listAppend encBits).comp
    ((ComputableInPolyTime.mapWith (transferStepResult_out1_polyTime
      (ComputableInPolyTime.snd encUnit _)) (ComputableInPolyTime.const ()) hPR).prod
      ((ComputableInPolyTime.cons encBits).comp (hO1.prod (ComputableInPolyTime.mapWith
        seqBatchOTSubPick_polyTime (ComputableInPolyTime.const ())
        (seqBatchOTSubSuffPairs_polyTime.comp hSt)))))
  have hOutVec : ComputableInPolyTime (fun p => (Fin.cases (encUnit ()) (fun _ => encList encBits
      (p.2.1.map (fun res => res.out1) ++ p.1.2.2.2.2.2 ::
        (seqBatchOTSubSuffPairs p.1.2.2.1).map fun q => cond q.2 q.1.2 q.1.1)) :
      Fin 2 → List Bool)) encIn (encPi encBits) := by
    refine ComputableInPolyTime.pi fun s => ?_
    fin_cases s
    · exact ComputableInPolyTime.const (encUnit ())
    · exact hOut1L.of_enc_eq fun _ => rfl
  let hZState := ((ComputableInPolyTime.snd encBits _).comp
    ((ComputableInPolyTime.snd encBits _).comp ((ComputableInPolyTime.snd encUnary _).comp
      (ComputableInPolyTime.snd encBool _)))).comp seqBatchOTSubSaved_proj_polyTime
  exact (hN.prod (hD.prod ((hZState.comp hSaved).prod
    ((hViewVec.of_enc_eq fun _ => rfl).prod (hOutVec.of_enc_eq fun _ => rfl))))).of_enc_eq
    fun _ => rfl

private noncomputable def seqBatchOTSubGuess (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d))}
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) {I : Finset (Fin 2)}
    (S₂ : Option (SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I))
    (subRealExt : List Bool → ProbComp (List Bool)) (zGuessExt : List Bool → ProbComp Bool)
    (n : ℕ) (d : Desc) (state : List Bool)
    (r : ((i : ↥I) → PartyView (OTIn (M n d)) (Coins₂ n d) (sc₂ n d) ↑i) ×
      ((i : Fin 2) → OTOut (M n d) i)) : ProbComp Bool :=
  let saved := decSeqBatchOTSubSaved.decode state
  if saved.valid then do
    let prefRes ← (seqBatchOTSubPrefItems state).mapM fun item =>
      runSingleSubRealWord encDesc Finset.univ subRealExt (n, d, item)
    let suffRes ← (seqBatchOTSubSuffItems state).mapM fun item =>
      runSingleSubSimWord encDesc I (optSingleSimExt mEnc coins₂ received₂ S₂) (n, d, item)
    zGuessExt (seqBatchOTSubGuessArg I n (encDesc d) state
      (fun i => (coins₂.enc i.val) ((coins₂.rep n d i.val) (r.1 i).coins))
      (fun i => (received₂.enc i.val) ((received₂.rep n d i.val) (r.1 i).received))
      (mEnc.enc (mEnc.rep n d (r.2 1))) prefRes suffRes)
  else pure false

private theorem isPPTOn_seqBatchOTSubGuess (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) {I : Finset (Fin 2)}
    (S₂ : Option (SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I))
    {subRealExt : List Bool → ProbComp (List Bool)}
    (hSubRealExt : IsPPTOn encBits encBits subRealExt) {zGuessExt : List Bool → ProbComp Bool}
    (hzGuessExt : IsPPTOn encBits encBool zGuessExt) :
    IsPPTOn
      (encGuessInput (otSubEncoding (sub := sub) mEnc coins₂ received₂).toEncoding (I := I))
      encBool (fun y => seqBatchOTSubGuess mEnc coins₂ received₂ S₂ subRealExt zGuessExt
        y.secParam y.desc y.state (y.views, y.outputs)) := by
  let E₀ := (otSubEncoding (sub := sub) mEnc coins₂ received₂).toEncoding
  let encG := encGuessInput E₀ (I := I)
  have hBase : ComputableInPolyTime (fun y :
      GuessInput (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I => (y.secParam, y.desc, y.state,
        (E₀.view.encCoalition y.secParam y.desc I) y.views,
        (E₀.output.encAll y.secParam y.desc) y.outputs))
      encG (encProd encUnary (encProd encDesc (encProd encBits (encProd encBits encBits)))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  let hN := (ComputableInPolyTime.fst encUnary _).comp hBase
  let hD := (ComputableInPolyTime.fst encDesc _).comp
    ((ComputableInPolyTime.snd encUnary _).comp hBase)
  let hDW := (ComputableInPolyTime.of_eq (f := encDesc) (encIn := encDesc) (encOut := encBits)
    fun _ => rfl).comp hD
  let hS2 := (ComputableInPolyTime.snd encDesc _).comp
    ((ComputableInPolyTime.snd encUnary _).comp hBase)
  let hState := (ComputableInPolyTime.fst encBits _).comp hS2
  let hS3 := (ComputableInPolyTime.snd encBits _).comp hS2
  let hValid := ((ComputableInPolyTime.fst encBool _).comp seqBatchOTSubSaved_proj_polyTime).comp
    (decSeqBatchOTSubSaved.computableInPolyTime.comp hState)
  let encT := encList (encTransferStepResult Finset.univ)
  let encS := encList (encSimStepResult I)
  let hPrefMap := (isPPTOn_runSingleSubRealWord Finset.univ hSubRealExt).preprocess
    ((hN.comp (ComputableInPolyTime.fst encG _)).prod
      ((hD.comp (ComputableInPolyTime.fst encG _)).prod (ComputableInPolyTime.snd encG _)))
  have hPrefStep : IsPPTOn encG encT fun y => (seqBatchOTSubPrefItems y.state).mapM fun item =>
      runSingleSubRealWord encDesc Finset.univ subRealExt (y.secParam, y.desc, item) :=
    hPrefMap.mapMWith (seqBatchOTSubPrefItems_polyTime.comp hState)
  let hSimMap := (isPPTOn_runSingleSubSimWord I
      (isPPTOn_optSingleSimExt mEnc coins₂ received₂ S₂)).preprocess
    ((hN.comp ((ComputableInPolyTime.fst encG encT).comp
      (ComputableInPolyTime.fst (encProd encG encT) _))).prod
      ((hD.comp ((ComputableInPolyTime.fst encG encT).comp
        (ComputableInPolyTime.fst (encProd encG encT) _))).prod
        (ComputableInPolyTime.snd (encProd encG encT) _)))
  have hSuffStep : IsPPTOn (encProd encG encT) encS fun p => (seqBatchOTSubSuffItems p.1.state).mapM
      fun item => runSingleSubSimWord encDesc I (optSingleSimExt mEnc coins₂ received₂ S₂)
        (p.1.secParam, p.1.desc, item) :=
    hSimMap.mapMWith ((seqBatchOTSubSuffItems_polyTime.comp hState).comp
      (ComputableInPolyTime.fst encG encT))
  let hVw := (Decoder.bits.pi (Index := ↥I)).computableInPolyTime.comp
    ((ComputableInPolyTime.fst encBits _).comp hS3)
  let decVw (y : GuessInput (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I) (i : ↥I) :=
    decSubViewWords.decode ((Decoder.bits.pi (Index := ↥I)).decode
      ((E₀.view.encCoalition y.secParam y.desc I) y.views) i)
  let subC y i := (decVw y i).coins
  let subR y i := (decVw y i).received
  let o1 (y : GuessInput (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I) :=
    (Decoder.bits.pi (Index := Fin 2)).decode ((E₀.output.encAll y.secParam y.desc) y.outputs) 1
  let hSubDec (i : ↥I) := decSubViewWords.computableInPolyTime.comp
    ((ComputableInPolyTime.pi_apply encBits i).comp hVw)
  let hSubC := ComputableInPolyTime.pi fun i => encSubViewWords_coins_polyTime (hSubDec i)
  let hSubR := ComputableInPolyTime.pi fun i => encSubViewWords_received_polyTime (hSubDec i)
  let hO1 : ComputableInPolyTime o1 encG encBits :=
    (ComputableInPolyTime.pi_apply encBits (1 : Fin 2)).comp
      ((Decoder.bits.pi (Index := Fin 2)).computableInPolyTime.comp
        ((ComputableInPolyTime.snd encBits _).comp hS3))
  let hZArg := (seqBatchOTSubGuessArg_polyTime I).comp
    (((hN.prod (hDW.prod (hState.prod (hSubC.prod (hSubR.prod hO1))))).comp
      ((ComputableInPolyTime.fst encG encT).comp
        (ComputableInPolyTime.fst (encProd encG encT) _))).prod
      (((ComputableInPolyTime.snd encG encT).comp
        (ComputableInPolyTime.fst (encProd encG encT) encS)).prod
        (ComputableInPolyTime.snd (encProd encG encT) encS)))
  let suffBody (y : GuessInput (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I)
      (prefRes : List (TransferStepResult Finset.univ)) : ProbComp Bool :=
    (seqBatchOTSubSuffItems y.state).mapM (fun item =>
      runSingleSubSimWord encDesc I (optSingleSimExt mEnc coins₂ received₂ S₂)
        (y.secParam, y.desc, item)) >>= fun suffRes =>
    zGuessExt (seqBatchOTSubGuessArg I y.secParam (encDesc y.desc) y.state
      (subC y) (subR y) (o1 y) prefRes suffRes)
  have hBranch : IsPPTOn encG encBool fun y =>
      ((seqBatchOTSubPrefItems y.state).mapM fun item =>
        runSingleSubRealWord encDesc Finset.univ subRealExt (y.secParam, y.desc, item)) >>=
        suffBody y :=
    hPrefStep.bind_with (hSuffStep.bind_with (hzGuessExt.preprocess hZArg) :
      IsPPTOn (encProd encG encT) encBool fun p => suffBody p.1 p.2)
  refine (IsPPTOn.cond hValid hBranch (ComputableInPolyTime.const false).isPPTOn).congr fun y => ?_
  dsimp only [seqBatchOTSubGuess, suffBody]
  by_cases hv : (decSeqBatchOTSubSaved.decode y.state).valid = true
  · simp only [Function.comp_apply, hv, ↓reduceIte, ProbComp.eval_bind]
    refine congrArg _ (funext fun prefRes => congrArg _ (funext fun suffRes => ?_))
    have hDecVw (i : ↥I) : decVw y i = E₀.view.rep y.secParam y.desc i.val (y.views i) := by
      dsimp only [decVw]
      rw [encCoalition_eq_encPi, congrFun ((Decoder.bits.pi (Index := ↥I)).decode_enc _) i,
        decSubViewWords.decode_enc]
    have hC (i : ↥I) : subC y i =
        (coins₂.enc i.val) ((coins₂.rep y.secParam y.desc i.val) (y.views i).coins) :=
      congrArg SubViewWords.coins (hDecVw i)
    have hR (i : ↥I) : subR y i = (received₂.enc i.val)
        ((received₂.rep y.secParam y.desc i.val) (y.views i).received) :=
      congrArg SubViewWords.received (hDecVw i)
    have ho1 : o1 y = (E₀.output.enc 1) ((E₀.output.rep y.secParam y.desc 1) (y.outputs 1)) := by
      dsimp only [o1]
      rw [Detail.encAll_eq_encPi]
      exact congrFun ((Decoder.bits.pi (Index := Fin 2)).decode_enc _) 1
    rw [funext hC, funext hR, ho1]
    rfl
  · simp [hv]

end PrivatePPTSub

/-- Uniform strict-PPT joint-real-execution certificate for a single-OT protocol family `sub`,
with coalition `Finset.univ` views encoded under `otSubEncoding` and outputs under
`otOutEncoding`. -/
@[expose] def SeqBatchOTSubRealPPT {Desc : Type} (encDesc : Desc ↪ List Bool)
    {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {spec₂ : ℕ → Desc → MultiOracleSpec} {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : ℕ → Desc → Fin 2 → Type}
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) : Prop :=
  IsPPTOn (encParamValue encDesc fun n d => (otInEncoding mEnc).encAll n d)
    (encProd encBits encBits) fun p =>
    (fun r => (((otSubEncoding (sub := sub) mEnc coins₂ received₂).toEncoding.view.encCoalition
        p.secParam p.desc Finset.univ) r.1,
        ((otOutEncoding mEnc).encAll p.secParam p.desc) r.2)) <$>
      (sub p.secParam p.desc).realJointProg (W₂ p.secParam p.desc) Finset.univ p.val

/-- A strict-PPT single-OT environment that samples a uniform transfer index via
`sampleDyadicIndex` and runs a sequential batched-OT environment `Z` in the corresponding
hybrid between real subprotocol calls (`< idx`) and simulated ones (`> idx`). -/
noncomputable def seqBatchOTSubEnv {Desc : Type} {encDesc : Desc ↪ List Bool} (k : ℕ → ℕ)
    {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {spec₂ : ℕ → Desc → MultiOracleSpec} {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : ℕ → Desc → Fin 2 → Type}
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) (I : Finset (Fin 2))
    (S₂ : Option (SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I))
    (hSubReal : SeqBatchOTSubRealPPT encDesc mEnc sub W₂ coins₂ received₂)
    (Z : Environment (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) I)
    (hZ : Environment.IsPPT (batchSubEncoding k mEnc coins₂ received₂).toEncoding Z) :
    Environment (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I where
  choose := seqBatchOTSubChoose k mEnc Z
  guess := seqBatchOTSubGuess mEnc coins₂ received₂ S₂
    (pptWordExt (IsPPTOn.map hSubReal ComputableInPolyTime.id'.encoding_comp)) (pptBoolExt hZ.guess)

/-- PPT certificate for `seqBatchOTSubEnv`. -/
theorem isPPT_seqBatchOTSubEnv {Desc : Type} {encDesc : Desc ↪ List Bool}
    (k : ℕ → ℕ) (hk : ComputableInPolyTime k encUnary encUnary)
    {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {spec₂ : ℕ → Desc → MultiOracleSpec} {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : ℕ → Desc → Fin 2 → Type}
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) (I : Finset (Fin 2))
    (S₂ : Option (SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I))
    (hSubReal : SeqBatchOTSubRealPPT encDesc mEnc sub W₂ coins₂ received₂)
    (Z : Environment (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) I)
    (hZ : Environment.IsPPT (batchSubEncoding k mEnc coins₂ received₂).toEncoding Z) :
    Environment.IsPPT (otSubEncoding (sub := sub) mEnc coins₂ received₂).toEncoding
      (seqBatchOTSubEnv k mEnc sub W₂ coins₂ received₂ I S₂ hSubReal Z hZ) :=
  ⟨isPPTOn_seqBatchOTSubChoose k hk mEnc coins₂ received₂ Z hZ,
    isPPTOn_seqBatchOTSubGuess mEnc sub coins₂ received₂ S₂
      (isPPTOn_pptWordExt (IsPPTOn.map hSubReal ComputableInPolyTime.id'.encoding_comp))
      (isPPTOn_pptBoolExt hZ.guess)⟩

section PrivateSeqLemmas

variable {Desc : Type} {encDesc : Desc ↪ List Bool} {M : ℕ → Desc → Type}
  {spec₂ : ℕ → Desc → MultiOracleSpec} {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
  {Coins₂ : ℕ → Desc → Fin 2 → Type}

private theorem list_take_ofFn {α : Type} {k j : ℕ} (f : Fin k → α) (hj : j ≤ k) :
    (List.ofFn f).take j = List.ofFn fun t : Fin j => f ⟨t.val, by omega⟩ :=
  List.ext_getElem (by simp [hj]) fun _ _ _ => by simp

private theorem list_drop_ofFn {α : Type} {k j : ℕ} (f : Fin k → α) (hj : j ≤ k) :
    (List.ofFn f).drop j = List.ofFn fun t : Fin (k - j) => f ⟨j + t.val, by omega⟩ :=
  List.ext_getElem (by simp) fun _ _ _ => by simp

private theorem seqBatchOTSubPrefItems_eq {k : ℕ → ℕ} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d))}
    (n : ℕ) (d : Desc) (ch : InputChoice (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) n d)
    {idx : ℕ} (hidx : idx < k n) :
    seqBatchOTSubPrefItems
        (encSeqBatchOTSubSaved ⟨true, idx,
          ((batchQueryEncoding k mEnc).enc 0) ((batchQueryEncoding k mEnc).rep n d 0 (ch.inputs 0)),
          ((batchQueryEncoding k mEnc).enc 1) ((batchQueryEncoding k mEnc).rep n d 1 (ch.inputs 1)),
          ch.state⟩) =
      List.ofFn fun t : Fin idx =>
        ((mEnc.enc (mEnc.rep n d (ch.inputs 0 ⟨t.val, by omega⟩ false)),
          mEnc.enc (mEnc.rep n d (ch.inputs 0 ⟨t.val, by omega⟩ true))),
         ch.inputs 1 ⟨t.val, by omega⟩) := by
  have hdec := decode_batchQueryWords_pair k mEnc n d ch
  dsimp only [seqBatchOTSubPrefItems]
  rw [decSeqBatchOTSubSaved.decode_enc]
  dsimp only [SeqBatchOTSubSaved.idx, SeqBatchOTSubSaved.q0Word, SeqBatchOTSubSaved.q1Word]
  rw [hdec.1, hdec.2, list_take_ofFn _ hidx.le,
    list_take_ofFn (f := (ch.inputs 1 : Fin (k n) → Bool)) hidx.le]
  exact list_zip_ofFn _ _

private theorem seqBatchOTSubSuffPairs_eq {k : ℕ → ℕ} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d))}
    (n : ℕ) (d : Desc) (ch : InputChoice (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) n d)
    {idx : ℕ} (hidx : idx < k n) :
    seqBatchOTSubSuffPairs
        (encSeqBatchOTSubSaved ⟨true, idx,
          ((batchQueryEncoding k mEnc).enc 0) ((batchQueryEncoding k mEnc).rep n d 0 (ch.inputs 0)),
          ((batchQueryEncoding k mEnc).enc 1) ((batchQueryEncoding k mEnc).rep n d 1 (ch.inputs 1)),
          ch.state⟩) =
      List.ofFn fun t : Fin (k n - (idx + 1)) =>
        ((mEnc.enc (mEnc.rep n d (ch.inputs 0 ⟨idx + 1 + t.val, by omega⟩ false)),
          mEnc.enc (mEnc.rep n d (ch.inputs 0 ⟨idx + 1 + t.val, by omega⟩ true))),
         ch.inputs 1 ⟨idx + 1 + t.val, by omega⟩) := by
  have hdec := decode_batchQueryWords_pair k mEnc n d ch
  dsimp only [seqBatchOTSubSuffPairs]
  rw [decSeqBatchOTSubSaved.decode_enc]
  dsimp only [SeqBatchOTSubSaved.idx, SeqBatchOTSubSaved.q0Word, SeqBatchOTSubSaved.q1Word]
  rw [hdec.1, hdec.2, list_drop_ofFn (j := idx + 1) _ hidx,
    list_drop_ofFn (j := idx + 1) (f := (ch.inputs 1 : Fin (k n) → Bool)) hidx]
  exact list_zip_ofFn _ _

private theorem seqBatchOTSubSuffItems_eq {k : ℕ → ℕ}
    (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d))}
    (n : ℕ) (d : Desc) (ch : InputChoice (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) n d)
    {idx : ℕ} (hidx : idx < k n) :
    seqBatchOTSubSuffItems
        (encSeqBatchOTSubSaved ⟨true, idx,
          ((batchQueryEncoding k mEnc).enc 0) ((batchQueryEncoding k mEnc).rep n d 0 (ch.inputs 0)),
          ((batchQueryEncoding k mEnc).enc 1) ((batchQueryEncoding k mEnc).rep n d 1 (ch.inputs 1)),
          ch.state⟩) =
      List.ofFn fun t : Fin (k n - (idx + 1)) =>
        ((mEnc.enc (mEnc.rep n d (ch.inputs 0 ⟨idx + 1 + t.val, by omega⟩ false)),
          mEnc.enc (mEnc.rep n d (ch.inputs 0 ⟨idx + 1 + t.val, by omega⟩ true))),
         ch.inputs 1 ⟨idx + 1 + t.val, by omega⟩,
         cond (ch.inputs 1 ⟨idx + 1 + t.val, by omega⟩)
           (mEnc.enc (mEnc.rep n d (ch.inputs 0 ⟨idx + 1 + t.val, by omega⟩ true)))
           (mEnc.enc (mEnc.rep n d (ch.inputs 0 ⟨idx + 1 + t.val, by omega⟩ false)))) := by
  dsimp only [seqBatchOTSubSuffItems]
  rw [seqBatchOTSubSuffPairs_eq mEnc n d ch hidx, List.map_ofFn]
  rfl

private theorem bind_subCoalition_refl_apply {M : Type} {spec₂ : MultiOracleSpec}
    {sc₂ : Schedule 2 spec₂} {Coins₂ : Fin 2 → Type}
    (κ : (J : Finset (Fin 2)) → ((s : Fin 2) → OTIn M s) →
      PMF (((s : J) → PartyView (OTIn M) Coins₂ sc₂ s.val) × ((s : Fin 2) → OTOut M s)))
    (I : Finset (Fin 2)) (q : (s : Fin 2) → OTIn M s)
    (g : ((s : I) → PartyView (OTIn M) Coins₂ sc₂ s.val) × ((s : Fin 2) → OTOut M s) → PMF Bool) :
    ((κ (Composition.subCoalition (Function.Embedding.refl (Fin 2)) I) q).bind fun r =>
        g (fun i => r.1 ⟨i.val, Composition.mem_subCoalition.mpr i.property⟩, r.2)) =
      (κ I q).bind g := by
  have aux (J : Finset (Fin 2)) (hJ : J = I) :
      ((κ J q).bind fun r => g (fun i => r.1 ⟨i.val, hJ ▸ i.property⟩, r.2)) = (κ I q).bind g := by
    subst hJ
    rfl
  exact aux _ (Composition.subCoalition_refl I)

private theorem seqBatchOTReceivedRep_cons
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) {I : Finset (Fin 2)}
    (n : ℕ) (d : Desc) (k' : ℕ)
    (recv₀ : (s : ↥(Composition.subCoalition (Function.Embedding.refl (Fin 2)) I)) →
      (sc₂ n d).Received s.val)
    (r : (i : I) → (Schedule.compose (fun _ => sc₂ n d)
      (seqBatchOTSchedule k' (M n d))).Received i.val) (i : I) :
    received₂.enc i.val (received₂.rep n d i.val
        (recv₀ ⟨i.val, Composition.mem_subCoalition.mpr i.property⟩)) ::
      (seqBatchOTReceivedRep (M := M) sc₂ received₂ n d i.val k' (r i)).map
        (received₂.enc i.val) =
      (seqBatchOTReceivedRep (M := M) sc₂ received₂ n d i.val (k' + 1)
        (Schedule.Received.append (Composition.pushScheduleReceivedRestrict
          (Function.Embedding.refl (Fin 2)) I (sc₂ n d) recv₀ i) (r i))).map
        (received₂.enc i.val) := by
  dsimp only [seqBatchOTReceivedRep]
  rw [Schedule.Received.split_append]
  exact congrArg (· :: _) (congrArg (fun x => received₂.enc i.val (received₂.rep n d i.val x))
    (Composition.pullScheduleReceived_pushScheduleReceivedRestrict
      (Function.Embedding.refl (Fin 2)) I (sc₂ n d) recv₀ i.property).symm)

section SeqOTSteps

private abbrev SeqBatchOTStepDist {sp : MultiOracleSpec} (sc : Schedule 2 sp)
    (C : Fin 2 → Type) (M₀ : Type) (k : ℕ) (I : Finset (Fin 2)) (Out : Fin 2 → Type) :=
  ((i : I) → Schedule.SubCoins (fun _ => C) (seqBatchOTSchedule k M₀) i.val ×
    (Schedule.compose (fun _ => sc) (seqBatchOTSchedule k M₀)).Received i.val) ×
    ((i : Fin 2) → Out i) → ProbComp Bool

private abbrev SeqBatchOTStepFEq (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) {I : Finset (Fin 2)}
    {n : ℕ} {d : Desc} {k : ℕ} {State Out : Fin 2 → Type}
    (st : (i : Fin 2) → State i)
    (output : (s : Fin 2) → State s → (Fin k → OTOut (M n d) s) → Out s)
    (D : SeqBatchOTStepDist (sc₂ n d) (Coins₂ n d) (M n d) k I Out)
    (F : (I → List (List Bool)) → (I → List (List Bool)) → List (List Bool) → PMF Bool) : Prop :=
  ∀ (c : (i : I) → Schedule.SubCoins (fun _ => Coins₂ n d) (seqBatchOTSchedule k (M n d)) i.val)
    (r : (i : I) → (Schedule.compose (fun _ => sc₂ n d)
      (seqBatchOTSchedule k (M n d))).Received i.val)
    (ans : (i : Fin 2) → Fin k → OTOut (M n d) i),
    ProbComp.eval (D ((fun i => (c i, r i)), fun i => output i (st i) (ans i))) =
    F (fun i => (seqBatchOTCoinsRep (M := M) coins₂ n d i.val k (c i)).map (coins₂.enc i.val))
      (fun i => (seqBatchOTReceivedRep (M := M) sc₂ received₂ n d i.val k (r i)).map
        (received₂.enc i.val))
      (List.ofFn fun t : Fin k => encOTOut mEnc n d (ans 1 t))

variable (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
  (sub : (n : ℕ) → (d : Desc) →
    Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
  (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))
  (coins₂ : PartyEncoding Desc 2 Coins₂)
  (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s)

private noncomputable def seqOTSimItem {n : ℕ} {d : Desc} (p : M n d × M n d) (b : Bool) :
    (List Bool × List Bool) × Bool × List Bool :=
  ((mEnc.enc (mEnc.rep n d p.1), mEnc.enc (mEnc.rep n d p.2)), b,
    cond b (mEnc.enc (mEnc.rep n d p.2)) (mEnc.enc (mEnc.rep n d p.1)))

private theorem seqBatchOT_step_F_eq {I : Finset (Fin 2)} {n : ℕ} {d : Desc} {k' : ℕ}
    {State Out : Fin 2 → Type} (st : (i : Fin 2) → State i)
    (output : (s : Fin 2) → State s → (Fin (k' + 1) → OTOut (M n d) s) → Out s)
    (D : SeqBatchOTStepDist (sc₂ n d) (Coins₂ n d) (M n d) (k' + 1) I Out)
    (F : (I → List (List Bool)) → (I → List (List Bool)) → List (List Bool) → PMF Bool)
    (hD : SeqBatchOTStepFEq mEnc coins₂ received₂ st output D F)
    (coins₀ : (s : ↥(Composition.subCoalition (Function.Embedding.refl (Fin 2)) I)) →
      Coins₂ n d s.val)
    (recv₀ : (s : ↥(Composition.subCoalition (Function.Embedding.refl (Fin 2)) I)) →
      (sc₂ n d).Received s.val)
    (ans₀ : (i : Fin 2) → OTOut (M n d) i)
    (c : (i : I) → Schedule.SubCoins (fun _ => Coins₂ n d) (seqBatchOTSchedule k' (M n d)) i.val)
    (r : (i : I) → (Schedule.compose (fun _ => sc₂ n d)
      (seqBatchOTSchedule k' (M n d))).Received i.val)
    (ans : (i : Fin 2) → Fin k' → OTOut (M n d) i) :
    ProbComp.eval (D ((fun i : I =>
        ((Composition.pushTupleRestrict (Function.Embedding.refl (Fin 2)) I coins₀ i, c i),
          Schedule.Received.append (Composition.pushScheduleReceivedRestrict
            (Function.Embedding.refl (Fin 2)) I (sc₂ n d) recv₀ i) (r i))),
        fun i => output i (st i) (Fin.cons (ans₀ i) (ans i)))) =
      F (fun i => coins₂.enc i.val (coins₂.rep n d i.val
            (coins₀ ⟨i.val, Composition.mem_subCoalition.mpr i.property⟩)) ::
          (seqBatchOTCoinsRep (M := M) coins₂ n d i.val k' (c i)).map (coins₂.enc i.val))
        (fun i => received₂.enc i.val (received₂.rep n d i.val
            (recv₀ ⟨i.val, Composition.mem_subCoalition.mpr i.property⟩)) ::
          (seqBatchOTReceivedRep (M := M) sc₂ received₂ n d i.val k' (r i)).map
            (received₂.enc i.val))
        (encOTOut mEnc n d (ans₀ 1) ::
          List.ofFn fun t : Fin k' => encOTOut mEnc n d (ans 1 t)) := by
  let cAll : (i : I) → _ := fun i =>
    (Composition.pushTupleRestrict (Function.Embedding.refl (Fin 2)) I coins₀ i, c i)
  let rAll : (i : I) → _ := fun i => Schedule.Received.append
    (Composition.pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I (sc₂ n d)
      recv₀ i) (r i)
  rw [hD cAll rAll (fun i => Fin.cons (ans₀ i) (ans i))]
  exact congr (congr (congrArg F (funext fun _ => rfl))
    (funext fun i => (seqBatchOTReceivedRep_cons received₂ n d k' recv₀ r i).symm))
    List.ofFn_succ

private theorem eval_roundEnv_seqOTSteps_zero {I : Finset (Fin 2)}
    (S : SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I)
    (hS : S.IsPPT (otSubEncoding (sub := sub) mEnc coins₂ received₂).toEncoding)
    (n : ℕ) (d : Desc) (k' : ℕ) {State Out : Fin 2 → Type}
    (q0 : Fin (k' + 1) → M n d × M n d) (q1 : Fin (k' + 1) → Bool) (st : (i : Fin 2) → State i)
    (qStep : Fin (k' + 1) → (s : Fin 2) → State s → OTIn (M n d) s)
    (hq : ∀ t s, qStep t s (st s) = Fin.cases (q0 t) (fun _ => q1 t) s)
    (output : (s : Fin 2) → State s → (Fin (k' + 1) → OTOut (M n d) s) → Out s)
    (D : SeqBatchOTStepDist (sc₂ n d) (Coins₂ n d) (M n d) (k' + 1) I Out)
    (F : (I → List (List Bool)) → (I → List (List Bool)) → List (List Bool) → PMF Bool)
    (hD : SeqBatchOTStepFEq mEnc coins₂ received₂ st output D F)
    (κ : (J : Finset (Fin 2)) → ((s : Fin 2) → OTIn (M n d) s) →
      PMF (((s : J) → PartyView (OTIn (M n d)) (Coins₂ n d) (sc₂ n d) s.val) ×
        ((s : Fin 2) → OTOut (M n d) s))) :
    (κ I (Fin.cases (q0 0) (fun _ => q1 0))).bind (fun r =>
      (ProbComp.eval ((List.ofFn fun t : Fin k' =>
          ((mEnc.enc (mEnc.rep n d (q0 t.succ).1), mEnc.enc (mEnc.rep n d (q0 t.succ).2)),
           q1 t.succ, cond (q1 t.succ) (mEnc.enc (mEnc.rep n d (q0 t.succ).2))
             (mEnc.enc (mEnc.rep n d (q0 t.succ).1)))).mapM fun item =>
          runSingleSubSimWord encDesc I
            (pptWordExt (hS.map ComputableInPolyTime.id'.encoding_comp)) (n, d, item))).bind
        fun suffRes =>
          F (fun i => coins₂.enc i.val (coins₂.rep n d i.val (r.1 i).coins) ::
                suffRes.map (fun s => s.coinsJ i))
            (fun i => received₂.enc i.val (received₂.rep n d i.val (r.1 i).received) ::
                suffRes.map (fun s => s.recvJ i))
            (encOTOut mEnc n d (r.2 1) :: List.ofFn fun t : Fin k' =>
              cond (q1 t.succ) (mEnc.enc (mEnc.rep n d (q0 t.succ).2))
                (mEnc.enc (mEnc.rep n d (q0 t.succ).1)))) =
    (Composition.roundEnv (otWorld (M n d)) (fun _ J => liftSingleOTSim mEnc sub W₂ S J n d)
        (fun _ J q => (sub n d).realJoint (W₂ n d) J q) I
        (seqOTSteps (k' + 1) qStep output) 0 st D).bind
      (Composition.roundGame fun _ J q => κ J q) := by
  rw [seqOTSteps, Composition.roundEnv, Composition.roundGame, PMF.pure_bind]
  dsimp only [Sum.elim_inr, Composition.roundDistinguisher]
  rw [show (fun s => qStep 0 s (st (Function.Embedding.refl (Fin 2) s))) =
    Fin.cases (q0 0) (fun _ => q1 0) from funext fun s => hq 0 s]
  refine (bind_subCoalition_refl_apply κ I (Fin.cases (q0 0) (fun _ => q1 0)) _).symm.trans ?_
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  let rI := (fun i : I => r.1 ⟨i.val, Composition.mem_subCoalition.mpr i.property⟩, r.2)
  let Deliv (s : Fin 2) :=
    (s' : Fin 2) → Function.Embedding.refl (Fin 2) s' = s → (otSpec (M n d)).Answer () s'
  let nextSt := fun i => (st i, Round.deliverOracle (spec := otSpec (M n d)) (op := ())
    (Function.Embedding.refl (Fin 2)) r.2 i)
  let qStep' := fun (t : Fin k') s (st' : State s × Deliv s) => qStep t.succ s st'.1
  let output' := fun s (st' : State s × Deliv s) (ans : Fin k' → OTOut (M n d) s) =>
    output s st'.1 (Fin.cons (st'.2 s rfl) ans)
  let items := List.ofFn fun t : Fin k' => seqOTSimItem mEnc (q0 t.succ) (q1 t.succ)
  let ansI := fun (i : I) (t : Fin k') =>
    otOutputs (Fin.cases (q0 t.succ) (fun _ => q1 t.succ)) i.val
  let G (cs rs : I → List (List Bool)) := F
    (fun i => coins₂.enc i.val (coins₂.rep n d i.val (rI.1 i).coins) :: cs i)
    (fun i => received₂.enc i.val (received₂.rep n d i.val (rI.1 i).received) :: rs i)
    (encOTOut mEnc n d (r.2 1) :: List.ofFn fun t : Fin k' =>
      cond (q1 t.succ) (mEnc.enc (mEnc.rep n d (q0 t.succ).2))
        (mEnc.enc (mEnc.rep n d (q0 t.succ).1)))
  let hItem (t : Fin k') :
      items.get (t.cast List.length_ofFn.symm) = seqOTSimItem mEnc (q0 t.succ) (q1 t.succ) := by
    simp only [items, List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast, Fin.eta]
  have heval := eval_mapM_seqOTSim encDesc mEnc sub W₂ coins₂ received₂ I S
    (pptWordExt (hS.map ComputableInPolyTime.id'.encoding_comp)) n d k' qStep' output'
    (fun i : I => nextSt i.val) ansI items List.length_ofFn (fun t =>
      let it := items.get (t.cast List.length_ofFn.symm)
      eval_runSingleSubSimWord mEnc sub coins₂ received₂ hS n d
        (fun s : I => qStep' t s.val (nextSt s.val)) (fun s : I => ansI s t)
        it.1.1 it.1.2 it.2.1 it.2.2
        (fun _ => by
          simp only [it, hItem t, seqOTSimItem, qStep', nextSt, hq t.succ 0]
          rfl)
        (fun _ => by
          simp only [it, hItem t, seqOTSimItem, qStep', nextSt, hq t.succ 0]
          rfl)
        (fun _ => by
          simp only [it, hItem t, seqOTSimItem, qStep', nextSt, hq t.succ 1]
          rfl)
        (fun _ => by
          simp only [it, hItem t, seqOTSimItem, ansI]
          cases q1 t.succ <;> rfl)) G
  rw [ProbComp.eval_bind, Composition.eval_kernelProg,
    ← Composition.evalWith_bind_expandSimSteps_eq_kernelRun, evalWith_seqOTSteps,
    PMF.bind_bind, PMF.pure_bind, PMF.bind_map]
  have hans : (fun i : I => seqOTReceived k' i.val (ansI i)) = I.restrict fun i =>
      seqOTReceived k' i fun j => otOutputs (fun s => qStep j.succ s (st s)) i := funext fun i =>
    congrArg (seqOTReceived k' i.val) (funext fun t =>
      congrArg (fun q => otOutputs q i.val) (funext fun s => (hq t.succ s).symm))
  have hstep := congrArg (fun p => p.bind id) heval
  simp only [PMF.bind_map, hans] at hstep
  refine hstep.trans (congrArg (PMF.bind _) (funext fun res => ?_))
  dsimp only [Function.comp_apply]
  have houtAt : (fun i => (seqOTSteps k' qStep' output').outputAt i (nextSt i)
        (seqOTReceived k' i fun t => otOutputs (fun s => qStep' t s (nextSt s)) i)) =
      fun i => output i (st i) (Fin.cons (r.2 i) fun t =>
        otOutputs (Fin.cases (q0 t.succ) (fun _ => q1 t.succ)) i) := funext fun i => by
    rw [outputAt_seqOTSteps]
    dsimp only [output', nextSt]
    exact congrArg (output i (st i)) (congrArg (@Fin.cons k' (fun _ => OTOut (M n d) i) _)
      (funext fun t => congrArg (fun q => otOutputs q i) (funext fun s => hq t.succ s)))
  rw [houtAt, seqBatchOT_step_F_eq mEnc coins₂ received₂ st output D F hD
    (fun s => (r.1 s).coins) (fun s => (r.1 s).received) r.2 (fun i => (res i).1)
    (fun i => (res i).2)]
  dsimp only [G, rI, Finset.restrict_def, encOTOut]
  refine congrArg (F _ _) (congrArg (encOTOut mEnc n d (r.2 1) :: ·)
    (congrArg List.ofFn (funext fun t => ?_)))
  cases q1 t.succ <;> rfl

private theorem list_ofFn_congr_idx {α : Type} {m₁ m₂ k : ℕ} (h : m₁ = m₂)
    (idx₁ : Fin m₁ → Fin k) (idx₂ : Fin m₂ → Fin k)
    (hidx : ∀ i (hi : i < m₁), idx₁ ⟨i, hi⟩ = idx₂ ⟨i, h ▸ hi⟩) (g : Fin k → α) :
    List.ofFn (fun t => g (idx₁ t)) = List.ofFn (fun t => g (idx₂ t)) :=
  List.ext_getElem (by simp [h]) fun i hi _ => by
    simpa [List.getElem_ofFn] using congrArg g (hidx i (by simpa using hi))

private theorem eval_roundEnv_seqOTSteps_eq {I : Finset (Fin 2)}
    (hSubReal : SeqBatchOTSubRealPPT encDesc mEnc sub W₂ coins₂ received₂)
    (S : SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I)
    (hS : S.IsPPT (otSubEncoding (sub := sub) mEnc coins₂ received₂).toEncoding)
    (n : ℕ) (d : Desc) (j k : ℕ) (hj : j < k) {State Out : Fin 2 → Type}
    (q0 : Fin k → M n d × M n d) (q1 : Fin k → Bool) (st : (i : Fin 2) → State i)
    (qStep : Fin k → (s : Fin 2) → State s → OTIn (M n d) s)
    (hq : ∀ t s, qStep t s (st s) = Fin.cases (q0 t) (fun _ => q1 t) s)
    (output : (s : Fin 2) → State s → (Fin k → OTOut (M n d) s) → Out s)
    (D : SeqBatchOTStepDist (sc₂ n d) (Coins₂ n d) (M n d) k I Out)
    (F : (I → List (List Bool)) → (I → List (List Bool)) → List (List Bool) → PMF Bool)
    (hD : SeqBatchOTStepFEq mEnc coins₂ received₂ st output D F)
    (κ : (J : Finset (Fin 2)) → ((s : Fin 2) → OTIn (M n d) s) →
      PMF (((s : J) → PartyView (OTIn (M n d)) (Coins₂ n d) (sc₂ n d) s.val) ×
        ((s : Fin 2) → OTOut (M n d) s))) :
    (ProbComp.eval ((List.ofFn fun t : Fin j =>
        ((mEnc.enc (mEnc.rep n d (q0 ⟨t.val, by omega⟩).1),
          mEnc.enc (mEnc.rep n d (q0 ⟨t.val, by omega⟩).2)),
         q1 ⟨t.val, by omega⟩)).mapM fun item => runSingleSubRealWord encDesc Finset.univ
        (pptWordExt (IsPPTOn.map hSubReal ComputableInPolyTime.id'.encoding_comp))
        (n, d, item))).bind (fun prefRes =>
      (κ I (Fin.cases (q0 ⟨j, hj⟩) (fun _ => q1 ⟨j, hj⟩))).bind (fun r =>
        (ProbComp.eval ((List.ofFn fun t : Fin (k - (j + 1)) =>
            ((mEnc.enc (mEnc.rep n d (q0 ⟨j + 1 + t.val, by omega⟩).1),
              mEnc.enc (mEnc.rep n d (q0 ⟨j + 1 + t.val, by omega⟩).2)),
             q1 ⟨j + 1 + t.val, by omega⟩, cond (q1 ⟨j + 1 + t.val, by omega⟩)
               (mEnc.enc (mEnc.rep n d (q0 ⟨j + 1 + t.val, by omega⟩).2))
               (mEnc.enc (mEnc.rep n d (q0 ⟨j + 1 + t.val, by omega⟩).1)))).mapM
            fun item => runSingleSubSimWord encDesc I
              (pptWordExt (hS.map ComputableInPolyTime.id'.encoding_comp)) (n, d, item))).bind
          fun suffRes =>
            F (fun i => prefRes.map (fun p => p.coinsJ ⟨i.val, Finset.mem_univ _⟩) ++
                  coins₂.enc i.val (coins₂.rep n d i.val (r.1 i).coins) ::
                  suffRes.map (fun s => s.coinsJ i))
              (fun i => prefRes.map (fun p => p.recvJ ⟨i.val, Finset.mem_univ _⟩) ++
                  received₂.enc i.val (received₂.rep n d i.val (r.1 i).received) ::
                  suffRes.map (fun s => s.recvJ i))
              (prefRes.map (fun p => p.out1) ++ encOTOut mEnc n d (r.2 1) ::
                List.ofFn fun t : Fin (k - (j + 1)) => cond (q1 ⟨j + 1 + t.val, by omega⟩)
                  (mEnc.enc (mEnc.rep n d (q0 ⟨j + 1 + t.val, by omega⟩).2))
                  (mEnc.enc (mEnc.rep n d (q0 ⟨j + 1 + t.val, by omega⟩).1))))) =
    (Composition.roundEnv (otWorld (M n d)) (fun _ J => liftSingleOTSim mEnc sub W₂ S J n d)
        (fun _ J q => (sub n d).realJoint (W₂ n d) J q) I
        (seqOTSteps k qStep output) j st D).bind
      (Composition.roundGame fun _ J q => κ J q) := by
  induction j generalizing k State q0 q1 st qStep output D F with
  | zero =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [List.ofFn_zero, List.mapM_nil, ProbComp.eval_pure, PMF.pure_bind]
    simp only [List.map_nil, List.nil_append]
    let simItem (t : Fin k'.succ) := seqOTSimItem mEnc (q0 t) (q1 t)
    let hsuff {α : Type} (g : Fin k'.succ → α) := list_ofFn_congr_idx (by omega)
      (fun t : Fin (k'.succ - (0 + 1)) => (⟨0 + 1 + t.val, by omega⟩ : Fin k'.succ))
      (fun t : Fin k' => t.succ) (fun i _ => Fin.ext (by simp [Nat.add_comm])) g
    have hsuff1 := hsuff simItem
    have hsuff2 := hsuff fun t => (simItem t).2.2
    dsimp only [simItem, seqOTSimItem] at hsuff1 hsuff2
    rw [hsuff1, hsuff2, show (⟨0, hj⟩ : Fin k'.succ) = 0 from rfl]
    exact eval_roundEnv_seqOTSteps_zero mEnc sub W₂ coins₂ received₂ S hS n d k' q0 q1 st
      qStep hq output D F hD κ
  | succ j' ih =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have hj' : j' < k' := Nat.succ_lt_succ_iff.mp hj
    rw [List.ofFn_succ, List.mapM_cons]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      List.map_cons, List.cons_append, Fin.val_zero]
    let qFirst : (s : Fin 2) → OTIn (M n d) s :=
      Fin.cases (q0 ⟨0, Nat.zero_lt_succ k'⟩) (fun _ => q1 ⟨0, Nat.zero_lt_succ k'⟩)
    have hrun0 := eval_runSingleSubRealWord mEnc sub W₂ coins₂ received₂ hSubReal Finset.univ
      n d qFirst
    rw [show qFirst 0 = (q0 ⟨0, Nat.zero_lt_succ k'⟩) from rfl,
      show qFirst 1 = q1 ⟨0, Nat.zero_lt_succ k'⟩ from rfl] at hrun0
    rw [hrun0, PMF.bind_map]
    conv_rhs =>
      rw [seqOTSteps, Composition.roundEnv, PMF.bind_bind,
        show (fun s => qStep 0 s (st (Function.Embedding.refl (Fin 2) s))) = qFirst from
          funext fun s => hq 0 s,
        realJoint_univ_restrict_eq (sub n d) (W₂ n d)
          (Composition.subCoalition (Function.Embedding.refl (Fin 2)) I) qFirst, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun r₀ => ?_)
    let r₀U := fun s : Fin 2 => r₀.1 ⟨s, Finset.mem_univ s⟩
    let Deliv (s : Fin 2) :=
      (s' : Fin 2) → Function.Embedding.refl (Fin 2) s' = s → (otSpec (M n d)).Answer () s'
    let nextSt := fun i => (st i, Round.deliverOracle (spec := otSpec (M n d)) (op := ())
      (Function.Embedding.refl (Fin 2)) r₀.2 i)
    let qStep' := fun (t : Fin k') s (st' : State s × Deliv s) => qStep t.succ s st'.1
    let output' := fun s (st' : State s × Deliv s) (ans : Fin k' → OTOut (M n d) s) =>
      output s st'.1 (Fin.cons (st'.2 s rfl) ans)
    let F' (cs rs : I → List (List Bool)) (os : List (List Bool)) : PMF Bool := F
        (fun i => coins₂.enc i.val (coins₂.rep n d i.val (r₀U i.val).coins) :: cs i)
        (fun i => received₂.enc i.val (received₂.rep n d i.val (r₀U i.val).received) :: rs i)
        (encOTOut mEnc n d (r₀.2 1) :: os)
    have hih := ih k' hj' (fun t => q0 t.succ) (fun t => q1 t.succ) nextSt qStep'
      (fun t s => hq t.succ s) output'
      (fun res => D (fun i : I => ((Composition.pushTupleRestrict (Function.Embedding.refl (Fin 2))
          I (fun s => (r₀U s.val).coins) i, (res.1 i).1),
        Schedule.Received.append (Composition.pushScheduleReceivedRestrict
          (Function.Embedding.refl (Fin 2)) I (sc₂ n d) (fun s => (r₀U s.val).received) i)
          (res.1 i).2), res.2))
      F' (fun c r ans => seqBatchOT_step_F_eq mEnc coins₂ received₂ st output D F hD
        (fun s => (r₀U s.val).coins) (fun s => (r₀U s.val).received) r₀.2 c r ans)
    dsimp only [Function.comp_apply]
    let simItem (t : Fin k'.succ) := seqOTSimItem mEnc (q0 t) (q1 t)
    have hprefEq := list_ofFn_congr_idx rfl (fun t : Fin j' => (⟨t.val, by omega⟩ : Fin k').succ)
      (fun i : Fin j' => ⟨i.succ.val, by omega⟩) (fun _ _ => rfl)
      (fun t => ((mEnc.enc (mEnc.rep n d (q0 t).1), mEnc.enc (mEnc.rep n d (q0 t).2)), q1 t))
    let hsuff {α : Type} (g : Fin k'.succ → α) := list_ofFn_congr_idx (by omega)
      (fun t : Fin (k' - (j' + 1)) => (⟨j' + 1 + t.val, by omega⟩ : Fin k').succ)
      (fun t : Fin (k'.succ - (j' + 1 + 1)) => ⟨j' + 1 + 1 + t.val, by omega⟩)
      (fun i _ => Fin.ext (by
        simp only [Fin.val_succ]
        omega)) g
    have hsuff1 := hsuff simItem
    have hsuff2 := hsuff fun t => (simItem t).2.2
    dsimp only [simItem, seqOTSimItem] at hsuff1 hsuff2
    dsimp only [F', nextSt, simItem, seqOTSimItem] at hih ⊢
    rw [hprefEq, hsuff1, hsuff2,
      show (⟨j', hj'⟩ : Fin k').succ = ⟨j' + 1, hj⟩ from Fin.ext rfl] at hih
    exact hih

end SeqOTSteps

private theorem eval_seqBatchOTSubEnv_choose_bind_eq (k : ℕ → ℕ)
    (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) (I : Finset (Fin 2))
    (S : SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I)
    (hS : S.IsPPT (otSubEncoding (sub := sub) mEnc coins₂ received₂).toEncoding)
    (hSubReal : SeqBatchOTSubRealPPT encDesc mEnc sub W₂ coins₂ received₂)
    (Z : Environment (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) I)
    (hZ : Environment.IsPPT (batchSubEncoding k mEnc coins₂ received₂).toEncoding Z)
    (n : ℕ) (d : Desc) (ch : InputChoice (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) n d)
    (κ : (J : Finset (Fin 2)) → ((s : Fin 2) → OTIn (M n d) s) →
      PMF (((s : J) → PartyView (OTIn (M n d)) (Coins₂ n d) (sc₂ n d) s.val) ×
        ((s : Fin 2) → OTOut (M n d) s))) :
    ((ProbComp.eval (sampleDyadicIndex (k n))).bind fun idx =>
      if hidx : idx < k n then
        (κ I (Fin.cases (ch.inputs 0 ⟨idx, hidx⟩ false, ch.inputs 0 ⟨idx, hidx⟩ true)
            fun _ => ch.inputs 1 ⟨idx, hidx⟩)).bind fun r =>
          ProbComp.eval ((seqBatchOTSubEnv k mEnc sub W₂ coins₂ received₂ I (some S)
              hSubReal Z hZ).guess n d (encSeqBatchOTSubSaved ⟨true, idx,
              ((batchQueryEncoding k mEnc).enc 0)
                ((batchQueryEncoding k mEnc).rep n d 0 (ch.inputs 0)),
              ((batchQueryEncoding k mEnc).enc 1)
                ((batchQueryEncoding k mEnc).rep n d 1 (ch.inputs 1)),
              ch.state⟩) r)
      else
        (κ I (defaultOTIn mEnc n d)).bind fun r =>
          ProbComp.eval ((seqBatchOTSubEnv k mEnc sub W₂ coins₂ received₂ I (some S)
              hSubReal Z hZ).guess n d (encSeqBatchOTSubSaved ⟨false, idx, [], [], []⟩) r)) =
    (PMF.uniformOfFintype (Fin (dyadicSize (k n)))).bind fun idx =>
      if idx.val < k n then
        (composeRoundEnv (seqBatchOT (k n) (M n d)) (otWorld (M n d)) (W₂ n d)
            (fun _ => sub n d) (fun _ J => liftSingleOTSim mEnc sub W₂ S J n d)
            I ch.inputs (Z.guess n d ch.state) idx.val).bind
          (Composition.roundGame fun _ J q => κ J q)
      else PMF.pure false := by
  rw [eval_sampleDyadicIndex, PMF.bind_map]
  refine congrArg (PMF.uniformOfFintype (Fin (dyadicSize (k n)))).bind (funext fun idx => ?_)
  dsimp only [Function.comp_apply]
  by_cases hidx : idx.val < k n
  · simp only [hidx, ↓reduceDIte, ↓reduceIte, seqBatchOTSubEnv, seqBatchOTSubGuess]
    rw [decSeqBatchOTSubSaved.decode_enc]
    simp only [↓reduceIte, ProbComp.eval_bind, optSingleSimExt_some mEnc coins₂ received₂ S hS]
    rw [seqBatchOTSubPrefItems_eq mEnc n d ch hidx, seqBatchOTSubSuffItems_eq mEnc n d ch hidx]
    let q0 := fun t : Fin (k n) => (ch.inputs 0 t false, ch.inputs 0 t true)
    let q1 := fun t : Fin (k n) => ch.inputs 1 t
    let q0W := ((batchQueryEncoding k mEnc).enc 0)
      ((batchQueryEncoding k mEnc).rep n d 0 (ch.inputs 0))
    let q1W := ((batchQueryEncoding k mEnc).enc 1)
      ((batchQueryEncoding k mEnc).rep n d 1 (ch.inputs 1))
    let F (cs rs : I → List (List Bool)) (os : List (List Bool)) : PMF Bool :=
        let viewW : I → List Bool := fun i => encSubViewWords
          { input := if i.val = 0 then q0W else q1W,
            coins := encList encBits (cs i), received := encList encBits (rs i) }
        ProbComp.eval (pptBoolExt hZ.guess ((encProd encUnary (encProd encBits (encProd encBits
          (encProd encBits encBits)))) (n, encDesc d, ch.state, (encPi encBits) viewW,
            (encPi encBits) ((Fin.cases (encUnit ()) fun _ => encList encBits os) :
              Fin 2 → List Bool))))
    have hsplit := eval_roundEnv_seqOTSteps_eq mEnc sub W₂ coins₂ received₂ hSubReal S hS n d
      idx.val (k n) hidx
      (Out := fun s => (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub).Out n d s)
      q0 q1 (fun i => (ch.inputs i, ())) (fun j s st => batchOTQueryAt j s st.1)
      (fun t s => by fin_cases s <;> rfl) (fun s _ ans => batchOTAnswerOfRounds s ans)
      (fun res => Z.guess n d ch.state
        (fun i : I => ⟨ch.inputs i.val, ((), (res.1 i).1), (res.1 i).2⟩, res.2))
      F (fun c r ans => by
        refine (eval_pptBoolExt hZ.guess ⟨n, d, ch.state,
            fun i => ⟨ch.inputs i.val, ((), c i), r i⟩,
            fun i => batchOTAnswerOfRounds i (ans i)⟩).symm.trans
          (congrArg (fun w => ProbComp.eval (pptBoolExt hZ.guess w)) ?_)
        rw [encGuessInput_apply]
        simp only [Turing.MultiTapeTM.encProd_apply, Turing.MultiTapeTM.encBits_apply]
        refine congrArg₂ (fun u v => delimit (encUnary n) ++
            (delimit (encDesc d) ++ (delimit ch.state ++ (delimit u ++ v)))) ?_ ?_
        · rw [encCoalition_eq_encPi]
          refine congrArg (encPi encBits) (funext fun i => congrArg encSubViewWords ?_)
          rw [SubViewWords.mk.injEq]
          refine ⟨?_, Turing.MultiTapeTM.encList_eq_encList_bits_map (coins₂.enc i.val) _,
            Turing.MultiTapeTM.encList_eq_encList_bits_map (received₂.enc i.val) _⟩
          rcases i with ⟨i, _⟩
          fin_cases i <;> rfl
        · rw [Detail.encAll_eq_encPi]
          refine congrArg (encPi encBits) (funext fun s => ?_)
          fin_cases s
          · rfl
          · change encList mEnc.enc (List.ofFn fun t : Fin (k n) =>
                mEnc.rep n d (batchOTAnswerOfRounds 1 (ans 1) t)) =
              encList encBits (List.ofFn fun t : Fin (k n) => encOTOut mEnc n d (ans 1 t))
            rw [Turing.MultiTapeTM.encList_eq_encList_bits_map mEnc.enc, List.map_ofFn]
            rfl)
      κ
    rw [composeRoundEnv, seqBatchOT, ProbComp.eval_pi_pure, PMF.pure_bind]
    refine Eq.trans ?_ hsplit
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun prefRes => congrArg (PMF.bind _) (funext fun r =>
      congrArg (PMF.bind _) (funext fun suffRes => ?_)))
    dsimp only [F, seqBatchOTSubGuessArg]
    rw [decSeqBatchOTSubSaved.decode_enc, seqBatchOTSubSuffPairs_eq mEnc n d ch hidx, List.map_ofFn]
    rfl
  · simp only [hidx, ↓reduceDIte, ↓reduceIte, seqBatchOTSubEnv, seqBatchOTSubGuess]
    rw [decSeqBatchOTSubSaved.decode_enc]
    simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.bind_const]

end PrivateSeqLemmas

/-- Distributional equivalence between running `seqBatchOTSubEnv` against a single-OT kernel `κ`
and running a uniformly selected hybrid step of `seqBatchOT`. -/
theorem eval_seqBatchOTSubEnv_eq {Desc : Type} {encDesc : Desc ↪ List Bool}
    (k : ℕ → ℕ) {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {spec₂ : ℕ → Desc → MultiOracleSpec} {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : ℕ → Desc → Fin 2 → Type}
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) (I : Finset (Fin 2))
    (S : SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I)
    (hS : S.IsPPT (otSubEncoding (sub := sub) mEnc coins₂ received₂).toEncoding)
    (hSubReal : SeqBatchOTSubRealPPT encDesc mEnc sub W₂ coins₂ received₂)
    (Z : Environment (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) I)
    (hZ : Environment.IsPPT (batchSubEncoding k mEnc coins₂ received₂).toEncoding Z)
    (setup : ℕ → PMF Desc) (n : ℕ)
    (κ : (d : Desc) → (J : Finset (Fin 2)) → ((s : Fin 2) → OTIn (M n d) s) →
      PMF (((s : J) → PartyView (OTIn (M n d)) (Coins₂ n d) (sc₂ n d) s.val) ×
        ((s : Fin 2) → OTOut (M n d) s))) :
    ((setup n).bind fun d =>
        (ProbComp.eval ((seqBatchOTSubEnv k mEnc sub W₂ coins₂ received₂ I (some S)
            hSubReal Z hZ).choose n d)).bind fun ch =>
          (κ d I ch.inputs).bind fun r =>
            ProbComp.eval ((seqBatchOTSubEnv k mEnc sub W₂ coins₂ received₂ I (some S)
                hSubReal Z hZ).guess n d ch.state r)) =
      (PMF.uniformOfFintype (Fin (dyadicSize (k n)))).bind fun idx =>
        if idx.val < k n then
          (setup n).bind fun d => (ProbComp.eval (Z.choose n d)).bind fun ch =>
            (composeRoundEnv (seqBatchOT (k n) (M n d)) (otWorld (M n d)) (W₂ n d)
                (fun _ => sub n d) (fun _ J => liftSingleOTSim mEnc sub W₂ S J n d)
                I ch.inputs (Z.guess n d ch.state) idx.val).bind
              (Composition.roundGame fun _ J q => κ d J q)
        else PMF.pure false := by
  calc
    _ = (setup n).bind fun d => (ProbComp.eval (Z.choose n d)).bind fun ch =>
        (PMF.uniformOfFintype (Fin (dyadicSize (k n)))).bind fun idx =>
          if idx.val < k n then
            (composeRoundEnv (seqBatchOT (k n) (M n d)) (otWorld (M n d)) (W₂ n d)
                (fun _ => sub n d) (fun _ J => liftSingleOTSim mEnc sub W₂ S J n d)
                I ch.inputs (Z.guess n d ch.state) idx.val).bind
              (Composition.roundGame fun _ J q => κ d J q)
          else PMF.pure false := by
      refine congrArg (setup n).bind (funext fun d => ?_)
      dsimp only [seqBatchOTSubEnv, seqBatchOTSubChoose]
      simp only [ProbComp.eval_bind, PMF.bind_bind]
      refine congrArg (ProbComp.eval (Z.choose n d)).bind (funext fun ch => ?_)
      rw [← eval_seqBatchOTSubEnv_choose_bind_eq k mEnc sub W₂ coins₂ received₂ I S hS hSubReal
        Z hZ n d ch (κ d)]
      refine congrArg (ProbComp.eval (sampleDyadicIndex (k n))).bind (funext fun idx => ?_)
      by_cases hidx : idx < k n <;>
        simp only [hidx, ↓reduceDIte, ProbComp.eval_pure, PMF.pure_bind] <;> rfl
    _ = _ := by
      rw [congrArg (setup n).bind (funext fun d => PMF.bind_comm _ _ _), PMF.bind_comm]
      refine congrArg (PMF.uniformOfFintype (Fin (dyadicSize (k n)))).bind (funext fun idx => ?_)
      by_cases hidx : idx.val < k n <;> simp only [hidx, ↓reduceIte, PMF.bind_const]

private theorem eval_idealJoint_seqBatchOTSim_composeDistinguisher {k : ℕ} {M : Type}
    {spec₂ : MultiOracleSpec} {sc₂ : Schedule 2 spec₂} {Coins₂ : Fin 2 → Type}
    (S₂ : (J : Finset (Fin 2)) → CoalitionSimulator sc₂ (OTIn M) Coins₂ (OTOut M) J)
    (I : Finset (Fin 2)) (x : (i : Fin 2) → (batchOTSpec k M).Query () i)
    (D : ((i : I) → PartyView ((batchOTSpec k M).Query ())
        (Schedule.ComposedCoins (fun _ => Coins₂) (fun _ => Unit) (seqBatchOTSchedule k M))
        (Schedule.compose (fun _ => sc₂) (seqBatchOTSchedule k M)) i) ×
      ((i : Fin 2) → (batchOTSpec k M).Answer () i) → ProbComp Bool) :
    (ProbComp.eval (idealJoint (batchOTFunctionality k M) I
        (composeSim (seqBatchOT k M) (seqBatchOTSim k M I) (fun _ => S₂)) x)).bind
        (fun r => ProbComp.eval (D r)) =
      (ProbComp.eval (idealJoint (batchOTFunctionality k M) I (seqBatchOTSim k M I) x)).bind
        (fun r => ProbComp.eval (composeDistinguisher (seqBatchOT k M) (fun _ => S₂) I x D r)) := by
  simp only [composeDistinguisher, composeSim, idealJoint,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  rfl

/-- Concrete distinguishing advantage bound for sequential batched OT: the advantage of a strict-PPT
environment `Z` against `seqBatchOTComposedFamily` is at most `dyadicSize (k n)` times the
advantage of `seqBatchOTSubEnv` against the single-OT protocol family `sub`. -/
theorem advantage_seqBatchOT_le_mul {Desc : Type} {encDesc : Desc ↪ List Bool}
    (k : ℕ → ℕ) {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {spec₂ : ℕ → Desc → MultiOracleSpec} {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : ℕ → Desc → Fin 2 → Type}
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) (setup : ℕ → PMF Desc)
    (I : Finset (Fin 2)) (S : SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) I)
    (hS : S.IsPPT (otSubEncoding (sub := sub) mEnc coins₂ received₂).toEncoding)
    (hSubReal : SeqBatchOTSubRealPPT encDesc mEnc sub W₂ coins₂ received₂)
    (Z : Environment (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) I)
    (hZ : Environment.IsPPT (batchSubEncoding k mEnc coins₂ received₂).toEncoding Z) (n : ℕ) :
    Game.advantage ((seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub).realGame W₂ setup I Z n)
        ((seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub).idealGame
          (fun n d => batchOTFunctionality (k n) (M n d)) setup I
          (seqBatchOTComposedSimFamily k mEnc sub W₂ S) Z n) ≤
      (dyadicSize (k n) : NNReal) * Game.advantage
        ((seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub).realGame W₂ setup I
          (seqBatchOTSubEnv k mEnc sub W₂ coins₂ received₂ I (some S) hSubReal Z hZ) n)
        ((seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub).idealGame
          (fun n d => otFunctionality (M n d)) setup I S
          (seqBatchOTSubEnv k mEnc sub W₂ coins₂ received₂ I (some S) hSubReal Z hZ) n) := by
  let games (j : ℕ) : Game := (setup n).bind fun d => (ProbComp.eval (Z.choose n d)).bind fun ch =>
    (composeRoundEnv (seqBatchOT (k n) (M n d)) (otWorld (M n d)) (W₂ n d)
        (fun _ => sub n d) (fun _ J => liftSingleOTSim mEnc sub W₂ S J n d)
        I ch.inputs (Z.guess n d ch.state) j).bind
      (Composition.roundGame fun _ J q => ProbComp.eval
        (idealJoint (otWorld (M n d) ()) J (liftSingleOTSim mEnc sub W₂ S J n d) q))
  have h0 : games 0 = (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub).idealGame
      (fun n d => batchOTFunctionality (k n) (M n d)) setup I
      (seqBatchOTComposedSimFamily k mEnc sub W₂ S) Z n := by
    dsimp only [games, ProtocolFamily.idealGame, seqBatchOTComposedSimFamily]
    refine congrArg (setup n).bind (funext fun d => congrArg _ (funext fun ch => ?_))
    rw [composeRoundEnv_zero_bind_roundGame,
      ← (perfectSemiHonestPrivate_seqBatchOT (k n) (M n d)) I ch.inputs]
    exact (eval_idealJoint_seqBatchOTSim_composeDistinguisher _ I ch.inputs _).symm
  have hkGame : games (k n) =
      (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub).realGame W₂ setup I Z n := by
    dsimp only [games, ProtocolFamily.realGame, seqBatchOTComposedFamily]
    exact congrArg (setup n).bind (funext fun d => congrArg _ (funext fun ch =>
      composeRoundEnv_bind_roundGame_of_oracleRounds_le _ _ _ _ _ _ _ _ _
        (oracleRounds_seqBatchOTSchedule (k n) (M n d)).le))
  have havg := Game.advantage_hybrid_average games (k n) (dyadicSize (k n)) (lt_dyadicSize (k n)).le
  rw [h0, hkGame] at havg
  have hL : ((PMF.uniformOfFintype (Fin (dyadicSize (k n)))).bind fun idx =>
        if idx.val < k n then games idx.val else PMF.pure false) =
      (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub).idealGame
        (fun n d => otFunctionality (M n d)) setup I S
        (seqBatchOTSubEnv k mEnc sub W₂ coins₂ received₂ I (some S) hSubReal Z hZ) n := by
    rw [← eval_seqBatchOTSubEnv_eq k mEnc sub W₂ coins₂ received₂ I S hS hSubReal Z hZ setup n
      (fun d J q => ProbComp.eval (idealJoint (otWorld (M n d) ()) J
        (liftSingleOTSim mEnc sub W₂ S J n d) q))]
    refine congrArg (setup n).bind (funext fun d => congrArg _ (funext fun ch => ?_))
    rw [show ProbComp.eval (idealJoint (otWorld (M n d) ()) I
        (liftSingleOTSim mEnc sub W₂ S I n d) ch.inputs) =
      ProbComp.eval (idealJoint (otFunctionality (M n d)) I (S n d) ch.inputs) from by
      simp only [idealJoint, otWorld, ProbComp.eval_bind, ProbComp.eval_pure]
      exact congrArg (PMF.bind _) (funext fun _ =>
        eval_liftSingleOTSim_refl mEnc sub W₂ S n d rfl _ _ _)]
    rfl
  have hR : ((PMF.uniformOfFintype (Fin (dyadicSize (k n)))).bind fun idx =>
        if idx.val < k n then games (idx.val + 1) else PMF.pure false) =
      (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub).realGame W₂ setup I
        (seqBatchOTSubEnv k mEnc sub W₂ coins₂ received₂ I (some S) hSubReal Z hZ) n := by
    refine Eq.trans ?_ (eval_seqBatchOTSubEnv_eq k mEnc sub W₂ coins₂ received₂ I S hS hSubReal
      Z hZ setup n (fun d J q => (sub n d).realJoint (W₂ n d) J q)).symm
    refine congrArg (PMF.uniformOfFintype (Fin (dyadicSize (k n)))).bind (funext fun idx => ?_)
    split_ifs with hlt
    · exact congrArg (setup n).bind (funext fun d => congrArg _ (funext fun ch =>
        composeRoundEnv_succ_bind_roundGame _ _ _ _ _ _ _ _ idx.val))
    · rfl
  rw [hL, hR, Game.advantage_comm] at havg
  rw [havg, Game.advantage_comm]

/-- Sequential composition of semi-honest single-OT protocols realizes `batchOTFunctionality`:
if `sub` is semi-honest secure in `W₂` realizing `otFunctionality` for `otSubEncoding`, and the
polynomial batch size `k` and joint real execution `sub` are efficiently computable, then
`seqBatchOTComposedFamily` is semi-honest secure in `W₂` realizing `batchOTFunctionality` for
`batchSubEncoding`. -/
theorem ProtocolFamily.SemiHonestSecure.seqBatchOT {Desc : Type} {encDesc : Desc ↪ List Bool}
    (k : ℕ → ℕ) (hk : ComputableInPolyTime k encUnary encUnary)
    {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {spec₂ : ℕ → Desc → MultiOracleSpec} {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : ℕ → Desc → Fin 2 → Type}
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) (setup : ℕ → PMF Desc)
    (I : Finset (Fin 2)) (hSubReal : SeqBatchOTSubRealPPT encDesc mEnc sub W₂ coins₂ received₂)
    (hSubSec : (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub).SemiHonestSecure W₂
      (fun n d => otFunctionality (M n d)) setup I
      (otSubEncoding (sub := sub) mEnc coins₂ received₂).toEncoding) :
    (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub).SemiHonestSecure W₂
      (fun n d => batchOTFunctionality (k n) (M n d)) setup I
      (batchSubEncoding (sub := sub) k mEnc coins₂ received₂).toEncoding := by
  obtain ⟨S, hS, hInd⟩ := hSubSec
  refine ⟨seqBatchOTComposedSimFamily k mEnc sub W₂ S,
    isPPT_seqBatchOTComposedSimFamily k mEnc sub W₂ coins₂ received₂ hS, fun Z hZ => ?_⟩
  have hSubNeg := hInd _ (isPPT_seqBatchOTSubEnv k hk mEnc sub W₂ coins₂ received₂ I (some S)
    hSubReal Z hZ)
  obtain ⟨c, d, hle⟩ := hk.polyBounded_length.exists_le
  exact negligible_of_le (hSubNeg.polynomiallyBounded_mul (dyadicSize_polynomiallyBounded.comp
    (polynomiallyBounded_iff_le.mpr ⟨c, d, fun n => by
      simpa [encUnary_apply, List.length_replicate] using hle n⟩))) fun n =>
    advantage_seqBatchOT_le_mul k mEnc sub W₂ coins₂ received₂ setup I S hS hSubReal Z hZ n

end SeqBatchOTSubEnv

section SeqBatchOTComposition

section SeqBatchOTHelpers

variable {Desc : Type} {encDesc : Desc ↪ List Bool} {M : ℕ → Desc → Type}
  {spec₂ : ℕ → Desc → MultiOracleSpec} {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
  {Coins₂ : ℕ → Desc → Fin 2 → Type}

private theorem eval_expandSimSteps_seqOTSteps {M₀ : Type} {sp : MultiOracleSpec}
    {sc₀ : Schedule 2 sp} {C₀ : Fin 2 → Type} {Out State : Fin 2 → Type}
    (S_a S_b : Unit → (K : Finset (Fin 2)) →
      CoalitionSimulator sc₀ (OTIn M₀) C₀ (OTOut M₀) K) (J : Finset (Fin 2))
    (hSim : ∀ q o, ProbComp.eval (S_a () J q o) = ProbComp.eval (S_b () J q o)) (k : ℕ)
    (qStep : Fin k → (s : Fin 2) → State s → OTIn M₀ s)
    (output : (s : Fin 2) → State s → (Fin k → OTOut M₀ s) → Out s)
    (stJ : (i : J) → State i.val) (recv₁ : (i : J) → (seqBatchOTSchedule k M₀).Received i.val) :
    ProbComp.eval (Composition.expandSimSteps S_a J (seqOTSteps k qStep output) stJ recv₁) =
      ProbComp.eval (Composition.expandSimSteps S_b J (seqOTSteps k qStep output) stJ recv₁) := by
  induction k generalizing State with
  | zero => rfl
  | succ k' ih =>
    dsimp only [seqOTSteps, Composition.expandSimSteps]
    simp only [ProbComp.eval_bind]
    have hK (K : Finset (Fin 2)) (hK : K = J) q o :
        ProbComp.eval (S_a () K q o) = ProbComp.eval (S_b () K q o) := by
      subst hK
      exact hSim q o
    rw [hK _ (Composition.subCoalition_refl J) _ _]
    exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind · _) (ih _ _ _ _))

section SeqBatchOTLiftHelpers

variable (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
  (sub : (n : ℕ) → (d : Desc) →
    Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
  (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))

private theorem eval_liftSingleOTSim_pmf {J : Finset (Fin 2)}
    (S₂ : SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) J)
    (n : ℕ) (d : Desc) (q : (i : J) → OTIn (M n d) i.val) (o : (i : J) → OTOut (M n d) i.val) :
    ProbComp.eval (liftSingleOTSim mEnc sub W₂ S₂ J n d q o) = ProbComp.eval (S₂ n d q o) := by
  rw [← PMF.bind_pure (ProbComp.eval (liftSingleOTSim mEnc sub W₂ S₂ J n d q o)),
    ← PMF.bind_pure (ProbComp.eval (S₂ n d q o))]
  exact eval_liftSingleOTSim_refl mEnc sub W₂ S₂ n d rfl q o PMF.pure

private theorem eval_composeSim_seqBatchOTComposedSimFamily_eq (k : ℕ → ℕ)
    (S₂ : (J : Finset (Fin 2)) → SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) J)
    (J : Finset (Fin 2)) (n : ℕ) (d : Desc)
    (x : (i : J) → (batchOTSpec (k n) (M n d)).Query () i.val)
    (y : (i : J) → (batchOTSpec (k n) (M n d)).Answer () i.val) :
    ProbComp.eval ((seqBatchOTComposedSimFamily k mEnc sub W₂ (S₂ J) n d) x y) =
      ProbComp.eval (composeSim (seqBatchOT (k n) (M n d)) (seqBatchOTSim (k n) (M n d) J)
        (fun _ K => S₂ K n d) x y) := by
  dsimp only [seqBatchOTComposedSimFamily, composeSim, seqBatchOT]
  simp only [ProbComp.eval_bind]
  exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind · _)
    (eval_expandSimSteps_seqOTSteps (fun _ K => liftSingleOTSim mEnc sub W₂ (S₂ J) K n d)
      (fun _ K => S₂ K n d) J (eval_liftSingleOTSim_pmf mEnc sub W₂ (S₂ J) n d) (k n) _ _ _ _))

private theorem eval_roundEnv_seqOTSteps_lift_eq
    (S₂ : (J : Finset (Fin 2)) → SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) J)
    (J : Finset (Fin 2)) (n d : _)
    (κ : (J : Finset (Fin 2)) → ((s : Fin 2) → OTIn (M n d) s) →
      PMF (((s : J) → PartyView (OTIn (M n d)) (Coins₂ n d) (sc₂ n d) s.val) ×
        ((s : Fin 2) → OTOut (M n d) s)))
    (k j : ℕ) {State Out : Fin 2 → Type}
    (qStep : Fin k → (s : Fin 2) → State s → OTIn (M n d) s)
    (output : (s : Fin 2) → State s → (Fin k → OTOut (M n d) s) → Out s)
    (st : (i : Fin 2) → State i)
    (D : ((i : J) → Schedule.SubCoins (fun _ => Coins₂ n d) (seqBatchOTSchedule k (M n d)) i.val ×
        (Schedule.compose (fun _ => sc₂ n d) (seqBatchOTSchedule k (M n d))).Received i.val) ×
      ((i : Fin 2) → Out i) → ProbComp Bool) :
    (Composition.roundEnv (otWorld (M n d)) (fun _ K => liftSingleOTSim mEnc sub W₂ (S₂ J) K n d)
        (fun _ K q => (sub n d).realJoint (W₂ n d) K q) J (seqOTSteps k qStep output) j st D).bind
      (Composition.roundGame fun _ K q => κ K q) =
    (Composition.roundEnv (otWorld (M n d)) (fun _ K => S₂ K n d)
        (fun _ K q => (sub n d).realJoint (W₂ n d) K q) J (seqOTSteps k qStep output) j st D).bind
      (Composition.roundGame fun _ K q => κ K q) := by
  induction k generalizing j State with
  | zero => rfl
  | succ k' ih =>
    cases j with
    | zero =>
      simp only [seqOTSteps, Composition.roundEnv, Composition.roundGame, Sum.elim_inr,
        PMF.pure_bind]
      refine congrArg (PMF.bind _) (funext fun _ => ?_)
      simp only [Composition.roundDistinguisher, ProbComp.eval_bind, Composition.eval_kernelProg,
        ← Composition.evalWith_bind_expandSimSteps_eq_kernelRun, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun _ =>
        congrArg (fun p => (PMF.map _ p).bind _) (eval_expandSimSteps_seqOTSteps
          (fun _ K => liftSingleOTSim mEnc sub W₂ (S₂ J) K n d) (fun _ K => S₂ K n d) J
          (eval_liftSingleOTSim_pmf mEnc sub W₂ (S₂ J) n d) k' _ _ _ _))
    | succ j' =>
      simp only [seqOTSteps, Composition.roundEnv, Composition.roundGame, PMF.bind_bind]
      exact congrArg (PMF.bind _) (funext fun _ => ih _ _ _ _ _)

end SeqBatchOTLiftHelpers

private theorem roundEnv_sim_congr {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type} (W₁ : MultiOracleWorld spec₁)
    (S_a S_b : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J)
    (ν κ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      ((s : Fin (spec₁.arity op)) → spec₁.Query op s) →
      PMF (((s : J) → PartyView (spec₁.Query op) (Coins₂ op) (sc₂ op) s.val) ×
        ((s : Fin (spec₁.arity op)) → spec₁.Answer op s)))
    (hSim : ∀ op J q o, ProbComp.eval (S_a op J q o) = ProbComp.eval (S_b op J q o))
    (I : Finset (Fin m)) {State Out : Fin m → Type} {sc₁ : Schedule m spec₁}
    (steps : Steps State Out sc₁) (j : ℕ) (st : (i : Fin m) → State i)
    (D : ((i : I) → Schedule.SubCoins Coins₂ sc₁ i.val ×
        (Schedule.compose sc₂ sc₁).Received i.val) × ((i : Fin m) → Out i) → ProbComp Bool) :
    (Composition.roundEnv W₁ S_a ν I steps j st D).bind (Composition.roundGame κ) =
      (Composition.roundEnv W₁ S_b ν I steps j st D).bind (Composition.roundGame κ) := by
  have hk {S₁ O₁ : Fin m → Type} {sc : Schedule m spec₁} (nx : Steps S₁ O₁ sc)
      (s₀ : (i : Fin m) → S₁ i) :
      Composition.kernelRun (fun op J q => ProbComp.eval (idealJoint (W₁ op) J (S_a op J) q))
          I nx s₀ =
        Composition.kernelRun (fun op J q => ProbComp.eval (idealJoint (W₁ op) J (S_b op J) q))
          I nx s₀ := by
    induction nx with
    | done => rfl
    | message _ _ ih => exact congrArg (PMF.map _) (ih _)
    | @oracle _ _ op _ _ _ _ ih =>
      dsimp only [Composition.kernelRun]
      refine congrArg₂ PMF.bind ?_ (funext fun _ => congrArg (PMF.map _) (ih _))
      simp only [idealJoint, ProbComp.eval_bind, ProbComp.eval_pure]
      exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind · _) (hSim op _ _ _))
  induction steps generalizing j with
  | done => rfl
  | message _ _ ih => exact ih j _ _
  | oracle _ next ih =>
    cases j with
    | zero =>
      simp only [Composition.roundEnv, Composition.roundGame, Sum.elim_inr, PMF.pure_bind]
      refine congrArg (PMF.bind _) (funext fun _ => ?_)
      simp only [Composition.roundDistinguisher, ProbComp.eval_bind, Composition.eval_kernelProg]
      rw [hk next _]
    | succ j' =>
      simp only [Composition.roundEnv, Composition.roundGame, PMF.bind_bind]
      exact congrArg (PMF.bind _) (funext fun _ => ih j' _ _)

private theorem roundEnv_bind_roundGame_eq_hybrid_eval {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type} (W₁ : MultiOracleWorld spec₁)
    (S₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J)
    (ν κ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      ((s : Fin (spec₁.arity op)) → spec₁.Query op s) →
      PMF (((s : J) → PartyView (spec₁.Query op) (Coins₂ op) (sc₂ op) s.val) ×
        ((s : Fin (spec₁.arity op)) → spec₁.Answer op s)))
    (I : Finset (Fin m)) {State Out : Fin m → Type} {sc₁ : Schedule m spec₁}
    (steps : Steps State Out sc₁) (j : ℕ) (st : (i : Fin m) → State i) :
    ∃ μ : PMF (((i : I) → Schedule.SubCoins Coins₂ sc₁ i.val ×
        (Schedule.compose sc₂ sc₁).Received i.val) × ((i : Fin m) → Out i)),
      ∀ D, (Composition.roundEnv W₁ S₂ ν I steps j st D).bind (Composition.roundGame κ) =
        μ.bind fun res => ProbComp.eval (D res) := by
  induction steps generalizing j with
  | done output =>
    refine ⟨PMF.pure (fun _ => ((), ()), fun i => output i (st i)), fun D => ?_⟩
    rw [Composition.roundEnv, PMF.bind_map, PMF.pure_bind,
      show (Composition.roundGame κ ∘ Sum.inl) = PMF.pure from rfl, PMF.bind_pure]
  | @message _ _ s₀ r₀ _ _ send _ ih =>
    obtain ⟨μ', hμ'⟩ := ih j fun i => (st i, Round.deliverMessage (send (st s₀)) i)
    refine ⟨μ'.map fun res => (fun i : I => ((res.1 i).1,
        (Round.deliverMessage (spec := spec₂) (sender := s₀) (receiver := r₀)
          (send (st s₀)) i.val, (res.1 i).2)), res.2), fun D => ?_⟩
    rw [PMF.bind_map]
    exact hμ' _
  | @oracle _ _ op parties _ query next ih =>
    cases j with
    | zero =>
      refine ⟨(κ op (Composition.subCoalition parties I) fun s => query s (st (parties s))).bind
        fun r => (Composition.kernelRun
          (fun op J q => ProbComp.eval (idealJoint (W₁ op) J (S₂ op J) q))
          I next fun i => (st i, Round.deliverOracle parties r.2 i)).map fun res =>
          (fun i : I => ((Composition.pushTupleRestrict parties I (fun s => (r.1 s).coins) i,
              (res.1 i).1), Schedule.Received.append (Composition.pushScheduleReceivedRestrict
              parties I (sc₂ op) (fun s => (r.1 s).received) i) (res.1 i).2), res.2),
        fun D => ?_⟩
      simp only [Composition.roundEnv, Composition.roundGame, Sum.elim_inr,
        PMF.pure_bind, PMF.bind_bind, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun _ => ?_)
      simp only [Composition.roundDistinguisher, ProbComp.eval_bind, Composition.eval_kernelProg]
      rfl
    | succ j' =>
      refine ⟨(ν op (Composition.subCoalition parties I) fun s => query s (st (parties s))).bind
        fun r => (Classical.choose (ih j' fun i =>
          (st i, Round.deliverOracle parties r.2 i))).map fun res =>
          (fun i : I => ((Composition.pushTupleRestrict parties I (fun s => (r.1 s).coins) i,
              (res.1 i).1), Schedule.Received.append (Composition.pushScheduleReceivedRestrict
              parties I (sc₂ op) (fun s => (r.1 s).received) i) (res.1 i).2), res.2),
        fun D => ?_⟩
      simp only [Composition.roundEnv, Composition.roundGame, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun r => ?_)
      rw [PMF.bind_map]
      exact Classical.choose_spec (ih j' fun i => (st i, Round.deliverOracle parties r.2 i)) _

private theorem prop_cast_simFamily {P : ProtocolFamily 2}
    (Q : ∀ J : Finset (Fin 2), SimulatorFamily P J → Prop)
    {J₁ J₂ : Finset (Fin 2)} (hJ : J₁ = J₂) (S : SimulatorFamily P J₁) (hQ : Q J₁ S) :
    Q J₂ (hJ ▸ S) := by
  cases hJ
  exact hQ

end SeqBatchOTHelpers

/-- Two-level sequential batched-OT composition system: an outer `m`-party protocol whose
oracles all invoke `batchOTSpec (k n) (M n d)`, realized by sequentially composing a single-OT
`2`-party protocol family `sub`. -/
structure SeqBatchOTSystem (m : ℕ) : Type 1 where
  /-- Parameter descriptions, batch sizes, and single-OT message space. -/
  Desc : Type
  /-- Batch size schedule. -/ k : ℕ → ℕ
  /-- Single-OT message space family. -/ M : ℕ → Desc → Type
  /-- Outer oracle schedule family calling `batchOTSpec`. -/
  sc₁ : ScheduleFamily m Desc Unit (fun _ => 2)
    (fun n d _ => (batchOTSpec (k n) (M n d)).Query ())
    (fun n d _ => (batchOTSpec (k n) (M n d)).Answer ())
  /-- Outer input, random-coins, and output types. -/
  In : ℕ → Desc → Fin m → Type
  /-- Outer party random-coins types. -/ Coins₁ : ℕ → Desc → Fin m → Type
  /-- Outer party output types. -/ Out : ℕ → Desc → Fin m → Type
  /-- Outer protocol family in the `batchOTSpec`-hybrid model. -/
  outer : (n : ℕ) → (d : Desc) →
    Protocol m (batchOTSpec (k n) (M n d)) (sc₁.atParam n d) (In n d) (Coins₁ n d) (Out n d)
  /-- Underlying oracle spec, schedule, coins, and protocol for the single-OT subprotocol. -/
  spec₂ : ℕ → Desc → MultiOracleSpec
  /-- Single-OT oracle schedule family. -/ sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)
  /-- Single-OT party random-coins types. -/ Coins₂ : ℕ → Desc → Fin 2 → Type
  /-- Two-party single-OT subprotocol family. -/
  sub : (n : ℕ) → (d : Desc) →
    Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d))

namespace SeqBatchOTSystem

/-- View a `SeqBatchOTSystem` as a general single-op `CompositionSystem`. -/
@[expose, reducible] noncomputable def toCompositionSystem {m : ℕ}
    (S : SeqBatchOTSystem m) : CompositionSystem m where
  Desc := S.Desc
  Op := Unit
  arity _ := 2
  Query n d _ := (batchOTSpec (S.k n) (S.M n d)).Query ()
  Answer n d _ := (batchOTSpec (S.k n) (S.M n d)).Answer ()
  sc₁ := S.sc₁
  In := S.In
  Coins₁ := S.Coins₁
  Out := S.Out
  outer := S.outer
  spec₂ := S.spec₂
  sc₂ _ n d := Schedule.compose (fun _ => S.sc₂ n d) (seqBatchOTSchedule (S.k n) (S.M n d))
  Coins₂ _ n d := Schedule.ComposedCoins (fun _ => S.Coins₂ n d) (fun _ => Unit)
    (seqBatchOTSchedule (S.k n) (S.M n d))
  sub _ n d := (seqBatchOT (S.k n) (S.M n d)).compose fun _ => S.sub n d

/-- Outer protocol family calling `batchOTSpec`. -/
@[expose, reducible] noncomputable def outerFamily {m : ℕ} (S : SeqBatchOTSystem m) :
    ProtocolFamily m := S.toCompositionSystem.outerFamily

/-- Two-party single-OT subprotocol family. -/
@[expose, reducible] noncomputable def singleOTFamily {m : ℕ} (S : SeqBatchOTSystem m) :
    ProtocolFamily 2 := seqBatchOTSingleFamily S.M S.spec₂ S.sc₂ S.Coins₂ S.sub

/-- Sequentially composed batched-OT protocol family. -/
@[expose, reducible] noncomputable def batchOTFamily {m : ℕ} (S : SeqBatchOTSystem m) :
    ProtocolFamily 2 := S.toCompositionSystem.subFamily ()

/-- Ideal batched-OT functionality family. -/
@[expose, reducible] noncomputable def idealBatchFunc {m : ℕ} (S : SeqBatchOTSystem m) :
    FunctionalityFamily S.batchOTFamily := fun n d => batchOTFunctionality (S.k n) (S.M n d)

/-- Composed outer protocol family substituting `sub` for each `batchOTSpec` call. -/
@[expose, reducible] noncomputable def composedFamily {m : ℕ} (S : SeqBatchOTSystem m) :
    ProtocolFamily m := S.toCompositionSystem.composedFamily

/-- Encodings and polynomial-time outer-step certificates for a `SeqBatchOTSystem`. -/
structure Encoding {m : ℕ} (S : SeqBatchOTSystem m) : Type 1 where
  /-- Parameter description encoding. -/ desc : S.Desc ↪ List Bool
  /-- Single-OT message encoding family. -/ msg : SeqBatchOTMsgEncoding S.Desc desc S.M
  /-- Outer party input encoding. -/ input : PartyEncoding S.Desc m S.In
  /-- Outer party random-coins encoding. -/ coins₁ : PartyEncoding S.Desc m S.Coins₁
  /-- Outer party output encoding. -/ output : PartyEncoding S.Desc m S.Out
  /-- Single-OT party random-coins encoding. -/ coins₂ : PartyEncoding S.Desc 2 S.Coins₂
  /-- Single-OT party received-message encoding. -/
  received₂ : PartyEncoding S.Desc 2 fun n d s => (S.sc₂ n d).Received s
  k_polyTime : ComputableInPolyTime S.k encUnary encUnary
  /-- Polynomial-time next-step computation certificate for outer parties. -/
  stepsPPT : OuterStepsPPT desc (fun _ => batchQueryEncoding S.k msg)
    (fun _ => batchAnswerEncoding S.k msg) output S.sc₁ (fun n d i => S.In n d i × S.Coins₁ n d i)
    (fun n d i => encProd ((input.rep n d i).trans (input.enc i))
      ((coins₁.rep n d i).trans (coins₁.enc i))) fun n d => (S.outer n d).steps

namespace Encoding

/-- Lift a `SeqBatchOTSystem.Encoding` to `CompositionSystem.Encoding`. -/
@[expose, reducible] noncomputable def toCompositionEncoding {m : ℕ} {S : SeqBatchOTSystem m}
    (E : S.Encoding) : S.toCompositionSystem.Encoding where
  desc := E.desc
  input := E.input
  coins₁ := E.coins₁
  output := E.output
  query _ := batchQueryEncoding S.k E.msg
  answer _ := batchAnswerEncoding S.k E.msg
  coins₂ _ := batchCoinsEncoding S.k S.M E.coins₂
  received₂ _ := batchReceivedEncoding S.k S.M S.sc₂ E.received₂
  stepsPPT := E.stepsPPT

/-- Outer protocol encoding induced by `E`. -/
@[expose, reducible] noncomputable def outerEncoding {m : ℕ} {S : SeqBatchOTSystem m}
    (E : S.Encoding) : S.outerFamily.Encoding := E.toCompositionEncoding.outerEncoding

/-- Single-OT subprotocol encoding induced by `E`. -/
@[expose, reducible] noncomputable def singleOTEncoding {m : ℕ} {S : SeqBatchOTSystem m}
    (E : S.Encoding) : S.singleOTFamily.Encoding :=
  (otSubEncoding (sub := S.sub) E.msg E.coins₂ E.received₂).toEncoding

/-- Batched-OT protocol encoding induced by `E`. -/
@[expose, reducible] noncomputable def batchOTEncoding {m : ℕ} {S : SeqBatchOTSystem m}
    (E : S.Encoding) : S.batchOTFamily.Encoding := E.toCompositionEncoding.subEncoding ()

/-- Composed protocol encoding induced by `E`. -/
@[expose, reducible] noncomputable def composedEncoding {m : ℕ} {S : SeqBatchOTSystem m}
    (E : S.Encoding) : S.composedFamily.Encoding := E.toCompositionEncoding.composedEncoding

/-- Lift outer coin-sampling and single-OT real-execution PPT witnesses to `ComponentsPPT`. -/
theorem componentsPPT {m : ℕ} {S : SeqBatchOTSystem m} (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (hOuterCoins : ∀ i : Fin m, IsPPTOn (encProd encUnary E.desc) encBits fun p =>
      (fun c => (E.coins₁.enc i) ((E.coins₁.rep p.1 p.2 i) c)) <$>
        (S.outer p.1 p.2).sampleCoins i)
    (hSubReal : SeqBatchOTSubRealPPT E.desc E.msg S.sub W₂ E.coins₂ E.received₂) :
    S.toCompositionSystem.ComponentsPPT E.toCompositionEncoding W₂ (fun _ => S.idealBatchFunc) where
  outerCoins := hOuterCoins
  subReal _ := isPPTOn_seqBatchOTComposed_realJoint S.k E.msg S.sub W₂ E.coins₂ E.received₂ hSubReal
  idealFunc _ := isPPTOn_batchOTFunctionality S.k E.msg

end Encoding

/-- Certified single-OT environment for outer oracle round `j` of `composeSeqBatchOTRoundEnv`. -/
noncomputable def composeSeqBatchOTRoundEnvToSubEnv {m : ℕ} (S : SeqBatchOTSystem m)
    (E : S.Encoding) (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (S₂ : (J : Finset (Fin 2)) → Option (SimulatorFamily S.singleOTFamily J)) (I : Finset (Fin m))
    (hComp : S.toCompositionSystem.ComponentsPPT E.toCompositionEncoding W₂
      (fun _ => S.idealBatchFunc))
    (hSubReal : SeqBatchOTSubRealPPT E.desc E.msg S.sub W₂ E.coins₂ E.received₂)
    (Z : Environment S.composedFamily I) (hZ : Environment.IsPPT E.composedEncoding Z)
    (j : ℕ) (hj : j < S.sc₁.oracleRounds) :
    Environment S.singleOTFamily (S.sc₁.nthSubCoalition I j hj) :=
  let S₁₂ (_ : Unit) J := (S₂ J).map (seqBatchOTComposedSimFamily S.k E.msg S.sub W₂)
  seqBatchOTSubEnv S.k E.msg S.sub W₂ E.coins₂ E.received₂
    (S.sc₁.nthSubCoalition I j hj) (S₂ (S.sc₁.nthSubCoalition I j hj)) hSubReal
    (S.toCompositionSystem.composeRoundEnvToSubEnv E.toCompositionEncoding W₂
      (fun _ => S.idealBatchFunc) S₁₂ I hComp Z hZ j hj)
    (S.toCompositionSystem.isPPT_composeRoundEnvToSubEnv E.toCompositionEncoding W₂
      (fun _ => S.idealBatchFunc) S₁₂ I hComp Z hZ j hj)

/-- Strict-PPT certificate for `composeSeqBatchOTRoundEnvToSubEnv`. -/
theorem isPPT_composeSeqBatchOTRoundEnvToSubEnv {m : ℕ} (S : SeqBatchOTSystem m)
    (E : S.Encoding) (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (S₂ : (J : Finset (Fin 2)) → Option (SimulatorFamily S.singleOTFamily J)) (I : Finset (Fin m))
    (hComp : S.toCompositionSystem.ComponentsPPT E.toCompositionEncoding W₂
      (fun _ => S.idealBatchFunc))
    (hSubReal : SeqBatchOTSubRealPPT E.desc E.msg S.sub W₂ E.coins₂ E.received₂)
    (Z : Environment S.composedFamily I) (hZ : Environment.IsPPT E.composedEncoding Z)
    (j : ℕ) (hj : j < S.sc₁.oracleRounds) :
    Environment.IsPPT E.singleOTEncoding
      (S.composeSeqBatchOTRoundEnvToSubEnv E W₂ S₂ I hComp hSubReal Z hZ j hj) :=
  isPPT_seqBatchOTSubEnv S.k E.k_polyTime E.msg S.sub W₂ E.coins₂ E.received₂
    (S.sc₁.nthSubCoalition I j hj) (S₂ (S.sc₁.nthSubCoalition I j hj)) hSubReal _
    (S.toCompositionSystem.isPPT_composeRoundEnvToSubEnv E.toCompositionEncoding W₂
      (fun _ => S.idealBatchFunc) (fun _ J => (S₂ J).map (seqBatchOTComposedSimFamily S.k E.msg
        S.sub W₂)) I hComp Z hZ j hj)

/-- PMF identity linking `composeSeqBatchOTRoundEnvToSubEnv` to `composeSeqBatchOTRoundEnv`. -/
theorem eval_composeSeqBatchOTRoundEnvToSubEnv_eq {m : ℕ} (S : SeqBatchOTSystem m)
    (E : S.Encoding) (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (S₂ : (J : Finset (Fin 2)) → SimulatorFamily S.singleOTFamily J) (I : Finset (Fin m))
    (hS₂ : ∀ (j : ℕ) (hj : j < S.sc₁.oracleRounds),
      (S₂ (S.sc₁.nthSubCoalition I j hj)).IsPPT E.singleOTEncoding)
    (hComp : S.toCompositionSystem.ComponentsPPT E.toCompositionEncoding W₂
      (fun _ => S.idealBatchFunc))
    (hSubReal : SeqBatchOTSubRealPPT E.desc E.msg S.sub W₂ E.coins₂ E.received₂)
    (Z : Environment S.composedFamily I) (hZ : Environment.IsPPT E.composedEncoding Z)
    (j : ℕ) (hj : j < S.sc₁.oracleRounds) (setup : ℕ → PMF S.Desc) (n : ℕ)
    (κ : (d : S.Desc) → (J : Finset (Fin 2)) → ((s : Fin 2) → OTIn (S.M n d) s) →
      PMF (((s : J) → PartyView (OTIn (S.M n d)) (S.Coins₂ n d) (S.sc₂ n d) s.val) ×
        ((s : Fin 2) → OTOut (S.M n d) s))) :
    ((setup n).bind fun d =>
        (ProbComp.eval ((S.composeSeqBatchOTRoundEnvToSubEnv E W₂ (fun J => some (S₂ J)) I hComp
            hSubReal Z hZ j hj).choose n d)).bind fun ch =>
          (κ d (S.sc₁.nthSubCoalition I j hj) ch.inputs).bind fun r =>
            ProbComp.eval ((S.composeSeqBatchOTRoundEnvToSubEnv E W₂ (fun J => some (S₂ J)) I hComp
                hSubReal Z hZ j hj).guess n d ch.state r)) =
      (PMF.uniformOfFintype (Fin (dyadicSize (S.k n)))).bind fun idx =>
        if idx.val < S.k n then
          (setup n).bind fun d => (ProbComp.eval (Z.choose n d)).bind fun ch =>
            (composeSeqBatchOTRoundEnv (S.k n) (S.M n d) (S.outer n d) (W₂ n d) (S.sub n d)
                (fun J => S₂ J n d) I ch.inputs (Z.guess n d ch.state) j idx.val).bind
              (Composition.roundGame fun _ J q => κ d J q)
        else PMF.pure false := by
  let S₁₂ (_ : Unit) J := seqBatchOTComposedSimFamily S.k E.msg S.sub W₂ (S₂ J)
  have hS₁₂ : S.toCompositionSystem.SubSimulatorsIsPPT E.toCompositionEncoding I S₁₂ := fun l hl =>
    isPPT_seqBatchOTComposedSimFamily S.k E.msg S.sub W₂ E.coins₂ E.received₂ (hS₂ l hl)
  let Zj := S.toCompositionSystem.composeRoundEnvToSubEnv E.toCompositionEncoding W₂
    (fun _ => S.idealBatchFunc) (fun _ J => some (S₁₂ () J)) I hComp Z hZ j hj
  let hZj := S.toCompositionSystem.isPPT_composeRoundEnvToSubEnv E.toCompositionEncoding W₂
    (fun _ => S.idealBatchFunc) (fun _ J => some (S₁₂ () J)) I hComp Z hZ j hj
  rw [show S.composeSeqBatchOTRoundEnvToSubEnv E W₂ (fun J => some (S₂ J)) I hComp hSubReal
        Z hZ j hj = seqBatchOTSubEnv S.k E.msg S.sub W₂ E.coins₂ E.received₂
        (S.sc₁.nthSubCoalition I j hj) (some (S₂ (S.sc₁.nthSubCoalition I j hj)))
        hSubReal Zj hZj from rfl]
  rw [eval_seqBatchOTSubEnv_eq S.k E.msg S.sub W₂ E.coins₂ E.received₂
    (S.sc₁.nthSubCoalition I j hj) (S₂ (S.sc₁.nthSubCoalition I j hj)) (hS₂ j hj) hSubReal
    Zj hZj setup n κ]
  refine congrArg (PMF.uniformOfFintype (Fin (dyadicSize (S.k n)))).bind (funext fun idx => ?_)
  split_ifs with hlt
  · let hSpec (d : S.Desc) (K : Finset (Fin 2))
        (q' : (s : Fin 2) → (batchOTSpec (S.k n) (S.M n d)).Query () s) :=
      roundEnv_bind_roundGame_eq_hybrid_eval (otWorld (S.M n d)) (fun _ K => S₂ K n d)
        (fun _ K q => (S.sub n d).realJoint (W₂ n d) K q) (fun _ K q => κ d K q) K
        (seqBatchOT (S.k n) (S.M n d)).steps idx.val fun i => (q' i, ())
    let κOuter (d : S.Desc) (_ : Unit) (J : Finset (Fin 2))
        (q : (s : Fin 2) → S.toCompositionSystem.Query n d () s) :=
      (Classical.choose (hSpec d J q)).map fun res =>
        (fun i : J => (⟨q i.val, ((), (res.1 i).1), (res.1 i).2⟩ :
          PartyView (S.toCompositionSystem.Query n d ()) (S.toCompositionSystem.Coins₂ () n d)
            (S.toCompositionSystem.sc₂ () n d) i.val), res.2)
    have hWrap (d : S.Desc) (K : Finset (Fin 2))
        (q' : (s : Fin 2) → S.toCompositionSystem.Query n d () s)
        (D' : ((i : K) → PartyView (S.toCompositionSystem.Query n d ())
            (S.toCompositionSystem.Coins₂ () n d) (S.toCompositionSystem.sc₂ () n d) i.val) ×
          ((i : Fin 2) → (batchOTSpec (S.k n) (S.M n d)).Answer () i) → ProbComp Bool) :
        (PMF.bind (ProbComp.eval (OracleComp.pi (seqBatchOT (S.k n) (S.M n d)).sampleCoins))
          fun c₀ => (Composition.roundEnv (otWorld (S.M n d)) (fun _ K => S₂ K n d)
            (fun _ K q => (S.sub n d).realJoint (W₂ n d) K q) K
            (seqBatchOT (S.k n) (S.M n d)).steps idx.val (fun i => (q' i, c₀ i))
            fun res => D' (fun i : K => ⟨q' i.val, (c₀ i.val, (res.1 i).1), (res.1 i).2⟩,
              res.2)).bind (Composition.roundGame fun _ K q => κ d K q)) =
          (κOuter d () K q').bind fun r => ProbComp.eval (D' r) := by
      simp_rw [fun c₀ : Fin 2 → Unit => Classical.choose_spec (hSpec d K q')
        fun res => D' (fun i : K => ⟨q' i.val, (c₀ i.val, (res.1 i).1), (res.1 i).2⟩, res.2)]
      change (PMF.bind _ fun _ : Fin 2 → Unit => (Classical.choose (hSpec d K q')).bind
        fun res => ProbComp.eval (D' (fun i : K =>
          ⟨q' i.val, ((), (res.1 i).1), (res.1 i).2⟩, res.2))) = _
      rw [PMF.bind_const, PMF.bind_map]
      rfl
    have hIn (d : S.Desc) (ch : InputChoice (S.toCompositionSystem.subFamily (S.sc₁.nthOp j hj))
        n d) : (composeRoundEnv (seqBatchOT (S.k n) (S.M n d)) (otWorld (S.M n d)) (W₂ n d)
          (fun _ => S.sub n d) (fun _ K => liftSingleOTSim E.msg S.sub W₂
            (S₂ (S.sc₁.nthSubCoalition I j hj)) K n d) (S.sc₁.nthSubCoalition I j hj) ch.inputs
          (Zj.guess n d ch.state) idx.val).bind (Composition.roundGame fun _ K q => κ d K q) =
        (κOuter d (S.sc₁.nthOp j hj) (S.sc₁.nthSubCoalition I j hj) ch.inputs).bind fun r =>
          ProbComp.eval (Zj.guess n d ch.state r) := by
      rw [composeRoundEnv, PMF.bind_bind]
      dsimp only [seqBatchOT]
      simp_rw [eval_roundEnv_seqOTSteps_lift_eq E.msg S.sub W₂ S₂]
      exact hWrap d _ ch.inputs (Zj.guess n d ch.state)
    simp_rw [hIn]
    rw [S.toCompositionSystem.eval_composeRoundEnvToSubEnv_eq E.toCompositionEncoding W₂
      (fun _ => S.idealBatchFunc) S₁₂ I hS₁₂ hComp Z hZ j hj setup n κOuter]
    refine congrArg (setup n).bind (funext fun d => congrArg _ (funext fun ch => ?_))
    dsimp only [composeSeqBatchOTRoundEnv]
    rw [Composition.bind_elim_bind_roundGame,
      show S.toCompositionSystem.idealWorld (fun _ => S.idealBatchFunc) n d =
        batchOTWorld (S.k n) (S.M n d) from rfl]
    simp only [composeRoundEnv, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun _ => ?_)
    rw [roundEnv_sim_congr (batchOTWorld (S.k n) (S.M n d)) (fun _ J => S₁₂ () J n d)
      (fun _ J => composeSim (seqBatchOT (S.k n) (S.M n d)) (seqBatchOTSim (S.k n) (S.M n d) J)
        (fun _ K => S₂ K n d))
      (fun _ J q => ((seqBatchOT (S.k n) (S.M n d)).compose fun _ => S.sub n d).realJoint
        (W₂ n d) J q) (κOuter d)
      (fun _ J q r => eval_composeSim_seqBatchOTComposedSimFamily_eq E.msg S.sub W₂ S.k S₂
        J n d q r)]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    exact match r with | .inl _ => rfl | .inr c => (hWrap d c.coalition c.query c.guess).symm
  · rfl

/-- Concrete hybrid advantage bound reducing `SeqBatchOTSystem` to the outer protocol plus
`oracleRounds` scaled calls to `composeSeqBatchOTRoundEnvToSubEnv`. -/
theorem advantage_compose_seqBatchOT_le_add_sum_subEnv {m : ℕ} (S : SeqBatchOTSystem m)
    (E : S.Encoding) (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f : FunctionalityFamily S.outerFamily) (setup : ℕ → PMF S.Desc) (I : Finset (Fin m))
    (hComp : S.toCompositionSystem.ComponentsPPT E.toCompositionEncoding W₂
      (fun _ => S.idealBatchFunc))
    (hSubReal : SeqBatchOTSubRealPPT E.desc E.msg S.sub W₂ E.coins₂ E.received₂)
    (S₁ : SimulatorFamily S.outerFamily I)
    (S₂ : (J : Finset (Fin 2)) → SimulatorFamily S.singleOTFamily J)
    (hS₂ : ∀ (j : ℕ) (hj : j < S.sc₁.oracleRounds),
      (S₂ (S.sc₁.nthSubCoalition I j hj)).IsPPT E.singleOTEncoding)
    (Z : Environment S.composedFamily I) (hZ : Environment.IsPPT E.composedEncoding Z) (n : ℕ) :
    Game.advantage (S.composedFamily.realGame W₂ setup I Z n)
        (S.composedFamily.idealGame f setup I (S.toCompositionSystem.composeSimFamily I S₁
          (fun _ J => seqBatchOTComposedSimFamily S.k E.msg S.sub W₂ (S₂ J))) Z n) ≤
      Game.advantage
          (S.outerFamily.realGame (S.toCompositionSystem.idealWorld fun _ => S.idealBatchFunc)
            setup I (S.toCompositionSystem.composeEnvToOuterEnv E.toCompositionEncoding I
              (fun _ J => some (seqBatchOTComposedSimFamily S.k E.msg S.sub W₂ (S₂ J))) Z hZ) n)
          (S.outerFamily.idealGame f setup I S₁
            (S.toCompositionSystem.composeEnvToOuterEnv E.toCompositionEncoding I
              (fun _ J => some (seqBatchOTComposedSimFamily S.k E.msg S.sub W₂ (S₂ J))) Z hZ) n) +
        ∑ j : Fin S.sc₁.oracleRounds, (dyadicSize (S.k n) : NNReal) * Game.advantage
          (S.singleOTFamily.realGame W₂ setup (S.sc₁.nthSubCoalition I j.val j.isLt)
            (S.composeSeqBatchOTRoundEnvToSubEnv E W₂ (fun J => some (S₂ J)) I hComp hSubReal
              Z hZ j.val j.isLt) n)
          (S.singleOTFamily.idealGame (fun n d => otFunctionality (S.M n d)) setup
            (S.sc₁.nthSubCoalition I j.val j.isLt) (S₂ (S.sc₁.nthSubCoalition I j.val j.isLt))
            (S.composeSeqBatchOTRoundEnvToSubEnv E W₂ (fun J => some (S₂ J)) I hComp hSubReal
              Z hZ j.val j.isLt) n) := by
  refine (S.toCompositionSystem.advantage_compose_le_add_sum_subEnv E.toCompositionEncoding W₂ f
    (fun _ => S.idealBatchFunc) setup I hComp S₁
    (fun _ J => seqBatchOTComposedSimFamily S.k E.msg S.sub W₂ (S₂ J))
    (fun l hl => isPPT_seqBatchOTComposedSimFamily S.k E.msg S.sub W₂ E.coins₂ E.received₂
      (hS₂ l hl)) Z hZ n).trans (add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_))
  let S₁₂ (_ : Unit) J := seqBatchOTComposedSimFamily S.k E.msg S.sub W₂ (S₂ J)
  exact advantage_seqBatchOT_le_mul S.k E.msg S.sub W₂ E.coins₂ E.received₂ setup
    (S.sc₁.nthSubCoalition I j.val j.isLt) (S₂ _) (hS₂ j.val j.isLt) hSubReal
    (S.toCompositionSystem.composeRoundEnvToSubEnv E.toCompositionEncoding W₂
      (fun _ => S.idealBatchFunc) (fun _ J => some (S₁₂ () J)) I hComp Z hZ j.val j.isLt)
    (S.toCompositionSystem.isPPT_composeRoundEnvToSubEnv E.toCompositionEncoding W₂
      (fun _ => S.idealBatchFunc) (fun _ J => some (S₁₂ () J)) I hComp Z hZ j.val j.isLt) n

end SeqBatchOTSystem

/-- Fixed-schedule asymptotic semi-honest composition theorem for outer protocols calling
`batchOTSpec`: reduces security of the two-level composed protocol to the outer protocol in the
`batchOTFunctionality`-hybrid model and the single-OT subprotocol family at each oracle round's
induced sub-coalition, using the certified environment `composeSeqBatchOTRoundEnvToSubEnv`. -/
theorem ProtocolFamily.SemiHonestSecure.compose_seqBatchOT_fixedSchedule {m : ℕ}
    (S : SeqBatchOTSystem m) (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f : FunctionalityFamily S.outerFamily) (setup : ℕ → PMF S.Desc) (I : Finset (Fin m))
    (hComp : S.toCompositionSystem.ComponentsPPT E.toCompositionEncoding W₂
      (fun _ => S.idealBatchFunc))
    (hSubReal : SeqBatchOTSubRealPPT E.desc E.msg S.sub W₂ E.coins₂ E.received₂)
    (hOuter : S.outerFamily.SemiHonestSecure
      (S.toCompositionSystem.idealWorld fun _ => S.idealBatchFunc) f setup I E.outerEncoding)
    (hSub : ∀ (j : ℕ) (hj : j < S.sc₁.oracleRounds),
      S.singleOTFamily.SemiHonestSecure W₂ (fun n d => otFunctionality (S.M n d)) setup
        (S.sc₁.nthSubCoalition I j hj) E.singleOTEncoding) :
    S.composedFamily.SemiHonestSecure W₂ f setup I E.composedEncoding := by
  obtain ⟨S₁, hS₁, hOuterNeg⟩ := hOuter
  let hEx (l : Fin S.sc₁.oracleRounds) := hSub l.val l.isLt
  let S₂ : (J : Finset (Fin 2)) → SimulatorFamily S.singleOTFamily J := fun J =>
    if h : ∃ l : Fin S.sc₁.oracleRounds, S.sc₁.nthSubCoalition I l.val l.isLt = J then
      (Classical.choose_spec h) ▸ Classical.choose (hEx (Classical.choose h))
    else fun n d xJ _ => pure fun s =>
      ⟨xJ s, (Classical.choice (exists_subCoins_and_received E.msg S.sub W₂ n d s.val)).1,
        (Classical.choice (exists_subCoins_and_received E.msg S.sub W₂ n d s.val)).2⟩
  have hS₂ : ∀ (j : ℕ) (hj : j < S.sc₁.oracleRounds),
      (S₂ (S.sc₁.nthSubCoalition I j hj)).IsPPT E.singleOTEncoding := fun j hj => by
    have h : ∃ l : Fin S.sc₁.oracleRounds,
        S.sc₁.nthSubCoalition I l.val l.isLt = S.sc₁.nthSubCoalition I j hj := ⟨⟨j, hj⟩, rfl⟩
    dsimp only [S₂]
    rw [dite_eq_left_of_eq_true (eq_true h)]
    exact prop_cast_simFamily (fun J Sim => Sim.IsPPT E.singleOTEncoding)
      (Classical.choose_spec h) _ (Classical.choose_spec (hEx (Classical.choose h))).1
  have hSimPPT : (S.toCompositionSystem.composeSimFamily I S₁
      (fun _ J => seqBatchOTComposedSimFamily S.k E.msg S.sub W₂ (S₂ J))).IsPPT
        E.composedEncoding :=
    S.toCompositionSystem.isPPT_composeSimFamily E.toCompositionEncoding I hS₁ fun l hl =>
      isPPT_seqBatchOTComposedSimFamily S.k E.msg S.sub W₂ E.coins₂ E.received₂ (hS₂ l hl)
  refine ⟨_, hSimPPT, fun Z hZ => ?_⟩
  obtain ⟨c, d, hle⟩ := E.k_polyTime.polyBounded_length.exists_le
  have hDyadicPoly : PolynomiallyBounded (fun n => dyadicSize (S.k n)) :=
    dyadicSize_polynomiallyBounded.comp (polynomiallyBounded_iff_le.mpr ⟨c, d, fun n => by
      simpa [encUnary_apply, List.length_replicate] using hle n⟩)
  let hOuterAdv := hOuterNeg
    (S.toCompositionSystem.composeEnvToOuterEnv E.toCompositionEncoding I
      (fun _ J => some (seqBatchOTComposedSimFamily S.k E.msg S.sub W₂ (S₂ J))) Z hZ)
    (S.toCompositionSystem.isPPT_composeEnvToOuterEnv E.toCompositionEncoding I _ Z hZ)
  let Zj (j : Fin S.sc₁.oracleRounds) := S.composeSeqBatchOTRoundEnvToSubEnv E W₂
    (fun J => some (S₂ J)) I hComp hSubReal Z hZ j.val j.isLt
  have hRoundNeg : ∀ j ∈ (Finset.univ : Finset (Fin S.sc₁.oracleRounds)),
      Negligible fun n => (dyadicSize (S.k n) : NNReal) * Game.advantage
        (S.singleOTFamily.realGame W₂ setup (S.sc₁.nthSubCoalition I j.val j.isLt) (Zj j) n)
        (S.singleOTFamily.idealGame (fun n d => otFunctionality (S.M n d)) setup
          (S.sc₁.nthSubCoalition I j.val j.isLt) (S₂ (S.sc₁.nthSubCoalition I j.val j.isLt))
          (Zj j) n) := fun j _ => by
    have h : ∃ l : Fin S.sc₁.oracleRounds,
        S.sc₁.nthSubCoalition I l.val l.isLt = S.sc₁.nthSubCoalition I j.val j.isLt := ⟨j, rfl⟩
    refine Negligible.polynomiallyBounded_mul ?_ hDyadicPoly
    have h2 := prop_cast_simFamily (fun J Sim => ∀ Z', Environment.IsPPT E.singleOTEncoding Z' →
        Negligible fun n => Game.advantage (S.singleOTFamily.realGame W₂ setup J Z' n)
          (S.singleOTFamily.idealGame (fun n d => otFunctionality (S.M n d)) setup J Sim Z' n))
      (Classical.choose_spec h) _ (Classical.choose_spec (hEx (Classical.choose h))).2 (Zj j)
      (S.isPPT_composeSeqBatchOTRoundEnvToSubEnv E W₂ (fun J => some (S₂ J)) I hComp hSubReal Z
        hZ j.val j.isLt)
    dsimp only [S₂]
    rwa [dite_eq_left_of_eq_true (eq_true h)]
  refine negligible_of_le (hOuterAdv.add (Negligible.sum Finset.univ hRoundNeg)) fun n => ?_
  simpa [Finset.sum_apply] using
    S.advantage_compose_seqBatchOT_le_add_sum_subEnv E W₂ f setup I hComp hSubReal S₁ S₂ hS₂ Z hZ n

end SeqBatchOTComposition

end Cslib.Crypto.Protocols.MPC
