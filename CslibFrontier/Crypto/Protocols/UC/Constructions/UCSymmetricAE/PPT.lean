/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.ProtocolPPT
public import CslibFrontier.Crypto.Protocols.UC.PPT.Link
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Tactic.PolyTime

/-!
# Strict-PPT and Reply-Bound Certificates for the UC Symmetric AE Simulator

This module certifies strict polynomial-time execution and global reply-length bounds in this
library's word-port UC model (`Machine.IsPPTFamily`, `Machine.IsReplyBounded`, `Adversary.IsPPT`)
for the ideal symmetric AE simulator `aeSimOf E` / `aeSim E` and its black-box composition
`compSim (aeSim E) A`.

## Scope and model conventions

* **Word-port strict-PPT model (not [Canetti2020] ITM UC)**: `Machine.IsPPTFamily` and
  `Adversary.IsPPT` certify uniform strict polynomial-time execution of each lowered word
  activation plus polynomially bounded additive state growth (`PPTCertificate`), rather than
  [Canetti2020]'s cumulative-import ITM model or call-bounded `Adversary.PolyBounded` predicates
  (no implication between `IsPPT` and `PolyBounded` is claimed).
* **State-independent reply bound via `keyLenBound`**: `aeSimOf E keyBound` guards encryption and
  `getKey` replies with `k.length ≤ keyBound κ`, making `aeSim_isReplyBounded` hold uniformly over
  all state words (including unreachable off-distribution keys). This global reply bound combines
  with non-growing state (`aeSimOf_state_eq`) to give black-box strict-PPT closure
  `compSim_aeSim_isPPT` for every strict-PPT real adversary `A`, without requiring `A` to be
  globally reply-bounded.
* **Corrupted-mode `validMsg` compatibility**: when `C.Nonempty`, `aeSimOf` supplies
  `decryptChecked E κ k c` (which already filters plaintexts to length `κ`), matching the
  `m?.filter (validMsg s.secParam)` filter in `AEState.backdoor`.

## Main results

* `Cslib.Crypto.Protocols.UC.aeSim_isPPT`: strict-PPT certificate for the canonical ideal
  simulator `aeSim E`.
* `Cslib.Crypto.Protocols.UC.aeSim_isReplyBounded`: global polynomial reply-length bound for
  `aeSim E`.
* `Cslib.Crypto.Protocols.UC.compSim_aeSim_isPPT`: black-box strict-PPT closure for
  `compSim (aeSim E) A`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

attribute [local fun_prop] computable_decryptChecked

private theorem computable_keyLenBound (E : SymmetricCipher) :
    ComputableInPolyTime (keyLenBound E) encUnary encUnary := by
  unfold keyLenBound; fun_prop

@[local fun_prop] private theorem computable_aeRealNetReplySome :
    ComputableInPolyTime (fun c : List Bool => aeRealNetPort.reply (.inr (some c)))
      encBits encBits :=
  ((ComputableInPolyTime.sumInr (encOption encAEOutput) (encOption encBits)).comp
    (ComputableInPolyTime.optionSome encBits)).of_enc_eq fun _ => rfl

private theorem fp_iteProp {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {P : α → Prop} [DecidablePred P] {f g : α → β}
    (hP : ComputableInPolyTime (fun a => decide (P a)) encA encBool)
    (hf : ComputableInPolyTime f encA encB) (hg : ComputableInPolyTime g encA encB) :
    ComputableInPolyTime (fun a => if P a then f a else g a) encA encB :=
  (ComputableInPolyTime.ite hP hf hg).of_enc_eq fun a => by by_cases h : P a <;> simp [h]

private theorem fp_sumElimWithInput {α β γ δ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool} {encD : δ ↪ List Bool}
    {s : α → β ⊕ γ} {onLeft : α × β → δ} {onRight : α × γ → δ}
    (hs : ComputableInPolyTime s encA (encSum encB encC))
    (hl : ComputableInPolyTime onLeft (encProd encA encB) encD)
    (hr : ComputableInPolyTime onRight (encProd encA encC) encD) :
    ComputableInPolyTime
      (fun a => match s a with | .inl b => onLeft (a, b) | .inr c => onRight (a, c)) encA encD :=
  (ComputableInPolyTime.sumElimWithInput (left := fun a b => onLeft (a, b))
    (right := fun a c => onRight (a, c)) hs hl hr).of_enc_eq fun a => by cases s a <;> rfl

private theorem fp_optionElimWithInput {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {opt : α → Option β} {onNone : α → γ} {onSome : α × β → γ}
    (hopt : ComputableInPolyTime opt encA (encOption encB))
    (hnone : ComputableInPolyTime onNone encA encC)
    (hsome : ComputableInPolyTime onSome (encProd encA encB) encC) :
    ComputableInPolyTime
      (fun a => match opt a with | none => onNone a | some b => onSome (a, b)) encA encC :=
  (ComputableInPolyTime.optionElimWithInput (body := fun a b => onSome (a, b))
    hopt hnone hsome).of_enc_eq fun a => by cases opt a <;> rfl

@[local fun_prop] private theorem fp_unary_beq :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1 == p.2)
      (encProd encUnary encUnary) encBool := by
  polytime

private def bitsWordCodec : WordCodec (List Bool) where
  enc := encBits
  decode := id
  decode_enc _ := rfl

/-! ### Strict-PPT and reply-bound certificates for `aeSimOf E`, `aeSim E`, and `compSim` -/

private theorem aeSimOf_mOpt_state_eq (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (p : PPTParam 2) (k : List Bool) (mOpt : Option (List Bool))
    {y : RoutedNetR AEOutput AENetR × List Bool}
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.simulate ((WordInterface.net aeIdealNetPort).lowerQuery p.replyBound)
        (match mOpt with
        | some m =>
          if k.length ≤ keyBound p.secParam then do
            let c ← ProbOracleComp.sample (E.encrypt p.secParam k m)
            let _ ← ProbOracleComp.query (spec := netSpec _ _) (.inr (.deliverSend c))
            pure (.inr (some c), k)
          else pure (.inr none, k)
        | none => pure (.inr none, k)))) :
    y.2 = k := by
  cases mOpt with
  | none =>
    simp only [ProbOracleComp.simulate_pure] at hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy; rfl
  | some m =>
    split_ifs at hy with hk
    · simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure] at hy
      obtain ⟨_, _, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
      obtain ⟨_, _, hy''⟩ := OracleComp.mem_supportWith_bind_iff.mp hy'
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy''; rfl
    · simp only [ProbOracleComp.simulate_pure] at hy
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy; rfl

private theorem aeSimOf_state_eq (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (p : PPTParam 2) (q : RoutedNetQ 2 AEInput AENetQ) (k : List Bool)
    {y : RoutedNetR AEOutput AENetR × List Bool}
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net aeIdealNetPort) p.replyBound
        (((aeSimOf E keyBound p.secParam p.corrupted).handle q).run k))) :
    y.2 = k := by
  cases q with
  | inl pi =>
    dsimp only [aeSimOf, StateT.run] at hy
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query] at hy
    obtain ⟨r, _, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    cases r <;>
      · simp only [ProbOracleComp.simulate_pure] at hy'
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'; rfl
  | inr nq => cases nq with
    | deliverSend =>
      dsimp only [aeSimOf, StateT.run] at hy
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query] at hy
      obtain ⟨r, _, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
      cases r with
      | inl _ =>
        simp only [ProbOracleComp.simulate_pure] at hy'
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'; rfl
      | inr br => cases br with
        | ack =>
          simp only [ProbOracleComp.simulate_pure] at hy'
          obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'; rfl
        | pendingSend po => cases po with
          | none =>
            simp only [ProbOracleComp.simulate_pure] at hy'
            obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'; rfl
          | some bp => exact aeSimOf_mOpt_state_eq E keyBound p k _ hy'
    | deliverRecv _ =>
      dsimp only [aeSimOf, StateT.run] at hy
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure] at hy
      obtain ⟨_, _, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'; rfl
    | getKey =>
      dsimp only [aeSimOf, StateT.run] at hy
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure] at hy
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy; rfl

private abbrev SimCall : Type :=
  PPTParam 2 × ((WordInterface.net aeRealNetPort).Channel × List Bool) × List Bool

private noncomputable abbrev encSimCall : SimCall ↪ List Bool :=
  encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net aeRealNetPort).Channel) encBits

private theorem fp_simCall_param : ComputableInPolyTime (fun x : SimCall => x.1)
    encSimCall (encPPTParam 2) := ComputableInPolyTime.fst _ _

private theorem fp_simCall_sec : ComputableInPolyTime (fun x : SimCall => x.1.secParam)
    encSimCall encUnary :=
  (by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam)
    (encPPTParam 2) encUnary).comp fp_simCall_param

private theorem fp_simCall_rb : ComputableInPolyTime (fun x : SimCall => x.1.replyBound)
    encSimCall encUnary :=
  (by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.replyBound)
    (encPPTParam 2) encUnary).comp fp_simCall_param

private theorem fp_simCall_corr : ComputableInPolyTime (fun x : SimCall => x.1.corrupted)
    encSimCall (encFinite (Finset (Fin 2))) :=
  (by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.corrupted)
    (encPPTParam 2) (encFinite (Finset (Fin 2)))).comp fp_simCall_param

private theorem fp_simCall_req : ComputableInPolyTime (fun x : SimCall => x.2.1.2)
    encSimCall encBits :=
  (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))

private theorem fp_simCall_key : ComputableInPolyTime (fun x : SimCall => x.2.2)
    encSimCall encBits :=
  (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)

attribute [local fun_prop] fp_simCall_param fp_simCall_sec fp_simCall_rb fp_simCall_corr
  fp_simCall_req fp_simCall_key

private def simExtractPending (κ : ℕ) (w : List Bool) : Option (List Bool) :=
  match aeIdealNetPort.replyDecoder.decode w with
  | Sum.inr (.pendingSend (some bp)) =>
    match bp with
    | .leakage len => if len == κ then some (List.replicate κ false) else none
    | .plaintext m => if m.length == κ then some m else none
  | _ => none

private def simPartyStep (y : SimCall × (Fin 2 × AEInput)) :
    WordOracleComp Unit (List Bool × List Bool) := do
  let w ← List.take y.1.1.replyBound <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), aeIdealNetPort.query (Sum.inl y.2))
  pure (match aeIdealNetPort.replyDecoder.decode w with
    | Sum.inl o => (aeRealNetPort.reply (Sum.inl o), y.1.2.2)
    | Sum.inr _ => (aeRealNetPort.reply (Sum.inl none), y.1.2.2))

private def simDeliverSendStep (E : SymmetricCipher) (keyBound : ℕ → ℕ) (x : SimCall) :
    WordOracleComp Unit (List Bool × List Bool) := do
  let w ← List.take x.1.replyBound <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), aeIdealNetPort.query (Sum.inr .readPendingSend))
  (simExtractPending x.1.secParam w).elim (pure (aeRealNetPort.reply (Sum.inr none), x.2.2))
    fun m =>
      if x.2.2.length ≤ keyBound x.1.secParam then do
        let c ← ProbOracleComp.sample (E.encrypt x.1.secParam x.2.2 m)
        let _ ← List.take x.1.replyBound <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), aeIdealNetPort.query (Sum.inr (.deliverSend c)))
        pure (aeRealNetPort.reply (Sum.inr (some c)), x.2.2)
      else pure (aeRealNetPort.reply (Sum.inr none), x.2.2)

private def simDeliverRecvStep (E : SymmetricCipher) (y : SimCall × List Bool) :
    WordOracleComp Unit (List Bool × List Bool) := do
  let m? := if y.1.1.corrupted.Nonempty then decryptChecked E y.1.1.secParam y.1.2.2 y.2 else none
  let _ ← List.take y.1.1.replyBound <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), aeIdealNetPort.query (Sum.inr (.deliverRecv y.2 m?)))
  pure (aeRealNetPort.reply (Sum.inr none), y.1.2.2)

private def simGetKeyStep (keyBound : ℕ → ℕ) (x : SimCall) :
    WordOracleComp Unit (List Bool × List Bool) :=
  pure (aeRealNetPort.reply
    (Sum.inr (if decide x.1.corrupted.Nonempty && decide (x.2.2.length ≤ keyBound x.1.secParam)
      then some x.2.2 else none)), x.2.2)

private theorem aeSimOf_party_isPPT :
    IsOraclePPTOn (Operation := Unit) (encProd encSimCall aePartyPort.query)
      (encProd encBits encBits) simPartyStep := by
  let encPI := aePartyPort.query
  let encP := encProd encBits encBits
  have hReq : ComputableInPolyTime
      (fun y : SimCall × (Fin 2 × AEInput) => aeIdealNetPort.query (Sum.inl y.2))
      (encProd encSimCall encPI) encBits :=
    ((ComputableInPolyTime.sumInl encPI encAEBackQ).comp
      (ComputableInPolyTime.snd encSimCall encPI)).of_enc_eq fun _ => by
        simp [aeIdealNetPort, WordPort.sum, aeBackPort, encPI, encBits_apply]
  have hLim : ComputableInPolyTime (fun y : SimCall × (Fin 2 × AEInput) => y.1.1.replyBound)
      (encProd encSimCall encPI) encUnary :=
    fp_simCall_rb.comp (ComputableInPolyTime.fst encSimCall encPI)
  have hDec : ComputableInPolyTime
      (fun z : (SimCall × (Fin 2 × AEInput)) × List Bool => aeIdealNetPort.replyDecoder.decode z.2)
      (encProd (encProd encSimCall encPI) encBits) (encSum aePartyPort.reply encAEBackR) :=
    (aeIdealNetPort.replyDecoder.computableInPolyTime.comp
      (ComputableInPolyTime.snd (encProd encSimCall encPI) encBits)).of_enc_eq fun _ => by
        simp [aeIdealNetPort, WordPort.sum, aeBackPort]
  have hL : ComputableInPolyTime
      (fun w : ((SimCall × (Fin 2 × AEInput)) × List Bool) × Option AEOutput =>
        (aeRealNetPort.reply (Sum.inl w.2), w.1.1.1.2.2))
      (encProd (encProd (encProd encSimCall encPI) encBits) aePartyPort.reply) encP :=
    (((ComputableInPolyTime.sumInl aePartyPort.reply (encOption encBits)).comp
      (ComputableInPolyTime.snd _ _)).of_enc_eq fun _ => by
        simp [aeRealNetPort, WordPort.sum, aeNetPort, encBits_apply]).prod
      (fp_simCall_key.comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
  have hR : ComputableInPolyTime
      (fun w : ((SimCall × (Fin 2 × AEInput)) × List Bool) × AEBackR =>
        (aeRealNetPort.reply (Sum.inl none), w.1.1.1.2.2))
      (encProd (encProd (encProd encSimCall encPI) encBits) encAEBackR) encP :=
    (ComputableInPolyTime.const (aeRealNetPort.reply (Sum.inl none))).prod
      (fp_simCall_key.comp ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
  have hPost : ComputableInPolyTime
      (fun z : (SimCall × (Fin 2 × AEInput)) × List Bool =>
        match aeIdealNetPort.replyDecoder.decode z.2 with
        | Sum.inl o => (aeRealNetPort.reply (Sum.inl o), z.1.1.2.2)
        | Sum.inr _ => (aeRealNetPort.reply (Sum.inl none), z.1.1.2.2))
      (encProd (encProd encSimCall encPI) encBits) encP :=
    (fp_sumElimWithInput hDec hL hR).of_enc_eq fun z => by
      cases aeIdealNetPort.replyDecoder.decode z.2 <;> rfl
  exact ((IsOraclePPTOn.query_take () hReq hLim).map_with
    (f := fun y w => match aeIdealNetPort.replyDecoder.decode w with
      | Sum.inl o => (aeRealNetPort.reply (Sum.inl o), y.1.2.2)
      | Sum.inr _ => (aeRealNetPort.reply (Sum.inl none), y.1.2.2)) hPost).congr
    fun _ _ _ _ => by simp [simPartyStep]

private theorem computable_simExtractPending :
    ComputableInPolyTime (fun z : SimCall × List Bool => simExtractPending z.1.1.secParam z.2)
      (encProd encSimCall encBits) (encOption encBits) := by
  let V := (((SimCall × List Bool) × AEBackR) × Option AEBackPending) × AEBackPending
  let encV := encProd (encProd (encProd (encProd encSimCall encBits) encAEBackR)
    (encOption encAEBackPending)) encAEBackPending
  have hVSec : ComputableInPolyTime (fun v : V => v.1.1.1.1.1.secParam) encV encUnary :=
    fp_simCall_sec.comp ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
  have hBPRaw : ComputableInPolyTime
      (fun v : V => match v.2 with | .leakage len => Sum.inl len | .plaintext m => Sum.inr m)
      encV (encSum encUnary encBits) :=
    (ComputableInPolyTime.snd _ _).of_enc_eq fun v => by cases v.2 <;> rfl
  have hL : ComputableInPolyTime
      (fun t : V × ℕ => if t.2 == t.1.1.1.1.1.1.secParam then
        some (List.replicate t.1.1.1.1.1.1.secParam false) else none)
      (encProd encV encUnary) (encOption encBits) :=
    (ComputableInPolyTime.ite
      (fp_unary_beq.comp ((ComputableInPolyTime.snd encV encUnary).prod
        (hVSec.comp (ComputableInPolyTime.fst encV encUnary))))
      ((ComputableInPolyTime.optionSome encBits).comp
        ((ComputableInPolyTime.bitsReplicate false).comp
          (hVSec.comp (ComputableInPolyTime.fst encV encUnary))))
      (ComputableInPolyTime.const none)).of_enc_eq fun t => by
        by_cases h : (t.2 == t.1.1.1.1.1.1.secParam) <;> simp [h]
  have hR : ComputableInPolyTime
      (fun t : V × List Bool => if t.2.length == t.1.1.1.1.1.1.secParam then some t.2 else none)
      (encProd encV encBits) (encOption encBits) :=
    (ComputableInPolyTime.ite
      (fp_unary_beq.comp
        ((ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encV encBits)).prod
          (hVSec.comp (ComputableInPolyTime.fst encV encBits))))
      ((ComputableInPolyTime.optionSome encBits).comp (ComputableInPolyTime.snd encV encBits))
      (ComputableInPolyTime.const none)).of_enc_eq fun t => by
        by_cases h : (t.2.length == t.1.1.1.1.1.1.secParam) <;> simp [h]
  have hOnOpt := fp_optionElimWithInput (ComputableInPolyTime.snd _ _)
    (ComputableInPolyTime.const none) (fp_sumElimWithInput hBPRaw hL hR)
  have hBRRaw : ComputableInPolyTime
      (fun w : (SimCall × List Bool) × AEBackR =>
        match w.2 with | .pendingSend po => Sum.inl po | .ack => Sum.inr ())
      (encProd (encProd encSimCall encBits) encAEBackR)
      (encSum (encOption encAEBackPending) encUnit) :=
    (ComputableInPolyTime.snd _ _).of_enc_eq fun w => by cases w.2 <;> rfl
  have hDec : ComputableInPolyTime
      (fun z : SimCall × List Bool => aeIdealNetPort.replyDecoder.decode z.2)
      (encProd encSimCall encBits) (encSum aePartyPort.reply encAEBackR) :=
    (aeIdealNetPort.replyDecoder.computableInPolyTime.comp
      (ComputableInPolyTime.snd encSimCall encBits)).of_enc_eq fun _ => by
        simp [aeIdealNetPort, WordPort.sum, aeBackPort]
  exact (fp_sumElimWithInput hDec (ComputableInPolyTime.const none)
    (fp_sumElimWithInput hBRRaw hOnOpt (ComputableInPolyTime.const none))).of_enc_eq fun z => by
      dsimp only [simExtractPending]
      cases aeIdealNetPort.replyDecoder.decode z.2 with
      | inl _ => rfl
      | inr br => cases br with
        | ack => rfl
        | pendingSend po => cases po with | none => rfl | some bp => cases bp <;> rfl

private theorem simDeliverSendEnc_isPPT (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (hkb : ComputableInPolyTime keyBound encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit) (encProd (encProd encSimCall encBits) encBits)
      (encProd encBits encBits) (fun w =>
        if w.1.1.2.2.length ≤ keyBound w.1.1.1.secParam then do
          let c ← ProbOracleComp.sample (E.encrypt w.1.1.1.secParam w.1.1.2.2 w.2)
          let _ ← List.take w.1.1.1.replyBound <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
              ((), aeIdealNetPort.query (Sum.inr (.deliverSend c)))
          pure (aeRealNetPort.reply (Sum.inr (some c)), w.1.1.2.2)
        else pure (aeRealNetPort.reply (Sum.inr none), w.1.1.2.2)) := by
  let encW := encProd (encProd encSimCall encBits) encBits
  let encP := encProd encBits encBits
  have hWSec : ComputableInPolyTime (fun w : (SimCall × List Bool) × List Bool => w.1.1.1.secParam)
      encW encUnary :=
    fp_simCall_sec.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hWKey : ComputableInPolyTime (fun w : (SimCall × List Bool) × List Bool => w.1.1.2.2)
      encW encBits :=
    fp_simCall_key.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hWRb : ComputableInPolyTime
      (fun w : (SimCall × List Bool) × List Bool => w.1.1.1.replyBound) encW encUnary :=
    fp_simCall_rb.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hKeyOk : ComputableInPolyTime
      (fun w : (SimCall × List Bool) × List Bool =>
        decide (w.1.1.2.2.length ≤ keyBound w.1.1.1.secParam)) encW encBool :=
    ComputableInPolyTime.unary_le.comp
      ((ComputableInPolyTime.length_bits.comp hWKey).prod (hkb.comp hWSec))
  have hEnc : IsOraclePPTOn (Operation := Unit) encW encBits
      (fun w => ProbOracleComp.sample (E.encrypt w.1.1.1.secParam w.1.1.2.2 w.2)) :=
    (E.encrypt_ppt.preprocess
      (hWSec.prod (hWKey.prod (ComputableInPolyTime.snd _ _)))).isOraclePPTOn
  have hDSReq : ComputableInPolyTime
      (fun u : ((SimCall × List Bool) × List Bool) × List Bool =>
        aeIdealNetPort.query (Sum.inr (.deliverSend u.2))) (encProd encW encBits) encBits :=
    ((ComputableInPolyTime.sumInr aePartyPort.query
        (encSum encUnit (encSum encBits (encProd encBits (encOption encBits))))).comp
      ((ComputableInPolyTime.sumInr encUnit _).comp
        ((ComputableInPolyTime.sumInl encBits _).comp
          (ComputableInPolyTime.snd encW encBits)))).of_enc_eq fun _ => by
        simp only [Function.comp_def, aeIdealNetPort, WordPort.sum, aeBackPort, encAEBackQ,
          encBits_apply]; rfl
  have hAfter : ComputableInPolyTime
      (fun v : (((SimCall × List Bool) × List Bool) × List Bool) × List Bool =>
        (aeRealNetPort.reply (Sum.inr (some v.1.2)), v.1.1.1.1.2.2))
      (encProd (encProd encW encBits) encBits) encP :=
    (computable_aeRealNetReplySome.comp
      ((ComputableInPolyTime.snd encW encBits).comp (ComputableInPolyTime.fst _ _))).prod
      (hWKey.comp ((ComputableInPolyTime.fst encW encBits).comp (ComputableInPolyTime.fst _ _)))
  have hQ2 : IsOraclePPTOn (Operation := Unit) (encProd encW encBits) encP
      (fun u => do
        let _ ← List.take u.1.1.1.1.replyBound <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), aeIdealNetPort.query (Sum.inr (.deliverSend u.2)))
        pure (aeRealNetPort.reply (Sum.inr (some u.2)), u.1.1.1.2.2)) :=
    ((IsOraclePPTOn.query_take () hDSReq
      (hWRb.comp (ComputableInPolyTime.fst encW encBits))).map_with
      (f := fun u _ => (aeRealNetPort.reply (Sum.inr (some u.2)), u.1.1.1.2.2)) hAfter).congr
      fun _ _ _ _ => by simp
  have hNo : IsOraclePPTOn (Operation := Unit) encW encP
      (fun w => pure (aeRealNetPort.reply (Sum.inr none), w.1.1.2.2)) :=
    ((ComputableInPolyTime.const (aeRealNetPort.reply (Sum.inr none))).prod hWKey).isPPTOn
      |>.isOraclePPTOn
  exact (IsOraclePPTOn.cond hKeyOk
    (hEnc.bind_with (second := fun w c => do
      let _ ← List.take w.1.1.1.replyBound <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), aeIdealNetPort.query (Sum.inr (.deliverSend c)))
      pure (aeRealNetPort.reply (Sum.inr (some c)), w.1.1.2.2)) hQ2) hNo).congr fun w _ _ _ => by
        by_cases h : w.1.1.2.2.length ≤ keyBound w.1.1.1.secParam <;> simp [h]

private theorem aeSimOf_deliverSend_isPPT (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (hkb : ComputableInPolyTime keyBound encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit) encSimCall (encProd encBits encBits)
      (simDeliverSendStep E keyBound) := by
  have hQ1 := IsOraclePPTOn.query_take ()
    (ComputableInPolyTime.const (aeIdealNetPort.query (Sum.inr .readPendingSend))) fp_simCall_rb
  have hNo : IsOraclePPTOn (Operation := Unit) (encProd encSimCall encBits)
      (encProd encBits encBits) (fun z => pure (aeRealNetPort.reply (Sum.inr none), z.1.2.2)) :=
    ((ComputableInPolyTime.const (aeRealNetPort.reply (Sum.inr none))).prod
      (fp_simCall_key.comp (ComputableInPolyTime.fst encSimCall encBits))).isPPTOn.isOraclePPTOn
  have hOpt := IsOraclePPTOn.optionElim
    (yes := fun (z : SimCall × List Bool) (m : List Bool) =>
      if z.1.2.2.length ≤ keyBound z.1.1.secParam then do
        let c ← ProbOracleComp.sample (E.encrypt z.1.1.secParam z.1.2.2 m)
        let _ ← List.take z.1.1.replyBound <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), aeIdealNetPort.query (Sum.inr (.deliverSend c)))
        pure (aeRealNetPort.reply (Sum.inr (some c)), z.1.2.2)
      else pure (aeRealNetPort.reply (Sum.inr none), z.1.2.2))
    computable_simExtractPending hNo (simDeliverSendEnc_isPPT E keyBound hkb)
  exact (hQ1.bind_with (second := fun x w =>
    (simExtractPending x.1.secParam w).elim (pure (aeRealNetPort.reply (Sum.inr none), x.2.2))
      fun m =>
        if x.2.2.length ≤ keyBound x.1.secParam then do
          let c ← ProbOracleComp.sample (E.encrypt x.1.secParam x.2.2 m)
          let _ ← List.take x.1.replyBound <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
              ((), aeIdealNetPort.query (Sum.inr (.deliverSend c)))
          pure (aeRealNetPort.reply (Sum.inr (some c)), x.2.2)
        else pure (aeRealNetPort.reply (Sum.inr none), x.2.2)) hOpt).congr fun _ _ _ _ => rfl

private theorem aeSimOf_deliverRecv_isPPT (E : SymmetricCipher) :
    IsOraclePPTOn (Operation := Unit) (encProd encSimCall encBits) (encProd encBits encBits)
      (simDeliverRecvStep E) := by
  have hM : ComputableInPolyTime
      (fun y : SimCall × List Bool =>
        if y.1.1.corrupted.Nonempty then decryptChecked E y.1.1.secParam y.1.2.2 y.2 else none)
      (encProd encSimCall encBits) (encOption encBits) :=
    fp_iteProp
      ((ComputableInPolyTime.of_finite (fun C : Finset (Fin 2) => decide C.Nonempty)).comp
        (fp_simCall_corr.comp (ComputableInPolyTime.fst _ _)))
      ((computable_decryptChecked E).comp
        ((fp_simCall_sec.comp (ComputableInPolyTime.fst _ _)).prod
          ((fp_simCall_key.comp (ComputableInPolyTime.fst _ _)).prod
            (ComputableInPolyTime.snd _ _))))
      (ComputableInPolyTime.const none)
  have hReq : ComputableInPolyTime
      (fun y : SimCall × List Bool =>
        aeIdealNetPort.query (Sum.inr (.deliverRecv y.2
          (if y.1.1.corrupted.Nonempty then decryptChecked E y.1.1.secParam y.1.2.2 y.2
            else none))))
      (encProd encSimCall encBits) encBits :=
    ((ComputableInPolyTime.sumInr aePartyPort.query
        (encSum encUnit (encSum encBits (encProd encBits (encOption encBits))))).comp
      ((ComputableInPolyTime.sumInr encUnit _).comp
        ((ComputableInPolyTime.sumInr encBits _).comp
          ((ComputableInPolyTime.snd _ _).prod hM)))).of_enc_eq fun _ => by
        simp only [Function.comp_def, aeIdealNetPort, WordPort.sum, aeBackPort, encAEBackQ,
          encBits_apply]; rfl
  have hPost : ComputableInPolyTime
      (fun z : (SimCall × List Bool) × List Bool => (aeRealNetPort.reply (Sum.inr none), z.1.1.2.2))
      (encProd (encProd encSimCall encBits) encBits) (encProd encBits encBits) :=
    (ComputableInPolyTime.const (aeRealNetPort.reply (Sum.inr none))).prod
      (fp_simCall_key.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  exact ((IsOraclePPTOn.query_take () hReq
    (fp_simCall_rb.comp (ComputableInPolyTime.fst encSimCall encBits))).map_with
    (f := fun y _ => (aeRealNetPort.reply (Sum.inr none), y.1.2.2)) hPost).congr
    fun _ _ _ _ => by simp [simDeliverRecvStep]

private theorem aeSimOf_getKey_isPPT (keyBound : ℕ → ℕ)
    (hkb : ComputableInPolyTime keyBound encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit) encSimCall (encProd encBits encBits)
      (simGetKeyStep keyBound) := by
  have hCond : ComputableInPolyTime
      (fun x : SimCall =>
        decide x.1.corrupted.Nonempty && decide (x.2.2.length ≤ keyBound x.1.secParam))
      encSimCall encBool :=
    ComputableInPolyTime.bool_and'
      ((ComputableInPolyTime.of_finite (fun C : Finset (Fin 2) => decide C.Nonempty)).comp
        fp_simCall_corr)
      (ComputableInPolyTime.unary_le.comp
        ((ComputableInPolyTime.length_bits.comp fp_simCall_key).prod (hkb.comp fp_simCall_sec)))
  have hRepNone : ComputableInPolyTime
      (fun x : SimCall => (aeRealNetPort.reply (Sum.inr none), x.2.2))
      encSimCall (encProd encBits encBits) :=
    (ComputableInPolyTime.const (aeRealNetPort.reply (Sum.inr none))).prod fp_simCall_key
  have hYes : ComputableInPolyTime
      (fun x : SimCall => (aeRealNetPort.reply (Sum.inr (some x.2.2)), x.2.2))
      encSimCall (encProd encBits encBits) :=
    (computable_aeRealNetReplySome.comp fp_simCall_key).prod fp_simCall_key
  exact ((ComputableInPolyTime.ite hCond hYes hRepNone).of_enc_eq (g := fun x : SimCall =>
    (aeRealNetPort.reply
      (Sum.inr (if decide x.1.corrupted.Nonempty && decide (x.2.2.length ≤ keyBound x.1.secParam)
        then some x.2.2 else none)), x.2.2)) fun x => by
    by_cases h : (decide x.1.corrupted.Nonempty && decide (x.2.2.length ≤ keyBound x.1.secParam))
      <;> simp [h, encProd_apply, encBits_apply]).isPPTOn.isOraclePPTOn

private theorem runWith_simDeliverSend_mOpt_eq {State : Type}
    (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s' : State)
    (p : PPTParam 2) (k : List Bool) (mOpt : Option (List Bool)) :
    ProbOracleComp.runWith oracle
      (mOpt.elim (pure (aeRealNetPort.reply (Sum.inr none), k)) fun m =>
        if k.length ≤ keyBound p.secParam then do
          let c ← ProbOracleComp.sample (E.encrypt p.secParam k m)
          let _ ← List.take p.replyBound <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
              ((), aeIdealNetPort.query (Sum.inr (.deliverSend c)))
          pure (aeRealNetPort.reply (Sum.inr (some c)), k)
        else pure (aeRealNetPort.reply (Sum.inr none), k)) s' =
      (ProbOracleComp.runWith oracle
        (ProbOracleComp.simulate ((WordInterface.net aeIdealNetPort).lowerQuery p.replyBound)
          (match mOpt with
          | some m =>
            if k.length ≤ keyBound p.secParam then do
              let c ← ProbOracleComp.sample (E.encrypt p.secParam k m)
              let _ ← ProbOracleComp.query (spec := netSpec _ _) (.inr (.deliverSend c))
              pure (.inr (some c), k)
            else pure (.inr none, k)
          | none => pure (.inr none, k))) s').map
        (Prod.map (fun result => (aeRealNetPort.reply result.1, result.2)) id) := by
  cases mOpt with
  | none =>
    simp only [Option.elim_none, WordInterface.net, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map, id_eq]
  | some m =>
    simp only [Option.elim_some]
    by_cases hk : k.length ≤ keyBound p.secParam
    · simp only [hk, ↓reduceIte, WordInterface.net, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
        WordInterface.lowerQuery, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
        PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def, Prod.map, id_eq]
    · simp only [hk, ↓reduceIte, WordInterface.net, ProbOracleComp.simulate_pure,
        ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map, id_eq]

private theorem runWith_simDeliverSendStep_eq {State : Type}
    (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s : State)
    (p : PPTParam 2) (req k : List Bool)
    (hq : aeRealNetPort.queryDecoder.decode req = .inr .deliverSend) :
    ProbOracleComp.runWith oracle (simDeliverSendStep E keyBound (p, ((), req), k)) s =
      ProbOracleComp.runWith oracle
        (wordHandle (aeSimOf E keyBound) (WordInterface.net aeIdealNetPort)
          (WordInterface.net aeRealNetPort) (fun _ _ => bitsWordCodec) p ((), req) k) s := by
  dsimp only [wordHandle, aeSimOf, bitsWordCodec, WordInterface.net, StateT.run]
  rw [hq]
  simp only [simDeliverSendStep, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery, map_bind, Functor.map_map,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    PMF.bind_map, Function.comp_def, Prod.map, id_eq]
  congr 1; funext ⟨w, s'⟩
  dsimp only [simExtractPending]
  rcases hdec : aeIdealNetPort.replyDecoder.decode (List.take p.replyBound w) with o | br
  · simp only [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map,
      id_eq]; rfl
  · rcases br with po | _
    · rcases po with _ | bp
      · simp only [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, PMF.pure_map,
          Prod.map, id_eq]; rfl
      · exact runWith_simDeliverSend_mOpt_eq E keyBound oracle s' p k _
    · simp only [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map,
        id_eq]; rfl

private theorem runWith_wordHandle_aeSimOf_eq {State : Type}
    (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s : State) (x : SimCall) :
    ProbOracleComp.runWith oracle
      ((aeRealNetPort.queryDecoder.decode x.2.1.2).elim
        (fun pi => simPartyStep (x, pi))
        (fun nq => match nq with
          | .deliverSend => simDeliverSendStep E keyBound x
          | .deliverRecv c => simDeliverRecvStep E (x, c)
          | .getKey => simGetKeyStep keyBound x)) s =
      ProbOracleComp.runWith oracle
        (wordHandle (aeSimOf E keyBound) (WordInterface.net aeIdealNetPort)
          (WordInterface.net aeRealNetPort) (fun _ _ => bitsWordCodec) x.1 x.2.1 x.2.2) s := by
  rcases x with ⟨p, ⟨⟨⟩, req⟩, k⟩
  cases hq : aeRealNetPort.queryDecoder.decode req with
  | inl pi =>
    dsimp only [wordHandle, aeSimOf, bitsWordCodec, WordInterface.net, StateT.run]; rw [hq]
    simp only [Sum.elim_inl, simPartyStep, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery, map_bind, Functor.map_map,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      PMF.bind_map, Function.comp_def, Prod.map, id_eq]
    congr 1; funext ⟨w, s'⟩
    rcases aeIdealNetPort.replyDecoder.decode (List.take p.replyBound w) with o | br <;>
      · simp only [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, PMF.pure_map,
          Prod.map, id_eq]; rfl
  | inr nq => cases nq with
    | deliverSend => exact runWith_simDeliverSendStep_eq E keyBound oracle s p req k hq
    | deliverRecv c =>
      dsimp only [wordHandle, aeSimOf, bitsWordCodec, WordInterface.net, StateT.run]; rw [hq]
      simp only [Sum.elim_inr, simDeliverRecvStep, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
        WordInterface.lowerQuery, map_bind, Functor.map_map, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
        PMF.bind_map, PMF.pure_map, Function.comp_def, Prod.map, id_eq]; rfl
    | getKey =>
      dsimp only [wordHandle, aeSimOf, bitsWordCodec, WordInterface.net, StateT.run]; rw [hq]
      simp only [Sum.elim_inr, simGetKeyStep, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_pure, map_pure, ProbOracleComp.runWith_pure, id_eq]
      by_cases h1 : p.corrupted.Nonempty <;> by_cases h2 : k.length ≤ keyBound p.secParam <;>
        · simp only [h1, h2, decide_true, decide_false, Bool.and_true, Bool.and_false, ↓reduceIte]
          rfl

private theorem aeSimOf_handler_isPPT (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (hkb : ComputableInPolyTime keyBound encUnary encUnary) :
    IsOraclePPTOn (Operation := (WordInterface.net aeIdealNetPort).Channel) encSimCall
      (encProd encBits encBits)
      (fun x => wordHandle (aeSimOf E keyBound) (WordInterface.net aeIdealNetPort)
        (WordInterface.net aeRealNetPort) (fun _ _ => bitsWordCodec) x.1 x.2.1 x.2.2) := by
  have hDec : ComputableInPolyTime
      (fun x : SimCall => aeRealNetPort.queryDecoder.decode x.2.1.2)
      encSimCall (encSum aePartyPort.query encAENetQ) :=
    (aeRealNetPort.queryDecoder.computableInPolyTime.comp fp_simCall_req).of_enc_eq fun _ => by
      simp [aeRealNetPort, WordPort.sum, aeNetPort]
  have hRaw : ComputableInPolyTime
      (fun y : SimCall × AENetQ =>
        match y.2 with
        | .deliverSend => Sum.inl ()
        | .deliverRecv c => Sum.inr (Sum.inl c)
        | .getKey => Sum.inr (Sum.inr ()))
      (encProd encSimCall encAENetQ) (encSum encUnit (encSum encBits encUnit)) :=
    (ComputableInPolyTime.snd encSimCall encAENetQ).of_enc_eq fun y => by cases y.2 <;> rfl
  have hTail := IsOraclePPTOn.sumElim
    (left := fun (t : (SimCall × AENetQ) × (List Bool ⊕ Unit)) c =>
      simDeliverRecvStep E (t.1.1, c))
    (right := fun (t : (SimCall × AENetQ) × (List Bool ⊕ Unit)) (_ : Unit) =>
      simGetKeyStep keyBound t.1.1)
    (ComputableInPolyTime.snd (encProd encSimCall encAENetQ) (encSum encBits encUnit))
    ((aeSimOf_deliverRecv_isPPT E).preprocess
      ((((ComputableInPolyTime.fst encSimCall encAENetQ).comp
        (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _)))
    ((aeSimOf_getKey_isPPT keyBound hkb).preprocess
      (((ComputableInPolyTime.fst encSimCall encAENetQ).comp
        (ComputableInPolyTime.fst _ _)).comp (ComputableInPolyTime.fst _ _)))
  have hNet : IsOraclePPTOn (Operation := Unit) (encProd encSimCall encAENetQ)
      (encProd encBits encBits)
      (fun y => match y.2 with
        | .deliverSend => simDeliverSendStep E keyBound y.1
        | .deliverRecv c => simDeliverRecvStep E (y.1, c)
        | .getKey => simGetKeyStep keyBound y.1) :=
    (IsOraclePPTOn.sumElim
      (left := fun (y : SimCall × AENetQ) (_ : Unit) => simDeliverSendStep E keyBound y.1)
      (right := fun (y : SimCall × AENetQ) (r : List Bool ⊕ Unit) =>
        r.elim (fun c => simDeliverRecvStep E (y.1, c)) (fun _ => simGetKeyStep keyBound y.1))
      hRaw ((aeSimOf_deliverSend_isPPT E keyBound hkb).preprocess
        ((ComputableInPolyTime.fst encSimCall encAENetQ).comp (ComputableInPolyTime.fst _ _)))
      hTail).congr fun y _ _ _ => by cases y.2 <;> rfl
  exact (IsOraclePPTOn.sumElim
    (left := fun x pi => simPartyStep (x, pi))
    (right := fun x nq => match nq with
      | .deliverSend => simDeliverSendStep E keyBound x
      | .deliverRecv c => simDeliverRecvStep E (x, c)
      | .getKey => simGetKeyStep keyBound x)
    hDec aeSimOf_party_isPPT hNet).congr fun x _ oracle s =>
      runWith_wordHandle_aeSimOf_eq E keyBound oracle s x

private theorem aeSimOf_isPPT (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (hkb : ComputableInPolyTime keyBound encUnary encUnary) :
    Machine.IsPPTFamily (aeSimOf E keyBound)
      (WordInterface.net aeIdealNetPort) (WordInterface.net aeRealNetPort) := by
  refine ⟨{
    codec := fun _ _ => bitsWordCodec
    init := (E.keyGen_ppt.preprocess (by fun_prop : ComputableInPolyTime
      (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encUnary)).congr fun p => by
      change (E.keyGen p.secParam).eval = ProbComp.eval (encBits <$> E.keyGen p.secParam)
      rw [ProbComp.eval_map, show (⇑encBits : List Bool → List Bool) = id from funext encBits_apply,
        PMF.map_id]
    handle := aeSimOf_handler_isPPT E keyBound hkb
    normalize := ComputableInPolyTime.snd (encPPTParam 2) encBits
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := ?_ }⟩
  intro p request k result hres
  rcases request with ⟨⟨⟩, req⟩
  dsimp only [wordHandle] at hres
  rw [OracleComp.mem_supportWith_map_iff] at hres
  obtain ⟨y, hy, rfl⟩ := hres
  have hEq := aeSimOf_state_eq E keyBound p (aeRealNetPort.queryDecoder.decode req) k hy
  simp [bitsWordCodec, hEq]

/-- Canonical ideal simulator `aeSim E` is strict-PPT in this library's word-port UC model. -/
theorem aeSim_isPPT (E : SymmetricCipher) :
    Machine.IsPPTFamily (aeSim E)
      (WordInterface.net aeIdealNetPort) (WordInterface.net aeRealNetPort) :=
  aeSimOf_isPPT E (keyLenBound E) (computable_keyLenBound E)

private theorem aeSimOf_deliverSend_mOpt_reply_le (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (ce de : ℕ)
    (hce : ∀ a c, c ∈ (E.encrypt a.1 a.2.1 a.2.2).eval.support →
      (encBits c).length ≤ ce * ((encProd encUnary (encProd encBits encBits) a).length + 1) ^ de)
    (p : PPTParam 2) (k : List Bool) (B : ℕ)
    (hB : ce * (2 * p.secParam + 2 * keyBound p.secParam + p.secParam + 4) ^ de + 4 ≤ B)
    (mOpt : Option (List Bool)) (hm : ∀ m, mOpt = some m → m.length = p.secParam)
    (x : RoutedNetR AEOutput AENetR × List Bool)
    (hx : x ∈ OracleComp.support
      (ProbOracleComp.simulate ((WordInterface.net aeIdealNetPort).lowerQuery p.replyBound)
        (match mOpt with
        | some m =>
          if k.length ≤ keyBound p.secParam then do
            let c ← ProbOracleComp.sample (E.encrypt p.secParam k m)
            let _ ← ProbOracleComp.query (spec := netSpec _ _) (.inr (.deliverSend c))
            pure (.inr (some c), k)
          else pure (.inr none, k)
        | none => pure (.inr none, k)))) :
    ((WordInterface.net aeRealNetPort).reply (.inr .deliverSend) x.1).length ≤ B := by
  have hnone : ((WordInterface.net aeRealNetPort).reply (.inr .deliverSend) (.inr none)).length ≤
      B := by
    simp only [WordInterface.net, aeRealNetPort, WordPort.sum, aeNetPort, encSum_inr,
      encOption_none, List.length_cons, List.length_nil]; omega
  cases mOpt with
  | none =>
    simp only [ProbOracleComp.simulate_pure] at hx
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx; exact hnone
  | some m =>
    have hmlen : m.length = p.secParam := hm m rfl
    split_ifs at hx with hk
    · simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure] at hx
      obtain ⟨c, hc, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
      obtain ⟨_, _, hx''⟩ := OracleComp.mem_supportWith_bind_iff.mp hx'
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx''
      change c ∈ OracleComp.support (ProbOracleComp.sample (E.encrypt p.secParam k m)) at hc
      rw [ProbOracleComp.support_sample] at hc
      have hclen := hce (p.secParam, k, m) c hc
      simp only [encBits_apply, length_encProd, encUnary_apply, List.length_replicate,
        hmlen] at hclen
      have hle : c.length ≤
          ce * (2 * p.secParam + 2 * keyBound p.secParam + p.secParam + 4) ^ de :=
        hclen.trans (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (by omega) de))
      simp only [WordInterface.net, aeRealNetPort, WordPort.sum, aeNetPort, encSum_inr,
        encOption_some, encBits_apply, List.length_cons]; omega
    · simp only [ProbOracleComp.simulate_pure] at hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx; exact hnone

private theorem aeSimOf_deliverSend_reply_le (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (ce de : ℕ)
    (hce : ∀ a c, c ∈ (E.encrypt a.1 a.2.1 a.2.2).eval.support →
      (encBits c).length ≤ ce * ((encProd encUnary (encProd encBits encBits) a).length + 1) ^ de)
    (p : PPTParam 2) (k : List Bool) (B : ℕ)
    (hB : ce * (2 * p.secParam + 2 * keyBound p.secParam + p.secParam + 4) ^ de + 4 ≤ B)
    (x : RoutedNetR AEOutput AENetR × List Bool)
    (hx : x ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net aeIdealNetPort) p.replyBound
        (((aeSimOf E keyBound p.secParam p.corrupted).handle (.inr .deliverSend)).run k))) :
    ((WordInterface.net aeRealNetPort).reply (.inr .deliverSend) x.1).length ≤ B := by
  have hnone : ((WordInterface.net aeRealNetPort).reply (.inr .deliverSend) (.inr none)).length ≤
      B := by
    simp only [WordInterface.net, aeRealNetPort, WordPort.sum, aeNetPort, encSum_inr,
      encOption_none, List.length_cons, List.length_nil]; omega
  dsimp only [aeSimOf, StateT.run] at hx
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query] at hx
  obtain ⟨r, _, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
  cases r with
  | inl _ =>
    simp only [ProbOracleComp.simulate_pure] at hx'
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'; exact hnone
  | inr br => cases br with
    | ack =>
      simp only [ProbOracleComp.simulate_pure] at hx'
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'; exact hnone
    | pendingSend po => cases po with
      | none =>
        simp only [ProbOracleComp.simulate_pure] at hx'
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'; exact hnone
      | some bp =>
        refine aeSimOf_deliverSend_mOpt_reply_le E keyBound ce de hce p k B hB _ ?_ x hx'
        intro m hm
        cases bp with
        | leakage len =>
          by_cases h : (len == p.secParam) = true
          · simp only [h, ↓reduceIte, Option.some.injEq] at hm; subst hm; simp
          · simp only [h, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hm
        | plaintext m' =>
          by_cases h : (m'.length == p.secParam) = true
          · simp only [h, ↓reduceIte, Option.some.injEq] at hm; subst hm; exact beq_iff_eq.mp h
          · simp only [h, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hm

private theorem aeSimOf_reply_le (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (bTake : PPTParam 2 → ℕ)
    (hbTake : ∀ (p : PPTParam 2) (q : RoutedNetQ 2 AEInput AEBackQ) (w : List Bool),
      ((WordInterface.net aeIdealNetPort).reply q
        ((WordInterface.net aeIdealNetPort).decodeReply q (List.take p.replyBound w))).length ≤
          bTake p)
    (ce de : ℕ)
    (hce : ∀ a c, c ∈ (E.encrypt a.1 a.2.1 a.2.2).eval.support →
      (encBits c).length ≤ ce * ((encProd encUnary (encProd encBits encBits) a).length + 1) ^ de)
    (p : PPTParam 2) (q : RoutedNetQ 2 AEInput AENetQ) (k : List Bool)
    (x : RoutedNetR AEOutput AENetR × List Bool)
    (hx : x ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net aeIdealNetPort) p.replyBound
        (((aeSimOf E keyBound p.secParam p.corrupted).handle q).run k))) :
    ((WordInterface.net aeRealNetPort).reply q x.1).length ≤
      bTake p + ce * (2 * p.secParam + 2 * keyBound p.secParam + p.secParam + 4) ^ de +
        keyBound p.secParam + 4 := by
  cases q with
  | inl pi =>
    dsimp only [aeSimOf, StateT.run] at hx
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.net] at hx
    obtain ⟨r, hr, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
    obtain ⟨t, ht, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    obtain ⟨w, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp ht
    cases hr' : aeIdealNetPort.replyDecoder.decode (List.take p.replyBound w) with
    | inl o =>
      simp only [hr', ProbOracleComp.simulate_pure] at hx'
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
      have h1 := hbTake p (.inl pi) w
      dsimp only [WordInterface.net] at h1; rw [hr'] at h1
      simp only [WordInterface.net, aeIdealNetPort, aeRealNetPort, WordPort.sum,
        encSum_inl, List.length_cons] at h1 ⊢; omega
    | inr _ =>
      simp only [hr', ProbOracleComp.simulate_pure] at hx'
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
      simp only [WordInterface.net, aeRealNetPort, WordPort.sum, aePartyPort, WordPort.party,
        encSum_inl, encOption_none, List.length_cons, List.length_nil]; omega
  | inr nq => cases nq with
    | deliverSend =>
      exact aeSimOf_deliverSend_reply_le E keyBound ce de hce p k _ (by omega) x hx
    | deliverRecv _ =>
      dsimp only [aeSimOf, StateT.run] at hx
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure] at hx
      obtain ⟨_, _, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx'
      simp only [WordInterface.net, aeRealNetPort, WordPort.sum, aeNetPort, encSum_inr,
        encOption_none, List.length_cons, List.length_nil]; omega
    | getKey =>
      dsimp only [aeSimOf, StateT.run] at hx
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure] at hx
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
      simp only [WordInterface.net, aeRealNetPort, WordPort.sum, aeNetPort, encSum_inr,
        List.length_cons]
      split_ifs with h
      · have hk : k.length ≤ keyBound p.secParam := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
        simp only [encOption_some, encBits_apply, List.length_cons]; omega
      · simp only [encOption_none, List.length_nil]; omega

private theorem aeSimOf_isReplyBounded (E : SymmetricCipher) (keyBound : ℕ → ℕ)
    (hkb : ComputableInPolyTime keyBound encUnary encUnary) :
    Machine.IsReplyBounded (aeSimOf E keyBound)
      (WordInterface.net aeIdealNetPort) (WordInterface.net aeRealNetPort) := by
  obtain ⟨bTake, hbTake_poly, hbTake⟩ :=
    WordInterface.exists_polyBounded_reply_take (n := 2) (WordInterface.net aeIdealNetPort)
  obtain ⟨ce, de, hce⟩ := E.encrypt_ppt.length_le
  have hsec : PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length) (·.secParam) := by
    simpa only [encUnary_apply, List.length_replicate] using
      (by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam)
        (encPPTParam 2) encUnary).polyBounded_length
  have hkb_poly : PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length)
      (fun p => keyBound p.secParam) := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using
      (hkb.comp (by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam)
        (encPPTParam 2) encUnary)).polyBounded_length
  let bound : PPTParam 2 → ℕ := fun p =>
    bTake p + ce * (2 * p.secParam + 2 * keyBound p.secParam + p.secParam + 4) ^ de +
      keyBound p.secParam + 4
  have hInner : PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length)
      (fun p => 2 * p.secParam + 2 * keyBound p.secParam + p.secParam + 4) :=
    ((((PolyBounded.const 2).mul hsec).add ((PolyBounded.const 2).mul hkb_poly)).add hsec).add
      (PolyBounded.const 4)
  exact ⟨bound,
    ((hbTake_poly.add ((PolyBounded.const ce).mul (hInner.pow de))).add hkb_poly).add
      (PolyBounded.const 4),
    fun p q k x hx => aeSimOf_reply_le E keyBound bTake hbTake ce de hce p q k x hx⟩

/-- Canonical ideal simulator `aeSim E` is globally reply-bounded. -/
theorem aeSim_isReplyBounded (E : SymmetricCipher) :
    Machine.IsReplyBounded (aeSim E)
      (WordInterface.net aeIdealNetPort) (WordInterface.net aeRealNetPort) :=
  aeSimOf_isReplyBounded E (keyLenBound E) (computable_keyLenBound E)

/-- Black-box strict-PPT closure: composing any strict-PPT adversary `A` with `aeSim E` yields a
strict-PPT ideal simulator in this library's word-port UC model. -/
theorem compSim_aeSim_isPPT {Q R : Type} (E : SymmetricCipher) (control : WordPort Q R)
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    (hA : A.IsPPT aeRealNetPort control) :
    (compSim (aeSim E) A).IsPPT aeIdealNetPort control := by
  rcases hA with ⟨a⟩; rcases aeSim_isPPT E with ⟨d⟩
  exact a.isPPT_comp_of_replyBounded_nongrowing d (aeSim_isReplyBounded E)
    (fun p q k y hy => by simp [aeSimOf_state_eq E (keyLenBound E) p q k hy])

end Cslib.Crypto.Protocols.UC
