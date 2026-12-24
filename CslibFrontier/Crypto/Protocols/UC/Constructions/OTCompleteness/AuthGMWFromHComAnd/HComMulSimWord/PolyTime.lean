/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.Core
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.PurePolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Strict Oracle-PPT Handler Certificate for `hComMulSimWord`

Proves that one activation of the word-state straight-line simulator `hComMulSimWord cap`
(`HComMulSimWord.Core`, #1212), lowered over `hcomMulIdealNetPort` and decoding its queries and
state through `hcomMulRealNetPort` and `hcomMulSimWordStateDecoder`, is uniform strict oracle PPT
(`isOraclePPTOn_hComMulSimWord_wordHandle`). Pure helper certificates are imported from
`HComMulSimWord.PurePolyTime`; the top-level `PPTCertificate` and composition theorems are
assembled in `HComMulSimWord.lean`.

## Main results

* `Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal.isOraclePPTOn_hComMulSimWord_wordHandle`:
  the lowered `hComMulSimWord cap` handler is uniform strict oracle PPT for every `cap : ℕ → ℕ`
  computable in polynomial time from unary `κ` to binary `encNat`.

## Scope and guarantees

Operates inside the two-party static-corruption pull-based word-port UC model (`WordInterface.lean`
and `PPT.lean`); no equivalence with [Canetti2020] interactive Turing machines is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal

open Turing.MultiTapeTM Cslib.Probability Cslib.BitString

attribute [local instance] finite_openPoll finite_otBackdoor

attribute [local fun_prop]
  cpt_fin2_eq0 cpt_fin2_opp cpt_fin2_mem cpt_fin2_notMem
  cpt_hcomAnd_stepInput cpt_hcomAnd_stepBackdoor
  cpt_hcom2_bank cpt_mulCheckReps_u cpt_mulOTLen_u cpt_mulCheckReps_b cpt_mulOTLen_b
  cpt_mulSlotStride_b cpt_slotR cpt_slotMaskR cpt_slotMaskU cpt_slotChoiceC cpt_slotRecvV
  cpt_linD cpt_linE cpt_linCheckU cpt_linCheckV cpt_mulSpec_inBounds cpt_reqGet cpt_toAnd?
  cpt_classifyOpen cpt_classifyOT cpt_extractMulReq cpt_extractHComBack cpt_checkLoopToPoll
  cpt_finish1Poll cpt_deriveV cpt_deriveA? cpt_extractShare1 cpt_extractShare0 cpt_allLookupTrue
  cpt_allContainsPair computable_hcomAndWord_setBankOpened cpt_andSlotIsIdle cpt_andSlotIsVerified
  cpt_commitZerosRangeWord cpt_pollRangeWord cpt_setOpenedPairWord cpt_verifyB2SimWord
  cpt_check1Outcome cpt_check2Outcome cpt_ot_recvOut cpt_ot_stepIn cpt_ot_stepBack
  cpt_populateP1ChoicesWord cpt_sub1LazyGuard cpt_simStartOT0Pure cpt_otInput_choose
  WordPort.lowerWith_pure

/-! ### Context encodings and shared oracle-PPT combinators -/

private abbrev idealIf := WordInterface.net hcomMulIdealNetPort

private abbrev OPPT {α β : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool)
    (f : α → FunctionOracleComp Unit β) := IsOraclePPTOn ea eb f

private abbrev low {α : Type} (b : ℕ) (p : ProbOracleComp HComMulIdealNetSpec α) :
    FunctionOracleComp Unit α := ProbOracleComp.lowerWith idealIf b p

private structure SimCtx where
  param : PPTParam 2
  state : HComMulSimWordState

noncomputable section

private abbrev encP : PPTParam 2 ↪ List Bool := encPPTParam 2

private enc_structure encSimCtx : SimCtx where
  param : encP,
  state : encHComMulSimWordState

private abbrev encCtxN : SimCtx × ℕ ↪ List Bool := encProd encSimCtx encNat
private abbrev encCtxNN : SimCtx × (ℕ × ℕ) ↪ List Bool := encProd encSimCtx (encProd encNat encNat)
private abbrev encCtxNNB : SimCtx × (ℕ × ℕ × List Bool) ↪ List Bool :=
  encProd encSimCtx (encProd encNat (encProd encNat encBits))
private abbrev encCtxF : SimCtx × Fin 2 ↪ List Bool := encProd encSimCtx (encFinEnum (Fin 2))
private abbrev encRealOut :
    RoutedNetR HComMulOutput HComMulCompNetR × HComMulSimWordState ↪ List Bool :=
  encProd hcomMulRealNetPort.reply encHComMulSimWordState

end

attribute [local fun_prop] encSimCtx_param_polyTime encSimCtx_state_polyTime encSimCtx_mk_polyTime

private abbrev encSub0R : RoutedNetR HComAndOutput (Option HComAndOutput) ↪ List Bool :=
  encSum (encSilentOption encHComAndOutput) (encSilentOption encHComAndOutput)

private abbrev encSub1R : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply ↪ List Bool :=
  encSum (encSilentOption encOTBitsOutput) fotBoolBackPort.reply

private abbrev encSub0Out := encProd encSub0R encHComMulSimWordState
private abbrev encSub1Out := encProd encSub1R encHComMulSimWordState
private abbrev encNetOut := encProd encMulNetR encHComMulSimWordState

@[local fun_prop]
private theorem cpt_bits_len_eq {γ : Type} {eg : γ ↪ List Bool}
    {xs : γ → List Bool} {k : γ → ℕ}
    (hxs : ComputableInPolyTime xs eg encBits) (hk : ComputableInPolyTime k eg encUnary) :
    ComputableInPolyTime (fun x => decide ((xs x).length = k x)) eg encBool :=
  (ComputableInPolyTime.beq (ComputableInPolyTime.length_bits_comp hxs) hk).of_enc_eq fun x =>
    congrArg encBool (Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, beq_iff_eq]))

@[local fun_prop]
private theorem cpt_bits_replicate_false {γ : Type} {eg : γ ↪ List Bool} {k : γ → ℕ}
    (hk : ComputableInPolyTime k eg encUnary) :
    ComputableInPolyTime (fun x => List.replicate (k x) false) eg encBits :=
  (ComputableInPolyTime.bitsReplicate false).comp hk

@[local fun_prop]
private theorem cpt_opt_bind_toAnd? {γ : Type} {eg : γ ↪ List Bool}
    {o : γ → Option HComMulOutput}
    (ho : ComputableInPolyTime o eg (encSilentOption encHComMulOutput)) :
    ComputableInPolyTime (fun x => (o x).bind HComMulOutput.toAnd?) eg
      (encSilentOption encHComAndOutput) :=
  (ComputableInPolyTime.optionElimWithInput ho (.const none)
    (cpt_toAnd?.comp (.snd _ _))).of_enc_eq fun x => by cases o x <;> rfl

@[local fun_prop]
private theorem cpt_opt_map_deriveV {γ : Type} {eg : γ ↪ List Bool}
    {K : γ → ℕ} {v0 c' : γ → Bool} {o : γ → Option ChalTriple}
    (hK : ComputableInPolyTime K eg encUnary) (hv0 : ComputableInPolyTime v0 eg encBool)
    (hc' : ComputableInPolyTime c' eg encBool)
    (ho : ComputableInPolyTime o eg (encSilentOption encChalTriple)) :
    ComputableInPolyTime (fun x => (o x).map (deriveV (K x) (v0 x) (c' x))) eg
      (encSilentOption encBits) :=
  (ComputableInPolyTime.optionElimWithInput
    (body := fun x tr => some (deriveV (K x) (v0 x) (c' x) tr))
    ho (.const none)
    (by realize_ppt : ComputableInPolyTime
      (fun p : γ × ChalTriple => some (deriveV (K p.1) (v0 p.1) (c' p.1) p.2))
      (encProd eg encChalTriple) (encSilentOption encBits))).of_enc_eq fun x => by
    cases o x <;> rfl

@[local fun_prop]
private theorem cpt_otBack_eq_deliver {γ : Type} {eg : γ ↪ List Bool}
    {q : γ → OTBackdoor} (hq : ComputableInPolyTime q eg fotBoolBackPort.query) :
    ComputableInPolyTime (fun x => q x == OTBackdoor.deliver) eg encBool :=
  (ComputableInPolyTime.of_finite (fun a : OTBackdoor => a == .deliver)).comp hq

private theorem isPPTOn_uniformBits {α : Type} {ea : α ↪ List Bool} {k : α → ℕ}
    (hk : ComputableInPolyTime k ea encUnary) :
    IsPPTOn ea encBits (fun a => uniformBits (k a)) :=
  ((isPPTOn_uniform_bool ea).replicate_bool hk).congr fun a => by
    rw [ProbComp.eval_replicate, ProbComp.eval_uniform, Probability.PMF.pi_uniformOfFintype,
      eval_uniformBits, uniformList]

private theorem isPPTOn_unifBool {α : Type} (ea : α ↪ List Bool) :
    IsPPTOn ea encBool (fun _ => unifBool) :=
  (isPPTOn_uniform_bool ea).congr fun _ => by
    rw [ProbComp.eval_uniform, eval_unifBool]

private theorem oppt_opt {α β γ : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {ec : γ ↪ List Bool} {lim : α → ℕ} {opt : α → Option β}
    {onNone : α → ProbOracleComp HComMulIdealNetSpec γ}
    {onSome : α → β → ProbOracleComp HComMulIdealNetSpec γ}
    (hopt : ComputableInPolyTime opt ea (encSilentOption eb))
    (hNone : OPPT ea ec fun a => low (lim a) (onNone a))
    (hSome : OPPT (encProd ea eb) ec fun p => low (lim p.1) (onSome p.1 p.2)) :
    OPPT ea ec fun a => low (lim a) ((opt a).elim (onNone a) (onSome a)) :=
  (IsOraclePPTOn.optionElim hopt hNone hSome).of_eq fun a => by cases opt a <;> rfl

private theorem oppt_opt2 {α β₁ β₂ γ : Type} {ea : α ↪ List Bool} {eb₁ : β₁ ↪ List Bool}
    {eb₂ : β₂ ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}
    {o₁ : α → Option β₁} {o₂ : α → Option β₂}
    {onNone : α → ProbOracleComp HComMulIdealNetSpec γ}
    {onSome : α → β₁ → β₂ → ProbOracleComp HComMulIdealNetSpec γ}
    (ho₁ : ComputableInPolyTime o₁ ea (encSilentOption eb₁))
    (ho₂ : ComputableInPolyTime o₂ ea (encSilentOption eb₂))
    (hNone : OPPT ea ec fun a => low (lim a) (onNone a))
    (hSome : OPPT (encProd ea (encProd eb₁ eb₂)) ec fun p =>
      low (lim p.1) (onSome p.1 p.2.1 p.2.2)) :
    OPPT ea ec fun a =>
      low (lim a) ((o₁ a).elim (onNone a) fun v₁ => (o₂ a).elim (onNone a) (onSome a v₁)) :=
  oppt_opt ho₁ hNone (oppt_opt (ho₂.comp (.fst _ _)) (hNone.preprocess (.fst _ _))
    (hSome.preprocess (show ComputableInPolyTime
      (fun q : (α × β₁) × β₂ => (q.1.1, (q.1.2, q.2)))
      (encProd (encProd ea eb₁) eb₂) (encProd ea (encProd eb₁ eb₂)) by realize_ppt)))

private theorem oppt_opt3 {α β₁ β₂ β₃ γ : Type} {ea : α ↪ List Bool} {eb₁ : β₁ ↪ List Bool}
    {eb₂ : β₂ ↪ List Bool} {eb₃ : β₃ ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}
    {o₁ : α → Option β₁} {o₂ : α → Option β₂} {o₃ : α → Option β₃}
    {onNone : α → ProbOracleComp HComMulIdealNetSpec γ}
    {onSome : α → β₁ → β₂ → β₃ → ProbOracleComp HComMulIdealNetSpec γ}
    (ho₁ : ComputableInPolyTime o₁ ea (encSilentOption eb₁))
    (ho₂ : ComputableInPolyTime o₂ ea (encSilentOption eb₂))
    (ho₃ : ComputableInPolyTime o₃ ea (encSilentOption eb₃))
    (hNone : OPPT ea ec fun a => low (lim a) (onNone a))
    (hSome : OPPT (encProd ea (encProd eb₁ (encProd eb₂ eb₃))) ec fun p =>
      low (lim p.1) (onSome p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    OPPT ea ec fun a =>
      low (lim a) ((o₁ a).elim (onNone a) fun v₁ =>
        (o₂ a).elim (onNone a) fun v₂ => (o₃ a).elim (onNone a) (onSome a v₁ v₂)) :=
  oppt_opt2 ho₁ ho₂ hNone (oppt_opt (ho₃.comp (.fst _ _)) (hNone.preprocess (.fst _ _))
    (hSome.preprocess (show ComputableInPolyTime
      (fun q : (α × (β₁ × β₂)) × β₃ => (q.1.1, (q.1.2.1, (q.1.2.2, q.2))))
      (encProd (encProd ea (encProd eb₁ eb₂)) eb₃)
      (encProd ea (encProd eb₁ (encProd eb₂ eb₃))) by realize_ppt)))

private theorem oppt_poll {α γ : Type} {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    {lim : α → ℕ} {tag : α → OpenPoll}
    (k : OpenPoll → α → ProbOracleComp HComMulIdealNetSpec γ)
    (htag : ComputableInPolyTime tag ea encOpenPoll)
    (hk : ∀ t, OPPT ea ec fun a => low (lim a) (k t a)) :
    OPPT ea ec fun a => low (lim a) (k (tag a) a) :=
  IsOraclePPTOn.finite_cases (tagEncoding := encOpenPoll) (tag := tag)
    (branch := fun t a => low (lim a) (k t a)) htag hk

private theorem oppt_poll_eq {α γ : Type} {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    {lim : α → ℕ} {tag : α → OpenPoll}
    {f w ab : α → ProbOracleComp HComMulIdealNetSpec γ}
    {op : Bool → α → ProbOracleComp HComMulIdealNetSpec γ}
    (heq : ∀ a t, tag a = t →
      (match t with | .waiting => w a | .opened b => op b a | .aborted => ab a) = f a)
    (htag : ComputableInPolyTime tag ea encOpenPoll)
    (hw : OPPT ea ec fun a => low (lim a) (w a))
    (hop : ∀ b, OPPT ea ec fun a => low (lim a) (op b a))
    (hab : OPPT ea ec fun a => low (lim a) (ab a)) :
    OPPT ea ec fun a => low (lim a) (f a) :=
  (oppt_poll (fun t a => match t with
      | .waiting => w a | .opened b => op b a | .aborted => ab a) htag fun t => by
    cases t with
    | waiting => exact hw
    | opened b => exact hop b
    | aborted => exact hab).of_eq fun a => congrArg (low (lim a)) (heq a (tag a) rfl)

private theorem oppt_then {α β γ : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {ec : γ ↪ List Bool} {lim : α → ℕ}
    {p : α → ProbOracleComp HComMulIdealNetSpec β}
    {k : α → ProbOracleComp HComMulIdealNetSpec γ}
    (hp : OPPT ea eb fun a => low (lim a) (p a))
    (hk : OPPT ea ec fun a => low (lim a) (k a)) :
    OPPT ea ec fun a => low (lim a) (p a >>= fun _ => k a) :=
  hcomMulIdealNetPort.lowerWith_bind hp (hk.preprocess (.fst _ _))

private theorem oppt_map {α β γ : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {ec : γ ↪ List Bool} {lim : α → ℕ} {f : β → γ}
    {p : α → ProbOracleComp HComMulIdealNetSpec β}
    (hp : OPPT ea eb fun a => low (lim a) (p a))
    (hf : ComputableInPolyTime f eb ec) :
    OPPT ea ec fun a => low (lim a) (f <$> p a) :=
  (hcomMulIdealNetPort.lowerWith_bind hp
    (hcomMulIdealNetPort.lowerWith_pure (hf.comp (.snd _ _)))).of_eq fun _ => by
    rw [map_eq_pure_bind]

private theorem oppt_sampleOrPure {α : Type} {ea : α ↪ List Bool}
    {lim K : α → ℕ} {o : α → Option (List Bool)}
    (hK : ComputableInPolyTime K ea encUnary)
    (ho : ComputableInPolyTime o ea (encSilentOption encBits)) :
    OPPT ea encBits fun a => low (lim a) (sampleOrPure (K a) (o a)) :=
  (oppt_opt ho (hcomMulIdealNetPort.lowerWith_sample (isPPTOn_uniformBits hK))
    (hcomMulIdealNetPort.lowerWith_pure (.snd _ _))).of_eq fun a => by cases o a <;> rfl

private theorem oppt_qIdealParty {α : Type} {ea : α ↪ List Bool}
    {lim : α → ℕ} {i : α → Fin 2} {x : α → HComMulInput}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hi : ComputableInPolyTime i ea (encFinEnum (Fin 2)))
    (hx : ComputableInPolyTime x ea encHComMulInput) :
    OPPT ea (encSilentOption encHComMulOutput) fun a =>
      low (lim a) (qIdealParty (i a) (x a)) := by
  have hq : ComputableInPolyTime
      (fun a => (Sum.inl (i a, x a) : RoutedNetQ 2 HComMulInput HComMulBackdoor))
      ea hcomMulIdealNetPort.query := by realize_ppt
  have hpost : ComputableInPolyTime
      (fun r : RoutedNetR HComMulOutput HComMulBackR =>
        Sum.elim id (fun _ => (none : Option HComMulOutput)) r)
      hcomMulIdealNetPort.reply (encSilentOption encHComMulOutput) :=
    ComputableInPolyTime.sumElim .id' (.const none)
  refine (oppt_map (hcomMulIdealNetPort.isOraclePPTOn_netCall hq hlim) hpost).of_eq fun a => ?_
  dsimp only [qIdealParty]
  rw [map_eq_pure_bind]
  exact congrArg (low (lim a)) (congrArg _ (funext fun r => by cases r <;> rfl))

private theorem oppt_qIdealBack {α : Type} {ea : α ↪ List Bool}
    {lim : α → ℕ} {bq : α → HComMulBackdoor}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hbq : ComputableInPolyTime bq ea encHComMulBackdoor) :
    OPPT ea encHComMulBackR fun a => low (lim a) (qIdealBack (bq a)) := by
  have hq : ComputableInPolyTime
      (fun a => (Sum.inr (bq a) : RoutedNetQ 2 HComMulInput HComMulBackdoor))
      ea hcomMulIdealNetPort.query := by realize_ppt
  have hpost : ComputableInPolyTime
      (fun r : RoutedNetR HComMulOutput HComMulBackR =>
        Sum.elim (fun _ => HComMulBackR.ack) id r)
      hcomMulIdealNetPort.reply encHComMulBackR :=
    ComputableInPolyTime.sumElim (.const HComMulBackR.ack) .id'
  refine (oppt_map (hcomMulIdealNetPort.isOraclePPTOn_netCall hq hlim) hpost).of_eq fun a => ?_
  dsimp only [qIdealBack]
  rw [map_eq_pure_bind]
  exact congrArg (low (lim a)) (congrArg _ (funext fun r => by cases r <;> rfl))

private theorem oppt_qIdealHComBack {α : Type} {ea : α ↪ List Bool}
    {lim : α → ℕ} {bq : α → HComAndBackdoor}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hbq : ComputableInPolyTime bq ea encHComAndBackdoor) :
    OPPT ea (encSilentOption encHComAndOutput) fun a =>
      low (lim a) (qIdealHComBack (bq a)) := by
  have hbq' : ComputableInPolyTime (fun a => HComMulBackdoor.hcomAnd (bq a))
      ea encHComMulBackdoor := by realize_ppt
  refine (oppt_map (oppt_qIdealBack hlim hbq') cpt_extractHComBack).of_eq fun a => ?_
  dsimp only [qIdealHComBack, extractHComBack]
  rw [map_eq_pure_bind]
  exact congrArg (low (lim a)) (congrArg _ (funext fun r => by cases r <;> rfl))

/-! ### Subroutine oracle-PPT certificates (`Sub0` and `Sub1`) -/

private theorem oppt_sub0Party_mut {α : Type} {ea : α ↪ List Bool}
    {P : α → Prop} [∀ a, Decidable (P a)] {lim : α → ℕ}
    {i : α → Fin 2} {x : α → HComMulInput} {s' : α → HComMulSimWordState}
    (hP : ComputableInPolyTime (fun a => decide (P a)) ea encBool)
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hi : ComputableInPolyTime i ea (encFinEnum (Fin 2)))
    (hx : ComputableInPolyTime x ea encHComMulInput)
    (hs' : ComputableInPolyTime s' ea encHComMulSimWordState) :
    OPPT ea encSub0Out fun a => low (lim a) (if P a then do
        let _ ← qIdealParty (i a) (x a)
        return (.inl none, s' a)
      else pure (.inl none, s' a)) :=
  let hret : OPPT ea encSub0Out fun a => low (lim a) (pure (.inl none, s' a)) :=
    hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  hcomMulIdealNetPort.lowerWith_ite hP (oppt_then (oppt_qIdealParty hlim hi hx) hret) hret

private theorem oppt_sub0Party_qry {α : Type} {ea : α ↪ List Bool}
    {g : α → Bool} {lim : α → ℕ} {i : α → Fin 2} {x : α → HComMulInput}
    {loc : α → Option HComAndOutput} {s : α → HComMulSimWordState}
    (hg : ComputableInPolyTime g ea encBool)
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hi : ComputableInPolyTime i ea (encFinEnum (Fin 2)))
    (hx : ComputableInPolyTime x ea encHComMulInput)
    (hloc : ComputableInPolyTime loc ea (encSilentOption encHComAndOutput))
    (hs : ComputableInPolyTime s ea encHComMulSimWordState) :
    OPPT ea encSub0Out fun a => low (lim a) (if g a then do
        let o ← qIdealParty (i a) (x a)
        return (.inl (o.bind HComMulOutput.toAnd?), s a)
      else pure (.inl (loc a), s a)) :=
  hcomMulIdealNetPort.lowerWith_cond hg
    (hcomMulIdealNetPort.lowerWith_bind (oppt_qIdealParty hlim hi hx)
      (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)))
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))

private theorem oppt_sub0Party_and {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (C : Finset (Fin 2)) :
    let e3 := encProd encNat (encProd encNat encNat)
    OPPT (encProd encCtxF (encSum e3 e3)) encSub0Out fun z =>
      z.2.elim
        (fun t =>
          let c := cap z.1.1.param.secParam
          let h' := (z.1.1.state.hcom.stepInput z.1.2 (.proveAnd t.1 t.2.1 t.2.2)).2
          low z.1.1.param.replyBound
            (if decide (t.1 < c) && decide (t.2.1 < c) && decide (t.2.2 < c) &&
                andSlotIsIdle z.1.1.state.hcom z.1.2 t.2.2 then do
              let _ ← qIdealParty z.1.2 (.proveAnd t.1 t.2.1 t.2.2)
              return (.inl none, { z.1.1.state with hcom := h' })
            else pure (.inl none, { z.1.1.state with hcom := h' })))
        (fun t =>
          let c := cap z.1.1.param.secParam
          let peer := 1 - z.1.2
          low z.1.1.param.replyBound
            (if decide (peer ∉ C) && decide (t.2.2 < c) then
              if decide (t.1 < c) && decide (t.2.1 < c) then do
                let o ← qIdealParty z.1.2 (.queryAnd t.1 t.2.1 t.2.2)
                return (.inl (o.bind HComMulOutput.toAnd?), z.1.1.state)
              else do
                let o ← qIdealHComBack (.queryAnd peer t.2.2)
                if o == some .aborted || (z.1.1.state.hcom.hcom.bank peer).aborted then
                  return (.inl (some .aborted), z.1.1.state)
                else return (.inl none, z.1.1.state)
            else pure (.inl (z.1.1.state.hcom.stepInput z.1.2
              (.queryAnd t.1 t.2.1 t.2.2)).1, z.1.1.state))) := by
  intro e3
  have hL : OPPT (encProd encCtxF e3) encSub0Out fun z =>
      let c := cap z.1.1.param.secParam
      let h' := (z.1.1.state.hcom.stepInput z.1.2 (.proveAnd z.2.1 z.2.2.1 z.2.2.2)).2
      low z.1.1.param.replyBound
        (if decide (z.2.1 < c) && decide (z.2.2.1 < c) && decide (z.2.2.2 < c) &&
            andSlotIsIdle z.1.1.state.hcom z.1.2 z.2.2.2 then do
          let _ ← qIdealParty z.1.2 (.proveAnd z.2.1 z.2.2.1 z.2.2.2)
          return (.inl none, { z.1.1.state with hcom := h' })
        else pure (.inl none, { z.1.1.state with hcom := h' })) := by
    dsimp only
    have hret : OPPT (encProd encCtxF e3) encSub0Out fun z =>
        low z.1.1.param.replyBound (pure (.inl none, { z.1.1.state with
          hcom := (z.1.1.state.hcom.stepInput z.1.2 (.proveAnd z.2.1 z.2.2.1 z.2.2.2)).2 })) :=
      hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
    exact hcomMulIdealNetPort.lowerWith_cond (by realize_ppt)
      (oppt_then (oppt_qIdealParty (by realize_ppt) (by realize_ppt) (by realize_ppt)) hret) hret
  have hR : OPPT (encProd encCtxF e3) encSub0Out fun z =>
      let c := cap z.1.1.param.secParam
      let peer := 1 - z.1.2
      low z.1.1.param.replyBound
        (if decide (peer ∉ C) && decide (z.2.2.2 < c) then
          if decide (z.2.1 < c) && decide (z.2.2.1 < c) then do
            let o ← qIdealParty z.1.2 (.queryAnd z.2.1 z.2.2.1 z.2.2.2)
            return (.inl (o.bind HComMulOutput.toAnd?), z.1.1.state)
          else do
            let o ← qIdealHComBack (.queryAnd peer z.2.2.2)
            if o == some .aborted || (z.1.1.state.hcom.hcom.bank peer).aborted then
              return (.inl (some .aborted), z.1.1.state)
            else return (.inl none, z.1.1.state)
        else pure (.inl (z.1.1.state.hcom.stepInput z.1.2
          (.queryAnd z.2.1 z.2.2.1 z.2.2.2)).1, z.1.1.state)) := by
    dsimp only
    exact hcomMulIdealNetPort.lowerWith_cond (by realize_ppt)
      (hcomMulIdealNetPort.lowerWith_cond (by realize_ppt)
        (hcomMulIdealNetPort.lowerWith_bind
          (oppt_qIdealParty (by realize_ppt) (by realize_ppt) (by realize_ppt))
          (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)))
        (hcomMulIdealNetPort.lowerWith_bind
          (oppt_qIdealHComBack (by realize_ppt) (by realize_ppt))
          (hcomMulIdealNetPort.lowerWith_cond (by realize_ppt)
            (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
            (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)))))
      (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  exact IsOraclePPTOn.sumElimSnd hL hR

private theorem oppt_sub0Party {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx hcomAndPartyPort.query) encSub0Out fun x =>
      low x.1.param.replyBound
        (simSub0PartyWord (cap x.1.param.secParam) C x.2.1 x.2.2 x.1.state) := by
  have hCom : OPPT (encProd encCtxF (encProd encNat encBool)) encSub0Out fun z =>
      low z.1.1.param.replyBound (if z.2.1 < cap z.1.1.param.secParam then do
          let _ ← qIdealParty z.1.2 (.commit z.2.1 z.2.2)
          return (.inl none, { z.1.1.state with
            hcom := (z.1.1.state.hcom.stepInput z.1.2 (.commit z.2.1 z.2.2)).2 })
        else pure (.inl none, { z.1.1.state with
          hcom := (z.1.1.state.hcom.stepInput z.1.2 (.commit z.2.1 z.2.2)).2 })) :=
    oppt_sub0Party_mut (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt)
  have hOpen : OPPT (encProd encCtxF (encList encNat)) encSub0Out fun z =>
      low z.1.1.param.replyBound (if z.2.all (· < cap z.1.1.param.secParam) then do
          let _ ← qIdealParty z.1.2 (.openLin z.2)
          return (.inl none, { z.1.1.state with
            hcom := (z.1.1.state.hcom.stepInput z.1.2 (.openLin z.2)).2 })
        else pure (.inl none, { z.1.1.state with
          hcom := (z.1.1.state.hcom.stepInput z.1.2 (.openLin z.2)).2 })) :=
    oppt_sub0Party_mut (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt)
  have hQC : OPPT (encProd encCtxF encNat) encSub0Out fun z =>
      low z.1.1.param.replyBound
        (if decide (1 - z.1.2 ∉ C) && decide (z.2 < cap z.1.1.param.secParam) then do
            let o ← qIdealParty z.1.2 (.queryCommit z.2)
            return (.inl (o.bind HComMulOutput.toAnd?), z.1.1.state)
          else pure (.inl (z.1.1.state.hcom.stepInput z.1.2 (.queryCommit z.2)).1, z.1.1.state)) :=
    oppt_sub0Party_qry (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hQO : OPPT (encProd encCtxF (encList encNat)) encSub0Out fun z =>
      low z.1.1.param.replyBound
        (if decide (1 - z.1.2 ∉ C) && z.2.all (· < cap z.1.1.param.secParam) then do
            let o ← qIdealParty z.1.2 (.queryOpen z.2)
            return (.inl (o.bind HComMulOutput.toAnd?), z.1.1.state)
          else pure (.inl (z.1.1.state.hcom.stepInput z.1.2 (.queryOpen z.2)).1, z.1.1.state)) :=
    oppt_sub0Party_qry (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hAll := IsOraclePPTOn.sumElimSnd hCom (IsOraclePPTOn.sumElimSnd hOpen
    (IsOraclePPTOn.sumElimSnd hQC (IsOraclePPTOn.sumElimSnd hQO (oppt_sub0Party_and hcap C))))
  dsimp only [simSub0PartyWord]
  exact hcomMulIdealNetPort.lowerWith_ite (by realize_ppt)
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
    ((oppt_preprocess_equiv hcomAndInputEquiv
      (by realize_ppt : ComputableInPolyTime
        (fun x : SimCtx × Fin 2 × HComAndInput => (x.1, x.2.1)) _ encCtxF)
      (by realize_ppt : ComputableInPolyTime
        (fun x : SimCtx × Fin 2 × HComAndInput => x.2.2) _ encHComAndInput)
      (fun q => by cases q <;> rfl) hAll).of_eq fun ⟨_, _, q⟩ => by cases q <;> rfl)

private theorem oppt_sub0Back_qry {α : Type} {ea : α ↪ List Bool}
    {g : α → Bool} {ctx : α → SimCtx} {bq : α → HComAndBackdoor}
    (hg : ComputableInPolyTime g ea encBool)
    (hctx : ComputableInPolyTime ctx ea encSimCtx)
    (hbq : ComputableInPolyTime bq ea encHComAndBackdoor) :
    OPPT ea encSub0Out fun a => low (ctx a).param.replyBound
      (if g a then do
          let o ← qIdealHComBack (bq a)
          return (.inr o, (ctx a).state)
        else pure (.inr ((ctx a).state.hcom.stepBackdoor (bq a)).1, (ctx a).state)) :=
  hcomMulIdealNetPort.lowerWith_cond hg
    (hcomMulIdealNetPort.lowerWith_bind (oppt_qIdealHComBack (by realize_ppt) hbq)
      (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)))
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))

private theorem oppt_sub0Back_mut {α : Type} {ea : α ↪ List Bool}
    {P : α → Prop} [∀ a, Decidable (P a)] {ctx : α → SimCtx} {bq : α → HComAndBackdoor}
    (hP : ComputableInPolyTime (fun a => decide (P a)) ea encBool)
    (hctx : ComputableInPolyTime ctx ea encSimCtx)
    (hbq : ComputableInPolyTime bq ea encHComAndBackdoor) :
    OPPT ea encSub0Out fun a => low (ctx a).param.replyBound
      (if P a then do
          let _ ← qIdealBack (.hcomAnd (bq a))
          return (.inr none, { (ctx a).state with
            hcom := ((ctx a).state.hcom.stepBackdoor (bq a)).2 })
        else pure (.inr none, { (ctx a).state with
          hcom := ((ctx a).state.hcom.stepBackdoor (bq a)).2 })) :=
  let hret : OPPT ea encSub0Out fun a => low (ctx a).param.replyBound
      (pure (.inr none, { (ctx a).state with
        hcom := ((ctx a).state.hcom.stepBackdoor (bq a)).2 })) :=
    hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  hcomMulIdealNetPort.lowerWith_ite hP
    (oppt_then (oppt_qIdealBack (by realize_ppt) (by realize_ppt)) hret) hret

private theorem oppt_sub0Back_hcom {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx encHCom2Backdoor) encSub0Out fun x =>
      low x.1.param.replyBound
        (simSub0BackWord (cap x.1.param.secParam) C (.hcom x.2) x.1.state) := by
  have hQC : OPPT (encProd encCtxF encNat) encSub0Out fun z =>
      low z.1.1.param.replyBound
        (simSub0BackWord (cap z.1.1.param.secParam) C (.hcom ⟨z.1.2, .queryCommit z.2⟩)
          z.1.1.state) :=
    oppt_sub0Back_qry (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hQO : OPPT (encProd encCtxF (encList encNat)) encSub0Out fun z =>
      low z.1.1.param.replyBound
        (simSub0BackWord (cap z.1.1.param.secParam) C (.hcom ⟨z.1.2, .queryOpen z.2⟩)
          z.1.1.state) :=
    oppt_sub0Back_qry (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hDC : OPPT (encProd encCtxF encNat) encSub0Out fun z =>
      low z.1.1.param.replyBound
        (simSub0BackWord (cap z.1.1.param.secParam) C (.hcom ⟨z.1.2, .deliverCommit z.2⟩)
          z.1.1.state) :=
    oppt_sub0Back_mut (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hDO : OPPT (encProd encCtxF (encList encNat)) encSub0Out fun z =>
      low z.1.1.param.replyBound
        (simSub0BackWord (cap z.1.1.param.secParam) C (.hcom ⟨z.1.2, .deliverOpen z.2⟩)
          z.1.1.state) :=
    oppt_sub0Back_mut (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hAb : OPPT (encProd encCtxF encUnit) encSub0Out fun z =>
      low z.1.1.param.replyBound
        (simSub0BackWord (cap z.1.1.param.secParam) C (.hcom ⟨z.1.2, .abort⟩) z.1.1.state) :=
    oppt_then (oppt_qIdealBack (by realize_ppt) (by realize_ppt))
      (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  have hAll := IsOraclePPTOn.sumElimSnd hQC (IsOraclePPTOn.sumElimSnd hQO
    (IsOraclePPTOn.sumElimSnd hDC (IsOraclePPTOn.sumElimSnd hDO hAb)))
  exact (oppt_preprocess_equiv hcomBackdoorEquiv
    (by realize_ppt : ComputableInPolyTime
      (fun x : SimCtx × HCom2Backdoor => (x.1, x.2.sender)) _ encCtxF)
    (by realize_ppt : ComputableInPolyTime
      (fun x : SimCtx × HCom2Backdoor => x.2.cmd) _ encHComBackdoor)
    (fun c => by cases c <;> rfl) hAll).of_eq fun ⟨_, ⟨_, cmd⟩⟩ => by cases cmd <;> rfl

private theorem oppt_sub0Back {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx hcomAndBackPort.query) encSub0Out fun x =>
      low x.1.param.replyBound
        (simSub0BackWord (cap x.1.param.secParam) C x.2 x.1.state) := by
  let eFN := encProd (encFinEnum (Fin 2)) encNat
  have hQA : OPPT (encProd encSimCtx eFN) encSub0Out fun z =>
      low z.1.param.replyBound
        (simSub0BackWord (cap z.1.param.secParam) C (.queryAnd z.2.1 z.2.2) z.1.state) :=
    oppt_sub0Back_qry (by realize_ppt) (.fst _ _) (by realize_ppt)
  have hDA : OPPT (encProd encSimCtx eFN) encSub0Out fun z =>
      low z.1.param.replyBound
        (simSub0BackWord (cap z.1.param.secParam) C (.deliverAnd z.2.1 z.2.2) z.1.state) :=
    oppt_sub0Back_mut (by realize_ppt) (.fst _ _) (by realize_ppt)
  have hAA : OPPT (encProd encSimCtx eFN) encSub0Out fun z =>
      low z.1.param.replyBound
        (simSub0BackWord (cap z.1.param.secParam) C (.abortAnd z.2.1 z.2.2) z.1.state) :=
    oppt_sub0Back_mut (by realize_ppt) (.fst _ _) (by realize_ppt)
  have hAll := IsOraclePPTOn.sumElimSnd (oppt_sub0Back_hcom hcap C)
    (IsOraclePPTOn.sumElimSnd hQA (IsOraclePPTOn.sumElimSnd hDA hAA))
  exact (oppt_preprocess_equiv hcomAndBackdoorEquiv
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
    (fun q => by cases q <;> rfl) hAll).of_eq fun ⟨_, q⟩ => by cases q <;> rfl

private theorem oppt_sub0 {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx (hcomMulSubRoutedNetPort 0).query) encSub0Out fun x =>
      low x.1.param.replyBound
        (simSub0Word (cap x.1.param.secParam) C x.2 x.1.state) :=
  (IsOraclePPTOn.sumElimSnd (oppt_sub0Party hcap C) (oppt_sub0Back hcap C)).of_eq
    fun ⟨_, q⟩ => by cases q <;> rfl

private theorem oppt_sub1Back {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx mulOTBackPort.query) encSub1Out fun x =>
      low x.1.param.replyBound
        (simSub1BackWord (cap x.1.param.secParam) x.1.param.secParam C x.2 x.1.state) := by
  let eBQ := encSubSessionBackdoor MulOTSID OTBackdoor encMulOTSID fotBoolBackPort.query
  change OPPT (encProd encSimCtx eBQ) encSub1Out _
  dsimp only [simSub1BackWord]
  refine hcomMulIdealNetPort.lowerWith_cond (by realize_ppt) ?_
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  refine (oppt_opt
    (opt := fun x : SimCtx × SubSessionBackdoor MulOTSID OTBackdoor =>
      x.1.state.ot.choice.lookup x.2.ssid)
    (by realize_ppt) ?_ ?_).of_eq fun x => by
    cases x.1.state.ot.choice.lookup x.2.ssid <;> rfl
  · exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  refine hcomMulIdealNetPort.lowerWith_sampleBind (isPPTOn_unifBool _) ?_
  refine hcomMulIdealNetPort.lowerWith_bind
    (oppt_sampleOrPure (by realize_ppt) (by realize_ppt)) ?_
  refine hcomMulIdealNetPort.lowerWith_bind
    (oppt_sampleOrPure (by realize_ppt) (by realize_ppt)) ?_
  exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)

private theorem oppt_sub1 {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx (hcomMulSubRoutedNetPort 1).query) encSub1Out fun x =>
      low x.1.param.replyBound
        (simSub1Word (cap x.1.param.secParam) x.1.param.secParam C x.2 x.1.state) := by
  have hParty : OPPT (encProd encSimCtx mulOTPartyPort.query) encSub1Out fun x =>
      low x.1.param.replyBound
        (simSub1Word (cap x.1.param.secParam) x.1.param.secParam C (.inl x.2) x.1.state) := by
    dsimp only [simSub1Word]
    exact hcomMulIdealNetPort.lowerWith_ite (by realize_ppt)
      (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
      (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  exact (IsOraclePPTOn.sumElimSnd hParty (oppt_sub1Back hcap C)).of_eq
    fun ⟨_, q⟩ => by cases q <;> rfl

/-! ### Outer party-`0` oracle-PPT certificates -/

private theorem oppt_initR {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT encCtxN encNetOut fun x => low x.1.param.replyBound
      (simInitRWord (cap x.1.param.secParam) x.1.param.secParam C x.2 x.1.state) := by
  dsimp only [simInitRWord]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  simp only [h0, not_false_eq_true, decide_true, Bool.true_and]
  refine hcomMulIdealNetPort.lowerWith_cond (by realize_ppt) ?_
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  refine hcomMulIdealNetPort.lowerWith_bind
    (oppt_qIdealBack (by realize_ppt) (by realize_ppt)) ?_
  refine (oppt_opt (opt := fun p : (SimCtx × ℕ) × HComMulBackR => extractMulReq p.2 0)
    (by realize_ppt) ?_ ?_).of_eq fun p => by
    cases extractMulReq p.2 0 <;> rfl
  · exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  exact hcomMulIdealNetPort.lowerWith_cond (by realize_ppt)
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))

private theorem oppt_respondChal1 {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT encCtxNNB encNetOut fun x => low x.1.param.replyBound
      (simRespondChal1Word (cap x.1.param.secParam) x.1.param.secParam C
        x.2.1 x.2.2.1 x.2.2.2 x.1.state) := by
  dsimp only [simRespondChal1Word]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  simp only [h0, not_false_eq_true, decide_true, Bool.true_and]
  refine hcomMulIdealNetPort.lowerWith_cond (by realize_ppt) ?_
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  refine (oppt_opt
    (opt := fun x : SimCtx × ℕ × ℕ × List Bool =>
      reqGet (cap x.1.param.secParam) x.1.state.p0.req x.2.1)
    (by realize_ppt) ?_ ?_).of_eq fun x => by
    cases reqGet (cap x.1.param.secParam) x.1.state.p0.req x.2.1 <;> rfl
  · exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  refine hcomMulIdealNetPort.lowerWith_sampleBind (isPPTOn_uniformBits (by realize_ppt)) ?_
  refine hcomMulIdealNetPort.lowerWith_bind
    (oppt_sampleOrPure (by realize_ppt) (by realize_ppt)) ?_
  exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)

private theorem oppt_sendChal2 {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT encCtxNN encNetOut fun x => low x.1.param.replyBound
      (simSendChal2Word (cap x.1.param.secParam) x.1.param.secParam C
        x.2.1 x.2.2 x.1.state) := by
  dsimp only [simSendChal2Word]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  simp only [h0, not_false_eq_true, decide_true, Bool.true_and]
  refine hcomMulIdealNetPort.lowerWith_cond (by realize_ppt) ?_
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  refine (oppt_opt (opt := fun x : SimCtx × ℕ × ℕ => x.1.state.p0.chal2.lookup (x.2.1, x.2.2))
    (by realize_ppt) ?_ ?_).of_eq fun x => by
    cases x.1.state.p0.chal2.lookup (x.2.1, x.2.2) <;> rfl
  swap
  · exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  refine hcomMulIdealNetPort.lowerWith_cond (by realize_ppt) ?_
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  refine (oppt_opt
    (opt := fun x : SimCtx × ℕ × ℕ => reqGet (cap x.1.param.secParam) x.1.state.p0.req x.2.1)
    (by realize_ppt) ?_ ?_).of_eq fun x => by
    cases reqGet (cap x.1.param.secParam) x.1.state.p0.req x.2.1 <;> rfl
  · exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  refine hcomMulIdealNetPort.lowerWith_cond (by realize_ppt) ?_
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  refine hcomMulIdealNetPort.lowerWith_sampleBind (isPPTOn_uniformBits (by realize_ppt)) ?_
  refine hcomMulIdealNetPort.lowerWith_sampleBind (isPPTOn_uniformBits (by realize_ppt)) ?_
  refine hcomMulIdealNetPort.lowerWith_bind
    (oppt_sampleOrPure (by realize_ppt) (by realize_ppt)) ?_
  exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)

private theorem oppt_verifyChal2 {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT encCtxNN encNetOut fun x => low x.1.param.replyBound
      (simVerifyChal2Word (cap x.1.param.secParam) x.1.param.secParam C
        x.2.1 x.2.2 x.1.state) := by
  dsimp only [simVerifyChal2Word]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  simp only [h0, not_false_eq_true, decide_true, Bool.true_and]
  refine hcomMulIdealNetPort.lowerWith_cond (by realize_ppt) ?_
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  refine (oppt_opt (opt := fun x : SimCtx × ℕ × ℕ => x.1.state.chal2Data.lookup (x.2.1, x.2.2))
    (by realize_ppt) ?_ ?_).of_eq fun x => by
    cases x.1.state.chal2Data.lookup (x.2.1, x.2.2) <;> rfl
  · exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  refine (oppt_poll
    (tag := fun p : (SimCtx × ℕ × ℕ) × ChalTriple =>
      checkLoopToPoll (verifyB2SimWord (cap p.1.1.param.secParam) p.1.1.param.secParam
        p.1.2.1 p.1.2.2 p.2 (mulCheckReps p.1.1.param.secParam) p.1.1.state.hcom))
    (fun t p => match t with
      | .waiting => pure (.ack, p.1.1.state)
      | .opened _ => pure (.ack, { p.1.1.state with
          p0 := { p.1.1.state.p0 with
            sessOk := ((p.1.2.1, p.1.2.2), true) :: p.1.1.state.p0.sessOk } })
      | .aborted => do
        let _ ← qIdealBack (.abortMul p.1.2.1 0)
        return (.ack, { p.1.1.state with
          p0 := { p.1.1.state.p0 with
            sessOk := ((p.1.2.1, p.1.2.2), false) :: p.1.1.state.p0.sessOk
            aborted := p.1.2.1 :: p.1.1.state.p0.aborted } }))
    (by realize_ppt) fun t => ?_).of_eq fun p => by
    dsimp only [checkLoopToPoll]
    cases verifyB2SimWord (cap p.1.1.param.secParam) p.1.1.param.secParam
      p.1.2.1 p.1.2.2 p.2 (mulCheckReps p.1.1.param.secParam) p.1.1.state.hcom <;> rfl
  cases t with
  | waiting | opened _ => exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  | aborted =>
    exact oppt_then (oppt_qIdealBack (by realize_ppt) (by realize_ppt))
      (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))

private theorem oppt_openD {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT encCtxN encNetOut fun x => low x.1.param.replyBound
      (simOpenDWord (cap x.1.param.secParam) x.1.param.secParam C x.2 x.1.state) := by
  dsimp only [simOpenDWord]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  simp only [h0, not_false_eq_true, decide_true, Bool.true_and]
  refine hcomMulIdealNetPort.lowerWith_cond (by realize_ppt) ?_
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  refine (oppt_opt
    (opt := fun x : SimCtx × ℕ => reqGet (cap x.1.param.secParam) x.1.state.p0.req x.2)
    (by realize_ppt) ?_ ?_).of_eq fun x => by
    cases reqGet (cap x.1.param.secParam) x.1.state.p0.req x.2 <;> rfl
  · exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  refine hcomMulIdealNetPort.lowerWith_bind
    (oppt_qIdealHComBack (by realize_ppt) (by realize_ppt)) ?_
  refine hcomMulIdealNetPort.lowerWith_cond (by realize_ppt) ?_
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  exact hcomMulIdealNetPort.lowerWith_sampleBind (isPPTOn_unifBool _)
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))

private noncomputable abbrev encCtxNB := encProd encCtxN (encProd encMulSpec encBool)
private noncomputable abbrev encCtxNBH := encProd encCtxNB (encSilentOption encHComAndOutput)

private theorem oppt_commitUV
    {body : SimCtx × ℕ → ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimWordState)}
    {cond : SimCtx × ℕ → Bool}
    {rSkip rNone : SimCtx × ℕ → MulNetR × HComMulSimWordState}
    {bq : SimCtx × ℕ → MulSpec → Bool → HComAndBackdoor}
    {cond2 : SimCtx × ℕ → MulSpec → Bool → Option HComAndOutput → Bool}
    {rGuard rWait rAbort : SimCtx × ℕ → MulSpec → Bool → Option HComAndOutput →
      MulNetR × HComMulSimWordState}
    {partyI : SimCtx × ℕ → MulSpec → Bool → Option HComAndOutput → Bool → Fin 2}
    {partyX : SimCtx × ℕ → MulSpec → Bool → Option HComAndOutput → Bool → HComMulInput}
    {bqB1Pos bqB1Neg bqB2 : SimCtx × ℕ → MulSpec → Bool → Option HComAndOutput → Bool →
      HComMulBackdoor}
    {rOpen : SimCtx × ℕ → MulSpec → Bool → Option HComAndOutput → Bool →
      MulNetR × HComMulSimWordState}
    {bqAbort : SimCtx × ℕ → MulSpec → Bool → Option HComAndOutput → HComMulBackdoor}
    (o₁ : SimCtx × ℕ → Option MulSpec) (o₂ : SimCtx × ℕ → Option Bool)
    (tag : ((SimCtx × ℕ) × MulSpec × Bool) × Option HComAndOutput → OpenPoll)
    (otherInC : Prop) [Decidable otherInC]
    (hbody : ∀ x, body x =
      if cond x then
        match o₁ x, o₂ x with
        | some sp, some val => do
          let r ← qIdealHComBack (bq x sp val)
          if cond2 x sp val r then
            match tag ((x, sp, val), r) with
            | .opened e =>
              if otherInC then
                qIdealParty (partyI x sp val r e) (partyX x sp val r e) >>= fun _ =>
                  qIdealBack (bqB1Pos x sp val r e) >>= fun _ =>
                    qIdealBack (bqB2 x sp val r e) >>= fun _ =>
                      pure (rOpen x sp val r e)
              else
                qIdealBack (bqB1Neg x sp val r e) >>= fun _ =>
                  qIdealBack (bqB2 x sp val r e) >>= fun _ =>
                    pure (rOpen x sp val r e)
            | .aborted =>
              qIdealBack (bqAbort x sp val r) >>= fun _ => pure (rAbort x sp val r)
            | .waiting => pure (rWait x sp val r)
          else pure (rGuard x sp val r)
        | _, _ => pure (rNone x)
      else pure (rSkip x))
    (hcond : ComputableInPolyTime cond encCtxN encBool)
    (ho₁ : ComputableInPolyTime o₁ encCtxN (encSilentOption encMulSpec))
    (ho₂ : ComputableInPolyTime o₂ encCtxN (encSilentOption encBool))
    (hrSkip : ComputableInPolyTime rSkip encCtxN encNetOut)
    (hrNone : ComputableInPolyTime rNone encCtxN encNetOut)
    (hbq : ComputableInPolyTime (fun p : (SimCtx × ℕ) × MulSpec × Bool =>
      bq p.1 p.2.1 p.2.2) encCtxNB encHComAndBackdoor)
    (hcond2 : ComputableInPolyTime
      (fun q : ((SimCtx × ℕ) × MulSpec × Bool) × Option HComAndOutput =>
        cond2 q.1.1 q.1.2.1 q.1.2.2 q.2) encCtxNBH encBool)
    (hrGuard : ComputableInPolyTime
      (fun q : ((SimCtx × ℕ) × MulSpec × Bool) × Option HComAndOutput =>
        rGuard q.1.1 q.1.2.1 q.1.2.2 q.2) encCtxNBH encNetOut)
    (htagC : ComputableInPolyTime tag encCtxNBH encOpenPoll)
    (hrWait : ComputableInPolyTime
      (fun q : ((SimCtx × ℕ) × MulSpec × Bool) × Option HComAndOutput =>
        rWait q.1.1 q.1.2.1 q.1.2.2 q.2) encCtxNBH encNetOut)
    (hpartyI : otherInC → ∀ e, ComputableInPolyTime
      (fun q : ((SimCtx × ℕ) × MulSpec × Bool) × Option HComAndOutput =>
        partyI q.1.1 q.1.2.1 q.1.2.2 q.2 e) encCtxNBH (encFinEnum (Fin 2)))
    (hpartyX : otherInC → ∀ e, ComputableInPolyTime
      (fun q : ((SimCtx × ℕ) × MulSpec × Bool) × Option HComAndOutput =>
        partyX q.1.1 q.1.2.1 q.1.2.2 q.2 e) encCtxNBH encHComMulInput)
    (hbqB1Pos : otherInC → ∀ e, ComputableInPolyTime
      (fun q : ((SimCtx × ℕ) × MulSpec × Bool) × Option HComAndOutput =>
        bqB1Pos q.1.1 q.1.2.1 q.1.2.2 q.2 e) encCtxNBH encHComMulBackdoor)
    (hbqB1Neg : ¬ otherInC → ∀ e, ComputableInPolyTime
      (fun q : ((SimCtx × ℕ) × MulSpec × Bool) × Option HComAndOutput =>
        bqB1Neg q.1.1 q.1.2.1 q.1.2.2 q.2 e) encCtxNBH encHComMulBackdoor)
    (hbqB2 : ∀ e, ComputableInPolyTime
      (fun q : ((SimCtx × ℕ) × MulSpec × Bool) × Option HComAndOutput =>
        bqB2 q.1.1 q.1.2.1 q.1.2.2 q.2 e) encCtxNBH encHComMulBackdoor)
    (hrOpen : ∀ e, ComputableInPolyTime
      (fun q : ((SimCtx × ℕ) × MulSpec × Bool) × Option HComAndOutput =>
        rOpen q.1.1 q.1.2.1 q.1.2.2 q.2 e) encCtxNBH encNetOut)
    (hbqAbort : ComputableInPolyTime
      (fun q : ((SimCtx × ℕ) × MulSpec × Bool) × Option HComAndOutput =>
        bqAbort q.1.1 q.1.2.1 q.1.2.2 q.2) encCtxNBH encHComMulBackdoor)
    (hrAbort : ComputableInPolyTime
      (fun q : ((SimCtx × ℕ) × MulSpec × Bool) × Option HComAndOutput =>
        rAbort q.1.1 q.1.2.1 q.1.2.2 q.2) encCtxNBH encNetOut) :
    OPPT encCtxN encNetOut fun x => low x.1.param.replyBound (body x) := by
  refine IsOraclePPTOn.of_eq ?_ fun x => congrArg (low x.1.param.replyBound) (hbody x).symm
  refine hcomMulIdealNetPort.lowerWith_cond hcond ?_ (hcomMulIdealNetPort.lowerWith_pure hrSkip)
  refine (oppt_opt2 (o₁ := o₁) (o₂ := o₂) ho₁ ho₂
    (hcomMulIdealNetPort.lowerWith_pure hrNone) ?_).of_eq fun x =>
    congrArg (low x.1.param.replyBound) (by cases o₁ x <;> cases o₂ x <;> rfl)
  refine hcomMulIdealNetPort.lowerWith_bind
    (oppt_qIdealHComBack (by realize_ppt) (by realize_ppt)) ?_
  refine hcomMulIdealNetPort.lowerWith_cond hcond2 ?_
    (hcomMulIdealNetPort.lowerWith_pure hrGuard)
  refine (oppt_poll (fun t (q : ((SimCtx × ℕ) × MulSpec × Bool) × Option HComAndOutput) =>
    match t with
    | .waiting => pure (rWait q.1.1 q.1.2.1 q.1.2.2 q.2)
    | .opened e =>
      if otherInC then
        qIdealParty (partyI q.1.1 q.1.2.1 q.1.2.2 q.2 e)
            (partyX q.1.1 q.1.2.1 q.1.2.2 q.2 e) >>= fun _ =>
          qIdealBack (bqB1Pos q.1.1 q.1.2.1 q.1.2.2 q.2 e) >>= fun _ =>
            qIdealBack (bqB2 q.1.1 q.1.2.1 q.1.2.2 q.2 e) >>= fun _ =>
              pure (rOpen q.1.1 q.1.2.1 q.1.2.2 q.2 e)
      else
        qIdealBack (bqB1Neg q.1.1 q.1.2.1 q.1.2.2 q.2 e) >>= fun _ =>
          qIdealBack (bqB2 q.1.1 q.1.2.1 q.1.2.2 q.2 e) >>= fun _ =>
            pure (rOpen q.1.1 q.1.2.1 q.1.2.2 q.2 e)
    | .aborted =>
      qIdealBack (bqAbort q.1.1 q.1.2.1 q.1.2.2 q.2) >>= fun _ =>
        pure (rAbort q.1.1 q.1.2.1 q.1.2.2 q.2))
    htagC ?_).of_eq fun q =>
    congrArg (low q.1.1.1.param.replyBound) (by cases tag q <;> rfl)
  intro t
  cases t with
  | waiting => exact hcomMulIdealNetPort.lowerWith_pure hrWait
  | opened e =>
    dsimp only
    by_cases hother : otherInC
    · simp only [ite_eq_left hother]
      exact oppt_then (oppt_qIdealParty (by realize_ppt) (hpartyI hother e) (hpartyX hother e))
        (oppt_then (oppt_qIdealBack (by realize_ppt) (hbqB1Pos hother e))
          (oppt_then (oppt_qIdealBack (by realize_ppt) (hbqB2 e))
            (hcomMulIdealNetPort.lowerWith_pure (hrOpen e))))
    · simp only [ite_eq_right hother]
      exact oppt_then (oppt_qIdealBack (by realize_ppt) (hbqB1Neg hother e))
        (oppt_then (oppt_qIdealBack (by realize_ppt) (hbqB2 e))
          (hcomMulIdealNetPort.lowerWith_pure (hrOpen e)))
  | aborted =>
    exact oppt_then (oppt_qIdealBack (by realize_ppt) hbqAbort)
      (hcomMulIdealNetPort.lowerWith_pure hrAbort)

private theorem oppt_commitU {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT encCtxN encNetOut fun x => low x.1.param.replyBound
      (simCommitUWord (cap x.1.param.secParam) x.1.param.secParam C x.2 x.1.state) := by
  dsimp only [simCommitUWord]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  simp only [h0, not_false_eq_true, decide_true, Bool.true_and]
  refine oppt_commitUV
    (fun x : SimCtx × ℕ => reqGet (cap x.1.param.secParam) x.1.state.p0.req x.2)
    (fun x : SimCtx × ℕ => x.1.state.p0.beaverD.lookup x.2)
    (fun q : ((SimCtx × ℕ) × MulSpec × Bool) × Option HComAndOutput =>
      let ctx := q.1.1.1
      classifyOpen (ctx.state.hcom.stepInput 0
        (.queryOpen (linE (cap ctx.param.secParam) ctx.param.secParam
          q.1.1.2 q.1.2.1.idB))).1)
    ((1 : Fin 2) ∈ C)
    (fun x => by
      cases reqGet (cap x.1.param.secParam) x.1.state.p0.req x.2 <;>
        cases x.1.state.p0.beaverD.lookup x.2 <;> rfl)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (fun _ _ => by realize_ppt) (fun _ _ => by realize_ppt) (fun _ _ => by realize_ppt)
    (fun _ _ => by realize_ppt) (fun _ => by realize_ppt) (fun _ => by realize_ppt)
    (by realize_ppt) (by realize_ppt)

private theorem oppt_finish0 {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT encCtxN encNetOut fun x => low x.1.param.replyBound
      (simFinish0Word (cap x.1.param.secParam) x.1.param.secParam C x.2 x.1.state) := by
  dsimp only [simFinish0Word]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  simp only [h0, not_false_eq_true, decide_true, Bool.true_and]
  refine hcomMulIdealNetPort.lowerWith_cond (by realize_ppt) ?_
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  refine (oppt_opt3
    (o₁ := fun x : SimCtx × ℕ => reqGet (cap x.1.param.secParam) x.1.state.p0.req x.2)
    (o₂ := fun x : SimCtx × ℕ => x.1.state.p0.beaverD.lookup x.2)
    (o₃ := fun x : SimCtx × ℕ => x.1.state.p0.beaverU.lookup x.2)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) ?_ ?_).of_eq fun x => by
    cases reqGet (cap x.1.param.secParam) x.1.state.p0.req x.2 <;>
      cases x.1.state.p0.beaverD.lookup x.2 <;>
      cases x.1.state.p0.beaverU.lookup x.2 <;> rfl
  · exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  apply oppt_poll_eq
    (tag := fun p : (SimCtx × ℕ) × MulSpec × Bool × Bool =>
      classifyOpen (p.1.1.state.hcom.stepInput 0
        (.queryOpen (linCheckV (cap p.1.1.param.secParam) p.1.1.param.secParam
          p.1.2 p.2.1.idV p.2.2.1))).1)
  · intro p t ht
    rw [ht]
    cases t <;> rfl
  · realize_ppt
  · exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  · intro b
    cases b <;> exact oppt_then (oppt_qIdealBack (by realize_ppt) (by realize_ppt))
      (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  · exact oppt_then (oppt_qIdealBack (by realize_ppt) (by realize_ppt))
      (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))

/-! ### Outer party-`1` oracle-PPT certificates -/

private theorem oppt_startOT1 {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT encCtxNN encNetOut fun x => low x.1.param.replyBound
      (simStartOT1Word (cap x.1.param.secParam) x.1.param.secParam C
        x.2.1 x.2.2 x.1.state) := by
  dsimp only [simStartOT1Word]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and]
  refine hcomMulIdealNetPort.lowerWith_cond (by realize_ppt) ?_
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  refine hcomMulIdealNetPort.lowerWith_bind
    (oppt_qIdealBack (by realize_ppt) (by realize_ppt)) ?_
  refine (oppt_opt (opt := fun p : (SimCtx × ℕ × ℕ) × HComMulBackR => extractMulReq p.2 1)
    (by realize_ppt) ?_ ?_).of_eq fun p => by
    cases extractMulReq p.2 1 <;> rfl
  · exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  exact hcomMulIdealNetPort.lowerWith_cond (by realize_ppt)
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))

private theorem oppt_commitOT1 {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT encCtxNN encNetOut fun x => low x.1.param.replyBound
      (simCommitOT1Word (cap x.1.param.secParam) x.1.param.secParam C
        x.2.1 x.2.2 x.1.state) := by
  dsimp only [simCommitOT1Word]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and]
  refine hcomMulIdealNetPort.lowerWith_cond (by realize_ppt) ?_
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  refine (oppt_opt
    (opt := fun x : SimCtx × ℕ × ℕ => reqGet (cap x.1.param.secParam) x.1.state.p1.req x.2.1)
    (by realize_ppt) ?_ ?_).of_eq fun x => by
    cases reqGet (cap x.1.param.secParam) x.1.state.p1.req x.2.1 <;> rfl
  · exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  apply oppt_poll_eq
    (tag := fun p : (SimCtx × ℕ × ℕ) × MulSpec =>
      classifyOT (mulOTLen p.1.1.param.secParam)
        (p.1.1.state.ot.recvOut p.1.1.param.secParam ⟨p.2, p.1.2.1, p.1.2.2⟩))
  · intro p t ht
    rw [ht]
    cases t <;> rfl
  · realize_ppt
  · exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  · intro b
    cases b <;> exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  · exact oppt_then (oppt_qIdealBack (by realize_ppt) (by realize_ppt))
      (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))

private theorem oppt_check0Com {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT encCtxNN encNetOut fun x => low x.1.param.replyBound
      (simCheck0ComWord (cap x.1.param.secParam) x.1.param.secParam C
        x.2.1 x.2.2 x.1.state) := by
  dsimp only [simCheck0ComWord]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and]
  refine hcomMulIdealNetPort.lowerWith_cond (by realize_ppt) ?_
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  refine hcomMulIdealNetPort.lowerWith_cond (by realize_ppt) ?_
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, decide_true, Bool.true_and]
    refine hcomMulIdealNetPort.lowerWith_cond (by realize_ppt) ?_
      (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
    refine (oppt_opt
      (opt := fun x : SimCtx × ℕ × ℕ => reqGet (cap x.1.param.secParam) x.1.state.p1.req x.2.1)
      (by realize_ppt) ?_ ?_).of_eq fun x => by
      cases reqGet (cap x.1.param.secParam) x.1.state.p1.req x.2.1 <;> rfl
    · exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
    exact hcomMulIdealNetPort.lowerWith_sampleBind (isPPTOn_uniformBits (by realize_ppt))
      (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  · simp only [h0, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)

private theorem oppt_sendChal1 {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT encCtxNN encNetOut fun x => low x.1.param.replyBound
      (simSendChal1Word (cap x.1.param.secParam) x.1.param.secParam C
        x.2.1 x.2.2 x.1.state) := by
  dsimp only [simSendChal1Word]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and]
  refine hcomMulIdealNetPort.lowerWith_cond (by realize_ppt) ?_
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  refine (oppt_opt (opt := fun x : SimCtx × ℕ × ℕ => x.1.state.p1.chal1.lookup (x.2.1, x.2.2))
    (by realize_ppt) ?_ ?_).of_eq fun x => by
    cases x.1.state.p1.chal1.lookup (x.2.1, x.2.2) <;> rfl
  swap
  · exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  refine hcomMulIdealNetPort.lowerWith_cond (by realize_ppt) ?_
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  exact hcomMulIdealNetPort.lowerWith_sampleBind (isPPTOn_uniformBits (by realize_ppt))
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))

private theorem oppt_verifyChal1 {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT encCtxNN encNetOut fun x => low x.1.param.replyBound
      (simVerifyChal1Word (cap x.1.param.secParam) x.1.param.secParam C
        x.2.1 x.2.2 x.1.state) := by
  dsimp only [simVerifyChal1Word]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and]
  refine hcomMulIdealNetPort.lowerWith_cond (by realize_ppt) ?_
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  refine (oppt_opt3
    (o₁ := fun x : SimCtx × ℕ × ℕ => x.1.state.p1.choice.lookup (x.2.1, x.2.2))
    (o₂ := fun x : SimCtx × ℕ × ℕ => x.1.state.p1.recvV.lookup (x.2.1, x.2.2))
    (o₃ := fun x : SimCtx × ℕ × ℕ => x.1.state.p1.chal1.lookup (x.2.1, x.2.2))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) ?_ ?_).of_eq fun x => by
    cases x.1.state.p1.choice.lookup (x.2.1, x.2.2) <;>
      cases x.1.state.p1.recvV.lookup (x.2.1, x.2.2) <;>
      cases x.1.state.p1.chal1.lookup (x.2.1, x.2.2) <;> rfl
  · exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  apply oppt_poll_eq
    (tag := fun p : (SimCtx × ℕ × ℕ) × Bool × List Bool × List Bool =>
      check1Outcome (cap p.1.1.param.secParam) p.1.1.param.secParam C
        p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2 p.1.1.state.hcom)
  · intro p t ht
    rw [ht]
    cases t <;> rfl
  · realize_ppt
  · exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  · exact fun _ => hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  · exact oppt_then (oppt_qIdealBack (by realize_ppt) (by realize_ppt))
      (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))

private theorem oppt_respondChal2 {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT encCtxNNB encNetOut fun x => low x.1.param.replyBound
      (simRespondChal2Word (cap x.1.param.secParam) x.1.param.secParam C
        x.2.1 x.2.2.1 x.2.2.2 x.1.state) := by
  dsimp only [simRespondChal2Word]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and]
  refine hcomMulIdealNetPort.lowerWith_cond (by realize_ppt) ?_
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  refine (oppt_opt2
    (o₁ := fun x : SimCtx × ℕ × ℕ × List Bool => x.1.state.p1.choice.lookup (x.2.1, x.2.2.1))
    (o₂ := fun x : SimCtx × ℕ × ℕ × List Bool => x.1.state.p1.recvV.lookup (x.2.1, x.2.2.1))
    (by realize_ppt) (by realize_ppt) ?_ ?_).of_eq fun x => by
    cases x.1.state.p1.choice.lookup (x.2.1, x.2.2.1) <;>
      cases x.1.state.p1.recvV.lookup (x.2.1, x.2.2.1) <;> rfl
  · exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  apply oppt_poll_eq
    (tag := fun p : (SimCtx × ℕ × ℕ × List Bool) × Bool × List Bool =>
      let args := p.1.2
      (check2Outcome (cap p.1.1.param.secParam) p.1.1.param.secParam C
        args.1 args.2.1 p.2.1 p.2.2 args.2.2 p.1.1.state.hcom).1)
  · intro p t ht
    dsimp only at ht
    rw [ht]
    cases t <;> rfl
  · realize_ppt
  · exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  · exact fun _ => hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  · exact oppt_then (oppt_qIdealBack (by realize_ppt) (by realize_ppt))
      (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))

private theorem oppt_openE {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT encCtxN encNetOut fun x => low x.1.param.replyBound
      (simOpenEWord (cap x.1.param.secParam) x.1.param.secParam C x.2 x.1.state) := by
  dsimp only [simOpenEWord]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and]
  refine hcomMulIdealNetPort.lowerWith_cond (by realize_ppt) ?_
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  refine (oppt_opt
    (opt := fun x : SimCtx × ℕ => reqGet (cap x.1.param.secParam) x.1.state.p1.req x.2)
    (by realize_ppt) ?_ ?_).of_eq fun x => by
    cases reqGet (cap x.1.param.secParam) x.1.state.p1.req x.2 <;> rfl
  · exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  refine hcomMulIdealNetPort.lowerWith_bind
    (oppt_qIdealHComBack (by realize_ppt) (by realize_ppt)) ?_
  refine hcomMulIdealNetPort.lowerWith_cond (by realize_ppt) ?_
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  exact hcomMulIdealNetPort.lowerWith_sampleBind (isPPTOn_unifBool _)
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))

private theorem oppt_commitV {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT encCtxN encNetOut fun x => low x.1.param.replyBound
      (simCommitVWord (cap x.1.param.secParam) x.1.param.secParam C x.2 x.1.state) := by
  dsimp only [simCommitVWord]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and]
  refine oppt_commitUV
    (fun x : SimCtx × ℕ => reqGet (cap x.1.param.secParam) x.1.state.p1.req x.2)
    (fun x : SimCtx × ℕ => x.1.state.p1.beaverE.lookup x.2)
    (fun q : ((SimCtx × ℕ) × MulSpec × Bool) × Option HComAndOutput =>
      let ctx := q.1.1.1
      classifyOpen (ctx.state.hcom.stepInput 1
        (.queryOpen (linD (cap ctx.param.secParam) ctx.param.secParam
          q.1.1.2 q.1.2.1.idA))).1)
    ((0 : Fin 2) ∈ C)
    (fun x => by
      cases reqGet (cap x.1.param.secParam) x.1.state.p1.req x.2 <;>
        cases x.1.state.p1.beaverE.lookup x.2 <;> rfl)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (fun _ _ => by realize_ppt) (fun _ _ => by realize_ppt) (fun _ _ => by realize_ppt)
    (fun _ _ => by realize_ppt) (fun _ => by realize_ppt) (fun _ => by realize_ppt)
    (by realize_ppt) (by realize_ppt)

private theorem oppt_finish1 {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT encCtxN encNetOut fun x => low x.1.param.replyBound
      (simFinish1Word (cap x.1.param.secParam) x.1.param.secParam C x.2 x.1.state) := by
  dsimp only [simFinish1Word]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  simp only [h1, not_false_eq_true, decide_true, Bool.true_and]
  refine hcomMulIdealNetPort.lowerWith_cond (by realize_ppt) ?_
    (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  refine (oppt_opt3
    (o₁ := fun x : SimCtx × ℕ => reqGet (cap x.1.param.secParam) x.1.state.p1.req x.2)
    (o₂ := fun x : SimCtx × ℕ => x.1.state.p1.beaverE.lookup x.2)
    (o₃ := fun x : SimCtx × ℕ => x.1.state.p1.beaverV.lookup x.2)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) ?_ ?_).of_eq fun x => by
    cases reqGet (cap x.1.param.secParam) x.1.state.p1.req x.2 <;>
      cases x.1.state.p1.beaverE.lookup x.2 <;>
      cases x.1.state.p1.beaverV.lookup x.2 <;> rfl
  · exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  apply oppt_poll_eq
    (tag := fun p : (SimCtx × ℕ) × MulSpec × Bool × Bool =>
      finish1Poll
        (classifyOpen (p.1.1.state.hcom.stepInput 1
          (.queryOpen (linD (cap p.1.1.param.secParam) p.1.1.param.secParam
            p.1.2 p.2.1.idA))).1)
        (classifyOpen (p.1.1.state.hcom.stepInput 1
          (.queryOpen (linCheckU (cap p.1.1.param.secParam) p.1.1.param.secParam
            p.1.2 p.2.1.idU p.2.2.1))).1)
        p.2.2.1)
  · intro p t ht
    rw [ht]
    cases t <;> rfl
  · realize_ppt
  · exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  · exact fun _ => oppt_then (oppt_qIdealBack (by realize_ppt) (by realize_ppt))
      (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  · exact oppt_then (oppt_qIdealBack (by realize_ppt) (by realize_ppt))
      (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))

private theorem oppt_abortParty {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx (encProd encNat (encFinEnum (Fin 2)))) encNetOut fun x =>
      low x.1.param.replyBound
        (simAbortPartyWord (cap x.1.param.secParam) C x.2.1 x.2.2 x.1.state) := by
  dsimp only [simAbortPartyWord]
  refine hcomMulIdealNetPort.lowerWith_ite (by realize_ppt) ?_ ?_
  · by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [h0, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte]
      exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
    · simp only [h0, not_false_eq_true, decide_true, Bool.true_and]
      exact hcomMulIdealNetPort.lowerWith_cond (by realize_ppt)
        (oppt_then (oppt_qIdealBack (by realize_ppt) (by realize_ppt))
          (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)))
        (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))
  · by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte]
      exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
    · simp only [h1, not_false_eq_true, decide_true, Bool.true_and]
      exact hcomMulIdealNetPort.lowerWith_cond (by realize_ppt)
        (oppt_then (oppt_qIdealBack (by realize_ppt) (by realize_ppt))
          (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)))
        (hcomMulIdealNetPort.lowerWith_pure (by realize_ppt))

/-! ### Top-level `MulNetQ`, `HetMultiNetQ`, and `wordHandle` dispatch -/

private theorem oppt_simNetWord_unary {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx (encProd (encFinEnum (Fin 7)) encNat)) encNetOut fun z =>
      low z.1.param.replyBound (simNetWord (cap z.1.param.secParam) z.1.param.secParam C
        (mulNetQEquiv.symm (.inl (.inl z.2))) z.1.state) := by
  have hp : ComputableInPolyTime (fun z : SimCtx × Fin 7 × ℕ => (z.1, z.2.2))
      (encProd encSimCtx (encProd (encFinEnum (Fin 7)) encNat)) encCtxN := by realize_ppt
  refine IsOraclePPTOn.finite_cases (tagEncoding := encFinEnum (Fin 7))
    (tag := fun z : SimCtx × Fin 7 × ℕ => z.2.1)
    (branch := fun t (z : SimCtx × Fin 7 × ℕ) => low z.1.param.replyBound
      (simNetWord (cap z.1.param.secParam) z.1.param.secParam C
        (mulNetQEquiv.symm (.inl (.inl (t, z.2.2)))) z.1.state))
    (by realize_ppt) fun t => ?_
  fin_cases t
  · exact (oppt_initR hcap C).preprocess hp
  · exact (oppt_openD hcap C).preprocess hp
  · exact (oppt_openE hcap C).preprocess hp
  · exact (oppt_commitU hcap C).preprocess hp
  · exact (oppt_commitV hcap C).preprocess hp
  · exact (oppt_finish0 hcap C).preprocess hp
  · exact (oppt_finish1 hcap C).preprocess hp

private theorem oppt_simNetWord_pair {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx (encProd (encFinEnum (Fin 8)) (encProd encNat encNat)))
      encNetOut fun z =>
      low z.1.param.replyBound (simNetWord (cap z.1.param.secParam) z.1.param.secParam C
        (mulNetQEquiv.symm (.inl (.inr z.2))) z.1.state) := by
  have hp : ComputableInPolyTime (fun z : SimCtx × Fin 8 × ℕ × ℕ => (z.1, z.2.2))
      (encProd encSimCtx (encProd (encFinEnum (Fin 8)) (encProd encNat encNat))) encCtxNN := by
    realize_ppt
  refine IsOraclePPTOn.finite_cases (tagEncoding := encFinEnum (Fin 8))
    (tag := fun z : SimCtx × Fin 8 × ℕ × ℕ => z.2.1)
    (branch := fun t (z : SimCtx × Fin 8 × ℕ × ℕ) => low z.1.param.replyBound
      (simNetWord (cap z.1.param.secParam) z.1.param.secParam C
        (mulNetQEquiv.symm (.inl (.inr (t, z.2.2)))) z.1.state))
    (by realize_ppt) fun t => ?_
  fin_cases t
  · exact hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  · exact (oppt_startOT1 hcap C).preprocess hp
  · exact (oppt_commitOT1 hcap C).preprocess hp
  · exact (oppt_check0Com hcap C).preprocess hp
  · exact (oppt_sendChal1 hcap C).preprocess hp
  · exact (oppt_verifyChal1 hcap C).preprocess hp
  · exact (oppt_sendChal2 hcap C).preprocess hp
  · exact (oppt_verifyChal2 hcap C).preprocess hp

private theorem oppt_simNetWord {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx encMulNetQ) encNetOut fun x => low x.1.param.replyBound
      (simNetWord (cap x.1.param.secParam) x.1.param.secParam C x.2 x.1.state) := by
  have h3 : OPPT (encProd encSimCtx (encProd encBool (encProd encNat (encProd encNat encBits))))
      encNetOut fun z =>
      low z.1.param.replyBound (simNetWord (cap z.1.param.secParam) z.1.param.secParam C
        (mulNetQEquiv.symm (.inr (.inl z.2))) z.1.state) := by
    have hp : ComputableInPolyTime (fun z : SimCtx × Bool × ℕ × ℕ × List Bool => (z.1, z.2.2))
        (encProd encSimCtx (encProd encBool (encProd encNat (encProd encNat encBits))))
        encCtxNNB := by realize_ppt
    refine IsOraclePPTOn.finite_cases (tagEncoding := encBool)
      (tag := fun z : SimCtx × Bool × ℕ × ℕ × List Bool => z.2.1)
      (branch := fun b (z : SimCtx × Bool × ℕ × ℕ × List Bool) => low z.1.param.replyBound
        (simNetWord (cap z.1.param.secParam) z.1.param.secParam C
          (mulNetQEquiv.symm (.inr (.inl (b, z.2.2)))) z.1.state))
      (by realize_ppt) fun b => ?_
    cases b
    · exact (oppt_respondChal1 hcap C).preprocess hp
    · exact (oppt_respondChal2 hcap C).preprocess hp
  have hAll := IsOraclePPTOn.sumElimSnd
    (IsOraclePPTOn.sumElimSnd (oppt_simNetWord_unary hcap C) (oppt_simNetWord_pair hcap C))
    (IsOraclePPTOn.sumElimSnd h3 (oppt_abortParty hcap C))
  exact (oppt_preprocess_equiv mulNetQEquiv
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
    (fun _ => rfl) hAll).of_eq fun ⟨_, q⟩ => by cases q <;> rfl

private theorem cpt_liftOuterReply :
    ComputableInPolyTime
      (fun p : MulNetR × HComMulSimWordState =>
        ((Sum.inr (Sum.inl p.1) : RoutedNetR HComMulOutput HComMulCompNetR), p.2))
      encNetOut encRealOut := by
  have hr : ComputableInPolyTime
      (fun r : MulNetR => (Sum.inr (Sum.inl r) : RoutedNetR HComMulOutput HComMulCompNetR))
      encMulNetR hcomMulRealNetPort.reply := by
    have he := (ComputableInPolyTime.id' (encIn := encMulNetR)).encoding_comp
    exact (by realize_ppt : ComputableInPolyTime
      (fun r : MulNetR => true :: false :: encMulNetR r) encMulNetR encBits).of_enc_eq fun _ => rfl
  exact (hr.comp (.fst _ _)).prod (.snd _ _)

private theorem cpt_liftSubReply (j : Fin 2) :
    ComputableInPolyTime
      (fun p : RoutedNetR (HComMulSubOut j) (HComMulIdealNR j) × HComMulSimWordState =>
        ((Sum.inr (Sum.inr ⟨j, p.1⟩) : RoutedNetR HComMulOutput HComMulCompNetR), p.2))
      (encProd (hcomMulSubRoutedNetPort j).reply encHComMulSimWordState) encRealOut := by
  have hr : ComputableInPolyTime
      (fun r : RoutedNetR (HComMulSubOut j) (HComMulIdealNR j) =>
        (Sum.inr (Sum.inr ⟨j, r⟩) : RoutedNetR HComMulOutput HComMulCompNetR))
      (hcomMulSubRoutedNetPort j).reply hcomMulRealNetPort.reply := by
    have he :=
      (ComputableInPolyTime.id' (encIn := (hcomMulSubRoutedNetPort j).reply)).encoding_comp
    exact (by realize_ppt : ComputableInPolyTime
      (fun r => true :: true :: encProd (encFinite (Fin 2)) encBits
        (j, (hcomMulSubRoutedNetPort j).reply r))
      (hcomMulSubRoutedNetPort j).reply encBits).of_enc_eq fun _ => rfl
  exact (hr.comp (.fst _ _)).prod (.snd _ _)

private theorem oppt_compNet {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx hcomMulCompNetPort.query) encRealOut fun x =>
      low x.1.param.replyBound
        (simHandleWord cap x.1.param.secParam C (.inr x.2) x.1.state) := by
  let eIn := encProd encSimCtx hcomMulCompNetPort.query
  have hw : ComputableInPolyTime (fun x : SimCtx × HComMulCompNetQ => hcomMulCompNetPort.query x.2)
      eIn encBits := (ComputableInPolyTime.snd _ _).encoding_comp
  have htag : ComputableInPolyTime
      (fun x : SimCtx × HComMulCompNetQ => (hcomMulCompNetPort.query x.2).headD false)
      eIn encBool := by realize_ppt
  have hOuter : OPPT eIn encRealOut fun x =>
      low x.1.param.replyBound (simHandleWord cap x.1.param.secParam C
        (.inr (.outer (mulNetPort.queryDecoder.decode (hcomMulCompNetPort.query x.2).tail)))
        x.1.state) := by
    have hdec := mulNetPort.queryDecoder.computableInPolyTime
    have harg : ComputableInPolyTime (fun x : SimCtx × HComMulCompNetQ =>
        (x.1, mulNetPort.queryDecoder.decode (hcomMulCompNetPort.query x.2).tail))
        eIn (encProd encSimCtx encMulNetQ) := by realize_ppt
    exact oppt_map ((oppt_simNetWord hcap C).preprocess harg) cpt_liftOuterReply
  have hSub : OPPT eIn encRealOut fun x =>
      let w := hcomMulCompNetPort.query x.2
      let j := (Decoder.finite (Fin 2)).decode (undelimit w.tail)
      low x.1.param.replyBound (simHandleWord cap x.1.param.secParam C
        (.inr (.sub j ((hcomMulSubRoutedNetPort j).queryDecoder.decode (dropDelimited w.tail))))
        x.1.state) := by
    have hfin := (Decoder.finite (Fin 2)).computableInPolyTime
    refine IsOraclePPTOn.finite_cases (tagEncoding := encFinite (Fin 2))
      (tag := fun x : SimCtx × HComMulCompNetQ => (Decoder.finite (Fin 2)).decode
        (undelimit (hcomMulCompNetPort.query x.2).tail))
      (branch := fun j (x : SimCtx × HComMulCompNetQ) => low x.1.param.replyBound
        (simHandleWord cap x.1.param.secParam C
          (.inr (.sub j ((hcomMulSubRoutedNetPort j).queryDecoder.decode
            (dropDelimited (hcomMulCompNetPort.query x.2).tail)))) x.1.state))
      (by realize_ppt) fun j => ?_
    match j with
    | 0 =>
      have hdec := (hcomMulSubRoutedNetPort 0).queryDecoder.computableInPolyTime
      have harg : ComputableInPolyTime (fun x : SimCtx × HComMulCompNetQ =>
          (x.1, (hcomMulSubRoutedNetPort 0).queryDecoder.decode
            (dropDelimited (hcomMulCompNetPort.query x.2).tail)))
          eIn (encProd encSimCtx (hcomMulSubRoutedNetPort 0).query) := by realize_ppt
      exact oppt_map ((oppt_sub0 hcap C).preprocess harg) (cpt_liftSubReply 0)
    | 1 =>
      have hdec := (hcomMulSubRoutedNetPort 1).queryDecoder.computableInPolyTime
      have harg : ComputableInPolyTime (fun x : SimCtx × HComMulCompNetQ =>
          (x.1, (hcomMulSubRoutedNetPort 1).queryDecoder.decode
            (dropDelimited (hcomMulCompNetPort.query x.2).tail)))
          eIn (encProd encSimCtx (hcomMulSubRoutedNetPort 1).query) := by realize_ppt
      exact oppt_map ((oppt_sub1 hcap C).preprocess harg) (cpt_liftSubReply 1)
  refine (IsOraclePPTOn.cond htag hSub hOuter).of_eq fun ⟨ctx, q⟩ => ?_
  have hd := hcomMulCompNetPort.queryDecoder.decode_enc q
  cases q with
  | outer nq =>
    change low ctx.param.replyBound (simHandleWord cap ctx.param.secParam C
      (.inr (hcomMulCompNetPort.queryDecoder.decode (hcomMulCompNetPort.query (.outer nq))))
      ctx.state) = _
    rw [hd]
  | sub j subQ =>
    change low ctx.param.replyBound (simHandleWord cap ctx.param.secParam C
      (.inr (hcomMulCompNetPort.queryDecoder.decode (hcomMulCompNetPort.query (.sub j subQ))))
      ctx.state) = _
    rw [hd]

private theorem oppt_simHandleWord {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (C : Finset (Fin 2)) :
    OPPT (encProd encSimCtx hcomMulRealNetPort.query) encRealOut fun z =>
      low z.1.param.replyBound
        (simHandleWord cap z.1.param.secParam C z.2 z.1.state) := by
  have hInl : OPPT (encProd encSimCtx hcomMulPartyPort.query) encRealOut fun z =>
      low z.1.param.replyBound (pure (.inl none, z.1.state)) :=
    hcomMulIdealNetPort.lowerWith_pure (by realize_ppt)
  exact (IsOraclePPTOn.sumElimSnd hInl (oppt_compNet hcap C)).of_eq
    fun ⟨_, q⟩ => by cases q <;> rfl

/-- One activation of `hComMulSimWord cap`, lowered over `hcomMulIdealNetPort` and decoding its
query and state through `hcomMulRealNetPort` and `hcomMulSimWordStateDecoder`, is uniform strict
oracle PPT. -/
theorem isOraclePPTOn_hComMulSimWord_wordHandle {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits)
      (encProd encBits encBits) fun x =>
      wordHandle (hComMulSimWord cap) (WordInterface.net hcomMulIdealNetPort)
        (WordInterface.net hcomMulRealNetPort)
        (fun _ _ => WordCodec.ofDecoder hcomMulSimWordStateDecoder) x.1 x.2.1 x.2.2 := by
  let eX := encHandlerCall encP (encFinite Unit) encBits
  have hC : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.1.corrupted)
      eX (encFinite (Finset (Fin 2))) := by
    unfold eX encHandlerCall encP
    realize_ppt
  have harg : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      (SimCtx.mk x.1 (hcomMulSimWordStateDecoder.decode x.2.2),
        hcomMulRealNetPort.queryDecoder.decode x.2.1.2))
      eX (encProd encSimCtx hcomMulRealNetPort.query) := by
    unfold eX encHandlerCall encP
    realize_ppt
  exact ((IsOraclePPTOn.finite_cases hC fun C =>
    (oppt_simHandleWord hcap C).preprocess harg).map
      ((ComputableInPolyTime.fst _ _).encoding_comp.prod
        (ComputableInPolyTime.snd _ _).encoding_comp)).congr fun _ _ _ _ => rfl

end Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal

end
