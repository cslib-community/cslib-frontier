/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition

/-!
# State codec and step-level polynomial-time certificates for `dhSim`

Internal building blocks for
`CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/Certificates.lean`: provides the
binary `WordCodec` for `DhSimState`, a fixed two-slot representation `dhFlushSlots` of
`dhFlushBackdoor` (avoiding dynamic lists when lowering backdoor flush loops), and plain
polynomial-time / strict-PPT certificates for each pure and sampling step of `dhSim F`
(#8377 / #5293; static-corruption pull-based word model, not Definition 6 of [Canetti2020]).

## Main definitions

* `Cslib.Crypto.Protocols.UC.encDhExps`, `Cslib.Crypto.Protocols.UC.encAuthSlot`,
  `Cslib.Crypto.Protocols.UC.encDuplexState`, `Cslib.Crypto.Protocols.UC.encDhSimState`,
  `Cslib.Crypto.Protocols.UC.dhSimStateDecoder`, `Cslib.Crypto.Protocols.UC.dhSimWordCodec`:
  injective binary encodings, total decoder, and `WordCodec` for `DhSimState`.
* `Cslib.Crypto.Protocols.UC.dhFlushSlots`, `Cslib.Crypto.Protocols.UC.optQueryBackdoor`:
  two-slot representation of `dhFlushBackdoor` and optional single lowered backdoor query.

## Main results

* `Cslib.Crypto.Protocols.UC.lowerWith_dhCallBackdoors_eq`: lowering `dhCallBackdoors` on
  `dhFlushBackdoor` agrees with sequencing `optQueryBackdoor` on the two entries of `dhFlushSlots`.
* `Cslib.Crypto.Protocols.UC.computable_dhSyncAuth`,
  `Cslib.Crypto.Protocols.UC.computable_duplexRouted`,
  `Cslib.Crypto.Protocols.UC.computable_dhFlushSlots`,
  `Cslib.Crypto.Protocols.UC.isPPTOn_dhResolveExps`: uniform polynomial-time and strict-PPT
  certificates for the helper operations invoked by `dhSim F`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### Helper for transporting polynomial-time certificates across equal input encodings -/

/-- Precompose a polynomial-time function with a representation map preserving encodings. -/
private theorem computable_ofEncIn {α β γ : Type} {e₁ : α ↪ List Bool} {e₂ : β ↪ List Bool}
    {e₃ : γ ↪ List Bool} {g : β → γ} (hg : ComputableInPolyTime g e₂ e₃)
    (toB : α → β) (h : ∀ a, e₂ (toB a) = e₁ a) :
    ComputableInPolyTime (fun a => g (toB a)) e₁ e₃ :=
  hg.comp (ComputableInPolyTime.of_eq h)

/-! ### Binary state codec for `DhSimState` -/

/-- Binary encoding of `DhExps` as a framed pair of binary natural numbers `(exp0, exp1)`. -/
@[expose] def encDhExps : DhExps ↪ List Bool where
  toFun e := encPair encNat encNat (e.exp0, e.exp1)
  inj' a b h := by
    have h' := (encPair encNat encNat).injective h
    rcases a with ⟨_, _⟩; rcases b with ⟨_, _⟩
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl⟩; rfl

private def dhExpsDecoder : Decoder encDhExps :=
  (Decoder.pair Decoder.nat Decoder.nat).map
    (fun p => { exp0 := p.1, exp1 := p.2 }) (fun e => (e.exp0, e.exp1))
    (fun _ => rfl) (fun _ => rfl)

/-- Binary encoding of `AuthSlot` as `(released, msg)` so toggling `released` preserves length. -/
@[expose] def encAuthSlot : AuthSlot ↪ List Bool where
  toFun t := encPair encBool (encOption encBits) (t.released, t.msg)
  inj' a b h := by
    have h' := (encPair encBool (encOption encBits)).injective h
    rcases a with ⟨_, _⟩; rcases b with ⟨_, _⟩
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl⟩; rfl

private def authSlotDecoder : Decoder encAuthSlot :=
  (Decoder.pair Decoder.bool (Decoder.option Decoder.bits)).map
    (fun p => { msg := p.2, released := p.1 }) (fun t => (t.released, t.msg))
    (fun _ => rfl) (fun _ => rfl)

/-- Binary encoding of `DuplexState` as `(secParam, slot0, slot1)`. -/
@[expose] def encDuplexState : DuplexState ↪ List Bool where
  toFun d := encPair encNat (encPair encAuthSlot encAuthSlot) (d.secParam, d.slot0, d.slot1)
  inj' a b h := by
    have h' := (encPair encNat (encPair encAuthSlot encAuthSlot)).injective h
    rcases a with ⟨_, _, _⟩; rcases b with ⟨_, _, _⟩
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl, rfl⟩; rfl

private def duplexStateDecoder : Decoder encDuplexState :=
  (Decoder.pair Decoder.nat (Decoder.pair authSlotDecoder authSlotDecoder)).map
    (fun p => { secParam := p.1, slot0 := p.2.1, slot1 := p.2.2 })
    (fun d => (d.secParam, d.slot0, d.slot1))
    (fun _ => rfl) (fun _ => rfl)

/-- Binary encoding of `DhSimState` as `(exps, auth)`. -/
@[expose] def encDhSimState : DhSimState ↪ List Bool where
  toFun s := encPair (encOption encDhExps) encDuplexState (s.exps, s.auth)
  inj' a b h := by
    have h' := (encPair (encOption encDhExps) encDuplexState).injective h
    rcases a with ⟨_, _⟩; rcases b with ⟨_, _⟩
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl⟩; rfl

/-- Total polynomial-time decoder for `encDhSimState`. -/
def dhSimStateDecoder : Decoder encDhSimState :=
  (Decoder.pair (Decoder.option dhExpsDecoder) duplexStateDecoder).map
    (fun p => { exps := p.1, auth := p.2 }) (fun s => (s.exps, s.auth))
    (fun _ => rfl) (fun _ => rfl)

/-- `WordCodec` for `DhSimState` backed by `encDhSimState` and `dhSimStateDecoder`. -/
def dhSimWordCodec : WordCodec DhSimState where
  enc := encDhSimState
  decode := dhSimStateDecoder.decode
  decode_enc := dhSimStateDecoder.decode_enc

/-- `dhSimWordCodec.enc` is `encDhSimState`. -/
@[simp] theorem dhSimWordCodec_enc : dhSimWordCodec.enc = encDhSimState := by rfl

/-- `dhSimWordCodec.decode` is `dhSimStateDecoder.decode`. -/
@[simp] theorem dhSimWordCodec_decode : dhSimWordCodec.decode = dhSimStateDecoder.decode := by rfl

/-- Abbreviation for the corruption-routed `fauthDuplex` network `WordPort`. -/
abbrev duplexNetPort : WordPort (RoutedNetQ 2 AuthInput DuplexBackdoor)
    (RoutedNetR (List Bool) (Option (List Bool))) :=
  WordPort.sum duplexPartyPort duplexBackdoorPort

/-! ### Two-slot representation of `dhFlushBackdoor` -/

/-- Fixed two-slot representation of the at-most-two backdoor calls produced by
`dhFlushBackdoor F C d e auth`. -/
def dhFlushSlots (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2)) (d : F.Desc)
    (e : DhExps) (auth : DuplexState) : Option KeBackdoor × Option KeBackdoor :=
  let c0 := decide ((0 : Fin 2) ∈ C)
  let c1 := decide ((1 : Fin 2) ∈ C)
  if !c0 && !c1 then
    (if auth.slot1.released then some (.deliver 0) else none,
     if auth.slot0.released then some (.deliver 1) else none)
  else if !c0 && c1 then
    if auth.slot1.released then
      match auth.slot1.msg.bind (deriveKey F d e.exp0) with
      | some k => (some (.setKey k), some (.deliver 0))
      | none => (none, none)
    else (none, none)
  else if c0 && !c1 then
    if auth.slot0.released then
      match auth.slot0.msg.bind (deriveKey F d e.exp1) with
      | some k => (some (.setKey k), some (.deliver 1))
      | none => (none, none)
    else (none, none)
  else (none, none)

/-- Issue at most one lowered ideal backdoor query with reply truncation `limit`, discarding the
reply. -/
def optQueryBackdoor (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (limit : ℕ) (ob : Option KeBackdoor) :
    WordOracleComp Unit Unit :=
  match ob with
  | none => pure ()
  | some b =>
    (fun _ => ()) <$> (List.take limit <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), (dhIdealNetPort F descDecoder).query (.inr b)))

/-- On `none`, `optQueryBackdoor` is `pure ()`. -/
@[simp] theorem optQueryBackdoor_none (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (limit : ℕ) :
    optQueryBackdoor F descDecoder limit none = pure () := by rfl

/-- On `some b`, `optQueryBackdoor` performs one truncated query on `dhIdealNetPort`. -/
@[simp] theorem optQueryBackdoor_some (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (limit : ℕ) (b : KeBackdoor) :
    optQueryBackdoor F descDecoder limit (some b) =
      ((fun _ => ()) <$> (List.take limit <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), (dhIdealNetPort F descDecoder).query (.inr b)))) := by rfl

private theorem lowerWith_one_backdoor (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (limit : ℕ) (b : KeBackdoor) :
    ProbOracleComp.lowerWith (WordInterface.net (dhIdealNetPort F descDecoder)) limit
        ((fun _ => ()) <$> queryNet (NetQ := KeGroupNetQ) (NetR := KeGroupNetR F) (.inr b)) =
      optQueryBackdoor F descDecoder limit (some b) := by
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, queryNet,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.net,
    optQueryBackdoor_some, Functor.map_map]

/-- Lowering `dhCallBackdoors` on `dhFlushBackdoor` equals sequencing `optQueryBackdoor` on the two
optional slots of `dhFlushSlots`. -/
theorem lowerWith_dhCallBackdoors_eq (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (limit : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (e : DhExps)
    (auth : DuplexState) :
    ProbOracleComp.lowerWith (WordInterface.net (dhIdealNetPort F descDecoder)) limit
        (dhCallBackdoors F (dhFlushBackdoor F C d e auth)) =
      (do
        let slots := dhFlushSlots F C d e auth
        optQueryBackdoor F descDecoder limit slots.1
        optQueryBackdoor F descDecoder limit slots.2) := by
  have h0 : ProbOracleComp.lowerWith (WordInterface.net (dhIdealNetPort F descDecoder)) limit
      (dhCallBackdoors F []) = pure () := rfl
  have h1 (b : KeBackdoor) :
      ProbOracleComp.lowerWith (WordInterface.net (dhIdealNetPort F descDecoder)) limit
        (dhCallBackdoors F [b]) = optQueryBackdoor F descDecoder limit (some b) := by
    change ProbOracleComp.lowerWith _ limit
      (((fun _ => ()) <$> queryNet (NetQ := KeGroupNetQ) (NetR := KeGroupNetR F) (.inr b)) >>=
        fun _ => pure ()) = _
    rw [bind_pure]
    exact lowerWith_one_backdoor F descDecoder limit b
  have h2 (b₀ b₁ : KeBackdoor) :
      ProbOracleComp.lowerWith (WordInterface.net (dhIdealNetPort F descDecoder)) limit
        (dhCallBackdoors F [b₀, b₁]) =
      (optQueryBackdoor F descDecoder limit (some b₀) >>= fun _ =>
        optQueryBackdoor F descDecoder limit (some b₁)) := by
    change ProbOracleComp.lowerWith _ limit
      (((fun _ => ()) <$> queryNet (NetQ := KeGroupNetQ) (NetR := KeGroupNetR F) (.inr b₀)) >>=
        fun _ =>
          ((fun _ => ()) <$> queryNet (NetQ := KeGroupNetQ) (NetR := KeGroupNetR F) (.inr b₁)) >>=
            fun _ => pure ()) = _
    rw [bind_pure, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind]
    exact congrArg₂ (· >>= ·) (lowerWith_one_backdoor F descDecoder limit b₀)
      (funext fun _ => lowerWith_one_backdoor F descDecoder limit b₁)
  have h10 : (1 : Fin 2) - 0 = 1 := rfl
  have h11 : (1 : Fin 2) - 1 = 0 := rfl
  have hnil : (do optQueryBackdoor F descDecoder limit none
                  optQueryBackdoor F descDecoder limit none) = pure () := by
    simp only [optQueryBackdoor_none, pure_bind]
  by_cases hc0 : (0 : Fin 2) ∈ C <;> by_cases hc1 : (1 : Fin 2) ∈ C
  · simp only [dhFlushBackdoor, dhFlushSlots, hc0, hc1, not_true_eq_false, false_and, ↓reduceIte,
      List.nil_append, decide_true, Bool.not_true, Bool.and_false]
    exact h0.trans hnil.symm
  · cases hr0 : auth.slot0.released with
    | false =>
      simp only [dhFlushBackdoor, dhFlushSlots, hc0, hc1, h10, h11, DuplexState.get, hr0,
        not_true_eq_false, not_false_eq_true, false_and, true_and, Bool.false_eq_true, ↓reduceIte,
        List.nil_append, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.and_true,
        Bool.false_and, one_ne_zero]
      exact h0.trans hnil.symm
    | true =>
      cases hm : auth.slot0.msg.bind (deriveKey F d e.exp1) with
      | none =>
        simp only [dhFlushBackdoor, dhFlushSlots, hc0, hc1, h10, h11, DuplexState.get, DhExps.get,
          hr0, hm, not_true_eq_false, not_false_eq_true, false_and, true_and, ↓reduceIte,
          List.nil_append, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.and_true,
          Bool.false_and, one_ne_zero]
        exact h0.trans hnil.symm
      | some k =>
        simp only [dhFlushBackdoor, dhFlushSlots, hc0, hc1, h10, h11, DuplexState.get, DhExps.get,
          hr0, hm, not_true_eq_false, not_false_eq_true, false_and, true_and, ↓reduceIte,
          List.nil_append, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.and_true,
          Bool.false_and, one_ne_zero]
        exact h2 (.setKey k) (.deliver 1)
  · cases hr1 : auth.slot1.released with
    | false =>
      simp only [dhFlushBackdoor, dhFlushSlots, hc0, hc1, h10, h11, DuplexState.get, hr1,
        not_true_eq_false, not_false_eq_true, false_and, true_and, Bool.false_eq_true, ↓reduceIte,
        List.append_nil, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.and_true,
        Bool.and_false, one_ne_zero]
      exact h0.trans hnil.symm
    | true =>
      cases hm : auth.slot1.msg.bind (deriveKey F d e.exp0) with
      | none =>
        simp only [dhFlushBackdoor, dhFlushSlots, hc0, hc1, h10, h11, DuplexState.get, DhExps.get,
          hr1, hm, not_true_eq_false, not_false_eq_true, false_and, true_and, ↓reduceIte,
          List.append_nil, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.and_true,
          Bool.and_false, one_ne_zero]
        exact h0.trans hnil.symm
      | some k =>
        simp only [dhFlushBackdoor, dhFlushSlots, hc0, hc1, h10, h11, DuplexState.get, DhExps.get,
          hr1, hm, not_true_eq_false, not_false_eq_true, false_and, true_and, ↓reduceIte,
          List.append_nil, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.and_true,
          Bool.and_false, one_ne_zero]
        exact h2 (.setKey k) (.deliver 0)
  · cases hr1 : auth.slot1.released <;> cases hr0 : auth.slot0.released
    · simp only [dhFlushBackdoor, dhFlushSlots, hc0, hc1, h10, h11, DuplexState.get, hr0, hr1,
        not_false_eq_true, true_and, Bool.false_eq_true, ↓reduceIte, List.nil_append,
        decide_false, Bool.not_false, Bool.and_true, one_ne_zero]
      exact h0.trans hnil.symm
    · simp only [dhFlushBackdoor, dhFlushSlots, hc0, hc1, h10, h11, DuplexState.get, hr0, hr1,
        not_false_eq_true, true_and, Bool.false_eq_true, ↓reduceIte, List.nil_append,
        decide_false, Bool.not_false, Bool.and_true, one_ne_zero, optQueryBackdoor_none]
      exact h1 (.deliver 1)
    · simp only [dhFlushBackdoor, dhFlushSlots, hc0, hc1, h10, h11, DuplexState.get, hr0, hr1,
        not_false_eq_true, true_and, Bool.false_eq_true, ↓reduceIte, List.append_nil,
        decide_false, Bool.not_false, Bool.and_true, one_ne_zero, optQueryBackdoor_none]
      exact h1 (.deliver 0)
    · simp only [dhFlushBackdoor, dhFlushSlots, hc0, hc1, h10, h11, DuplexState.get, hr0, hr1,
        not_false_eq_true, true_and, ↓reduceIte, List.cons_append, List.nil_append,
        decide_false, Bool.not_false, Bool.and_true, one_ne_zero]
      exact h2 (.deliver 0) (.deliver 1)

/-! ### Polynomial-time certificates for pure `dhSim` helpers -/

private theorem computable_shareWord (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p : F.Desc × ℕ => shareWord F p.1 p.2)
      (encPair F.encDesc encNat) encBits :=
  F.computableInPolyTime_smul_comp
    (ComputableInPolyTime.fst F.encDesc encNat)
    (ComputableInPolyTime.snd F.encDesc encNat)
    (F.computableInPolyTime_encode_generator (ComputableInPolyTime.fst F.encDesc encNat))

private theorem computable_deriveKey (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p : F.Desc × ℕ × List Bool => deriveKey F p.1 p.2.1 p.2.2)
      (encPair F.encDesc (encPair encNat encBits)) (encOption encBits) := by
  let enc := encPair F.encDesc (encPair encNat encBits)
  have hd : ComputableInPolyTime (fun p : F.Desc × ℕ × List Bool => p.1) enc F.encDesc := by
    unfold enc; fun_prop
  have he : ComputableInPolyTime (fun p : F.Desc × ℕ × List Bool => p.2.1) enc encNat := by
    unfold enc; fun_prop
  have hw : ComputableInPolyTime (fun p : F.Desc × ℕ × List Bool => p.2.2) enc encBits := by
    unfold enc; fun_prop
  exact (F.computableInPolyTime_isElem_app hd hw).ite'
    ((ComputableInPolyTime.optionSome encBits).comp (F.computableInPolyTime_smul_comp hd he hw))
    (.const none)

private theorem computable_slotMsg :
    ComputableInPolyTime AuthSlot.msg encAuthSlot (encOption encBits) :=
  computable_ofEncIn (ComputableInPolyTime.snd encBool (encOption encBits))
    (fun t : AuthSlot => (t.released, t.msg)) fun _ => rfl

private theorem computable_slotRel :
    ComputableInPolyTime AuthSlot.released encAuthSlot encBool :=
  computable_ofEncIn (ComputableInPolyTime.fst encBool (encOption encBits))
    (fun t : AuthSlot => (t.released, t.msg)) fun _ => rfl

private theorem computable_mkSlot {α : Type} {enc : α ↪ List Bool}
    {m : α → Option (List Bool)} {r : α → Bool}
    (hm : ComputableInPolyTime m enc (encOption encBits))
    (hr : ComputableInPolyTime r enc encBool) :
    ComputableInPolyTime (fun a => ({ msg := m a, released := r a } : AuthSlot)) enc
      encAuthSlot :=
  (hr.prod hm).of_enc_eq fun _ => rfl

private theorem computable_submitSlot :
    ComputableInPolyTime (fun p : AuthSlot × List Bool => p.1.submit (fun _ => true) p.2)
      (encPair encAuthSlot encBits) encAuthSlot := by
  let enc := encPair encAuthSlot encBits
  have hs := ComputableInPolyTime.fst encAuthSlot encBits
  have hw := ComputableInPolyTime.snd encAuthSlot encBits
  have hnone : ComputableInPolyTime (fun p : AuthSlot × List Bool => p.1.msg.isNone) enc
      encBool :=
    ((ComputableInPolyTime.of_finite Bool.not (encIn := encBool) (encOut := encBool)).comp
      (computable_slotMsg.comp hs).optionIsSome).of_enc_eq fun p => by
        simp only [Function.comp_apply]
        cases p.1.msg <;> rfl
  have hnew := computable_mkSlot ((ComputableInPolyTime.optionSome encBits).comp hw)
    (computable_slotRel.comp hs)
  exact (hnone.ite' hnew hs).of_enc_eq fun p => by
    simp only [AuthSlot.submit, Bool.and_true]
    cases p.1.msg <;> rfl

private theorem computable_releaseSlot :
    ComputableInPolyTime AuthSlot.release encAuthSlot encAuthSlot :=
  (computable_slotMsg.optionIsSome.ite'
    (computable_mkSlot computable_slotMsg (.const true))
    ComputableInPolyTime.id').of_enc_eq fun ⟨m, r⟩ => by cases m <;> rfl

private theorem computable_readSlot :
    ComputableInPolyTime AuthSlot.read encAuthSlot (encOption encBits) :=
  computable_slotRel.ite' computable_slotMsg (.const none)

/-- Constructing a `DuplexState` from polynomial-time components is polynomial time. -/
theorem computable_mkDuplex {α : Type} {enc : α ↪ List Bool}
    {sp : α → ℕ} {s0 s1 : α → AuthSlot}
    (hsp : ComputableInPolyTime sp enc encNat)
    (hs0 : ComputableInPolyTime s0 enc encAuthSlot)
    (hs1 : ComputableInPolyTime s1 enc encAuthSlot) :
    ComputableInPolyTime (fun a => ({ secParam := sp a, slot0 := s0 a, slot1 := s1 a } :
      DuplexState)) enc encDuplexState :=
  (hsp.prod (hs0.prod hs1)).of_enc_eq fun _ => rfl

/-- Projecting `DuplexState.secParam` is polynomial time under `encDuplexState`. -/
private theorem computable_duplexSecParam :
    ComputableInPolyTime DuplexState.secParam encDuplexState encNat :=
  computable_ofEncIn (ComputableInPolyTime.fst encNat (encPair encAuthSlot encAuthSlot))
    (fun d : DuplexState => (d.secParam, d.slot0, d.slot1)) fun _ => rfl

/-- Projecting `DuplexState.slot0` is polynomial time under `encDuplexState`. -/
theorem computable_duplexSlot0 :
    ComputableInPolyTime DuplexState.slot0 encDuplexState encAuthSlot :=
  computable_ofEncIn ((ComputableInPolyTime.fst encAuthSlot encAuthSlot).comp
    (ComputableInPolyTime.snd encNat (encPair encAuthSlot encAuthSlot)))
    (fun d : DuplexState => (d.secParam, d.slot0, d.slot1)) fun _ => rfl

/-- Projecting `DuplexState.slot1` is polynomial time under `encDuplexState`. -/
theorem computable_duplexSlot1 :
    ComputableInPolyTime DuplexState.slot1 encDuplexState encAuthSlot :=
  computable_ofEncIn ((ComputableInPolyTime.snd encAuthSlot encAuthSlot).comp
    (ComputableInPolyTime.snd encNat (encPair encAuthSlot encAuthSlot)))
    (fun d : DuplexState => (d.secParam, d.slot0, d.slot1)) fun _ => rfl

private theorem computable_exp0 : ComputableInPolyTime DhExps.exp0 encDhExps encNat :=
  computable_ofEncIn (ComputableInPolyTime.fst encNat encNat)
    (fun e : DhExps => (e.exp0, e.exp1)) fun _ => rfl

private theorem computable_exp1 : ComputableInPolyTime DhExps.exp1 encDhExps encNat :=
  computable_ofEncIn (ComputableInPolyTime.snd encNat encNat)
    (fun e : DhExps => (e.exp0, e.exp1)) fun _ => rfl

private theorem computable_mkExps {α : Type} {enc : α ↪ List Bool} {e0 e1 : α → ℕ}
    (h0 : ComputableInPolyTime e0 enc encNat) (h1 : ComputableInPolyTime e1 enc encNat) :
    ComputableInPolyTime (fun a => ({ exp0 := e0 a, exp1 := e1 a } : DhExps)) enc encDhExps :=
  (h0.prod h1).of_enc_eq fun _ => rfl

/-- Projecting `KeGroupStatus.desc` from `keBackdoorPort.reply` is polynomial time. -/
theorem computable_statusDesc (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    ComputableInPolyTime KeGroupStatus.desc (keBackdoorPort F descDecoder).reply F.encDesc :=
  computable_ofEncIn (ComputableInPolyTime.fst F.encDesc (encPair encBool encBool))
    (fun st : KeGroupStatus F => (st.desc, st.req0, st.req1))
    fun st => (keBackdoorPort_reply F descDecoder st).symm

private theorem computable_statusReq0 (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    ComputableInPolyTime KeGroupStatus.req0 (keBackdoorPort F descDecoder).reply encBool :=
  computable_ofEncIn ((ComputableInPolyTime.fst encBool encBool).comp
    (ComputableInPolyTime.snd F.encDesc (encPair encBool encBool)))
    (fun st : KeGroupStatus F => (st.desc, st.req0, st.req1))
    fun st => (keBackdoorPort_reply F descDecoder st).symm

private theorem computable_statusReq1 (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    ComputableInPolyTime KeGroupStatus.req1 (keBackdoorPort F descDecoder).reply encBool :=
  computable_ofEncIn ((ComputableInPolyTime.snd encBool encBool).comp
    (ComputableInPolyTime.snd F.encDesc (encPair encBool encBool)))
    (fun st : KeGroupStatus F => (st.desc, st.req0, st.req1))
    fun st => (keBackdoorPort_reply F descDecoder st).symm

/-- `dhSyncAuth` is computable in polynomial time. -/
theorem computable_dhSyncAuth (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    ComputableInPolyTime
      (fun p : Finset (Fin 2) × KeGroupStatus F × DhExps × DuplexState =>
        dhSyncAuth F p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encFinite (Finset (Fin 2)))
        (encPair (keBackdoorPort F descDecoder).reply (encPair encDhExps encDuplexState)))
      encDuplexState := by
  let enc := encPair (encFinite (Finset (Fin 2)))
    (encPair (keBackdoorPort F descDecoder).reply (encPair encDhExps encDuplexState))
  have hC : ComputableInPolyTime
      (fun p : Finset (Fin 2) × KeGroupStatus F × DhExps × DuplexState => p.1) enc
      (encFinite (Finset (Fin 2))) := by unfold enc; fun_prop
  have hst : ComputableInPolyTime
      (fun p : Finset (Fin 2) × KeGroupStatus F × DhExps × DuplexState => p.2.1) enc
      (keBackdoorPort F descDecoder).reply := by unfold enc; fun_prop
  have he : ComputableInPolyTime
      (fun p : Finset (Fin 2) × KeGroupStatus F × DhExps × DuplexState => p.2.2.1) enc
      encDhExps := by unfold enc; fun_prop
  have ha : ComputableInPolyTime
      (fun p : Finset (Fin 2) × KeGroupStatus F × DhExps × DuplexState => p.2.2.2) enc
      encDuplexState := by unfold enc; fun_prop
  have hd := (computable_statusDesc F descDecoder).comp hst
  have hnot0 : ComputableInPolyTime (fun C : Finset (Fin 2) => decide ((0 : Fin 2) ∉ C))
      (encFinite (Finset (Fin 2))) encBool := ComputableInPolyTime.of_finite _
  have hnot1 : ComputableInPolyTime (fun C : Finset (Fin 2) => decide ((1 : Fin 2) ∉ C))
      (encFinite (Finset (Fin 2))) encBool := ComputableInPolyTime.of_finite _
  have hc0 := (hnot0.comp hC).bool_and' ((computable_statusReq0 F descDecoder).comp hst)
  have hc1 := (hnot1.comp hC).bool_and' ((computable_statusReq1 F descDecoder).comp hst)
  have hs0 := computable_duplexSlot0.comp ha
  have hs1 := computable_duplexSlot1.comp ha
  have hw0 := (computable_shareWord F).comp (hd.prod (computable_exp0.comp he))
  have hw1 := (computable_shareWord F).comp (hd.prod (computable_exp1.comp he))
  have hn0 := hc0.ite' (computable_submitSlot.comp (hs0.prod hw0)) hs0
  have hn1 := hc1.ite' (computable_submitSlot.comp (hs1.prod hw1)) hs1
  refine (computable_mkDuplex (computable_duplexSecParam.comp ha) hn0 hn1).of_enc_eq fun p => ?_
  by_cases h0 : (0 : Fin 2) ∈ p.1 <;> by_cases h1 : (1 : Fin 2) ∈ p.1 <;>
    cases hr0 : p.2.1.req0 <;> cases hr1 : p.2.1.req1 <;>
    simp [dhSyncAuth, KeGroupStatus.req, DuplexState.get, DuplexState.set, DhExps.get,
      h0, h1, hr0, hr1]

/-- `DuplexState.routed (fun _ _ => true)` is computable in polynomial time. -/
theorem computable_duplexRouted :
    ComputableInPolyTime
      (fun p : Finset (Fin 2) × DuplexState × RoutedNetQ 2 AuthInput DuplexBackdoor =>
        DuplexState.routed (fun _ _ => true) p.1 p.2.2 p.2.1)
      (encPair (encFinite (Finset (Fin 2))) (encPair encDuplexState duplexNetPort.query))
      (encPair duplexNetPort.reply encDuplexState) := by
  let ctxEnc := encPair (encFinite (Finset (Fin 2))) encDuplexState
  let resEnc := encPair duplexNetPort.reply encDuplexState
  let encIn := encPair (encFinite (Finset (Fin 2))) (encPair encDuplexState duplexNetPort.query)
  have hre : ComputableInPolyTime
      (fun p : Finset (Fin 2) × DuplexState × RoutedNetQ 2 AuthInput DuplexBackdoor =>
        ((p.1, p.2.1), p.2.2))
      encIn (encPair ctxEnc duplexNetPort.query) := by unfold encIn ctxEnc; fun_prop
  have hparty : ComputableInPolyTime
      (fun p : (Finset (Fin 2) × DuplexState) × (Fin 2 × AuthInput) =>
        DuplexState.routed (fun _ _ => true) p.1.1 (.inl p.2) p.1.2)
      (encPair ctxEnc duplexPartyPort.query) resEnc := by
    let pEnc := encPair ctxEnc (encPair (encFinEnum (Fin 2)) (encOption encBits))
    let P := (Finset (Fin 2) × DuplexState) × (Fin 2 × Option (List Bool))
    have hC : ComputableInPolyTime (fun p : P => p.1.1) pEnc (encFinite (Finset (Fin 2))) := by
      unfold pEnc ctxEnc P; fun_prop
    have ha : ComputableInPolyTime (fun p : P => p.1.2) pEnc encDuplexState := by
      unfold pEnc ctxEnc P; fun_prop
    have hi : ComputableInPolyTime (fun p : P => p.2.1) pEnc (encFinEnum (Fin 2)) := by
      unfold pEnc ctxEnc P; fun_prop
    have ho : ComputableInPolyTime (fun p : P => p.2.2) pEnc (encOption encBits) := by
      unfold pEnc ctxEnc P; fun_prop
    have hmem : ComputableInPolyTime (fun p : Finset (Fin 2) × Fin 2 => decide (p.2 ∈ p.1))
        (encPair (encFinite (Finset (Fin 2))) (encFinEnum (Fin 2))) encBool :=
      ComputableInPolyTime.of_finite _
    have his0 : ComputableInPolyTime (fun i : Fin 2 => decide (i = 0))
        (encFinEnum (Fin 2)) encBool := ComputableInPolyTime.of_finite _
    have hsp := computable_duplexSecParam.comp ha
    have hs0 := computable_duplexSlot0.comp ha
    have hs1 := computable_duplexSlot1.comp ha
    let inlNone : RoutedNetR (List Bool) (Option (List Bool)) := Sum.inl none
    have hnoneRep : ComputableInPolyTime (fun _ : P => inlNone) pEnc duplexNetPort.reply :=
      .const inlNone
    have hrecvOpt : ComputableInPolyTime
        (fun p : P => if p.2.1 = 0 then p.1.2.slot1.read else p.1.2.slot0.read)
        pEnc duplexPartyPort.reply :=
      ((his0.comp hi).ite' (computable_readSlot.comp hs1)
        (computable_readSlot.comp hs0)).of_enc_eq fun p => by
        by_cases h : p.2.1 = 0 <;> simp [h]
    have hrecvRep : ComputableInPolyTime
        (fun p : P => (Sum.inl (if p.2.1 = 0 then p.1.2.slot1.read else p.1.2.slot0.read) :
          RoutedNetR (List Bool) (Option (List Bool))))
        pEnc duplexNetPort.reply :=
      (ComputableInPolyTime.sumInl duplexPartyPort.reply duplexBackdoorPort.reply).comp hrecvOpt
    have hsendSt : ComputableInPolyTime
        (fun q : P × List Bool =>
          let d := q.1.1.2
          ({ secParam := d.secParam
             slot0 := if q.1.2.1 = 0 then d.slot0.submit (fun _ => true) q.2 else d.slot0
             slot1 := if q.1.2.1 = 0 then d.slot1 else d.slot1.submit (fun _ => true) q.2 } :
            DuplexState)) (encPair pEnc encBits) encDuplexState := by
      have hf := ComputableInPolyTime.fst pEnc encBits
      have hw := ComputableInPolyTime.snd pEnc encBits
      have h0 := (his0.comp hi).comp hf
      have s0 := hs0.comp hf
      have s1 := hs1.comp hf
      exact (computable_mkDuplex (hsp.comp hf)
        (h0.ite' (computable_submitSlot.comp (s0.prod hw)) s0)
        (h0.ite' s1 (computable_submitSlot.comp (s1.prod hw)))).of_enc_eq fun q => by
        by_cases h : q.1.2.1 = 0 <;> simp [h]
    have hbody := ho.optionElimWithInput
      (fallback := fun p : P =>
        ((Sum.inl (if p.2.1 = 0 then p.1.2.slot1.read else p.1.2.slot0.read) :
          RoutedNetR (List Bool) (Option (List Bool))), p.1.2))
      (body := fun p w =>
        (inlNone,
          { secParam := p.1.2.secParam
            slot0 := if p.2.1 = 0 then p.1.2.slot0.submit (fun _ => true) w else p.1.2.slot0
            slot1 := if p.2.1 = 0 then p.1.2.slot1 else p.1.2.slot1.submit (fun _ => true) w }))
      (hrecvRep.prod ha) ((hnoneRep.comp (ComputableInPolyTime.fst pEnc encBits)).prod hsendSt)
    have hfull := (hmem.comp (hC.prod hi)).ite' hbody (hnoneRep.prod ha)
    refine (computable_ofEncIn hfull
      (fun p : (Finset (Fin 2) × DuplexState) × (Fin 2 × AuthInput) =>
        (p.1, (p.2.1, match p.2.2 with | .recv => none | .send w => some w)))
      (fun ⟨c, i, x⟩ => by
        change frame (ctxEnc c) ++ _ = frame (ctxEnc c) ++ _
        rw [duplexPartyPort_query]
        rfl)).of_enc_eq fun ⟨⟨C, d⟩, i, x⟩ => ?_
    apply congrArg resEnc
    by_cases hm : i ∈ C <;> fin_cases i <;> cases x <;>
      simp only [DuplexState.routed, routedPure, routeNet, hm, ↓reduceIte, inlNone,
        Function.comp_apply, decide_true, decide_false, Bool.false_eq_true, Option.elim_none,
        Option.elim_some] <;> rfl
  have hback : ComputableInPolyTime
      (fun p : (Finset (Fin 2) × DuplexState) × DuplexBackdoor =>
        DuplexState.routed (fun _ _ => true) p.1.1 (.inr p.2) p.1.2)
      (encPair ctxEnc duplexBackdoorPort.query) resEnc := by
    let bEnc := encPair ctxEnc (encPair encBool encBool)
    let B := (Finset (Fin 2) × DuplexState) × (Bool × Bool)
    have ha : ComputableInPolyTime (fun p : B => p.1.2) bEnc encDuplexState := by
      unfold bEnc ctxEnc B; fun_prop
    have hisRel : ComputableInPolyTime (fun p : B => p.2.1) bEnc encBool := by
      unfold bEnc ctxEnc B; fun_prop
    have his1 : ComputableInPolyTime (fun p : B => p.2.2) bEnc encBool := by
      unfold bEnc ctxEnc B; fun_prop
    have hs0 := computable_duplexSlot0.comp ha
    have hs1 := computable_duplexSlot1.comp ha
    have hsp := computable_duplexSecParam.comp ha
    have hleakOpt : ComputableInPolyTime
        (fun p : B => if p.2.2 then p.1.2.slot1.msg else p.1.2.slot0.msg)
        bEnc duplexBackdoorPort.reply :=
      (his1.ite' (computable_slotMsg.comp hs1) (computable_slotMsg.comp hs0)).of_enc_eq fun p => by
        cases p.2.2 <;> simp
    have hleakRep : ComputableInPolyTime
        (fun p : B => (Sum.inr (if p.2.2 then p.1.2.slot1.msg else p.1.2.slot0.msg) :
          RoutedNetR (List Bool) (Option (List Bool)))) bEnc duplexNetPort.reply :=
      (ComputableInPolyTime.sumInr duplexPartyPort.reply duplexBackdoorPort.reply).comp hleakOpt
    have hrelSt := computable_mkDuplex hsp
      (his1.ite' hs0 (computable_releaseSlot.comp hs0))
      (his1.ite' (computable_releaseSlot.comp hs1) hs1)
    let inrNone : RoutedNetR (List Bool) (Option (List Bool)) := Sum.inr none
    have hfull := hisRel.ite' ((ComputableInPolyTime.const inrNone).prod hrelSt)
      (hleakRep.prod ha)
    refine (computable_ofEncIn hfull
      (fun p : (Finset (Fin 2) × DuplexState) × DuplexBackdoor =>
        (p.1, match p.2 with
          | .leak i => (false, decide (i = 1))
          | .release i => (true, decide (i = 1))))
      (fun ⟨c, q⟩ => by
        change frame (ctxEnc c) ++ _ = frame (ctxEnc c) ++ _
        rw [duplexBackdoorPort_query]
        rfl)).of_enc_eq fun ⟨⟨C, d⟩, q⟩ => ?_
    apply congrArg resEnc
    cases q with
    | leak i => fin_cases i <;> rfl
    | release i => fin_cases i <;> rfl
  have hsum := ComputableInPolyTime.sumElimSnd
    (left := fun (c : Finset (Fin 2) × DuplexState) (q : Fin 2 × AuthInput) =>
      DuplexState.routed (fun _ _ => true) c.1 (.inl q) c.2)
    (right := fun (c : Finset (Fin 2) × DuplexState) (q : DuplexBackdoor) =>
      DuplexState.routed (fun _ _ => true) c.1 (.inr q) c.2)
    hparty hback
  exact (hsum.comp hre).of_enc_eq fun ⟨C, d, q⟩ => by
    apply congrArg resEnc
    cases q <;> rfl

/-- `dhFlushSlots` is computable in polynomial time. -/
theorem computable_dhFlushSlots (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    ComputableInPolyTime
      (fun p : Finset (Fin 2) × F.Desc × DhExps × DuplexState =>
        dhFlushSlots F p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encFinite (Finset (Fin 2)))
        (encPair F.encDesc (encPair encDhExps encDuplexState)))
      (encPair (encOption (keBackdoorPort F descDecoder).query)
        (encOption (keBackdoorPort F descDecoder).query)) := by
  let enc := encPair (encFinite (Finset (Fin 2)))
    (encPair F.encDesc (encPair encDhExps encDuplexState))
  let optEnc := encOption (keBackdoorPort F descDecoder).query
  let outEnc := encPair optEnc optEnc
  let P := Finset (Fin 2) × F.Desc × DhExps × DuplexState
  have hC : ComputableInPolyTime (fun p : P => p.1) enc (encFinite (Finset (Fin 2))) := by
    unfold enc P; fun_prop
  have hd : ComputableInPolyTime (fun p : P => p.2.1) enc F.encDesc := by unfold enc P; fun_prop
  have he : ComputableInPolyTime (fun p : P => p.2.2.1) enc encDhExps := by unfold enc P; fun_prop
  have ha : ComputableInPolyTime (fun p : P => p.2.2.2) enc encDuplexState := by
    unfold enc P; fun_prop
  have hs0 := computable_duplexSlot0.comp ha
  have hs1 := computable_duplexSlot1.comp ha
  have hsetKey : ComputableInPolyTime KeBackdoor.setKey encBits
      (keBackdoorPort F descDecoder).query :=
    ((ComputableInPolyTime.sumInr encUnit (encSum encBool encBits)).comp
      (ComputableInPolyTime.sumInr encBool encBits)).of_enc_eq fun k => by
      simp [keBackdoorPort_query]
  let emptyPair : Option KeBackdoor × Option KeBackdoor := (none, none)
  have forCorrupt (j : Fin 2) (slotF : P → AuthSlot) (expF : P → ℕ)
      (hslot : ComputableInPolyTime slotF enc encAuthSlot)
      (hexp : ComputableInPolyTime expF enc encNat) :
      ComputableInPolyTime
        (fun p : P =>
          if (slotF p).released then
            match (slotF p).msg.bind (deriveKey F p.2.1 (expF p)) with
            | some k => (some (KeBackdoor.setKey k), some (KeBackdoor.deliver j))
            | none => emptyPair
          else emptyPair) enc outEnc := by
    have hdk : ComputableInPolyTime
        (fun p : P => (slotF p).msg.bind (deriveKey F p.2.1 (expF p))) enc (encOption encBits) := by
      have hbody : ComputableInPolyTime
          (fun q : P × List Bool => deriveKey F q.1.2.1 (expF q.1) q.2)
          (encPair enc encBits) (encOption encBits) :=
        (computable_deriveKey F).comp
          ((hd.comp (ComputableInPolyTime.fst enc encBits)).prod
            ((hexp.comp (ComputableInPolyTime.fst enc encBits)).prod
              (ComputableInPolyTime.snd enc encBits)))
      exact ((computable_slotMsg.comp hslot).optionElimWithInput (.const none) hbody).of_enc_eq
        fun p => by
          simp only [Function.comp_apply]
          cases (slotF p).msg <;> rfl
    have hsomeDel : ComputableInPolyTime
        (fun _ : P × List Bool => some (KeBackdoor.deliver j)) (encPair enc encBits) optEnc :=
      .const (some (KeBackdoor.deliver j))
    have hpair := hdk.optionElimWithInput (fallback := fun _ => emptyPair)
      (body := fun _ k => (some (KeBackdoor.setKey k), some (KeBackdoor.deliver j)))
      (.const emptyPair)
      (((ComputableInPolyTime.optionSome _).comp
        (hsetKey.comp (ComputableInPolyTime.snd enc encBits))).prod hsomeDel)
    exact ((computable_slotRel.comp hslot).ite' hpair (.const emptyPair)).of_enc_eq fun p => by
      change outEnc _ = outEnc _
      apply congrArg outEnc
      simp only [Function.comp_apply]
      split_ifs
      · cases (slotF p).msg.bind (deriveKey F p.2.1 (expF p)) <;> rfl
      · rfl
  have hdel0 : ComputableInPolyTime (fun _ : P => some (KeBackdoor.deliver 0)) enc optEnc :=
    .const (some (KeBackdoor.deliver 0))
  have hdel1 : ComputableInPolyTime (fun _ : P => some (KeBackdoor.deliver 1)) enc optEnc :=
    .const (some (KeBackdoor.deliver 1))
  have hnoneB : ComputableInPolyTime (fun _ : P => (none : Option KeBackdoor)) enc optEnc :=
    .const none
  have hboth : ComputableInPolyTime
      (fun p : P =>
        (if p.2.2.2.slot1.released then some (KeBackdoor.deliver 0) else none,
         if p.2.2.2.slot0.released then some (KeBackdoor.deliver 1) else none)) enc outEnc :=
    ((computable_slotRel.comp hs1).ite' hdel0 hnoneB).prod
      ((computable_slotRel.comp hs0).ite' hdel1 hnoneB)
  have h0only := forCorrupt 0 (fun p => p.2.2.2.slot1) (fun p => p.2.2.1.exp0) hs1
    (computable_exp0.comp he)
  have h1only := forCorrupt 1 (fun p => p.2.2.2.slot0) (fun p => p.2.2.1.exp1) hs0
    (computable_exp1.comp he)
  refine ComputableInPolyTime.finite_cases (tag := fun p : P => p.1)
    (branch := fun tag p => dhFlushSlots F tag p.2.1 p.2.2.1 p.2.2.2) hC fun tag => ?_
  by_cases h0 : (0 : Fin 2) ∈ tag <;> by_cases h1 : (1 : Fin 2) ∈ tag
  · exact (ComputableInPolyTime.const emptyPair).of_enc_eq fun p => by
      change outEnc _ = outEnc _; apply congrArg outEnc
      simp only [dhFlushSlots, emptyPair, h0, h1, decide_true, Bool.not_true, Bool.and_false,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · exact h1only.of_enc_eq fun p => by
      change outEnc _ = outEnc _; apply congrArg outEnc
      simp only [dhFlushSlots, emptyPair, h0, h1, decide_true, decide_false, Bool.not_true,
        Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · exact h0only.of_enc_eq fun p => by
      change outEnc _ = outEnc _; apply congrArg outEnc
      simp only [dhFlushSlots, emptyPair, h0, h1, decide_true, decide_false, Bool.not_true,
        Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · exact hboth.of_enc_eq fun p => by
      change outEnc _ = outEnc _; apply congrArg outEnc
      simp only [dhFlushSlots, h0, h1, decide_false, Bool.not_false, Bool.and_true, ↓reduceIte]

private theorem isPPTOn_dhSampleExps (F : DecodablePrimeOrderGroupFamily) :
    IsPPTOn (encPair encUnary F.encDesc) encDhExps (fun p : ℕ × F.Desc => do
      let x0 ← F.sampleExp p.1 p.2
      let x1 ← F.sampleExp p.1 p.2
      return { exp0 := x0 % F.order p.2, exp1 := x1 % F.order p.2 }) := by
  have hs0 : IsPPTOn (encPair encUnary F.encDesc) encNat
      (fun p : ℕ × F.Desc => F.sampleExp p.1 p.2) :=
    F.toPrimeOrderGroupFamily.isPPTOn_sampleExp
      (ComputableInPolyTime.fst encUnary F.encDesc)
      (ComputableInPolyTime.snd encUnary F.encDesc)
  have hs1 : IsPPTOn (encPair (encPair encUnary F.encDesc) encNat) encNat
      (fun q : (ℕ × F.Desc) × ℕ => F.sampleExp q.1.1 q.1.2) :=
    hs0.preprocess (ComputableInPolyTime.fst (encPair encUnary F.encDesc) encNat)
  have hfin : ComputableInPolyTime
      (fun q : ((ℕ × F.Desc) × ℕ) × ℕ =>
        ({ exp0 := q.1.2 % F.order q.1.1.2, exp1 := q.2 % F.order q.1.1.2 } : DhExps))
      (encPair (encPair (encPair encUnary F.encDesc) encNat) encNat) encDhExps := by
    have hf1 := ComputableInPolyTime.fst (encPair (encPair encUnary F.encDesc) encNat) encNat
    have hkd := (ComputableInPolyTime.fst (encPair encUnary F.encDesc) encNat).comp hf1
    have hq := F.computableInPolyTime_order_comp
      ((ComputableInPolyTime.snd encUnary F.encDesc).comp hkd)
    have hx0 := (ComputableInPolyTime.snd (encPair encUnary F.encDesc) encNat).comp hf1
    have hx1 := ComputableInPolyTime.snd (encPair (encPair encUnary F.encDesc) encNat) encNat
    exact computable_mkExps (hx0.binary_mod' hq) (hx1.binary_mod' hq)
  have hstep1 : IsPPTOn (encPair (encPair encUnary F.encDesc) encNat) encDhExps
      (fun q : (ℕ × F.Desc) × ℕ => do
        let x1 ← F.sampleExp q.1.1 q.1.2
        pure ({ exp0 := q.2 % F.order q.1.2, exp1 := x1 % F.order q.1.2 } : DhExps)) :=
    hs1.bind_with
      (second := fun (q : (ℕ × F.Desc) × ℕ) (x1 : ℕ) =>
        pure ({ exp0 := q.2 % F.order q.1.2, exp1 := x1 % F.order q.1.2 } : DhExps))
      hfin.isPPTOn
  exact hs0.bind_with
    (second := fun (p : ℕ × F.Desc) (x0 : ℕ) => do
      let x1 ← F.sampleExp p.1 p.2
      pure ({ exp0 := x0 % F.order p.2, exp1 := x1 % F.order p.2 } : DhExps))
    hstep1

/-- `dhResolveExps` is uniform strict PPT. -/
theorem isPPTOn_dhResolveExps (F : DecodablePrimeOrderGroupFamily) :
    IsPPTOn (encPair (encPair encUnary F.encDesc) (encOption encDhExps)) encDhExps
      (fun p : (ℕ × F.Desc) × Option DhExps => dhResolveExps F p.1.1 p.1.2 p.2) := by
  let encKD := encPair encUnary F.encDesc
  let enc := encPair encKD (encOption encDhExps)
  let zeroExps : DhExps := ⟨0, 0⟩
  have hkd := ComputableInPolyTime.fst encKD (encOption encDhExps)
  have hox := ComputableInPolyTime.snd encKD (encOption encDhExps)
  have hord := F.computableInPolyTime_order_comp
    ((ComputableInPolyTime.snd encUnary F.encDesc).comp hkd)
  have hprev := (ComputableInPolyTime.optionGetD encDhExps).comp (hox.prod (.const zeroExps))
  have hsome : IsPPTOn enc encDhExps (fun p : (ℕ × F.Desc) × Option DhExps =>
      pure ({ exp0 := (p.2.getD zeroExps).exp0 % F.order p.1.2
              exp1 := (p.2.getD zeroExps).exp1 % F.order p.1.2 } : DhExps)) :=
    (computable_mkExps ((computable_exp0.comp hprev).binary_mod' hord)
      ((computable_exp1.comp hprev).binary_mod' hord)).isPPTOn
  have hnone := (isPPTOn_dhSampleExps F).preprocess hkd
  refine (IsPPTOn.cond hox.optionIsSome hsome hnone).congr fun ⟨⟨κ, d⟩, ox⟩ => ?_
  cases ox with
  | none =>
    simp only [dhResolveExps, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  | some prev =>
    simp only [dhResolveExps, Option.isSome_some, ↓reduceIte, Option.getD_some]

end Cslib.Crypto.Protocols.UC
