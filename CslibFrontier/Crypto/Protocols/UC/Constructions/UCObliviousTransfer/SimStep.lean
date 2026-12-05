/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Ports
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Probabilistic.PPT.Capture

/-!
# Word-level steps of the simulator of the dual-mode DDH 1-out-of-2 OT

This module presents the state of the dummy-adversary simulator `pvwOTSim F d` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCObliviousTransfer/Protocol.lean` as binary
words, and certifies its two steps — initialization and one activation — as uniform strict-PPT word
programs in the model of `CslibFrontier/Crypto/Protocols/UC/PPT.lean` (#8377, #5293). The full
certificate of the simulator is assembled in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCObliviousTransfer/Certificates.lean`.

## Model boundary

Everything here is stated in this library's static-corruption, pull-based, uniform strict-PPT word
model; no equivalence with ITM UC [Canetti2020] is claimed. The only hypothesis is that the family
of group descriptions `d : ℕ → F.Desc` hard-wired into the simulator is computable in polynomial
time from the unary security parameter.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encPVWSimPK`, `Cslib.Crypto.Protocols.UC.encPVWSimState`,
  `Cslib.Crypto.Protocols.UC.pvwSimStateDecoder`, `Cslib.Crypto.Protocols.UC.pvwSimWordCodec`:
  binary encodings, total decoder, and `WordCodec` of `PVWSimState` (exponents in binary).

## Main results

* `Cslib.Crypto.Protocols.UC.pvwOTSim_init_isPPTOn`: initialization, followed by the encoding of
  the initial state, is uniform strict PPT.
* `Cslib.Crypto.Protocols.UC.pvwOTSim_handle_isOraclePPTOn`: one word-level activation over
  `fotBoolIdealNetPort` and `pvwOTRealNetPort` is uniform strict oracle PPT.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Binary state codec of the simulator -/

/-- Binary encoding of a `PVWSimPK` in declaration field order `(pk, trap)` via
`encProd encPVWRecvMsg encNat`: `encPVWRecvMsg pk` framed, followed by the trapdoor exponent `trap`
unframed in binary (`encNat`). -/
enc_structure encPVWSimPK : PVWSimPK where
  pk : encPVWRecvMsg, trap : encNat

/-- Total polynomial-time decoder for `encPVWSimPK`. -/
private def pvwSimPKDecoder : Decoder encPVWSimPK :=
  (Decoder.pair pvwRecvMsgDecoder Decoder.nat).map
    (fun (pk, trap) => { pk := pk, trap := trap }) (fun sp => (sp.pk, sp.trap))
    (fun _ => rfl) (fun _ => rfl)

/-- Binary encoding of a `PVWSimState` in declaration field order: `crs` by `encPVWCRS`, exponents
`alpha` and `y` in binary (`encNat`), `simPK` by `encSilentOption encPVWSimPK`, `simCT` by
`encSilentOption encPVWSendMsg`, and `recDone` by `encBool`. -/
enc_structure encPVWSimState : PVWSimState where
  crs : encPVWCRS, alpha : encNat, y : encNat,
  simPK : (encSilentOption encPVWSimPK), simCT : (encSilentOption encPVWSendMsg),
  recDone : encBool

/-- Total polynomial-time decoder for `encPVWSimState`. -/
def pvwSimStateDecoder : Decoder encPVWSimState :=
  (Decoder.pair pvwCRSDecoder (Decoder.pair Decoder.nat (Decoder.pair Decoder.nat
    (Decoder.pair (Decoder.option pvwSimPKDecoder)
      (Decoder.pair (Decoder.option pvwSendMsgDecoder) Decoder.bool))))).map
    (fun (crs, alpha, y, simPK, simCT, recDone) =>
      { crs := crs, alpha := alpha, y := y, simPK := simPK, simCT := simCT, recDone := recDone })
    (fun st => (st.crs, st.alpha, st.y, st.simPK, st.simCT, st.recDone))
    (fun _ => rfl) (fun _ => rfl)

/-- `WordCodec` for `PVWSimState` backed by `encPVWSimState` and `pvwSimStateDecoder`. -/
abbrev pvwSimWordCodec : WordCodec PVWSimState :=
  WordCodec.ofDecoder pvwSimStateDecoder

/-! ### Lowered typed programs of the simulator -/

noncomputable section

private abbrev OTIdealQ : Type := RoutedNetQ 2 (OTInput Bool) OTBackdoor
private abbrev OTIdealR : Type := RoutedNetR (OTOutput Bool) OTBackdoorReply
private abbrev OTRealQ : Type := RoutedNetQ 2 (OTInput Bool) PVWFullNetQ
private abbrev OTRealR : Type := RoutedNetR (OTOutput Bool) PVWFullNetR

private abbrev otIdealI : WordInterface (netSpec OTIdealQ OTIdealR) :=
  WordInterface.net fotBoolIdealNetPort

/-- Reply encoding of `pvwOTRealNetPort` as a nested sum encoding. -/
private abbrev otRealReplyEnc : OTRealR ↪ List Bool :=
  encSum fotBoolPartyPort.reply
    (encSum pvwOTRawNetPort.reply (encSum (encSilentOption encPVWCRS) encPVWCRS))

/-- The typed program family `prog`, lowered to words with reply limit `lim`, is strict oracle
PPT. -/
private structure Low {α β : Type} (enc : α ↪ List Bool) (lim : α → ℕ) (out : β ↪ List Bool)
    (prog : α → ProbOracleComp (netSpec OTIdealQ OTIdealR) β) : Prop where
  lowered : IsOraclePPTOn enc out (fun a => ProbOracleComp.lowerWith otIdealI (lim a) (prog a))

private theorem low_pure {α β : Type} {enc : α ↪ List Bool} {lim : α → ℕ} {out : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f enc out) : Low enc lim out (fun a => pure (f a)) :=
  ⟨(hf.isPPTOn.isOraclePPTOn (Operation := otIdealI.Channel)).congr fun _ _ _ _ => by
    simp [ProbOracleComp.lowerWith]⟩

private theorem low_sample_bind {α β γ : Type} {enc : α ↪ List Bool} {lim : α → ℕ}
    {mid : β ↪ List Bool} {out : γ ↪ List Bool} {samp : α → ProbComp β}
    {k : α → β → ProbOracleComp (netSpec OTIdealQ OTIdealR) γ} (hs : IsPPTOn enc mid samp)
    (hk : Low (encProd enc mid) (fun p => lim p.1) out (fun p => k p.1 p.2)) :
    Low enc lim out (fun a => ProbOracleComp.sample (samp a) >>= k a) :=
  ⟨(IsOraclePPTOn.bind_with
    (second := fun a b => ProbOracleComp.lowerWith otIdealI (lim a) (k a b))
    hs.isOraclePPTOn hk.lowered).congr fun _ _ _ _ => by
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample]⟩

private theorem low_query_bind {α γ : Type} {enc : α ↪ List Bool} {lim : α → ℕ}
    {out : γ ↪ List Bool} {q : α → OTIdealQ}
    {k : α → OTIdealR → ProbOracleComp (netSpec OTIdealQ OTIdealR) γ}
    (hlim : ComputableInPolyTime lim enc encUnary)
    (hq : ComputableInPolyTime q enc fotBoolIdealNetPort.query)
    (hk : ∀ r, Low enc lim out (fun a => k a r)) :
    Low enc lim out (fun a => queryNet (q a) >>= k a) := by
  have := finite_otOutputBool
  have := finite_otBackdoorReply
  have hsecond := IsOraclePPTOn.finite_cases (tagEncoding := fotBoolIdealNetPort.reply)
    (tag := Prod.snd)
    (branch := fun r (pair : α × OTIdealR) =>
      ProbOracleComp.lowerWith otIdealI (lim pair.1) (k pair.1 r))
    (ComputableInPolyTime.snd enc fotBoolIdealNetPort.reply)
    (fun r => (hk r).lowered.preprocess
      (ComputableInPolyTime.fst enc fotBoolIdealNetPort.reply))
  exact ⟨(IsOraclePPTOn.bind_with
    (second := fun a b => ProbOracleComp.lowerWith otIdealI (lim a) (k a b))
    (fotBoolIdealNetPort.isOraclePPTOn_netCall hq hlim) hsecond).congr fun _ _ _ _ => by
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind]⟩

private theorem low_query_then {α γ : Type} {enc : α ↪ List Bool} {lim : α → ℕ}
    {out : γ ↪ List Bool} {q : α → OTIdealQ} {k : α → ProbOracleComp (netSpec OTIdealQ OTIdealR) γ}
    (hlim : ComputableInPolyTime lim enc encUnary)
    (hq : ComputableInPolyTime q enc fotBoolIdealNetPort.query) (hk : Low enc lim out k) :
    Low enc lim out (fun a => queryNet (q a) >>= fun _ => k a) :=
  low_query_bind hlim hq fun _ => hk

private theorem low_cond {α γ : Type} {enc : α ↪ List Bool} {lim : α → ℕ} {out : γ ↪ List Bool}
    {c : α → Bool} {yes no : α → ProbOracleComp (netSpec OTIdealQ OTIdealR) γ}
    (hc : ComputableInPolyTime c enc encBool) (hyes : Low enc lim out yes)
    (hno : Low enc lim out no) : Low enc lim out (fun a => if c a then yes a else no a) :=
  ⟨(IsOraclePPTOn.cond hc hyes.lowered hno.lowered).congr fun a _ _ _ => by split_ifs <;> rfl⟩

private theorem low_ite {α γ : Type} {enc : α ↪ List Bool} {lim : α → ℕ} {out : γ ↪ List Bool}
    {c : α → Prop} [∀ a, Decidable (c a)]
    {yes no : α → ProbOracleComp (netSpec OTIdealQ OTIdealR) γ}
    (hc : ComputableInPolyTime (fun a => decide (c a)) enc encBool) (hyes : Low enc lim out yes)
    (hno : Low enc lim out no) : Low enc lim out (fun a => if c a then yes a else no a) :=
  ⟨(IsOraclePPTOn.ite hc hyes.lowered hno.lowered).congr fun a _ _ _ => by split_ifs <;> rfl⟩

/-! ### Polynomial-time and PPT helpers for the pieces of an activation -/

attribute [local fun_prop] ComputableInPolyTime.binary_mod'

@[local fun_prop] private theorem computableInPolyTime_sanitizePVWSimState {α : Type}
    {enc : α ↪ List Bool} {B q : α → ℕ} {st : α → PVWSimState}
    (hB : ComputableInPolyTime B enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hst : ComputableInPolyTime st enc encPVWSimState) :
    ComputableInPolyTime (fun a => sanitizePVWSimState (B a) (q a) (st a)) enc encPVWSimState := by
  unfold sanitizePVWSimState
  fun_prop

private theorem isPPTOn_pvwSampleEncPair (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {κ : α → ℕ} {desc : α → F.Desc} {crs : α → PVWCRS}
    {pk : α → PVWRecvMsg} {msgs : α → OTMessages Bool}
    (hκ : ComputableInPolyTime κ enc encUnary)
    (hd : ComputableInPolyTime desc enc F.encDesc)
    (hcrs : ComputableInPolyTime crs enc encPVWCRS)
    (hpk : ComputableInPolyTime pk enc encPVWRecvMsg)
    (hmsgs : ComputableInPolyTime msgs enc encOTBoolMsgs) :
    IsPPTOn enc encPVWSendMsg (fun a => pvwSampleEncPairWith F (desc a) (crs a) (pk a) (msgs a)
      (F.sampleExp (κ a) (desc a))) := by
  unfold pvwSampleEncPairWith
  refine IsPPTOn.bind_with (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop))
    (IsPPTOn.bind_with (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop))
      (IsPPTOn.bind_with (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop))
        (IsPPTOn.bind_with (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop))
          (ComputableInPolyTime.isPPTOn ?_))))
  fun_prop

private theorem computableInPolyTime_chooseQuery {α : Type} {enc : α ↪ List Bool}
    {b : α → Bool} (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun a => (Sum.inl (1, .choose (b a)) : OTIdealQ)) enc
      fotBoolIdealNetPort.query :=
  (ComputableInPolyTime.of_finite
    fun b : Bool => (Sum.inl (1, .choose b) : OTIdealQ)).comp hb

private theorem computableInPolyTime_sendQuery {α : Type} {enc : α ↪ List Bool}
    {m₀ m₁ : α → Bool} (h₀ : ComputableInPolyTime m₀ enc encBool)
    (h₁ : ComputableInPolyTime m₁ enc encBool) :
    ComputableInPolyTime (fun a => (Sum.inl (0, .send ⟨m₀ a, m₁ a⟩) : OTIdealQ)) enc
      fotBoolIdealNetPort.query :=
  (ComputableInPolyTime.of_finite
    fun p : Bool × Bool => (Sum.inl (0, .send ⟨p.1, p.2⟩) : OTIdealQ)).comp (h₀.prod h₁)

/-! ### Shapes of a query and of a state -/

/-- Constructor tag of a query on `pvwOTRealNetPort`. -/
private inductive OTQShape : Type
  | party | readPK | deliverPK | readCT | deliverCT | abort | crsParty (i : Fin 2) | crsBack
  deriving DecidableEq, Fintype

private def otQShape : OTRealQ → OTQShape :=
  Sum.elim (fun _ => .party) (Sum.elim (fun q => match q with
    | .readPK => .readPK
    | .deliverPK _ => .deliverPK
    | .readCT => .readCT
    | .deliverCT _ => .deliverCT
    | .abort => .abort)
    (Sum.elim (fun p => .crsParty p.1) (fun _ => .crsBack)))

private def queryPK : OTRealQ → PVWRecvMsg :=
  Sum.elim (fun _ => { a := [], b := [] }) (Sum.elim (fun q => match q with
    | .readPK => { a := [], b := [] }
    | .deliverPK pk => pk
    | .readCT => { a := [], b := [] }
    | .deliverCT _ => { a := [], b := [] }
    | .abort => { a := [], b := [] })
    (Sum.elim (fun _ => { a := [], b := [] }) (fun _ => { a := [], b := [] })))

private def queryCT : OTRealQ → PVWSendMsg :=
  Sum.elim (fun _ => { ct₀ := ⟨[], []⟩, ct₁ := ⟨[], []⟩ }) (Sum.elim (fun q => match q with
    | .readPK => { ct₀ := ⟨[], []⟩, ct₁ := ⟨[], []⟩ }
    | .deliverPK _ => { ct₀ := ⟨[], []⟩, ct₁ := ⟨[], []⟩ }
    | .readCT => { ct₀ := ⟨[], []⟩, ct₁ := ⟨[], []⟩ }
    | .deliverCT ct => ct
    | .abort => { ct₀ := ⟨[], []⟩, ct₁ := ⟨[], []⟩ })
    (Sum.elim (fun _ => { ct₀ := ⟨[], []⟩, ct₁ := ⟨[], []⟩ })
      (fun _ => { ct₀ := ⟨[], []⟩, ct₁ := ⟨[], []⟩ })))

/-- Reconstruct a query of shape `kq` from payloads `pk` and `ct`. -/
private def mkOTQ : OTQShape → PVWRecvMsg → PVWSendMsg → OTRealQ
  | .party, _, _ => .inl (0, .query)
  | .readPK, _, _ => .inr (.inl .readPK)
  | .deliverPK, pk, _ => .inr (.inl (.deliverPK pk))
  | .readCT, _, _ => .inr (.inl .readCT)
  | .deliverCT, _, ct => .inr (.inl (.deliverCT ct))
  | .abort, _, _ => .inr (.inl .abort)
  | .crsParty i, _, _ => .inr (.inr (.inl (i, ())))
  | .crsBack, _, _ => .inr (.inr (.inr ()))

private def simPKOf (st : PVWSimState) : PVWSimPK :=
  st.simPK.getD { pk := { a := [], b := [] }, trap := 0 }

private def sanPKOf (B q : ℕ) (st : PVWSimState) : PVWSimPK :=
  { pk := pvwClampRecvMsg B (simPKOf st).pk, trap := (simPKOf st).trap % q }

private def simCTOf (st : PVWSimState) : PVWSendMsg :=
  st.simCT.getD { ct₀ := ⟨[], []⟩, ct₁ := ⟨[], []⟩ }

private def sanCTOf (B : ℕ) (st : PVWSimState) : PVWSendMsg :=
  pvwClampSendMsg B (simCTOf st)

private def fixPK : Bool → PVWSimState → Option PVWSimPK
  | true, st => some (simPKOf st)
  | false, _ => none

private def fixCT : Bool → PVWSimState → Option PVWSendMsg
  | true, st => some (simCTOf st)
  | false, _ => none

/-- State `st` with its two optional fields forced into shapes `hasPK` and `hasCT`. -/
private def fixSt (hasPK hasCT : Bool) (st : PVWSimState) : PVWSimState :=
  { st with simPK := fixPK hasPK st, simCT := fixCT hasCT st }

private theorem simPK_sanitize_fixSt_true (B q : ℕ) (bCT : Bool) (st : PVWSimState) :
    (sanitizePVWSimState B q (fixSt true bCT st)).simPK = some (sanPKOf B q st) := rfl

private theorem simPK_sanitize_fixSt_false (B q : ℕ) (bCT : Bool) (st : PVWSimState) :
    (sanitizePVWSimState B q (fixSt false bCT st)).simPK = none := rfl

private theorem simCT_sanitize_fixSt_true (B q : ℕ) (bPK : Bool) (st : PVWSimState) :
    (sanitizePVWSimState B q (fixSt bPK true st)).simCT = some (sanCTOf B st) := rfl

private theorem simCT_sanitize_fixSt_false (B q : ℕ) (bPK : Bool) (st : PVWSimState) :
    (sanitizePVWSimState B q (fixSt bPK false st)).simCT = none := rfl

@[local fun_prop] private theorem computableInPolyTime_sanPKOf {α : Type}
    {enc : α ↪ List Bool} {B q : α → ℕ} {st : α → PVWSimState}
    (hB : ComputableInPolyTime B enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hst : ComputableInPolyTime st enc encPVWSimState) :
    ComputableInPolyTime (fun a => sanPKOf (B a) (q a) (st a)) enc encPVWSimPK := by
  unfold sanPKOf simPKOf; fun_prop

@[local fun_prop] private theorem computableInPolyTime_sanCTOf {α : Type}
    {enc : α ↪ List Bool} {B : α → ℕ} {st : α → PVWSimState}
    (hB : ComputableInPolyTime B enc encUnary)
    (hst : ComputableInPolyTime st enc encPVWSimState) :
    ComputableInPolyTime (fun a => sanCTOf (B a) (st a)) enc encPVWSendMsg := by
  unfold sanCTOf simCTOf; fun_prop

@[local fun_prop] private theorem computableInPolyTime_fixSt {α : Type} {enc : α ↪ List Bool}
    {st : α → PVWSimState} (bPK bCT : Bool)
    (hst : ComputableInPolyTime st enc encPVWSimState) :
    ComputableInPolyTime (fun a => fixSt bPK bCT (st a)) enc encPVWSimState := by
  cases bPK <;> cases bCT <;> simp only [fixSt, fixPK, fixCT, simPKOf, simCTOf] <;> fun_prop

/-! ### The activation as a family of straight-line programs -/

/-- Everything one activation reads, as a record. -/
private structure SimFrame (F : DecodablePrimeOrderGroupFamily) : Type where
  secParam : ℕ
  lim : ℕ
  desc : F.Desc
  corrupted : Finset (Fin 2)
  shape : OTQShape
  pk : PVWRecvMsg
  ct : PVWSendMsg
  st : PVWSimState

private enc_structure encSimFrame (F : DecodablePrimeOrderGroupFamily) : SimFrame F where
  secParam : encUnary, lim : encUnary, desc : F.encDesc,
  corrupted : (encFinite (Finset (Fin 2))), shape : (encFinite OTQShape), pk : encPVWRecvMsg,
  ct : encPVWSendMsg, st : encPVWSimState

/-- One activation of `pvwOTSimAtWith` on a frame, with query and state forced into shapes. -/
private def simBranch (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (kq : OTQShape) (bPK bCT : Bool) (fr : SimFrame F) :
    ProbOracleComp (netSpec OTIdealQ OTIdealR) (OTRealR × PVWSimState) :=
  ((pvwOTSimAtWith F fr.desc C (F.sampleExp fr.secParam fr.desc)
    (F.sampleExp fr.secParam fr.desc) (F.sampleExp fr.secParam fr.desc)).handle
      (mkOTQ kq fr.pk fr.ct)).run (fixSt bPK bCT fr.st)

/-- Certify a straight-line program of `pvwOTSim` step by step. -/
local macro "low_steps" : tactic => `(tactic|
  repeat' first
    | (refine low_pure ?_; fun_prop)
    | (refine low_sample_bind (PrimeOrderGroupFamily.isPPTOn_sampleExp _ ?_ ?_) ?_
       fun_prop; fun_prop)
    | (refine low_sample_bind (isPPTOn_pvwSampleEncPair _ ?_ ?_ ?_ ?_ ?_) ?_
       fun_prop; fun_prop; fun_prop; fun_prop; fun_prop)
    | (refine low_query_then ?_ ?_ ?_; fun_prop; fun_prop)
    | (refine low_query_then ?_ (computableInPolyTime_chooseQuery ?_) ?_; fun_prop; fun_prop)
    | (refine low_query_then ?_ (computableInPolyTime_sendQuery ?_ ?_) ?_;
       fun_prop; fun_prop; fun_prop)
    | (refine low_query_bind ?_ ?_ fun r => ?_; fun_prop; fun_prop
       rcases r with (_ | ((_ | _) | _)) | (_ | ⟨_ | _, _ | _⟩) <;> dsimp only)
    | (refine low_cond ?_ ?_ ?_; fun_prop)
    | (refine low_ite ?_ ?_ ?_; fun_prop))

private abbrev LowBranch (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (kq : OTQShape) (bPK bCT : Bool) : Prop :=
  Low (encSimFrame F) (fun fr => fr.lim) (encProd otRealReplyEnc encPVWSimState)
    (fun fr => simBranch F C kq bPK bCT fr)

local macro "sim_unfold" : tactic => `(tactic|
  simp only [LowBranch, simBranch, pvwOTSimAtWith, StateT.run, mkOTQ,
    simPK_sanitize_fixSt_true, simPK_sanitize_fixSt_false,
    simCT_sanitize_fixSt_true, simCT_sanitize_fixSt_false, bind_assoc, pure_bind])

private theorem lowBranch_party (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (bPK bCT : Bool) : LowBranch F C .party bPK bCT := by
  sim_unfold; low_steps

private theorem lowBranch_readPK (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (bPK bCT : Bool) : LowBranch F C .readPK bPK bCT := by
  cases bPK <;> sim_unfold <;> low_steps

private theorem lowBranch_deliverPK_cr (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (bPK : Bool) :
    LowBranch F C .deliverPK bPK false := by
  sim_unfold
  simp only [h0, h1, ↓reduceIte]
  refine low_cond (by fun_prop) ?_ (low_pure (by fun_prop))
  refine low_query_bind (by fun_prop) (by fun_prop) fun r => ?_
  rcases r with _ | (⟨_ | _, _⟩ | _) <;> dsimp only
  · exact low_pure (by fun_prop)
  · exact low_pure (by fun_prop)
  · refine low_query_then (by fun_prop) (computableInPolyTime_chooseQuery (by fun_prop)) ?_
    refine low_query_then (by fun_prop) (by fun_prop) ?_
    refine low_query_bind (by fun_prop) (by fun_prop) fun r2 => ?_
    rcases r2 with (_ | ((_ | _) | _)) | _ <;> dsimp only <;> low_steps
  · exact low_pure (by fun_prop)

private theorem lowBranch_deliverPK_bh (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (bPK : Bool) :
    LowBranch F C .deliverPK bPK false := by
  cases bPK <;> sim_unfold <;> simp only [h0, h1, ↓reduceIte]
  · refine low_query_bind (by fun_prop) (by fun_prop) fun r => ?_
    rcases r with _ | (_ | ⟨_ | _, _ | _⟩) <;> dsimp only <;> low_steps
  · refine low_query_bind (by fun_prop) (by fun_prop) fun r => ?_
    rcases r with _ | (_ | ⟨_ | _, _ | _⟩) <;> dsimp only <;> low_steps

private theorem lowBranch_deliverPK (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (bPK bCT : Bool) : LowBranch F C .deliverPK bPK bCT := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · sim_unfold; simp only [h0, ↓reduceIte]; exact low_pure (by fun_prop)
  · cases bCT with
    | true => sim_unfold; simp only [h0, ↓reduceIte]; exact low_pure (by fun_prop)
    | false =>
      by_cases h1 : (1 : Fin 2) ∈ C
      · exact lowBranch_deliverPK_cr F C h0 h1 bPK
      · exact lowBranch_deliverPK_bh F C h0 h1 bPK

private theorem lowBranch_readCT (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (bPK bCT : Bool) : LowBranch F C .readCT bPK bCT := by
  sim_unfold; low_steps

private theorem lowBranch_deliverCT_cs (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (h0 : (0 : Fin 2) ∈ C) (bPK bCT : Bool) : LowBranch F C .deliverCT bPK bCT := by
  cases bPK <;> sim_unfold <;> simp only [h0, ↓reduceIte] <;>
    refine low_cond (by fun_prop) (low_pure (by fun_prop)) ?_ <;>
    refine low_query_bind (by fun_prop) (by fun_prop) fun r => ?_ <;>
    rcases r with _ | (_ | ⟨_ | _, _ | _⟩) <;> dsimp only <;> low_steps

private theorem lowBranch_deliverCT (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (bPK bCT : Bool) : LowBranch F C .deliverCT bPK bCT := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · exact lowBranch_deliverCT_cs F C h0 bPK bCT
  · sim_unfold; simp only [h0, ↓reduceIte]; low_steps

private theorem lowBranch_abort (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (bPK bCT : Bool) : LowBranch F C .abort bPK bCT := by
  sim_unfold; low_steps

private theorem lowBranch_crsParty (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (i : Fin 2) (bPK bCT : Bool) : LowBranch F C (.crsParty i) bPK bCT := by
  sim_unfold; low_steps

private theorem lowBranch_crsBack (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (bPK bCT : Bool) : LowBranch F C .crsBack bPK bCT := by
  sim_unfold; low_steps

private theorem lowBranch (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (kq : OTQShape) (bPK bCT : Bool) : LowBranch F C kq bPK bCT := by
  cases kq
  exacts [lowBranch_party F C bPK bCT, lowBranch_readPK F C bPK bCT,
    lowBranch_deliverPK F C bPK bCT, lowBranch_readCT F C bPK bCT,
    lowBranch_deliverCT F C bPK bCT, lowBranch_abort F C bPK bCT,
    lowBranch_crsParty F C _ bPK bCT, lowBranch_crsBack F C bPK bCT]

/-! ### Dispatch on the shapes of the request and of the state -/

@[local fun_prop] private theorem computableInPolyTime_otQShape {α : Type} {enc : α ↪ List Bool}
    {q : α → OTRealQ} (hq : ComputableInPolyTime q enc pvwOTRealNetPort.query) :
    ComputableInPolyTime (fun a => otQShape (q a)) enc (encFinite OTQShape) :=
  (computableInPolyTime_pvwOTRealNetPort_query_elim (out := encFinite OTQShape)
    (.const OTQShape.party)
    (computableInPolyTime_pvwOTRawNetPort_query_elim OTQShape.readPK OTQShape.readCT OTQShape.abort
      (.const OTQShape.deliverPK) (.const OTQShape.deliverCT))
    (.of_finite fun p : Fin 2 × Unit => OTQShape.crsParty p.1) (.const OTQShape.crsBack)).comp hq

@[local fun_prop] private theorem computableInPolyTime_queryPK {α : Type} {enc : α ↪ List Bool}
    {q : α → OTRealQ} (hq : ComputableInPolyTime q enc pvwOTRealNetPort.query) :
    ComputableInPolyTime (fun a => queryPK (q a)) enc encPVWRecvMsg :=
  let d : PVWRecvMsg := { a := [], b := [] }
  (computableInPolyTime_pvwOTRealNetPort_query_elim (.const d)
    (computableInPolyTime_pvwOTRawNetPort_query_elim d d d .id' (.const d))
    (.const d) (.const d)).comp hq

@[local fun_prop] private theorem computableInPolyTime_queryCT {α : Type} {enc : α ↪ List Bool}
    {q : α → OTRealQ} (hq : ComputableInPolyTime q enc pvwOTRealNetPort.query) :
    ComputableInPolyTime (fun a => queryCT (q a)) enc encPVWSendMsg :=
  let d : PVWSendMsg := { ct₀ := ⟨[], []⟩, ct₁ := ⟨[], []⟩ }
  (computableInPolyTime_pvwOTRealNetPort_query_elim (.const d)
    (computableInPolyTime_pvwOTRawNetPort_query_elim d d d (.const d) .id')
    (.const d) (.const d)).comp hq

private abbrev SimTag : Type := Finset (Fin 2) × OTQShape × Bool × Bool

private def simTag (F : DecodablePrimeOrderGroupFamily) (fr : SimFrame F) : SimTag :=
  (fr.corrupted, fr.shape, fr.st.simPK.isSome, fr.st.simCT.isSome)

private theorem isOraclePPTOn_simBranch_simTag (F : DecodablePrimeOrderGroupFamily) :
    IsOraclePPTOn (encSimFrame F) (encProd otRealReplyEnc encPVWSimState)
      (fun fr => ProbOracleComp.lowerWith otIdealI fr.lim
        (simBranch F (simTag F fr).1 (simTag F fr).2.1 (simTag F fr).2.2.1 (simTag F fr).2.2.2
          fr)) :=
  IsOraclePPTOn.finite_cases
    (tagEncoding := encProd (encFinite (Finset (Fin 2)))
      (encProd (encFinite OTQShape) (encProd encBool encBool)))
    (tag := simTag F)
    (branch := fun t fr => ProbOracleComp.lowerWith otIdealI fr.lim
      (simBranch F t.1 t.2.1 t.2.2.1 t.2.2.2 fr))
    (by unfold simTag; fun_prop) fun t => (lowBranch F t.1 t.2.1 t.2.2.1 t.2.2.2).lowered

private def simFrame (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (p : PPTParam 2)
    (q : OTRealQ) (st : PVWSimState) : SimFrame F :=
  { secParam := p.secParam, lim := p.replyBound, desc := d p.secParam, corrupted := p.corrupted,
    shape := otQShape q, pk := queryPK q, ct := queryCT q, st := st }

private theorem sanitizePVWSimState_fixSt (B q : ℕ) (st : PVWSimState) :
    sanitizePVWSimState B q (fixSt st.simPK.isSome st.simCT.isSome st) =
      sanitizePVWSimState B q st := by
  rcases st with ⟨_, _, _, _ | _, _ | _, _⟩ <;> rfl

private theorem simBranch_simFrame (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (p : PPTParam 2) (q : OTRealQ) (st : PVWSimState) :
    simBranch F (simTag F (simFrame F d p q st)).1 (simTag F (simFrame F d p q st)).2.1
        (simTag F (simFrame F d p q st)).2.2.1 (simTag F (simFrame F d p q st)).2.2.2
        (simFrame F d p q st) =
      ((pvwOTSim F d p.secParam p.corrupted).handle q).run st := by
  have hq (C : Finset (Fin 2)) (sI sP sC : ProbComp ℕ) :
      (pvwOTSimAtWith F (d p.secParam) C sI sP sC).handle
          (mkOTQ (otQShape q) (queryPK q) (queryCT q)) =
        (pvwOTSimAtWith F (d p.secParam) C sI sP sC).handle q := by
    rcases q with _ | (_ | _ | _ | _ | _) | ⟨_, ⟨⟩⟩ | ⟨⟩ <;> rfl
  simp only [simBranch, simTag, simFrame, pvwOTSim, hq]
  simp only [pvwOTSimAtWith, StateT.run, sanitizePVWSimState_fixSt]

/-- One word-level activation of `pvwOTSim F d` over `fotBoolIdealNetPort` and `pvwOTRealNetPort`,
with its state presented by `pvwSimWordCodec`, is uniform strict oracle PPT in the activation
parameter, request word, and state word, when the group descriptions `d κ` are computable in
polynomial time from the unary security parameter (#8377, #5293; static-corruption, pull-based word
model, not ITM UC [Canetti2020]). -/
theorem pvwOTSim_handle_isOraclePPTOn (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 2)
        (encFinite (WordInterface.net pvwOTRealNetPort).Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (pvwOTSim F d) (WordInterface.net fotBoolIdealNetPort)
        (WordInterface.net pvwOTRealNetPort) (fun _ _ => pvwSimWordCodec) x.1 x.2.1 x.2.2) := by
  have hframe : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
        simFrame F d x.1 (pvwOTRealNetPort.queryDecoder.decode x.2.1.2)
          (pvwSimStateDecoder.decode x.2.2))
      (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) (encSimFrame F) := by
    unfold simFrame encHandlerCall
    fun_prop
  have hpost : ComputableInPolyTime
      (fun y : OTRealR × PVWSimState => (otRealReplyEnc y.1, encPVWSimState y.2))
      (encProd otRealReplyEnc encPVWSimState) (encProd encBits encBits) :=
    (ComputableInPolyTime.fst otRealReplyEnc encPVWSimState).encoding_comp.prod
      (ComputableInPolyTime.snd otRealReplyEnc encPVWSimState).encoding_comp
  refine (((isOraclePPTOn_simBranch_simTag F).map hpost).preprocess hframe).congr
    fun x _ _ _ => ?_
  simp only [simBranch_simFrame, wordHandle]
  rfl

/-- Initializing `pvwOTSim F d` and encoding the initial state with `pvwSimWordCodec` is uniform
strict PPT in the activation parameter, when the group descriptions `d κ` are computable in
polynomial time from the unary security parameter (#8377, #5293; static-corruption, pull-based word
model, not ITM UC [Canetti2020]). -/
theorem pvwOTSim_init_isPPTOn (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encPPTParam 2) encBits
      (fun p => pvwSimWordCodec.enc <$> (pvwOTSim F d p.secParam p.corrupted).init) := by
  have hinit : IsPPTOn (encPPTParam 2) encPVWSimState
      (fun p => (pvwOTSim F d p.secParam p.corrupted).init) := by
    simp only [pvwOTSim, pvwOTSimAtWith]
    refine IsPPTOn.cond ?_ ?_ ?_
    · exact (ComputableInPolyTime.of_finite fun C : Finset (Fin 2) =>
        decide ((0 : Fin 2) ∉ C) && decide ((1 : Fin 2) ∈ C)).comp (by fun_prop)
    · refine IsPPTOn.bind_with (PrimeOrderGroupFamily.isPPTOn_sampleExp _ ?_ ?_)
        (IsPPTOn.bind_with (PrimeOrderGroupFamily.isPPTOn_sampleExp _ ?_ ?_)
          (IsPPTOn.bind_with (PrimeOrderGroupFamily.isPPTOn_sampleExp _ ?_ ?_)
            (ComputableInPolyTime.isPPTOn ?_))) <;> fun_prop
    · refine IsPPTOn.bind_with (PrimeOrderGroupFamily.isPPTOn_sampleExp _ ?_ ?_)
        (IsPPTOn.bind_with (PrimeOrderGroupFamily.isPPTOn_sampleExp _ ?_ ?_)
          (ComputableInPolyTime.isPPTOn ?_)) <;> fun_prop
  exact hinit.map (ComputableInPolyTime.of_eq fun _ => rfl)

end

end Cslib.Crypto.Protocols.UC
