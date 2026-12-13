/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingDDH
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime

/-!
# Strict-PPT DDH Reduction Certification for the Erasing Adaptive DH-OTP Channel

Provides total polynomial-time word ports (`bhNetPort`, `bhAdaptiveNetPort`,
`bhAdaptivePartyInterface`, `bhDummyInterface`) for the adaptive dummy-adversary execution
interface `BHDummySpec` of `UCAdaptiveOTPChannel`, certifies both `bhDDHDistinguisher` and
`bhDDHDistinguisherSampled` as uniform strict-PPT DDH distinguishers (`isPPT_bhDDHDistinguisher`,
`isPPT_bhDDHDistinguisherSampled`), derives the asymptotic `Computational.Close` DDH hybrid hop
between `bhOTPChannel` and `bhMidMachine ... true` (`close_bhReal_bhMid_true_of_ddh`), and
certifies the concrete `8`-call zero-padding environment `bhZeroPadEnv` as uniform strict oracle
PPT (`isOraclePPTOn_bhZeroPadEnv`, #5293, #8377).

## Model boundary

Every result here holds in this library's pull-based, snapshot adaptive UC word model (original
library construction, not an ITM UC theorem [Canetti2020] and not a full `fsmtGroupAdaptive`
emulation theorem). `bhDDHMachine` is completely deterministic (no group-exponent sampling), so the
reduction incurs zero statistical slack and preserves group-element word length bounds
(`F.elemLenBound desc`) across all reachable states. Certifying `bhOTPChannel` itself or
`bhOTPSim` as strict PPT and proving full realization of `fsmtGroupAdaptive` remain open under
#8377.

## Main definitions

* `Cslib.Crypto.Protocols.UC.bhNetPort`: total polynomial-time word port for `BHNetQ` / `BHNetR`.
* `Cslib.Crypto.Protocols.UC.bhAdaptiveNetPort`: total polynomial-time word port for
  `AdaptiveNetQ 2 SmtInput BHNetQ` / `AdaptiveNetR (List Bool) BHNetR BHView`.
* `Cslib.Crypto.Protocols.UC.bhAdaptivePartyInterface`: two-channel `WordInterface` for
  `adaptivePartySpec 2 SmtInput (List Bool)` (party activations via `smtParty`, status via
  2-bit `Finset (Fin 2)` words).
* `Cslib.Crypto.Protocols.UC.bhDummyInterface`: combined three-channel `WordInterface BHDummySpec`.

## Main results

* `Cslib.Crypto.Protocols.UC.isPPT_bhDDHDistinguisher`: `bhDDHDistinguisher F C₀ Z z` is uniform
  strict PPT for every polytime initial corruption schedule `C₀`, every uniform strict oracle-PPT
  adaptive environment `Z` over `bhDummyInterface`, and every fixed auxiliary word `z`.
* `Cslib.Crypto.Protocols.UC.isPPT_bhDDHDistinguisherSampled`: `bhDDHDistinguisherSampled F C₀ Z
  draw` is uniform strict PPT when `draw` is a uniform strict-PPT auxiliary-input sampler.
* `Cslib.Crypto.Protocols.UC.close_bhReal_bhMid_true_of_ddh`: asymptotic `Computational.Close` DDH
  hybrid hop between real erasing `bhOTPChannel F d` (with `adaptiveDummyAdversary C₀`) and
  `bhMidMachine F (d κ) (C₀ κ) true` under `PrimeOrderGroupFamily.DDH`.
* `Cslib.Crypto.Protocols.UC.isOraclePPTOn_bhZeroPadEnv`: the concrete `8`-call zero-padding
  environment `bhZeroPadEnv F d` is uniform strict oracle PPT over `bhDummyInterface` whenever `d`
  is computable in polynomial time.

## References

* [D. Beaver, S. Haber, *Cryptographic Protocols Provably Secure Against Dynamic
  Adversaries*][BeaverHaber1992], EUROCRYPT '92, LNCS 658, pp. 307–323, 1993: erasing DH-OTP
  protocol design.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5 (Attack Game 10.6, Definition 10.8, DDH).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: adaptive UC context (not claimed
  equivalent to this pull-based word model).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Total word ports and `WordInterface BHDummySpec` -/

/-- Total polynomial-time word port for the three authenticated slots `BHNetQ` / `BHNetR`. -/
@[expose] def bhNetPort : WordPort BHNetQ BHNetR :=
  WordPort.ofEquiv
    (port_equiv% (BHNetQ ≃ (Unit ⊕ Unit ⊕ Unit) ⊕ (List Bool ⊕ List Bool ⊕ List Bool))
      | .leakA <=> .inl (.inl ())
      | .leakB <=> .inl (.inr (.inl ()))
      | .leakC <=> .inl (.inr (.inr ()))
      | .deliverA w <=> .inr (.inl w)
      | .deliverB w <=> .inr (.inr (.inl w))
      | .deliverC w <=> .inr (.inr (.inr w)))
    (Decoder.sum (Decoder.unit.sum (Decoder.unit.sum .unit))
      (Decoder.bits.sum (Decoder.bits.sum .bits)))
    (port_equiv% (BHNetR ≃ Option (Option (List Bool)))
      | .ack <=> none
      | .leak o <=> some o)
    (.option (.option .bits))

/-- Total polynomial-time word port for the adaptive routed network interface
`AdaptiveNetQ 2 SmtInput BHNetQ` / `AdaptiveNetR (List Bool) BHNetR BHView`. -/
@[expose] def bhAdaptiveNetPort :
    WordPort (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView) :=
  let viewDec :=
    (Decoder.sum (Decoder.option .nat |>.pair ((Decoder.option .bits).pair .bool))
      ((Decoder.option .bits).pair (.option .bits))).mapEquiv
      (port_equiv% (BHView ≃
          (Option ℕ × Option (List Bool) × Bool) ⊕ (Option (List Bool) × Option (List Bool)))
        | .sender e m s <=> .inl (e, m, s)
        | .receiver k d <=> .inr (k, d))
  let reportDec :=
    (viewDec.pair (.option viewDec.list)).mapEquiv
      (port_equiv% (CorruptionReport BHView ≃ BHView × Option (List BHView))
        | ⟨cur, hist⟩ <=> (cur, hist))
  WordPort.ofEquiv
    (port_equiv% (AdaptiveNetQ 2 SmtInput BHNetQ ≃ (Fin 2 × SmtInput) ⊕ Fin 2 ⊕ BHNetQ)
      | .party i x <=> .inl (i, x)
      | .corrupt i <=> .inr (.inl i)
      | .net q <=> .inr (.inr q))
    (smtParty.queryDecoder.sum ((WordPort.finDecoder 2).sum bhNetPort.queryDecoder))
    (port_equiv% (AdaptiveNetR (List Bool) BHNetR BHView ≃
        Option (List Bool) ⊕ Option (CorruptionReport BHView) ⊕ BHNetR)
      | .party o <=> .inl o
      | .corrupt r <=> .inr (.inl r)
      | .net r <=> .inr (.inr r))
    (smtParty.replyDecoder.sum ((Decoder.option reportDec).sum bhNetPort.replyDecoder))

/-- Two-channel `WordInterface` for `adaptivePartySpec 2 SmtInput (List Bool)`:
channel `.inl ()` carries party activations via `smtParty`, and channel `.inr ()` carries
`.status` queries returning 2-bit `Finset (Fin 2)` encodings. -/
@[expose] def bhAdaptivePartyInterface : WordInterface (adaptivePartySpec 2 SmtInput (List Bool)) :=
  let finsetEquiv : Finset (Fin 2) ≃ Bool × Bool :=
    { toFun := fun s => (decide ((0 : Fin 2) ∈ s), decide ((1 : Fin 2) ∈ s))
      invFun := fun p => (if p.1 then {0} else ∅) ∪ (if p.2 then {1} else ∅)
      left_inv := fun s => by
        ext i
        fin_cases i <;> by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s <;>
          simp [h0, h1]
      right_inv := fun ⟨b₀, b₁⟩ => by cases b₀ <;> cases b₁ <;> decide }
  let finsetDec : Decoder (finsetEquiv.toEmbedding.trans (encProd encBool encBool)) :=
    (Decoder.bool.pair .bool).mapEquiv finsetEquiv
  { Channel := Unit ⊕ Unit
    channel := fun
      | .party _ _ => .inl ()
      | .status => .inr ()
    request := fun
      | .party i x => smtParty.query (i, x)
      | .status => []
    decodeQuery := fun
      | .inl (), w =>
        let p := smtParty.queryDecoder.decode w
        .party p.1 p.2
      | .inr (), _ => .status
    decodeQuery_request := fun
      | .party i x => by simp [smtParty.queryDecoder.decode_enc]
      | .status => rfl
    reply := fun
      | .party _ _ => smtParty.reply
      | .status => finsetEquiv.toEmbedding.trans (encProd encBool encBool)
    decodeReply := fun
      | .party _ _ => smtParty.replyDecoder.decode
      | .status => finsetDec.decode
    decodeReply_reply := fun
      | .party _ _, r => smtParty.replyDecoder.decode_enc r
      | .status, s => finsetDec.decode_enc s
    replyNormalize := fun c w => match c with
      | .inl () => smtParty.reply (smtParty.replyDecoder.decode w)
      | .inr () =>
        (finsetEquiv.toEmbedding.trans (encProd encBool encBool)) (finsetDec.decode w)
    reply_decodeReply := fun
      | .party _ _, _ => rfl
      | .status, _ => rfl
    computable_replyNormalize := by
      have _ := smtParty.replyDecoder.computableInPolyTime
      have _ := finsetDec.computableInPolyTime
      refine ComputableInPolyTime.finite_cases
        (input := encProd (encFinite (Unit ⊕ Unit)) encBits) (output := encBits)
        (tagEncoding := encFinite (Unit ⊕ Unit))
        (tag := Prod.fst) (branch := fun c p => match c with
          | .inl () => smtParty.reply (smtParty.replyDecoder.decode p.2)
          | .inr () => (finsetEquiv.toEmbedding.trans (encProd encBool encBool))
              (finsetDec.decode p.2))
        (ComputableInPolyTime.fst _ _) ?_
      rintro (⟨⟩ | ⟨⟩) <;> polytime
    requestNormalize := fun c w => match c with
      | .inl () => smtParty.query (smtParty.queryDecoder.decode w)
      | .inr () => []
    request_decodeQuery := fun
      | .inl (), _ => ⟨rfl, rfl⟩
      | .inr (), _ => ⟨rfl, rfl⟩
    computable_requestNormalize := by
      have _ := smtParty.queryDecoder.computableInPolyTime
      refine ComputableInPolyTime.finite_cases
        (input := encProd (encFinite (Unit ⊕ Unit)) encBits) (output := encBits)
        (tagEncoding := encFinite (Unit ⊕ Unit))
        (tag := Prod.fst) (branch := fun c p => match c with
          | .inl () => smtParty.query (smtParty.queryDecoder.decode p.2)
          | .inr () => [])
        (ComputableInPolyTime.fst _ _) ?_
      rintro (⟨⟩ | ⟨⟩) <;> polytime }

/-- Three-channel `WordInterface` for `BHDummySpec`, combining `bhAdaptivePartyInterface`
and `WordInterface.net bhAdaptiveNetPort`. -/
abbrev bhDummyInterface : WordInterface BHDummySpec :=
  WordInterface.sum bhAdaptivePartyInterface (WordInterface.net bhAdaptiveNetPort)

/-! ### State encoding, reachable word-length invariant, and word-level deterministic handler -/

noncomputable section

private enc_structure encBHDDHState : BHDDHState where
  aborted : encBool,
  pubA : (encSilentOption encBits),
  deliveredA : (encSilentOption encBits),
  pubB : (encSilentOption encBits),
  deliveredB : (encSilentOption encBits),
  pubC : (encSilentOption encBits),
  pendingMsg : (encSilentOption encBits),
  senderSent : encBool,
  recvActive : encBool,
  recvHasKey : encBool,
  delivered : (encSilentOption encBits),
  corrupted : (encFinite (Finset (Fin 2)))

private def bhReplyBound (F : PrimeOrderGroupFamily) (desc : F.Desc) : ℕ :=
  8 * F.elemLenBound desc + 32

private def bhStateBound (F : PrimeOrderGroupFamily) (desc : F.Desc) : ℕ :=
  16 * F.elemLenBound desc + 64

private def optWordBounded (B : ℕ) (o : Option (List Bool)) : Prop :=
  ∀ w, o = some w → w.length ≤ B

private theorem optWordBounded_none {B : ℕ} : optWordBounded B none :=
  fun _ h => by cases h

private structure BHDDHInv (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (st : BHDDHState) : Prop where
  pubA : optWordBounded (F.elemLenBound desc) st.pubA
  deliveredA : optWordBounded (F.elemLenBound desc) st.deliveredA
  pubB : optWordBounded (F.elemLenBound desc) st.pubB
  deliveredB : optWordBounded (F.elemLenBound desc) st.deliveredB
  pubC : optWordBounded (F.elemLenBound desc) st.pubC
  pendingMsg : optWordBounded (F.elemLenBound desc) st.pendingMsg
  delivered : optWordBounded (F.elemLenBound desc) st.delivered

private theorem length_encSilentOption_bits_le {B : ℕ} {o : Option (List Bool)}
    (ho : optWordBounded B o) : (encSilentOption encBits o).length ≤ B + 1 := by
  cases o with
  | none => simp
  | some w =>
    have hw := ho w rfl
    enc_len

private theorem length_encBHDDHState_le {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {st : BHDDHState} (hI : BHDDHInv F desc st) :
    (encBHDDHState st).length ≤ bhStateBound F desc := by
  have hcor : (encFinite (Finset (Fin 2)) st.corrupted).length ≤ 4 :=
    (length_encFinite_lt st.corrupted).le.trans (by rw [Nat.card_eq_fintype_card]; decide)
  have h1 := length_encSilentOption_bits_le hI.pubA
  have h2 := length_encSilentOption_bits_le hI.deliveredA
  have h3 := length_encSilentOption_bits_le hI.pubB
  have h4 := length_encSilentOption_bits_le hI.deliveredB
  have h5 := length_encSilentOption_bits_le hI.pubC
  have h6 := length_encSilentOption_bits_le hI.pendingMsg
  have h7 := length_encSilentOption_bits_le hI.delivered
  enc_len [encBHDDHState_apply, encBHDDHStateFields, bhStateBound]

private theorem bhDDHInv_init (F : PrimeOrderGroupFamily) (desc : F.Desc) (C₀ : Finset (Fin 2)) :
    BHDDHInv F desc { aborted := decide (C₀ ≠ ∅), corrupted := C₀ } :=
  ⟨optWordBounded_none, optWordBounded_none, optWordBounded_none, optWordBounded_none,
   optWordBounded_none, optWordBounded_none, optWordBounded_none⟩

private def bhDDHFinishWord (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (wK : List Bool)
    (st : BHDDHState) : BHDDHState :=
  if !st.senderSent && st.pubA.isSome && st.pendingMsg.isSome && st.deliveredB.isSome then
    let wM := st.pendingMsg.getD []
    if F.isElem (desc, wM) then
      { st with pendingMsg := none, senderSent := true, pubC := some (F.add (desc, wM, wK)) }
    else st
  else st

private theorem bhDDHFinishWord_eq (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (kElem : F.Carrier desc) (st : BHDDHState) :
    bhDDHFinishWord F desc (F.encode desc kElem) st = bhDDHFinish F desc kElem st := by
  dsimp only [bhDDHFinishWord, bhDDHFinish]
  cases st.senderSent <;> cases st.pubA <;> cases st.pendingMsg <;> cases st.deliveredB <;> try rfl
  rename_i wA wM wB
  simp only [Bool.not_false, Option.isSome_some, Bool.and_self, ↓reduceIte, Option.getD_some]
  cases h : F.isElem (desc, wM) with
  | false => simp [(F.decode_eq_none_iff).mpr ((F.isElem_eq_false_iff desc wM).mp h)]
  | true =>
    obtain ⟨m, _, henc⟩ := F.exists_decode_eq_some_of_isElem h
    simp [← henc, F.decode_encode, F.add_encode]

private theorem bhDDHInv_finish (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (kElem : F.Carrier desc) {st : BHDDHState} (hI : BHDDHInv F.toPrimeOrderGroupFamily desc st) :
    BHDDHInv F.toPrimeOrderGroupFamily desc (bhDDHFinish F desc kElem st) := by
  dsimp only [bhDDHFinish]
  split_ifs
  · cases hA : st.pubA <;> cases hM : st.pendingMsg <;> cases hB : st.deliveredB
    all_goals try exact hI
    rename_i wA wM wB
    dsimp only
    cases F.decode desc wM with
    | none => exact hI
    | some m =>
      exact ⟨by rw [← hA]; exact hI.pubA, hI.deliveredA, hI.pubB,
        by rw [← hB]; exact hI.deliveredB,
        fun _ h => by cases h; exact F.length_encode_le_elemLenBound desc _,
        optWordBounded_none, hI.delivered⟩
  · exact hI

private def bhNetTag : AdaptiveNetQ 2 SmtInput BHNetQ → Fin 8
  | .party _ _ => 0
  | .corrupt _ => 1
  | .net .leakA => 2
  | .net .leakB => 3
  | .net .leakC => 4
  | .net (.deliverA _) => 5
  | .net (.deliverB _) => 6
  | .net (.deliverC _) => 7

private def bhNetParty : AdaptiveNetQ 2 SmtInput BHNetQ → Fin 2
  | .party i _ => i
  | .corrupt i => i
  | .net _ => 0

private def bhNetWord : AdaptiveNetQ 2 SmtInput BHNetQ → List Bool
  | .net (.deliverA w) => w
  | .net (.deliverB w) => w
  | .net (.deliverC w) => w
  | _ => []

private def bhDDHPartyStepWord (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (wA wB wK : List Bool) (i : Fin 2) (x : SmtInput) (st : BHDDHState) : List Bool × BHDDHState :=
  if st.aborted || decide (i ∈ st.corrupted) then (smtParty.reply none, st)
  else if i = 0 then
    let oM := SmtInput.equivOption x
    let w := oM.getD []
    if oM.isSome && st.pendingMsg.isNone && !st.senderSent && F.isElem (desc, w) then
      (smtParty.reply none,
        bhDDHFinishWord F desc wK { st with pubA := some wA, pendingMsg := some w })
    else (smtParty.reply none, bhDDHFinishWord F desc wK st)
  else
    let s₁ := { st with recvActive := true }
    if s₁.pubB.isNone && s₁.deliveredA.isSome then
      (smtParty.reply s₁.delivered, { s₁ with pubB := some wB, recvHasKey := true })
    else (smtParty.reply s₁.delivered, s₁)

private def bhDDHNetBranch (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (wB wK : List Bool) (i : Fin 2) (w : List Bool) (st : BHDDHState) :
    Fin 8 → List Bool × BHDDHState
  | 0 =>
    if st.aborted || decide (i ∉ st.corrupted) then (bhAdaptiveNetPort.reply (.party none), st)
    else if i = 0 then (bhAdaptiveNetPort.reply (.party none), st)
    else (bhAdaptiveNetPort.reply (.party st.delivered), { st with recvActive := true })
  | 1 =>
    if st.aborted then (bhAdaptiveNetPort.reply (.corrupt none), st)
    else if !st.senderSent then
      (bhAdaptiveNetPort.reply (.corrupt none), { st with aborted := true })
    else
      let rep :=
        if i = 0 then
          bhAdaptiveNetPort.reply
            (.corrupt (some { current := .sender none none true, history := none }))
        else
          bhAdaptiveNetPort.reply (.corrupt (some
            { current := .receiver (if st.recvHasKey then some wK else none) st.delivered,
              history := none }))
      (rep, { st with corrupted := insert i st.corrupted })
  | 2 => (if st.aborted then bhAdaptiveNetPort.reply (.net .ack)
          else bhAdaptiveNetPort.reply (.net (.leak st.pubA)), st)
  | 3 => (if st.aborted then bhAdaptiveNetPort.reply (.net .ack)
          else bhAdaptiveNetPort.reply (.net (.leak st.pubB)), st)
  | 4 => (if st.aborted then bhAdaptiveNetPort.reply (.net .ack)
          else bhAdaptiveNetPort.reply (.net (.leak st.pubC)), st)
  | 5 =>
    if !st.aborted && st.deliveredA.isNone && decide (st.pubA = some w) then
      let s₁ := { st with deliveredA := some w }
      if s₁.recvActive && s₁.pubB.isNone then
        (bhAdaptiveNetPort.reply (.net .ack), { s₁ with pubB := some wB, recvHasKey := true })
      else (bhAdaptiveNetPort.reply (.net .ack), s₁)
    else (bhAdaptiveNetPort.reply (.net .ack), st)
  | 6 =>
    if !st.aborted && st.deliveredB.isNone && decide (st.pubB = some w) then
      (bhAdaptiveNetPort.reply (.net .ack), { st with deliveredB := some w })
    else (bhAdaptiveNetPort.reply (.net .ack), st)
  | 7 =>
    if !st.aborted && st.delivered.isNone && decide (st.pubC = some w) && st.recvHasKey &&
        F.isElem (desc, w) then
      let wD := F.toPrimeOrderGroupFamily.wordSub desc w wK
      (bhAdaptiveNetPort.reply (.net .ack), { st with recvHasKey := false, delivered := some wD })
    else (bhAdaptiveNetPort.reply (.net .ack), st)

private def bhDDHHandleWord (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (wA wB wK : List Bool) :
    AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ → BHDDHState →
      List Bool × BHDDHState
  | .inl (.party i x), st => bhDDHPartyStepWord F desc wA wB wK i x st
  | .inl .status, st =>
    let s : Finset (Fin 2) := if st.aborted then ∅ else st.corrupted
    (bhAdaptivePartyInterface.reply .status s, st)
  | .inr q, st => bhDDHNetBranch F desc wB wK (bhNetParty q) (bhNetWord q) st (bhNetTag q)

private theorem bhAdaptiveNetReply_party_eq (o : Option (List Bool)) :
    bhAdaptiveNetPort.reply (.party o) = false :: encSilentOption encBits o := rfl

private theorem bhAdaptiveNetReply_netAck_eq :
    bhAdaptiveNetPort.reply (.net .ack) = [true, true] := rfl

private theorem bhAdaptiveNetReply_netLeak_eq (o : Option (List Bool)) :
    bhAdaptiveNetPort.reply (.net (.leak o)) = true :: true :: true :: encSilentOption encBits o :=
  rfl

private theorem bhAdaptiveNetReply_corruptNone_eq :
    bhAdaptiveNetPort.reply (.corrupt none) = [true, false] := rfl

private theorem bhAdaptiveNetReply_corruptRecv_eq (o₁ o₂ : Option (List Bool)) :
    bhAdaptiveNetPort.reply
        (.corrupt (some { current := .receiver o₁ o₂, history := none })) =
      true :: false :: true ::
        encProd encBits encBits
          (true :: encProd (encSilentOption encBits) (encSilentOption encBits) (o₁, o₂), []) := rfl

private theorem bhAdaptiveNetQuery_deliverA_eq (w : List Bool) :
    bhAdaptiveNetPort.query (.net (.deliverA w)) = true :: true :: true :: false :: w := rfl

private theorem bhAdaptiveNetQuery_deliverB_eq (w : List Bool) :
    bhAdaptiveNetPort.query (.net (.deliverB w)) = true :: true :: true :: true :: false :: w := rfl

private theorem bhDDHHandle_eq_word (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (aElem bElem kElem : F.Carrier desc)
    (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ) (st : BHDDHState) :
    Machine.closeEval ((bhDDHHandle F desc aElem bElem kElem q).run st) =
      PMF.pure (Prod.map (bhDummyInterface.decodeReply q) id
        (bhDDHHandleWord F desc (F.encode desc aElem) (F.encode desc bElem)
          (F.encode desc kElem) q st)) := by
  suffices h : (Machine.closeEval ((bhDDHHandle F desc aElem bElem kElem q).run st)).map
      (Prod.map (bhDummyInterface.reply q) id) =
      PMF.pure (bhDDHHandleWord F desc (F.encode desc aElem) (F.encode desc bElem)
        (F.encode desc kElem) q st) by
    have hmap := congrArg (PMF.map (Prod.map (bhDummyInterface.decodeReply q) id)) h
    rw [PMF.map_comp, PMF.pure_map, show (Prod.map (bhDummyInterface.decodeReply q)
        (id : BHDDHState → BHDDHState) ∘ Prod.map (bhDummyInterface.reply q) id) = id from
      funext fun ⟨_, _⟩ => by simp [bhDummyInterface.decodeReply_reply], PMF.map_id] at hmap
    exact hmap
  rcases q with (⟨i, x⟩ | ⟨⟩) | (⟨i, x⟩ | ⟨i⟩ | (⟨⟩ | w | ⟨⟩ | w | ⟨⟩ | w))
  · dsimp only [bhDDHHandle, bhDDHHandleWord, bhDDHPartyStepWord, StateT.run, bhDummyInterface,
      WordInterface.sum, bhAdaptivePartyInterface]
    cases x <;> dsimp only [SmtInput.equivOption, Option.isSome, Option.getD] <;>
      simp only [bhDDHFinishWord_eq] <;>
      split_ifs <;> simp_all [Machine.closeEval_pure, Prod.map] <;> rfl
  · simp [bhDDHHandle, bhDDHHandleWord, StateT.run, bhDummyInterface, WordInterface.sum,
      Machine.closeEval_pure]
    rfl
  case inr.net.deliverC =>
    dsimp only [bhDDHHandle, bhDDHHandleWord, bhDDHNetBranch, bhNetTag, bhNetWord, StateT.run,
      bhDummyInterface, WordInterface.sum, WordInterface.net]
    cases st.aborted <;> simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, Machine.closeEval_pure, PMF.pure_map, Prod.map_apply, id_eq]
    cases hdel : st.delivered with
    | some _ => simp [Machine.closeEval_pure]
    | none =>
      by_cases hpub : st.pubC = some w
      · cases st.recvHasKey with
        | false => simp [hpub, Machine.closeEval_pure]
        | true =>
          cases he : F.isElem (desc, w) with
          | false =>
            simp only [Option.isNone_none, hpub, decide_true, Bool.true_and, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte,
              (F.decode_eq_none_iff).mpr ((F.isElem_eq_false_iff desc w).mp he),
              Machine.closeEval_pure, PMF.pure_map, Prod.map_apply, id_eq]
          | true =>
            obtain ⟨cElem, hdec, henc⟩ := F.exists_decode_eq_some_of_isElem he
            simp only [Option.isNone_none, hpub, decide_true, Bool.true_and, ↓reduceIte, hdec,
              Machine.closeEval_pure, PMF.pure_map, Prod.map_apply, id_eq]
            rw [← henc, PrimeOrderGroupFamily.wordSub_encode]
      · simp [hpub, Machine.closeEval_pure]
  all_goals
    dsimp only [bhDDHHandle, bhDDHHandleWord, bhDDHNetBranch, bhNetTag, bhNetParty, bhNetWord,
      StateT.run, bhDummyInterface, WordInterface.sum, WordInterface.net]
    cases st.aborted <;> split_ifs <;> simp_all [Machine.closeEval_pure]

private theorem bhDDHHandleWord_inv (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (aElem bElem kElem : F.Carrier desc)
    (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ)
    {st : BHDDHState} (hI : BHDDHInv F.toPrimeOrderGroupFamily desc st) :
    BHDDHInv F.toPrimeOrderGroupFamily desc
      (bhDDHHandleWord F desc (F.encode desc aElem) (F.encode desc bElem)
        (F.encode desc kElem) q st).2 := by
  let Fp := F.toPrimeOrderGroupFamily
  let B := Fp.elemLenBound desc
  have hEnc (g : F.Carrier desc) : optWordBounded B (some (F.encode desc g)) :=
    fun _ h => Option.some.inj h ▸ F.length_encode_le_elemLenBound desc g
  rcases q with (⟨i, x⟩ | ⟨⟩) | q
  · dsimp only [bhDDHHandleWord, bhDDHPartyStepWord]
    split_ifs with h1 h2 h3 h4
    · exact hI
    · rw [bhDDHFinishWord_eq]
      have hM : optWordBounded B (some ((SmtInput.equivOption x).getD [])) := fun _ h => by
        cases h
        obtain ⟨m, _, henc⟩ := F.exists_decode_eq_some_of_isElem
          (Bool.and_eq_true _ _ |>.mp h3).2
        exact henc ▸ F.length_encode_le_elemLenBound desc m
      exact bhDDHInv_finish F desc kElem { hI with pubA := hEnc aElem, pendingMsg := hM }
    · rw [bhDDHFinishWord_eq]
      exact bhDDHInv_finish F desc kElem hI
    · exact { hI with pubB := hEnc bElem }
    · exact { hI with }
  · exact hI
  · dsimp only [bhDDHHandleWord]
    set w := bhNetWord q
    generalize bhNetTag q = k
    fin_cases k <;> dsimp only [bhDDHNetBranch]
    · split_ifs <;> exact { hI with }
    · split_ifs <;> exact { hI with }
    · exact hI
    · exact hI
    · exact hI
    · split_ifs with h1 h2
      · have hw : st.pubA = some w := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h1).2
        exact { hI with deliveredA := hw ▸ hI.pubA, pubB := hEnc bElem }
      · have hw : st.pubA = some w := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h1).2
        exact { hI with deliveredA := hw ▸ hI.pubA }
      · exact hI
    · split_ifs with h1
      · have hw : st.pubB = some w := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h1).2
        exact { hI with deliveredB := hw ▸ hI.pubB }
      · exact hI
    · split_ifs with h1
      · have hsub : optWordBounded B (some (Fp.wordSub desc w (F.encode desc kElem))) :=
          fun _ he => by
            cases he
            obtain ⟨cElem, _, henc⟩ := F.exists_decode_eq_some_of_isElem
              (Bool.and_eq_true _ _ |>.mp h1).2
            rw [← henc, PrimeOrderGroupFamily.wordSub_encode]
            exact F.length_encode_le_elemLenBound desc _
        exact { hI with delivered := hsub }
      · exact hI

private theorem bhDDHHandleWord_reply_len (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (aElem bElem kElem : F.Carrier desc)
    (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ)
    {st : BHDDHState} (hI : BHDDHInv F.toPrimeOrderGroupFamily desc st) :
    (bhDDHHandleWord F desc (F.encode desc aElem) (F.encode desc bElem)
      (F.encode desc kElem) q st).1.length ≤ bhReplyBound F.toPrimeOrderGroupFamily desc := by
  let Fp := F.toPrimeOrderGroupFamily
  let B := Fp.elemLenBound desc
  have hEncK : optWordBounded B (some (F.encode desc kElem)) :=
    fun _ h => Option.some.inj h ▸ F.length_encode_le_elemLenBound desc kElem
  have hparty {o} (ho : optWordBounded B o) : (smtParty.reply o).length ≤ bhReplyBound Fp desc := by
    have _ := length_encSilentOption_bits_le ho
    change (encSilentOption encBits o).length ≤ 8 * B + 32
    omega
  have hconst32 {w : List Bool} (h : w.length ≤ 32) : w.length ≤ bhReplyBound Fp desc :=
    h.trans (Nat.le_add_left _ _)
  have hnetParty {o} (ho : optWordBounded B o) :
      (bhAdaptiveNetPort.reply (.party o)).length ≤ bhReplyBound Fp desc := by
    have _ := length_encSilentOption_bits_le ho
    rw [bhAdaptiveNetReply_party_eq, List.length_cons]
    dsimp only [bhReplyBound, B]
    omega
  have hnetAck : (bhAdaptiveNetPort.reply (.net .ack)).length ≤ bhReplyBound Fp desc :=
    hconst32 (by decide)
  have hnetLeak {o} (ho : optWordBounded B o) :
      (if st.aborted then bhAdaptiveNetPort.reply (.net .ack)
       else bhAdaptiveNetPort.reply (.net (.leak o))).length ≤ bhReplyBound Fp desc := by
    split_ifs
    · exact hnetAck
    · have _ := length_encSilentOption_bits_le ho
      rw [bhAdaptiveNetReply_netLeak_eq, List.length_cons, List.length_cons, List.length_cons]
      dsimp only [bhReplyBound, B]
      omega
  have hcorRecv {o} (ho : optWordBounded B o) :
      (bhAdaptiveNetPort.reply
        (.corrupt (some { current := .receiver o st.delivered, history := none }))).length ≤
        bhReplyBound Fp desc := by
    have _ := length_encSilentOption_bits_le hI.delivered
    have _ := length_encSilentOption_bits_le ho
    rw [bhAdaptiveNetReply_corruptRecv_eq]
    simp only [List.length_cons, List.length_nil, length_encProd, encBits_apply, bhReplyBound]
    dsimp only [B, Fp] at *
    omega
  rcases q with (⟨i, x⟩ | ⟨⟩) | q
  · dsimp only [bhDDHHandleWord, bhDDHPartyStepWord]
    split_ifs <;> first | exact hparty optWordBounded_none | exact hparty hI.delivered
  · exact hconst32 (by change (encProd encBool encBool _).length ≤ 32; enc_len)
  · dsimp only [bhDDHHandleWord]
    generalize bhNetTag q = k
    fin_cases k <;> dsimp only [bhDDHNetBranch]
    · split_ifs <;> first | exact hnetParty optWordBounded_none | exact hnetParty hI.delivered
    · split_ifs <;> dsimp only <;> first
        | exact hconst32 (by decide)
        | exact hcorRecv hEncK
        | exact hcorRecv optWordBounded_none
    · exact hnetLeak hI.pubA
    · exact hnetLeak hI.pubB
    · exact hnetLeak hI.pubC
    · split_ifs <;> exact hnetAck
    · split_ifs <;> exact hnetAck
    · split_ifs <;> exact hnetAck

/-! ### Polynomial-time certification of the word-level handler -/

@[local fun_prop] private theorem computable_bhDDHFinishWord (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {desc : α → F.Desc} {wK : α → List Bool}
    {st : α → BHDDHState} (hdesc : ComputableInPolyTime desc enc F.encDesc)
    (hwK : ComputableInPolyTime wK enc encBits)
    (hst : ComputableInPolyTime st enc encBHDDHState) :
    ComputableInPolyTime (fun a => bhDDHFinishWord F (desc a) (wK a) (st a)) enc encBHDDHState := by
  have _ := F.computableInPolyTime_isElem
  polytime [bhDDHFinishWord]

@[local fun_prop] private theorem computable_mem_finsetFin2 {α : Type} {enc : α ↪ List Bool}
    {i : α → Fin 2} {s : α → Finset (Fin 2)}
    (hi : ComputableInPolyTime i enc (encFinite (Fin 2)))
    (hs : ComputableInPolyTime s enc (encFinite (Finset (Fin 2)))) :
    ComputableInPolyTime (fun a => decide (i a ∈ s a)) enc encBool :=
  (ComputableInPolyTime.of_finite
    (encIn := encProd (encFinite (Fin 2)) (encFinite (Finset (Fin 2))))
    fun p : Fin 2 × Finset (Fin 2) => decide (p.1 ∈ p.2)).comp (hi.prod hs)

@[local fun_prop] private theorem computable_insert_finsetFin2 {α : Type} {enc : α ↪ List Bool}
    {i : α → Fin 2} {s : α → Finset (Fin 2)}
    (hi : ComputableInPolyTime i enc (encFinite (Fin 2)))
    (hs : ComputableInPolyTime s enc (encFinite (Finset (Fin 2)))) :
    ComputableInPolyTime (fun a => insert (i a) (s a)) enc (encFinite (Finset (Fin 2))) :=
  (ComputableInPolyTime.of_finite
    (encIn := encProd (encFinite (Fin 2)) (encFinite (Finset (Fin 2))))
    fun p : Fin 2 × Finset (Fin 2) => insert p.1 p.2).comp (hi.prod hs)

private theorem computable_bhAdaptiveNetQ_parts {α : Type} {enc : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => bhNetTag (bhAdaptiveNetPort.queryDecoder.decode (w a)))
      enc (encFinite (Fin 8)) ∧
    ComputableInPolyTime (fun a => bhNetParty (bhAdaptiveNetPort.queryDecoder.decode (w a)))
      enc (encFinite (Fin 2)) ∧
    ComputableInPolyTime (fun a => bhNetWord (bhAdaptiveNetPort.queryDecoder.decode (w a)))
      enc encBits := by
  let tagF (u : List Bool) : Fin 8 :=
    if !u.headD false then 0
    else if !u.tail.headD false then 1
    else if !u.tail.tail.headD false then
      if !u.tail.tail.tail.headD false then 2
      else if !u.tail.tail.tail.tail.headD false then 3 else 4
    else
      if !u.tail.tail.tail.headD false then 5
      else if !u.tail.tail.tail.tail.headD false then 6 else 7
  let partyF (u : List Bool) : Fin 2 :=
    if !u.headD false then (smtParty.queryDecoder.decode u.tail).1
    else if !u.tail.headD false then (WordPort.finDecoder 2).decode u.tail.tail
    else 0
  let wordF (u : List Bool) : List Bool :=
    if u.headD false && u.tail.headD false && u.tail.tail.headD false then
      if !u.tail.tail.tail.headD false then u.tail.tail.tail.tail
      else u.tail.tail.tail.tail.tail
    else []
  have hparts : ∀ u : List Bool,
      bhNetTag (bhAdaptiveNetPort.queryDecoder.decode u) = tagF u ∧
      bhNetParty (bhAdaptiveNetPort.queryDecoder.decode u) = partyF u ∧
      bhNetWord (bhAdaptiveNetPort.queryDecoder.decode u) = wordF u := fun u => by
    rcases u with _ | ⟨b1, u1⟩
    · exact ⟨rfl, rfl, rfl⟩
    · cases b1
      · exact ⟨rfl, rfl, rfl⟩
      · rcases u1 with _ | ⟨b2, u2⟩
        · exact ⟨rfl, rfl, rfl⟩
        · cases b2
          · exact ⟨rfl, rfl, rfl⟩
          · rcases u2 with _ | ⟨b3, u3⟩
            · exact ⟨rfl, rfl, rfl⟩
            · cases b3 <;> (
                rcases u3 with _ | ⟨b4, u4⟩
                · exact ⟨rfl, rfl, rfl⟩
                · cases b4
                  · exact ⟨rfl, rfl, rfl⟩
                  · rcases u4 with _ | ⟨b5, _⟩
                    · exact ⟨rfl, rfl, rfl⟩
                    · cases b5 <;> exact ⟨rfl, rfl, rfl⟩)
  have hfin2 : ComputableInPolyTime (fun u : List Bool => (WordPort.finDecoder 2).decode u)
      encBits (encFinite (Fin 2)) :=
    (ComputableInPolyTime.of_finite (encIn := encFinEnum (Fin 2)) id).comp
      (WordPort.finDecoder 2).computableInPolyTime
  have hpIdx := WordPort.computable_partyIndex (n := 2) smtIn
  refine ⟨?_, ?_, ?_⟩
  · simpa only [← fun a => (hparts (w a)).1] using
      (by polytime [tagF] : ComputableInPolyTime (fun a => tagF (w a)) enc (encFinite (Fin 8)))
  · simpa only [← fun a => (hparts (w a)).2.1] using
      (by polytime [partyF] : ComputableInPolyTime (fun a => partyF (w a)) enc (encFinite (Fin 2)))
  · simpa only [← fun a => (hparts (w a)).2.2] using
      (by polytime [wordF] : ComputableInPolyTime (fun a => wordF (w a)) enc encBits)

private theorem computable_bhDDHHandleWord_call (F : DecodablePrimeOrderGroupFamily) :
    let Fp := F.toPrimeOrderGroupFamily
    ComputableInPolyTime
      (fun z : (F.DDHInput × List Bool) × (bhDummyInterface.Channel × List Bool) × BHDDHState =>
        let (a, (ch, w), st) := z
        bhDDHHandleWord F a.1.groupParameters
          (F.encode a.1.groupParameters a.1.leftPublic)
          (F.encode a.1.groupParameters a.1.rightPublic)
          (F.encode a.1.groupParameters a.1.candidateShared)
          (bhDummyInterface.decodeQuery ch w) st)
      (encHandlerCall (encProd Fp.encDDHInput encBits) (encFinite bhDummyInterface.Channel)
        encBHDDHState)
      (encProd encBits encBHDDHState) := by
  let Fp := F.toPrimeOrderGroupFamily
  let Call := (F.DDHInput × List Bool) × (bhDummyInterface.Channel × List Bool) × BHDDHState
  let eH := encHandlerCall (encProd Fp.encDDHInput encBits) (encFinite bhDummyInterface.Channel)
    encBHDDHState
  have hx : ComputableInPolyTime (fun z : Call => z.1.1) eH Fp.encDDHInput := by
    polytime [eH, encHandlerCall]
  have hw : ComputableInPolyTime (fun z : Call => z.2.1.2) eH encBits := by
    polytime [eH, encHandlerCall]
  have hdesc := Fp.encDDHInput_groupParameters_polyTime hx
  have hwA := Fp.encDDHInput_leftPublic_polyTime hx
  have hwB := Fp.encDDHInput_rightPublic_polyTime hx
  have hwK := Fp.encDDHInput_candidateShared_polyTime hx
  have _ := F.computableInPolyTime_isElem
  have _ := smtParty.queryDecoder.computableInPolyTime
  refine ComputableInPolyTime.finite_cases (input := eH)
    (tagEncoding := encFinite bhDummyInterface.Channel) (tag := fun z : Call => z.2.1.1)
    (branch := fun c z =>
      bhDDHHandleWord F z.1.1.groupParameters (F.encode z.1.1.groupParameters z.1.1.leftPublic)
        (F.encode z.1.1.groupParameters z.1.1.rightPublic)
        (F.encode z.1.1.groupParameters z.1.1.candidateShared)
        (bhDummyInterface.decodeQuery c z.2.1.2) z.2.2)
    (by polytime [eH, encHandlerCall]) fun c => ?_
  rcases c with (⟨⟩ | ⟨⟩) | ⟨⟩
  · have hi := (WordPort.computable_partyIndex (n := 2) smtIn).comp hw
    have hoM : ComputableInPolyTime
        (fun z : Call => SmtInput.equivOption (smtParty.queryDecoder.decode z.2.1.2).2)
        eH (encSilentOption encBits) :=
      ((ComputableInPolyTime.snd (encFinEnum (Fin 2)) smtIn.query).comp
        (smtParty.queryDecoder.computableInPolyTime.comp hw)).of_enc_eq fun _ => rfl
    have hsmtReply : ∀ o : Option (List Bool), smtParty.reply o = encSilentOption encBits o :=
      fun _ => rfl
    dsimp only [bhDDHHandleWord, bhDDHPartyStepWord, bhDummyInterface, WordInterface.sum,
      bhAdaptivePartyInterface]
    simp only [hsmtReply]
    polytime [eH, encHandlerCall]
  · have hstat : ComputableInPolyTime
        (fun s : Finset (Fin 2) => bhAdaptivePartyInterface.reply .status s)
        (encFinite (Finset (Fin 2))) encBits := ComputableInPolyTime.of_finite _
    dsimp only [bhDDHHandleWord, bhDummyInterface, WordInterface.sum, bhAdaptivePartyInterface]
    polytime [eH, encHandlerCall]
  · obtain ⟨htag, hparty, hword⟩ := computable_bhAdaptiveNetQ_parts hw
    refine ComputableInPolyTime.finite_cases (input := eH) (tagEncoding := encFinite (Fin 8))
      (tag := fun z => bhNetTag (bhAdaptiveNetPort.queryDecoder.decode z.2.1.2))
      (branch := fun k z =>
        bhDDHNetBranch F z.1.1.groupParameters (F.encode z.1.1.groupParameters z.1.1.rightPublic)
          (F.encode z.1.1.groupParameters z.1.1.candidateShared)
          (bhNetParty (bhAdaptiveNetPort.queryDecoder.decode z.2.1.2))
          (bhNetWord (bhAdaptiveNetPort.queryDecoder.decode z.2.1.2)) z.2.2 k) htag fun k => ?_
    fin_cases k <;> (
      dsimp only [bhDDHNetBranch]
      simp only [bhAdaptiveNetReply_party_eq, bhAdaptiveNetReply_netAck_eq,
        bhAdaptiveNetReply_netLeak_eq, bhAdaptiveNetReply_corruptNone_eq,
        bhAdaptiveNetReply_corruptRecv_eq]
      polytime [eH, encHandlerCall])

/-! ### Uniform strict-PPT certificates and asymptotic DDH hybrid hop -/

private theorem isPPTOn_bhDDHRun (F : DecodablePrimeOrderGroupFamily)
    {C₀ : ℕ → Finset (Fin 2)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin 2))))
    {Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView)}
    (hZ : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith bhDummyInterface e.replyBound (Z e.secParam e.aux)) :
    let Fp := F.toPrimeOrderGroupFamily
    IsPPTOn (encProd Fp.encDDHInput encBits) encBool fun a : F.DDHInput × List Bool =>
      bhDDHDistinguisher F C₀ Z a.2 a.1.secParam a.1.groupParameters
        a.1.leftPublic a.1.rightPublic a.1.candidateShared := by
  let Fp := F.toPrimeOrderGroupFamily
  let pairEnc := encProd Fp.encDDHInput encBits
  let oracle (a : F.DDHInput × List Bool) (req : bhDummyInterface.Channel × List Bool) :
      StateT BHDDHState ProbComp (List Bool) := fun st =>
    pure (bhDDHHandleWord F a.1.groupParameters (F.encode _ a.1.leftPublic)
      (F.encode _ a.1.rightPublic) (F.encode _ a.1.candidateShared)
      (bhDummyInterface.decodeQuery req.1 req.2) st)
  have hfst := ComputableInPolyTime.fst Fp.encDDHInput encBits
  have hsec := Fp.encDDHInput_secParam_polyTime hfst
  have hB := Fp.computableInPolyTime_elemLenBound (Fp.encDDHInput_groupParameters_polyTime hfst)
  have hC₀' := hC₀.comp hsec
  have hne := (ComputableInPolyTime.of_finite (encOut := encBool) (decide <| · ≠ ∅)).comp hC₀'
  have hB' := hB.comp (ComputableInPolyTime.fst pairEnc encBits)
  have hrun := hZ.isPPTOn_runState (oracle := oracle)
    (prepare := fun a => ⟨a.1.secParam, bhReplyBound Fp a.1.groupParameters, a.2⟩)
    (initial := fun a => { aborted := decide (C₀ a.1.secParam ≠ ∅), corrupted := C₀ a.1.secParam })
    (resources := fun a _ => bhStateBound Fp a.1.groupParameters)
    (by polytime [bhReplyBound]) (computable_bhDDHHandleWord_call F).isPPTOn (by polytime)
    (fun a st => BHDDHInv Fp a.1.groupParameters st) (fun a => bhDDHInv_init Fp _ _)
    (by polytime [bhStateBound])
    (fun ⟨x, _⟩ req st hI y hy => by
      simp only [oracle, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
      subst hy
      exact ⟨bhDDHHandleWord_inv F _ _ _ _ _ hI,
        (bhDDHHandleWord_reply_len F _ _ _ _ _ hI).trans
          (Nat.add_le_add (Nat.mul_le_mul_right _ (by decide)) (by decide)),
        (length_encBHDDHState_le (bhDDHHandleWord_inv F _ _ _ _ _ hI)).trans (Nat.le_add_left _ _)⟩)
  refine (hrun.map (f := fun res : Bool × BHDDHState => if res.2.aborted then false else res.1)
    (by polytime)).congr fun ⟨x, z⟩ => ?_
  let d := x.groupParameters
  let s₀ : BHDDHState := { aborted := decide (C₀ x.secParam ≠ ∅), corrupted := C₀ x.secParam }
  let h := bhDDHHandle F d x.leftPublic x.rightPublic x.candidateShared
  let M := bhDDHMachine F d (C₀ x.secParam) x.leftPublic x.rightPublic x.candidateShared
  rw [ProbComp.eval_map, ProbOracleComp.eval_runState, ProbOracleComp.lowerWith,
    ProbOracleComp.runWith_simulate]
  have hlw := ProbOracleComp.runWith_map_state_of_invariant
    (fun q st => Machine.closeEval ((h q).run st))
    (fun q st => ProbOracleComp.runWith (fun cw s => (oracle (x, z) cw s).eval)
      (bhDummyInterface.lowerQuery (bhReplyBound Fp d) q) st)
    id (BHDDHInv Fp d)
    (fun q st hI r st' hmem => by
      rw [bhDDHHandle_eq_word F d _ _ _ q st, PMF.mem_support_pure_iff] at hmem
      exact (Prod.mk.inj hmem).2.symm ▸ bhDDHHandleWord_inv F d _ _ _ q hI)
    (fun q st hI => by
      rw [bhDDHHandle_eq_word F d x.leftPublic x.rightPublic x.candidateShared q st]
      simp only [WordInterface.lowerQuery, oracle, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, bhDummyInterface.decodeQuery_request, ProbComp.eval_pure,
        PMF.pure_map, Prod.map, id_eq]
      exact congrArg PMF.pure (congrArg (·, _) (congrArg _ (List.take_of_length_le
        (bhDDHHandleWord_reply_len F d x.leftPublic x.rightPublic _ q hI)).symm)))
    (Z x.secParam z) s₀ (bhDDHInv_init Fp _ _)
  rw [show (fun p : Bool × BHDDHState => match p with | (a, s') => (a, id s')) = id from
    funext fun ⟨_, _⟩ => rfl, PMF.map_id, id_eq] at hlw
  rw [← hlw, show ProbOracleComp.runWith (fun q st => Machine.closeEval ((h q).run st))
      (Z x.secParam z) s₀ = Machine.closeEval (M.runFrom (Z x.secParam z) s₀) from
      (Machine.closeEval_runFrom M (Z x.secParam z) s₀).symm,
    show (bhDDHDistinguisher F C₀ Z z x.secParam d _ _ _).eval = Machine.closeEval _ from rfl,
    Machine.closeEval_bind]
  exact PMF.bind_congr_on_support _ _ _ fun _ _ => (Machine.closeEval_pure _).symm

/-- Uniform strict-PPT certificate for `bhDDHDistinguisher F C₀ Z z` (#5293, #8377): for every
polynomial-time initial corruption schedule `C₀`, every uniform strict oracle-PPT adaptive
environment `Z` over `bhDummyInterface`, and every fixed auxiliary word `z`, the early-abort
DDH distinguisher `bhDDHDistinguisher F C₀ Z z` is uniform strict PPT. -/
theorem isPPT_bhDDHDistinguisher (F : DecodablePrimeOrderGroupFamily)
    {C₀ : ℕ → Finset (Fin 2)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin 2))))
    {Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView)}
    (hZ : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith bhDummyInterface e.replyBound (Z e.secParam e.aux))
    (z : List Bool) :
    (bhDDHDistinguisher F C₀ Z z).IsPPT :=
  (isPPTOn_bhDDHRun F hC₀ hZ).preprocess
    (prepare := fun x : F.DDHInput => (x, z)) (by polytime)

/-- Uniform strict-PPT certificate for `bhDDHDistinguisherSampled F C₀ Z draw` (#5293, #8377):
for every polynomial-time initial corruption schedule `C₀`, every uniform strict oracle-PPT
adaptive environment `Z` over `bhDummyInterface`, and every uniform strict-PPT auxiliary-input
sampler `draw`, `bhDDHDistinguisherSampled F C₀ Z draw` is uniform strict PPT. -/
theorem isPPT_bhDDHDistinguisherSampled (F : DecodablePrimeOrderGroupFamily)
    {C₀ : ℕ → Finset (Fin 2)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin 2))))
    {Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView)}
    (hZ : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith bhDummyInterface e.replyBound (Z e.secParam e.aux))
    {draw : Computational.Sampler} (hdraw : IsPPTOn encUnary encBits draw) :
    (bhDDHDistinguisherSampled F C₀ Z draw).IsPPT := by
  let Fp := F.toPrimeOrderGroupFamily
  have hcomp := (IsPPTOn.keep_input (hdraw.preprocess (Fp.encDDHInput_secParam_polyTime .id'))).bind
    (isPPTOn_bhDDHRun F hC₀ hZ)
  exact hcomp.congr fun x => by
    simp only [bhDDHDistinguisherSampled, Fp, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
      Function.comp_def]

/-- Unregistered asymptotic DDH hybrid hop for the erasing adaptive DH-OTP channel in this
library's snapshot adaptive UC word model (original library step toward #8377 and #5293, not an
ITM UC theorem [Canetti2020] and not full `fsmtGroupAdaptive` emulation): under
`PrimeOrderGroupFamily.DDH` for `fun n => PMF.pure (d n)`, the real adaptive execution of
`bhOTPChannel F d` (with `adaptiveDummyAdversary C₀`) and the independent-key hybrid
`bhMidMachine F (d κ) (C₀ κ) true` are `Computational.Close` for every polynomial-time initial
corruption schedule `C₀` and every uniform strict oracle-PPT adaptive environment `Z` over
`bhDummyInterface`. -/
theorem close_bhReal_bhMid_true_of_ddh (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} {C₀ : ℕ → Finset (Fin 2)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin 2))))
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    {Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView)}
    (hZ : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith bhDummyInterface e.replyBound (Z e.secParam e.aux)) :
    Computational.Close
      (adaptiveExec .adaptive (bhOTPChannel F d) (adaptiveDummyAdversary C₀ BHNetQ BHNetR) Z)
      (fun κ z => (bhMidMachine F (d κ) (C₀ κ) true).run (Z κ z)) := by
  intro draw hdraw
  have hadv := hddh _ (isPPT_bhDDHDistinguisherSampled F hC₀ hZ hdraw)
  have hle : ∀ κ, Game.advantage
      (Computational.sampled
        (adaptiveExec .adaptive (bhOTPChannel F d) (adaptiveDummyAdversary C₀ BHNetQ BHNetR) Z)
        draw κ)
      (Computational.sampled
        (fun κ z => (bhMidMachine F (d κ) (C₀ κ) true).run (Z κ z)) draw κ) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
          (bhDDHDistinguisherSampled F C₀ Z draw) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
          (bhDDHDistinguisherSampled F C₀ Z draw) κ) := fun κ =>
    advantage_bhReal_bhMid_true_sampled_le_ddh F d C₀ Z draw κ
  negligible using hle

/-! ### Concrete oracle-PPT certificate for `bhZeroPadEnv` -/

private def bhLeakOpt (w : List Bool) : Option (List Bool) :=
  match bhAdaptiveNetPort.replyDecoder.decode w with
  | .net (.leak o) => o
  | _ => none

@[local fun_prop] private theorem computable_bhLeakOpt {α : Type} {enc : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => bhLeakOpt (w a)) enc (encSilentOption encBits) := by
  have heq : ∀ u : List Bool,
      bhLeakOpt u =
        if u.headD false && u.tail.headD false && !u.tail.tail.isEmpty then
          (Decoder.option .bits).decode u.tail.tail.tail
        else none := fun u => by
    rcases u with _ | ⟨b1, u1⟩
    · rfl
    · cases b1 with
      | false => rfl
      | true =>
        rcases u1 with _ | ⟨b2, u2⟩
        · rfl
        · cases b2 with
          | false => rfl
          | true => rcases u2 with _ | ⟨b3, u3⟩ <;> rfl
  have _ := (Decoder.option Decoder.bits).computableInPolyTime
  simpa only [← heq] using (by polytime : ComputableInPolyTime (fun a =>
    if (w a).headD false && (w a).tail.headD false && !(w a).tail.tail.isEmpty then
      (Decoder.option .bits).decode (w a).tail.tail.tail
    else none) enc (encSilentOption encBits))

private theorem isOraclePPTOn_bhQueryBind {α γ : Type} {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    {lim : α → ℕ} {q : α → AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ}
    {k : α → List Bool → ProbOracleComp BHDummySpec γ}
    (hch : ComputableInPolyTime (fun a => bhDummyInterface.channel (q a)) ea
      (encFinite bhDummyInterface.Channel))
    (hreq : ComputableInPolyTime (fun a => bhDummyInterface.request (q a)) ea encBits)
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hk : IsOraclePPTOn (encProd ea encBits) ec fun p =>
      ProbOracleComp.lowerWith bhDummyInterface (lim p.1) (k p.1 p.2)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith bhDummyInterface (lim a)
        (ProbOracleComp.query (q a) >>= fun r => k a (bhDummyInterface.reply (q a) r)) :=
  (IsOraclePPTOn.bind_with
    (second := fun a w => ProbOracleComp.lowerWith bhDummyInterface (lim a) (k a w))
    (bhDummyInterface.isOraclePPTOn_lowerWith_query hch hreq hlim) hk).congr
    fun _ _ _ _ => by
      simp only [ProbOracleComp.lowerWith_bind, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_map, PMF.bind_map]
      rfl

private theorem isOraclePPTOn_bhIgnore {α γ : Type} {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    {lim : α → ℕ} (q : α → AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ)
    {k : α → ProbOracleComp BHDummySpec γ}
    (hch : ComputableInPolyTime (fun a => bhDummyInterface.channel (q a)) ea
      (encFinite bhDummyInterface.Channel))
    (hreq : ComputableInPolyTime (fun a => bhDummyInterface.request (q a)) ea encBits)
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hk : IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith bhDummyInterface (lim a) (k a)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith bhDummyInterface (lim a)
        (ProbOracleComp.query (q a) >>= fun _ => k a) :=
  isOraclePPTOn_bhQueryBind (q := q) (k := fun a _ => k a) hch hreq hlim
    (hk.preprocess (ComputableInPolyTime.fst ea encBits))

private theorem bhLeakOpt_reply (q : BHNetQ) (r : AdaptiveNetR (List Bool) BHNetR BHView) :
    bhLeakOpt (bhDummyInterface.reply (.inr (.net q)) r) =
      match r with | .net (.leak o) => o | _ => none := by
  simp [bhLeakOpt, bhDummyInterface, WordInterface.sum, WordInterface.net,
    bhAdaptiveNetPort.replyDecoder.decode_enc]

private theorem isOraclePPTOn_bhLeakDeliver (qLeak : BHNetQ) (qDel : List Bool → BHNetQ)
    (hdel : ComputableInPolyTime
      (fun w : List Bool => bhDummyInterface.request (.inr (.net (qDel w)))) encBits encBits)
    {k : EnvParam → ProbOracleComp BHDummySpec Bool}
    (hk : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith bhDummyInterface e.replyBound (k e)) :
    IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith bhDummyInterface e.replyBound (do
        let r ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net qLeak))
        let _ ← ProbOracleComp.query (spec := BHDummySpec)
          (.inr (.net (qDel ((bhLeakOpt (bhDummyInterface.reply (.inr (.net qLeak)) r)).getD []))))
        k e) :=
  let chN : bhDummyInterface.Channel := .inr ()
  isOraclePPTOn_bhQueryBind (ea := encEnvParam) (lim := EnvParam.replyBound)
    (q := fun _ => .inr (.net qLeak))
    (k := fun e w => ProbOracleComp.query (spec := BHDummySpec)
      (.inr (.net (qDel ((bhLeakOpt w).getD [])))) >>= fun _ => k e)
    (.const chN) (.const _) (by polytime)
    (isOraclePPTOn_bhIgnore (ea := encProd encEnvParam encBits)
      (lim := fun p : EnvParam × List Bool => p.1.replyBound)
      (fun p => .inr (.net (qDel ((bhLeakOpt p.2).getD [])))) (.const chN)
      (hdel.comp (by polytime)) (by polytime) (hk.preprocess (ComputableInPolyTime.fst _ _)))

private theorem bhPartyQuery_send_eq (w : List Bool) :
    bhDummyInterface.request (.inl (.party 0 (.send w))) =
      encProd (encFinEnum (Fin 2)) (encSilentOption encBits) (0, some w) := rfl

/-- The concrete `8`-call zero-padding adaptive environment `bhZeroPadEnv F d` from
`UCAdaptiveOTPChannel.Concrete` is uniform strict oracle PPT over `bhDummyInterface` whenever `d`
is computable in polynomial time (#5293, #8377). -/
theorem isOraclePPTOn_bhZeroPadEnv (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith bhDummyInterface e.replyBound
        (bhZeroPadEnv F d e.secParam e.aux) := by
  have hzero : ComputableInPolyTime (fun e : EnvParam => F.encode (d e.secParam) 0)
      encEnvParam encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_zero (hd.comp (by polytime))
  let chP : bhDummyInterface.Channel := .inl (.inl ())
  let chN : bhDummyInterface.Channel := .inr ()
  have hC := isOraclePPTOn_bhIgnore (ea := encEnvParam) (lim := EnvParam.replyBound)
    (fun _ => .inl (.party 0 .recv)) (.const chP) (.const _) (by polytime)
    (isOraclePPTOn_bhQueryBind (ea := encEnvParam) (lim := EnvParam.replyBound)
      (q := fun _ => .inr (.net .leakC))
      (k := fun e w => pure (decide (bhLeakOpt w = some (F.encode (d e.secParam) 0))))
      (.const chN) (.const _) (by polytime)
      (((by polytime : ComputableInPolyTime
        (fun p : EnvParam × List Bool =>
          decide (bhLeakOpt p.2 = some (F.encode (d p.1.secParam) 0)))
        (encProd encEnvParam encBits) encBool).isOraclePPTOn).congr fun _ _ _ _ => by
          rw [ProbOracleComp.lowerWith_pure]))
  have hB := isOraclePPTOn_bhIgnore (ea := encEnvParam) (lim := EnvParam.replyBound)
    (fun _ => .inl (.party 1 .recv)) (.const chP) (.const _) (by polytime)
    (isOraclePPTOn_bhLeakDeliver .leakB .deliverB
      (by simp only [bhDummyInterface, WordInterface.sum, WordInterface.net, Sum.elim_inr,
        bhAdaptiveNetQuery_deliverB_eq]; polytime) hC)
  have hA := isOraclePPTOn_bhIgnore (ea := encEnvParam) (lim := EnvParam.replyBound)
    (fun e => .inl (.party 0 (.send (F.encode (d e.secParam) 0)))) (.const chP)
    (by simp only [bhPartyQuery_send_eq]; polytime) (by polytime)
    (isOraclePPTOn_bhLeakDeliver .leakA .deliverA
      (by simp only [bhDummyInterface, WordInterface.sum, WordInterface.net, Sum.elim_inr,
        bhAdaptiveNetQuery_deliverA_eq]; polytime) hB)
  have hleak (q : BHNetQ) (r : AdaptiveNetR (List Bool) BHNetR BHView) :
      (bhLeakOpt (bhDummyInterface.reply (.inr (.net q)) r)).getD [] =
        match r with | .net (.leak (some w)) => w | _ => [] := by
    rw [bhLeakOpt_reply q r]
    cases r with
    | party _ | corrupt _ => rfl
    | net nr => cases nr with | ack => rfl | leak o => cases o <;> rfl
  refine hA.congr fun e _ _ _ => congrArg (ProbOracleComp.runWith _ · _)
    (congrArg (ProbOracleComp.lowerWith _ _) ?_)
  dsimp only [bhZeroPadEnv]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun rA => ?_))
  rw [hleak .leakA rA]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
    congrArg _ (funext fun rB => ?_)))
  rw [hleak .leakB rB]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
    congrArg _ (funext fun rC => ?_)))
  rw [bhLeakOpt_reply .leakC rC]
  cases rC with
  | party _ | corrupt _ => rfl
  | net nr => cases nr with | ack => rfl | leak o => cases o <;> simp

end

end Cslib.Crypto.Protocols.UC
