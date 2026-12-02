/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Probabilistic.PPT.Capture

/-!
# Word-level steps of the simulator of the dual-mode DDH commitment

This module presents the state of the dummy-adversary simulator `crsCommitSim F d` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/Core.lean` as binary words, and
certifies its two steps, initialization and one activation, as uniform strict-PPT word programs in
the model of `CslibFrontier/Crypto/Protocols/UC/PPT.lean` (#8377, #5293). The certificate of the
simulator is assembled from these facts in
`CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/Certificates.lean`.

## Model boundary

Everything here is stated in this library's static-corruption, pull-based, uniform strict-PPT word
model; no equivalence with ITM UC [Canetti2020] is claimed. The only hypothesis is that the family
of group descriptions `d : ℕ → F.Desc` hard-wired into the simulator is computable in polynomial
time from the unary security parameter.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encCRSSimCommit`, `Cslib.Crypto.Protocols.UC.encCRSSimRec`,
  `Cslib.Crypto.Protocols.UC.encCRSSimState`, `Cslib.Crypto.Protocols.UC.crsSimStateDecoder`,
  `Cslib.Crypto.Protocols.UC.crsSimWordCodec`: binary encodings, total decoder and `WordCodec` of
  the simulator state `CRSSimState` (exponents in binary).

## Main results

* `Cslib.Crypto.Protocols.UC.crsCommitSim_init_isPPTOn`: initialization, followed by the encoding
  of the initial state, is uniform strict PPT.
* `Cslib.Crypto.Protocols.UC.crsCommitSim_handle_isOraclePPTOn`: one word-level activation over
  `crsCommitIdealNetPort` and `crsCommitRealNetPort` is uniform strict oracle PPT.

## Implementation notes

An activation branches on the constructor of the request, on the corruption set, and on which
optional parts of the sanitized state are present. These finitely many shapes are computed in
polynomial time from the call. For every value of the shapes, the activation is run on the request
and the state forced into that value; there it unfolds to a straight-line program: calls to `fcom`,
at most one draw of an exponent, conditionals on computed conditions, and a returned reply and
state. A local tactic certifies each such program step by step. Forcing a state into its own shape
does not change its sanitized form, and an activation reads its state only through
`sanitizeSimState`, so the family selected by the computed shapes is the activation itself.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: the ideal
  functionalities for commitments and for a common reference string.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Binary state codec of the simulator -/

/-- Binary encoding of a `CRSSimCommit` in declaration field order `(msg, rand)` via
`encProd encCRSCommitMsg encNat`: the word `encCRSCommitMsg msg` framed, followed by the exponent
`rand` unframed in **binary** (`encNat`). -/
enc_structure encCRSSimCommit : CRSSimCommit where
  msg : encCRSCommitMsg, rand : encNat

/-- Total polynomial-time decoder for `encCRSSimCommit`. -/
private def crsSimCommitDecoder : Decoder encCRSSimCommit :=
  (Decoder.pair crsCommitMsgDecoder Decoder.nat).map
    (fun (msg, rand) => { msg := msg, rand := rand }) (fun sc => (sc.msg, sc.rand))
    (fun _ => rfl) (fun _ => rfl)

/-- Bijective payload representation of `CRSSimRec` as `Bool ⊕ Option CRSCommitMsg`
(`waiting ↦ inl false`, `opened ↦ inl true`, `committed c? ↦ inr c?`). -/
@[expose] def CRSSimRec.equivSum : CRSSimRec ≃ Bool ⊕ Option CRSCommitMsg where
  toFun
    | .waiting => .inl false
    | .opened => .inl true
    | .committed c? => .inr c?
  invFun
    | .inl false => .waiting
    | .inl true => .opened
    | .inr c? => .committed c?
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro ((_ | _) | _) <;> rfl

/-- Binary encoding of a `CRSSimRec` via `encSum encBool (encOption encCRSCommitMsg)`:
`waiting ↦ [false, false]`, `opened ↦ [false, true]`, `committed none ↦ [true]` and
`committed (some c) ↦ true :: true :: encCRSCommitMsg c`. -/
@[expose] def encCRSSimRec : CRSSimRec ↪ List Bool :=
  CRSSimRec.equivSum.toEmbedding.trans (encSum encBool (encOption encCRSCommitMsg))

/-- Total polynomial-time decoder for `encCRSSimRec`. -/
private def crsSimRecDecoder : Decoder encCRSSimRec :=
  (Decoder.sum Decoder.bool (Decoder.option crsCommitMsgDecoder)).mapEquiv CRSSimRec.equivSum

/-- Binary encoding of a `CRSSimState` in declaration field order: the exponents `x` and `s` in
**binary** (`encNat`), the four words `wh`, `wu`, `wv`, `wDelta` raw, `simCommit` by
`encOption encCRSSimCommit`, `recState` by `encCRSSimRec`, and `extracted` by `encOption encBool`;
every field framed except the last. -/
enc_structure encCRSSimState : CRSSimState where
  x : encNat, s : encNat, wh : encBits, wu : encBits, wv : encBits, wDelta : encBits,
  simCommit : (encOption encCRSSimCommit), recState : encCRSSimRec,
  extracted : (encOption encBool)

/-- Total polynomial-time decoder for `encCRSSimState`. -/
def crsSimStateDecoder : Decoder encCRSSimState :=
  (Decoder.pair Decoder.nat (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits
    (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
      (Decoder.pair (Decoder.option crsSimCommitDecoder)
        (Decoder.pair crsSimRecDecoder (Decoder.option Decoder.bool))))))))).map
    (fun (x, s, wh, wu, wv, wDelta, simCommit, recState, extracted) =>
      { x := x, s := s, wh := wh, wu := wu, wv := wv, wDelta := wDelta,
        simCommit := simCommit, recState := recState, extracted := extracted })
    (fun st => (st.x, st.s, st.wh, st.wu, st.wv, st.wDelta, st.simCommit, st.recState,
      st.extracted))
    (fun _ => rfl) (fun _ => rfl)

/-- `WordCodec` for `CRSSimState` backed by `encCRSSimState` and `crsSimStateDecoder`, used by the
certificate of `crsCommitSim` at every security parameter and corruption set. -/
def crsSimWordCodec : WordCodec CRSSimState where
  enc := encCRSSimState
  decode := crsSimStateDecoder.decode
  decode_enc := crsSimStateDecoder.decode_enc

/-- `crsSimWordCodec.enc` is `encCRSSimState`. -/
@[simp] theorem crsSimWordCodec_enc : crsSimWordCodec.enc = encCRSSimState := by rfl

/-- `crsSimWordCodec.decode` is `crsSimStateDecoder.decode`. -/
@[simp] theorem crsSimWordCodec_decode : crsSimWordCodec.decode = crsSimStateDecoder.decode := by
  rfl

/-! ### Lowered typed programs of the simulator -/

noncomputable section

private abbrev IdealQ : Type := RoutedNetQ 2 CommitmentInput CommitmentBackdoor
private abbrev IdealR : Type := RoutedNetR CommitmentOutput (Option CommitmentOutput)
private abbrev RealQ : Type := RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ
private abbrev RealR : Type := RoutedNetR CommitmentOutput CRSCommitFullNetR

private abbrev idealI : WordInterface (netSpec IdealQ IdealR) :=
  WordInterface.net crsCommitIdealNetPort

/-- The reply encoding of `crsCommitRealNetPort`, written as a nested sum encoding. -/
private abbrev realReplyEnc : RealR ↪ List Bool :=
  encSum fcomPartyPort.reply
    (encSum crsCommitRawNetPort.reply (encSum (encOption encCRSTriple) encCRSTriple))

/-- The typed program family `prog`, lowered to words with the reply limit `lim`, is strict
oracle PPT. -/
private structure Low {α β : Type} (enc : α ↪ List Bool) (lim : α → ℕ) (out : β ↪ List Bool)
    (prog : α → ProbOracleComp (netSpec IdealQ IdealR) β) : Prop where
  lowered : IsOraclePPTOn enc out (fun a => ProbOracleComp.lowerWith idealI (lim a) (prog a))

private theorem low_pure {α β : Type} {enc : α ↪ List Bool} {lim : α → ℕ} {out : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f enc out) : Low enc lim out (fun a => pure (f a)) :=
  ⟨(hf.isPPTOn.isOraclePPTOn (Operation := idealI.Channel)).congr fun _ _ _ _ => by
    simp [ProbOracleComp.lowerWith]⟩

private theorem low_sample_bind {α β γ : Type} {enc : α ↪ List Bool} {lim : α → ℕ}
    {mid : β ↪ List Bool} {out : γ ↪ List Bool} {samp : α → ProbComp β}
    {k : α → β → ProbOracleComp (netSpec IdealQ IdealR) γ} (hs : IsPPTOn enc mid samp)
    (hk : Low (encProd enc mid) (fun p => lim p.1) out (fun p => k p.1 p.2)) :
    Low enc lim out (fun a => ProbOracleComp.sample (samp a) >>= k a) :=
  ⟨(IsOraclePPTOn.bind_with
    (second := fun a b => ProbOracleComp.lowerWith idealI (lim a) (k a b))
    hs.isOraclePPTOn hk.lowered).congr fun _ _ _ _ => by
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample]⟩

private theorem low_query_bind {α γ : Type} {enc : α ↪ List Bool} {lim : α → ℕ}
    {out : γ ↪ List Bool} {q : α → IdealQ}
    {k : α → IdealR → ProbOracleComp (netSpec IdealQ IdealR) γ}
    (hlim : ComputableInPolyTime lim enc encUnary)
    (hq : ComputableInPolyTime q enc crsCommitIdealNetPort.query)
    (hk : ∀ r, Low enc lim out (fun a => k a r)) :
    Low enc lim out (fun a => queryNet (q a) >>= k a) := by
  have := finite_commitmentOutput
  have hfirst := (IsOraclePPTOn.query_take (Operation := idealI.Channel) () hq.encoding_comp
    hlim).map crsCommitIdealNetPort.replyDecoder.computableInPolyTime
  have hsecond := IsOraclePPTOn.finite_cases (tagEncoding := crsCommitIdealNetPort.reply)
    (tag := Prod.snd)
    (branch := fun r (pair : α × IdealR) =>
      ProbOracleComp.lowerWith idealI (lim pair.1) (k pair.1 r))
    (ComputableInPolyTime.snd enc crsCommitIdealNetPort.reply)
    (fun r => (hk r).lowered.preprocess
      (ComputableInPolyTime.fst enc crsCommitIdealNetPort.reply))
  exact ⟨(IsOraclePPTOn.bind_with
    (second := fun a b => ProbOracleComp.lowerWith idealI (lim a) (k a b))
    hfirst hsecond).congr fun _ _ _ _ => by
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, queryNet,
        ProbOracleComp.simulate_query]
      rfl⟩

private theorem low_query_then {α γ : Type} {enc : α ↪ List Bool} {lim : α → ℕ}
    {out : γ ↪ List Bool} {q : α → IdealQ} {k : α → ProbOracleComp (netSpec IdealQ IdealR) γ}
    (hlim : ComputableInPolyTime lim enc encUnary)
    (hq : ComputableInPolyTime q enc crsCommitIdealNetPort.query) (hk : Low enc lim out k) :
    Low enc lim out (fun a => queryNet (q a) >>= fun _ => k a) :=
  low_query_bind hlim hq fun _ => hk

private theorem low_cond {α γ : Type} {enc : α ↪ List Bool} {lim : α → ℕ} {out : γ ↪ List Bool}
    {c : α → Bool} {yes no : α → ProbOracleComp (netSpec IdealQ IdealR) γ}
    (hc : ComputableInPolyTime c enc encBool) (hyes : Low enc lim out yes)
    (hno : Low enc lim out no) : Low enc lim out (fun a => if c a then yes a else no a) :=
  ⟨(IsOraclePPTOn.cond hc hyes.lowered hno.lowered).congr fun a _ _ _ => by split_ifs <;> rfl⟩

private theorem low_ite {α γ : Type} {enc : α ↪ List Bool} {lim : α → ℕ} {out : γ ↪ List Bool}
    {c : α → Prop} [∀ a, Decidable (c a)] {yes no : α → ProbOracleComp (netSpec IdealQ IdealR) γ}
    (hc : ComputableInPolyTime (fun a => decide (c a)) enc encBool) (hyes : Low enc lim out yes)
    (hno : Low enc lim out no) : Low enc lim out (fun a => if c a then yes a else no a) :=
  ⟨(IsOraclePPTOn.ite hc hyes.lowered hno.lowered).congr fun a _ _ _ => by split_ifs <;> rfl⟩

/-! ### Polynomial-time facts for the pieces of an activation -/

attribute [local fun_prop] ComputableInPolyTime.binary_mod'

@[local fun_prop] private theorem computableInPolyTime_commitMsg {α : Type}
    {enc : α ↪ List Bool} {c : α → Option CRSCommitMsg}
    (hc : ComputableInPolyTime c enc (encOption encCRSCommitMsg)) :
    ComputableInPolyTime (fun a => (PlainNetR.commitMsg (c a) : CRSCommitNetR)) enc
      crsCommitRawNetPort.reply :=
  ((ComputableInPolyTime.optionSome _).comp
    ((ComputableInPolyTime.sumInl _ (encOption encCRSOpenMsg)).comp hc)).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem computableInPolyTime_openMsg {α : Type}
    {enc : α ↪ List Bool} {o : α → Option CRSOpenMsg}
    (ho : ComputableInPolyTime o enc (encOption encCRSOpenMsg)) :
    ComputableInPolyTime (fun a => (PlainNetR.openMsg (o a) : CRSCommitNetR)) enc
      crsCommitRawNetPort.reply :=
  ((ComputableInPolyTime.optionSome _).comp
    ((ComputableInPolyTime.sumInr (encOption encCRSCommitMsg) _).comp ho)).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem computableInPolyTime_committed {α : Type}
    {enc : α ↪ List Bool} {c : α → Option CRSCommitMsg}
    (hc : ComputableInPolyTime c enc (encOption encCRSCommitMsg)) :
    ComputableInPolyTime (fun a => CRSSimRec.committed (c a)) enc encCRSSimRec :=
  ((ComputableInPolyTime.sumInr encBool _).comp hc).of_enc_eq fun _ => rfl

/-- The receiver record of a sanitized state. -/
private def sanitizeRec (B : ℕ) : CRSSimRec → CRSSimRec
  | .committed (some c) =>
    if c.c₁.length ≤ B ∧ c.c₂.length ≤ B then .committed (some c) else .committed none
  | other => other

private theorem sanitizeSimState_eq (B q : ℕ) (st : CRSSimState) :
    sanitizeSimState B q st =
      { x := st.x % q, s := st.s % q, wh := clampWord B st.wh, wu := clampWord B st.wu,
        wv := clampWord B st.wv, wDelta := clampWord B st.wDelta,
        simCommit := st.simCommit.map fun sc =>
          { msg := { c₁ := clampWord B sc.msg.c₁, c₂ := clampWord B sc.msg.c₂ },
            rand := sc.rand % q }
        recState := sanitizeRec B st.recState, extracted := st.extracted } := by
  rcases st with ⟨_, _, _, _, _, _, _, _ | (_ | _) | _, _⟩ <;> rfl

private theorem computableInPolyTime_equivSum {α : Type} {enc : α ↪ List Bool}
    {r : α → CRSSimRec} (hr : ComputableInPolyTime r enc encCRSSimRec) :
    ComputableInPolyTime (fun a => CRSSimRec.equivSum (r a)) enc
      (encSum encBool (encOption encCRSCommitMsg)) :=
  hr.of_enc_eq fun _ => rfl

@[local fun_prop] private theorem computableInPolyTime_sanitizeRec {α : Type}
    {enc : α ↪ List Bool} {B : α → ℕ} {r : α → CRSSimRec}
    (hB : ComputableInPolyTime B enc encUnary) (hr : ComputableInPolyTime r enc encCRSSimRec) :
    ComputableInPolyTime (fun a => sanitizeRec (B a) (r a)) enc encCRSSimRec := by
  have hsum := computableInPolyTime_equivSum hr
  have h : ComputableInPolyTime
      (fun a => (CRSSimRec.equivSum (r a)).elim (fun b => (Sum.inl b : Bool ⊕ Option CRSCommitMsg))
        fun o => Sum.inr (o.elim none fun c =>
          if c.c₁.length ≤ B a ∧ c.c₂.length ≤ B a then some c else none))
      enc (encSum encBool (encOption encCRSCommitMsg)) := by
    fun_prop
  exact h.of_enc_eq fun a => by
    rcases r a with _ | (_ | c) | _ <;> try rfl
    simp only [sanitizeRec, CRSSimRec.equivSum, Equiv.coe_fn_mk, Sum.elim_inr, Option.elim_some]
    split_ifs <;> rfl

@[local fun_prop] private theorem computableInPolyTime_sanitizeSimState {α : Type}
    {enc : α ↪ List Bool} {B q : α → ℕ} {st : α → CRSSimState}
    (hB : ComputableInPolyTime B enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hst : ComputableInPolyTime st enc encCRSSimState) :
    ComputableInPolyTime (fun a => sanitizeSimState (B a) (q a) (st a)) enc encCRSSimState := by
  simp only [sanitizeSimState_eq]
  fun_prop

/-! ### Shapes of a query and of a state -/

/-- The constructor of a query of the real network port. -/
private inductive QShape : Type
  | party | readCommit | readOpen | deliverCommit | deliverOpen | crsParty (i : Fin 2) | crsBack
  deriving DecidableEq, Fintype

/-- The constructor of the receiver record of a sanitized state. -/
private inductive RecShape : Type
  | waiting | committedNone | committedSome | opened
  deriving DecidableEq

private instance : Fintype RecShape :=
  ⟨{.waiting, .committedNone, .committedSome, .opened}, fun k => by cases k <;> simp⟩

private def qShape : RealQ → QShape
  | .inl _ => .party
  | .inr (.inl .readCommit) => .readCommit
  | .inr (.inl .readOpen) => .readOpen
  | .inr (.inl (.deliverCommit _)) => .deliverCommit
  | .inr (.inl (.deliverOpen _)) => .deliverOpen
  | .inr (.inr (.inl (i, _))) => .crsParty i
  | .inr (.inr (.inr _)) => .crsBack

private def queryCommit : RealQ → CRSCommitMsg
  | .inr (.inl (.deliverCommit c)) => c
  | _ => { c₁ := [], c₂ := [] }

private def queryOpen : RealQ → CRSOpenMsg
  | .inr (.inl (.deliverOpen o)) => o
  | _ => { bit := false, rand := 0 }

/-- A query of the shape `kq` with the payloads `c` and `o`. -/
private def mkQ : QShape → CRSCommitMsg → CRSOpenMsg → RealQ
  | .party, _, _ => .inl (0, .query)
  | .readCommit, _, _ => .inr (.inl .readCommit)
  | .readOpen, _, _ => .inr (.inl .readOpen)
  | .deliverCommit, c, _ => .inr (.inl (.deliverCommit c))
  | .deliverOpen, _, o => .inr (.inl (.deliverOpen o))
  | .crsParty i, _, _ => .inr (.inr (.inl (i, ())))
  | .crsBack, _, _ => .inr (.inr (.inr ()))

private def recShape : CRSSimRec → RecShape
  | .waiting => .waiting
  | .committed none => .committedNone
  | .committed (some _) => .committedSome
  | .opened => .opened

/-- The simulated commitment stored in a state, or a default. -/
private def simCommitOf (st : CRSSimState) : CRSSimCommit :=
  st.simCommit.getD { msg := { c₁ := [], c₂ := [] }, rand := 0 }

/-- The simulated commitment stored in a state, sanitized. -/
private def sanCommitOf (B q : ℕ) (st : CRSSimState) : CRSSimCommit :=
  { msg := { c₁ := clampWord B (simCommitOf st).msg.c₁
             c₂ := clampWord B (simCommitOf st).msg.c₂ }
    rand := (simCommitOf st).rand % q }

/-- The commitment stored in a receiver record, or a default. -/
private def recMsg : CRSSimRec → CRSCommitMsg
  | .committed (some c) => c
  | _ => { c₁ := [], c₂ := [] }

/-- The commitment stored in the receiver record of a state, clamped. -/
private def recMsgOf (B : ℕ) (st : CRSSimState) : CRSCommitMsg :=
  { c₁ := clampWord B (recMsg st.recState).c₁, c₂ := clampWord B (recMsg st.recState).c₂ }

private def fixCommit : Bool → CRSSimState → Option CRSSimCommit
  | true, st => some (simCommitOf st)
  | false, _ => none

private def fixRec (B : ℕ) : RecShape → CRSSimState → CRSSimRec
  | .waiting, _ => .waiting
  | .committedNone, _ => .committed none
  | .committedSome, st => .committed (some (recMsgOf B st))
  | .opened, _ => .opened

private theorem fixRec_waiting (B : ℕ) (st : CRSSimState) :
    fixRec B .waiting st = .waiting := rfl

private theorem fixRec_committedNone (B : ℕ) (st : CRSSimState) :
    fixRec B .committedNone st = .committed none := rfl

private theorem fixRec_committedSome (B : ℕ) (st : CRSSimState) :
    fixRec B .committedSome st = .committed (some (recMsgOf B st)) := rfl

private theorem fixRec_opened (B : ℕ) (st : CRSSimState) : fixRec B .opened st = .opened := rfl

/-- The state `st` with its two optional parts forced into the shapes `b` and `k`. -/
private def fixSt (B : ℕ) (b : Bool) (k : RecShape) (st : CRSSimState) : CRSSimState :=
  { st with simCommit := fixCommit b st, recState := fixRec B k st }

private theorem simCommit_sanitize_fixSt_true (B q : ℕ) (k : RecShape) (st : CRSSimState) :
    (sanitizeSimState B q (fixSt B true k st)).simCommit = some (sanCommitOf B q st) := rfl

private theorem simCommit_sanitize_fixSt_false (B q : ℕ) (k : RecShape) (st : CRSSimState) :
    (sanitizeSimState B q (fixSt B false k st)).simCommit = none := rfl

private theorem recState_sanitize_fixSt (B q : ℕ) (b : Bool) (k : RecShape) (st : CRSSimState) :
    (sanitizeSimState B q (fixSt B b k st)).recState = fixRec B k st := by
  cases k
  · rfl
  · rfl
  · exact ite_eq_left ⟨length_clampWord_le _ _, length_clampWord_le _ _⟩
  · rfl

@[local fun_prop] private theorem computableInPolyTime_sanCommitOf {α : Type}
    {enc : α ↪ List Bool} {B q : α → ℕ} {st : α → CRSSimState}
    (hB : ComputableInPolyTime B enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hst : ComputableInPolyTime st enc encCRSSimState) :
    ComputableInPolyTime (fun a => sanCommitOf (B a) (q a) (st a)) enc encCRSSimCommit := by
  unfold sanCommitOf simCommitOf
  fun_prop

@[local fun_prop] private theorem computableInPolyTime_recMsg {α : Type} {enc : α ↪ List Bool}
    {r : α → CRSSimRec} (hr : ComputableInPolyTime r enc encCRSSimRec) :
    ComputableInPolyTime (fun a => recMsg (r a)) enc encCRSCommitMsg := by
  have hsum := computableInPolyTime_equivSum hr
  have h : ComputableInPolyTime
      (fun a => (CRSSimRec.equivSum (r a)).elim (fun _ => ({ c₁ := [], c₂ := [] } : CRSCommitMsg))
        fun o => o.getD { c₁ := [], c₂ := [] }) enc encCRSCommitMsg := by
    fun_prop
  exact h.of_enc_eq fun a => by rcases r a with _ | (_ | c) | _ <;> rfl

@[local fun_prop] private theorem computableInPolyTime_recMsgOf {α : Type}
    {enc : α ↪ List Bool} {B : α → ℕ} {st : α → CRSSimState}
    (hB : ComputableInPolyTime B enc encUnary)
    (hst : ComputableInPolyTime st enc encCRSSimState) :
    ComputableInPolyTime (fun a => recMsgOf (B a) (st a)) enc encCRSCommitMsg := by
  unfold recMsgOf
  fun_prop

@[local fun_prop] private theorem computableInPolyTime_recShape {α : Type} {enc : α ↪ List Bool}
    {r : α → CRSSimRec} (hr : ComputableInPolyTime r enc encCRSSimRec) :
    ComputableInPolyTime (fun a => recShape (r a)) enc (encFinite RecShape) := by
  have hsum := computableInPolyTime_equivSum hr
  have h : ComputableInPolyTime
      (fun a => (CRSSimRec.equivSum (r a)).elim
        (fun b => if b then RecShape.opened else RecShape.waiting)
        fun o => if o.isSome then RecShape.committedSome else RecShape.committedNone)
      enc (encFinite RecShape) := by
    fun_prop
  exact h.of_enc_eq fun a => by rcases r a with _ | (_ | c) | _ <;> rfl

@[local fun_prop] private theorem computableInPolyTime_fixSt {α : Type} {enc : α ↪ List Bool}
    {B : α → ℕ} {st : α → CRSSimState} (b : Bool) (k : RecShape)
    (hB : ComputableInPolyTime B enc encUnary)
    (hst : ComputableInPolyTime st enc encCRSSimState) :
    ComputableInPolyTime (fun a => fixSt (B a) b k (st a)) enc encCRSSimState := by
  cases b <;> cases k <;> simp only [fixSt, fixCommit, fixRec, simCommitOf] <;> fun_prop

@[local fun_prop] private theorem computableInPolyTime_fixRec {α : Type} {enc : α ↪ List Bool}
    {B : α → ℕ} {st : α → CRSSimState} (k : RecShape)
    (hB : ComputableInPolyTime B enc encUnary)
    (hst : ComputableInPolyTime st enc encCRSSimState) :
    ComputableInPolyTime (fun a => fixRec (B a) k (st a)) enc encCRSSimRec := by
  cases k <;> simp only [fixRec] <;> fun_prop

/-! ### The activation as a family of straight-line programs -/

/-- Everything one activation reads, as a record. -/
private structure SimFrame (F : PrimeOrderGroupFamily) : Type where
  secParam : ℕ
  lim : ℕ
  desc : F.Desc
  corrupted : Finset (Fin 2)
  shape : QShape
  c : CRSCommitMsg
  o : CRSOpenMsg
  st : CRSSimState

private enc_structure encSimFrame (F : PrimeOrderGroupFamily) : SimFrame F where
  secParam : encUnary, lim : encUnary, desc : F.encDesc,
  corrupted : (encFinite (Finset (Fin 2))), shape : (encFinite QShape), c : encCRSCommitMsg,
  o : encCRSOpenMsg, st : encCRSSimState

/-- One activation of the simulator on a frame, with the query and the state forced into the
shapes `kq`, `b` and `k`. -/
private def simBranch (F : PrimeOrderGroupFamily) (C : Finset (Fin 2))
    (kq : QShape) (b : Bool) (k : RecShape) (fr : SimFrame F) :
    ProbOracleComp (netSpec IdealQ IdealR) (RealR × CRSSimState) :=
  ((crsCommitSimWith F fr.desc C (F.sampleExp fr.secParam fr.desc)
    (F.sampleExp fr.secParam fr.desc)).handle (mkQ kq fr.c fr.o)).run
      (fixSt (elemLenBound F fr.desc) b k fr.st)

private theorem computableInPolyTime_commitQuery {α : Type} {enc : α ↪ List Bool}
    {b : α → Bool} (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun a => (Sum.inl (0, .commit (b a)) : IdealQ)) enc
      crsCommitIdealNetPort.query :=
  (ComputableInPolyTime.of_finite
    fun b : Bool => (Sum.inl (0, .commit b) : IdealQ)).comp hb

/-- Certify a straight-line program of the simulator step by step. -/
local macro "low_steps" : tactic => `(tactic|
  repeat' first
    | (refine low_pure ?_; fun_prop)
    | (refine low_sample_bind (PrimeOrderGroupFamily.isPPTOn_sampleExp _ ?_ ?_) ?_
       fun_prop; fun_prop)
    | (refine low_query_then ?_ ?_ ?_; fun_prop; fun_prop)
    | (refine low_query_then ?_ (computableInPolyTime_commitQuery ?_) ?_; fun_prop; fun_prop)
    | (refine low_query_bind ?_ ?_ fun r => ?_; fun_prop; fun_prop
       rcases r with (_ | _ | (_ | _)) | (_ | _ | (_ | _)) <;> dsimp only)
    | (refine low_cond ?_ ?_ ?_; fun_prop)
    | (refine low_ite ?_ ?_ ?_; fun_prop))

/-- One activation on forced shapes is a certified straight-line program. -/
private abbrev LowBranch (F : PrimeOrderGroupFamily) (C : Finset (Fin 2)) (kq : QShape)
    (b : Bool) (k : RecShape) : Prop :=
  Low (encSimFrame F) (fun fr => fr.lim) (encProd realReplyEnc encCRSSimState)
    (fun fr => simBranch F C kq b k fr)

/-- Unfold one activation on forced shapes to its straight-line program. -/
local macro "sim_unfold" : tactic => `(tactic|
  simp only [LowBranch, simBranch, crsCommitSimWith, StateT.run, mkQ, fixRec_waiting,
    fixRec_committedNone, fixRec_committedSome, fixRec_opened, simCommit_sanitize_fixSt_true,
    simCommit_sanitize_fixSt_false, recState_sanitize_fixSt])

private theorem lowBranch_party (F : PrimeOrderGroupFamily) (C : Finset (Fin 2)) (b : Bool)
    (k : RecShape) : LowBranch F C .party b k := by
  sim_unfold
  low_steps

private theorem lowBranch_crsParty (F : PrimeOrderGroupFamily) (C : Finset (Fin 2)) (i : Fin 2)
    (b : Bool) (k : RecShape) : LowBranch F C (.crsParty i) b k := by
  sim_unfold
  low_steps

private theorem lowBranch_crsBack (F : PrimeOrderGroupFamily) (C : Finset (Fin 2)) (b : Bool)
    (k : RecShape) : LowBranch F C .crsBack b k := by
  sim_unfold
  low_steps

private theorem lowBranch_readCommit (F : PrimeOrderGroupFamily) (C : Finset (Fin 2)) (b : Bool)
    (k : RecShape) : LowBranch F C .readCommit b k := by
  cases b <;> sim_unfold <;> low_steps

private theorem lowBranch_readOpen (F : PrimeOrderGroupFamily) (C : Finset (Fin 2)) (b : Bool)
    (k : RecShape) : LowBranch F C .readOpen b k := by
  cases b <;> sim_unfold <;> low_steps

private theorem lowBranch_deliverCommit (F : PrimeOrderGroupFamily) (C : Finset (Fin 2))
    (b : Bool) (k : RecShape) : LowBranch F C .deliverCommit b k := by
  cases b <;> cases k <;> sim_unfold <;> low_steps

private theorem lowBranch_deliverOpen (F : PrimeOrderGroupFamily) (C : Finset (Fin 2))
    (b : Bool) (k : RecShape) : LowBranch F C .deliverOpen b k := by
  cases b <;> cases k <;> sim_unfold <;> low_steps

private theorem lowBranch (F : PrimeOrderGroupFamily) (C : Finset (Fin 2)) (kq : QShape)
    (b : Bool) (k : RecShape) : LowBranch F C kq b k := by
  cases kq
  exacts [lowBranch_party F C b k, lowBranch_readCommit F C b k, lowBranch_readOpen F C b k,
    lowBranch_deliverCommit F C b k, lowBranch_deliverOpen F C b k, lowBranch_crsParty F C _ b k,
    lowBranch_crsBack F C b k]

/-! ### Dispatch on the shapes of the request and of the state -/

@[local fun_prop] private theorem computableInPolyTime_qShape {α : Type} {enc : α ↪ List Bool}
    {q : α → RealQ} (hq : ComputableInPolyTime q enc crsCommitRealNetPort.query) :
    ComputableInPolyTime (fun a => qShape (q a)) enc (encFinite QShape) :=
  ((computableInPolyTime_crsCommitRealNetPort_query_elim (out := encFinite QShape)
    (.const QShape.party)
    (computableInPolyTime_crsCommitRawNetPort_query_elim
      (.of_finite fun b : Bool => if b then QShape.readOpen else QShape.readCommit)
      (.const QShape.deliverCommit) (.const QShape.deliverOpen))
    (.of_finite fun p : Fin 2 × Unit => QShape.crsParty p.1) (.const QShape.crsBack)).comp
      hq).of_enc_eq fun a => by
        simp only [Function.comp_apply]
        rcases q a with _ | (_ | _ | _ | _) | ⟨_, ⟨⟩⟩ | ⟨⟩ <;> rfl

@[local fun_prop] private theorem computableInPolyTime_queryCommit {α : Type}
    {enc : α ↪ List Bool} {q : α → RealQ}
    (hq : ComputableInPolyTime q enc crsCommitRealNetPort.query) :
    ComputableInPolyTime (fun a => queryCommit (q a)) enc encCRSCommitMsg :=
  ((computableInPolyTime_crsCommitRealNetPort_query_elim (.const { c₁ := [], c₂ := [] })
    (computableInPolyTime_crsCommitRawNetPort_query_elim (.const { c₁ := [], c₂ := [] }) .id'
      (.const { c₁ := [], c₂ := [] }))
    (.const { c₁ := [], c₂ := [] }) (.const { c₁ := [], c₂ := [] })).comp hq).of_enc_eq fun a => by
      simp only [Function.comp_apply]
      rcases q a with _ | (_ | _ | _ | _) | ⟨_, ⟨⟩⟩ | ⟨⟩ <;> rfl

@[local fun_prop] private theorem computableInPolyTime_queryOpen {α : Type}
    {enc : α ↪ List Bool} {q : α → RealQ}
    (hq : ComputableInPolyTime q enc crsCommitRealNetPort.query) :
    ComputableInPolyTime (fun a => queryOpen (q a)) enc encCRSOpenMsg :=
  ((computableInPolyTime_crsCommitRealNetPort_query_elim (.const { bit := false, rand := 0 })
    (computableInPolyTime_crsCommitRawNetPort_query_elim (.const { bit := false, rand := 0 })
      (.const { bit := false, rand := 0 }) .id')
    (.const { bit := false, rand := 0 }) (.const { bit := false, rand := 0 })).comp
      hq).of_enc_eq fun a => by
        simp only [Function.comp_apply]
        rcases q a with _ | (_ | _ | _ | _) | ⟨_, ⟨⟩⟩ | ⟨⟩ <;> rfl

/-- The shapes that select the straight-line program of an activation. -/
private abbrev SimTag : Type := Finset (Fin 2) × QShape × Bool × RecShape

private def simTag (F : PrimeOrderGroupFamily) (fr : SimFrame F) : SimTag :=
  (fr.corrupted, fr.shape, fr.st.simCommit.isSome,
    recShape (sanitizeSimState (elemLenBound F fr.desc) (F.order fr.desc) fr.st).recState)

private theorem isOraclePPTOn_simBranch_simTag (F : PrimeOrderGroupFamily) :
    IsOraclePPTOn (encSimFrame F) (encProd realReplyEnc encCRSSimState)
      (fun fr => ProbOracleComp.lowerWith idealI fr.lim
        (simBranch F (simTag F fr).1 (simTag F fr).2.1 (simTag F fr).2.2.1 (simTag F fr).2.2.2
          fr)) :=
  IsOraclePPTOn.finite_cases
    (tagEncoding := encProd (encFinite (Finset (Fin 2)))
      (encProd (encFinite QShape) (encProd encBool (encFinite RecShape))))
    (tag := simTag F)
    (branch := fun t fr => ProbOracleComp.lowerWith idealI fr.lim
      (simBranch F t.1 t.2.1 t.2.2.1 t.2.2.2 fr))
    (by unfold simTag; fun_prop) fun t => (lowBranch F t.1 t.2.1 t.2.2.1 t.2.2.2).lowered

/-- The frame of an activation with parameter `p`, request `q` and state `st`. -/
private def simFrame (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (p : PPTParam 2) (q : RealQ)
    (st : CRSSimState) : SimFrame F :=
  { secParam := p.secParam, lim := p.replyBound, desc := d p.secParam, corrupted := p.corrupted,
    shape := qShape q, c := queryCommit q, o := queryOpen q, st := st }

private theorem sanitizeSimState_fixSt (B q : ℕ) (st : CRSSimState) :
    sanitizeSimState B q
        (fixSt B st.simCommit.isSome (recShape (sanitizeSimState B q st).recState) st) =
      sanitizeSimState B q st := by
  rcases st with ⟨x, s, wh, wu, wv, wD, _ | sc, _ | (_ | c) | _, ext⟩ <;> try rfl
  all_goals
    by_cases h : c.c₁.length ≤ B ∧ c.c₂.length ≤ B
    · simp [sanitizeSimState, fixSt, fixRec, fixCommit, recShape, recMsgOf, recMsg, simCommitOf,
        clampWord, h]
    · simp [sanitizeSimState, fixSt, fixRec, fixCommit, recShape, simCommitOf, h]

private theorem simBranch_simFrame (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (p : PPTParam 2) (q : RealQ) (st : CRSSimState) :
    simBranch F (simTag F (simFrame F d p q st)).1 (simTag F (simFrame F d p q st)).2.1
        (simTag F (simFrame F d p q st)).2.2.1 (simTag F (simFrame F d p q st)).2.2.2
        (simFrame F d p q st) =
      ((crsCommitSim F d p.secParam p.corrupted).handle q).run st := by
  have hq (C : Finset (Fin 2)) (sI sR : ProbComp ℕ) :
      (crsCommitSimWith F (d p.secParam) C sI sR).handle
          (mkQ (qShape q) (queryCommit q) (queryOpen q)) =
        (crsCommitSimWith F (d p.secParam) C sI sR).handle q := by
    rcases q with _ | (_ | _ | _ | _) | ⟨_, ⟨⟩⟩ | ⟨⟩ <;> rfl
  simp only [simBranch, simTag, simFrame, crsCommitSim, hq]
  simp only [crsCommitSimWith, StateT.run, sanitizeSimState_fixSt]

/-- One word-level activation of `crsCommitSim F d` over `crsCommitIdealNetPort` and
`crsCommitRealNetPort`, with its state presented by `crsSimWordCodec`, is uniform strict oracle
PPT in the activation parameter, the request word and the state word, when the group descriptions
`d κ` are computable in polynomial time from the unary security parameter (#8377, #5293;
static-corruption, pull-based word model, not ITM UC [Canetti2020]). -/
theorem crsCommitSim_handle_isOraclePPTOn (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 2)
        (encFinite (WordInterface.net crsCommitRealNetPort).Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (crsCommitSim F d) (WordInterface.net crsCommitIdealNetPort)
        (WordInterface.net crsCommitRealNetPort) (fun _ _ => crsSimWordCodec) x.1 x.2.1 x.2.2) := by
  have hframe : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
        simFrame F d x.1 (crsCommitRealNetPort.queryDecoder.decode x.2.1.2)
          (crsSimStateDecoder.decode x.2.2))
      (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) (encSimFrame F) := by
    unfold simFrame encHandlerCall
    fun_prop
  have hpost : ComputableInPolyTime
      (fun y : RealR × CRSSimState => (realReplyEnc y.1, encCRSSimState y.2))
      (encProd realReplyEnc encCRSSimState) (encProd encBits encBits) :=
    (ComputableInPolyTime.fst realReplyEnc encCRSSimState).encoding_comp.prod
      (ComputableInPolyTime.snd realReplyEnc encCRSSimState).encoding_comp
  refine (((isOraclePPTOn_simBranch_simTag F).map hpost).preprocess hframe).congr
    fun x _ _ _ => ?_
  simp only [simBranch_simFrame, wordHandle, crsSimWordCodec_enc, crsSimWordCodec_decode]
  rfl

/-- Initializing `crsCommitSim F d` and encoding the initial state with `crsSimWordCodec` is
uniform strict PPT in the activation parameter, when the group descriptions `d κ` are computable
in polynomial time from the unary security parameter (#8377, #5293; static-corruption, pull-based
word model, not ITM UC [Canetti2020]). -/
theorem crsCommitSim_init_isPPTOn (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encPPTParam 2) encBits
      (fun p => crsSimWordCodec.enc <$> (crsCommitSim F d p.secParam p.corrupted).init) := by
  have hinit : IsPPTOn (encPPTParam 2) encCRSSimState
      (fun p => (crsCommitSim F d p.secParam p.corrupted).init) := by
    simp only [crsCommitSim, crsCommitSimWith]
    refine IsPPTOn.ite ?_ ?_ ?_
    · exact (ComputableInPolyTime.of_finite
        fun C : Finset (Fin 2) => decide ((0 : Fin 2) ∈ C)).comp (by fun_prop)
    · refine IsPPTOn.bind_with (PrimeOrderGroupFamily.isPPTOn_sampleExp _ ?_ ?_)
        (IsPPTOn.bind_with (PrimeOrderGroupFamily.isPPTOn_sampleExp _ ?_ ?_)
          (IsPPTOn.bind_with (PrimeOrderGroupFamily.isPPTOn_sampleExp _ ?_ ?_)
            (ComputableInPolyTime.isPPTOn ?_))) <;> fun_prop
    · refine IsPPTOn.bind_with (PrimeOrderGroupFamily.isPPTOn_sampleExp _ ?_ ?_)
        (IsPPTOn.bind_with (PrimeOrderGroupFamily.isPPTOn_sampleExp _ ?_ ?_)
          (ComputableInPolyTime.isPPTOn ?_)) <;> fun_prop
  simp only [crsSimWordCodec_enc]
  exact hinit.map (ComputableInPolyTime.of_eq fun _ => rfl)

end

end Cslib.Crypto.Protocols.UC
