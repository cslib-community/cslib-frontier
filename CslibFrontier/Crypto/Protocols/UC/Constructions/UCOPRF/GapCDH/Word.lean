/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Computational.DiffieHellman.GapCDH.Assumption
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Protocols.OPRF.Scheme
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Concrete
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Certified Word Ports and Strict Oracle-PPT Gap-CDH Reduction for Hashed-DH (`2HashDH`) UC OPRF

This module constructs the binary `WordPort` / `WordInterface` presentation (`oprfPartyPort`,
`oprfRealNetPort`, `oprfExecWire`), concrete session reply cap (`oprfSessionReplyCap`),
`.hashGroup` element-length query predicate (`OPRFROElemBounded`), explicit honest-server (`C = ∅`)
Gap-CDH reduction (`oprfToGapCDHWord` over `oprfGapCDHHandler`), and its uniform strict
oracle-PPT certificate (`isOraclePPTOn_oprfToGapCDHWord`) for `oprfReal`.

Distributional coupling against the bad-event dummy game, concrete advantage bounds, and
asymptotic Gap-CDH results for `C ≠ {1}` belong to the follow-up UC OPRF reduction layer.

## Main definitions

* `Cslib.Crypto.Protocols.UC.OPRF.oprfPartyPort`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfRealNetPort`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfExecWire`: total polynomial-time `WordPort` and
  `WordInterface` presentations for `oprfReal`.
* `Cslib.Crypto.Protocols.UC.OPRF.oprfSessionReplyCap`,
  `Cslib.Crypto.Protocols.UC.OPRF.OPRFROElemBounded`: concrete reply-cap surface and `.hashGroup`
  descriptor element-length predicate.
* `Cslib.Crypto.Protocols.UC.OPRF.OPRFGapCDHState`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfGapCDHHandler`,
  `Cslib.Crypto.Protocols.UC.OPRF.oprfToGapCDHWord`: explicit `C = ∅` Gap-CDH reduction.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.oprfExecWire_reply_length_le`: reply-cap bound for
  `oprfExecWire`.
* `Cslib.Crypto.Protocols.UC.OPRF.oprfGapCDHUnifHandler`,
  `Cslib.Crypto.Protocols.UC.OPRF.closeTo_oprfGapCDHHandler_unif`: uniform-randomness Gap-CDH
  handler and `2 / 2 ^ κ` close-to step bound against `oprfGapCDHHandler`.
* `Cslib.Crypto.Protocols.UC.OPRF.UnifiedReplyInv`,
  `Cslib.Crypto.Protocols.UC.OPRF.unifiedStep_reply_length_le`,
  `Cslib.Crypto.Protocols.UC.OPRF.runWith_lowerWith_of_queriesSatisfy_of_inv`: reply-cap invariant
  and wire-lowering preservation for `unifiedStep`.
* `Cslib.Crypto.Protocols.UC.OPRF.isOraclePPTOn_oprfToGapCDHWord`: uniform strict oracle-PPT
  certificate for `oprfToGapCDHWord`.

## References

* [S. Jarecki, A. Kiayias, H. Krawczyk, *Round-Optimal Password-Protected Secret Sharing and
  T-PAKE in the Password-Only Model*][JareckiKiayiasKrawczyk2014]: background for `2HashDH` OPRF.
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], 3rd edition,
  §12.4.4 (p. 434): Gap-CDH assumption. -/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Cslib.Crypto Cslib.Crypto.Protocols.UC Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### 1. Certified `WordPort` and `WordInterface` presentations for `oprfReal` -/

/-- Payload equivalence `OPRFInput ≃ Unit ⊕ Unit ⊕ List Bool ⊕ Unit ⊕ List Bool`. -/
@[expose] def OPRFInput.equivSum :
    OPRFInput ≃ Unit ⊕ Unit ⊕ List Bool ⊕ Unit ⊕ List Bool where
  toFun
    | .params => .inl ()
    | .allow => .inr (.inl ())
    | .eval x => .inr (.inr (.inl x))
    | .poll => .inr (.inr (.inr (.inl ())))
    | .serverEval x => .inr (.inr (.inr (.inr x)))
  invFun
    | .inl () => .params
    | .inr (.inl ()) => .allow
    | .inr (.inr (.inl x)) => .eval x
    | .inr (.inr (.inr (.inl ()))) => .poll
    | .inr (.inr (.inr (.inr x))) => .serverEval x
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ | x | ⟨⟩ | x <;> rfl

/-- Payload equivalence `OPRFOutput Desc ≃ Desc ⊕ ℕ`. -/
@[expose] def OPRFOutput.equivSum (Desc : Type) : OPRFOutput Desc ≃ Desc ⊕ ℕ where
  toFun | .params d => .inl d | .value y => .inr y
  invFun | .inl d => .params d | .inr y => .value y
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with d | y <;> rfl

/-- Payload equivalence `OPRFNetQ ≃ Unit ⊕ Unit ⊕ Unit ⊕ List Bool ⊕ List Bool`. -/
@[expose] def OPRFNetQ.equivSum : OPRFNetQ ≃ Unit ⊕ Unit ⊕ Unit ⊕ List Bool ⊕ List Bool where
  toFun
    | .readParams => .inl ()
    | .readBlinded => .inr (.inl ())
    | .readResponse => .inr (.inr (.inl ()))
    | .deliverToServer a => .inr (.inr (.inr (.inl a)))
    | .deliverToClient b => .inr (.inr (.inr (.inr b)))
  invFun
    | .inl () => .readParams
    | .inr (.inl ()) => .readBlinded
    | .inr (.inr (.inl ())) => .readResponse
    | .inr (.inr (.inr (.inl a))) => .deliverToServer a
    | .inr (.inr (.inr (.inr b))) => .deliverToClient b
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ | ⟨⟩ | a | b <;> rfl

/-- Payload equivalence `OPRFNetR Desc ≃ Desc ⊕ Option (List Bool) ⊕ Unit`. -/
@[expose] def OPRFNetR.equivSum (Desc : Type) :
    OPRFNetR Desc ≃ Desc ⊕ Option (List Bool) ⊕ Unit where
  toFun | .params d => .inl d | .msg w => .inr (.inl w) | .ack => .inr (.inr ())
  invFun | .inl d => .params d | .inr (.inl w) => .msg w | .inr (.inr ()) => .ack
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with d | w | ⟨⟩ <;> rfl

/-- Payload equivalence `OPRFROQuery F ≃ (F.Desc × List Bool) ⊕ (List Bool × List Bool)`. -/
@[expose] def OPRFROQuery.equivSum (F : DecodablePrimeOrderGroupFamily) :
    OPRFROQuery F ≃ (F.Desc × List Bool) ⊕ (List Bool × List Bool) where
  toFun | .hashGroup d x => .inl (d, x) | .hashOut x u => .inr (x, u)
  invFun | .inl (d, x) => .hashGroup d x | .inr (x, u) => .hashOut x u
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨d, x⟩ | ⟨x, u⟩ <;> rfl

/-- Payload equivalence `OPRFROValue ≃ List Bool ⊕ ℕ`. -/
@[expose] def OPRFROValue.equivSum : OPRFROValue ≃ List Bool ⊕ ℕ where
  toFun | .groupElem w => .inl w | .digest y => .inr y
  invFun | .inl w => .groupElem w | .inr y => .digest y
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with w | y <;> rfl

/-- Single-party word port for `OPRFInput → OPRFOutput F.Desc`. -/
@[expose] def oprfInputPort (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : WordPort OPRFInput (OPRFOutput F.Desc) :=
  .ofEquiv OPRFInput.equivSum (.sum .unit (.sum .unit (.sum .bits (.sum .unit .bits))))
    (OPRFOutput.equivSum F.Desc) (.sum descDecoder .nat)

/-- Two-party word port for `oprfReal` and `foprf`. -/
abbrev oprfPartyPort (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc) :
    WordPort (Fin 2 × OPRFInput) (Option (OPRFOutput F.Desc)) :=
  WordPort.party (oprfInputPort F descDecoder)

/-- Raw protocol network word port (`OPRFNetQ → OPRFNetR F.Desc`). -/
@[expose] def oprfRawNetPort (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : WordPort OPRFNetQ (OPRFNetR F.Desc) :=
  .ofEquiv OPRFNetQ.equivSum (.sum .unit (.sum .unit (.sum .unit (.sum .bits .bits))))
    (OPRFNetR.equivSum F.Desc) (.sum descDecoder (.sum (.option .bits) .unit))

/-- Random-oracle query word port (`OPRFROQuery F → OPRFROValue`). -/
@[expose] def oprfROPort (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : WordPort (OPRFROQuery F) OPRFROValue :=
  .ofEquiv (OPRFROQuery.equivSum F) (.sum (.pair descDecoder .bits) (.pair .bits .bits))
    OPRFROValue.equivSum (.sum .bits .nat)

/-- Full routed random-oracle network word port inside `oprfReal`. -/
abbrev oprfROFullPort (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc) :
    WordPort (RoutedNetQ 2 (OPRFROQuery F) (OPRFROQuery F)) (RoutedNetR OPRFROValue OPRFROValue) :=
  WordPort.sum (WordPort.party (oprfROPort F descDecoder)) (oprfROPort F descDecoder)

/-- Unrouted full network word port for `oprfReal`. -/
abbrev oprfFullNetPort (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : WordPort (OPRFRealNetQ F) (OPRFRealNetR F) :=
  WordPort.sum (oprfRawNetPort F descDecoder) (oprfROFullPort F descDecoder)

/-- Statically routed real network word port for `oprfReal`. -/
abbrev oprfRealNetPort (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc) :
    WordPort (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
      (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)) :=
  WordPort.sum (oprfPartyPort F descDecoder) (oprfFullNetPort F descDecoder)

/-- Combined execution word interface for `oprfReal` dummy environments. -/
abbrev oprfExecWire (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc) :
    WordInterface (OPRFExecSpec F) :=
  WordInterface.exec (oprfPartyPort F descDecoder) (oprfRealNetPort F descDecoder)

/-- Concrete reply-length cap dominating every reply of `oprfReal` / `unifiedStep` when
`(F.encDesc d).length ≤ descCap`, `F.elemLenBound d ≤ elemCap`, `y < 2 ^ outBits`, and all queried
`.hashGroup d' _` satisfy `F.elemLenBound d' ≤ elemCap`. -/
@[expose] def oprfSessionReplyCap (descCap elemCap outBits : ℕ) : ℕ :=
  descCap + elemCap + outBits + 20

/-- Query predicate ensuring every `.hashGroup d' x` query (party-routed or backdoor) issued by a
program uses a group description whose element encoding bound is at most `elemCap`. -/
@[expose] def OPRFROElemBounded (F : DecodablePrimeOrderGroupFamily) (elemCap : ℕ)
    {α : Type} (P : ProbOracleComp (OPRFExecSpec F) α) : Prop :=
  P.QueriesSatisfy fun
    | .inr (.inr (.inr (.inl (_, .hashGroup d' _)))) => F.elemLenBound d' ≤ elemCap
    | .inr (.inr (.inr (.inr (.hashGroup d' _)))) => F.elemLenBound d' ≤ elemCap
    | _ => True

/-- Party-reply length predicate used by `oprfExecWire_reply_length_le`. -/
@[expose] def OPRFPartyReplyBounded (F : DecodablePrimeOrderGroupFamily) (descCap outB : ℕ) :
    Option (OPRFOutput F.Desc) → Prop
  | none => True
  | some (.params d) => (F.encDesc d).length ≤ descCap
  | some (.value y) => (encNat y).length ≤ outB

/-- Network-reply length predicate used by `oprfExecWire_reply_length_le`. -/
@[expose] def OPRFNetReplyBounded (F : DecodablePrimeOrderGroupFamily) (descCap elemCap outB : ℕ) :
    RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F) → Prop
  | .inl o => OPRFPartyReplyBounded F descCap outB o
  | .inr (.inl (.params d)) => (F.encDesc d).length ≤ descCap
  | .inr (.inl (.msg (some w))) => w.length ≤ elemCap
  | .inr (.inl _) => True
  | .inr (.inr (.inl (some (.groupElem w)))) => w.length ≤ elemCap
  | .inr (.inr (.inl (some (.digest y)))) => (encNat y).length ≤ outB
  | .inr (.inr (.inl none)) => True
  | .inr (.inr (.inr (.groupElem w))) => w.length ≤ elemCap
  | .inr (.inr (.inr (.digest y))) => (encNat y).length ≤ outB

private theorem oprfPartyPort_reply_length_le (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {descCap outB : ℕ} {r : Option (OPRFOutput F.Desc)}
    (hr : OPRFPartyReplyBounded F descCap outB r) :
    ((oprfPartyPort F descDecoder).reply r).length ≤ descCap + outB + 4 := by
  dsimp only [oprfPartyPort, WordPort.party, oprfInputPort, WordPort.ofEquiv, WordPort.ofDecoder]
  cases r with
  | none => enc_len [WordPort.reply, encOption_none]
  | some o =>
    cases o with
    | params d =>
      have : (F.encDesc d).length ≤ descCap := hr
      enc_len [WordPort.reply, encOption_some, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding, Equiv.coe_fn_mk, OPRFOutput.equivSum]
    | value y =>
      have : (encNat y).length ≤ outB := hr
      enc_len [WordPort.reply, encOption_some, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding, Equiv.coe_fn_mk, OPRFOutput.equivSum]

private theorem oprfROPort_reply_length_le (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {elemCap outB : ℕ} {v : OPRFROValue}
    (hr : match v with
      | .groupElem w => w.length ≤ elemCap
      | .digest y => (encNat y).length ≤ outB) :
    ((oprfROPort F descDecoder).reply v).length ≤ elemCap + outB + 2 := by
  cases v with
  | groupElem w =>
    have : w.length ≤ elemCap := hr
    enc_len [oprfROPort, WordPort.ofEquiv, WordPort.reply,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk, OPRFROValue.equivSum]
  | digest y =>
    have : (encNat y).length ≤ outB := hr
    enc_len [oprfROPort, WordPort.ofEquiv, WordPort.reply,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk, OPRFROValue.equivSum]

private theorem oprfRealNetPort_reply_length_le (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {descCap elemCap outB : ℕ}
    {r : RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)}
    (hr : OPRFNetReplyBounded F descCap elemCap outB r) :
    ((oprfRealNetPort F descDecoder).reply r).length ≤
      oprfSessionReplyCap descCap elemCap outB := by
  dsimp only [oprfRealNetPort, oprfFullNetPort, oprfROFullPort, oprfRawNetPort, oprfROPort,
    WordPort.sum, WordPort.party, WordPort.ofEquiv, WordPort.ofDecoder, oprfSessionReplyCap]
  rcases r with o | (nr | (ro | ro))
  · have h := oprfPartyPort_reply_length_le F descDecoder hr
    dsimp only [oprfPartyPort, WordPort.party, oprfInputPort, WordPort.ofEquiv,
      WordPort.ofDecoder] at h ⊢
    enc_len [WordPort.reply]
  · cases nr with
    | params d =>
      have : (F.encDesc d).length ≤ descCap := hr
      enc_len [WordPort.reply, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        Equiv.coe_fn_mk, OPRFNetR.equivSum]
    | msg w =>
      cases w with
      | none =>
        enc_len [WordPort.reply, encOption_none, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding, Equiv.coe_fn_mk, OPRFNetR.equivSum]
      | some w =>
        have : w.length ≤ elemCap := hr
        enc_len [WordPort.reply, encOption_some, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding, Equiv.coe_fn_mk, OPRFNetR.equivSum]
    | ack => enc_len [WordPort.reply, encUnit_apply, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Equiv.coe_fn_mk, OPRFNetR.equivSum]
  · cases ro with
    | none => enc_len [WordPort.reply, encOption_none]
    | some v =>
      have hv := oprfROPort_reply_length_le F descDecoder (v := v) (by cases v <;> exact hr)
      dsimp only [oprfROPort, WordPort.ofEquiv, WordPort.reply] at hv
      enc_len [WordPort.reply, encOption_some]
  · have hv := oprfROPort_reply_length_le F descDecoder (v := ro) (by cases ro <;> exact hr)
    dsimp only [oprfROPort, WordPort.ofEquiv, WordPort.reply] at hv
    enc_len [WordPort.reply]

/-- Every reply satisfying `OPRFPartyReplyBounded` / `OPRFNetReplyBounded` encodes within
`oprfSessionReplyCap descCap elemCap outB` bits on `oprfExecWire`. -/
theorem oprfExecWire_reply_length_le (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {descCap elemCap outB : ℕ}
    {q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)}
    {r : OPRFExecSpec F q}
    (hr : match q with
      | .inl _ => OPRFPartyReplyBounded F descCap outB r
      | .inr _ => OPRFNetReplyBounded F descCap elemCap outB r) :
    ((oprfExecWire F descDecoder).reply q r).length ≤
      oprfSessionReplyCap descCap elemCap outB := by
  cases q with
  | inl q =>
    have h := oprfPartyPort_reply_length_le F descDecoder hr
    dsimp only [oprfExecWire, WordInterface.exec, WordInterface.sum, WordInterface.net,
      WordInterface.reply, oprfSessionReplyCap] at h ⊢
    omega
  | inr q => exact oprfRealNetPort_reply_length_le F descDecoder hr

/-! ### 2. `C = ∅` Gap-CDH reduction handler and word-level adversary -/

/-- State of the `C = ∅` Gap-CDH reduction `oprfToGapCDHWord`. -/
structure OPRFGapCDHState : Type where
  /-- Server-authorized tickets. -/
  allowed : ℕ := 0
  /-- Number of blinded requests answered by the simulated honest server. -/
  serverUsed : ℕ := 0
  /-- Pending honest client `(input, r_sim)` with `1 ≤ r_sim < F.order d`. -/
  pending : Option (List Bool × ℕ) := none
  /-- Simulated honest server outgoing response word `b`. -/
  resp : Option (List Bool) := none
  /-- Ready honest-client digest. -/
  ready : Option ℕ := none
  /-- Lazy `H₁(d, ·)` rerandomization cache storing `(x, r_x)` with `H₁(d, x) = r_x • B`. -/
  h1 : List (List Bool × ℕ) := []
  /-- Lazy `H₁(d', ·)` cache for `d' ≠ d`, keyed by `(F.encDesc d', x)`. -/
  h1Other : List ((List Bool × List Bool) × List Bool) := []
  /-- Lazy `H₂(x, u)` cache. -/
  h2 : List ((List Bool × List Bool) × ℕ) := []
  /-- Lazy `foprf` honest-server table `(x ↦ y)` (`tag = none` under `C = ∅`). -/
  table : List (List Bool × ℕ) := []
  /-- Extracted Gap-CDH solution `(k * b) • g` recorded on the first matching `H₂` query. -/
  found : Option (List Bool) := none
  deriving DecidableEq

/-- Look up or lazily sample a nonzero rerandomizing scalar `r ∈ {1, …, F.order d - 1}` for
`H₁(d, x)` via `F.sampleNonzeroExp n d`. -/
@[expose] noncomputable def ensureH1Word (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (x : List Bool) (h1 : List (List Bool × ℕ)) : ProbComp (ℕ × List (List Bool × ℕ)) :=
  match h1.lookup x with
  | some r => pure (r, h1)
  | none => do
    let r ← F.sampleNonzeroExp n d
    return (r, (x, r) :: h1)

/-- Look up or lazily sample an `outBits`-bit digest for honest server table `table`. -/
@[expose] noncomputable def ensureTableWord (outBits : ℕ) (x : List Bool)
    (table : List (List Bool × ℕ)) : ProbComp (ℕ × List (List Bool × ℕ)) :=
  match table.lookup x with
  | some y => pure (y, table)
  | none => do
    let y ← ProbComp.sampleBinaryNat outBits
    return (y, (x, y) :: table)

/-- Party-channel transition of the `C = ∅` Gap-CDH reduction handler. -/
@[expose] noncomputable def oprfGapCDHPartyStep (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (inp : GapCDHInput F.toPrimeOrderGroupFamily) (req : List Bool) (st : OPRFGapCDHState) :
    FunctionOracleComp Unit (List Bool × OPRFGapCDHState) :=
  let d := inp.groupParameters
  let (i, q) := (oprfPartyPort F descDecoder).queryDecoder.decode req
  let rep := (oprfPartyPort F descDecoder).reply
  if i = 0 then
    match OPRFInput.equivSum q with
    | .inl () => pure (rep (some (.params d)), st)
    | .inr (.inl ()) => pure (rep none, { st with allowed := st.allowed + 1 })
    | .inr (.inr (.inr (.inr x))) => do
      let (_, h1') ← ProbOracleComp.sample (ensureH1Word F inp.secParam d x st.h1)
      let (y, tab') ← ProbOracleComp.sample (ensureTableWord (outBits inp.secParam) x st.table)
      return (rep (some (.value y)), { st with h1 := h1', table := tab' })
    | .inr (.inr (.inl _)) | .inr (.inr (.inr (.inl ()))) => pure (rep none, st)
  else
    match OPRFInput.equivSum q with
    | .inl () => pure (rep (some (.params d)), st)
    | .inr (.inr (.inl x)) => match st.pending with
      | none => do
        let (_, h1') ← ProbOracleComp.sample (ensureH1Word F inp.secParam d x st.h1)
        let rSim ← ProbOracleComp.sample (F.sampleNonzeroExp inp.secParam d)
        return (rep none, { st with h1 := h1', pending := some (x, rSim), ready := none })
      | some _ => pure (rep none, st)
    | .inr (.inr (.inr (.inl ()))) => pure (rep (st.ready.map .value), st)
    | .inr (.inr (.inr (.inr _))) | .inr (.inl ()) => pure (rep none, st)

/-- Network-delivery sub-step of `oprfGapCDHNetStep`. -/
@[expose] noncomputable def oprfGapCDHRawNetStep (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (inp : GapCDHInput F.toPrimeOrderGroupFamily) (netQ : OPRFNetQ) (st : OPRFGapCDHState) :
    FunctionOracleComp Unit (List Bool × OPRFGapCDHState) :=
  let d := inp.groupParameters
  let rep := (oprfRealNetPort F descDecoder).reply
  let pend := st.pending.map fun p : List Bool × ℕ => (p.1, p.2)
  match OPRFNetQ.equivSum netQ with
  | .inl () => pure (rep (.inr (.inl (.params d))), st)
  | .inr (.inl ()) =>
    let msg := pend.map fun p => F.smul (d, p.2, F.encode d (F.generator d))
    pure (rep (.inr (.inl (.msg msg))), st)
  | .inr (.inr (.inl ())) => pure (rep (.inr (.inl (.msg st.resp))), st)
  | .inr (.inr (.inr (.inl a))) =>
    let blinded := pend.map fun p => F.smul (d, p.2, F.encode d (F.generator d))
    if decide (st.serverUsed < st.allowed) && st.resp.isNone && (blinded == some a) &&
        F.isElem (d, a) then
      match pend with
      | some (_, rSim) =>
        let resp' := if F.isElem (d, inp.leftPublic) then F.smul (d, rSim, inp.leftPublic) else []
        pure (rep (.inr (.inl .ack)),
          { st with resp := some resp', serverUsed := st.serverUsed + 1 })
      | none => pure (rep (.inr (.inl .ack)), st)
    else pure (rep (.inr (.inl .ack)), st)
  | .inr (.inr (.inr (.inr b))) => match pend with
    | none => pure (rep (.inr (.inl .ack)), st)
    | some (inpX, _) =>
      if (st.resp == some b) && F.isElem (d, b) then do
        let (y, tab') ← ProbOracleComp.sample
          (ensureTableWord (outBits inp.secParam) inpX st.table)
        return (rep (.inr (.inl .ack)),
          { st with pending := none, resp := none, ready := some y, table := tab' })
      else pure (rep (.inr (.inl .ack)), st)

/-- Random-oracle sub-step of `oprfGapCDHNetStep` using `queryDDHWord`. -/
@[expose] noncomputable def oprfGapCDHROStep (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (inp : GapCDHInput F.toPrimeOrderGroupFamily) (roQ : OPRFROQuery F) (st : OPRFGapCDHState) :
    FunctionOracleComp Unit (List Bool × OPRFGapCDHState) :=
  let d := inp.groupParameters
  let rep := (oprfRealNetPort F descDecoder).reply
  match OPRFROQuery.equivSum F roQ with
  | .inl (d', x) =>
    if F.encDesc d' == F.encDesc d then do
      let (r, h1') ← ProbOracleComp.sample (ensureH1Word F inp.secParam d x st.h1)
      let w := if F.isElem (d, inp.rightPublic) then F.smul (d, r, inp.rightPublic) else []
      return (rep (.inr (.inr (.inr (.groupElem w)))), { st with h1 := h1' })
    else
      let key := (F.encDesc d', x)
      match st.h1Other.lookup key with
      | some w => pure (rep (.inr (.inr (.inr (.groupElem w)))), st)
      | none => do
        let t ← ProbOracleComp.sample (F.sampleNonzeroExp inp.secParam d')
        let w := F.smul (d', t, F.encode d' (F.generator d'))
        return (rep (.inr (.inr (.inr (.groupElem w)))),
          { st with h1Other := (key, w) :: st.h1Other })
  | .inr (x, u) => match st.h2.lookup (x, u) with
    | some y => pure (rep (.inr (.inr (.inr (.digest y)))), st)
    | none => do
      let (r, h1') ← ProbOracleComp.sample (ensureH1Word F inp.secParam d x st.h1)
      let cand := if F.isElem (d, inp.leftPublic) then F.smul (d, r, inp.leftPublic) else []
      let hit ←
        if F.isElem (d, inp.leftPublic) && F.isElem (d, u) then queryDDHWord cand u
        else pure false
      let found' :=
        if hit && st.found.isNone && F.isElem (d, u) then
          some (F.smul (d, Cslib.Crypto.Protocols.OPRF.invExpNat F.toPrimeOrderGroupFamily d r, u))
        else st.found
      let y ← ProbOracleComp.sample (ProbComp.sampleBinaryNat (outBits inp.secParam))
      return (rep (.inr (.inr (.inr (.digest y)))),
        { st with h1 := h1', h2 := ((x, u), y) :: st.h2, found := found' })

/-- Network-channel transition of the `C = ∅` Gap-CDH reduction handler against `queryDDHWord`. -/
@[expose] noncomputable def oprfGapCDHNetStep (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (inp : GapCDHInput F.toPrimeOrderGroupFamily) (req : List Bool) (st : OPRFGapCDHState) :
    FunctionOracleComp Unit (List Bool × OPRFGapCDHState) :=
  let rep := (oprfRealNetPort F descDecoder).reply
  match (oprfRealNetPort F descDecoder).queryDecoder.decode req with
  | .inl _ => pure (rep (.inl none), st)
  | .inr (.inl netQ) => oprfGapCDHRawNetStep F descDecoder outBits inp netQ st
  | .inr (.inr (.inl _)) => pure (rep (.inr (.inr (.inl none))), st)
  | .inr (.inr (.inr roQ)) => oprfGapCDHROStep F descDecoder outBits inp roQ st

/-- Stateful word-level handler for `oprfExecWire` implementing `C = ∅` `oprfReal` on a Gap-CDH
challenge input. -/
@[expose] noncomputable def oprfGapCDHHandler (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (inp : GapCDHInput F.toPrimeOrderGroupFamily) :
    (oprfExecWire F descDecoder).Channel × List Bool →
      StateT OPRFGapCDHState (FunctionOracleComp Unit) (List Bool)
  | (.inl (), req), st => oprfGapCDHPartyStep F descDecoder outBits inp req st
  | (.inr (), req), st => oprfGapCDHNetStep F descDecoder outBits inp req st

/-- **Explicit `C = ∅` Gap-CDH reduction (`oprfToGapCDHWord`):** on Gap-CDH challenge
`(κ, d, A, B)` (`A = k • g`, `B = b • g`), samples auxiliary input `z ← draw κ`, runs the lowered
dummy UC environment `Z` against `oprfGapCDHHandler`, and returns the extracted `(k * b) • g` word
whenever the `FlagBad` condition triggers against `queryDDHWord` (falling back to `F.encode d 0`).
-/
@[expose] noncomputable def oprfToGapCDHWord (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits replyCap : ℕ → ℕ)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc)
      (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
      (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)))
    (draw : ℕ → ProbComp (List Bool)) : F.GapCDHAdversary := fun inp =>
    if !(F.isElem (inp.groupParameters, inp.leftPublic) &&
        F.isElem (inp.groupParameters, inp.rightPublic)) ||
        (inp.rightPublic == F.encode inp.groupParameters 0) then
      pure (F.encode inp.groupParameters 0)
    else do
      let z ← ProbOracleComp.sample (draw inp.secParam)
      let res ← (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (oprfGapCDHHandler F descDecoder outBits inp))
        (ProbOracleComp.lowerWith (oprfExecWire F descDecoder)
          (replyCap inp.secParam) (Z inp.secParam z))).run {}
      return res.2.found.getD (F.encode inp.groupParameters 0)

/-! ### 3. Uniform strict oracle-PPT certificate for `oprfToGapCDHWord` -/

section PPT

private noncomputable def encTripleBits : List Bool ↪ List Bool where
  toFun x := encProd encBits encBits (x, x)
  inj' _ _ h := congrArg Prod.fst ((encProd encBits encBits).injective h)

@[local fun_prop] private theorem fp_encTripleBits_of_bits :
    ComputableInPolyTime (fun x : List Bool => x) encBits encTripleBits :=
  (by polytime : ComputableInPolyTime (fun x : List Bool => (x, x)) encBits
    (encProd encBits encBits)).of_enc_eq fun _ => rfl

@[local fun_prop] private theorem fp_bits_of_encTripleBits :
    ComputableInPolyTime (fun x : List Bool => x) encTripleBits encBits :=
  (by polytime : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
    (encProd encBits encBits) encBits).comp
    (.of_eq (f := fun x : List Bool => (x, x)) fun _ => rfl)

private theorem encTripleBits_apply (x : List Bool) :
    encTripleBits x = encProd encBits encBits (x, x) := rfl

@[simp] private theorem length_encTripleBits (x : List Bool) :
    (encTripleBits x).length = 3 * x.length + 1 := by
  enc_len [encTripleBits_apply]

private structure GapCall (F : DecodablePrimeOrderGroupFamily) where
  input : GapCDHInput F.toPrimeOrderGroupFamily
  aux : List Bool
  channel : Unit ⊕ Unit
  payload : List Bool
  state : OPRFGapCDHState

noncomputable section

private enc_structure encOPRFGapCDHState : OPRFGapCDHState where
  allowed : encNat, serverUsed : encNat,
  pending : (encSilentOption (encProd encTripleBits encNat)),
  resp : (encSilentOption encBits), ready : (encSilentOption encNat),
  h1 : (encList (encProd encBits encNat)),
  h1Other : (encList (encProd (encProd encBits encBits) encBits)),
  h2 : (encList (encProd (encProd encBits encBits) encNat)),
  table : (encList (encProd encBits encNat)), found : (encSilentOption encBits)

private enc_structure encGapCall (F : DecodablePrimeOrderGroupFamily) : GapCall F where
  input : (encGapCDHInput F.toPrimeOrderGroupFamily), aux : encBits,
  channel : (encFinite (Unit ⊕ Unit)), payload : encBits,
  state : encOPRFGapCDHState

end

attribute [local fun_prop] encOPRFGapCDHState_allowed_polyTime
  encOPRFGapCDHState_serverUsed_polyTime encOPRFGapCDHState_pending_polyTime
  encOPRFGapCDHState_resp_polyTime encOPRFGapCDHState_ready_polyTime encOPRFGapCDHState_h1_polyTime
  encOPRFGapCDHState_h1Other_polyTime encOPRFGapCDHState_h2_polyTime
  encOPRFGapCDHState_table_polyTime encOPRFGapCDHState_found_polyTime
  encOPRFGapCDHState_mk_polyTime encGapCall_input_polyTime encGapCall_aux_polyTime
  encGapCall_channel_polyTime encGapCall_payload_polyTime encGapCall_state_polyTime
  encGapCall_mk_polyTime

@[local fun_prop] private theorem isPPTOn_ensureH1Word (F : DecodablePrimeOrderGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {d : γ → F.Desc} {x : γ → List Bool}
    {h1 : γ → List (List Bool × ℕ)} (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc) (hx : ComputableInPolyTime x encIn encBits)
    (hh1 : ComputableInPolyTime h1 encIn (encList (encProd encBits encNat))) :
    IsPPTOn encIn (encProd encNat (encList (encProd encBits encNat)))
      (fun a => ensureH1Word F (n a) (d a) (x a) (h1 a)) := by
  have _ := F.isPPTOn_sampleNonzeroExp hn hd
  have _ := ComputableInPolyTime.listLookup_with hh1 hx
  realize_ppt [ensureH1Word]

@[local fun_prop] private theorem isPPTOn_ensureTableWord {γ : Type} {encIn : γ ↪ List Bool}
    {bits : γ → ℕ} {x : γ → List Bool} {table : γ → List (List Bool × ℕ)}
    (hb : ComputableInPolyTime bits encIn encUnary) (hx : ComputableInPolyTime x encIn encBits)
    (ht : ComputableInPolyTime table encIn (encList (encProd encBits encNat))) :
    IsPPTOn encIn (encProd encNat (encList (encProd encBits encNat)))
      (fun a => ensureTableWord (bits a) (x a) (table a)) := by
  have _ := ComputableInPolyTime.sampleBinaryNat hb
  have _ := ComputableInPolyTime.listLookup_with ht hx
  realize_ppt [ensureTableWord]

private theorem isOraclePPTOn_oprfGapCDHPartyStep (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {outBits : ℕ → ℕ}
    (hout : ComputableInPolyTime outBits encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit) (encGapCall F) (encProd encBits encOPRFGapCDHState)
      (fun c => oprfGapCDHPartyStep F descDecoder outBits c.input c.payload c.state) := by
  have _ := (oprfPartyPort F descDecoder).queryDecoder.computableInPolyTime
  have _ := (oprfPartyPort F descDecoder).replyDecoder.computableInPolyTime.encoding_comp
  have : ComputableInPolyTime OPRFInput.equivSum (oprfInputPort F descDecoder).query
      (encSum encUnit (encSum encUnit (encSum encBits (encSum encUnit encBits)))) :=
    .of_eq fun _ => rfl
  have _ := hout.comp (by realize_ppt : ComputableInPolyTime
    (fun c : GapCall F => c.input.secParam) (encGapCall F) encUnary)
  have _ := F.isPPTOn_sampleNonzeroExp (by realize_ppt :
      ComputableInPolyTime (fun c : GapCall F => c.input.secParam) (encGapCall F) encUnary)
    (by realize_ppt :
      ComputableInPolyTime (fun c : GapCall F => c.input.groupParameters) (encGapCall F) F.encDesc)
  have : ComputableInPolyTime OPRFOutput.value encNat (oprfInputPort F descDecoder).reply :=
    (by polytime : ComputableInPolyTime (fun y : ℕ => (Sum.inr y : F.Desc ⊕ ℕ))
      encNat (encSum F.encDesc encNat)).of_enc_eq fun _ => rfl
  have : ComputableInPolyTime (fun d : F.Desc => (OPRFOutput.params d : OPRFOutput F.Desc))
      F.encDesc (oprfInputPort F descDecoder).reply :=
    (by polytime : ComputableInPolyTime (fun d : F.Desc => (Sum.inl d : F.Desc ⊕ ℕ))
      F.encDesc (encSum F.encDesc encNat)).of_enc_eq fun _ => rfl
  have : ComputableInPolyTime (fun c : GapCall F => c.state.allowed + 1)
      (encGapCall F) encNat :=
    ComputableInPolyTime.binary_add' (by realize_ppt) (.const 1)
  have : ComputableInPolyTime (fun x : List Bool => x) encBits encTripleBits :=
    fp_encTripleBits_of_bits
  realize_ppt [oprfGapCDHPartyStep, oprfPartyPort, WordPort.party, oprfInputPort]

private theorem register_rawNetReply (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    ComputableInPolyTime (fun d : F.Desc => (OPRFNetR.params d : OPRFNetR F.Desc))
        F.encDesc (oprfRawNetPort F descDecoder).reply ∧
      ComputableInPolyTime (fun w : Option (List Bool) => (OPRFNetR.msg w : OPRFNetR F.Desc))
        (encSilentOption encBits) (oprfRawNetPort F descDecoder).reply :=
  ⟨(by polytime : ComputableInPolyTime
      (fun d : F.Desc => (Sum.inl d : F.Desc ⊕ Option (List Bool) ⊕ Unit))
      F.encDesc (encSum F.encDesc (encSum (encSilentOption encBits) encUnit))).of_enc_eq
      fun _ => rfl,
    (by polytime : ComputableInPolyTime
      (fun w : Option (List Bool) => (Sum.inr (Sum.inl w) : F.Desc ⊕ Option (List Bool) ⊕ Unit))
      (encSilentOption encBits)
      (encSum F.encDesc (encSum (encSilentOption encBits) encUnit))).of_enc_eq fun _ => rfl⟩

private theorem isOraclePPTOn_oprfGapCDHRawNetStep (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {outBits : ℕ → ℕ}
    (hout : ComputableInPolyTime outBits encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit) (encGapCall F) (encProd encBits encOPRFGapCDHState)
      (fun c => match (oprfRealNetPort F descDecoder).queryDecoder.decode c.payload with
        | .inr (.inl netQ) => oprfGapCDHRawNetStep F descDecoder outBits c.input netQ c.state
        | _ => pure ((oprfRealNetPort F descDecoder).reply (.inl none), c.state)) := by
  have _ := (oprfRealNetPort F descDecoder).queryDecoder.computableInPolyTime
  have _ := (oprfRealNetPort F descDecoder).replyDecoder.computableInPolyTime.encoding_comp
  have _ := F.computableInPolyTime_isElem
  have _ := F.computableInPolyTime_smul
  have _ := F.computableInPolyTime_generator
  have : ComputableInPolyTime OPRFNetQ.equivSum (oprfRawNetPort F descDecoder).query
      (encSum encUnit (encSum encUnit (encSum encUnit (encSum encBits encBits)))) :=
    .of_eq fun _ => rfl
  have _ := hout.comp (by realize_ppt : ComputableInPolyTime
    (fun c : GapCall F => c.input.secParam) (encGapCall F) encUnary)
  have _ : ComputableInPolyTime (fun p : List Bool × ℕ => (p.1, p.2))
      (encProd encTripleBits encNat) (encProd encBits encNat) := by realize_ppt
  have _ := (register_rawNetReply F descDecoder).1
  have _ := (register_rawNetReply F descDecoder).2
  have _ : ComputableInPolyTime (fun c : GapCall F => c.state.serverUsed + 1)
      (encGapCall F) encNat :=
    ComputableInPolyTime.binary_add' (by realize_ppt) (.const 1)
  have _ : ComputableInPolyTime (fun c : GapCall F =>
      decide (c.state.serverUsed < c.state.allowed)) (encGapCall F) encBool :=
    ComputableInPolyTime.binary_lt' (by realize_ppt) (by realize_ppt)
  realize_ppt [oprfGapCDHRawNetStep, oprfRealNetPort, oprfFullNetPort, oprfROFullPort,
    oprfRawNetPort, oprfROPort, WordPort.sum]

private theorem isOraclePPTOn_oprfGapCDHROStep (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {outBits : ℕ → ℕ}
    (hout : ComputableInPolyTime outBits encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit) (encGapCall F) (encProd encBits encOPRFGapCDHState)
      (fun c => match (oprfRealNetPort F descDecoder).queryDecoder.decode c.payload with
        | .inr (.inr (.inr roQ)) => oprfGapCDHROStep F descDecoder outBits c.input roQ c.state
        | _ => pure ((oprfRealNetPort F descDecoder).reply (.inl none), c.state)) := by
  have _ := (oprfRealNetPort F descDecoder).queryDecoder.computableInPolyTime
  have _ := (oprfRealNetPort F descDecoder).replyDecoder.computableInPolyTime.encoding_comp
  have _ : ComputableInPolyTime (fun d : F.Desc => F.encDesc d) F.encDesc encBits :=
    (by polytime : ComputableInPolyTime (fun d : F.Desc => d) F.encDesc F.encDesc).encoding_comp
  have _ := F.computableInPolyTime_isElem
  have _ := F.computableInPolyTime_smul
  have _ := F.computableInPolyTime_generator
  have : ComputableInPolyTime (OPRFROQuery.equivSum F) (oprfROPort F descDecoder).query
      (encSum (encProd F.encDesc encBits) (encProd encBits encBits)) := .of_eq fun _ => rfl
  have _ := ComputableInPolyTime.sampleBinaryNat (hout.comp
    (by realize_ppt : ComputableInPolyTime (fun c : GapCall F => c.input.secParam)
      (encGapCall F) encUnary))
  have _ := F.isPPTOn_sampleNonzeroExp (n := fun c : GapCall F => c.input.secParam)
    (d := fun c : GapCall F =>
      match (oprfRealNetPort F descDecoder).queryDecoder.decode c.payload with
      | .inr (.inr (.inr roQ)) => match OPRFROQuery.equivSum F roQ with
        | .inl (d', _) => d'
        | .inr _ => c.input.groupParameters
      | _ => c.input.groupParameters) (by realize_ppt) (by realize_ppt)
  have _ : ComputableInPolyTime (fun w : List Bool => OPRFROValue.groupElem w)
      encBits (oprfROPort F descDecoder).reply :=
    (by polytime : ComputableInPolyTime (fun w : List Bool => (Sum.inl w : List Bool ⊕ ℕ))
      encBits (encSum encBits encNat)).of_enc_eq fun _ => rfl
  have _ : ComputableInPolyTime OPRFROValue.digest encNat (oprfROPort F descDecoder).reply :=
    (by polytime : ComputableInPolyTime (fun y : ℕ => (Sum.inr y : List Bool ⊕ ℕ))
      encNat (encSum encBits encNat)).of_enc_eq fun _ => rfl
  realize_ppt [oprfGapCDHROStep, oprfRealNetPort, oprfFullNetPort, oprfROFullPort, oprfRawNetPort,
    oprfROPort, WordPort.sum]

private theorem isOraclePPTOn_oprfGapCDHNetStep (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {outBits : ℕ → ℕ}
    (hout : ComputableInPolyTime outBits encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit) (encGapCall F) (encProd encBits encOPRFGapCDHState)
      (fun c => oprfGapCDHNetStep F descDecoder outBits c.input c.payload c.state) := by
  have _ := (oprfRealNetPort F descDecoder).queryDecoder.computableInPolyTime
  let tag : GapCall F → Unit ⊕ Unit ⊕ Unit ⊕ Unit := fun c =>
    match (oprfRealNetPort F descDecoder).queryDecoder.decode c.payload with
    | .inl _ => .inl ()
    | .inr (.inl _) => .inr (.inl ())
    | .inr (.inr (.inl _)) => .inr (.inr (.inl ()))
    | .inr (.inr (.inr _)) => .inr (.inr (.inr ()))
  let branch : Unit ⊕ Unit ⊕ Unit ⊕ Unit → GapCall F →
      FunctionOracleComp Unit (List Bool × OPRFGapCDHState)
    | .inl (), c => pure ((oprfRealNetPort F descDecoder).reply (.inl none), c.state)
    | .inr (.inl ()), c => match (oprfRealNetPort F descDecoder).queryDecoder.decode c.payload with
      | .inr (.inl netQ) => oprfGapCDHRawNetStep F descDecoder outBits c.input netQ c.state
      | _ => pure ((oprfRealNetPort F descDecoder).reply (.inl none), c.state)
    | .inr (.inr (.inl ())), c =>
      pure ((oprfRealNetPort F descDecoder).reply (.inr (.inr (.inl none))), c.state)
    | .inr (.inr (.inr ())), c =>
      match (oprfRealNetPort F descDecoder).queryDecoder.decode c.payload with
      | .inr (.inr (.inr roQ)) => oprfGapCDHROStep F descDecoder outBits c.input roQ c.state
      | _ => pure ((oprfRealNetPort F descDecoder).reply (.inl none), c.state)
  have hCases : IsOraclePPTOn (Operation := Unit) (encGapCall F)
      (encProd encBits encOPRFGapCDHState) (fun c => branch (tag c) c) := by
    refine IsOraclePPTOn.finite_cases (tagEncoding := encFinite (Unit ⊕ Unit ⊕ Unit ⊕ Unit))
      (tag := tag) (branch := branch) (by realize_ppt [tag]) fun i => ?_
    rcases i with ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩
    · dsimp only [branch]; realize_ppt
    · exact isOraclePPTOn_oprfGapCDHRawNetStep F descDecoder hout
    · dsimp only [branch]; realize_ppt
    · exact isOraclePPTOn_oprfGapCDHROStep F descDecoder hout
  refine hCases.congr fun c _ _ _ => ?_
  dsimp only [tag, branch, oprfGapCDHNetStep]
  cases hdec : (oprfRealNetPort F descDecoder).queryDecoder.decode c.payload with
  | inl _ => rfl
  | inr r => rcases r with _ | _ | _ <;> simp only [hdec]

private theorem mem_support_sample_eval {Query : Type} {spec : Query → Type} {α : Type}
    {m : ProbComp α} {a : α}
    (h : a ∈ OracleComp.support (ProbOracleComp.sample (spec := spec) m)) :
    a ∈ (ProbComp.eval m).support := by
  induction m using OracleComp.induction with
  | pure b =>
    simp only [ProbOracleComp.sample_pure, OracleComp.supportWith_pure, Set.mem_singleton_iff] at h
    subst h; simp
  | query_bind n cont ih =>
    rw [ProbOracleComp.sample_freeMBind, show ProbOracleComp.sample (OracleComp.query n) =
      OracleComp.query (Sum.inl n) from OracleComp.substitute_query _ _] at h
    supp_cases h with ⟨x, hx⟩
    rw [ProbComp.eval_freeMBind, PMF.mem_support_bind_iff]
    refine ⟨x, ?_, ih x hx⟩
    rw [show (OracleComp.query n : ProbComp (Fin (n + 1))) = ProbComp.unifFin n from rfl,
      ProbComp.eval_unifFin]
    simp

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List (α × β)) {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by cases h
  | (a, b) :: rest, k, v, h => by
    dsimp only [List.lookup] at h
    split at h
    · rename_i heq; cases h; simp only [beq_iff_eq] at heq; subst heq; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some rest h)

private theorem length_encOPRFParty_inps (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (req : List Bool) (i : Fin 2) (q : OPRFInput)
    (h : (oprfPartyPort F descDecoder).queryDecoder.decode req = (i, q)) :
    match q with
    | .eval x => x.length ≤ req.length
    | .serverEval x => x.length ≤ req.length
    | _ => True := by
  have h2 := congrArg Prod.snd h
  dsimp only [oprfPartyPort, WordPort.party, oprfInputPort, WordPort.ofEquiv, WordPort.ofDecoder,
    Decoder.pair, Decoder.mapEquiv, Decoder.map, Decoder.sum, Decoder.bits] at h2
  rw [Equiv.symm_apply_eq] at h2
  simp only [OPRFInput.equivSum, Equiv.coe_fn_mk] at h2
  set v := dropDelimited req
  have hv : v.length ≤ req.length := length_dropDelimited_le req
  cases q with
  | params | allow | poll => trivial
  | eval x =>
    rcases Bool.dichotomy (v.headD false) with h1 | h1 <;>
      rcases Bool.dichotomy (v.tail.headD false) with h2b | h2b <;>
      rcases Bool.dichotomy (v.tail.tail.headD false) with h3 | h3 <;>
      simp only [h1, h2b, h3, Bool.false_eq_true, ↓reduceIte] at h2
    all_goals cases h2
    simp only [id_eq, List.length_tail]; omega
  | serverEval x =>
    rcases Bool.dichotomy (v.headD false) with h1 | h1 <;>
      rcases Bool.dichotomy (v.tail.headD false) with h2b | h2b <;>
      rcases Bool.dichotomy (v.tail.tail.headD false) with h3 | h3 <;>
      simp only [h1, h2b, h3, Bool.false_eq_true, ↓reduceIte] at h2
    all_goals try cases h2
    by_cases h4 : v.tail.tail.tail.headD false = true <;>
      simp only [h4, Bool.false_eq_true, ↓reduceIte] at h2
    · cases h2; simp only [id_eq, List.length_tail]; omega
    · cases h2

private theorem length_encOPRFRealNet_ro_bits (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (req : List Bool) (rq : OPRFROQuery F)
    (h : (oprfRealNetPort F descDecoder).queryDecoder.decode req = .inr (.inr (.inr rq))) :
    match rq with
    | .hashGroup _ x => x.length ≤ req.length
    | .hashOut x u => x.length + u.length ≤ req.length := by
  dsimp only [oprfRealNetPort, oprfFullNetPort, oprfROFullPort, oprfROPort, WordPort.sum,
    WordPort.ofEquiv, WordPort.ofDecoder, Decoder.sum, Decoder.mapEquiv, Decoder.map,
    Decoder.pair, Decoder.bits] at h
  by_cases h1 : req.headD false = true <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
  · by_cases h2 : req.tail.headD false = true <;>
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
    · by_cases h3 : req.tail.tail.headD false = true <;>
        simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
      · simp only [Sum.inr.injEq] at h
        rw [Equiv.symm_apply_eq] at h
        simp only [OPRFROQuery.equivSum, Equiv.coe_fn_mk] at h
        have hd := length_undelimit_add_dropDelimited_le req.tail.tail.tail.tail
        simp only [List.length_tail] at hd
        by_cases h4 : req.tail.tail.tail.headD false = true <;>
          simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
        · cases rq with
          | hashGroup _ _ => cases h
          | hashOut x u =>
            simp only [Sum.inr.injEq, Prod.mk.injEq, id_eq] at h
            rcases h with ⟨rfl, rfl⟩
            omega
        · cases rq with
          | hashGroup _ x =>
            simp only [Sum.inl.injEq, Prod.mk.injEq, id_eq] at h
            rcases h with ⟨_, rfl⟩
            omega
          | hashOut _ _ => cases h
      · cases h
    · cases h
  · cases h

private theorem length_encOPRFGapCDHState_allowed_succ (allowed : ℕ) :
    (encNat (allowed + 1)).length ≤ (encNat allowed).length + 1 := by
  by_cases ha : allowed = 0
  · subst ha; decide
  · have hlt : allowed + 1 < 2 ^ ((encNat allowed).length + 1) := by
      have hself : allowed < 2 ^ (encNat allowed).length := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self allowed
      rw [pow_succ]; omega
    exact (length_encNat_le_of_lt_two_pow hlt).trans (le_refl _)

private noncomputable def gapStepDesc (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (dFallback : F.Desc) (req : List Bool) : F.Desc :=
  match (oprfRealNetPort F descDecoder).queryDecoder.decode req with
  | .inr (.inr (.inr (.hashGroup d' _))) => d'
  | _ => dFallback

private noncomputable def gapGrowth (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (c : GapCDHInput F.toPrimeOrderGroupFamily × List Bool) (req : List Bool) : ℕ :=
  let d := c.1.groupParameters
  let dStep := gapStepDesc F descDecoder d req
  24 * req.length + 8 * (encNat (F.order d)).length + 8 * outBits c.1.secParam +
    4 * F.elemLenBound d + 4 * F.elemLenBound dStep + 16 * (F.encDesc dStep).length + 48

private def GapInv (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (c : GapCDHInput F.toPrimeOrderGroupFamily × List Bool) (st : OPRFGapCDHState) : Prop :=
  ∀ p ∈ st.table, (encNat p.2).length ≤ outBits c.1.secParam

private theorem ensureH1Word_h1_growth {Query : Type} {spec : Query → Type}
    (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (x : List Bool) (h1 : List (List Bool × ℕ)) {r : ℕ} {h1' : List (List Bool × ℕ)}
    (hr : (r, h1') ∈ OracleComp.support
      (ProbOracleComp.sample (spec := spec) (ensureH1Word F n d x h1))) :
    (encList (encProd encBits encNat) h1').length ≤
      (encList (encProd encBits encNat) h1).length +
        4 * x.length + 2 * (encNat (F.order d)).length + 6 := by
  have hev := mem_support_sample_eval hr
  dsimp only [ensureH1Word] at hev
  cases hlu : h1.lookup x with
  | some val =>
    simp only [hlu] at hev
    supp_cases hev
    omega
  | none =>
    simp only [hlu] at hev
    supp_cases hev with ⟨r₀, hr₀, -, rfl⟩
    have hlt : r₀ < F.order d := (F.mem_support_sampleNonzeroExp n d hr₀).2
    have hlen : (encNat r₀).length ≤ (encNat (F.order d)).length := length_encNat_mono hlt.le
    enc_len

private theorem ensureTableWord_inv_growth {Query : Type} {spec : Query → Type}
    {outB : ℕ} {x : List Bool}
    {tab : List (List Bool × ℕ)} (htab : ∀ p ∈ tab, (encNat p.2).length ≤ outB)
    {y : ℕ} {tab' : List (List Bool × ℕ)}
    (hy : (y, tab') ∈ OracleComp.support
      (ProbOracleComp.sample (spec := spec) (ensureTableWord outB x tab))) :
    (encNat y).length ≤ outB ∧
      (∀ p ∈ tab', (encNat p.2).length ≤ outB) ∧
      (encList (encProd encBits encNat) tab').length ≤
        (encList (encProd encBits encNat) tab).length + 4 * x.length + 2 * outB + 6 := by
  have hev := mem_support_sample_eval hy
  dsimp only [ensureTableWord] at hev
  cases hlu : tab.lookup x with
  | some val =>
    simp only [hlu] at hev
    supp_cases hev
    exact ⟨htab (x, y) (mem_of_lookup_eq_some tab' hlu), htab, by omega⟩
  | none =>
    simp only [hlu] at hev
    supp_cases hev with ⟨y₀, hy₀, rfl, rfl⟩
    have hlen : (encNat y).length ≤ outB :=
      length_encNat_le_of_lt_two_pow ((ProbComp.mem_support_sampleBinaryNat_iff outB y).mp hy₀)
    refine ⟨hlen, fun p hp => ?_, ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp'
      · exact hlen
      · exact htab p hp'
    · enc_len

private theorem length_smul_word_of_isElem (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (s : ℕ) (w : List Bool) (hw : F.isElem (d, w) = true) :
    (F.smul (d, s, w)).length ≤ F.elemLenBound d := by
  cases hdec : F.decode d w with
  | none => simp [DecodablePrimeOrderGroupFamily.isElem, hdec] at hw
  | some g =>
    obtain rfl := F.encode_eq_of_decode_eq_some hdec
    exact F.length_smul_encode_le_elemLenBound d s g

private theorem gapInv_pure_preserve {Query : Type} {spec : Query → Type}
    (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    {c : GapCDHInput F.toPrimeOrderGroupFamily × List Bool} {w : List Bool}
    {st : OPRFGapCDHState} (hst : GapInv F outBits c st) {a : List Bool}
    {res : List Bool × OPRFGapCDHState}
    (hres : res ∈ OracleComp.support (pure (a, st) : ProbOracleComp spec _)) :
    GapInv F outBits c res.2 ∧ (encOPRFGapCDHState res.2).length ≤
      (encOPRFGapCDHState st).length + gapGrowth F descDecoder outBits c w := by
  supp_cases hres
  exact ⟨hst, Nat.le_add_right _ _⟩

private theorem oprfGapCDHPartyStep_preserve (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (c : GapCDHInput F.toPrimeOrderGroupFamily × List Bool) (w : List Bool) (st : OPRFGapCDHState)
    (hst : GapInv F outBits c st) (res : List Bool × OPRFGapCDHState)
    (hres : res ∈ OracleComp.support (oprfGapCDHPartyStep F descDecoder outBits c.1 w st)) :
    GapInv F outBits c res.2 ∧ (encOPRFGapCDHState res.2).length ≤
      (encOPRFGapCDHState st).length + gapGrowth F descDecoder outBits c w := by
  rcases res with ⟨resW, resSt⟩
  dsimp only [oprfGapCDHPartyStep] at hres
  rcases hdec : (oprfPartyPort F descDecoder).queryDecoder.decode w with ⟨i, q⟩
  have hlenq := length_encOPRFParty_inps F descDecoder w i q hdec
  simp only [hdec] at hres
  by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] at hres
  · cases q with
    | params | eval _ | poll =>
      simp only [OPRFInput.equivSum, Equiv.coe_fn_mk] at hres
      exact gapInv_pure_preserve F descDecoder outBits hst hres
    | allow =>
      simp only [OPRFInput.equivSum, Equiv.coe_fn_mk] at hres
      supp_cases hres
      have ha := length_encOPRFGapCDHState_allowed_succ st.allowed
      refine ⟨hst, ?_⟩
      dsimp only
      enc_len [encOPRFGapCDHState_apply, gapGrowth]
    | serverEval x =>
      have hx : x.length ≤ w.length := hlenq
      simp only [OPRFInput.equivSum, Equiv.coe_fn_mk] at hres
      supp_cases hres with ⟨⟨r, h1'⟩, hr1, ⟨y, tab'⟩, hyt, rfl, rfl⟩
      have hh1 := ensureH1Word_h1_growth F c.1.secParam c.1.groupParameters x st.h1 hr1
      obtain ⟨_, hinv', htab⟩ := ensureTableWord_inv_growth hst hyt
      refine ⟨hinv', ?_⟩
      dsimp only
      enc_len [encOPRFGapCDHState_apply, gapGrowth]
  · cases q with
    | params | poll | serverEval _ | allow =>
      simp only [OPRFInput.equivSum, Equiv.coe_fn_mk] at hres
      exact gapInv_pure_preserve F descDecoder outBits hst hres
    | eval x =>
      have hx : x.length ≤ w.length := hlenq
      simp only [OPRFInput.equivSum, Equiv.coe_fn_mk] at hres
      cases hp : st.pending with
      | some p =>
        simp only [hp] at hres
        exact gapInv_pure_preserve F descDecoder outBits hst hres
      | none =>
        simp only [hp] at hres
        supp_cases hres with ⟨⟨r, h1'⟩, hr1, rSim, hrSim, rfl, rfl⟩
        have hh1 := ensureH1Word_h1_growth F c.1.secParam c.1.groupParameters x st.h1 hr1
        have hlt : rSim < F.order c.1.groupParameters :=
          (F.mem_support_sampleNonzeroExp c.1.secParam c.1.groupParameters
            (mem_support_sample_eval hrSim)).2
        have hrl : (encNat rSim).length ≤ (encNat (F.order c.1.groupParameters)).length :=
          length_encNat_mono hlt.le
        refine ⟨hst, ?_⟩
        dsimp only
        enc_len [encOPRFGapCDHState_apply, encTripleBits_apply, hp, gapGrowth]

private theorem oprfGapCDHRO_hashGroup_preserve (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (c : GapCDHInput F.toPrimeOrderGroupFamily × List Bool) (w : List Bool) (st : OPRFGapCDHState)
    (hst : GapInv F outBits c st) (d' : F.Desc) (x : List Bool)
    (hdec : (oprfRealNetPort F descDecoder).queryDecoder.decode w =
      .inr (.inr (.inr (.hashGroup d' x))))
    (res : List Bool × OPRFGapCDHState)
    (hres : res ∈ OracleComp.support
      (oprfGapCDHROStep F descDecoder outBits c.1 (.hashGroup d' x) st)) :
    GapInv F outBits c res.2 ∧ (encOPRFGapCDHState res.2).length ≤
      (encOPRFGapCDHState st).length + gapGrowth F descDecoder outBits c w := by
  rcases res with ⟨resW, resSt⟩
  have hx : x.length ≤ w.length :=
    length_encOPRFRealNet_ro_bits F descDecoder w (.hashGroup d' x) hdec
  dsimp only [oprfGapCDHROStep, OPRFROQuery.equivSum, Equiv.coe_fn_mk] at hres
  by_cases hdeq : F.encDesc d' = F.encDesc c.1.groupParameters
  · simp only [hdeq, beq_self_eq_true, ↓reduceIte] at hres
    supp_cases hres with ⟨⟨r, h1'⟩, hr1, rfl, rfl⟩
    have hh1 := ensureH1Word_h1_growth F c.1.secParam c.1.groupParameters x st.h1 hr1
    refine ⟨hst, ?_⟩
    dsimp only
    enc_len [encOPRFGapCDHState_apply, gapGrowth]
  · simp only [beq_iff_eq, hdeq, ↓reduceIte] at hres
    cases hlu : st.h1Other.lookup (F.encDesc d', x) with
    | some _ =>
      simp only [hlu] at hres
      exact gapInv_pure_preserve F descDecoder outBits hst hres
    | none =>
      simp only [hlu] at hres
      supp_cases hres with ⟨t, -, rfl, rfl⟩
      have hw : (F.smul (d', t, F.encode d' (F.generator d'))).length ≤ F.elemLenBound d' :=
        F.length_smul_encode_le_elemLenBound d' t _
      have hstep : gapStepDesc F descDecoder c.1.groupParameters w = d' := by
        simp only [gapStepDesc, hdec]
      refine ⟨hst, ?_⟩
      dsimp only
      enc_len [encOPRFGapCDHState_apply, gapGrowth, hstep]

private theorem hashOut_found_growth (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (r : ℕ) (u : List Bool) (hit : Bool) (found : Option (List Bool)) :
    (encSilentOption encBits (if hit && found.isNone && F.isElem (d, u) then
      some (F.smul (d, Cslib.Crypto.Protocols.OPRF.invExpNat F.toPrimeOrderGroupFamily d r, u))
      else found)).length ≤ (encSilentOption encBits found).length + F.elemLenBound d + 1 := by
  split_ifs with hfnd
  · have hu : F.isElem (d, u) = true := by simp_all
    have hs := length_smul_word_of_isElem F d
      (Cslib.Crypto.Protocols.OPRF.invExpNat F.toPrimeOrderGroupFamily d r) u hu
    cases hfd : found <;> enc_len [hfd]
  · omega

private theorem oprfGapCDHRO_hashOut_preserve (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (c : GapCDHInput F.toPrimeOrderGroupFamily × List Bool) (w : List Bool) (st : OPRFGapCDHState)
    (hst : GapInv F outBits c st) (x u : List Bool)
    (hdec : (oprfRealNetPort F descDecoder).queryDecoder.decode w =
      .inr (.inr (.inr (.hashOut x u))))
    (res : List Bool × OPRFGapCDHState)
    (hres : res ∈ OracleComp.support
      (oprfGapCDHROStep F descDecoder outBits c.1 (.hashOut x u) st)) :
    GapInv F outBits c res.2 ∧ (encOPRFGapCDHState res.2).length ≤
      (encOPRFGapCDHState st).length + gapGrowth F descDecoder outBits c w := by
  rcases res with ⟨resW, resSt⟩
  have hxu : x.length + u.length ≤ w.length :=
    length_encOPRFRealNet_ro_bits F descDecoder w (.hashOut x u) hdec
  dsimp only [oprfGapCDHROStep, OPRFROQuery.equivSum, Equiv.coe_fn_mk] at hres
  cases hlu : st.h2.lookup (x, u) with
  | some _ =>
    simp only [hlu] at hres
    exact gapInv_pure_preserve F descDecoder outBits hst hres
  | none =>
    simp only [hlu] at hres
    by_cases hvalid :
      (F.isElem (c.1.groupParameters, c.1.leftPublic) && F.isElem (c.1.groupParameters, u)) = true
    · simp only [hvalid, ↓reduceIte] at hres
      supp_cases hres with ⟨⟨r, h1'⟩, hr1, hit, -, y, hy, rfl, rfl⟩
      have hh1 := ensureH1Word_h1_growth F c.1.secParam c.1.groupParameters x st.h1 hr1
      have hyl : (encNat y).length ≤ outBits c.1.secParam := length_encNat_le_of_lt_two_pow
        ((ProbComp.mem_support_sampleBinaryNat_iff (outBits c.1.secParam) y).mp
          (mem_support_sample_eval hy))
      have hf := hashOut_found_growth F c.1.groupParameters r u hit st.found
      refine ⟨hst, ?_⟩
      dsimp only
      enc_len [encOPRFGapCDHState_apply, gapGrowth]
    · simp only [Bool.not_eq_true] at hvalid
      simp only [hvalid, Bool.false_eq_true, ↓reduceIte] at hres
      supp_cases hres with ⟨⟨r, h1'⟩, hr1, y, hy, rfl, rfl⟩
      have hh1 := ensureH1Word_h1_growth F c.1.secParam c.1.groupParameters x st.h1 hr1
      have hyl : (encNat y).length ≤ outBits c.1.secParam := length_encNat_le_of_lt_two_pow
        ((ProbComp.mem_support_sampleBinaryNat_iff (outBits c.1.secParam) y).mp
          (mem_support_sample_eval hy))
      refine ⟨hst, ?_⟩
      dsimp only
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      enc_len [encOPRFGapCDHState_apply, gapGrowth]

private theorem oprfGapCDHRawNetStep_preserve (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (c : GapCDHInput F.toPrimeOrderGroupFamily × List Bool) (w : List Bool) (st : OPRFGapCDHState)
    (hst : GapInv F outBits c st) (nq : OPRFNetQ)
    (res : List Bool × OPRFGapCDHState)
    (hres : res ∈ OracleComp.support
      (oprfGapCDHRawNetStep F descDecoder outBits c.1 nq st)) :
    GapInv F outBits c res.2 ∧ (encOPRFGapCDHState res.2).length ≤
      (encOPRFGapCDHState st).length + gapGrowth F descDecoder outBits c w := by
  have hpend : (st.pending.map fun p : List Bool × ℕ => (p.1, p.2)) = st.pending := by
    cases st.pending <;> rfl
  rcases res with ⟨resW, resSt⟩
  dsimp only [oprfGapCDHRawNetStep] at hres
  rw [hpend] at hres
  cases nq with
  | readParams | readBlinded | readResponse =>
    simp only [OPRFNetQ.equivSum, Equiv.coe_fn_mk] at hres
    exact gapInv_pure_preserve F descDecoder outBits hst hres
  | deliverToServer a =>
    simp only [OPRFNetQ.equivSum, Equiv.coe_fn_mk] at hres
    by_cases hc : (decide (st.serverUsed < st.allowed) && st.resp.isNone &&
        ((st.pending.map fun p => F.smul (c.1.groupParameters, p.2,
          F.encode c.1.groupParameters (F.generator c.1.groupParameters))) == some a) &&
        F.isElem (c.1.groupParameters, a)) = true
    · simp only [hc, ↓reduceIte] at hres
      cases hp : st.pending with
      | none =>
        simp only [hp] at hres
        exact gapInv_pure_preserve F descDecoder outBits hst hres
      | some p =>
        simp only [hp] at hres
        supp_cases hres
        have hrp : st.resp = none := by
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
          exact hc.1.1.2
        have ha := length_encOPRFGapCDHState_allowed_succ st.serverUsed
        have hresp : (if F.isElem (c.1.groupParameters, c.1.leftPublic) then
            F.smul (c.1.groupParameters, p.2, c.1.leftPublic) else []).length ≤
            F.elemLenBound c.1.groupParameters := by
          split_ifs with he
          · exact length_smul_word_of_isElem F c.1.groupParameters p.2 c.1.leftPublic he
          · simp
        refine ⟨hst, ?_⟩
        dsimp only
        enc_len [encOPRFGapCDHState_apply, hrp, hp, gapGrowth]
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at hres
      exact gapInv_pure_preserve F descDecoder outBits hst hres
  | deliverToClient b =>
    simp only [OPRFNetQ.equivSum, Equiv.coe_fn_mk] at hres
    cases hp : st.pending with
    | none =>
      simp only [hp] at hres
      exact gapInv_pure_preserve F descDecoder outBits hst hres
    | some p =>
      simp only [hp] at hres
      by_cases hc : ((st.resp == some b) && F.isElem (c.1.groupParameters, b)) = true
      · simp only [hc, ↓reduceIte] at hres
        supp_cases hres with ⟨⟨y, tab'⟩, hyt, rfl, rfl⟩
        obtain ⟨hyb, hinv', htab⟩ := ensureTableWord_inv_growth hst hyt
        refine ⟨hinv', ?_⟩
        dsimp only
        cases hrs : st.resp <;> cases hrd : st.ready <;>
          enc_len [encOPRFGapCDHState_apply, encTripleBits_apply, hp, hrs, hrd, gapGrowth]
      · simp only [Bool.not_eq_true] at hc
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at hres
        exact gapInv_pure_preserve F descDecoder outBits hst hres

private theorem oprfGapCDHNetStep_preserve (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (c : GapCDHInput F.toPrimeOrderGroupFamily × List Bool) (w : List Bool) (st : OPRFGapCDHState)
    (hst : GapInv F outBits c st) (res : List Bool × OPRFGapCDHState)
    (hres : res ∈ OracleComp.support (oprfGapCDHNetStep F descDecoder outBits c.1 w st)) :
    GapInv F outBits c res.2 ∧ (encOPRFGapCDHState res.2).length ≤
      (encOPRFGapCDHState st).length + gapGrowth F descDecoder outBits c w := by
  rcases res with ⟨resW, resSt⟩
  dsimp only [oprfGapCDHNetStep] at hres
  cases hdec : (oprfRealNetPort F descDecoder).queryDecoder.decode w with
  | inl _ =>
    simp only [hdec] at hres
    exact gapInv_pure_preserve F descDecoder outBits hst hres
  | inr r =>
    simp only [hdec] at hres
    rcases r with nq | ⟨_, _⟩ | rq
    · exact oprfGapCDHRawNetStep_preserve F descDecoder outBits c w st hst nq (resW, resSt) hres
    · exact gapInv_pure_preserve F descDecoder outBits hst hres
    · cases rq with
      | hashGroup d' x =>
        exact oprfGapCDHRO_hashGroup_preserve F descDecoder outBits c w st hst d' x hdec
          (resW, resSt) hres
      | hashOut x u =>
        exact oprfGapCDHRO_hashOut_preserve F descDecoder outBits c w st hst x u hdec
          (resW, resSt) hres

private theorem oprfGapCDHHandler_preserve (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (c : GapCDHInput F.toPrimeOrderGroupFamily × List Bool)
    (req : (oprfExecWire F descDecoder).Channel × List Bool) (st : OPRFGapCDHState)
    (hst : GapInv F outBits c st) (res : List Bool × OPRFGapCDHState)
    (hres : res ∈ OracleComp.support (oprfGapCDHHandler F descDecoder outBits c.1 req st)) :
    GapInv F outBits c res.2 ∧ (encOPRFGapCDHState res.2).length ≤
      (encOPRFGapCDHState st).length + gapGrowth F descDecoder outBits c req.2 := by
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
  · exact oprfGapCDHPartyStep_preserve F descDecoder outBits c w st hst res hres
  · exact oprfGapCDHNetStep_preserve F descDecoder outBits c w st hst res hres

private theorem computableInPolyTime_gapStepDesc (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    ComputableInPolyTime
      (fun x : (GapCDHInput F.toPrimeOrderGroupFamily × List Bool) × List Bool =>
        gapStepDesc F descDecoder x.1.1.groupParameters x.2)
      (encProd (encProd (encGapCDHInput F.toPrimeOrderGroupFamily) encBits) encBits)
        F.encDesc := by
  have _ := (oprfRealNetPort F descDecoder).queryDecoder.computableInPolyTime
  have : ComputableInPolyTime (OPRFROQuery.equivSum F) (oprfROPort F descDecoder).query
      (encSum (encProd F.encDesc encBits) (encProd encBits encBits)) := .of_eq fun _ => rfl
  have hrew : ComputableInPolyTime
      (fun x : (GapCDHInput F.toPrimeOrderGroupFamily × List Bool) × List Bool =>
        match (oprfRealNetPort F descDecoder).queryDecoder.decode x.2 with
        | .inr (.inr (.inr roQ)) => match OPRFROQuery.equivSum F roQ with
          | .inl (d', _) => d'
          | .inr _ => x.1.1.groupParameters
        | _ => x.1.1.groupParameters)
      (encProd (encProd (encGapCDHInput F.toPrimeOrderGroupFamily) encBits) encBits)
      F.encDesc := by
    realize_ppt
  exact hrew.of_enc_eq fun x => congrArg F.encDesc (by
    dsimp only [gapStepDesc]
    cases (oprfRealNetPort F descDecoder).queryDecoder.decode x.2 with
    | inl _ => rfl
    | inr r => rcases r with _ | _ | rq <;> [rfl; rfl; cases rq <;> rfl])

private theorem polyBounded_gapGrowth (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {outBits : ℕ → ℕ}
    (hout : ComputableInPolyTime outBits encUnary encUnary) :
    PolyBounded
      (fun x : (GapCDHInput F.toPrimeOrderGroupFamily × List Bool) × List Bool =>
        (encProd (encProd (encGapCDHInput F.toPrimeOrderGroupFamily) encBits) encBits x).length)
      (fun x => gapGrowth F descDecoder outBits x.1 x.2) := by
  let encX := encProd (encProd (encGapCDHInput F.toPrimeOrderGroupFamily) encBits) encBits
  have hStepDesc := computableInPolyTime_gapStepDesc F descDecoder
  have hD : ComputableInPolyTime
      (fun x : (GapCDHInput F.toPrimeOrderGroupFamily × List Bool) × List Bool =>
        x.1.1.groupParameters) encX F.encDesc := by realize_ppt
  have pbReq := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate, encBits_apply] using
      ((ComputableInPolyTime.encoding_length encBits).comp
        (by realize_ppt : ComputableInPolyTime
          (fun x : (GapCDHInput F.toPrimeOrderGroupFamily × List Bool) × List Bool => x.2)
          encX encBits)).polyBounded_length
  have pbOrd := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using
      ((ComputableInPolyTime.encoding_length encNat).comp
        (F.computableInPolyTime_order.comp hD)).polyBounded_length
  have pbOut := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using
      (hout.comp (by realize_ppt : ComputableInPolyTime
        (fun x : (GapCDHInput F.toPrimeOrderGroupFamily × List Bool) × List Bool => x.1.1.secParam)
        encX encUnary)).polyBounded_length
  have pbElem := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using
      (F.toPrimeOrderGroupFamily.computableInPolyTime_elemLenBound hD).polyBounded_length
  have pbStepElem := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using
      (F.toPrimeOrderGroupFamily.computableInPolyTime_elemLenBound hStepDesc).polyBounded_length
  have pbStepDesc := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using
      ((ComputableInPolyTime.encoding_length F.encDesc).comp hStepDesc).polyBounded_length
  dsimp only [gapGrowth]
  growth_poly [pbReq, pbOrd, pbOut, pbElem, pbStepElem, pbStepDesc]

private noncomputable def oprfGapCDHRunZ (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits replyCap : ℕ → ℕ)
    (Z : Environment 2 OPRFInput (OPRFOutput F.Desc)
      (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
      (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)))
    (c : GapCDHInput F.toPrimeOrderGroupFamily × List Bool) :
    FunctionOracleComp Unit (Bool × OPRFGapCDHState) :=
  (OracleComp.interpret
    (OracleComp.sumHandler
      (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (oprfGapCDHHandler F descDecoder outBits c.1))
    (ProbOracleComp.lowerWith (oprfExecWire F descDecoder)
      (replyCap c.1.secParam) (Z c.1.secParam c.2))).run {}

private theorem isOraclePPTOn_oprfGapCDHRunZ (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {outBits replyCap : ℕ → ℕ}
    (hout : ComputableInPolyTime outBits encUnary encUnary)
    (hcap : ComputableInPolyTime replyCap encUnary encUnary)
    {Z : Environment 2 OPRFInput (OPRFOutput F.Desc)
      (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
      (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))}
    (hZ : Z.IsPPT (oprfPartyPort F descDecoder) (oprfRealNetPort F descDecoder)) :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encGapCDHInput F.toPrimeOrderGroupFamily) encBits)
      (encProd encBool encOPRFGapCDHState)
      (oprfGapCDHRunZ F descDecoder outBits replyCap Z) := by
  have hStruct : IsOraclePPTOn (Operation := Unit) (encGapCall F)
      (encProd encBits encOPRFGapCDHState)
      (fun c => oprfGapCDHHandler F descDecoder outBits c.input (c.channel, c.payload) c.state) :=
    IsOraclePPTOn.finite_cases (tagEncoding := encFinite (Unit ⊕ Unit))
      (tag := fun c : GapCall F => c.channel) (branch := fun ch c =>
        oprfGapCDHHandler F descDecoder outBits c.input (ch, c.payload) c.state)
      (by realize_ppt) fun ch => by
        rcases ch with ⟨⟩ | ⟨⟩
        · exact isOraclePPTOn_oprfGapCDHPartyStep F descDecoder hout
        · exact isOraclePPTOn_oprfGapCDHNetStep F descDecoder hout
  have hHandler : IsOraclePPTOn (Operation := Unit)
      (encHandlerCall (encProd (encGapCDHInput F.toPrimeOrderGroupFamily) encBits)
        (encFinite (oprfExecWire F descDecoder).Channel) encOPRFGapCDHState)
      (encProd encBits encOPRFGapCDHState)
      (fun x => oprfGapCDHHandler F descDecoder outBits x.1.1 x.2.1 x.2.2) :=
    hStruct.preprocess
      (prepare := fun x : (GapCDHInput F.toPrimeOrderGroupFamily × List Bool) ×
          (((oprfExecWire F descDecoder).Channel × List Bool) × OPRFGapCDHState) =>
        (⟨x.1.1, x.1.2, x.2.1.1, x.2.1.2, x.2.2⟩ : GapCall F))
      (by realize_ppt [encHandlerCall])
  have _ := hcap.comp (by realize_ppt : ComputableInPolyTime
    (fun c : GapCDHInput F.toPrimeOrderGroupFamily × List Bool => c.1.secParam)
    (encProd (encGapCDHInput F.toPrimeOrderGroupFamily) encBits) encUnary)
  have hRun := hZ.run_interpret_preprocess_open_of_bounded_growth (External := Unit)
    (operationEncoding := encFinite (oprfExecWire F descDecoder).Channel)
    (handler := fun c req st => oprfGapCDHHandler F descDecoder outBits c.1 req st)
    (prepare := fun c : GapCDHInput F.toPrimeOrderGroupFamily × List Bool =>
      ({ secParam := c.1.secParam, replyBound := replyCap c.1.secParam, aux := c.2 } : EnvParam))
    (initial := fun _ => ({} : OPRFGapCDHState)) (by realize_ppt) hHandler
    (ComputableInPolyTime.const ({} : OPRFGapCDHState)) (GapInv F outBits)
    (fun _ _ hp => by cases hp) (growth := gapGrowth F descDecoder outBits)
    (polyBounded_gapGrowth F descDecoder hout)
    (oprfGapCDHHandler_preserve F descDecoder outBits)
  exact hRun.congr fun c _ _ _ => by dsimp only [oprfGapCDHRunZ]

/-- **Uniform strict oracle-PPT certificate** for `oprfToGapCDHWord` derived solely from
`hout`, `hcap`, `Z.IsPPT`, and `hdraw`. -/
theorem isOraclePPTOn_oprfToGapCDHWord (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {outBits replyCap : ℕ → ℕ}
    (hout : ComputableInPolyTime outBits encUnary encUnary)
    (hcap : ComputableInPolyTime replyCap encUnary encUnary)
    {Z : Environment 2 OPRFInput (OPRFOutput F.Desc)
      (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
      (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))}
    (hZ : Z.IsPPT (oprfPartyPort F descDecoder) (oprfRealNetPort F descDecoder))
    {draw : ℕ → ProbComp (List Bool)} (hdraw : IsPPTOn encUnary encBits draw) :
    IsOraclePPTOn (encGapCDHInput F.toPrimeOrderGroupFamily) encBits
      (oprfToGapCDHWord F descDecoder outBits replyCap Z draw) := by
  have hRun := isOraclePPTOn_oprfGapCDHRunZ F descDecoder hout hcap hZ
  have _ := F.computableInPolyTime_isElem
  have _ := F.computableInPolyTime_smul
  have _ := F.computableInPolyTime_generator
  have hZero : ComputableInPolyTime
      (fun inp : GapCDHInput F.toPrimeOrderGroupFamily => F.encode inp.groupParameters 0)
      (encGapCDHInput F.toPrimeOrderGroupFamily) encBits := by
    have hs : ComputableInPolyTime (fun inp : GapCDHInput F.toPrimeOrderGroupFamily =>
        F.smul (inp.groupParameters, 0, F.encode inp.groupParameters
          (F.generator inp.groupParameters)))
        (encGapCDHInput F.toPrimeOrderGroupFamily) encBits := by realize_ppt
    exact hs.of_enc_eq fun inp => congrArg encBits
      (by rw [F.smul_encode, Nat.cast_zero, zero_smul])
  have _ := hdraw.preprocess (by realize_ppt : ComputableInPolyTime
    (fun inp : GapCDHInput F.toPrimeOrderGroupFamily => inp.secParam)
    (encGapCDHInput F.toPrimeOrderGroupFamily) encUnary)
  unfold oprfGapCDHRunZ at hRun
  realize_ppt [oprfToGapCDHWord]

end PPT

/-! ### 4. Uniform-randomness handler and `unifiedStep` reply-cap preservation -/

section UniformAndReplyBounds

open Cslib.Crypto.Protocols.OPRF

theorem eval_dyadicSample_eq_sampleBinaryNat (bits : ℕ → ℕ) (κ : ℕ) :
    (dyadicSample bits κ).eval = (ProbComp.sampleBinaryNat (bits κ)).eval := by
  classical
  ext y
  rw [eval_dyadicSample_apply, ProbComp.eval_sampleBinaryNat, PMF.map_apply]
  split_ifs with hy
  · rw [tsum_eq_single (⟨y, hy⟩ : Fin (2 ^ bits κ)) fun x hx => by
        simp only [ite_eq_right_iff]; intro heq; exact absurd (Fin.ext heq.symm) hx,
      PMF.uniformOfFintype_apply, Fintype.card_fin]
    simp only [↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
  · rw [eq_comm, tsum_eq_zero_iff]
    intro _
    simp only [ite_eq_right_iff]
    exact fun _ => by omega

private theorem closeTo_sampleNonzeroExp_uniformVal (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) :
    Probability.CloseTo (ProbComp.eval (F.sampleNonzeroExp n d))
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
        fun u : (ZMod (F.order d))ˣ => (u : ZMod (F.order d)).val) (1 / 2 ^ n : ℝ≥0) := by
  have hnz : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hclose := F.closeTo_sampleNonzeroExp_units n d
  have hm : ((ProbComp.eval (F.sampleNonzeroExp n d)).map
      (Nat.cast : ℕ → ZMod (F.order d))).map ZMod.val =
      ProbComp.eval (F.sampleNonzeroExp n d) := by
    rw [PMF.map_comp, ← PMF.bind_pure_comp]
    conv_rhs => rw [← PMF.bind_pure (ProbComp.eval (F.sampleNonzeroExp n d))]
    exact PMF.bind_congr_on_support _ _ _ fun w hw => by
      simp only [Function.comp_def,
        ZMod.val_natCast_of_lt (F.mem_support_sampleNonzeroExp n d hw).2]
  simpa only [hm, PMF.map_comp, Function.comp_def] using hclose.map ZMod.val

/-- Lazy uniform-exponent random oracle `H₁(d, ·)` over `(ZMod (F.order d))ˣ`. -/
@[expose] noncomputable def ensureH1Unif (F : PrimeOrderGroupFamily) (d : F.Desc)
    (x : List Bool) (h1 : List (List Bool × ℕ)) : PMF (ℕ × List (List Bool × ℕ)) :=
  match h1.lookup x with
  | some r => PMF.pure (r, h1)
  | none => (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun u : (ZMod (F.order d))ˣ =>
      ((u : ZMod (F.order d)).val, (x, (u : ZMod (F.order d)).val) :: h1)

/-- Uniform-exponent party-wire handler paired with `oprfGapCDHPartyStep`. -/
@[expose] noncomputable def oprfGapCDHPartyUnif (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (inp : GapCDHInput F.toPrimeOrderGroupFamily) (req : List Bool) (st : OPRFGapCDHState) :
    PMF (List Bool × OPRFGapCDHState) := let d := inp.groupParameters
  let (i, q) := (oprfPartyPort F descDecoder).queryDecoder.decode req
  let rep := (oprfPartyPort F descDecoder).reply
  if i = 0 then match q with
    | .params => PMF.pure (rep (some (.params d)), st)
    | .allow => PMF.pure (rep none, { st with allowed := st.allowed + 1 })
    | .serverEval x => (ensureH1Unif F.toPrimeOrderGroupFamily d x st.h1).bind fun (_, h1') =>
      (ProbComp.eval (ensureTableWord (outBits inp.secParam) x st.table)).map fun (y, tab') =>
        (rep (some (.value y)), { st with h1 := h1', table := tab' })
    | .eval _ | .poll => PMF.pure (rep none, st)
  else match q with
    | .params => PMF.pure (rep (some (.params d)), st)
    | .eval x => match st.pending with
      | none => (ensureH1Unif F.toPrimeOrderGroupFamily d x st.h1).bind fun (_, h1') =>
        (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun rSim =>
          (rep none, { st with h1 := h1', pending := some (x, rSim.val.val), ready := none })
      | some _ => PMF.pure (rep none, st)
    | .poll => PMF.pure (rep (st.ready.map .value), st)
    | .serverEval _ | .allow => PMF.pure (rep none, st)

/-- Uniform-exponent RO handler paired with `oprfGapCDHROStep`. -/
@[expose] noncomputable def oprfGapCDHROUnif (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (inp : GapCDHInput F.toPrimeOrderGroupFamily)
    (b : ZMod (F.order inp.groupParameters)) (roQ : OPRFROQuery F) (st : OPRFGapCDHState) :
    PMF (List Bool × OPRFGapCDHState) := let d := inp.groupParameters
  let rep := (oprfRealNetPort F descDecoder).reply
  match roQ with
  | .hashGroup d' x => if F.encDesc d' == F.encDesc d then
      (ensureH1Unif F.toPrimeOrderGroupFamily d x st.h1).map fun (r, h1') =>
        let w := if F.isElem (d, inp.rightPublic) then F.smul (d, r, inp.rightPublic) else []
        (rep (.inr (.inr (.inr (.groupElem w)))), { st with h1 := h1' })
    else
      let key := (F.encDesc d', x)
      match st.h1Other.lookup key with
      | some w => PMF.pure (rep (.inr (.inr (.inr (.groupElem w)))), st)
      | none => (PMF.uniformOfFintype (ZMod (F.order d'))ˣ).map fun t =>
        let w := F.smul (d', t.val.val, F.encode d' (F.generator d'))
        (rep (.inr (.inr (.inr (.groupElem w)))), { st with h1Other := (key, w) :: st.h1Other })
  | .hashOut x u => match st.h2.lookup (x, u) with
    | some y => PMF.pure (rep (.inr (.inr (.inr (.digest y)))), st)
    | none => (ensureH1Unif F.toPrimeOrderGroupFamily d x st.h1).bind fun (r, h1') =>
      let cand := if F.isElem (d, inp.leftPublic) then F.smul (d, r, inp.leftPublic) else []
      let hit := if F.isElem (d, inp.leftPublic) && F.isElem (d, u) then
        F.ddhOraclePred d b cand u else false
      let found' := if hit && st.found.isNone && F.isElem (d, u) then
        some (F.smul (d, invExpNat F.toPrimeOrderGroupFamily d r, u)) else st.found
      (ProbComp.eval (ProbComp.sampleBinaryNat (outBits inp.secParam))).map fun y =>
        (rep (.inr (.inr (.inr (.digest y)))),
          { st with h1 := h1', h2 := ((x, u), y) :: st.h2, found := found' })

/-- Uniform-exponent network handler paired with `oprfGapCDHNetStep`. -/
@[expose] noncomputable def oprfGapCDHNetUnif (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (inp : GapCDHInput F.toPrimeOrderGroupFamily)
    (b : ZMod (F.order inp.groupParameters)) (req : List Bool) (st : OPRFGapCDHState) :
    PMF (List Bool × OPRFGapCDHState) := let d := inp.groupParameters
  let rep := (oprfRealNetPort F descDecoder).reply
  match (oprfRealNetPort F descDecoder).queryDecoder.decode req with
  | .inl _ => PMF.pure (rep (.inl none), st)
  | .inr (.inl netQ) => match netQ with
    | .readParams => PMF.pure (rep (.inr (.inl (.params d))), st)
    | .readBlinded =>
      let msg := st.pending.map fun p => F.smul (d, p.2, F.encode d (F.generator d))
      PMF.pure (rep (.inr (.inl (.msg msg))), st)
    | .readResponse => PMF.pure (rep (.inr (.inl (.msg st.resp))), st)
    | .deliverToServer a =>
      let blinded := st.pending.map fun p => F.smul (d, p.2, F.encode d (F.generator d))
      if decide (st.serverUsed < st.allowed) && st.resp.isNone && (blinded == some a) &&
          F.isElem (d, a) then
        match st.pending with
        | some (_, rSim) =>
          let resp' := if F.isElem (d, inp.leftPublic) then F.smul (d, rSim, inp.leftPublic)
            else []
          PMF.pure (rep (.inr (.inl .ack)),
            { st with resp := some resp', serverUsed := st.serverUsed + 1 })
        | none => PMF.pure (rep (.inr (.inl .ack)), st)
      else PMF.pure (rep (.inr (.inl .ack)), st)
    | .deliverToClient c => match st.pending with
      | none => PMF.pure (rep (.inr (.inl .ack)), st)
      | some (inpX, _) => if (st.resp == some c) && F.isElem (d, c) then
          (ProbComp.eval (ensureTableWord (outBits inp.secParam) inpX st.table)).map fun (y, t') =>
            (rep (.inr (.inl .ack)),
              { st with pending := none, resp := none, ready := some y, table := t' })
        else PMF.pure (rep (.inr (.inl .ack)), st)
  | .inr (.inr (.inl _)) => PMF.pure (rep (.inr (.inr (.inl none))), st)
  | .inr (.inr (.inr roQ)) => oprfGapCDHROUnif F descDecoder outBits inp b roQ st

/-- Combined uniform-exponent handler paired with `oprfGapCDHHandler`. -/
@[expose] noncomputable def oprfGapCDHUnifHandler (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (inp : GapCDHInput F.toPrimeOrderGroupFamily) (b : ZMod (F.order inp.groupParameters)) :
    (oprfExecWire F descDecoder).Channel × List Bool → StateT OPRFGapCDHState PMF (List Bool)
  | (.inl (), req), st => oprfGapCDHPartyUnif F descDecoder outBits inp req st
  | (.inr (), req), st => oprfGapCDHNetUnif F descDecoder outBits inp b req st

private theorem closeTo_refl_le {α : Type} {p : PMF α} {d : ℝ≥0∞} :
    Probability.CloseTo p p d := (Probability.CloseTo.refl p).mono bot_le

private theorem closeTo_ensureH1Word_unif (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (x : List Bool) (h1 : List (List Bool × ℕ)) :
    Probability.CloseTo (ProbComp.eval (ensureH1Word F n d x h1))
      (ensureH1Unif F.toPrimeOrderGroupFamily d x h1) (1 / 2 ^ n : ℝ≥0) := by
  dsimp only [ensureH1Word, ensureH1Unif]
  cases h1.lookup x with
  | some r => exact closeTo_refl_le
  | none =>
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    have hc := (closeTo_sampleNonzeroExp_uniformVal F.toPrimeOrderGroupFamily n d).map
      fun r => (r, (x, r) :: h1)
    rw [PMF.map_comp] at hc
    exact hc

private theorem closeTo_oprfGapCDHParty_unif (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (inp : GapCDHInput F.toPrimeOrderGroupFamily)
    (b : ZMod (F.order inp.groupParameters)) (req : List Bool) (st : OPRFGapCDHState) :
    Probability.CloseTo
      (((oprfGapCDHPartyStep F descDecoder outBits inp req st).run
        (fun rq => pure (F.ddhFunctionOracle inp.groupParameters b rq.2))).eval)
      (oprfGapCDHPartyUnif F descDecoder outBits inp req st)
      ((2 / 2 ^ inp.secParam : ℝ≥0) : ℝ≥0∞) := by
  have h1 : ((1 / 2 ^ inp.secParam : ℝ≥0) : ℝ≥0∞) ≤ (2 / 2 ^ inp.secParam : ℝ≥0) := by
    exact_mod_cast div_le_div_of_nonneg_right (by norm_num : (1 : ℝ≥0) ≤ 2) (by positivity)
  have h2 : ((1 / 2 ^ inp.secParam : ℝ≥0) : ℝ≥0∞) + (1 / 2 ^ inp.secParam : ℝ≥0) =
      ((2 / 2 ^ inp.secParam : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, ← add_div, one_add_one_eq_two]
  rcases hdec : (oprfPartyPort F descDecoder).queryDecoder.decode req with ⟨i, q⟩
  dsimp only [oprfGapCDHPartyStep, oprfGapCDHPartyUnif]
  simp only [hdec, OPRFInput.equivSum, Equiv.coe_fn_mk]
  cases q with
  | params | allow | poll =>
    split_ifs <;> exact closeTo_refl_le
  | serverEval x =>
    split_ifs
    · simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
        ProbComp.eval_bind, ProbComp.eval_pure]
      exact ((closeTo_ensureH1Word_unif F inp.secParam inp.groupParameters x st.h1).bind_left
        _).mono h1
    · exact closeTo_refl_le
  | eval x =>
    split_ifs
    · exact closeTo_refl_le
    · cases st.pending with
      | some _ => exact closeTo_refl_le
      | none =>
        simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
          ProbComp.eval_bind, ProbComp.eval_pure]
        have htr := ((closeTo_ensureH1Word_unif F inp.secParam inp.groupParameters x
            st.h1).bind_left _).trans
          (Probability.CloseTo.bind_right _ fun p _ => by
            have hc := (closeTo_sampleNonzeroExp_uniformVal F.toPrimeOrderGroupFamily
              inp.secParam inp.groupParameters).map
                fun rSim => ((oprfPartyPort F descDecoder).reply none,
                  { st with h1 := p.2, pending := some (x, rSim), ready := none })
            rw [PMF.map_comp] at hc
            simpa only [PMF.bind_pure_comp] using hc)
        exact htr.mono h2.le

private theorem closeTo_oprfGapCDHRO_unif (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (inp : GapCDHInput F.toPrimeOrderGroupFamily)
    (b : ZMod (F.order inp.groupParameters)) (roQ : OPRFROQuery F) (st : OPRFGapCDHState) :
    Probability.CloseTo
      (((oprfGapCDHROStep F descDecoder outBits inp roQ st).run
        (fun rq => pure (F.ddhFunctionOracle inp.groupParameters b rq.2))).eval)
      (oprfGapCDHROUnif F descDecoder outBits inp b roQ st)
      ((2 / 2 ^ inp.secParam : ℝ≥0) : ℝ≥0∞) := by
  have h1 : ((1 / 2 ^ inp.secParam : ℝ≥0) : ℝ≥0∞) ≤ (2 / 2 ^ inp.secParam : ℝ≥0) := by
    exact_mod_cast div_le_div_of_nonneg_right (by norm_num : (1 : ℝ≥0) ≤ 2) (by positivity)
  cases roQ with
  | hashGroup d' x =>
    dsimp only [oprfGapCDHROStep, oprfGapCDHROUnif, OPRFROQuery.equivSum, Equiv.coe_fn_mk]
    by_cases hdd : (F.encDesc d' == F.encDesc inp.groupParameters) = true <;>
      simp only [hdd, Bool.false_eq_true, ↓reduceIte]
    · simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
        ProbComp.eval_bind, ProbComp.eval_pure]
      rw [← PMF.bind_pure_comp]
      exact ((closeTo_ensureH1Word_unif F inp.secParam inp.groupParameters x st.h1).map _).mono h1
    · cases st.h1Other.lookup (F.encDesc d', x) with
      | some _ => exact closeTo_refl_le
      | none =>
        simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
          ProbComp.eval_bind, ProbComp.eval_pure]
        rw [← PMF.bind_pure_comp]
        have hc := (closeTo_sampleNonzeroExp_uniformVal F.toPrimeOrderGroupFamily
          inp.secParam d').map fun t =>
          ((oprfRealNetPort F descDecoder).reply (.inr (.inr (.inr (.groupElem
            (F.smul (d', t, F.encode d' (F.generator d'))))))),
            { st with h1Other := ((F.encDesc d', x),
              F.smul (d', t, F.encode d' (F.generator d'))) :: st.h1Other })
        rw [PMF.map_comp] at hc
        exact hc.mono h1
  | hashOut x u =>
    dsimp only [oprfGapCDHROStep, oprfGapCDHROUnif, OPRFROQuery.equivSum, Equiv.coe_fn_mk]
    cases st.h2.lookup (x, u) with
    | some _ => exact closeTo_refl_le
    | none =>
      simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind]
      refine (((closeTo_ensureH1Word_unif F inp.secParam inp.groupParameters x
          st.h1).bind_left _).trans
        (Probability.CloseTo.bind_right _ fun p _ => by
          rcases p with ⟨r, h1'⟩
          by_cases hvalid : F.isElem (inp.groupParameters, inp.leftPublic) &&
              F.isElem (inp.groupParameters, u) <;>
            simp only [hvalid, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
              ProbOracleComp.run_sample, F.run_queryDDHWord, ProbOracleComp.run_pure, pure_bind,
              ProbComp.eval_bind, ProbComp.eval_pure] <;>
            exact Probability.CloseTo.refl _)).mono (by simpa only [add_zero] using h1)

/-- Single-activation statistical distance `2 / 2 ^ κ` between `oprfGapCDHHandler` (under real DDH
function oracle `F.ddhFunctionOracle inp.groupParameters b`) and `oprfGapCDHUnifHandler`. -/
theorem closeTo_oprfGapCDHHandler_unif (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ)
    (inp : GapCDHInput F.toPrimeOrderGroupFamily) (b : ZMod (F.order inp.groupParameters))
    (req : (oprfExecWire F descDecoder).Channel × List Bool) (st : OPRFGapCDHState) :
    Probability.CloseTo
      (((oprfGapCDHHandler F descDecoder outBits inp req st).run
        (fun rq => pure (F.ddhFunctionOracle inp.groupParameters b rq.2))).eval)
      (oprfGapCDHUnifHandler F descDecoder outBits inp b req st)
      ((2 / 2 ^ inp.secParam : ℝ≥0) : ℝ≥0∞) := by
  rcases req with ⟨ch, w⟩
  have hch : ch = .inl () ∨ ch = .inr () := by
    rcases ch with ⟨⟩ | ⟨⟩ <;> [left; right] <;> rfl
  rcases hch with rfl | rfl
  · exact closeTo_oprfGapCDHParty_unif F descDecoder outBits inp b w st
  · dsimp only [oprfGapCDHHandler, oprfGapCDHUnifHandler, oprfGapCDHNetStep, oprfGapCDHNetUnif]
    rcases hdec : (oprfRealNetPort F descDecoder).queryDecoder.decode w with _ | nq | _ | rq
    · simp only [ProbOracleComp.run_pure, ProbComp.eval_pure]
      exact closeTo_refl_le
    · dsimp only [oprfGapCDHRawNetStep]
      have hpend : (st.pending.map fun p : List Bool × ℕ => (p.1, p.2)) = st.pending := by
        cases st.pending <;> rfl
      simp only [hpend]
      cases nq with
      | readParams | readBlinded | readResponse =>
        simp only [OPRFNetQ.equivSum, Equiv.coe_fn_mk, ProbOracleComp.run_pure, ProbComp.eval_pure]
        exact closeTo_refl_le
      | deliverToServer _ =>
        simp only [OPRFNetQ.equivSum, Equiv.coe_fn_mk]
        cases st.pending <;>
          split_ifs <;> simp only [ProbOracleComp.run_pure, ProbComp.eval_pure] <;>
          exact closeTo_refl_le
      | deliverToClient _ =>
        simp only [OPRFNetQ.equivSum, Equiv.coe_fn_mk]
        cases st.pending with
        | none =>
          simp only [ProbOracleComp.run_pure, ProbComp.eval_pure]
          exact closeTo_refl_le
        | some _ =>
          split_ifs
          · simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
              ProbComp.eval_bind, ProbComp.eval_pure, ← PMF.bind_pure_comp, Function.comp_def]
            exact closeTo_refl_le
          · simp only [ProbOracleComp.run_pure, ProbComp.eval_pure]
            exact closeTo_refl_le
    · simp only [ProbOracleComp.run_pure, ProbComp.eval_pure]
      exact closeTo_refl_le
    · exact closeTo_oprfGapCDHRO_unif F descDecoder outBits inp b rq st

private theorem runWith_lowerQuery_at {ι : Type} {E : ι → Type} {σ : Type}
    (I : WordInterface E) {limit : ℕ} (oracle : (q : ι) → StateT σ PMF (E q)) (q : ι) (s : σ)
    (hfit : ∀ x ∈ (oracle q s).support, (I.reply q x.1).length ≤ limit) :
    ProbOracleComp.runWith (I.encodeOracle oracle) (I.lowerQuery limit q) s = oracle q s := by
  rw [WordInterface.lowerQuery, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, WordInterface.encodeOracle_apply]
  generalize hq : I.decodeQuery (I.channel q) (I.request q) = q'
  rw [I.decodeQuery_request] at hq
  subst hq
  simp only [PMF.map_comp, Function.comp_def]
  exact (Probability.PMF.map_congr_on_support (oracle q s)
    (fun x : E q × σ => (I.decodeReply q (List.take limit (I.reply q x.1)), x.2)) id fun x hx => by
      rw [List.take_of_length_le (hfit x hx), I.decodeReply_reply]
      rfl).trans (PMF.map_id _)

/-- Lowering through `WordInterface.lowerWith` preserves `runWith` whenever every reachable query
under invariant `inv` produces replies within `limit`. -/
theorem runWith_lowerWith_of_queriesSatisfy_of_inv {ι : Type} {E : ι → Type}
    {α σ : Type} (I : WordInterface E) {limit : ℕ} (oracle : (q : ι) → StateT σ PMF (E q))
    (pred : ι → Prop) (inv : σ → Prop)
    (hfit : ∀ q s, pred q → inv s →
      ∀ x ∈ (oracle q s).support, inv x.2 ∧ (I.reply q x.1).length ≤ limit)
    {program : ProbOracleComp E α} (hp : program.QueriesSatisfy pred) {s : σ} (hs : inv s) :
    ProbOracleComp.runWith (I.encodeOracle oracle) (program.lowerWith I limit) s =
      ProbOracleComp.runWith oracle program s := by
  induction program using OracleComp.induction generalizing s with
  | pure a => simp only [ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
  | query_bind q cont ih =>
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hp
    simp only [PFunctor.FreeM.bind_eq_bind]
    rcases q with n | q
    · rw [show (OracleComp.query (spec := probOracleSpec E) (Sum.inl n)) =
          ProbOracleComp.sample (ProbComp.unifFin n) from rfl,
        ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample,
        ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind]
      exact congrArg (PMF.bind _) (funext fun x => ih x (hcont x) hs)
    · have hpred : pred q := by simpa only [Sum.elim_inr] using hq
      have hlq : ProbOracleComp.lowerWith I limit (ProbOracleComp.query q) =
          I.lowerQuery limit q := by
        rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query]
      rw [show (OracleComp.query (spec := probOracleSpec E) (Sum.inr q)) =
          ProbOracleComp.query q from rfl,
        ProbOracleComp.lowerWith_bind, hlq, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        runWith_lowerQuery_at I oracle q s fun x hx => (hfit q s hpred hs x hx).2]
      exact PMF.bind_congr_on_support _ _ _ fun x hx =>
        ih x.1 (hcont x.1) (hfit q s hpred hs x hx).1

/-- Reply-length state invariant for `unifiedStep` under `oprfExecWire`. -/
@[expose] def UnifiedReplyInv (F : DecodablePrimeOrderGroupFamily) (elemCap outB : ℕ)
    {d : F.Desc} (st : UnifiedState F d) : Prop := (∀ w ∈ st.resp, w.length ≤ elemCap) ∧
  (∀ y ∈ st.ready, (encNat y).length ≤ outB) ∧
  (∀ d' x w, st.h1Other (.hashGroup d' x) = some w → w.length ≤ F.elemLenBound d') ∧
  (∀ p y, st.h2 p = some y → (encNat y).length ≤ outB) ∧
  (∀ k y, st.table k = some y → (encNat y).length ≤ outB)

/-- The initial `UnifiedState` satisfies `UnifiedReplyInv`. -/
theorem unifiedReplyInv_empty (F : DecodablePrimeOrderGroupFamily) (elemCap outB : ℕ)
    (d : F.Desc) : UnifiedReplyInv F elemCap outB ({} : UnifiedState F d) :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ _ h => by cases h),
    (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩

private theorem stepTableFn_reply_bound (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) {d : F.Desc} (st : UnifiedState F d) (key : Option (List Bool) × List Bool)
    (hinv : ∀ k y, st.table k = some y → (encNat y).length ≤ outBits κ)
    {res : ℕ × (Option (List Bool) × List Bool → Option ℕ)}
    (hres : res ∈ (stepTableFn outBits κ key st.table).support) :
    (encNat res.1).length ≤ outBits κ ∧
      (∀ k' y', res.2 k' = some y' → (encNat y').length ≤ outBits κ) := by
  classical
  dsimp only [stepTableFn, RandomOracle.answer] at hres
  cases ht : st.table key with
  | some y =>
    simp only [ht] at hres
    supp_cases hres
    exact ⟨hinv key y ht, hinv⟩
  | none =>
    simp only [ht, eval_dyadicSample_eq_sampleBinaryNat] at hres
    supp_cases hres with ⟨y, hy, rfl⟩
    have hyl := length_encNat_le_of_lt_two_pow
      ((ProbComp.mem_support_sampleBinaryNat_iff (outBits κ) y).mp hy)
    refine ⟨hyl, fun k' y' hk => ?_⟩
    dsimp only at hk
    rcases eq_or_ne k' key with rfl | hkk
    · rw [Function.update_self] at hk
      exact Option.some.inj hk ▸ hyl
    · rw [Function.update_of_ne hkk] at hk
      exact hinv k' y' hk

private theorem unifiedParty_reply_length_le (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (d : F.Desc) (k : ZMod (F.order d)) {descCap elemCap : ℕ}
    (hdesc : (F.encDesc d).length ≤ descCap) (i : Fin 2) (qi : OPRFInput)
    (s : UnifiedState F d) (hinv : UnifiedReplyInv F elemCap (outBits κ) s)
    (r0 : Option (OPRFOutput F.Desc)) (st0 : UnifiedState F d)
    (hx : (r0, st0) ∈ ((unifiedStep F outBits κ ∅ d k false (.inl (i, qi)) s).map
      fun x => (x.1, x.2.1)).support) :
    UnifiedReplyInv F elemCap (outBits κ) st0 ∧
      OPRFPartyReplyBounded F descCap (outBits κ) r0 := by
  rcases hinv with ⟨hresp, hready, hh1o, hh2, htab⟩
  dsimp only [unifiedStep] at hx
  simp only [Finset.notMem_empty, ↓reduceIte, PMF.mem_support_map_iff, Prod.ext_iff] at hx
  rcases hx with ⟨⟨r1, st1, _⟩, hx, rfl, rfl⟩
  cases qi with
  | params =>
    split_ifs at hx <;> cases (PMF.mem_support_pure_iff _ _).mp hx <;>
      exact ⟨⟨hresp, hready, hh1o, hh2, htab⟩, hdesc⟩
  | allow =>
    split_ifs at hx <;> cases (PMF.mem_support_pure_iff _ _).mp hx <;>
      exact ⟨⟨hresp, hready, hh1o, hh2, htab⟩, trivial⟩
  | serverEval inpX =>
    split_ifs at hx
    · supp_cases hx with ⟨⟨_, _⟩, -, ⟨y, tab2⟩, hs2, rfl, rfl, rfl⟩
      have ht := stepTableFn_reply_bound F outBits κ s (none, inpX) htab hs2
      exact ⟨⟨hresp, hready, hh1o, hh2, ht.2⟩, ht.1⟩
    · cases (PMF.mem_support_pure_iff _ _).mp hx
      exact ⟨⟨hresp, hready, hh1o, hh2, htab⟩, trivial⟩
  | eval inpX =>
    split_ifs at hx
    · cases (PMF.mem_support_pure_iff _ _).mp hx
      exact ⟨⟨hresp, hready, hh1o, hh2, htab⟩, trivial⟩
    · cases hp : s.pending <;> simp only [hp] at hx
      · supp_cases hx
        exact ⟨⟨hresp, fun _ hy => False.elim (Option.not_mem_none _ hy), hh1o, hh2, htab⟩,
          trivial⟩
      · cases (PMF.mem_support_pure_iff _ _).mp hx
        exact ⟨⟨hresp, hready, hh1o, hh2, htab⟩, trivial⟩
  | poll =>
    split_ifs at hx
    · cases (PMF.mem_support_pure_iff _ _).mp hx
      exact ⟨⟨hresp, hready, hh1o, hh2, htab⟩, trivial⟩
    · cases (PMF.mem_support_pure_iff _ _).mp hx
      refine ⟨⟨hresp, hready, hh1o, hh2, htab⟩, ?_⟩
      cases hr : s.ready with
      | none => simp only [Option.map_none, OPRFPartyReplyBounded]
      | some y => exact hready y (by simp only [hr, Option.mem_def])

private theorem unifiedRawNet_reply_length_le (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (d : F.Desc) (k : ZMod (F.order d)) {descCap elemCap : ℕ}
    (hdesc : (F.encDesc d).length ≤ descCap) (helem : F.elemLenBound d ≤ elemCap)
    (nq : OPRFNetQ) (s : UnifiedState F d) (hinv : UnifiedReplyInv F elemCap (outBits κ) s)
    (r0 : RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F)) (st0 : UnifiedState F d) (fl0 : Bool)
    (hx : (r0, st0, fl0) ∈
      (unifiedStep F outBits κ ∅ d k false (.inr (.inr (.inl nq))) s).support) :
    UnifiedReplyInv F elemCap (outBits κ) st0 ∧
      OPRFNetReplyBounded F descCap elemCap (outBits κ) r0 := by
  rcases hinv with ⟨hresp, hready, hh1o, hh2, htab⟩
  dsimp only [unifiedStep] at hx
  cases nq with
  | readParams =>
    cases (PMF.mem_support_pure_iff _ _).mp hx
    exact ⟨⟨hresp, hready, hh1o, hh2, htab⟩, hdesc⟩
  | readBlinded =>
    cases (PMF.mem_support_pure_iff _ _).mp hx
    refine ⟨⟨hresp, hready, hh1o, hh2, htab⟩, ?_⟩
    cases hp : s.pending with
    | none => trivial
    | some p => exact (F.length_encode_le_elemLenBound d (p.2 • F.generator d)).trans helem
  | readResponse =>
    cases (PMF.mem_support_pure_iff _ _).mp hx
    refine ⟨⟨hresp, hready, hh1o, hh2, htab⟩, ?_⟩
    cases hr : s.resp with
    | none => trivial
    | some w => exact hresp w (by simp only [hr, Option.mem_def])
  | deliverToServer a =>
    by_cases ha : allowDeliverToServer F ∅ d s.serverUsed s.allowed s.resp
        (s.pending.map fun p => F.encode d (p.2 • F.generator d)) a = true
    · simp only [ha, ↓reduceIte] at hx
      cases (PMF.mem_support_pure_iff _ _).mp hx
      simp only [allowDeliverToServer, Bool.and_eq_true] at ha
      have haeq := F.encode_decode_getD d a 0
      simp only [ha.2, ↓reduceIte] at haeq
      refine ⟨⟨fun w hw => ?_, hready, hh1o, hh2, htab⟩, trivial⟩
      obtain rfl := Option.some.inj (Option.mem_def.mp hw)
      rw [← haeq, F.smul_encode]
      exact (F.length_encode_le_elemLenBound d _).trans helem
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hx
      cases (PMF.mem_support_pure_iff _ _).mp hx
      exact ⟨⟨hresp, hready, hh1o, hh2, htab⟩, trivial⟩
  | deliverToClient _ =>
    cases hp : s.pending <;> simp only [hp] at hx
    · cases (PMF.mem_support_pure_iff _ _).mp hx
      exact ⟨⟨hresp, hready, hh1o, hh2, htab⟩, trivial⟩
    · simp only [allowDeliverToClient, Finset.notMem_empty, not_false_eq_true,
        decide_true, Bool.true_and, ↓reduceIte] at hx
      split_ifs at hx
      · supp_cases hx with ⟨⟨y, tab2⟩, hs2, rfl, rfl, rfl⟩
        have ht := stepTableFn_reply_bound F outBits κ s (none, _) htab hs2
        exact ⟨⟨fun _ hw => False.elim (Option.not_mem_none _ hw), fun y' hy' => by
            simp only [Option.mem_def, Option.some.injEq] at hy'
            subst hy'
            exact ht.1, hh1o, hh2, ht.2⟩, trivial⟩
      · cases (PMF.mem_support_pure_iff _ _).mp hx
        exact ⟨⟨hresp, hready, hh1o, hh2, htab⟩, trivial⟩

private theorem unifiedRO_hashGroup_reply_length_le (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (d : F.Desc) (k : ZMod (F.order d)) {descCap elemCap : ℕ}
    (helem : F.elemLenBound d ≤ elemCap) (d' : F.Desc) (x' : List Bool)
    (hrq : F.elemLenBound d' ≤ elemCap) (s : UnifiedState F d)
    (hinv : UnifiedReplyInv F elemCap (outBits κ) s) (v : OPRFROValue) (st0 : UnifiedState F d)
    (fl0 : Bool)
    (hx : (v, st0, fl0) ∈ (unifiedROStep F outBits κ ∅ d k false (.hashGroup d' x') s).support) :
    UnifiedReplyInv F elemCap (outBits κ) st0 ∧
      OPRFNetReplyBounded F descCap elemCap (outBits κ) (.inr (.inr (.inr v))) := by
  classical
  rcases hinv with ⟨hresp, hready, hh1o, hh2, htab⟩
  dsimp only [unifiedROStep] at hx
  by_cases hdd : F.encDesc d' = F.encDesc d
  · have hd' : d' = d := F.encDesc.injective hdd
    subst hd'
    simp only [beq_self_eq_true, ↓reduceIte, stepH1Fn, RandomOracle.answer] at hx
    cases hl1 : s.h1 x' with
    | some p =>
      simp only [hl1, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
      rcases hx with ⟨rfl, rfl, rfl⟩
      exact ⟨⟨hresp, hready, hh1o, hh2, htab⟩, (F.length_encode_le_elemLenBound d' _).trans helem⟩
    | none =>
      simp only [hl1] at hx
      rcases (PMF.mem_support_map_iff _ _ _).mp hx with ⟨_, -, heq⟩
      cases heq
      exact ⟨⟨hresp, hready, hh1o, hh2, htab⟩, (F.length_encode_le_elemLenBound d' _).trans helem⟩
  · simp only [beq_iff_eq, hdd, ↓reduceIte, stepH1OtherFn, RandomOracle.answer] at hx
    cases hl1o : s.h1Other (.hashGroup d' x') with
    | some w =>
      simp only [hl1o, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
      rcases hx with ⟨rfl, rfl, rfl⟩
      exact ⟨⟨hresp, hready, hh1o, hh2, htab⟩, (hh1o d' x' w hl1o).trans hrq⟩
    | none =>
      simp only [hl1o, sampleUnitElem] at hx
      supp_cases hx
      refine ⟨⟨hresp, hready, fun d'' x'' w'' h'' => ?_, hh2, htab⟩,
        (F.length_encode_le_elemLenBound d' _).trans hrq⟩
      dsimp only at h''
      rcases eq_or_ne (OPRFROQuery.hashGroup d'' x'') (.hashGroup d' x') with hkey | hkey
      · cases hkey
        rw [Function.update_self] at h''
        exact Option.some.inj h'' ▸ F.length_encode_le_elemLenBound d' _
      · rw [Function.update_of_ne hkey] at h''
        exact hh1o d'' x'' w'' h''

private theorem unifiedRO_reply_length_le (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (d : F.Desc) (k : ZMod (F.order d)) {descCap elemCap : ℕ}
    (helem : F.elemLenBound d ≤ elemCap) (rq : OPRFROQuery F)
    (hrq : match rq with | .hashGroup d' _ => F.elemLenBound d' ≤ elemCap | _ => True)
    (s : UnifiedState F d) (hinv : UnifiedReplyInv F elemCap (outBits κ) s)
    (v : OPRFROValue) (st0 : UnifiedState F d) (fl0 : Bool)
    (hx : (v, st0, fl0) ∈ (unifiedROStep F outBits κ ∅ d k false rq s).support) :
    UnifiedReplyInv F elemCap (outBits κ) st0 ∧
      OPRFNetReplyBounded F descCap elemCap (outBits κ) (.inr (.inr (.inr v))) := by
  classical
  cases rq with
  | hashGroup d' x' =>
    exact unifiedRO_hashGroup_reply_length_le F outBits κ d k helem d' x' hrq s hinv v st0 fl0 hx
  | hashOut x' u =>
    rcases hinv with ⟨hresp, hready, hh1o, hh2, htab⟩
    dsimp only [unifiedROStep] at hx
    simp only [Finset.notMem_empty, ↓reduceIte, false_and, Bool.false_eq_true,
      not_false_eq_true] at hx
    cases hl2 : s.h2 (x', u) with
    | some y =>
      simp only [hl2] at hx
      cases (PMF.mem_support_pure_iff _ _).mp hx
      exact ⟨⟨hresp, hready, hh1o, hh2, htab⟩, hh2 (x', u) y hl2⟩
    | none =>
      simp only [hl2, eval_dyadicSample_eq_sampleBinaryNat] at hx
      supp_cases hx with ⟨⟨_, _⟩, -, hrest⟩
      rcases hrest with ⟨_, y, hy, rfl, rfl, rfl⟩ | ⟨_, y, hy, rfl, rfl, rfl⟩ <;>
      · have hyl := length_encNat_le_of_lt_two_pow
          ((ProbComp.mem_support_sampleBinaryNat_iff (outBits κ) y).mp hy)
        refine ⟨⟨hresp, hready, hh1o, fun p y' hp => ?_, htab⟩, hyl⟩
        dsimp only at hp
        rcases eq_or_ne p (x', u) with rfl | hpu
        · rw [Function.update_self] at hp
          exact Option.some.inj hp ▸ hyl
        · rw [Function.update_of_ne hpu] at hp
          exact hh2 p y' hp

/-- Every step of `OracleComp.withBadFlag (unifiedStep F outBits κ ∅ d k false)` preserves
`UnifiedReplyInv` and outputs replies whose `oprfExecWire` encodings have length at most
`oprfSessionReplyCap descCap elemCap (outBits κ)`. -/
theorem unifiedStep_reply_length_le (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (outBits : ℕ → ℕ) (κ : ℕ)
    (d : F.Desc) (k : ZMod (F.order d)) {descCap elemCap : ℕ}
    (hdesc : (F.encDesc d).length ≤ descCap) (helem : F.elemLenBound d ≤ elemCap)
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (hq : match q with
      | .inr (.inr (.inr (.inl (_, .hashGroup d' _)))) => F.elemLenBound d' ≤ elemCap
      | .inr (.inr (.inr (.inr (.hashGroup d' _)))) => F.elemLenBound d' ≤ elemCap
      | _ => True)
    (s : UnifiedState F d) (b0 : Bool) (hinv : UnifiedReplyInv F elemCap (outBits κ) s)
    (r : OPRFExecSpec F q) (st' : UnifiedState F d) (fl' : Bool)
    (hx : (r, st', fl') ∈
      (OracleComp.withBadFlag (unifiedStep F outBits κ ∅ d k false) q (s, b0)).support) :
    UnifiedReplyInv F elemCap (outBits κ) st' ∧
      ((oprfExecWire F descDecoder).reply q r).length ≤
        oprfSessionReplyCap descCap elemCap (outBits κ) := by
  dsimp only [OracleComp.withBadFlag] at hx
  simp only [PMF.mem_support_map_iff, Prod.ext_iff] at hx
  rcases hx with ⟨⟨r0, st0, fl0⟩, hx, rfl, rfl, _⟩
  rcases q with ⟨i, qi⟩ | nq
  · have hm : (r0, st0) ∈ ((unifiedStep F outBits κ ∅ d k false (.inl (i, qi)) s).map
        fun x => (x.1, x.2.1)).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨(r0, st0, fl0), hx, rfl⟩
    have hp := unifiedParty_reply_length_le F outBits κ d k hdesc i qi s hinv r0 st0 hm
    exact ⟨hp.1, oprfExecWire_reply_length_le F descDecoder hp.2⟩
  · rcases nq with _ | nq | x | rq
    · dsimp only [unifiedStep] at hx
      cases (PMF.mem_support_pure_iff _ _).mp hx
      exact ⟨hinv, oprfExecWire_reply_length_le F descDecoder (q := .inr _) trivial⟩
    · have hrn := unifiedRawNet_reply_length_le F outBits κ d k hdesc helem nq s hinv
        r0 st0 fl0 hx
      exact ⟨hrn.1, oprfExecWire_reply_length_le F descDecoder hrn.2⟩
    · dsimp only [unifiedStep] at hx
      simp only [Finset.notMem_empty, ↓reduceIte] at hx
      cases (PMF.mem_support_pure_iff _ _).mp hx
      exact ⟨hinv, oprfExecWire_reply_length_le F descDecoder (q := .inr _) trivial⟩
    · dsimp only [unifiedStep] at hx
      rcases (PMF.mem_support_map_iff _ _ _).mp hx with ⟨⟨v, st1, fl1⟩, hv, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      have hro := unifiedRO_reply_length_le F outBits κ d k (descCap := descCap) helem rq
        (by cases rq <;> exact hq) s hinv v st1 fl1 hv
      exact ⟨hro.1, oprfExecWire_reply_length_le F descDecoder hro.2⟩

end UniformAndReplyBounds

end Cslib.Crypto.Protocols.UC.OPRF
