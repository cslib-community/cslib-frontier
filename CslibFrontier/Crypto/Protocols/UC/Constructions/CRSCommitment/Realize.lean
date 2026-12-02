/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Certificates
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.HidingSteps
import CslibFrontier.Languages.Probabilistic.Oracle.Support

/-!
# Computational UC emulation for the dual-mode DDH commitment in the CRS-hybrid model

This module certifies the DDH distinguisher `fixedCRSRun` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/Security.lean` as uniform strict PPT
and proves the profile-based emulation statement `Computational.EmulatesOn` for `crsCommitProtocol`
against `fcom` (#8377, #5293). For every strict-PPT adversary, the simulator `crsCommitSim` composed
with it is strict PPT
(`CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/Certificates.lean`), and the real
and ideal executions are computationally close for every corruption set: the concrete advantage
bound `advantage_crsCommit_dummy_le` is negligible by DDH, applied to the certified distinguisher,
and by the growth of the group order.

## Model boundary

Every result here holds in this library's static-corruption, pull-based, uniform strict-PPT word
model (`CslibFrontier/Crypto/Protocols/UC/Computational.lean` and
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`). No claim of equivalence with ITM UC [Canetti2020] is
made. The protocol is the two-party, single-session commitment in the `fcrs`-hybrid model, with an
authenticated channel from the committer to the receiver and approximate exponent sampling
(`PrimeOrderGroupFamily.sampleExp`). The emulation theorems assume that the group descriptions
`d κ` are computable in polynomial time from the unary security parameter, a total decoder of
group descriptions, DDH for the deterministic setup `fun n => PMF.pure (d n)`, and that the inverse
of the group order is negligible. They assume nothing about the simulator or the distinguisher,
and this module gives no strict-PPT certificate for `crsCommitProtocol` itself.

## Main definitions

* `Cslib.Crypto.Protocols.UC.crsCommitSource`, `Cslib.Crypto.Protocols.UC.crsCommitTarget`: real
  and ideal `Computational.Profile`s.

## Main results

* `Cslib.Crypto.Protocols.UC.isPPT_fixedCRSRun`: the distinguisher `fixedCRSRun` on a strict-PPT
  adversary absorbed into a strict-PPT environment is uniform strict PPT.
* `Cslib.Crypto.Protocols.UC.crsCommitSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.crsCommitSource_tests_dummy`: the dummy adversary and every strict-PPT
  environment are admitted by `crsCommitSource`.
* `Cslib.Crypto.Protocols.UC.crsCommit_emulatesOn_admissible_of_ddh`: `crsCommitProtocol` realizes
  `fcom` in the sense of `Computational.EmulatesOn`, for all four corruption sets, under DDH and
  growth of the group order.
* `Cslib.Crypto.Protocols.UC.crsCommitWitness_of_ddh`,
  `Cslib.Crypto.Protocols.UC.crsCommitDummyWitness_of_ddh`: the designated witnesses, for an
  eligible adversary with the composed simulator and for the dummy adversary with `crsCommitSim`.

## Implementation notes

The certificate of `fixedCRSRun` presents the fixed-CRS execution as one machine family that
reads its challenge (the group description and the CRS triple) from an import port, as
`isPPT_dhSampledDistinguisher` does for the Diffie-Hellman key exchange. Its states are presented
by flat records of Boolean flags and messages, on which one activation is an explicit
polynomial-time function of the request, the record and one sampled exponent; the encoded state
grows by a polynomial in the reply bound and by the length of a delivered commitment.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: the ideal
  functionalities for commitments and for a common reference string.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5, Attack Game 10.6 (DDH).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

open CRSCommitmentInternal

/-! ### The challenge port and the challenge machine -/

/-- A fixed-CRS challenge: the group description and the CRS word triple. -/
private structure CRSChallenge (F : PrimeOrderGroupFamily) : Type where
  desc : F.Desc
  crs : CRSTriple

/-- The import port that answers its single query with a challenge. -/
private abbrev CRSChallengePort (F : PrimeOrderGroupFamily) : Unit → Type :=
  fun _ => CRSChallenge F

/-- Binary encoding of a `CRSChallenge`: the group description under the description encoding of
the family, framed, and the triple under `encCRSTriple`, unframed. -/
private enc_structure encCRSChallenge (F : PrimeOrderGroupFamily) : CRSChallenge F where
  desc : F.encDesc, crs : encCRSTriple

/-- Total decoder of challenges, from a total decoder of group descriptions. -/
private def crsChallengeDecoder (F : PrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc) :
    Decoder (encCRSChallenge F) :=
  (Decoder.pair descDecoder crsTripleDecoder).map
    (fun p => { desc := p.1, crs := p.2 }) (fun ch => (ch.desc, ch.crs))
    (fun _ => rfl) (fun _ => rfl)

/-- Word interface of the challenge port: the empty request word and the encoded challenge. -/
private def crsChallengeWire (F : PrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc) :
    WordInterface (CRSChallengePort F) :=
  WordInterface.net
    { query := encUnit
      queryDecoder := Decoder.unit
      reply := encCRSChallenge F
      replyDecoder := crsChallengeDecoder F descDecoder }

/-- The fixed-CRS execution machine that reads its challenge through an import port: each
activation asks for the challenge and then performs the closed activation of `fixedCRSMachine` at
that challenge. -/
private noncomputable def fixedCRSChallenge (F : PrimeOrderGroupFamily) (κ : ℕ)
    (C : Finset (Fin 2)) : Machine (CRSChallengePort F) CRSExecSpec where
  State := CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState
  init := pure (.idle, .waiting)
  handle q st := do
    let ch ← ProbOracleComp.query (spec := CRSChallengePort F) ()
    ProbOracleComp.sample
      (Machine.closeProgram (((fixedCRSMachine F ch.desc ch.crs κ C).handle q).run st))

/-- Two machines with the same state type, one importing an interface answered by the oracle `O`
and one closed, run every program alike once their activations agree. -/
private theorem run_runFrom_eq_closeProgram {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {σ α : Type} (O : (q : ιI) → ProbComp (I q)) (init₁ init₂ : ProbComp σ)
    (h₁ : (q : ιE) → StateT σ (ProbOracleComp I) (E q))
    (h₂ : (q : ιE) → StateT σ (ProbOracleComp OracleSpec.empty) (E q))
    (hh : ∀ q s, ((h₁ q).run s).run O = Machine.closeProgram ((h₂ q).run s))
    (prog : ProbOracleComp E α) (s : σ) :
    ((Machine.mk σ init₁ h₁).runFrom prog s).run O =
      Machine.closeProgram ((Machine.mk σ init₂ h₂).runFrom prog s) := by
  induction prog using OracleComp.induction generalizing s with
  | pure a => rfl
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    rw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_call, Machine.runFrom_call,
      ProbOracleComp.run_bind, Machine.closeProgram_bind]
    cases q with
    | inl k =>
      simp only [Machine.handler, OracleComp.sumHandler, StateT.run_lift, bind_assoc, pure_bind,
        ProbOracleComp.run_bind, ProbOracleComp.run_sample, Machine.closeProgram_bind,
        Machine.closeProgram_sample, ProbOracleComp.run_pure, Machine.closeProgram_pure]
      exact congrArg (fun f => ProbComp.unifFin k >>= f) (funext fun a => ih a s)
    | inr q =>
      simp only [Machine.handler, OracleComp.sumHandler]
      rw [hh q s]
      exact congrArg (fun f => _ >>= f) (funext fun x => ih x.1 x.2)

/-- Linking a program against a machine and answering its imports with `O` is running the program
against a closed machine with the same initial state and agreeing activations. -/
private theorem run_link_eq_run {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {σ α : Type} (O : (q : ιI) → ProbComp (I q)) (init : ProbComp σ)
    (h₁ : (q : ιE) → StateT σ (ProbOracleComp I) (E q))
    (h₂ : (q : ιE) → StateT σ (ProbOracleComp OracleSpec.empty) (E q))
    (hh : ∀ q s, ((h₁ q).run s).run O = Machine.closeProgram ((h₂ q).run s))
    (prog : ProbOracleComp E α) :
    ((Machine.mk σ init h₁).link prog).run O = (Machine.mk σ init h₂).run prog := by
  simp only [Machine.run, Machine.link, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_map, Machine.closeProgram_bind, Machine.closeProgram_sample,
    Machine.closeProgram_map, run_runFrom_eq_closeProgram O init init h₁ h₂ hh]

/-- Answering the challenge port with a constant challenge turns the linked challenge machine into
the closed fixed-CRS execution at that challenge. -/
private theorem run_link_fixedCRSChallenge (F : PrimeOrderGroupFamily) (κ : ℕ)
    (C : Finset (Fin 2)) (ch : CRSChallenge F) {α : Type} (prog : ProbOracleComp CRSExecSpec α) :
    ((fixedCRSChallenge F κ C).link prog).run (fun _ => pure ch) =
      (fixedCRSMachine F ch.desc ch.crs κ C).run prog :=
  run_link_eq_run (σ := CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState)
    (fun _ => pure ch) (pure (CommitterState.idle, CRSReceiverState.waiting))
    (fixedCRSChallenge F κ C).handle (fixedCRSMachine F ch.desc ch.crs κ C).handle
    (fun q s => by
      simp only [fixedCRSChallenge, StateT.run, ProbOracleComp.run_bind, ProbOracleComp.run_query,
        ProbOracleComp.run_sample, pure_bind]) prog

/-- Lowering a program to the challenge wire and answering with the encoded challenge, read in
full, is answering the typed port with the challenge. -/
private theorem run_lowerWith_crsChallenge (F : PrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} (K : ProbOracleComp (CRSChallengePort F) α)
    (ch : CRSChallenge F) :
    (K.lowerWith (crsChallengeWire F descDecoder) (encCRSChallenge F ch).length).run
        (fun _ => pure (encCRSChallenge F ch)) = K.run (fun _ => pure ch) := by
  rw [ProbOracleComp.lowerWith, ProbOracleComp.run_simulate]
  refine congrArg K.run (funext fun _ => ?_)
  unfold WordInterface.lowerQuery
  rw [ProbOracleComp.run_map, ProbOracleComp.run_map, ProbOracleComp.run_query]
  simp only [crsChallengeWire, WordInterface.net, map_pure, List.take_length,
    (crsChallengeDecoder F descDecoder).decode_enc]

/-! ### Flat states and the pure activation on them -/

/-- Flat record presenting a state of the fixed-CRS machines: whether the committer has committed
(`sent`) and opened (`opened`), with its commitment and opening; whether the receiver holds a
commitment (`got`) or has accepted an opening (`done`), with that commitment and the opened bit.
Fields that the state does not determine hold fixed defaults. -/
private structure FixedCRSFlat : Type where
  sent : Bool
  opened : Bool
  msg : CRSCommitMsg
  opening : CRSOpenMsg
  got : Bool
  done : Bool
  recMsg : CRSCommitMsg
  bit : Bool

/-- Binary encoding of a `FixedCRSFlat` in declaration field order: the one-bit words `[sent]` and
`[opened]` framed, `encCRSCommitMsg msg` framed, `encCRSOpenMsg opening` framed (its exponent in
binary), the one-bit words `[got]` and `[done]` framed, `encCRSCommitMsg recMsg` framed, and the
one-bit word `[bit]` unframed. -/
private enc_structure encFixedCRSFlat : FixedCRSFlat where
  sent : encBool, opened : encBool, msg : encCRSCommitMsg, opening : encCRSOpenMsg,
  got : encBool, done : encBool, recMsg : encCRSCommitMsg, bit : encBool

/-- Total decoder of flat records. -/
private def fixedCRSFlatDecoder : Decoder encFixedCRSFlat :=
  (Decoder.pair Decoder.bool (Decoder.pair Decoder.bool (Decoder.pair crsCommitMsgDecoder
    (Decoder.pair crsOpenMsgDecoder (Decoder.pair Decoder.bool (Decoder.pair Decoder.bool
      (Decoder.pair crsCommitMsgDecoder Decoder.bool))))))).map
    (fun (sent, opened, msg, opening, got, done, recMsg, bit) =>
      { sent := sent, opened := opened, msg := msg, opening := opening, got := got, done := done,
        recMsg := recMsg, bit := bit })
    (fun f => (f.sent, f.opened, f.msg, f.opening, f.got, f.done, f.recMsg, f.bit))
    (fun _ => rfl) (fun _ => rfl)

/-- The encoded length of a flat record in terms of its three messages. -/
private theorem length_encFixedCRSFlat (g : FixedCRSFlat) :
    (encFixedCRSFlat g).length = 2 * (encCRSCommitMsg g.msg).length +
      2 * (encCRSOpenMsg g.opening).length + 2 * (encCRSCommitMsg g.recMsg).length + 16 := by
  simp only [encFixedCRSFlat_apply, encFixedCRSFlatFields, length_encProd, encBool_apply,
    List.length_singleton]
  omega

/-- The flat record of a state. -/
private def FixedCRSFlat.ofState
    (s : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) : FixedCRSFlat :=
  { sent := match s.1 with | .idle => false | _ => true
    opened := match s.1 with | .opened _ _ => true | _ => false
    msg := match s.1 with | .idle => ⟨[], []⟩ | .committed c _ | .opened c _ => c
    opening := match s.1 with | .idle => ⟨false, 0⟩ | .committed _ o | .opened _ o => o
    got := match s.2 with | .committed _ => true | _ => false
    done := match s.2 with | .opened _ => true | _ => false
    recMsg := match s.2 with | .committed c => c | _ => ⟨[], []⟩
    bit := match s.2 with | .opened b => b | _ => false }

/-- The state that a flat record presents. -/
private def FixedCRSFlat.toState (f : FixedCRSFlat) :
    CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState :=
  (if f.sent then (if f.opened then .opened f.msg f.opening else .committed f.msg f.opening)
    else .idle,
    if f.done then .opened f.bit else if f.got then .committed f.recMsg else .waiting)

/-- A state is recovered from its flat record. -/
private theorem FixedCRSFlat.toState_ofState
    (s : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) :
    (FixedCRSFlat.ofState s).toState = s := by
  rcases s with ⟨_ | _ | _, _ | _ | _⟩ <;> rfl

/-- The record of the state that a record presents: fields that the state does not determine are
reset to their defaults. -/
private def FixedCRSFlat.norm (f : FixedCRSFlat) : FixedCRSFlat :=
  { sent := f.sent
    opened := f.sent && f.opened
    msg := if f.sent then f.msg else ⟨[], []⟩
    opening := if f.sent then f.opening else ⟨false, 0⟩
    got := !f.done && f.got
    done := f.done
    recMsg := if !f.done && f.got then f.recMsg else ⟨[], []⟩
    bit := if f.done then f.bit else false }

/-- The flat record of the state that a record presents is the record with its undetermined
fields reset. -/
private theorem FixedCRSFlat.ofState_toState (f : FixedCRSFlat) :
    FixedCRSFlat.ofState f.toState = f.norm := by
  rcases f with ⟨_ | _, _ | _, m, o, _ | _, _ | _, rm, b⟩ <;> rfl

/-- Word codec of the states of the fixed-CRS machines through their flat records. -/
private def fixedCRSCodec :
    WordCodec (CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) where
  enc := ⟨fun s => encFixedCRSFlat (.ofState s), fun s t h => by
    have h' := congrArg FixedCRSFlat.toState (encFixedCRSFlat.injective h)
    rwa [FixedCRSFlat.toState_ofState, FixedCRSFlat.toState_ofState] at h'⟩
  decode w := (fixedCRSFlatDecoder.decode w).toState
  decode_enc s := by
    change (fixedCRSFlatDecoder.decode (encFixedCRSFlat (.ofState s))).toState = s
    rw [fixedCRSFlatDecoder.decode_enc, FixedCRSFlat.toState_ofState]

/-- Mapping a constant function over a distribution gives a point mass. -/
private theorem pmf_map_fun_const {α β : Type} (p : PMF α) (b : β) :
    p.map (fun _ => b) = PMF.pure b :=
  PMF.map_const p b

/-- Reply word of the party port after one activation. -/
private def partyReplyWord (C : Finset (Fin 2)) (iq : Fin 2 × CommitmentInput)
    (got done bit : Bool) : List Bool :=
  fcomPartyPort.reply
    (if iq.1 ∈ C ∨ iq.1 = 0 then none
      else match iq.2 with
        | .query => if done then some (.opened bit) else if got then some .receipt else none
        | _ => none)

/-- Whether a party request makes the honest committer commit. -/
private def commitNow (C : Finset (Fin 2)) (iq : Fin 2 × CommitmentInput) (sent : Bool) : Bool :=
  decide (iq.1 ∉ C ∧ iq.1 = 0) && !sent && (match iq.2 with | .commit _ => true | _ => false)

/-- Whether a party request makes the honest committer open. -/
private def openNow (C : Finset (Fin 2)) (iq : Fin 2 × CommitmentInput) (sent opened : Bool) :
    Bool :=
  decide (iq.1 ∉ C ∧ iq.1 = 0) && sent && !opened &&
    (match iq.2 with | .openCom => true | _ => false)

/-- The bit of a commit request (`false` for other requests). -/
private def commitBit : CommitmentInput → Bool
  | .commit b => b
  | _ => false

/-- One activation on the party port, on flat records, with the drawn exponent `r`: the reply word
and the next record. -/
private noncomputable def partyStep (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : CRSTriple)
    (C : Finset (Fin 2)) (iq : Fin 2 × CommitmentInput) (g : FixedCRSFlat) (r : ℕ) :
    List Bool × FixedCRSFlat :=
  (partyReplyWord C iq g.got g.done g.bit,
    { sent := g.sent || commitNow C iq g.sent
      opened := g.opened || openNow C iq g.sent g.opened
      msg := if commitNow C iq g.sent then
          dualModeCommit F desc (clampCRS (elemLenBound F desc) crs) (commitBit iq.2) r
        else g.msg
      opening := if commitNow C iq g.sent then { bit := commitBit iq.2, rand := r }
        else g.opening
      got := g.got
      done := g.done
      recMsg := g.recMsg
      bit := g.bit })

attribute [local simp] fixedCRSStepWithPMF partyStep partyReplyWord commitNow openNow commitBit
  FixedCRSFlat.ofState PMF.pure_map PMF.map_comp pmf_map_fun_const Function.comp_def in
/-- On flat records, an activation of `fixedCRSStepWithPMF` on the party port is `partyStep` at
the drawn exponent. -/
private theorem map_fixedCRSStep_party (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) (dR : PMF (ZMod (F.order desc)))
    (iq : Fin 2 × CommitmentInput)
    (st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) :
    (fixedCRSStepWithPMF F desc crs C dR (.inl iq) st).map
        (fun y => (fcomPartyPort.reply y.1, FixedCRSFlat.ofState y.2)) =
      dR.map (fun ρ => partyStep F desc crs C iq (.ofState st) ρ.val) := by
  obtain ⟨i, x⟩ := iq
  obtain ⟨cs, rs⟩ := st
  by_cases hi : i ∈ C
  · simp [*]
  · by_cases h0 : i = 0
    · subst h0
      rcases x with b | _ | _ <;> rcases cs with _ | _ | _ <;> simp [*]
    · rcases x with b | _ | _ <;> rcases rs with _ | _ | _ <;> simp [*]

/-- Case analysis on a request to the routed network port of the execution: a routed party
request, a read of the commitment (`rd false`) or of the opening (`rd true`), a delivery of a
commitment or of an opening, a CRS request of a party, and the CRS backdoor. -/
private def netQElim {β : Type} (party : β) (rd : Bool → β) (fc : CRSCommitMsg → β)
    (fo : CRSOpenMsg → β) (crsP : Fin 2 → β) (crsB : β) :
    RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ → β
  | .inl _ => party
  | .inr (.inl .readCommit) => rd false
  | .inr (.inl .readOpen) => rd true
  | .inr (.inl (.deliverCommit c)) => fc c
  | .inr (.inl (.deliverOpen o)) => fo o
  | .inr (.inr (.inl p)) => crsP p.1
  | .inr (.inr (.inr _)) => crsB

/-- Kind of a network request, in the order of the cases of `netQElim` (`1` reads the commitment
and `2` the opening). -/
private def netKind : RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ → Fin 7 :=
  netQElim 0 (fun b => if b then 2 else 1) (fun _ => 3) (fun _ => 4) (fun _ => 5) 6

/-- The commitment that a network request delivers (a fixed default for other requests). -/
private def netCommit : RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ → CRSCommitMsg :=
  netQElim ⟨[], []⟩ (fun _ => ⟨[], []⟩) id (fun _ => ⟨[], []⟩) (fun _ => ⟨[], []⟩) ⟨[], []⟩

/-- The opening that a network request delivers (a fixed default for other requests). -/
private def netOpen : RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ → CRSOpenMsg :=
  netQElim ⟨false, 0⟩ (fun _ => ⟨false, 0⟩) (fun _ => ⟨false, 0⟩) id (fun _ => ⟨false, 0⟩)
    ⟨false, 0⟩

/-- The party of a CRS request (`0` for other requests). -/
private def netParty : RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ → Fin 2 :=
  netQElim 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) id 0

/-- Typed reply to a network request of kind `k` (CRS requests come from party `i`). -/
private noncomputable def netReplyOf (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) (g : FixedCRSFlat) (i : Fin 2) :
    Fin 7 → RoutedNetR CommitmentOutput CRSCommitFullNetR
  | 0 => .inl none
  | 1 => .inr (.inl (.commitMsg (if g.sent then
      some ⟨clampWord (elemLenBound F desc) g.msg.c₁, clampWord (elemLenBound F desc) g.msg.c₂⟩
      else none)))
  | 2 => .inr (.inl (.openMsg (if g.opened then
      some ⟨g.opening.bit, g.opening.rand % F.order desc⟩ else none)))
  | 3 => .inr (.inl .ack)
  | 4 => .inr (.inl .ack)
  | 5 => .inr (.inr (.inl (if i ∈ C then some (clampCRS (elemLenBound F desc) crs) else none)))
  | 6 => .inr (.inr (.inr (clampCRS (elemLenBound F desc) crs)))

/-- Whether a network request of kind `k` makes the honest receiver record the delivered
commitment `c`. -/
private def deliverCommitNow (C : Finset (Fin 2)) (k : Fin 7) (g : FixedCRSFlat)
    (c : CRSCommitMsg) : Bool :=
  decide (k = 3) && decide ((1 : Fin 2) ∉ C) && !g.got && !g.done &&
    (decide ((0 : Fin 2) ∈ C) || (g.sent && c == g.msg))

/-- Whether a network request of kind `k` makes the honest receiver accept the delivered
opening `o`. -/
private noncomputable def deliverOpenNow (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) (k : Fin 7) (g : FixedCRSFlat) (o : CRSOpenMsg) :
    Bool :=
  decide (k = 4) && decide ((1 : Fin 2) ∉ C) && g.got &&
    (decide ((0 : Fin 2) ∈ C) || (g.opened && o == g.opening)) &&
    dualModeVerify F desc (clampCRS (elemLenBound F desc) crs) g.recMsg o

/-- One activation on the network port, on flat records: the reply word and the next record. -/
private noncomputable def netStep (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : CRSTriple)
    (C : Finset (Fin 2)) (nq : RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
    (g : FixedCRSFlat) : List Bool × FixedCRSFlat :=
  (crsCommitRealNetPort.reply (netReplyOf F desc crs C g (netParty nq) (netKind nq)),
    { sent := g.sent
      opened := g.opened
      msg := g.msg
      opening := g.opening
      got := (g.got || deliverCommitNow C (netKind nq) g (netCommit nq)) &&
        !deliverOpenNow F desc crs C (netKind nq) g (netOpen nq)
      done := g.done || deliverOpenNow F desc crs C (netKind nq) g (netOpen nq)
      recMsg := if deliverCommitNow C (netKind nq) g (netCommit nq) then netCommit nq
        else if deliverOpenNow F desc crs C (netKind nq) g (netOpen nq) then ⟨[], []⟩
        else g.recMsg
      bit := if deliverOpenNow F desc crs C (netKind nq) g (netOpen nq) then (netOpen nq).bit
        else g.bit })

attribute [local simp] fixedCRSStepWithPMF netStep netKind netCommit netOpen netParty netQElim
  netReplyOf deliverCommitNow deliverOpenNow FixedCRSFlat.ofState PMF.pure_map beq_eq_decide in
/-- On flat records, an activation of `fixedCRSStepWithPMF` on the network port is `netStep`. -/
private theorem map_fixedCRSStep_net (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) (dR : PMF (ZMod (F.order desc)))
    (nq : RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
    (st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) :
    (fixedCRSStepWithPMF F desc crs C dR (.inr nq) st).map
        (fun y => (crsCommitRealNetPort.reply y.1, FixedCRSFlat.ofState y.2)) =
      PMF.pure (netStep F desc crs C nq (.ofState st)) := by
  obtain ⟨cs, rs⟩ := st
  rcases nq with iq | (_ | _ | c | o) | ⟨i, ⟨⟩⟩ | ⟨⟩
  · simp
  · rcases cs with _ | _ | _ <;> simp
  · rcases cs with _ | _ | _ <;> simp
  · by_cases h1 : (1 : Fin 2) ∈ C
    · simp [*]
    · rcases rs with _ | _ | _
      · by_cases h0 : (0 : Fin 2) ∈ C
        · simp [*]
        · rcases cs with _ | ⟨c₀, o₀⟩ | ⟨c₀, o₀⟩
          · simp [*]
          · by_cases hc : c = c₀ <;> simp [*]
          · by_cases hc : c = c₀ <;> simp [*]
      · simp [*]
      · simp [*]
  · by_cases h1 : (1 : Fin 2) ∈ C
    · simp [*]
    · rcases rs with _ | c' | _
      · simp [*]
      · cases hv : dualModeVerify F desc (clampCRS (elemLenBound F desc) crs) c' o <;>
          by_cases h0 : (0 : Fin 2) ∈ C <;> rcases cs with _ | ⟨c₀, o₀⟩ | ⟨c₀, o₀⟩ <;>
          solve
          | simp [*]
          | by_cases ho : o = o₀
            · subst ho
              simp [*]
            · simp [*]
      · simp [*]
  · by_cases hi : i ∈ C <;> simp [*]
  · simp

/-- Word interface of the execution ports of the fixed-CRS machines. -/
private abbrev crsExecWire : WordInterface CRSExecSpec :=
  WordInterface.exec fcomPartyPort crsCommitRealNetPort

/-- One activation of the fixed-CRS machines on flat records, with the drawn exponent `r` (used
only when the honest committer commits): the reply word and the next record. -/
private noncomputable def flatStep (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : CRSTriple)
    (C : Finset (Fin 2)) : CRSExecQ → FixedCRSFlat → ℕ → List Bool × FixedCRSFlat
  | .inl iq, g, r => partyStep F desc crs C iq g r
  | .inr nq, g, _ => netStep F desc crs C nq g

/-- On flat records, an activation of `fixedCRSStepWithPMF` is `flatStep` at the drawn exponent. -/
private theorem map_fixedCRSStep (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : CRSTriple)
    (C : Finset (Fin 2)) (dR : PMF (ZMod (F.order desc))) (q : CRSExecQ)
    (st : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) :
    (fixedCRSStepWithPMF F desc crs C dR q st).map
        (fun y => (crsExecWire.reply q y.1, FixedCRSFlat.ofState y.2)) =
      dR.map (fun ρ => flatStep F desc crs C q (.ofState st) ρ.val) := by
  rcases q with iq | nq
  · exact map_fixedCRSStep_party F desc crs C dR iq st
  · exact (map_fixedCRSStep_net F desc crs C dR nq st).trans (pmf_map_fun_const dR _).symm

/-! ### Polynomial-time computation of the pure activation -/

/-- A case analysis `netQElim` on the request of the routed network port is computable in
polynomial time once its two payload branches are. -/
private theorem computable_netQElim {β : Type} {encOut : β ↪ List Bool} (party : β)
    (rd : Bool → β) {fc : CRSCommitMsg → β} {fo : CRSOpenMsg → β} (crsP : Fin 2 → β) (crsB : β)
    (hc : ComputableInPolyTime fc encCRSCommitMsg encOut)
    (ho : ComputableInPolyTime fo encCRSOpenMsg encOut) :
    ComputableInPolyTime (netQElim party rd fc fo crsP crsB) crsCommitRealNetPort.query encOut :=
  (computableInPolyTime_crsCommitRealNetPort_query_elim (.const party)
    (computableInPolyTime_crsCommitRawNetPort_query_elim (.of_finite rd) hc ho)
    (.of_finite fun p : Fin 2 × Unit => crsP p.1) (.const crsB)).of_enc_eq fun q => by
      rcases q with _ | (_ | _ | _ | _) | _ | _ <;> rfl

/-- Resetting the undetermined fields of a computed flat record is computable in polynomial
time. -/
private theorem computable_norm {α : Type} {enc : α ↪ List Bool} {f : α → FixedCRSFlat}
    (hf : ComputableInPolyTime f enc encFixedCRSFlat) :
    ComputableInPolyTime (fun a => (f a).norm) enc encFixedCRSFlat := by
  have hs := encFixedCRSFlat_sent_polyTime hf
  have hd := encFixedCRSFlat_done_polyTime hf
  have hg : ComputableInPolyTime (fun a => !(f a).done && (f a).got) enc encBool :=
    (ComputableInPolyTime.of_finite (fun p : Bool × Bool => !p.1 && p.2)).comp
      (hd.prod (encFixedCRSFlat_got_polyTime hf))
  exact encFixedCRSFlat_mk_polyTime hs (hs.bool_and' (encFixedCRSFlat_opened_polyTime hf))
    (hs.ite' (encFixedCRSFlat_msg_polyTime hf) (.const (⟨[], []⟩ : CRSCommitMsg)))
    (hs.ite' (encFixedCRSFlat_opening_polyTime hf) (.const (⟨false, 0⟩ : CRSOpenMsg)))
    hg hd (hg.ite' (encFixedCRSFlat_recMsg_polyTime hf) (.const (⟨[], []⟩ : CRSCommitMsg)))
    (hd.ite' (encFixedCRSFlat_bit_polyTime hf) (.const false))

/-- The words of `partyStep` are computable in polynomial time from computed arguments. -/
private theorem computable_partyStep (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {desc : α → F.Desc} {crs : α → CRSTriple} {C : α → Finset (Fin 2)}
    {iq : α → Fin 2 × CommitmentInput} {g : α → FixedCRSFlat} {r : α → ℕ}
    (hdesc : ComputableInPolyTime desc enc F.encDesc)
    (hcrs : ComputableInPolyTime crs enc encCRSTriple)
    (hC : ComputableInPolyTime C enc (encFinite (Finset (Fin 2))))
    (hiq : ComputableInPolyTime iq enc fcomPartyPort.query)
    (hg : ComputableInPolyTime g enc encFixedCRSFlat) (hr : ComputableInPolyTime r enc encNat) :
    ComputableInPolyTime
      (fun a => ((partyStep F (desc a) (crs a) (C a) (iq a) (g a) (r a)).1,
        encFixedCRSFlat (partyStep F (desc a) (crs a) (C a) (iq a) (g a) (r a)).2))
      enc (encProd encBits encBits) := by
  have := finite_commitmentInput
  have hsent := encFixedCRSFlat_sent_polyTime hg
  have hbase := hC.prod (hiq.prod hsent)
  have hcN : ComputableInPolyTime (fun a => commitNow (C a) (iq a) (g a).sent) enc encBool :=
    (ComputableInPolyTime.of_finite
      (fun t : Finset (Fin 2) × (Fin 2 × CommitmentInput) × Bool =>
        commitNow t.1 t.2.1 t.2.2)).comp hbase
  have hcb : ComputableInPolyTime (fun a => commitBit (iq a).2) enc encBool :=
    (ComputableInPolyTime.of_finite (fun p : Fin 2 × CommitmentInput => commitBit p.2)).comp hiq
  have hreply : ComputableInPolyTime
      (fun a => partyReplyWord (C a) (iq a) (g a).got (g a).done (g a).bit) enc encBits :=
    (ComputableInPolyTime.of_finite
      (fun t : Finset (Fin 2) × (Fin 2 × CommitmentInput) × Bool × Bool × Bool =>
        partyReplyWord t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)).comp
      (hC.prod (hiq.prod ((encFixedCRSFlat_got_polyTime hg).prod
        ((encFixedCRSFlat_done_polyTime hg).prod (encFixedCRSFlat_bit_polyTime hg)))))
  exact hreply.prod (encFixedCRSFlat_mk_polyTime
    ((ComputableInPolyTime.of_finite
      (fun t : Finset (Fin 2) × (Fin 2 × CommitmentInput) × Bool =>
        t.2.2 || commitNow t.1 t.2.1 t.2.2)).comp hbase)
    ((ComputableInPolyTime.of_finite
      (fun t : Finset (Fin 2) × (Fin 2 × CommitmentInput) × Bool × Bool =>
        t.2.2.2 || openNow t.1 t.2.1 t.2.2.1 t.2.2.2)).comp
      (hC.prod (hiq.prod (hsent.prod (encFixedCRSFlat_opened_polyTime hg)))))
    (hcN.ite' (computableInPolyTime_dualModeCommit F hdesc
      (computableInPolyTime_clampCRS (computableInPolyTime_elemLenBound F hdesc) hcrs) hcb hr)
      (encFixedCRSFlat_msg_polyTime hg))
    (hcN.ite' (encCRSOpenMsg_mk_polyTime hcb hr) (encFixedCRSFlat_opening_polyTime hg))
    (encFixedCRSFlat_got_polyTime hg) (encFixedCRSFlat_done_polyTime hg)
    (encFixedCRSFlat_recMsg_polyTime hg) (encFixedCRSFlat_bit_polyTime hg)).encoding_comp

/-- The reply word to a network request of a computed kind is computable in polynomial time. -/
private theorem computable_netReply (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {desc : α → F.Desc} {crs : α → CRSTriple} {C : α → Finset (Fin 2)}
    {g : α → FixedCRSFlat} {i : α → Fin 2} {k : α → Fin 7}
    (hdesc : ComputableInPolyTime desc enc F.encDesc)
    (hcrs : ComputableInPolyTime crs enc encCRSTriple)
    (hC : ComputableInPolyTime C enc (encFinite (Finset (Fin 2))))
    (hg : ComputableInPolyTime g enc encFixedCRSFlat)
    (hi : ComputableInPolyTime i enc (encFinite (Fin 2)))
    (hk : ComputableInPolyTime k enc (encFinite (Fin 7))) :
    ComputableInPolyTime (fun a => crsCommitRealNetPort.reply
      (netReplyOf F (desc a) (crs a) (C a) (g a) (i a) (k a))) enc encBits := by
  have hB := computableInPolyTime_elemLenBound F hdesc
  have hcCRS := computableInPolyTime_clampCRS hB hcrs
  have hmsg := encFixedCRSFlat_msg_polyTime hg
  have hop := encFixedCRSFlat_opening_polyTime hg
  let eCRS := encSum (encOption encCRSTriple) encCRSTriple
  have hraw {r : α → CRSCommitNetR} (hr : ComputableInPolyTime r enc crsCommitRawNetPort.reply) :
      ComputableInPolyTime (fun a => crsCommitRealNetPort.reply (.inr (.inl (r a)))) enc encBits :=
    ((ComputableInPolyTime.sumInr fcomPartyPort.reply
        (encSum crsCommitRawNetPort.reply eCRS)).comp
      ((ComputableInPolyTime.sumInl crsCommitRawNetPort.reply eCRS).comp hr)).encoding_comp
  have hcrsR {r : α → Option CRSTriple ⊕ CRSTriple} (hr : ComputableInPolyTime r enc eCRS) :
      ComputableInPolyTime (fun a => crsCommitRealNetPort.reply (.inr (.inr (r a)))) enc encBits :=
    ((ComputableInPolyTime.sumInr fcomPartyPort.reply
        (encSum crsCommitRawNetPort.reply eCRS)).comp
      ((ComputableInPolyTime.sumInr crsCommitRawNetPort.reply eCRS).comp hr)).encoding_comp
  refine ComputableInPolyTime.finite_cases
    (branch := fun c a => crsCommitRealNetPort.reply
      (netReplyOf F (desc a) (crs a) (C a) (g a) (i a) c)) hk fun c => ?_
  fin_cases c
  · exact .const (crsCommitRealNetPort.reply (.inl none))
  · exact hraw (((ComputableInPolyTime.optionSome _).comp
      ((ComputableInPolyTime.sumInl (encOption encCRSCommitMsg) (encOption encCRSOpenMsg)).comp
        ((encFixedCRSFlat_sent_polyTime hg).ite'
          ((ComputableInPolyTime.optionSome encCRSCommitMsg).comp
            (encCRSCommitMsg_mk_polyTime
              (computableInPolyTime_clampWord hB (encCRSCommitMsg_c₁_polyTime hmsg))
              (computableInPolyTime_clampWord hB (encCRSCommitMsg_c₂_polyTime hmsg))))
          (.const none)))).of_enc_eq fun _ => rfl)
  · exact hraw (((ComputableInPolyTime.optionSome _).comp
      ((ComputableInPolyTime.sumInr (encOption encCRSCommitMsg) (encOption encCRSOpenMsg)).comp
        ((encFixedCRSFlat_opened_polyTime hg).ite'
          ((ComputableInPolyTime.optionSome encCRSOpenMsg).comp
            (encCRSOpenMsg_mk_polyTime (encCRSOpenMsg_bit_polyTime hop)
              ((encCRSOpenMsg_rand_polyTime hop).binary_mod'
                (PrimeOrderGroupFamily.computableInPolyTime_order_comp hdesc))))
          (.const none)))).of_enc_eq fun _ => rfl)
  · exact .const (crsCommitRealNetPort.reply (.inr (.inl .ack)))
  · exact .const (crsCommitRealNetPort.reply (.inr (.inl .ack)))
  · exact hcrsR ((ComputableInPolyTime.sumInl (encOption encCRSTriple) encCRSTriple).comp
      (ComputableInPolyTime.ite_decide
        ((ComputableInPolyTime.of_finite
          (fun t : Fin 2 × Finset (Fin 2) => decide (t.1 ∈ t.2))).comp (hi.prod hC))
        ((ComputableInPolyTime.optionSome encCRSTriple).comp hcCRS) (.const none)))
  · exact hcrsR ((ComputableInPolyTime.sumInr (encOption encCRSTriple) encCRSTriple).comp hcCRS)

/-- The words of `netStep` are computable in polynomial time from computed arguments. -/
private theorem computable_netStep (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {desc : α → F.Desc} {crs : α → CRSTriple} {C : α → Finset (Fin 2)}
    {nq : α → RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ} {g : α → FixedCRSFlat}
    (hdesc : ComputableInPolyTime desc enc F.encDesc)
    (hcrs : ComputableInPolyTime crs enc encCRSTriple)
    (hC : ComputableInPolyTime C enc (encFinite (Finset (Fin 2))))
    (hnq : ComputableInPolyTime nq enc crsCommitRealNetPort.query)
    (hg : ComputableInPolyTime g enc encFixedCRSFlat) :
    ComputableInPolyTime
      (fun a => ((netStep F (desc a) (crs a) (C a) (nq a) (g a)).1,
        encFixedCRSFlat (netStep F (desc a) (crs a) (C a) (nq a) (g a)).2))
      enc (encProd encBits encBits) := by
  have hk : ComputableInPolyTime (fun a => netKind (nq a)) enc (encFinite (Fin 7)) :=
    (computable_netQElim (0 : Fin 7) _ _ 6 (.const 3) (.const 4)).comp hnq
  have hc : ComputableInPolyTime (fun a => netCommit (nq a)) enc encCRSCommitMsg :=
    (computable_netQElim (⟨[], []⟩ : CRSCommitMsg) _ _ _ .id' (.const _)).comp hnq
  have ho : ComputableInPolyTime (fun a => netOpen (nq a)) enc encCRSOpenMsg :=
    (computable_netQElim (⟨false, 0⟩ : CRSOpenMsg) _ _ _ (.const _) .id').comp hnq
  have hi : ComputableInPolyTime (fun a => netParty (nq a)) enc (encFinite (Fin 2)) :=
    (computable_netQElim (0 : Fin 2) _ _ 0 (.const 0) (.const 0)).comp hnq
  have hgot := encFixedCRSFlat_got_polyTime hg
  have hdone := encFixedCRSFlat_done_polyTime hg
  have hrec := encFixedCRSFlat_recMsg_polyTime hg
  have hdc : ComputableInPolyTime
      (fun a => deliverCommitNow (C a) (netKind (nq a)) (g a) (netCommit (nq a))) enc encBool :=
    (ComputableInPolyTime.of_finite
      (fun t : Fin 7 × Finset (Fin 2) × Bool × Bool × Bool × Bool =>
        decide (t.1 = 3) && decide ((1 : Fin 2) ∉ t.2.1) && !t.2.2.1 && !t.2.2.2.1 &&
          (decide ((0 : Fin 2) ∈ t.2.1) || (t.2.2.2.2.1 && t.2.2.2.2.2)))).comp
      (hk.prod (hC.prod (hgot.prod (hdone.prod ((encFixedCRSFlat_sent_polyTime hg).prod
        (hc.beq (encFixedCRSFlat_msg_polyTime hg)))))))
  have hdo : ComputableInPolyTime
      (fun a => deliverOpenNow F (desc a) (crs a) (C a) (netKind (nq a)) (g a) (netOpen (nq a)))
      enc encBool :=
    (ComputableInPolyTime.of_finite
      (fun t : Fin 7 × Finset (Fin 2) × Bool × Bool × Bool × Bool =>
        decide (t.1 = 4) && decide ((1 : Fin 2) ∉ t.2.1) && t.2.2.1 &&
          (decide ((0 : Fin 2) ∈ t.2.1) || (t.2.2.2.1 && t.2.2.2.2.1)) && t.2.2.2.2.2)).comp
      (hk.prod (hC.prod (hgot.prod ((encFixedCRSFlat_opened_polyTime hg).prod
        ((ho.beq (encFixedCRSFlat_opening_polyTime hg)).prod
          (computableInPolyTime_dualModeVerify F hdesc
            (computableInPolyTime_clampCRS (computableInPolyTime_elemLenBound F hdesc) hcrs)
            hrec ho))))))
  dsimp only [netStep]
  exact (computable_netReply F hdesc hcrs hC hg hi hk).prod (encFixedCRSFlat_mk_polyTime
    (encFixedCRSFlat_sent_polyTime hg) (encFixedCRSFlat_opened_polyTime hg)
    (encFixedCRSFlat_msg_polyTime hg) (encFixedCRSFlat_opening_polyTime hg)
    ((ComputableInPolyTime.of_finite
      (fun t : Bool × Bool × Bool => (t.1 || t.2.1) && !t.2.2)).comp (hgot.prod (hdc.prod hdo)))
    (hdone.bool_or' hdo) (hdc.ite' hc (hdo.ite' (.const (⟨[], []⟩ : CRSCommitMsg)) hrec))
    (hdo.ite' (encCRSOpenMsg_bit_polyTime ho) (encFixedCRSFlat_bit_polyTime hg))).encoding_comp

/-! ### The closed activation at a challenge -/

/-- Input of a word activation: the parameters, the channel with the request word, and the state
word. -/
private abbrev CRSHandlerIn : Type := PPTParam 2 × (crsExecWire.Channel × List Bool) × List Bool

/-- The reply word and the next state word of one activation, at a challenge and a drawn
exponent. -/
private noncomputable def stepWords (F : PrimeOrderGroupFamily) (x : CRSHandlerIn)
    (ch : CRSChallenge F) (r : ℕ) : List Bool × List Bool :=
  ((flatStep F ch.desc ch.crs x.1.corrupted (crsExecWire.decodeQuery x.2.1.1 x.2.1.2)
      (fixedCRSFlatDecoder.decode x.2.2).norm (r % F.order ch.desc)).1,
    encFixedCRSFlat (flatStep F ch.desc ch.crs x.1.corrupted
      (crsExecWire.decodeQuery x.2.1.1 x.2.1.2) (fixedCRSFlatDecoder.decode x.2.2).norm
      (r % F.order ch.desc)).2)

/-- `stepWords` is computable in polynomial time in the activation input, the challenge and the
exponent. -/
private theorem computable_stepWords (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun z : (CRSHandlerIn × CRSChallenge F) × ℕ => stepWords F z.1.1 z.1.2 z.2)
      (encProd (encProd (encHandlerCall (encPPTParam 2) (encFinite crsExecWire.Channel) encBits)
        (encCRSChallenge F)) encNat) (encProd encBits encBits) := by
  let eX := encHandlerCall (encPPTParam 2) (encFinite crsExecWire.Channel) encBits
  let eY := encProd eX (encCRSChallenge F)
  have hx : ComputableInPolyTime (fun z : (CRSHandlerIn × CRSChallenge F) × ℕ => z.1.1)
      (encProd eY encNat) eX :=
    (ComputableInPolyTime.fst eX (encCRSChallenge F)).comp (ComputableInPolyTime.fst eY encNat)
  have hch : ComputableInPolyTime (fun z : (CRSHandlerIn × CRSChallenge F) × ℕ => z.1.2)
      (encProd eY encNat) (encCRSChallenge F) :=
    (ComputableInPolyTime.snd eX (encCRSChallenge F)).comp (ComputableInPolyTime.fst eY encNat)
  have hC : ComputableInPolyTime (fun x : CRSHandlerIn => x.1.corrupted) eX
      (encFinite (Finset (Fin 2))) := by
    unfold eX encHandlerCall; fun_prop
  have hchan : ComputableInPolyTime (fun x : CRSHandlerIn => x.2.1.1) eX
      (encFinite crsExecWire.Channel) := by
    unfold eX encHandlerCall; fun_prop
  have hreq : ComputableInPolyTime (fun x : CRSHandlerIn => x.2.1.2) eX encBits := by
    unfold eX encHandlerCall; fun_prop
  have hsw : ComputableInPolyTime (fun x : CRSHandlerIn => x.2.2) eX encBits := by
    unfold eX encHandlerCall; fun_prop
  have hdesc := encCRSChallenge_desc_polyTime F hch
  have hcrs := encCRSChallenge_crs_polyTime F hch
  have hg := computable_norm (fixedCRSFlatDecoder.computableInPolyTime.comp (hsw.comp hx))
  have hρ := (ComputableInPolyTime.snd eY encNat).binary_mod'
    (PrimeOrderGroupFamily.computableInPolyTime_order_comp hdesc)
  refine ComputableInPolyTime.finite_cases
    (tag := fun z : (CRSHandlerIn × CRSChallenge F) × ℕ => z.1.1.2.1.1)
    (branch := fun c (z : (CRSHandlerIn × CRSChallenge F) × ℕ) =>
      ((flatStep F z.1.2.desc z.1.2.crs z.1.1.1.corrupted
          (crsExecWire.decodeQuery c z.1.1.2.1.2) (fixedCRSFlatDecoder.decode z.1.1.2.2).norm
          (z.2 % F.order z.1.2.desc)).1,
        encFixedCRSFlat (flatStep F z.1.2.desc z.1.2.crs z.1.1.1.corrupted
          (crsExecWire.decodeQuery c z.1.1.2.1.2) (fixedCRSFlatDecoder.decode z.1.1.2.2).norm
          (z.2 % F.order z.1.2.desc)).2))
    (hchan.comp hx) fun c => ?_
  rcases c with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · exact computable_partyStep F hdesc hcrs (hC.comp hx)
      (fcomPartyPort.queryDecoder.computableInPolyTime.comp (hreq.comp hx)) hg hρ
  · exact computable_netStep F hdesc hcrs (hC.comp hx)
      (crsCommitRealNetPort.queryDecoder.computableInPolyTime.comp (hreq.comp hx)) hg

/-- The closed activation of `fixedCRSMachine` at a challenge, on words: the encoded reply and the
encoded next state. -/
private noncomputable def closedStep (F : PrimeOrderGroupFamily) (x : CRSHandlerIn)
    (ch : CRSChallenge F) : ProbComp (List Bool × List Bool) :=
  (fun result => (crsExecWire.reply (crsExecWire.decodeQuery x.2.1.1 x.2.1.2) result.1,
      fixedCRSCodec.enc result.2)) <$>
    Machine.closeProgram
      (((fixedCRSMachine F ch.desc ch.crs x.1.secParam x.1.corrupted).handle
        (crsExecWire.decodeQuery x.2.1.1 x.2.1.2)).run (fixedCRSCodec.decode x.2.2))

/-- The closed activation has the law of `stepWords` at a sampled exponent. -/
private theorem eval_closedStep (F : PrimeOrderGroupFamily) (x : CRSHandlerIn)
    (ch : CRSChallenge F) :
    ProbComp.eval ((fun r => stepWords F x ch r) <$> F.sampleExp x.1.secParam ch.desc) =
      ProbComp.eval (closedStep F x ch) := by
  have h := congrArg (PMF.map fun p : List Bool × FixedCRSFlat => (p.1, encFixedCRSFlat p.2))
    (map_fixedCRSStep F ch.desc ch.crs x.1.corrupted
      ((F.sampleExp x.1.secParam ch.desc).eval.map (Nat.cast : ℕ → ZMod (F.order ch.desc)))
      (crsExecWire.decodeQuery x.2.1.1 x.2.1.2) (fixedCRSFlatDecoder.decode x.2.2).toState)
  rw [← closeEval_fixedCRSMachine_eq_stepWithPMF] at h
  simp only [PMF.map_comp, Function.comp_def, ZMod.val_natCast,
    FixedCRSFlat.ofState_toState] at h
  rw [closedStep, ProbComp.eval_map, ProbComp.eval_map]
  exact h.symm.trans (PMF.map_comp _ _ _)

/-- The closed activation is uniform strict PPT in the activation input and the challenge. -/
private theorem isPPTOn_closedStep (F : PrimeOrderGroupFamily) :
    IsPPTOn (encProd (encHandlerCall (encPPTParam 2) (encFinite crsExecWire.Channel) encBits)
        (encCRSChallenge F)) (encProd encBits encBits)
      (fun y : CRSHandlerIn × CRSChallenge F => closedStep F y.1 y.2) := by
  let eX := encHandlerCall (encPPTParam 2) (encFinite crsExecWire.Channel) encBits
  have hκ : ComputableInPolyTime (fun y : CRSHandlerIn × CRSChallenge F => y.1.1.secParam)
      (encProd eX (encCRSChallenge F)) encUnary := by
    have h : ComputableInPolyTime (fun x : CRSHandlerIn => x.1.secParam) eX encUnary := by
      unfold eX encHandlerCall; fun_prop
    exact h.comp (ComputableInPolyTime.fst eX (encCRSChallenge F))
  have hdesc : ComputableInPolyTime (fun y : CRSHandlerIn × CRSChallenge F => y.2.desc)
      (encProd eX (encCRSChallenge F)) F.encDesc :=
    encCRSChallenge_desc_polyTime F (ComputableInPolyTime.snd eX (encCRSChallenge F))
  exact ((F.isPPTOn_sampleExp hκ hdesc).map_with
    (f := fun y r => stepWords F y.1 y.2 r) (computable_stepWords F)).congr
    fun y => eval_closedStep F y.1 y.2

/-- One lowered word activation of the challenge machine is uniform strict oracle PPT. -/
private theorem fixedCRSChallenge_handle (F : PrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite crsExecWire.Channel) encBits)
      (encProd encBits encBits)
      (fun x : CRSHandlerIn => wordHandle (fixedCRSChallenge F) (crsChallengeWire F descDecoder)
        crsExecWire (fun _ _ => fixedCRSCodec) x.1 x.2.1 x.2.2) := by
  let eX := encHandlerCall (encPPTParam 2) (encFinite crsExecWire.Channel) encBits
  have hrb : ComputableInPolyTime (fun x : CRSHandlerIn => x.1.replyBound) eX encUnary := by
    unfold eX encHandlerCall; fun_prop
  let getCh (x : CRSHandlerIn) : WordOracleComp Unit (CRSChallenge F) :=
    (crsChallengeDecoder F descDecoder).decode <$>
      (List.take x.1.replyBound <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), encUnit ()))
  have hgetCh : IsOraclePPTOn eX (encCRSChallenge F) getCh :=
    (IsOraclePPTOn.query_take () (.const (encUnit ())) hrb).map
      (crsChallengeDecoder F descDecoder).computableInPolyTime
  refine (hgetCh.bind_with (second := fun x ch => ProbOracleComp.sample (closedStep F x ch))
    (isPPTOn_closedStep F).isOraclePPTOn).congr fun x _ o t => ?_
  apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
  simp only [getCh, wordHandle, closedStep, fixedCRSChallenge, StateT.run,
    ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_sample, WordInterface.lowerQuery, crsChallengeWire,
    WordInterface.net, ProbOracleComp.sample_map]
  rfl

/-! ### Sizes of an activation and the certificate of the challenge machine -/

/-- Every reply to a network request carries only clamped words and reduced exponents. -/
private theorem crsCommitReplyFits_netReplyOf (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) (g : FixedCRSFlat) (i : Fin 2) (k : Fin 7) :
    CRSCommitReplyFits (elemLenBound F desc) (encNat (F.order desc)).length
      (netReplyOf F desc crs C g i k) := by
  have hcrs := length_clampCRS_le (elemLenBound F desc) crs
  match k with
  | 0 => trivial
  | 1 =>
    simp only [netReplyOf]
    split_ifs
    · exact ⟨length_clampWord_le _ _, length_clampWord_le _ _⟩
    · trivial
  | 2 =>
    simp only [netReplyOf]
    split_ifs
    · exact length_encNat_mod_le _ (F.prime_order desc).pos
    · trivial
  | 3 => trivial
  | 4 => trivial
  | 5 =>
    simp only [netReplyOf]
    split_ifs
    · exact hcrs
    · trivial
  | 6 => exact hcrs

/-- The reply word of an activation on flat records has length linear in `elemLenBound` and in
the length of the binary word of the group order. -/
private theorem length_flatStep_fst_le (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) (q : CRSExecQ) (g : FixedCRSFlat) (r : ℕ) :
    (flatStep F desc crs C q g r).1.length ≤
      5 * elemLenBound F desc + (encNat (F.order desc)).length + 8 := by
  rcases q with iq | nq
  · exact (length_fcomPartyPort_reply_le _).trans (by omega)
  · exact length_crsCommitRealNetPort_reply_le (crsCommitReplyFits_netReplyOf F desc crs C g _ _)

/-- The commitment that a request to the execution delivers (a fixed default for other
requests). -/
private def execCommit : CRSExecQ → CRSCommitMsg
  | .inl _ => ⟨[], []⟩
  | .inr nq => netCommit nq

/-- An activation on flat records at a reduced exponent grows the encoded record by at most twice
a bound `K` on commitments, twice the binary word of the group order, twice the delivered
commitment, and a constant. -/
private theorem length_enc_flatStep_snd_le (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) (q : CRSExecQ) (g : FixedCRSFlat) (r : ℕ) {K : ℕ}
    (hK : ∀ b, (encCRSCommitMsg (dualModeCommit F desc (clampCRS (elemLenBound F desc) crs) b
      (r % F.order desc))).length ≤ K) :
    (encFixedCRSFlat (flatStep F desc crs C q g (r % F.order desc)).2).length ≤
      (encFixedCRSFlat g).length + 2 * K + 2 * (encNat (F.order desc)).length +
        2 * (encCRSCommitMsg (execCommit q)).length + 6 := by
  rcases q with iq | nq
  · have hr := length_encNat_mod_le r (F.prime_order desc).pos
    have hk := hK (commitBit iq.2)
    simp only [flatStep, partyStep, length_encFixedCRSFlat]
    split_ifs
    · simp only [length_encCRSOpenMsg]
      omega
    · omega
  · simp only [flatStep, netStep, execCommit, length_encFixedCRSFlat]
    split_ifs <;> simp only [length_encCRSCommitMsg, List.length_nil] <;> omega

/-- Size bound `n` at a challenge: on `elemLenBound`, on the binary word of the group order, and
on every commitment under the clamped CRS with a reduced exponent. -/
private abbrev ChallengeSizes (F : PrimeOrderGroupFamily) (ch : CRSChallenge F) (n : ℕ) : Prop :=
  elemLenBound F ch.desc ≤ n ∧ (encNat (F.order ch.desc)).length ≤ n ∧
    ∀ b r, (encCRSCommitMsg (dualModeCommit F ch.desc
      (clampCRS (elemLenBound F ch.desc) ch.crs) b (r % F.order ch.desc))).length ≤ n

/-- A challenge decoded from a reply word truncated to `p.replyBound` bits has sizes polynomial
in the encoded parameter. -/
private theorem exists_challengeSizes (F : PrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    ∃ bound : PPTParam 2 → ℕ, PolyBounded (fun p => (encPPTParam 2 p).length) bound ∧
      ∀ (p : PPTParam 2) (w : List Bool), ChallengeSizes F
        ((crsChallengeDecoder F descDecoder).decode (w.take p.replyBound)) (bound p) := by
  obtain ⟨c, k, hc⟩ := (crsChallengeDecoder F descDecoder).computableInPolyTime
    |>.polyBounded_length.exists_le
  obtain ⟨c₁, k₁, h₁⟩ := exists_length_dualModeCommit_clampCRS_le F
  obtain ⟨c₂, k₂, h₂⟩ := F.computableInPolyTime_order.polyBounded_length.exists_le
  have hrb : PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length) (·.replyBound) :=
    .of_forall_le 1 1 fun p => by
      have h := encPPTParam_replyBound_length_le 2 p
      simp only [encUnary_apply, List.length_replicate] at h
      simp only [pow_one, one_mul]
      omega
  have hD := ((PolyBounded.const c).mul ((hrb.add (PolyBounded.const 1)).pow k)).add
    (PolyBounded.const 1)
  refine ⟨fun p => F.exists_length_encode_le.choose *
        (c * (p.replyBound + 1) ^ k + 1) ^ F.exists_length_encode_le.choose_spec.choose +
      c₂ * (c * (p.replyBound + 1) ^ k + 1) ^ k₂ + c₁ * (c * (p.replyBound + 1) ^ k + 1) ^ k₁,
    (((PolyBounded.const _).mul (hD.pow _)).add ((PolyBounded.const c₂).mul (hD.pow k₂))).add
      ((PolyBounded.const c₁).mul (hD.pow k₁)), fun p w => ?_⟩
  have hlen : (F.encDesc ((crsChallengeDecoder F descDecoder).decode
      (w.take p.replyBound)).desc).length + 1 ≤ c * (p.replyBound + 1) ^ k + 1 :=
    Nat.add_le_add_right ((encCRSChallenge_desc_length_le F _).trans
      ((hc (w.take p.replyBound)).trans (Nat.mul_le_mul_left c
        (Nat.pow_le_pow_left (Nat.add_le_add_right (List.length_take_le _ _) 1) k)))) 1
  have hmono (a e : ℕ) := Nat.mul_le_mul_left a (Nat.pow_le_pow_left hlen e)
  exact ⟨(hmono _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    ((h₂ _).trans (hmono c₂ k₂)).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)),
    fun b r => ((h₁ _ _ b r).trans (hmono c₁ k₁)).trans (Nat.le_add_left _ _)⟩

/-- Every supported outcome of a lowered activation of the challenge machine is `flatStep` at a
challenge decoded from a truncated reply word and at a reduced exponent. -/
private theorem exists_flatStep_of_mem_support (F : PrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (κ : ℕ) (C : Finset (Fin 2)) (rb : ℕ) (q : CRSExecQ)
    (s : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState)
    {x : CRSExecSpec q × (CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState)}
    (hx : x ∈ OracleComp.support (ProbOracleComp.lowerWith (crsChallengeWire F descDecoder) rb
      (((fixedCRSChallenge F κ C).handle q).run s))) :
    ∃ (w : List Bool) (ch : CRSChallenge F) (r : ℕ),
      ch = (crsChallengeDecoder F descDecoder).decode (w.take rb) ∧
        (crsExecWire.reply q x.1, FixedCRSFlat.ofState x.2) =
          flatStep F ch.desc ch.crs C q (.ofState s) (r % F.order ch.desc) := by
  simp only [fixedCRSChallenge, StateT.run, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_sample,
    WordInterface.lowerQuery, crsChallengeWire, WordInterface.net] at hx
  obtain ⟨_, hch, hx'⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
  obtain ⟨_, hu, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hch
  obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hu
  change x ∈ OracleComp.support _ at hx'
  rw [ProbOracleComp.support_sample] at hx'
  generalize hch' : (crsChallengeDecoder F descDecoder).decode (List.take rb w) = ch at hx'
  have hx2 : x ∈ (fixedCRSStepWithPMF F ch.desc ch.crs C
      ((F.sampleExp κ ch.desc).eval.map (Nat.cast : ℕ → ZMod (F.order ch.desc))) q s).support := by
    rw [← closeEval_fixedCRSMachine_eq_stepWithPMF]
    exact hx'
  have hmap := (PMF.mem_support_map_iff
    (fun y : CRSExecSpec q × (CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) =>
      (crsExecWire.reply q y.1, FixedCRSFlat.ofState y.2)) _ _).mpr ⟨x, hx2, rfl⟩
  rw [map_fixedCRSStep] at hmap
  obtain ⟨ρ, -, hρ⟩ := (PMF.mem_support_map_iff _ _ _).mp hmap
  have : NeZero (F.order ch.desc) := ⟨(F.prime_order ch.desc).pos.ne'⟩
  exact ⟨w, ch, ρ.val, hch'.symm, by rw [Nat.mod_eq_of_lt (ZMod.val_lt ρ)]; exact hρ.symm⟩

/-- Reply words and the growth of encoded states of the challenge machine are bounded by a
polynomial in the encoded parameter, up to twice the delivered commitment. -/
private theorem exists_fixedCRSChallenge_bound (F : PrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    ∃ bound : PPTParam 2 → ℕ, PolyBounded (fun p => (encPPTParam 2 p).length) bound ∧
      ∀ (p : PPTParam 2) (q : CRSExecQ)
        (s : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState),
        ∀ x ∈ OracleComp.support (ProbOracleComp.lowerWith (crsChallengeWire F descDecoder)
            p.replyBound (((fixedCRSChallenge F p.secParam p.corrupted).handle q).run s)),
          (crsExecWire.reply q x.1).length ≤ bound p ∧
            (encFixedCRSFlat (.ofState x.2)).length ≤ (encFixedCRSFlat (.ofState s)).length +
              bound p + 2 * (encCRSCommitMsg (execCommit q)).length := by
  obtain ⟨n, hn, hsz⟩ := exists_challengeSizes F descDecoder
  refine ⟨fun p => 6 * n p + 8, ((PolyBounded.const 6).mul hn).add (.const 8),
    fun p q s x hx => ?_⟩
  obtain ⟨w, ch, r, hch, hstep⟩ := exists_flatStep_of_mem_support F descDecoder _ _ _ q s hx
  obtain ⟨hB, hL, hK⟩ : ChallengeSizes F ch (n p) := hch ▸ hsz p w
  have h1 := length_flatStep_fst_le F ch.desc ch.crs p.corrupted q (.ofState s)
    (r % F.order ch.desc)
  have h2 := length_enc_flatStep_snd_le F ch.desc ch.crs p.corrupted q (.ofState s) r
    (fun b => hK b r)
  rw [← hstep] at h1 h2
  refine ⟨?_, ?_⟩
  · change _ ≤ 6 * n p + 8
    exact h1.trans (by omega)
  · change _ ≤ _ + (6 * n p + 8) + _
    exact h2.trans (by omega)

/-- The commitment delivered by a decoded request is at most one bit longer than the request
word. -/
private theorem length_execCommit_decodeQuery_le (c : crsExecWire.Channel) (req : List Bool) :
    (encCRSCommitMsg (execCommit (crsExecWire.decodeQuery c req))).length ≤ req.length + 1 := by
  rcases c with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · change (encCRSCommitMsg ⟨[], []⟩).length ≤ _
    simp only [length_encCRSCommitMsg, List.length_nil]
    omega
  · change (encCRSCommitMsg (netCommit (crsCommitRealNetPort.queryDecoder.decode req))).length ≤ _
    generalize hq : crsCommitRealNetPort.queryDecoder.decode req = nq
    rcases nq with _ | (_ | _ | c | _) | _ | _ <;>
      first
      | exact (length_deliverCommit_le_of_decode_crsCommitRealNetPort req _ hq).trans
          (Nat.le_succ _)
      | (simp only [netCommit, netQElim, length_encCRSCommitMsg, List.length_nil]; omega)

/-- The challenge machine is strict PPT over the challenge wire. -/
private theorem fixedCRSChallenge_isPPT (F : PrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    Machine.IsPPTFamily (fixedCRSChallenge F) (crsChallengeWire F descDecoder) crsExecWire := by
  obtain ⟨bound, hbound, hb⟩ := exists_fixedCRSChallenge_bound F descDecoder
  refine ⟨{
    codec := fun _ _ => fixedCRSCodec
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
      (encFixedCRSFlat (.ofState (.idle, .waiting)))).isPPTOn
    handle := fixedCRSChallenge_handle F descDecoder
    normalize := ((computable_norm fixedCRSFlatDecoder.computableInPolyTime).encoding_comp.comp
      (ComputableInPolyTime.snd (encPPTParam 2) encBits)).of_enc_eq fun _ =>
        congrArg encFixedCRSFlat (FixedCRSFlat.ofState_toState _)
    growth := fun p req => bound p + 2 * (req.length + 1)
    growth_poly := (hbound.comp (g := Prod.fst) (PolyBounded.self.mono fun pair => by
        simp only [length_encProd]; omega)).add ((PolyBounded.const 2).mul
      ((PolyBounded.self.mono fun pair => by
        simp only [length_encProd, encBits_apply]; omega).add (.const 1)))
    preserve := fun p request s result hres => ?_ }⟩
  unfold wordHandle at hres
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
  have h := (hb p _ _ y hy).2
  beta_reduce at h
  have hs : (encFixedCRSFlat (.ofState (fixedCRSCodec.decode (fixedCRSCodec.enc s)))).length =
      (encFixedCRSFlat (.ofState s)).length :=
    congrArg (fun t => (encFixedCRSFlat (.ofState t)).length) (fixedCRSCodec.decode_enc s)
  have hreq := length_execCommit_decodeQuery_le request.1 request.2
  change (encFixedCRSFlat (.ofState y.2)).length ≤
    (encFixedCRSFlat (.ofState s)).length + (bound p + 2 * (request.2.length + 1))
  omega

/-- The replies of the challenge machine are polynomially bounded. -/
private theorem fixedCRSChallenge_isReplyBounded (F : PrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    Machine.IsReplyBounded (fixedCRSChallenge F) (crsChallengeWire F descDecoder) crsExecWire := by
  obtain ⟨bound, hbound, hb⟩ := exists_fixedCRSChallenge_bound F descDecoder
  exact ⟨bound, hbound, fun p q s x hx => (hb p q s x hx).1⟩

/-! ### The strict-PPT certificate of the distinguisher -/

/-- The challenge that a DDH input presents to the fixed-CRS execution. -/
private def ddhChallenge (F : PrimeOrderGroupFamily) (x : F.DDHInput) : CRSChallenge F :=
  { desc := x.groupParameters
    crs := { h := F.encode x.groupParameters x.leftPublic
             u := F.encode x.groupParameters x.rightPublic
             v := F.encode x.groupParameters x.candidateShared } }

/-- The encoded challenge of a DDH input is computable in polynomial time. -/
private theorem computable_enc_ddhChallenge (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun x : F.DDHInput => encCRSChallenge F (ddhChallenge F x))
      F.encDDHInput encBits :=
  (encCRSChallenge_mk_polyTime F (F.encDDHInput_groupParameters_polyTime .id')
    (encCRSTriple_mk_polyTime (F.encDDHInput_leftPublic_polyTime .id')
      (F.encDDHInput_rightPublic_polyTime .id')
      (F.encDDHInput_candidateShared_polyTime .id'))).encoding_comp

/-- A strict oracle-PPT context over the challenge wire, run against the constant challenge of a
DDH input, is strict PPT in the DDH input and the auxiliary word. -/
private theorem isPPTOn_run_ddhChallenge (F : PrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc)
    {K : ℕ → List Bool → ProbOracleComp (CRSChallengePort F) Bool}
    (hK : IsOraclePPTOn (Operation := Unit) encEnvParam encBool fun e : EnvParam =>
      ProbOracleComp.lowerWith (crsChallengeWire F descDecoder) e.replyBound
        (K e.secParam e.aux)) :
    IsPPTOn (encProd F.encDDHInput encBits) encBool
      (fun a : F.DDHInput × List Bool =>
        (K a.1.secParam a.2).run (fun _ => pure (ddhChallenge F a.1))) := by
  let pairEnc := encProd F.encDDHInput encBits
  let word (a : F.DDHInput × List Bool) : List Bool := encCRSChallenge F (ddhChallenge F a.1)
  have hword : ComputableInPolyTime word pairEnc encBits :=
    (computable_enc_ddhChallenge F).comp (ComputableInPolyTime.fst F.encDDHInput encBits)
  have hlen : ComputableInPolyTime (fun a => (word a).length) pairEnc encUnary :=
    ComputableInPolyTime.length_bits.comp hword
  let prepare (a : F.DDHInput × List Bool) : EnvParam := ⟨a.1.secParam, (word a).length, a.2⟩
  have hprep : ComputableInPolyTime prepare pairEnc encEnvParam := by
    have hk := (F.encDDHInput_secParam_polyTime .id').comp
      (ComputableInPolyTime.fst F.encDDHInput encBits)
    have hz := ComputableInPolyTime.snd F.encDDHInput encBits
    unfold prepare
    fun_prop
  let O (a : F.DDHInput × List Bool) (_ : Unit × List Bool) : StateT Unit ProbComp (List Bool) :=
    StateT.lift (pure (word a))
  let hEnc := encHandlerCall pairEnc (encFinite Unit) encUnit
  have ho : IsPPTOn hEnc (encProd encBits encUnit)
      (fun p : (F.DDHInput × List Bool) × (Unit × List Bool) × Unit => O p.1 p.2.1 p.2.2) := by
    have hproj : ComputableInPolyTime
        (fun p : (F.DDHInput × List Bool) × (Unit × List Bool) × Unit => p.1) hEnc pairEnc := by
      unfold hEnc encHandlerCall; fun_prop
    exact ((hword.comp hproj).prod (.const ())).isPPTOn
  have hrun := hK.isPPTOn_runState (oracle := O) (initial := fun _ => ())
    (resources := fun a _ => (word a).length)
    hprep ho (.const ()) (fun _ _ => True) (fun _ => trivial)
    (hlen.comp (ComputableInPolyTime.fst pairEnc encBits))
    (fun a _ s _ y hy => by
      change y ∈ (pure (word a, s) : PMF (List Bool × Unit)).support at hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      exact ⟨trivial, le_rfl, Nat.le_add_right _ _⟩)
  refine (hrun.map (ComputableInPolyTime.fst encBool encUnit)).congr fun a => ?_
  dsimp only [O, prepare]
  let prog : ProbOracleComp (fun _ : Unit × List Bool => List Bool) Bool :=
    ProbOracleComp.lowerWith (crsChallengeWire F descDecoder) (word a).length
      (K a.1.secParam a.2)
  have hrl := ProbOracleComp.runState_lift prog (fun _ => pure (word a)) ()
  have h1 : Prod.fst <$> (ProbOracleComp.runState prog
      (fun _ => StateT.lift (pure (word a)))).run () =
      (K a.1.secParam a.2).run (fun _ => pure (ddhChallenge F a.1)) := by
    rw [hrl, map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc]
    simp only [pure_bind, Function.comp_apply, bind_pure]
    exact run_lowerWith_crsChallenge F descDecoder (K a.1.secParam a.2) (ddhChallenge F a.1)
  exact congrArg ProbComp.eval h1

/-- The DDH distinguisher `fixedCRSRun F C (absorbAdversary C A Z) draw` is uniform strict PPT
(#8377, #5293) for a strict-PPT adversary `A` over `crsCommitRealNetPort`, a strict-PPT
environment `Z` with the reply cap `Computational.AdversaryCap`, and a strict-PPT sampler `draw`
of the auxiliary word. The total decoder `descDecoder` of group descriptions is used only to
present the DDH challenge on a word port. -/
theorem isPPT_fixedCRSRun (F : PrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 CommitmentInput CommitmentOutput CRSCommitFullNetQ CRSCommitFullNetR
      AdvQ AdvR}
    {Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR} {draw : Computational.Sampler}
    (C : Finset (Fin 2))
    (hA : A.IsPPT crsCommitRealNetPort control) (hZ : Z.IsPPT fcomPartyPort control)
    (hcapA : Computational.AdversaryCap fcomPartyPort crsCommitRealNetPort control A C Z)
    (hdraw : IsPPTOn encUnary encBits draw) :
    (fixedCRSRun F C (absorbAdversary C A Z) draw).IsPPT := by
  obtain ⟨capA, hcapPoly, hcapReach⟩ := hcapA
  have hAZ : (absorbAdversary C A Z).IsPPT fcomPartyPort crsCommitRealNetPort :=
    hZ.link_of_reachable (hA.liftAdversary (party := fcomPartyPort)) C capA hcapPoly hcapReach
  have hctx : IsOraclePPTOn (Operation := Unit) encEnvParam encBool fun e : EnvParam =>
      ProbOracleComp.lowerWith (crsChallengeWire F descDecoder) e.replyBound
        ((fixedCRSChallenge F e.secParam C).link (absorbAdversary C A Z e.secParam e.aux)) :=
    hAZ.isOraclePPTOn_lowerWith_link (fixedCRSChallenge_isPPT F descDecoder)
      (fixedCRSChallenge_isReplyBounded F descDecoder) C
  have hclosed : IsPPTOn (encProd F.encDDHInput encBits) encBool
      (fun a : F.DDHInput × List Bool =>
        (fixedCRSMachine F (ddhChallenge F a.1).desc (ddhChallenge F a.1).crs a.1.secParam C).run
          (absorbAdversary C A Z a.1.secParam a.2)) :=
    (isPPTOn_run_ddhChallenge F descDecoder
      (K := fun κ z => (fixedCRSChallenge F κ C).link (absorbAdversary C A Z κ z)) hctx).congr
      fun a => congrArg ProbComp.eval
        (run_link_fixedCRSChallenge F a.1.secParam C (ddhChallenge F a.1) _)
  exact (hdraw.preprocess (F.encDDHInput_secParam_polyTime .id')).bind_with hclosed

/-! ### Source and target profiles -/

/-- Real-world computational UC profile for `crsCommitProtocol F d` with control port `control`
(#8377, #5293). It uses `crsCommitRealNetPort`, admits every strict-PPT adversary, and admits the
testers that satisfy `Computational.AdversaryCap` (the reply cap that lets the adversary be
absorbed into the DDH distinguisher `fixedCRSRun`). -/
@[expose] def crsCommitSource {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 CommitmentInput CommitmentOutput CRSCommitFullNetQ CRSCommitFullNetR
      AdvQ AdvR where
  network := crsCommitRealNetPort
  adversary _ := True
  tester A C Z := Computational.AdversaryCap fcomPartyPort crsCommitRealNetPort control A C Z

/-- Ideal-world computational UC profile for `fcom.toProtocol` over arbitrary control port types
(#8377, #5293). It uses `crsCommitIdealNetPort` and imposes no condition other than strict PPT. -/
@[expose] def crsCommitTarget (AdvQ AdvR : Type) :
    Computational.Profile 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) AdvQ AdvR where
  network := crsCommitIdealNetPort
  adversary _ := True
  tester _ _ _ := True

/-- The dummy adversary is eligible under `crsCommitSource`. -/
theorem crsCommitSource_eligible_dummy :
    (crsCommitSource crsCommitRealNetPort).Eligible crsCommitRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
        (RoutedNetR CommitmentOutput CRSCommitFullNetR)) :=
  ⟨Adversary.isPPT_dummyAdversary 2 crsCommitRealNetPort, trivial⟩

/-- Every environment and corruption set satisfy `Computational.AdversaryCap` against the dummy
adversary. -/
private theorem crsCommitSource_adversaryCap_dummy (C : Finset (Fin 2))
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR)) :
    Computational.AdversaryCap fcomPartyPort crsCommitRealNetPort crsCommitRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
        (RoutedNetR CommitmentOutput CRSCommitFullNetR)) C Z := by
  apply Computational.ReplyCap.of_global
  simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id] using
    Machine.isReplyBounded_id (n := 2) (WordInterface.exec fcomPartyPort crsCommitRealNetPort)

/-- Every strict-PPT environment is admitted by `crsCommitSource` when paired with the dummy
adversary, for every corruption set. -/
theorem crsCommitSource_tests_dummy (C : Finset (Fin 2))
    {Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR)}
    (hZ : Z.IsPPT fcomPartyPort crsCommitRealNetPort) :
    (crsCommitSource crsCommitRealNetPort).Tests fcomPartyPort crsCommitRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
        (RoutedNetR CommitmentOutput CRSCommitFullNetR)) C Z :=
  ⟨hZ, crsCommitSource_adversaryCap_dummy C Z⟩

/-! ### Closeness for every corruption set and the designated witnesses -/

private theorem negligible_seven_div_two_pow : Negligible (fun κ : ℕ => (7 / 2 ^ κ : ℝ≥0)) :=
  negligible_const_div_two_pow 7

/-- Closeness against the dummy adversary and `crsCommitSim` for every corruption set, from DDH,
the growth of the group order, and a strict-PPT certificate of the distinguisher `fixedCRSRun`
(used only when the committer is honest). -/
private theorem crsCommit_close_dummy (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (hddh : F.DDH (fun n => PMF.pure (d n)))
    (hord : Negligible (fun κ => (F.order (d κ) : ℝ≥0)⁻¹)) (C : Finset (Fin 2))
    (Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR))
    (hD : ∀ draw : Computational.Sampler, IsPPTOn encUnary encBits draw →
      (fixedCRSRun F C Z draw).IsPPT) :
    Computational.Close (exec (crsCommitProtocol F d) (dummyAdversary 2 _ _) C Z)
      (exec fcom.toProtocol (crsCommitSim F d) C Z) := by
  intro draw hdraw
  have hle := advantage_crsCommit_dummy_le F d C Z draw
  by_cases h0 : (0 : Fin 2) ∈ C
  · by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h0, h1, ↓reduceIte] at hle
      exact negligible_of_le negligible_zero hle
    · simp only [h0, h1, ↓reduceIte] at hle
      exact negligible_of_le (hord.add negligible_one_div_two_pow) hle
  · simp only [h0, ↓reduceIte] at hle
    exact negligible_of_le ((hddh _ (hD draw hdraw)).add negligible_seven_div_two_pow) hle

/-- Closeness of `crsCommitProtocol F d` with an eligible adversary `A` and `fcom` with
`compSim (crsCommitSim F d) A`, for every corruption set and every admitted environment: `A` is
absorbed into the environment and `isPPT_fixedCRSRun` certifies the DDH distinguisher. -/
private theorem crsCommit_close_compSim (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (descDecoder : Decoder F.encDesc) {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    (hddh : F.DDH (fun n => PMF.pure (d n)))
    (hord : Negligible (fun κ => (F.order (d κ) : ℝ≥0)⁻¹))
    {A : ExecAdversary 2 CommitmentInput CommitmentOutput CRSCommitFullNetQ CRSCommitFullNetR
      AdvQ AdvR}
    (hA : (crsCommitSource control).Eligible control A) (C : Finset (Fin 2))
    {Z : Environment 2 CommitmentInput CommitmentOutput AdvQ AdvR}
    (hZ : (crsCommitSource control).Tests fcomPartyPort control A C Z) :
    Computational.Close (exec (crsCommitProtocol F d) A C Z)
      (exec fcom.toProtocol (compSim (crsCommitSim F d) A) C Z) := by
  have hreal : exec (crsCommitProtocol F d) A C Z =
      exec (crsCommitProtocol F d) (dummyAdversary 2 _ _) C (absorbAdversary C A Z) :=
    funext fun κ => funext fun z => exec_eq_exec_dummy (crsCommitProtocol F d) A C Z κ z
  have hideal : exec fcom.toProtocol (compSim (crsCommitSim F d) A) C Z =
      exec fcom.toProtocol (crsCommitSim F d) C (absorbAdversary C A Z) :=
    funext fun κ => funext fun z => exec_compSim fcom.toProtocol (crsCommitSim F d) A C Z κ z
  rw [hreal, hideal]
  exact crsCommit_close_dummy F d hddh hord C (absorbAdversary C A Z) fun _ hdraw =>
    isPPT_fixedCRSRun F descDecoder C hA.1 hZ.1 hZ.2 hdraw

/-- Designated computational UC witness that pairs a `crsCommitSource`-eligible adversary `A` (any
strict-PPT adversary over `crsCommitRealNetPort` and the control port `control`) with the simulator
`compSim (crsCommitSim F d) A`, whose strict-PPT certificate is `isPPT_compSim_crsCommitSim`
(#8377, #5293). The notion, the model and the role of each hypothesis are those of
`crsCommit_emulatesOn_admissible_of_ddh`. -/
theorem crsCommitWitness_of_ddh (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) (descDecoder : Decoder F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.DDH (fun n => PMF.pure (d n)))
    (hord : Negligible (fun κ => (F.order (d κ) : ℝ≥0)⁻¹))
    (A : ExecAdversary 2 CommitmentInput CommitmentOutput CRSCommitFullNetQ CRSCommitFullNetR
      AdvQ AdvR)
    (hA : (crsCommitSource control).Eligible control A) :
    Computational.Witness fcomPartyPort control (crsCommitSource control)
      (crsCommitTarget AdvQ AdvR) (crsCommitProtocol F d) fcom.toProtocol A
      (compSim (crsCommitSim F d) A) :=
  ⟨⟨isPPT_compSim_crsCommitSim F hd control hA.1, trivial⟩, fun _ _ hZ => ⟨hZ.1, trivial⟩,
    fun C _ hZ => crsCommit_close_compSim F d descDecoder hddh hord hA C hZ⟩

/-- Computational UC witness that pairs the dummy adversary directly with the simulator
`crsCommitSim F d` (no forwarding wrapper around the simulator), whose strict-PPT certificate is
`crsCommitSim_isPPT` (#8377, #5293). With `crsCommitSource_tests_dummy` it covers every strict-PPT
environment over `fcomPartyPort` and `crsCommitRealNetPort` and every corruption set. The notion,
the model and the role of each hypothesis are those of `crsCommit_emulatesOn_admissible_of_ddh`. -/
theorem crsCommitDummyWitness_of_ddh (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) (descDecoder : Decoder F.encDesc)
    (hddh : F.DDH (fun n => PMF.pure (d n)))
    (hord : Negligible (fun κ => (F.order (d κ) : ℝ≥0)⁻¹)) :
    Computational.Witness fcomPartyPort crsCommitRealNetPort
      (crsCommitSource crsCommitRealNetPort)
      (crsCommitTarget (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
        (RoutedNetR CommitmentOutput CRSCommitFullNetR))
      (crsCommitProtocol F d) fcom.toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
        (RoutedNetR CommitmentOutput CRSCommitFullNetR)) (crsCommitSim F d) :=
  ⟨⟨crsCommitSim_isPPT F hd, trivial⟩, fun _ _ hZ => ⟨hZ.1, trivial⟩, fun C Z hZ =>
    crsCommit_close_dummy F d hddh hord C Z fun draw hdraw => by
      have h := isPPT_fixedCRSRun F descDecoder (draw := draw) C
        crsCommitSource_eligible_dummy.1 hZ.1 hZ.2 hdraw
      rwa [absorbAdversary_dummy] at h⟩

/-- **Computational UC emulation of `fcom` by the dual-mode DDH commitment, for every control port
`control`.** Under DDH and growth of the group order, `crsCommitProtocol F d` realizes
`fcom.toProtocol` in the sense of `Computational.EmulatesOn` from `crsCommitSource control` to
`crsCommitTarget AdvQ AdvR` (#8377, #5293).

*Notion.* For every strict-PPT adversary `A` over `crsCommitRealNetPort`, the simulator is
`compSim (crsCommitSim F d) A`; it is strict PPT over `crsCommitIdealNetPort`, and for each of the
four corruption sets `C ⊆ Fin 2` and every admitted tester `Z` the executions
`exec (crsCommitProtocol F d) A C Z` and `exec fcom.toProtocol (compSim (crsCommitSim F d) A) C Z`
are `Computational.Close`: negligible distinguishing advantage for every strict-PPT sampler of the
auxiliary input. The admitted testers are the strict-PPT environments over `fcomPartyPort` and
`control` that satisfy the reply cap `Computational.AdversaryCap` for `A` and `C`
(`crsCommitSource_tests_dummy`: every strict-PPT environment, when `A` is the dummy adversary).

*Model.* Static corruption, two parties, one session, in the `fcrs`-hybrid model with an
authenticated channel from the committer `0` to the receiver `1` and approximate exponent sampling
(`PrimeOrderGroupFamily.sampleExp`), in this library's pull-based uniform strict-PPT word model. No
equivalence with ITM UC [Canetti2020] is claimed.

*Hypotheses.* `hd`: the setup `d` is computable in polynomial time from the unary security
parameter, because the simulator hard-wires it. `descDecoder`: a total decoder of group
descriptions, used only to present the DDH challenge on a word port. `hddh`: DDH for the
deterministic setup `fun n => PMF.pure (d n)`, used when the committer is honest (`0 ∉ C`), where
the DDH distinguisher is the explicit program `fixedCRSRun F C (absorbAdversary C A Z) draw`,
certified strict PPT by `isPPT_fixedCRSRun`. `hord`: used when only the committer is corrupted
(`C = {0}`), where the bound of `advantage_crsCommit_dummy_le` is
`(F.order (d κ))⁻¹ + 1 / 2 ^ κ`. No hypothesis concerns the simulator or the distinguisher. -/
theorem crsCommit_emulatesOn_admissible_of_ddh (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) (descDecoder : Decoder F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.DDH (fun n => PMF.pure (d n)))
    (hord : Negligible (fun κ => (F.order (d κ) : ℝ≥0)⁻¹)) :
    Computational.EmulatesOn fcomPartyPort control (crsCommitSource control)
      (crsCommitTarget AdvQ AdvR) (crsCommitProtocol F d) fcom.toProtocol :=
  fun A hA => ⟨compSim (crsCommitSim F d) A,
    crsCommitWitness_of_ddh F hd descDecoder control hddh hord A hA⟩

end Cslib.Crypto.Protocols.UC
