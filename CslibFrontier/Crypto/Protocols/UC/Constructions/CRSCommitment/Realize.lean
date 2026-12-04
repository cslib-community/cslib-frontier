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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.HidingSteps

/-!
# Computational UC emulation for the dual-mode DDH commitment in the CRS-hybrid model

This module certifies the DDH distinguisher `fixedCRSRun` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/Security.lean` as uniform strict PPT
and proves the profile-based emulation statement `Computational.EmulatesOn` for `crsCommitProtocol`
against `fcom` (#8377, #5293; original to this library). For every strict-PPT adversary, the
simulator `crsCommitSim` composed with it is strict PPT
(`CslibFrontier/Crypto/Protocols/UC/Constructions/CRSCommitment/Certificates.lean`), and the real
and ideal executions are computationally close for every corruption set: the concrete advantage
bound `advantage_crsCommit_dummy_le` is negligible by DDH, applied both to the certified
distinguisher `fixedCRSRun` (honest committer) and via
`PrimeOrderGroupFamily.DDH.negligible_expected_inv_order` (corrupt committer).

## Model boundary

Every result here holds in this library's static-corruption, pull-based, uniform strict-PPT word
model (`CslibFrontier/Crypto/Protocols/UC/Computational.lean` and
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`). No claim of equivalence with ITM UC [Canetti2020] is
made. The protocol is the two-party, single-session commitment in the `fcrs`-hybrid model, with an
authenticated channel from the committer to the receiver and approximate exponent sampling
(`PrimeOrderGroupFamily.sampleExp`). The emulation theorems (original to this library) assume that
the group descriptions `d κ` are computable in polynomial time from the unary security parameter
and DDH for the deterministic setup `fun n => PMF.pure (d n)`. They assume nothing about the
simulator or the distinguisher, and this module gives no strict-PPT certificate for
`crsCommitProtocol` itself.

## Main definitions

* `Cslib.Crypto.Protocols.UC.crsCommitSource`, `Cslib.Crypto.Protocols.UC.crsCommitTarget`: real
  and ideal `Computational.Profile`s.

## Main results

* `Cslib.Crypto.Protocols.UC.isPPT_fixedCRSRun`: the distinguisher `fixedCRSRun` on any strict-PPT
  environment over `fcomPartyPort` and `crsCommitRealNetPort` and any strict-PPT auxiliary-input
  sampler is uniform strict PPT.
* `Cslib.Crypto.Protocols.UC.crsCommitSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.crsCommitSource_tests_dummy`: the dummy adversary and every strict-PPT
  environment are admitted by `crsCommitSource`.
* `Cslib.Crypto.Protocols.UC.crsCommit_emulatesOn_admissible_of_ddh`: `crsCommitProtocol` realizes
  `fcom` in the sense of `Computational.EmulatesOn`, for all four corruption sets, under DDH
  (original to this library).
* `Cslib.Crypto.Protocols.UC.crsCommitWitness_of_ddh`,
  `Cslib.Crypto.Protocols.UC.crsCommitDummyWitness_of_ddh`: the designated witnesses, for an
  eligible adversary with the composed simulator and for the dummy adversary with `crsCommitSim`
  (original to this library).

## Implementation notes

The certificate of `fixedCRSRun` runs the strict-PPT environment directly against a stateful word
oracle (`IsOraclePPTOn.isPPTOn_runState`) parameterized by the DDH input `F.DDHInput`, keeping its
state in the flat record `FixedCRSFlat`. On flat records, one activation is an explicit
polynomial-time function of the DDH input, request, record, and one sampled exponent; because the
CRS triple comes from encoded group elements of `F.DDHInput`, every reply fits in
`5 * elemLenBound + |encNat q| + 8` bits and each activation grows the encoded state by at most
`6 * elemLenBound + 2 * |encNat q| + 2 * req.length + 10` bits.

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
request, a read of the commitment (`rdC`) or of the opening (`rdO`), a delivery of a commitment or
of an opening, a CRS request of a party, and the CRS backdoor. -/
private def netQElim {β : Type} (party rdC rdO : β) (fc : CRSCommitMsg → β)
    (fo : CRSOpenMsg → β) (crsP : Fin 2 → β) (crsB : β) :
    RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ → β :=
  Sum.elim (fun _ => party) (Sum.elim (fun q => match q with
    | .readCommit => rdC
    | .readOpen => rdO
    | .deliverCommit c => fc c
    | .deliverOpen o => fo o)
    (Sum.elim (fun p => crsP p.1) (fun _ => crsB)))

/-- Kind of a network request, in the order of the cases of `netQElim` (`1` reads the commitment
and `2` the opening). -/
private def netKind : RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ → Fin 7 :=
  netQElim 0 1 2 (fun _ => 3) (fun _ => 4) (fun _ => 5) 6

/-- The commitment that a network request delivers (a fixed default for other requests). -/
private def netCommit : RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ → CRSCommitMsg :=
  netQElim ⟨[], []⟩ ⟨[], []⟩ ⟨[], []⟩ id (fun _ => ⟨[], []⟩) (fun _ => ⟨[], []⟩) ⟨[], []⟩

/-- The opening that a network request delivers (a fixed default for other requests). -/
private def netOpen : RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ → CRSOpenMsg :=
  netQElim ⟨false, 0⟩ ⟨false, 0⟩ ⟨false, 0⟩ (fun _ => ⟨false, 0⟩) id (fun _ => ⟨false, 0⟩)
    ⟨false, 0⟩

/-- The party of a CRS request (`0` for other requests). -/
private def netParty : RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ → Fin 2 :=
  netQElim 0 0 0 (fun _ => 0) (fun _ => 0) id 0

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
  Sum.elim_inl Sum.elim_inr netReplyOf deliverCommitNow deliverOpenNow FixedCRSFlat.ofState
  PMF.pure_map beq_eq_decide in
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
private theorem computable_netQElim {β : Type} {encOut : β ↪ List Bool} (party rdC rdO : β)
    {fc : CRSCommitMsg → β} {fo : CRSOpenMsg → β} (crsP : Fin 2 → β) (crsB : β)
    (hc : ComputableInPolyTime fc encCRSCommitMsg encOut)
    (ho : ComputableInPolyTime fo encCRSOpenMsg encOut) :
    ComputableInPolyTime (netQElim party rdC rdO fc fo crsP crsB)
      crsCommitRealNetPort.query encOut :=
  computableInPolyTime_crsCommitRealNetPort_query_elim (.const party)
    (computableInPolyTime_crsCommitRawNetPort_query_elim rdC rdO hc ho)
    (.of_finite fun p : Fin 2 × Unit => crsP p.1) (.const crsB)

attribute [local fun_prop] ComputableInPolyTime.binary_mod'

/-- `partyStep` is computable in polynomial time from computed arguments. -/
private theorem computable_partyStep (F : PrimeOrderGroupFamily) (C : Finset (Fin 2))
    {α : Type} {enc : α ↪ List Bool} {desc : α → F.Desc} {crs : α → CRSTriple}
    {iq : α → Fin 2 × CommitmentInput} {g : α → FixedCRSFlat} {r : α → ℕ}
    (hdesc : ComputableInPolyTime desc enc F.encDesc)
    (hcrs : ComputableInPolyTime crs enc encCRSTriple)
    (hiq : ComputableInPolyTime iq enc fcomPartyPort.query)
    (hg : ComputableInPolyTime g enc encFixedCRSFlat)
    (hr : ComputableInPolyTime r enc encNat) :
    ComputableInPolyTime (fun a => partyStep F (desc a) (crs a) C (iq a) (g a) (r a))
      enc (encProd encBits encFixedCRSFlat) := by
  have := finite_commitmentInput
  have hcN : ComputableInPolyTime (fun a => commitNow C (iq a) (g a).sent) enc encBool :=
    (ComputableInPolyTime.of_finite
      (fun t : (Fin 2 × CommitmentInput) × Bool => commitNow C t.1 t.2)).comp
      (hiq.prod (by fun_prop))
  have hoN : ComputableInPolyTime (fun a => openNow C (iq a) (g a).sent (g a).opened)
      enc encBool :=
    (ComputableInPolyTime.of_finite
      (fun t : (Fin 2 × CommitmentInput) × Bool × Bool => openNow C t.1 t.2.1 t.2.2)).comp
      (hiq.prod ((encFixedCRSFlat_sent_polyTime hg).prod (encFixedCRSFlat_opened_polyTime hg)))
  have hcb : ComputableInPolyTime (fun a => commitBit (iq a).2) enc encBool :=
    (ComputableInPolyTime.of_finite (fun p : Fin 2 × CommitmentInput => commitBit p.2)).comp hiq
  have hreply : ComputableInPolyTime
      (fun a => partyReplyWord C (iq a) (g a).got (g a).done (g a).bit) enc encBits :=
    (ComputableInPolyTime.of_finite
      (fun t : (Fin 2 × CommitmentInput) × Bool × Bool × Bool =>
        partyReplyWord C t.1 t.2.1 t.2.2.1 t.2.2.2)).comp
      (hiq.prod ((encFixedCRSFlat_got_polyTime hg).prod
        ((encFixedCRSFlat_done_polyTime hg).prod (encFixedCRSFlat_bit_polyTime hg))))
  unfold partyStep
  fun_prop

/-- The reply word to a network request of a computed kind is computable in polynomial time. -/
private theorem computable_netReply (F : PrimeOrderGroupFamily) (C : Finset (Fin 2))
    {α : Type} {enc : α ↪ List Bool} {desc : α → F.Desc} {crs : α → CRSTriple}
    {g : α → FixedCRSFlat} {i : α → Fin 2} {k : α → Fin 7}
    (hdesc : ComputableInPolyTime desc enc F.encDesc)
    (hcrs : ComputableInPolyTime crs enc encCRSTriple)
    (hg : ComputableInPolyTime g enc encFixedCRSFlat)
    (hi : ComputableInPolyTime i enc (encFinite (Fin 2)))
    (hk : ComputableInPolyTime k enc (encFinite (Fin 7))) :
    ComputableInPolyTime (fun a => crsCommitRealNetPort.reply
      (netReplyOf F (desc a) (crs a) C (g a) (i a) (k a))) enc encBits := by
  let eCRS := encSum (encSilentOption encCRSTriple) encCRSTriple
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
  have hmem : ComputableInPolyTime (fun a => decide (i a ∈ C)) enc encBool :=
    (ComputableInPolyTime.of_finite (fun j : Fin 2 => decide (j ∈ C))).comp hi
  refine ComputableInPolyTime.finite_cases
    (branch := fun c a => crsCommitRealNetPort.reply
      (netReplyOf F (desc a) (crs a) C (g a) (i a) c)) hk fun c => ?_
  fin_cases c
  · exact .const (crsCommitRealNetPort.reply (.inl none))
  · exact hraw (by fun_prop)
  · exact hraw (by fun_prop)
  · exact .const (crsCommitRealNetPort.reply (.inr (.inl .ack)))
  · exact .const (crsCommitRealNetPort.reply (.inr (.inl .ack)))
  · exact hcrsR (by fun_prop)
  · exact hcrsR (by fun_prop)

/-- `netStep` is computable in polynomial time from computed arguments. -/
private theorem computable_netStep (F : PrimeOrderGroupFamily) (C : Finset (Fin 2))
    {α : Type} {enc : α ↪ List Bool} {desc : α → F.Desc} {crs : α → CRSTriple}
    {nq : α → RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ} {g : α → FixedCRSFlat}
    (hdesc : ComputableInPolyTime desc enc F.encDesc)
    (hcrs : ComputableInPolyTime crs enc encCRSTriple)
    (hnq : ComputableInPolyTime nq enc crsCommitRealNetPort.query)
    (hg : ComputableInPolyTime g enc encFixedCRSFlat) :
    ComputableInPolyTime (fun a => netStep F (desc a) (crs a) C (nq a) (g a))
      enc (encProd encBits encFixedCRSFlat) := by
  have hk : ComputableInPolyTime (fun a => netKind (nq a)) enc (encFinite (Fin 7)) :=
    (computable_netQElim (0 : Fin 7) 1 2 _ 6 (.const 3) (.const 4)).comp hnq
  have hc : ComputableInPolyTime (fun a => netCommit (nq a)) enc encCRSCommitMsg :=
    (computable_netQElim (⟨[], []⟩ : CRSCommitMsg) _ _ _ _ .id' (.const _)).comp hnq
  have ho : ComputableInPolyTime (fun a => netOpen (nq a)) enc encCRSOpenMsg :=
    (computable_netQElim (⟨false, 0⟩ : CRSOpenMsg) _ _ _ _ (.const _) .id').comp hnq
  have hi : ComputableInPolyTime (fun a => netParty (nq a)) enc (encFinite (Fin 2)) :=
    (computable_netQElim (0 : Fin 2) 0 0 _ 0 (.const 0) (.const 0)).comp hnq
  have hk3 : ComputableInPolyTime (fun a => decide (netKind (nq a) = 3)) enc encBool :=
    (ComputableInPolyTime.of_finite (fun k : Fin 7 => decide (k = 3))).comp hk
  have hk4 : ComputableInPolyTime (fun a => decide (netKind (nq a) = 4)) enc encBool :=
    (ComputableInPolyTime.of_finite (fun k : Fin 7 => decide (k = 4))).comp hk
  have hdc : ComputableInPolyTime
      (fun a => deliverCommitNow C (netKind (nq a)) (g a) (netCommit (nq a))) enc encBool := by
    unfold deliverCommitNow; fun_prop
  have hdo : ComputableInPolyTime
      (fun a => deliverOpenNow F (desc a) (crs a) C (netKind (nq a)) (g a) (netOpen (nq a)))
      enc encBool := by
    unfold deliverOpenNow; fun_prop
  have hrep := computable_netReply F C hdesc hcrs hg hi hk
  unfold netStep
  fun_prop

/-! ### Sizes of an activation -/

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
    · exact length_encNat_mono (Nat.mod_lt _ (F.prime_order desc).pos).le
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
  · have hr := length_encNat_mono (Nat.mod_lt r (F.prime_order desc).pos).le
    have hk := hK (commitBit iq.2)
    simp only [flatStep, partyStep, length_encFixedCRSFlat]
    split_ifs
    · simp only [length_encCRSOpenMsg]
      omega
    · omega
  · simp only [flatStep, netStep, execCommit, length_encFixedCRSFlat]
    split_ifs <;> simp only [length_encCRSCommitMsg, List.length_nil] <;> omega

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
      | (simp only [netCommit, netQElim, Sum.elim_inl, Sum.elim_inr, length_encCRSCommitMsg,
          List.length_nil]; omega)

/-! ### The strict-PPT certificate of the distinguisher -/

/-- The CRS triple carried by a DDH input. -/
private def ddhCRS (F : PrimeOrderGroupFamily) (x : F.DDHInput) : CRSTriple :=
  { h := F.encode x.groupParameters x.leftPublic
    u := F.encode x.groupParameters x.rightPublic
    v := F.encode x.groupParameters x.candidateShared }

/-- Because every component of `ddhCRS F x` is an encoded group element, `dualModeCommit` under
the clamped triple produces encoded group elements fitting in `3 * elemLenBound + 1` bits. -/
private theorem length_encCRSCommitMsg_dualModeCommit_ddhCRS_le (F : PrimeOrderGroupFamily)
    (x : F.DDHInput) (b : Bool) (r : ℕ) :
    (encCRSCommitMsg (dualModeCommit F x.groupParameters
      (clampCRS (elemLenBound F x.groupParameters) (ddhCRS F x)) b r)).length ≤
      3 * elemLenBound F x.groupParameters + 1 := by
  have hcl : clampCRS (elemLenBound F x.groupParameters) (ddhCRS F x) = ddhCRS F x := by
    simp only [clampCRS, ddhCRS, clampWord_of_le (length_encode_le_elemLenBound F _ _)]
  rw [hcl]
  have h1 : (dualModeCommit F x.groupParameters (ddhCRS F x) b r).c₁.length ≤
      elemLenBound F x.groupParameters := by
    cases b <;> simp only [dualModeCommit, ddhCRS, Bool.false_eq_true, ↓reduceIte,
      F.smul_encode, F.add_encode] <;> exact length_encode_le_elemLenBound F _ _
  have h2 : (dualModeCommit F x.groupParameters (ddhCRS F x) b r).c₂.length ≤
      elemLenBound F x.groupParameters := by
    cases b <;> simp only [dualModeCommit, ddhCRS, Bool.false_eq_true, ↓reduceIte,
      F.smul_encode, F.add_encode] <;> exact length_encode_le_elemLenBound F _ _
  rw [length_encCRSCommitMsg]
  omega

/-- Reply-length bound for `fixedCRSOracle` at a DDH input `x`. -/
private noncomputable def ddhReplyBound (F : PrimeOrderGroupFamily) (x : F.DDHInput) : ℕ :=
  5 * elemLenBound F x.groupParameters + (encNat (F.order x.groupParameters)).length + 8

/-- Resource allowance for `fixedCRSOracle` on a DDH input `x` and request word `req`. -/
private noncomputable def ddhResources (F : PrimeOrderGroupFamily) (x : F.DDHInput)
    (req : List Bool) : ℕ :=
  6 * elemLenBound F x.groupParameters +
    2 * (encNat (F.order x.groupParameters)).length + 2 * req.length + 10

/-- Stateful word oracle answering `crsExecWire` queries for `fixedCRSMachine` on `FixedCRSFlat`
directly from the DDH input `a.1`. -/
private noncomputable def fixedCRSOracle (F : PrimeOrderGroupFamily) (C : Finset (Fin 2))
    (a : F.DDHInput × List Bool) (req : crsExecWire.Channel × List Bool) :
    StateT FixedCRSFlat ProbComp (List Bool) := fun g =>
  (fun r => flatStep F a.1.groupParameters (ddhCRS F a.1) C
      (crsExecWire.decodeQuery req.1 req.2) g (r % F.order a.1.groupParameters)) <$>
    F.sampleExp a.1.secParam a.1.groupParameters

/-- `fixedCRSOracle` is uniform strict PPT in the caller, request, and flat state. -/
private theorem isPPTOn_fixedCRSOracle (F : PrimeOrderGroupFamily) (C : Finset (Fin 2)) :
    IsPPTOn
      (encHandlerCall (encProd F.encDDHInput encBits) (encFinite crsExecWire.Channel)
        encFixedCRSFlat)
      (encProd encBits encFixedCRSFlat)
      (fun p : (F.DDHInput × List Bool) × (crsExecWire.Channel × List Bool) × FixedCRSFlat =>
        fixedCRSOracle F C p.1 p.2.1 p.2.2) := by
  let eH := encHandlerCall (encProd F.encDDHInput encBits) (encFinite crsExecWire.Channel)
    encFixedCRSFlat
  have hx : ComputableInPolyTime
      (fun p : (F.DDHInput × List Bool) × (crsExecWire.Channel × List Bool) × FixedCRSFlat =>
        p.1.1) eH F.encDDHInput := by
    unfold eH encHandlerCall; fun_prop
  have hchan : ComputableInPolyTime
      (fun p : (F.DDHInput × List Bool) × (crsExecWire.Channel × List Bool) × FixedCRSFlat =>
        p.2.1.1) eH (encFinite crsExecWire.Channel) := by
    unfold eH encHandlerCall; fun_prop
  have hreq : ComputableInPolyTime
      (fun p : (F.DDHInput × List Bool) × (crsExecWire.Channel × List Bool) × FixedCRSFlat =>
        p.2.1.2) eH encBits := by
    unfold eH encHandlerCall; fun_prop
  have hg : ComputableInPolyTime
      (fun p : (F.DDHInput × List Bool) × (crsExecWire.Channel × List Bool) × FixedCRSFlat =>
        p.2.2) eH encFixedCRSFlat := by
    unfold eH encHandlerCall; fun_prop
  have hstep : ComputableInPolyTime
      (fun z : ((F.DDHInput × List Bool) × (crsExecWire.Channel × List Bool) ×
          FixedCRSFlat) × ℕ =>
        flatStep F z.1.1.1.groupParameters (ddhCRS F z.1.1.1) C
          (crsExecWire.decodeQuery z.1.2.1.1 z.1.2.1.2) z.1.2.2
          (z.2 % F.order z.1.1.1.groupParameters))
      (encProd eH encNat) (encProd encBits encFixedCRSFlat) := by
    have hx' := hx.comp (ComputableInPolyTime.fst eH encNat)
    have hdesc := F.encDDHInput_groupParameters_polyTime hx'
    have hcrs : ComputableInPolyTime (fun z => ddhCRS F z.1.1.1) (encProd eH encNat)
        encCRSTriple :=
      encCRSTriple_mk_polyTime (F.encDDHInput_leftPublic_polyTime hx')
        (F.encDDHInput_rightPublic_polyTime hx') (F.encDDHInput_candidateShared_polyTime hx')
    have hreq' := hreq.comp (ComputableInPolyTime.fst eH encNat)
    have hg' := hg.comp (ComputableInPolyTime.fst eH encNat)
    have hρ : ComputableInPolyTime
        (fun z : ((F.DDHInput × List Bool) × (crsExecWire.Channel × List Bool) ×
            FixedCRSFlat) × ℕ => z.2 % F.order z.1.1.1.groupParameters)
        (encProd eH encNat) encNat := by fun_prop
    refine ComputableInPolyTime.finite_cases
      (tag := fun z : ((F.DDHInput × List Bool) × (crsExecWire.Channel × List Bool) ×
          FixedCRSFlat) × ℕ => z.1.2.1.1)
      (branch := fun c z => flatStep F z.1.1.1.groupParameters (ddhCRS F z.1.1.1) C
        (crsExecWire.decodeQuery c z.1.2.1.2) z.1.2.2 (z.2 % F.order z.1.1.1.groupParameters))
      (hchan.comp (ComputableInPolyTime.fst eH encNat)) fun c => ?_
    rcases c with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · exact computable_partyStep F C hdesc hcrs
        (fcomPartyPort.queryDecoder.computableInPolyTime.comp hreq') hg' hρ
    · exact computable_netStep F C hdesc hcrs
        (crsCommitRealNetPort.queryDecoder.computableInPolyTime.comp hreq') hg'
  exact (F.isPPTOn_sampleExp (F.encDDHInput_secParam_polyTime hx)
    (F.encDDHInput_groupParameters_polyTime hx)).map_with hstep

/-- Running one lowered query against `fixedCRSOracle` agrees with one closed activation of
`fixedCRSMachine`, with the post-state mapped through `FixedCRSFlat.ofState`. -/
private theorem runWith_fixedCRSOracle_lowerQuery (F : PrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (x : F.DDHInput) (z : List Bool) (q : CRSExecQ)
    (s : CommitterState CRSCommitMsg CRSOpenMsg × CRSReceiverState) :
    ProbOracleComp.runWith (fun cw g => ProbComp.eval (fixedCRSOracle F C (x, z) cw g))
        (crsExecWire.lowerQuery (ddhReplyBound F x) q) (.ofState s) =
      (Machine.closeEval (((fixedCRSMachine F x.groupParameters (ddhCRS F x) x.secParam
        C).handle q).run s)).map
        (Prod.map id (FixedCRSFlat.ofState :
          (fixedCRSMachine F x.groupParameters (ddhCRS F x) x.secParam C).State →
            FixedCRSFlat)) := by
  let M := fixedCRSMachine F x.groupParameters (ddhCRS F x) x.secParam C
  let toFlat : M.State → FixedCRSFlat := FixedCRSFlat.ofState
  rw [WordInterface.lowerQuery, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, fixedCRSOracle, ProbComp.eval_map,
    crsExecWire.decodeQuery_request]
  have hstep : (Machine.closeEval ((M.handle q).run s)).map
        (fun y => (crsExecWire.reply q y.1, toFlat y.2)) =
      (F.sampleExp x.secParam x.groupParameters).eval.map
        (fun r => flatStep F x.groupParameters (ddhCRS F x) C q (.ofState s)
          (r % F.order x.groupParameters)) := by
    have h := map_fixedCRSStep F x.groupParameters (ddhCRS F x) C
      ((F.sampleExp x.secParam x.groupParameters).eval.map
        (Nat.cast : ℕ → ZMod (F.order x.groupParameters))) q s
    rw [← closeEval_fixedCRSMachine_eq_stepWithPMF, PMF.map_comp] at h
    simp only [Function.comp_def, ZMod.val_natCast] at h
    exact h
  rw [← hstep]
  simp only [PMF.map_comp]
  refine Probability.PMF.map_congr_on_support _ _ _ fun y hy => ?_
  have hmem : (crsExecWire.reply q y.1, toFlat y.2) ∈
      ((F.sampleExp x.secParam x.groupParameters).eval.map fun r =>
        flatStep F x.groupParameters (ddhCRS F x) C q (.ofState s)
          (r % F.order x.groupParameters)).support := by
    rw [← hstep]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨y, hy, rfl⟩
  obtain ⟨r, -, hr⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
  have hfit : (crsExecWire.reply q y.1).length ≤ ddhReplyBound F x := by
    have h := length_flatStep_fst_le F x.groupParameters (ddhCRS F x) C q (.ofState s)
      (r % F.order x.groupParameters)
    rw [hr] at h
    exact h
  simp only [Function.comp_def, Prod.map_apply, id_eq, List.take_of_length_le hfit,
    crsExecWire.decodeReply_reply]
  rfl

/-- Running a lowered program against a word oracle on `σ` agrees with running it against a closed
machine `M`, mapped through `toState : M.State → σ`, once every single lowered query agrees. -/
private theorem runWith_lowerWith_eq_map_closeEval_runFrom {ι α σ : Type} {E : ι → Type}
    (I : WordInterface E) (limit : ℕ)
    (oracle : I.Channel × List Bool → StateT σ PMF (List Bool))
    (M : Machine OracleSpec.empty E) (toState : M.State → σ)
    (hstep : ∀ q s, ProbOracleComp.runWith oracle (I.lowerQuery limit q) (toState s) =
      (Machine.closeEval ((M.handle q).run s)).map (Prod.map id toState))
    (prog : ProbOracleComp E α) (s : M.State) :
    ProbOracleComp.runWith oracle (prog.lowerWith I limit) (toState s) =
      (Machine.closeEval (M.runFrom prog s)).map (Prod.map id toState) := by
  induction prog generalizing s with
  | pure a =>
    change ProbOracleComp.runWith oracle (pure a) (toState s) =
      (Machine.closeEval (pure (a, s))).map (Prod.map id toState)
    rw [ProbOracleComp.runWith_pure, Machine.closeEval_pure, PMF.pure_map]
    rfl
  | liftBind q cont ih =>
    cases q with
    | inl k =>
      have hk : PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ ι) cont =
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) := rfl
      rw [hk, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample, Machine.runFrom_bind, Machine.runFrom_sample]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample,
        PMF.bind_map, Function.comp_def]
      rw [PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun u => ih u s)
    | inr eQ =>
      have hq : PFunctor.FreeM.liftBind (Sum.inr eQ : ℕ ⊕ ι) cont =
          (ProbOracleComp.query eQ >>= cont) := rfl
      rw [hq, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, Machine.runFrom_bind, Machine.runFrom_query]
      simp only [ProbOracleComp.runWith_bind, Machine.closeEval_bind]
      rw [hstep eQ s, PMF.bind_map, PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun y => ih y.1 y.2)

/-- The DDH distinguisher `fixedCRSRun F C Z draw` is uniform strict PPT (#8377, #5293) for every
strict-PPT environment `Z` over `fcomPartyPort` and `crsCommitRealNetPort` and every strict-PPT
sampler `draw` of the auxiliary word. -/
theorem isPPT_fixedCRSRun (F : PrimeOrderGroupFamily) (C : Finset (Fin 2))
    {Z : Environment 2 CommitmentInput CommitmentOutput
      (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
      (RoutedNetR CommitmentOutput CRSCommitFullNetR)}
    {draw : Computational.Sampler}
    (hZ : Z.IsPPT fcomPartyPort crsCommitRealNetPort)
    (hdraw : IsPPTOn encUnary encBits draw) :
    (fixedCRSRun F C Z draw).IsPPT := by
  let pairEnc := encProd F.encDDHInput encBits
  have hsec : ComputableInPolyTime (fun a : F.DDHInput × List Bool => a.1.secParam)
      pairEnc encUnary :=
    F.encDDHInput_secParam_polyTime (ComputableInPolyTime.fst F.encDDHInput encBits)
  have hdesc : ComputableInPolyTime (fun a : F.DDHInput × List Bool => a.1.groupParameters)
      pairEnc F.encDesc :=
    F.encDDHInput_groupParameters_polyTime (ComputableInPolyTime.fst F.encDDHInput encBits)
  have hB : ComputableInPolyTime (fun a : F.DDHInput × List Bool =>
      elemLenBound F a.1.groupParameters) pairEnc encUnary :=
    computableInPolyTime_elemLenBound F hdesc
  have hqLen : ComputableInPolyTime (fun a : F.DDHInput × List Bool =>
      (encNat (F.order a.1.groupParameters)).length) pairEnc encUnary :=
    (ComputableInPolyTime.encoding_length encNat).comp
      (PrimeOrderGroupFamily.computableInPolyTime_order_comp hdesc)
  have hprep : ComputableInPolyTime
      (fun a : F.DDHInput × List Bool =>
        ({ secParam := a.1.secParam, replyBound := ddhReplyBound F a.1, aux := a.2 } :
          EnvParam)) pairEnc encEnvParam := by
    unfold ddhReplyBound; fun_prop
  have hres : ComputableInPolyTime
      (fun p : (F.DDHInput × List Bool) × List Bool => ddhResources F p.1.1 p.2)
      (encProd pairEnc encBits) encUnary := by
    have hB' := hB.comp (ComputableInPolyTime.fst pairEnc encBits)
    have hq' := hqLen.comp (ComputableInPolyTime.fst pairEnc encBits)
    have hw : ComputableInPolyTime
        (fun p : (F.DDHInput × List Bool) × List Bool => p.2.length)
        (encProd pairEnc encBits) encUnary := by fun_prop
    unfold ddhResources; fun_prop
  have hrun := hZ.isPPTOn_runState (oracle := fixedCRSOracle F C)
    (initial := fun _ => FixedCRSFlat.ofState (.idle, .waiting))
    (resources := fun a req => ddhResources F a.1 req)
    hprep (isPPTOn_fixedCRSOracle F C) (.const _) (fun _ _ => True) (fun _ => trivial) hres
    (fun a req g _ y hy => by
      simp only [fixedCRSOracle, ProbComp.eval_map, PMF.mem_support_map_iff] at hy
      obtain ⟨r, -, rfl⟩ := hy
      have h1 := length_flatStep_fst_le F a.1.groupParameters (ddhCRS F a.1) C
        (crsExecWire.decodeQuery req.1 req.2) g (r % F.order a.1.groupParameters)
      have h2 := length_enc_flatStep_snd_le F a.1.groupParameters (ddhCRS F a.1) C
        (crsExecWire.decodeQuery req.1 req.2) g r
        (fun b => length_encCRSCommitMsg_dualModeCommit_ddhCRS_le F a.1 b _)
      have h3 := length_execCommit_decodeQuery_le req.1 req.2
      refine ⟨trivial, ?_, ?_⟩ <;> (unfold ddhResources; omega))
  have hclosed : IsPPTOn pairEnc encBool (fun a : F.DDHInput × List Bool =>
      (fixedCRSMachine F a.1.groupParameters (ddhCRS F a.1) a.1.secParam C).run
        (Z a.1.secParam a.2)) := by
    refine (hrun.map (ComputableInPolyTime.fst encBool encFixedCRSFlat)).congr fun a => ?_
    let M := fixedCRSMachine F a.1.groupParameters (ddhCRS F a.1) a.1.secParam C
    let toFlat : M.State → FixedCRSFlat := FixedCRSFlat.ofState
    let init0 : M.State := (.idle, .waiting)
    have hinit : M.init = pure init0 := rfl
    rw [ProbComp.eval_map, ProbOracleComp.eval_runState]
    dsimp only
    rw [runWith_lowerWith_eq_map_closeEval_runFrom crsExecWire (ddhReplyBound F a.1) _ M toFlat
      (runWith_fixedCRSOracle_lowerQuery F C a.1 a.2) (Z a.1.secParam a.2) init0, PMF.map_comp]
    change (Machine.closeEval (M.runFrom (Z a.1.secParam a.2) init0)).map Prod.fst =
      (M.run (Z a.1.secParam a.2)).eval
    rw [Machine.run, Machine.link, hinit, ProbOracleComp.sample_pure, pure_bind,
      Machine.closeProgram_map, ProbComp.eval_map, ← Machine.closeEval]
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
(#8377, #5293). It uses `fcomIdealNetPort` and imposes no condition other than strict PPT. -/
@[expose] def crsCommitTarget (AdvQ AdvR : Type) :
    Computational.Profile 2 CommitmentInput CommitmentOutput CommitmentBackdoor
      (Option CommitmentOutput) AdvQ AdvR where
  network := fcomIdealNetPort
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

/-- Closeness against the dummy adversary and `crsCommitSim` for every corruption set, from DDH
(which also yields negligibility of `(F.order (d κ))⁻¹` via
`PrimeOrderGroupFamily.DDH.negligible_expected_inv_order`) and a strict-PPT certificate of the
distinguisher `fixedCRSRun` (used only when the committer is honest). -/
private theorem crsCommit_close_dummy (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (hddh : F.DDH (fun n => PMF.pure (d n))) (C : Finset (Fin 2))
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
      have hord : Negligible (fun κ => (F.order (d κ) : ℝ≥0)⁻¹) :=
        hddh.negligible_expected_inv_order.congr fun κ => by simp [PMF.pure_apply]
      exact negligible_of_le (hord.add negligible_one_div_two_pow) hle
  · simp only [h0, ↓reduceIte] at hle
    exact negligible_of_le ((hddh _ (hD draw hdraw)).add negligible_seven_div_two_pow) hle

/-- Closeness of `crsCommitProtocol F d` with an eligible adversary `A` and `fcom` with
`compSim (crsCommitSim F d) A`, for every corruption set and every admitted environment: `A` is
absorbed into the environment and `isPPT_fixedCRSRun` certifies the DDH distinguisher. -/
private theorem crsCommit_close_compSim (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {AdvQ AdvR : Type} {control : WordPort AdvQ AdvR}
    (hddh : F.DDH (fun n => PMF.pure (d n)))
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
  obtain ⟨capA, hcapPoly, hcapReach⟩ := hZ.2
  have hAZ : (absorbAdversary C A Z).IsPPT fcomPartyPort crsCommitRealNetPort :=
    hZ.1.link_of_reachable (hA.1.liftAdversary (party := fcomPartyPort)) C capA hcapPoly hcapReach
  exact crsCommit_close_dummy F d hddh C (absorbAdversary C A Z) fun _ hdraw =>
    isPPT_fixedCRSRun F C hAZ hdraw

/-- **Designated computational UC witness for an arbitrary eligible adversary** (original to this
library, #8377, #5293): pairs a `crsCommitSource`-eligible adversary `A` (any strict-PPT adversary
over `crsCommitRealNetPort` and the control port `control`) with the simulator
`compSim (crsCommitSim F d) A`, whose strict-PPT certificate is `isPPT_compSim_crsCommitSim`. The
notion, the model and the role of each hypothesis are those of
`crsCommit_emulatesOn_admissible_of_ddh`. -/
theorem crsCommitWitness_of_ddh (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.DDH (fun n => PMF.pure (d n)))
    (A : ExecAdversary 2 CommitmentInput CommitmentOutput CRSCommitFullNetQ CRSCommitFullNetR
      AdvQ AdvR)
    (hA : (crsCommitSource control).Eligible control A) :
    Computational.Witness fcomPartyPort control (crsCommitSource control)
      (crsCommitTarget AdvQ AdvR) (crsCommitProtocol F d) fcom.toProtocol A
      (compSim (crsCommitSim F d) A) :=
  ⟨⟨isPPT_compSim_crsCommitSim F hd control hA.1, trivial⟩, fun _ _ hZ => ⟨hZ.1, trivial⟩,
    fun C _ hZ => crsCommit_close_compSim F d hddh hA C hZ⟩

/-- **Designated computational UC witness for the dummy adversary** (original to this library,
#8377, #5293): pairs the dummy adversary directly with the simulator `crsCommitSim F d` (no
forwarding wrapper around the simulator), whose strict-PPT certificate is `crsCommitSim_isPPT`.
With `crsCommitSource_tests_dummy` it covers every strict-PPT environment over `fcomPartyPort` and
`crsCommitRealNetPort` and every corruption set. The notion, the model and the role of each
hypothesis are those of `crsCommit_emulatesOn_admissible_of_ddh`. -/
theorem crsCommitDummyWitness_of_ddh (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hddh : F.DDH (fun n => PMF.pure (d n))) :
    Computational.Witness fcomPartyPort crsCommitRealNetPort
      (crsCommitSource crsCommitRealNetPort)
      (crsCommitTarget (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
        (RoutedNetR CommitmentOutput CRSCommitFullNetR))
      (crsCommitProtocol F d) fcom.toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 CommitmentInput CRSCommitFullNetQ)
        (RoutedNetR CommitmentOutput CRSCommitFullNetR)) (crsCommitSim F d) :=
  ⟨⟨crsCommitSim_isPPT F hd, trivial⟩, fun _ _ hZ => ⟨hZ.1, trivial⟩, fun C _ hZ =>
    crsCommit_close_dummy F d hddh C _ fun _ hdraw => isPPT_fixedCRSRun F C hZ.1 hdraw⟩

/-- **Computational UC emulation of `fcom` by the dual-mode DDH commitment, for every control port
`control`** (original to this library, #8377, #5293). Under DDH, `crsCommitProtocol F d` realizes
`fcom.toProtocol` in the sense of `Computational.EmulatesOn` from `crsCommitSource control` to
`crsCommitTarget AdvQ AdvR`.

*Notion.* For every strict-PPT adversary `A` over `crsCommitRealNetPort`, the simulator is
`compSim (crsCommitSim F d) A`; it is strict PPT over `fcomIdealNetPort`, and for each of the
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
parameter, because the simulator hard-wires it. `hddh`: DDH for the deterministic setup
`fun n => PMF.pure (d n)`; it bounds both the honest-committer branch (`0 ∉ C`, via the explicit
DDH distinguisher `fixedCRSRun F C (absorbAdversary C A Z) draw`, certified strict PPT by
`isPPT_fixedCRSRun`) and the corrupt-committer branch (`C = {0}`, where
`advantage_crsCommit_dummy_le` gives `(F.order (d κ))⁻¹ + 1 / 2 ^ κ`, and `(F.order (d κ))⁻¹` is
negligible by `PrimeOrderGroupFamily.DDH.negligible_expected_inv_order`). No hypothesis concerns
the simulator or the distinguisher. -/
theorem crsCommit_emulatesOn_admissible_of_ddh (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.DDH (fun n => PMF.pure (d n))) :
    Computational.EmulatesOn fcomPartyPort control (crsCommitSource control)
      (crsCommitTarget AdvQ AdvR) (crsCommitProtocol F d) fcom.toProtocol :=
  fun A hA => ⟨compSim (crsCommitSim F d) A,
    crsCommitWitness_of_ddh F hd control hddh A hA⟩

end Cslib.Crypto.Protocols.UC
