/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Certificates
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Ports
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Negligible.Dyadic

/-!
# Computational UC emulation for the dual-mode DDH 1-out-of-2 OT in the CRS-hybrid model

This module certifies the fair-coin DDH distinguisher `pvwDDHDistinguisherSampled` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCObliviousTransfer.lean` as uniform strict PPT
and proves the profile-based emulation statement `Computational.EmulatesOn` for `pvwOTProtocol`
against `fot Bool` (#8377, #5293; original to this library). For every strict-PPT adversary, the
simulator `pvwOTSim` composed with it is strict PPT (`Certificates.lean`), and the real and ideal
executions are computationally close for every corruption set: the concrete advantage bound
`advantage_pvwOT_dummy_sampled_le` is negligible by DDH (applied both to the certified distinguisher
`pvwDDHDistinguisherSampled` and via `PrimeOrderGroupFamily.DDH.negligible_expected_inv_order`).

## Model boundary

Every result here holds in this library's static-corruption, pull-based, uniform strict-PPT word
model (`CslibFrontier/Crypto/Protocols/UC/Computational.lean` and
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`). No claim of equivalence with ITM UC [Canetti2020] is
made. The protocol is the two-party, single-session `fcrs`-hybrid 1-out-of-2 OT protocol
`pvwOTProtocol` with approximate exponent sampling (`PrimeOrderGroupFamily.sampleExp`). The
emulation theorems assume only that the group descriptions `d κ` are computable in polynomial time
from the unary security parameter and DDH for `fun n => PMF.pure (d n)`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.pvwOTSource`, `Cslib.Crypto.Protocols.UC.pvwOTTarget`: real and ideal
  `Computational.Profile`s.

## Main results

* `Cslib.Crypto.Protocols.UC.isPPT_pvwDDHDistinguisherSampled`: `pvwDDHDistinguisherSampled` on
  any strict-PPT environment over `fotBoolPartyPort` and `pvwOTRealNetPort` and any strict-PPT
  auxiliary-input sampler is uniform strict PPT.
* `Cslib.Crypto.Protocols.UC.pvwOTSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.pvwOTSource_tests_dummy`: the dummy adversary and every strict-PPT
  environment are admitted by `pvwOTSource`.
* `Cslib.Crypto.Protocols.UC.pvwOT_emulatesOn_admissible_of_ddh`: `pvwOTProtocol` realizes
  `fot Bool` in the sense of `Computational.EmulatesOn`, for all four corruption sets, under DDH.
* `Cslib.Crypto.Protocols.UC.pvwOTWitness_of_ddh`,
  `Cslib.Crypto.Protocols.UC.pvwOTDummyWitness_of_ddh`: the designated witnesses.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5 (DDH) and Section 23.5.7 ($\mathcal{F}_{\mathrm{ot}}$).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal
open ProbOracleComp (runWith_lowerWith_eq_map_closeEval_runFrom)

open PVWOTInternal

/-! ### Shared wire helpers for the two branches of `pvwDDHDistinguisherSampled` -/

private abbrev pvwExecWire : WordInterface PVWExecSpec :=
  WordInterface.exec fotBoolPartyPort pvwOTRealNetPort

private abbrev PVWExecQ : Type :=
  (Fin 2 × OTInput Bool) ⊕ RoutedNetQ 2 (OTInput Bool) PVWFullNetQ

private theorem pmf_map_fun_const {α β : Type} (p : PMF α) (b : β) :
    p.map (fun _ => b) = PMF.pure b :=
  PMF.map_const p b

private def otNetKind : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ → Fin 8 :=
  pvwOTNetQElim 0 1 3 5 (fun _ => 2) (fun _ => 4) (fun _ => 6) 7

private def otNetParty : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ → Fin 2 :=
  pvwOTNetQElim 0 0 0 0 (fun _ => 0) (fun _ => 0) id 0

@[local fun_prop] private theorem computable_otNetKind {α : Type} {enc : α ↪ List Bool}
    {nq : α → RoutedNetQ 2 (OTInput Bool) PVWFullNetQ}
    (hnq : ComputableInPolyTime nq enc pvwOTRealNetPort.query) :
    ComputableInPolyTime (fun a => otNetKind (nq a)) enc (encFinite (Fin 8)) :=
  (computableInPolyTime_pvwOTNetQElim (0 : Fin 8) 1 3 5 (fun _ => 6) 7 (.const 2) (.const 4)).comp
    hnq

@[local fun_prop] private theorem computable_otNetParty {α : Type} {enc : α ↪ List Bool}
    {nq : α → RoutedNetQ 2 (OTInput Bool) PVWFullNetQ}
    (hnq : ComputableInPolyTime nq enc pvwOTRealNetPort.query) :
    ComputableInPolyTime (fun a => otNetParty (nq a)) enc (encFinite (Fin 2)) :=
  (computableInPolyTime_pvwOTNetQElim (0 : Fin 2) 0 0 0 id 0 (.const 0) (.const 0)).comp hnq

/-- Sampling four independent `F.sampleExp` exponents reduced modulo `F.order desc` is uniform
strict PPT. -/
private noncomputable def sampleExpQuad (F : PrimeOrderGroupFamily) (κ : ℕ) (desc : F.Desc) :
    ProbComp ((ℕ × ℕ) × (ℕ × ℕ)) := do
  let s₀ ← F.sampleExp κ desc; let t₀ ← F.sampleExp κ desc
  let s₁ ← F.sampleExp κ desc; let t₁ ← F.sampleExp κ desc
  let q := F.order desc
  return ((s₀ % q, t₀ % q), (s₁ % q, t₁ % q))

private noncomputable def sampleExpModPMF (F : PrimeOrderGroupFamily) (κ : ℕ) (desc : F.Desc) :
    PMF (ZMod (F.order desc)) :=
  (F.sampleExp κ desc).eval.map (Nat.cast : ℕ → ZMod (F.order desc))

private noncomputable def pmfQuad {α : Type} (μ : PMF α) : PMF ((α × α) × (α × α)) :=
  μ.bind fun s₀ => μ.bind fun t₀ => μ.bind fun s₁ => μ.bind fun t₁ => PMF.pure ((s₀, t₀), (s₁, t₁))

private theorem eval_sampleExpQuad (F : PrimeOrderGroupFamily) (κ : ℕ) (desc : F.Desc) :
    (sampleExpQuad F κ desc).eval =
      (pmfQuad (sampleExpModPMF F κ desc)).map fun ((s₀, t₀), (s₁, t₁)) =>
        ((s₀.val, t₀.val), (s₁.val, t₁.val)) := by
  simp only [sampleExpQuad, pmfQuad, sampleExpModPMF, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_map, Function.comp_def, PMF.map_bind, PMF.pure_map, ZMod.val_natCast]

private abbrev encNatQuad : ((ℕ × ℕ) × (ℕ × ℕ)) ↪ List Bool :=
  encProd (encProd encNat encNat) (encProd encNat encNat)

attribute [local fun_prop] ComputableInPolyTime.binary_mod'

private theorem isPPTOn_sampleExpQuad (F : PrimeOrderGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {κ : α → ℕ} {desc : α → F.Desc} (hκ : ComputableInPolyTime κ enc encUnary)
    (hd : ComputableInPolyTime desc enc F.encDesc) :
    IsPPTOn enc encNatQuad (fun a => sampleExpQuad F (κ a) (desc a)) := by
  unfold sampleExpQuad
  refine IsPPTOn.bind_with (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop))
    (IsPPTOn.bind_with (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop))
      (IsPPTOn.bind_with (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop))
        (IsPPTOn.bind_with (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop))
          (ComputableInPolyTime.isPPTOn ?_))))
  fun_prop

private theorem pvwEncryptPair_mod_of_encode (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (H U V A B : F.Carrier desc) (s₀ t₀ s₁ t₁ : ℕ) (msgs : OTMessages Bool) :
    let crs : CRSTriple := { h := F.encode desc H, u := F.encode desc U, v := F.encode desc V }
    let pk : PVWRecvMsg := { a := F.encode desc A, b := F.encode desc B }
    pvwEncryptPair F desc crs pk s₀ t₀ s₁ t₁ msgs =
      pvwEncryptPair F desc crs pk (s₀ : ZMod (F.order desc)).val (t₀ : ZMod (F.order desc)).val
        (s₁ : ZMod (F.order desc)).val (t₁ : ZMod (F.order desc)).val msgs := by
  simp only [pvwEncryptPair, pvwEncryptBranch, pvwBranchPK, Bool.false_eq_true, ↓reduceIte,
    F.wordSub_encode, F.smul_encode, ZMod.natCast_zmod_val]

private theorem runWith_flatStep_lowerQuery (F : PrimeOrderGroupFamily) (κ : ℕ) (desc : F.Desc)
    (Blim : ℕ) {Flat : Type} (M : Machine OracleSpec.empty PVWExecSpec) (ofState : M.State → Flat)
    (flatStep : PVWExecQ → Flat → (ℕ × ℕ) × (ℕ × ℕ) → List Bool × Flat)
    (q : PVWExecQ) (s : M.State)
    (hs : (Machine.closeEval ((M.handle q).run s)).map
        (fun y => (pvwExecWire.reply q y.1, ofState y.2)) =
      (pmfQuad (sampleExpModPMF F κ desc)).map
        (fun e => flatStep q (ofState s) ((e.1.1.val, e.1.2.val), (e.2.1.val, e.2.2.val))))
    (hfit : ∀ e : (ZMod (F.order desc) × ZMod (F.order desc)) ×
        (ZMod (F.order desc) × ZMod (F.order desc)),
      (flatStep q (ofState s) ((e.1.1.val, e.1.2.val), (e.2.1.val, e.2.2.val))).1.length ≤ Blim) :
    ProbOracleComp.runWith
        (fun cw g => ProbComp.eval
          ((fun e => flatStep (pvwExecWire.decodeQuery cw.1 cw.2) g e) <$> sampleExpQuad F κ desc))
        (pvwExecWire.lowerQuery Blim q) (ofState s) =
      (Machine.closeEval ((M.handle q).run s)).map (Prod.map id ofState) := by
  rw [WordInterface.lowerQuery, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbComp.eval_map, pvwExecWire.decodeQuery_request,
    eval_sampleExpQuad, PMF.map_comp]
  simp only [PMF.map_comp]
  have hcomp :
      ((fun e => flatStep q (ofState s) e) ∘
        fun x : (ZMod (F.order desc) × ZMod (F.order desc)) ×
            (ZMod (F.order desc) × ZMod (F.order desc)) =>
          ((x.1.1.val, x.1.2.val), (x.2.1.val, x.2.2.val))) =
      (fun e => flatStep q (ofState s) ((e.1.1.val, e.1.2.val), (e.2.1.val, e.2.2.val))) := rfl
  rw [hcomp, ← PMF.map_comp, ← hs, PMF.map_comp]
  refine Probability.PMF.map_congr_on_support _ _ _ fun y hy => ?_
  have hmem : (pvwExecWire.reply q y.1, ofState y.2) ∈
      ((pmfQuad (sampleExpModPMF F κ desc)).map fun e =>
        flatStep q (ofState s) ((e.1.1.val, e.1.2.val), (e.2.1.val, e.2.2.val))).support := by
    rw [← hs]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨y, hy, rfl⟩
  obtain ⟨e, -, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
  have hle : (pvwExecWire.reply q y.1).length ≤ Blim := by
    have h := hfit e; rw [he] at h; exact h
  simp only [Function.comp_def, Prod.map_apply, id_eq, List.take_of_length_le hle,
    pvwExecWire.decodeReply_reply]
  rfl

private theorem eval_map_fst_runState_eq_eval_run {Flat : Type} (lim : ℕ)
    (oracle : pvwExecWire.Channel × List Bool → Flat → ProbComp (List Bool × Flat))
    (M : Machine OracleSpec.empty PVWExecSpec) (toFlat : M.State → Flat) (s0 : M.State)
    (hinit : M.init = pure s0)
    (hstep : ∀ q s,
      ProbOracleComp.runWith (fun cw g => ProbComp.eval (oracle cw g))
          (pvwExecWire.lowerQuery lim q) (toFlat s) =
        (Machine.closeEval ((M.handle q).run s)).map (Prod.map id toFlat))
    (zProg : ProbOracleComp PVWExecSpec Bool) :
    (Prod.fst <$> ProbOracleComp.runState
        (ProbOracleComp.lowerWith pvwExecWire lim zProg) oracle (toFlat s0)).eval =
      (M.run zProg).eval := by
  rw [ProbComp.eval_map]
  change PMF.map Prod.fst ((ProbOracleComp.runState (ProbOracleComp.lowerWith pvwExecWire lim zProg)
      oracle).run (toFlat s0)).eval = (M.run zProg).eval
  rw [ProbOracleComp.eval_runState,
    runWith_lowerWith_eq_map_closeEval_runFrom pvwExecWire lim _ M toFlat hstep zProg s0,
    PMF.map_comp]
  change (Machine.closeEval (M.runFrom zProg s0)).map Prod.fst = (M.run zProg).eval
  rw [Machine.run, Machine.link, hinit, ProbOracleComp.sample_pure, pure_bind,
    Machine.closeProgram_map, ProbComp.eval_map, ← Machine.closeEval]

/-- Reply-length bound for both distinguisher oracles at a DDH input `x`. -/
private noncomputable def pvwDDHReplyBound (F : PrimeOrderGroupFamily) (x : F.DDHInput) : ℕ :=
  9 * F.elemLenBound x.groupParameters + 12

/-! ### Branch 1 (`1 ∈ C`): flat state and oracle for `pvwFixedCRSMachineSampled` -/

/-- Flat state for `pvwFixedCRSMachineSampled` when `1 ∈ C` (honest receiver `1` is inactive). -/
private structure CRFlat : Type where
  hasMsgs : Bool
  m₀ : Bool
  m₁ : Bool
  hasCT : Bool
  ct : PVWSendMsg

private enc_structure encCRFlat : CRFlat where
  hasMsgs : encBool, m₀ : encBool, m₁ : encBool, hasCT : encBool, ct : encPVWSendMsg

private theorem length_encCRFlat (g : CRFlat) :
    (encCRFlat g).length = (encPVWSendMsg g.ct).length + 12 := by
  simp only [encCRFlat_apply, encCRFlatFields, length_encProd, encBool_apply,
    List.length_singleton]
  omega

private def CRFlat.ofState (B : ℕ) (st : PVWState) : CRFlat :=
  { hasMsgs := st.senderMsgs.isSome
    m₀ := match st.senderMsgs with | some m => m.m₀ | none => false
    m₁ := match st.senderMsgs with | some m => m.m₁ | none => false
    hasCT := st.senderCT.isSome
    ct := (st.senderCT.map (pvwClampSendMsg B)).getD ⟨⟨[], []⟩, ⟨[], []⟩⟩ }

private def crSendNow (C : Finset (Fin 2)) (iq : Fin 2 × OTInput Bool) (hasMsgs : Bool) : Bool :=
  decide (iq.1 ∉ C ∧ iq.1 = 0) && !hasMsgs &&
    (match iq.2 with | .send _ => true | _ => false)

private def crSendMsgs : OTInput Bool → OTMessages Bool
  | .send m => m
  | _ => ⟨false, false⟩

private def crPartyStep (C : Finset (Fin 2)) (iq : Fin 2 × OTInput Bool) (g : CRFlat) :
    List Bool × CRFlat :=
  (fotBoolPartyPort.reply none,
    { hasMsgs := g.hasMsgs || crSendNow C iq g.hasMsgs
      m₀ := if crSendNow C iq g.hasMsgs then (crSendMsgs iq.2).m₀ else g.m₀
      m₁ := if crSendNow C iq g.hasMsgs then (crSendMsgs iq.2).m₁ else g.m₁
      hasCT := g.hasCT
      ct := g.ct })

private noncomputable def crNetReplyOf (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : CRSTriple)
    (C : Finset (Fin 2)) (g : CRFlat) (i : Fin 2) :
    Fin 8 → RoutedNetR (OTOutput Bool) PVWFullNetR
  | 0 => .inl none
  | 1 => .inr (.inl (.pk none))
  | 2 => .inr (.inl .ack)
  | 3 => .inr (.inl (.ct (if (0 : Fin 2) ∈ C then none
      else if g.hasCT then some (pvwClampSendMsg (F.elemLenBound desc) g.ct) else none)))
  | 4 => .inr (.inl .ack)
  | 5 => .inr (.inl .ack)
  | 6 => .inr (.inr (.inl
      (if i ∈ C then some (clampCRS (F.elemLenBound desc) crs) else none)))
  | 7 => .inr (.inr (.inr (clampCRS (F.elemLenBound desc) crs)))

private def crDeliverPKNow (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) (k : Fin 8) (g : CRFlat) (pk : PVWRecvMsg) : Bool :=
  decide (k = 2) && decide ((0 : Fin 2) ∉ C) && g.hasMsgs && !g.hasCT &&
    F.isElem (desc, pk.a) && F.isElem (desc, pk.b)

private noncomputable def crNetStep (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) (nq : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
    (g : CRFlat) (e : (ℕ × ℕ) × (ℕ × ℕ)) : List Bool × CRFlat :=
  let B := F.toPrimeOrderGroupFamily.elemLenBound desc
  let fire := crDeliverPKNow F desc C (otNetKind nq) g (pvwOTNetQPK nq)
  (pvwOTRealNetPort.reply
      (crNetReplyOf F.toPrimeOrderGroupFamily desc crs C g (otNetParty nq) (otNetKind nq)),
    { hasMsgs := g.hasMsgs
      m₀ := g.m₀
      m₁ := g.m₁
      hasCT := g.hasCT || fire
      ct := if fire then
          pvwClampSendMsg B (pvwEncryptPair F.toPrimeOrderGroupFamily desc (clampCRS B crs)
            (pvwOTNetQPK nq) e.1.1 e.1.2 e.2.1 e.2.2 ⟨g.m₀, g.m₁⟩)
        else g.ct })

private noncomputable def crFlatStep (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) :
    PVWExecQ → CRFlat → (ℕ × ℕ) × (ℕ × ℕ) → List Bool × CRFlat
  | .inl iq, g, _ => crPartyStep C iq g
  | .inr nq, g, e => crNetStep F desc crs C nq g e

private theorem map_pvwFixedStep_cr_deliverPK (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    {crs : CRSTriple} (hcrs : ∃ H U V : F.Carrier desc,
      crs = { h := F.encode desc H, u := F.encode desc U, v := F.encode desc V })
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C)
    (κ : ℕ) (pk : PVWRecvMsg) (st : PVWState) :
    (Machine.closeEval (((pvwFixedCRSMachineSampled F desc crs κ C).handle
        (.inr (.inr (.inl (.deliverPK pk))))).run st)).map
        (fun y => (pvwExecWire.reply (.inr (.inr (.inl (.deliverPK pk)))) y.1,
          CRFlat.ofState (F.toPrimeOrderGroupFamily.elemLenBound desc) y.2)) =
      (pmfQuad (sampleExpModPMF F.toPrimeOrderGroupFamily κ desc)).map fun e =>
        crFlatStep F desc crs C (.inr (.inr (.inl (.deliverPK pk))))
          (CRFlat.ofState (F.toPrimeOrderGroupFamily.elemLenBound desc) st)
          ((e.1.1.val, e.1.2.val), (e.2.1.val, e.2.2.val)) := by
  obtain ⟨H, U, V, rfl⟩ := hcrs
  have hcl : clampCRS (F.elemLenBound desc)
      { h := F.encode desc H, u := F.encode desc U, v := F.encode desc V } =
      { h := F.encode desc H, u := F.encode desc U, v := F.encode desc V } := by
    simp only [clampCRS, clampWord_of_le (F.length_encode_le_elemLenBound desc _)]
  obtain ⟨sm, sct⟩ := st
  rcases sm with _ | ⟨m₀, m₁⟩ <;> cases sct
  · simp [pvwFixedCRSMachineSampled, pvwStep, sanitizePVWState, h0, crFlatStep, crNetStep,
      crDeliverPKNow, crNetReplyOf, otNetKind, pvwOTNetQElim, CRFlat.ofState, pvwExecWire,
      WordInterface.exec, WordInterface.sum, WordInterface.net, Sum.elim_inr, StateT.run,
      pmf_map_fun_const]
  · simp [pvwFixedCRSMachineSampled, pvwStep, sanitizePVWState, h0, crFlatStep, crNetStep,
      crDeliverPKNow, crNetReplyOf, otNetKind, pvwOTNetQElim, CRFlat.ofState, pvwExecWire,
      WordInterface.exec, WordInterface.sum, WordInterface.net, Sum.elim_inr, StateT.run,
      pmf_map_fun_const, pvwClampSendMsg_idem]
  · by_cases ha : F.isElem (desc, pk.a) = true <;> by_cases hb : F.isElem (desc, pk.b) = true
    · obtain ⟨A, _, hA⟩ := F.exists_decode_eq_some_of_isElem ha
      obtain ⟨B_el, _, hB_el⟩ := F.exists_decode_eq_some_of_isElem hb
      have hpkEq : pk = { a := F.encode desc A, b := F.encode desc B_el } := by rw [hA, hB_el]
      have hpkCl : pvwClampRecvMsg (F.elemLenBound desc)
          { a := F.encode desc A, b := F.encode desc B_el } =
          { a := F.encode desc A, b := F.encode desc B_el } :=
        pvwClampRecvMsg_encode F.toPrimeOrderGroupFamily desc A B_el
      simp only [pvwFixedCRSMachineSampled, sanitizePVWState, pvwStep, Fin.isValue, h1, h0,
        ↓reduceIte, pvwExecWire, WordInterface.exec, WordInterface.sum, WordInterface.net,
        CRFlat.ofState, StateT.run, Option.map_none, hpkEq,
        DecodablePrimeOrderGroupFamily.isElem_encode, Bool.and_self, hcl, hpkCl, bind_pure_comp,
        map_bind, Functor.map_map, Prod.map_apply, id_eq, Option.map_some, Option.map_map,
        Function.comp_def, dvd_refl, Nat.mod_mod_of_dvd, ProbOracleComp.sample_bind,
        ProbOracleComp.sample_map, Machine.closeEval_bind, Machine.closeEval_sample,
        Machine.closeEval_map, PMF.map_bind, crFlatStep, crNetStep, crNetReplyOf, otNetKind,
        pvwOTNetQElim, Sum.elim_inr, Sum.elim_inl, Option.isSome_some, Option.isSome_none,
        Option.getD_none, crDeliverPKNow, decide_true, not_false_eq_true, Bool.not_false,
        pvwOTNetQPK, Sum.elim_lam_const_lam_const, Bool.or_true, pmfQuad, sampleExpModPMF,
        PMF.bind_map, PMF.pure_map, ZMod.val_natCast]
      refine congrArg _ (funext fun s₀ => congrArg _ (funext fun t₀ =>
        congrArg _ (funext fun s₁ => ?_)))
      rw [PMF.map_comp, ← PMF.bind_pure_comp]
      refine congrArg _ (funext fun t₁ => ?_)
      dsimp only [Function.comp_def, pure]
      rw [pvwEncryptPair_mod_of_encode F.toPrimeOrderGroupFamily desc H U V A B_el]
      simp only [ZMod.val_natCast, Option.isSome_some, Option.map_some, Option.getD_some,
        pvwClampSendMsg_idem]
    all_goals
      simp [pvwFixedCRSMachineSampled, pvwStep, sanitizePVWState, h0, h1, ha, hb, crFlatStep,
        crNetStep, crDeliverPKNow, crNetReplyOf, otNetKind, pvwOTNetQPK, pvwOTNetQElim,
        CRFlat.ofState, pvwExecWire, WordInterface.exec, WordInterface.sum, WordInterface.net,
        Sum.elim_inr, StateT.run, pmf_map_fun_const]
  · simp [pvwFixedCRSMachineSampled, pvwStep, sanitizePVWState, h0, crFlatStep, crNetStep,
      crDeliverPKNow, crNetReplyOf, otNetKind, pvwOTNetQElim, CRFlat.ofState, pvwExecWire,
      WordInterface.exec, WordInterface.sum, WordInterface.net, Sum.elim_inr, StateT.run,
      pmf_map_fun_const, pvwClampSendMsg_idem]

attribute [local simp] pvwStep crFlatStep crPartyStep crSendNow crSendMsgs crNetStep crNetReplyOf
  crDeliverPKNow otNetKind pvwOTNetQPK otNetParty pvwOTNetQElim Sum.elim_inl Sum.elim_inr
  CRFlat.ofState pvwExecWire WordInterface.exec WordInterface.sum WordInterface.net
  Machine.closeEval_sample Machine.closeEval_pure ProbComp.eval_map ProbComp.eval_pure PMF.pure_map
  PMF.map_comp Function.comp_def pmf_map_fun_const pvwClampSendMsg_idem in
private theorem map_pvwFixedStep_cr (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    {crs : CRSTriple} (hcrs : ∃ H U V : F.Carrier desc,
      crs = { h := F.encode desc H, u := F.encode desc U, v := F.encode desc V })
    {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∈ C) (κ : ℕ) (q : PVWExecQ) (st : PVWState) :
    (Machine.closeEval (((pvwFixedCRSMachineSampled F desc crs κ C).handle q).run st)).map
        (fun y => (pvwExecWire.reply q y.1,
          CRFlat.ofState (F.toPrimeOrderGroupFamily.elemLenBound desc) y.2)) =
      (pmfQuad (sampleExpModPMF F.toPrimeOrderGroupFamily κ desc)).map fun e =>
        crFlatStep F desc crs C q
          (CRFlat.ofState (F.toPrimeOrderGroupFamily.elemLenBound desc) st)
          ((e.1.1.val, e.1.2.val), (e.2.1.val, e.2.2.val)) := by
  let B := F.toPrimeOrderGroupFamily.elemLenBound desc
  rcases q with ⟨i, x⟩ | (iq | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩)
  · fin_cases i
    · by_cases h0 : (0 : Fin 2) ∈ C
      · simp [pvwFixedCRSMachineSampled, StateT.run, h0, sanitizePVWState]
      · rcases x with m | _ | _ <;> cases hsm : st.senderMsgs <;>
          simp [pvwFixedCRSMachineSampled, StateT.run, h0, hsm, sanitizePVWState]
    · simp [pvwFixedCRSMachineSampled, StateT.run, h1, sanitizePVWState]
  · simp [pvwFixedCRSMachineSampled, StateT.run, sanitizePVWState]
  · simp [pvwFixedCRSMachineSampled, StateT.run, h1, sanitizePVWState]
  · by_cases h0 : (0 : Fin 2) ∈ C
    · simp [pvwFixedCRSMachineSampled, StateT.run, h0, sanitizePVWState]
    · exact map_pvwFixedStep_cr_deliverPK F desc hcrs h0 h1 κ pk st
  · by_cases h0 : (0 : Fin 2) ∈ C <;> cases hct : st.senderCT <;>
      simp [pvwFixedCRSMachineSampled, StateT.run, h0, hct, sanitizePVWState]
  · simp [pvwFixedCRSMachineSampled, StateT.run, h1, sanitizePVWState]
  · simp [pvwFixedCRSMachineSampled, StateT.run, h1, sanitizePVWState]
  · by_cases hi : i ∈ C <;> simp [pvwFixedCRSMachineSampled, StateT.run, hi, sanitizePVWState]
  · simp [pvwFixedCRSMachineSampled, StateT.run, sanitizePVWState]

private theorem computable_otNetReply_raw {α : Type} {enc : α ↪ List Bool} {r : α → PVWNetR}
    (hr : ComputableInPolyTime r enc pvwOTRawNetPort.reply) :
    ComputableInPolyTime (fun a => pvwOTRealNetPort.reply (.inr (.inl (r a)))) enc encBits :=
  ((ComputableInPolyTime.sumInr fotBoolPartyPort.reply
      (encSum pvwOTRawNetPort.reply (encSum (encSilentOption encCRSTriple) encCRSTriple))).comp
    ((ComputableInPolyTime.sumInl pvwOTRawNetPort.reply
      (encSum (encSilentOption encCRSTriple) encCRSTriple)).comp hr)).encoding_comp

private theorem computable_otNetReply_crs {α : Type} {enc : α ↪ List Bool}
    {r : α → Option CRSTriple ⊕ CRSTriple}
    (hr : ComputableInPolyTime r enc (encSum (encSilentOption encCRSTriple) encCRSTriple)) :
    ComputableInPolyTime (fun a => pvwOTRealNetPort.reply (.inr (.inr (r a)))) enc encBits :=
  ((ComputableInPolyTime.sumInr fotBoolPartyPort.reply
      (encSum pvwOTRawNetPort.reply (encSum (encSilentOption encCRSTriple) encCRSTriple))).comp
    ((ComputableInPolyTime.sumInr pvwOTRawNetPort.reply
      (encSum (encSilentOption encCRSTriple) encCRSTriple)).comp hr)).encoding_comp

private theorem computable_crNetReply (F : PrimeOrderGroupFamily) (C : Finset (Fin 2))
    {α : Type} {enc : α ↪ List Bool} {desc : α → F.Desc} {crs : α → CRSTriple}
    {g : α → CRFlat} {i : α → Fin 2} {k : α → Fin 8}
    (hdesc : ComputableInPolyTime desc enc F.encDesc)
    (hcrs : ComputableInPolyTime crs enc encCRSTriple)
    (hg : ComputableInPolyTime g enc encCRFlat)
    (hi : ComputableInPolyTime i enc (encFinite (Fin 2)))
    (hk : ComputableInPolyTime k enc (encFinite (Fin 8))) :
    ComputableInPolyTime (fun a => pvwOTRealNetPort.reply
      (crNetReplyOf F (desc a) (crs a) C (g a) (i a) (k a))) enc encBits := by
  have hmem : ComputableInPolyTime (fun a => decide (i a ∈ C)) enc encBool :=
    (ComputableInPolyTime.of_finite (fun j : Fin 2 => decide (j ∈ C))).comp hi
  refine ComputableInPolyTime.finite_cases
    (branch := fun c a => pvwOTRealNetPort.reply
      (crNetReplyOf F (desc a) (crs a) C (g a) (i a) c)) hk fun c => ?_
  fin_cases c
  · exact .const (pvwOTRealNetPort.reply (.inl none))
  · exact .const (pvwOTRealNetPort.reply (.inr (.inl (.pk none))))
  · exact .const (pvwOTRealNetPort.reply (.inr (.inl .ack)))
  · exact computable_otNetReply_raw
      (by by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte] <;> fun_prop)
  · exact .const (pvwOTRealNetPort.reply (.inr (.inl .ack)))
  · exact .const (pvwOTRealNetPort.reply (.inr (.inl .ack)))
  · exact computable_otNetReply_crs (by fun_prop)
  · exact computable_otNetReply_crs (by fun_prop)

private theorem computable_crPartyStep (C : Finset (Fin 2)) {α : Type} {enc : α ↪ List Bool}
    {iq : α → Fin 2 × OTInput Bool} {g : α → CRFlat}
    (hiq : ComputableInPolyTime iq enc fotBoolPartyPort.query)
    (hg : ComputableInPolyTime g enc encCRFlat) :
    ComputableInPolyTime (fun a => crPartyStep C (iq a) (g a)) enc (encProd encBits encCRFlat) := by
  have := finite_otInputBool
  have hsn : ComputableInPolyTime (fun a => crSendNow C (iq a) (g a).hasMsgs) enc encBool :=
    (ComputableInPolyTime.of_finite
      (fun t : (Fin 2 × OTInput Bool) × Bool => crSendNow C t.1 t.2)).comp
      (hiq.prod (by fun_prop))
  have hm : ComputableInPolyTime (fun a => crSendMsgs (iq a).2) enc encOTBoolMsgs :=
    (ComputableInPolyTime.of_finite
      (fun p : Fin 2 × OTInput Bool => crSendMsgs p.2)).comp hiq
  unfold crPartyStep; fun_prop

private theorem computable_crNetStep (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    {α : Type} {enc : α ↪ List Bool} {desc : α → F.Desc} {crs : α → CRSTriple}
    {nq : α → RoutedNetQ 2 (OTInput Bool) PVWFullNetQ} {g : α → CRFlat}
    {e : α → (ℕ × ℕ) × (ℕ × ℕ)}
    (hdesc : ComputableInPolyTime desc enc F.encDesc)
    (hcrs : ComputableInPolyTime crs enc encCRSTriple)
    (hnq : ComputableInPolyTime nq enc pvwOTRealNetPort.query)
    (hg : ComputableInPolyTime g enc encCRFlat)
    (he : ComputableInPolyTime e enc encNatQuad) :
    ComputableInPolyTime (fun a => crNetStep F (desc a) (crs a) C (nq a) (g a) (e a))
      enc (encProd encBits encCRFlat) := by
  have hk : ComputableInPolyTime (fun a => otNetKind (nq a)) enc (encFinite (Fin 8)) := by
    fun_prop
  have hpk : ComputableInPolyTime (fun a => pvwOTNetQPK (nq a)) enc encPVWRecvMsg := by
    fun_prop
  have hi : ComputableInPolyTime (fun a => otNetParty (nq a)) enc (encFinite (Fin 2)) := by
    fun_prop
  have hk2 : ComputableInPolyTime (fun a => decide (otNetKind (nq a) = 2)) enc encBool :=
    (ComputableInPolyTime.of_finite (fun k : Fin 8 => decide (k = 2))).comp hk
  have hfire : ComputableInPolyTime
      (fun a => crDeliverPKNow F (desc a) C (otNetKind (nq a)) (g a) (pvwOTNetQPK (nq a)))
      enc encBool := by
    unfold crDeliverPKNow; fun_prop
  have hrep := computable_crNetReply F.toPrimeOrderGroupFamily C hdesc hcrs hg hi hk
  unfold crNetStep; dsimp only; fun_prop

private theorem length_crFlatStep_le (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) (q : PVWExecQ) (g : CRFlat) (e : (ℕ × ℕ) × (ℕ × ℕ)) :
    (crFlatStep F desc crs C q g e).1.length ≤
        9 * F.toPrimeOrderGroupFamily.elemLenBound desc + 12 ∧
      (encCRFlat (crFlatStep F desc crs C q g e).2).length ≤
        (encCRFlat g).length + (9 * F.toPrimeOrderGroupFamily.elemLenBound desc + 16) := by
  let B := F.toPrimeOrderGroupFamily.elemLenBound desc
  rcases q with iq | nq
  · refine ⟨(length_fotBoolPartyPort_reply_le _).trans (by omega), ?_⟩
    simp only [crFlatStep, crPartyStep, length_encCRFlat]; omega
  · have hfits : PVWOTReplyFits B
        (crNetReplyOf F.toPrimeOrderGroupFamily desc crs C g (otNetParty nq) (otNetKind nq)) := by
      generalize otNetKind nq = k
      fin_cases k
      · trivial
      · trivial
      · trivial
      · simp only [crNetReplyOf]
        split_ifs
        · trivial
        · exact length_pvwClampSendMsg_le B g.ct
        · trivial
      · trivial
      · trivial
      · simp only [crNetReplyOf]; split_ifs
        · exact length_clampCRS_le B crs
        · trivial
      · exact length_clampCRS_le B crs
    refine ⟨length_pvwOTRealNetPort_reply_le hfits, ?_⟩
    simp only [crFlatStep, crNetStep, length_encCRFlat]
    split_ifs
    · obtain ⟨h1, h2, h3, h4⟩ := length_pvwClampSendMsg_le B
        (pvwEncryptPair F.toPrimeOrderGroupFamily desc (clampCRS B crs) (pvwOTNetQPK nq)
          e.1.1 e.1.2 e.2.1 e.2.2 ⟨g.m₀, g.m₁⟩)
      dsimp only [B] at h1 h2 h3 h4
      rw [length_encPVWSendMsg]; omega
    · omega

private def ddhPVWCRS (F : PrimeOrderGroupFamily) (x : F.DDHInput) : CRSTriple :=
  { h := F.encode x.groupParameters x.leftPublic
    u := F.encode x.groupParameters x.rightPublic
    v := F.encode x.groupParameters x.candidateShared }

private noncomputable def crOracle (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (a : F.toPrimeOrderGroupFamily.DDHInput × List Bool)
    (req : pvwExecWire.Channel × List Bool) : StateT CRFlat ProbComp (List Bool) := fun g =>
  (fun e => crFlatStep F a.1.groupParameters (ddhPVWCRS F.toPrimeOrderGroupFamily a.1) C
      (pvwExecWire.decodeQuery req.1 req.2) g e) <$>
    sampleExpQuad F.toPrimeOrderGroupFamily a.1.secParam a.1.groupParameters

private theorem isPPTOn_crOracle (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2)) :
    IsPPTOn
      (encHandlerCall (encProd F.toPrimeOrderGroupFamily.encDDHInput encBits)
        (encFinite pvwExecWire.Channel) encCRFlat)
      (encProd encBits encCRFlat)
      (fun p : (F.toPrimeOrderGroupFamily.DDHInput × List Bool) ×
          (pvwExecWire.Channel × List Bool) × CRFlat =>
        crOracle F C p.1 p.2.1 p.2.2) := by
  let Fp := F.toPrimeOrderGroupFamily
  let eH := encHandlerCall (encProd Fp.encDDHInput encBits) (encFinite pvwExecWire.Channel)
    encCRFlat
  have hx : ComputableInPolyTime
      (fun p : (Fp.DDHInput × List Bool) × (pvwExecWire.Channel × List Bool) × CRFlat => p.1.1)
      eH Fp.encDDHInput := by unfold eH encHandlerCall; fun_prop
  have hchan : ComputableInPolyTime
      (fun p : (Fp.DDHInput × List Bool) × (pvwExecWire.Channel × List Bool) × CRFlat => p.2.1.1)
      eH (encFinite pvwExecWire.Channel) := by unfold eH encHandlerCall; fun_prop
  have hreq : ComputableInPolyTime
      (fun p : (Fp.DDHInput × List Bool) × (pvwExecWire.Channel × List Bool) × CRFlat => p.2.1.2)
      eH encBits := by unfold eH encHandlerCall; fun_prop
  have hg : ComputableInPolyTime
      (fun p : (Fp.DDHInput × List Bool) × (pvwExecWire.Channel × List Bool) × CRFlat => p.2.2)
      eH encCRFlat := by unfold eH encHandlerCall; fun_prop
  have hstep : ComputableInPolyTime
      (fun z : ((Fp.DDHInput × List Bool) × (pvwExecWire.Channel × List Bool) × CRFlat) ×
          ((ℕ × ℕ) × (ℕ × ℕ)) =>
        crFlatStep F z.1.1.1.groupParameters (ddhPVWCRS Fp z.1.1.1) C
          (pvwExecWire.decodeQuery z.1.2.1.1 z.1.2.1.2) z.1.2.2 z.2)
      (encProd eH encNatQuad) (encProd encBits encCRFlat) := by
    have hx' := hx.comp (ComputableInPolyTime.fst eH encNatQuad)
    have hdesc := Fp.encDDHInput_groupParameters_polyTime hx'
    have hcrs : ComputableInPolyTime (fun z => ddhPVWCRS Fp z.1.1.1) (encProd eH encNatQuad)
        encCRSTriple :=
      encCRSTriple_mk_polyTime (Fp.encDDHInput_leftPublic_polyTime hx')
        (Fp.encDDHInput_rightPublic_polyTime hx') (Fp.encDDHInput_candidateShared_polyTime hx')
    have hreq' := hreq.comp (ComputableInPolyTime.fst eH encNatQuad)
    have hg' := hg.comp (ComputableInPolyTime.fst eH encNatQuad)
    refine ComputableInPolyTime.finite_cases
      (tag := fun z : ((Fp.DDHInput × List Bool) × (pvwExecWire.Channel × List Bool) × CRFlat) ×
          ((ℕ × ℕ) × (ℕ × ℕ)) => z.1.2.1.1)
      (branch := fun c z => crFlatStep F z.1.1.1.groupParameters (ddhPVWCRS Fp z.1.1.1) C
        (pvwExecWire.decodeQuery c z.1.2.1.2) z.1.2.2 z.2)
      (hchan.comp (ComputableInPolyTime.fst eH encNatQuad)) fun c => ?_
    rcases c with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · exact computable_crPartyStep C
        (fotBoolPartyPort.queryDecoder.computableInPolyTime.comp hreq') hg'
    · exact computable_crNetStep F C hdesc hcrs
        (pvwOTRealNetPort.queryDecoder.computableInPolyTime.comp hreq') hg'
        (ComputableInPolyTime.snd eH encNatQuad)
  exact (isPPTOn_sampleExpQuad Fp (Fp.encDDHInput_secParam_polyTime hx)
    (Fp.encDDHInput_groupParameters_polyTime hx)).map_with hstep

private theorem runWith_crOracle_lowerQuery (F : DecodablePrimeOrderGroupFamily)
    {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∈ C)
    (a : F.toPrimeOrderGroupFamily.DDHInput × List Bool) (q : PVWExecQ) (s : PVWState) :
    let Fp := F.toPrimeOrderGroupFamily
    let B := Fp.elemLenBound a.1.groupParameters
    let M := pvwFixedCRSMachineSampled F a.1.groupParameters (ddhPVWCRS Fp a.1) a.1.secParam C
    ProbOracleComp.runWith (fun cw g => ProbComp.eval (crOracle F C a cw g))
        (pvwExecWire.lowerQuery (pvwDDHReplyBound Fp a.1) q) (CRFlat.ofState B s) =
      (Machine.closeEval ((M.handle q).run s)).map
        (Prod.map id (CRFlat.ofState B : M.State → CRFlat)) := by
  intro Fp B M
  refine runWith_flatStep_lowerQuery Fp a.1.secParam a.1.groupParameters (pvwDDHReplyBound Fp a.1)
    M (CRFlat.ofState B) (crFlatStep F a.1.groupParameters (ddhPVWCRS Fp a.1) C) q s ?_ ?_
  · exact map_pvwFixedStep_cr F a.1.groupParameters
      ⟨a.1.leftPublic, a.1.rightPublic, a.1.candidateShared, rfl⟩ h1 a.1.secParam q s
  · intro e
    exact (length_crFlatStep_le F a.1.groupParameters (ddhPVWCRS Fp a.1) C q (CRFlat.ofState B s)
      ((e.1.1.val, e.1.2.val), (e.2.1.val, e.2.2.val))).1

private theorem isPPT_pvwDDHDistinguisherSampled_cr (F : DecodablePrimeOrderGroupFamily)
    {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∈ C) {Z : PVWEnvironment}
    {draw : Computational.Sampler} (hZ : Z.IsPPT fotBoolPartyPort pvwOTRealNetPort)
    (hdraw : IsPPTOn encUnary encBits draw) :
    (pvwDDHDistinguisherSampled F C Z draw).IsPPT := by
  let Fp := F.toPrimeOrderGroupFamily
  let pairEnc := encProd Fp.encDDHInput encBits
  have hdesc : ComputableInPolyTime (fun a : Fp.DDHInput × List Bool => a.1.groupParameters)
      pairEnc Fp.encDesc :=
    Fp.encDDHInput_groupParameters_polyTime (ComputableInPolyTime.fst Fp.encDDHInput encBits)
  have hB : ComputableInPolyTime (fun a : Fp.DDHInput × List Bool =>
      Fp.elemLenBound a.1.groupParameters) pairEnc encUnary :=
    Fp.computableInPolyTime_elemLenBound hdesc
  have hprep : ComputableInPolyTime
      (fun a : Fp.DDHInput × List Bool =>
        ({ secParam := a.1.secParam, replyBound := pvwDDHReplyBound Fp a.1, aux := a.2 } :
          EnvParam)) pairEnc encEnvParam := by
    have hsec : ComputableInPolyTime (fun a : Fp.DDHInput × List Bool => a.1.secParam)
        pairEnc encUnary :=
      Fp.encDDHInput_secParam_polyTime (ComputableInPolyTime.fst Fp.encDDHInput encBits)
    unfold pvwDDHReplyBound; fun_prop
  have hres : ComputableInPolyTime
      (fun p : (Fp.DDHInput × List Bool) × List Bool =>
        9 * Fp.elemLenBound p.1.1.groupParameters + 16)
      (encProd pairEnc encBits) encUnary := by
    have hB' := hB.comp (ComputableInPolyTime.fst pairEnc encBits); fun_prop
  have hrun := hZ.isPPTOn_runState (oracle := crOracle F C)
    (initial := fun _ => (⟨false, false, false, false, ⟨⟨[], []⟩, ⟨[], []⟩⟩⟩ : CRFlat))
    (resources := fun a _ => 9 * Fp.elemLenBound a.1.groupParameters + 16)
    hprep (isPPTOn_crOracle F C) (.const _) (fun _ _ => True) (fun _ => trivial) hres
    (fun a req g _ y hy => by
      simp only [crOracle, ProbComp.eval_map, PMF.mem_support_map_iff] at hy
      obtain ⟨e, -, rfl⟩ := hy
      have hlen := length_crFlatStep_le F a.1.groupParameters (ddhPVWCRS Fp a.1) C
        (pvwExecWire.decodeQuery req.1 req.2) g e
      exact ⟨trivial, hlen.1.trans (Nat.add_le_add_left (show 12 ≤ 16 by decide) _), hlen.2⟩)
  have hclosed : IsPPTOn (encProd Fp.encDDHInput encBits) encBool
      (fun a : Fp.DDHInput × List Bool =>
        (pvwFixedCRSMachineSampled F a.1.groupParameters (ddhPVWCRS Fp a.1) a.1.secParam C).run
          (Z a.1.secParam a.2)) :=
    (hrun.map (ComputableInPolyTime.fst encBool encCRFlat)).congr fun a =>
      eval_map_fst_runState_eq_eval_run (pvwDDHReplyBound Fp a.1) (crOracle F C a)
        (pvwFixedCRSMachineSampled F a.1.groupParameters (ddhPVWCRS Fp a.1) a.1.secParam C)
        (CRFlat.ofState (Fp.elemLenBound a.1.groupParameters)) {} rfl
        (runWith_crOracle_lowerQuery F h1 a) (Z a.1.secParam a.2)
  refine (IsPPTOn.bind_with
      (second := fun (x : Fp.DDHInput) (z : List Bool) =>
        (pvwFixedCRSMachineSampled F x.groupParameters (ddhPVWCRS Fp x) x.secParam C).run
          (Z x.secParam z))
      (hdraw.preprocess (Fp.encDDHInput_secParam_polyTime .id')) hclosed).congr
    fun x => ?_
  simp only [pvwDDHDistinguisherSampled, h1, ↓reduceIte, ddhPVWCRS, Fp]

/-! ### Branch 2 (`1 ∉ C`): flat state and oracle for `pvwBothHonestMachineSampled` -/

/-- Flat state for `pvwBothHonestMachineSampled` (`1 ∉ C`). -/
private structure BHFlat : Type where
  hasMsgs : Bool
  m₀ : Bool
  m₁ : Bool
  hasBit : Bool
  bit : Bool
  hasOut : Bool
  outDelivered : Bool
  outBit : Bool
  hasCT : Bool
  ct : PVWSendMsg

private enc_structure encBHFlat : BHFlat where
  hasMsgs : encBool, m₀ : encBool, m₁ : encBool, hasBit : encBool, bit : encBool,
  hasOut : encBool, outDelivered : encBool, outBit : encBool, hasCT : encBool, ct : encPVWSendMsg

private theorem length_encBHFlat (g : BHFlat) :
    (encBHFlat g).length = (encPVWSendMsg g.ct).length + 27 := by
  simp only [encBHFlat_apply, encBHFlatFields, length_encProd, encBool_apply,
    List.length_singleton]
  omega

private def BHFlat.ofState (st : PVWBothHonestState) : BHFlat :=
  { hasMsgs := st.senderMsgs.isSome
    m₀ := match st.senderMsgs with | some m => m.m₀ | none => false
    m₁ := match st.senderMsgs with | some m => m.m₁ | none => false
    hasBit := st.recvBit.isSome
    bit := st.recvBit.getD false
    hasOut := st.recvOut.isSome
    outDelivered := match st.recvOut with | some (.delivered _) => true | _ => false
    outBit := match st.recvOut with | some (.delivered v) => v | _ => false
    hasCT := st.senderCT.isSome
    ct := st.senderCT.getD ⟨⟨[], []⟩, ⟨[], []⟩⟩ }

private def bhSendNow (iq : Fin 2 × OTInput Bool) (hasMsgs : Bool) : Bool :=
  decide (iq.1 = 0) && !hasMsgs && (match iq.2 with | .send _ => true | _ => false)

private def bhChooseNow (iq : Fin 2 × OTInput Bool) (hasBit : Bool) : Bool :=
  decide (iq.1 ≠ 0) && !hasBit && (match iq.2 with | .choose _ => true | _ => false)

private def bhChooseBit : OTInput Bool → Bool
  | .choose b => b
  | _ => false

private def bhPartyReplyWord (iq : Fin 2 × OTInput Bool) (hasOut outDel outBit : Bool) :
    List Bool :=
  fotBoolPartyPort.reply
    (if iq.1 = 0 then none
     else match iq.2 with
       | .query => if hasOut then some (if outDel then .delivered outBit else .aborted) else none
       | _ => none)

private def bhPartyStep (iq : Fin 2 × OTInput Bool) (g : BHFlat) : List Bool × BHFlat :=
  (bhPartyReplyWord iq g.hasOut g.outDelivered g.outBit,
    { hasMsgs := g.hasMsgs || bhSendNow iq g.hasMsgs
      m₀ := if bhSendNow iq g.hasMsgs then (crSendMsgs iq.2).m₀ else g.m₀
      m₁ := if bhSendNow iq g.hasMsgs then (crSendMsgs iq.2).m₁ else g.m₁
      hasBit := g.hasBit || bhChooseNow iq g.hasBit
      bit := if bhChooseNow iq g.hasBit then bhChooseBit iq.2 else g.bit
      hasOut := g.hasOut
      outDelivered := g.outDelivered
      outBit := g.outBit
      hasCT := g.hasCT
      ct := g.ct })

private noncomputable def bhNetReplyOf (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : CRSTriple)
    (pk₀ : PVWRecvMsg) (g : BHFlat) : Fin 8 → RoutedNetR (OTOutput Bool) PVWFullNetR
  | 0 => .inl none
  | 1 => .inr (.inl (.pk (if g.hasBit then some (pvwClampRecvMsg (F.elemLenBound desc) pk₀)
      else none)))
  | 2 => .inr (.inl .ack)
  | 3 => .inr (.inl (.ct (if g.hasCT then some (pvwClampSendMsg (F.elemLenBound desc) g.ct)
      else none)))
  | 4 => .inr (.inl .ack)
  | 5 => .inr (.inl .ack)
  | 6 => .inr (.inr (.inl none))
  | 7 => .inr (.inr (.inr (clampCRS (F.elemLenBound desc) crs)))

private noncomputable def bhDeliverPKNow (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (pk₀ : PVWRecvMsg) (k : Fin 8) (g : BHFlat) (pk : PVWRecvMsg) : Bool :=
  decide (k = 2) && g.hasMsgs && !g.hasCT && g.hasBit &&
    (pk == pvwClampRecvMsg (F.elemLenBound desc) pk₀)

private def bhDeliverCTNow (k : Fin 8) (g : BHFlat) (ct : PVWSendMsg) : Bool :=
  decide (k = 4) && !g.hasOut && g.hasMsgs && g.hasBit && g.hasCT && (g.ct == ct)

private def bhAbortNow (k : Fin 8) (g : BHFlat) : Bool :=
  decide (k = 5) && !g.hasOut

private noncomputable def bhNetStep (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : CRSTriple)
    (pk₀ : PVWRecvMsg) (nq : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (g : BHFlat)
    (e : (ℕ × ℕ) × (ℕ × ℕ)) : List Bool × BHFlat :=
  let B := F.elemLenBound desc
  let k := otNetKind nq
  let dpk := bhDeliverPKNow F desc pk₀ k g (pvwOTNetQPK nq)
  let dct := bhDeliverCTNow k g (pvwOTNetQCT nq)
  let ab := bhAbortNow k g
  (pvwOTRealNetPort.reply (bhNetReplyOf F desc crs pk₀ g k),
    { hasMsgs := g.hasMsgs
      m₀ := g.m₀
      m₁ := g.m₁
      hasBit := g.hasBit
      bit := g.bit
      hasOut := g.hasOut || dct || ab
      outDelivered := if dct then true else if ab then false else g.outDelivered
      outBit := if dct then (if g.bit then g.m₁ else g.m₀) else g.outBit
      hasCT := g.hasCT || dpk
      ct := if dpk then
          pvwClampSendMsg B
            (pvwEncryptPair F desc (clampCRS B crs) (pvwClampRecvMsg B pk₀)
              e.1.1 e.1.2 e.2.1 e.2.2 ⟨g.m₀, g.m₁⟩)
        else g.ct })

private noncomputable def bhFlatStep (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : CRSTriple)
    (pk₀ : PVWRecvMsg) : PVWExecQ → BHFlat → (ℕ × ℕ) × (ℕ × ℕ) → List Bool × BHFlat
  | .inl iq, g, _ => bhPartyStep iq g
  | .inr nq, g, e => bhNetStep F desc crs pk₀ nq g e

attribute [local simp] pvwBothHonestMachineSampled bhFlatStep bhPartyStep bhPartyReplyWord
  bhSendNow bhChooseNow bhChooseBit crSendMsgs bhNetStep bhNetReplyOf bhDeliverPKNow
  bhDeliverCTNow bhAbortNow otNetKind pvwOTNetQPK pvwOTNetQCT otNetParty pvwOTNetQElim Sum.elim_inl
  Sum.elim_inr BHFlat.ofState pvwExecWire WordInterface.exec WordInterface.sum WordInterface.net
  StateT.run Machine.closeEval_pure ProbComp.eval_pure PMF.pure_map PMF.map_comp Function.comp_def
  beq_eq_decide OTMessages.select in
private theorem map_pvwBothHonestStep_party (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (κ : ℕ) (pk₀ : PVWRecvMsg)
    (iq : Fin 2 × OTInput Bool) (st : PVWBothHonestState) :
    (Machine.closeEval
        (((pvwBothHonestMachineSampled F desc crs κ pk₀ false).handle (.inl iq)).run st)).map
        (fun y => (pvwExecWire.reply (.inl iq) y.1, BHFlat.ofState y.2)) =
      PMF.pure (bhPartyStep iq (.ofState st)) := by
  obtain ⟨i, x⟩ := iq
  obtain ⟨sm, sct, rb, ro⟩ := st
  by_cases hi : i = 0
  · subst hi; rcases x with m | b | _ <;> rcases sm with _ | m₀ <;> simp
  · rcases x with m | b | _
    · simp [hi]
    · rcases rb with _ | b₀ <;> simp [hi]
    · rcases ro with _ | (_ | v) <;> simp [hi]

private theorem map_pvwBothHonestStep_deliverPK (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {crs : CRSTriple} (hcrs : ∃ H U V : F.Carrier desc,
      crs = { h := F.encode desc H, u := F.encode desc U, v := F.encode desc V })
    (κ : ℕ) {pk₀ : PVWRecvMsg}
    (hpk₀ : ∃ A B : F.Carrier desc, pk₀ = { a := F.encode desc A, b := F.encode desc B })
    (pk : PVWRecvMsg) (st : PVWBothHonestState) :
    (Machine.closeEval (((pvwBothHonestMachineSampled F desc crs κ pk₀ false).handle
        (.inr (.inr (.inl (.deliverPK pk))))).run st)).map
        (fun y => (pvwExecWire.reply (.inr (.inr (.inl (.deliverPK pk)))) y.1,
          BHFlat.ofState y.2)) =
      (pmfQuad (sampleExpModPMF F κ desc)).map fun e =>
        bhFlatStep F desc crs pk₀ (.inr (.inr (.inl (.deliverPK pk)))) (.ofState st)
          ((e.1.1.val, e.1.2.val), (e.2.1.val, e.2.2.val)) := by
  obtain ⟨H, U, V, rfl⟩ := hcrs
  obtain ⟨A, B_el, rfl⟩ := hpk₀
  have hcl : clampCRS (F.elemLenBound desc)
      { h := F.encode desc H, u := F.encode desc U, v := F.encode desc V } =
      { h := F.encode desc H, u := F.encode desc U, v := F.encode desc V } := by
    simp only [clampCRS, clampWord_of_le (F.length_encode_le_elemLenBound desc _)]
  have hpkCl : pvwClampRecvMsg (F.elemLenBound desc)
      { a := F.encode desc A, b := F.encode desc B_el } =
      { a := F.encode desc A, b := F.encode desc B_el } :=
    pvwClampRecvMsg_encode F desc A B_el
  rcases st with ⟨sm, sct, rb, ro⟩
  rcases sm with _ | ⟨m₀, m₁⟩
  · simp [pvwBothHonestMachineSampled, StateT.run, Machine.closeEval_pure, pmf_map_fun_const,
      bhFlatStep, bhNetStep, bhDeliverPKNow, bhDeliverCTNow, bhAbortNow, bhNetReplyOf, otNetKind,
      pvwOTNetQCT, pvwOTNetQElim, BHFlat.ofState, pvwExecWire, WordInterface.exec,
      WordInterface.sum, WordInterface.net, Sum.elim_inl, Sum.elim_inr]
  · rcases sct with _ | c₀
    · rcases rb with _ | b
      · simp [pvwBothHonestMachineSampled, StateT.run, Machine.closeEval_pure, pmf_map_fun_const,
          bhFlatStep, bhNetStep, bhDeliverPKNow, bhDeliverCTNow, bhAbortNow, bhNetReplyOf,
          otNetKind, pvwOTNetQCT, pvwOTNetQElim, BHFlat.ofState, pvwExecWire, WordInterface.exec,
          WordInterface.sum, WordInterface.net, Sum.elim_inl, Sum.elim_inr]
      · by_cases hpk : pk = { a := F.encode desc A, b := F.encode desc B_el }
        · simp only [pvwBothHonestMachineSampled, Fin.isValue, Option.isNone_iff_eq_none,
            Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true, ↓dreduceIte,
            pvwSampleEncPairSampled, hpkCl, pvwExecWire, WordInterface.exec, WordInterface.sum,
            WordInterface.net, BHFlat.ofState, StateT.run, Option.isSome_some, hpk, BEq.rfl,
            Bool.and_self, ↓reduceIte, hcl, bind_pure_comp, ProbOracleComp.sample_bind,
            ProbOracleComp.sample_map, map_bind, Functor.map_map, Machine.closeEval_bind,
            Machine.closeEval_sample, Machine.closeEval_map, PMF.map_bind, bhFlatStep, bhNetStep,
            bhNetReplyOf, otNetKind, pvwOTNetQElim, Sum.elim_inr, Sum.elim_inl, Option.getD_some,
            Option.isSome_none, Option.getD_none, bhDeliverCTNow, Fin.reduceEq, decide_false,
            Option.not_isSome, Bool.false_and, Bool.and_true, pvwOTNetQCT, id_eq,
            Sum.elim_lam_const_lam_const, Bool.or_false, bhAbortNow, bhDeliverPKNow, decide_true,
            Bool.not_false, pvwOTNetQPK, Bool.or_true, pmfQuad, sampleExpModPMF, PMF.bind_map,
            Function.comp_def, PMF.pure_map, ZMod.val_natCast]
          refine congrArg _ (funext fun s₀ => congrArg _ (funext fun t₀ =>
            congrArg _ (funext fun s₁ => ?_)))
          rw [PMF.map_comp, ← PMF.bind_pure_comp]
          refine congrArg _ (funext fun t₁ => ?_)
          dsimp only [Function.comp_def, pure]
          rw [pvwEncryptPair_mod_of_encode F desc H U V A B_el]
          simp only [ZMod.val_natCast, Option.isSome_some, Option.getD_some]
        · simp [pvwBothHonestMachineSampled, StateT.run, hpkCl, hpk, beq_eq_decide,
            Machine.closeEval_pure, pmf_map_fun_const, bhFlatStep, bhNetStep, bhDeliverPKNow,
            bhDeliverCTNow, bhAbortNow, bhNetReplyOf, otNetKind, pvwOTNetQPK, pvwOTNetQCT,
            pvwOTNetQElim, BHFlat.ofState, pvwExecWire, WordInterface.exec, WordInterface.sum,
            WordInterface.net, Sum.elim_inl, Sum.elim_inr]
    · simp [pvwBothHonestMachineSampled, StateT.run, Machine.closeEval_pure, pmf_map_fun_const,
        bhFlatStep, bhNetStep, bhDeliverPKNow, bhDeliverCTNow, bhAbortNow, bhNetReplyOf, otNetKind,
        pvwOTNetQCT, pvwOTNetQElim, BHFlat.ofState, pvwExecWire, WordInterface.exec,
        WordInterface.sum, WordInterface.net, Sum.elim_inl, Sum.elim_inr]

attribute [local simp] pvwBothHonestMachineSampled bhFlatStep bhNetStep bhNetReplyOf bhDeliverPKNow
  bhDeliverCTNow bhAbortNow otNetKind pvwOTNetQPK pvwOTNetQCT otNetParty pvwOTNetQElim Sum.elim_inl
  Sum.elim_inr BHFlat.ofState pvwExecWire WordInterface.exec WordInterface.sum WordInterface.net
  StateT.run Machine.closeEval_pure PMF.pure_map PMF.map_comp Function.comp_def beq_eq_decide
  OTMessages.select in
private theorem map_pvwBothHonestStep_net (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {crs : CRSTriple} (hcrs : ∃ H U V : F.Carrier desc,
      crs = { h := F.encode desc H, u := F.encode desc U, v := F.encode desc V })
    (κ : ℕ) {pk₀ : PVWRecvMsg}
    (hpk₀ : ∃ A B : F.Carrier desc, pk₀ = { a := F.encode desc A, b := F.encode desc B })
    (nq : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (st : PVWBothHonestState) :
    (Machine.closeEval
        (((pvwBothHonestMachineSampled F desc crs κ pk₀ false).handle (.inr nq)).run st)).map
        (fun y => (pvwExecWire.reply (.inr nq) y.1, BHFlat.ofState y.2)) =
      (pmfQuad (sampleExpModPMF F κ desc)).map fun e =>
        bhFlatStep F desc crs pk₀ (.inr nq) (.ofState st)
          ((e.1.1.val, e.1.2.val), (e.2.1.val, e.2.2.val)) := by
  rcases nq with iq | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
  · simp [pmf_map_fun_const]
  · rcases st with ⟨sm, sct, rb, ro⟩; rcases rb with _ | b <;> simp [pmf_map_fun_const]
  · exact map_pvwBothHonestStep_deliverPK F desc hcrs κ hpk₀ pk st
  · rcases st with ⟨sm, sct, rb, ro⟩; rcases sct with _ | c₀ <;> simp [pmf_map_fun_const]
  · rcases st with ⟨sm, sct, rb, ro⟩
    rcases ro with _ | o
    · rcases sm with _ | ⟨m₀, m₁⟩
      · simp [pmf_map_fun_const]
      · rcases rb with _ | b
        · simp [pmf_map_fun_const]
        · rcases sct with _ | c₀
          · simp [pmf_map_fun_const]
          · by_cases hct : c₀ = ct <;> simp [hct, pmf_map_fun_const]
    · simp [pmf_map_fun_const]
  · rcases st with ⟨sm, sct, rb, ro⟩; rcases ro with _ | o <;> simp [pmf_map_fun_const]
  · simp [pmf_map_fun_const]
  · simp [pmf_map_fun_const]

private theorem map_pvwBothHonestStep (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {crs : CRSTriple} (hcrs : ∃ H U V : F.Carrier desc,
      crs = { h := F.encode desc H, u := F.encode desc U, v := F.encode desc V })
    (κ : ℕ) {pk₀ : PVWRecvMsg}
    (hpk₀ : ∃ A B : F.Carrier desc, pk₀ = { a := F.encode desc A, b := F.encode desc B })
    (q : PVWExecQ) (st : PVWBothHonestState) :
    (Machine.closeEval (((pvwBothHonestMachineSampled F desc crs κ pk₀ false).handle q).run
        st)).map (fun y => (pvwExecWire.reply q y.1, BHFlat.ofState y.2)) =
      (pmfQuad (sampleExpModPMF F κ desc)).map fun e =>
        bhFlatStep F desc crs pk₀ q (.ofState st)
          ((e.1.1.val, e.1.2.val), (e.2.1.val, e.2.2.val)) := by
  rcases q with iq | nq
  · exact (map_pvwBothHonestStep_party F desc crs κ pk₀ iq st).trans
      (pmf_map_fun_const (pmfQuad (sampleExpModPMF F κ desc)) _).symm
  · exact map_pvwBothHonestStep_net F desc hcrs κ hpk₀ nq st

private theorem computable_bhPartyStep {α : Type} {enc : α ↪ List Bool}
    {iq : α → Fin 2 × OTInput Bool} {g : α → BHFlat}
    (hiq : ComputableInPolyTime iq enc fotBoolPartyPort.query)
    (hg : ComputableInPolyTime g enc encBHFlat) :
    ComputableInPolyTime (fun a => bhPartyStep (iq a) (g a)) enc (encProd encBits encBHFlat) := by
  have := finite_otInputBool
  have hsn : ComputableInPolyTime (fun a => bhSendNow (iq a) (g a).hasMsgs) enc encBool :=
    (ComputableInPolyTime.of_finite
      (fun t : (Fin 2 × OTInput Bool) × Bool => bhSendNow t.1 t.2)).comp
      (hiq.prod (by fun_prop))
  have hcn : ComputableInPolyTime (fun a => bhChooseNow (iq a) (g a).hasBit) enc encBool :=
    (ComputableInPolyTime.of_finite
      (fun t : (Fin 2 × OTInput Bool) × Bool => bhChooseNow t.1 t.2)).comp
      (hiq.prod (by fun_prop))
  have hm : ComputableInPolyTime (fun a => crSendMsgs (iq a).2) enc encOTBoolMsgs :=
    (ComputableInPolyTime.of_finite (fun p : Fin 2 × OTInput Bool => crSendMsgs p.2)).comp hiq
  have hcb : ComputableInPolyTime (fun a => bhChooseBit (iq a).2) enc encBool :=
    (ComputableInPolyTime.of_finite (fun p : Fin 2 × OTInput Bool => bhChooseBit p.2)).comp hiq
  have hrep : ComputableInPolyTime
      (fun a => bhPartyReplyWord (iq a) (g a).hasOut (g a).outDelivered (g a).outBit)
      enc encBits :=
    (ComputableInPolyTime.of_finite
      (fun t : (Fin 2 × OTInput Bool) × Bool × Bool × Bool =>
        bhPartyReplyWord t.1 t.2.1 t.2.2.1 t.2.2.2)).comp
      (hiq.prod ((encBHFlat_hasOut_polyTime hg).prod
        ((encBHFlat_outDelivered_polyTime hg).prod (encBHFlat_outBit_polyTime hg))))
  unfold bhPartyStep; fun_prop

private theorem computable_bhNetReply (F : PrimeOrderGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {desc : α → F.Desc} {crs : α → CRSTriple} {pk₀ : α → PVWRecvMsg} {g : α → BHFlat}
    {k : α → Fin 8}
    (hdesc : ComputableInPolyTime desc enc F.encDesc)
    (hcrs : ComputableInPolyTime crs enc encCRSTriple)
    (hpk₀ : ComputableInPolyTime pk₀ enc encPVWRecvMsg)
    (hg : ComputableInPolyTime g enc encBHFlat)
    (hk : ComputableInPolyTime k enc (encFinite (Fin 8))) :
    ComputableInPolyTime (fun a => pvwOTRealNetPort.reply
      (bhNetReplyOf F (desc a) (crs a) (pk₀ a) (g a) (k a))) enc encBits := by
  refine ComputableInPolyTime.finite_cases
    (branch := fun c a => pvwOTRealNetPort.reply
      (bhNetReplyOf F (desc a) (crs a) (pk₀ a) (g a) c)) hk fun c => ?_
  fin_cases c
  · exact .const (pvwOTRealNetPort.reply (.inl none))
  · exact computable_otNetReply_raw (by fun_prop)
  · exact .const (pvwOTRealNetPort.reply (.inr (.inl .ack)))
  · exact computable_otNetReply_raw (by fun_prop)
  · exact .const (pvwOTRealNetPort.reply (.inr (.inl .ack)))
  · exact .const (pvwOTRealNetPort.reply (.inr (.inl .ack)))
  · exact .const (pvwOTRealNetPort.reply (.inr (.inr (.inl none))))
  · exact computable_otNetReply_crs (by fun_prop)

private theorem computable_bhNetStep (F : PrimeOrderGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {desc : α → F.Desc} {crs : α → CRSTriple} {pk₀ : α → PVWRecvMsg}
    {nq : α → RoutedNetQ 2 (OTInput Bool) PVWFullNetQ} {g : α → BHFlat}
    {e : α → (ℕ × ℕ) × (ℕ × ℕ)}
    (hdesc : ComputableInPolyTime desc enc F.encDesc)
    (hcrs : ComputableInPolyTime crs enc encCRSTriple)
    (hpk₀ : ComputableInPolyTime pk₀ enc encPVWRecvMsg)
    (hnq : ComputableInPolyTime nq enc pvwOTRealNetPort.query)
    (hg : ComputableInPolyTime g enc encBHFlat)
    (he : ComputableInPolyTime e enc encNatQuad) :
    ComputableInPolyTime (fun a => bhNetStep F (desc a) (crs a) (pk₀ a) (nq a) (g a) (e a))
      enc (encProd encBits encBHFlat) := by
  have hk : ComputableInPolyTime (fun a => otNetKind (nq a)) enc (encFinite (Fin 8)) := by
    fun_prop
  have hpk : ComputableInPolyTime (fun a => pvwOTNetQPK (nq a)) enc encPVWRecvMsg := by
    fun_prop
  have hct : ComputableInPolyTime (fun a => pvwOTNetQCT (nq a)) enc encPVWSendMsg := by
    fun_prop
  have hk2 : ComputableInPolyTime (fun a => decide (otNetKind (nq a) = 2)) enc encBool :=
    (ComputableInPolyTime.of_finite (fun k : Fin 8 => decide (k = 2))).comp hk
  have hk4 : ComputableInPolyTime (fun a => decide (otNetKind (nq a) = 4)) enc encBool :=
    (ComputableInPolyTime.of_finite (fun k : Fin 8 => decide (k = 4))).comp hk
  have hk5 : ComputableInPolyTime (fun a => decide (otNetKind (nq a) = 5)) enc encBool :=
    (ComputableInPolyTime.of_finite (fun k : Fin 8 => decide (k = 5))).comp hk
  have hdpk : ComputableInPolyTime
      (fun a => bhDeliverPKNow F (desc a) (pk₀ a) (otNetKind (nq a)) (g a) (pvwOTNetQPK (nq a)))
      enc encBool := by
    unfold bhDeliverPKNow; fun_prop
  have hdct : ComputableInPolyTime
      (fun a => bhDeliverCTNow (otNetKind (nq a)) (g a) (pvwOTNetQCT (nq a))) enc encBool := by
    unfold bhDeliverCTNow; fun_prop
  have hab : ComputableInPolyTime
      (fun a => bhAbortNow (otNetKind (nq a)) (g a)) enc encBool := by
    unfold bhAbortNow; fun_prop
  have hrep := computable_bhNetReply F hdesc hcrs hpk₀ hg hk
  unfold bhNetStep; dsimp only; fun_prop

private theorem length_bhFlatStep_le (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (pk₀ : PVWRecvMsg) (q : PVWExecQ) (g : BHFlat) (e : (ℕ × ℕ) × (ℕ × ℕ)) :
    (bhFlatStep F desc crs pk₀ q g e).1.length ≤ 9 * F.elemLenBound desc + 12 ∧
      (encBHFlat (bhFlatStep F desc crs pk₀ q g e).2).length ≤
        (encBHFlat g).length + (9 * F.elemLenBound desc + 31) := by
  let B := F.elemLenBound desc
  rcases q with iq | nq
  · refine ⟨(length_fotBoolPartyPort_reply_le _).trans (by omega), ?_⟩
    simp only [bhFlatStep, bhPartyStep, length_encBHFlat]; omega
  · have hfits : PVWOTReplyFits B (bhNetReplyOf F desc crs pk₀ g (otNetKind nq)) := by
      generalize otNetKind nq = k
      fin_cases k
      · trivial
      · simp only [bhNetReplyOf]; split_ifs
        · exact length_pvwClampRecvMsg_le B pk₀
        · trivial
      · trivial
      · simp only [bhNetReplyOf]; split_ifs
        · exact length_pvwClampSendMsg_le B g.ct
        · trivial
      · trivial
      · trivial
      · trivial
      · exact length_clampCRS_le B crs
    refine ⟨length_pvwOTRealNetPort_reply_le hfits, ?_⟩
    simp only [bhFlatStep, bhNetStep, length_encBHFlat]
    split_ifs
    · obtain ⟨h1, h2, h3, h4⟩ := length_pvwClampSendMsg_le B
        (pvwEncryptPair F desc (clampCRS B crs) (pvwClampRecvMsg B pk₀)
          e.1.1 e.1.2 e.2.1 e.2.2 ⟨g.m₀, g.m₁⟩)
      dsimp only [B] at h1 h2 h3 h4
      rw [length_encPVWSendMsg]; omega
    · omega

private def ddhBHCRS (F : PrimeOrderGroupFamily) (x : F.DDHInput) (y : ℕ) : CRSTriple :=
  let wg := F.encode x.groupParameters (F.generator x.groupParameters)
  let wh := F.encode x.groupParameters x.leftPublic
  { h := wh
    u := F.smul (x.groupParameters, y, wg)
    v := F.smul (x.groupParameters, y, wh) }

private def ddhBHPK (F : PrimeOrderGroupFamily) (x : F.DDHInput) : PVWRecvMsg :=
  { a := F.encode x.groupParameters x.rightPublic
    b := F.encode x.groupParameters x.candidateShared }

private noncomputable def bhOracle (F : PrimeOrderGroupFamily)
    (a : (F.DDHInput × ℕ) × List Bool)
    (req : pvwExecWire.Channel × List Bool) : StateT BHFlat ProbComp (List Bool) := fun g =>
  (fun e => bhFlatStep F a.1.1.groupParameters (ddhBHCRS F a.1.1 a.1.2) (ddhBHPK F a.1.1)
      (pvwExecWire.decodeQuery req.1 req.2) g e) <$>
    sampleExpQuad F a.1.1.secParam a.1.1.groupParameters

private theorem computable_bhFlatStep (F : PrimeOrderGroupFamily) :
    let eH := encHandlerCall (encProd (encProd F.encDDHInput encNat) encBits)
      (encFinite pvwExecWire.Channel) encBHFlat
    ComputableInPolyTime
      (fun z : (((F.DDHInput × ℕ) × List Bool) × (pvwExecWire.Channel × List Bool) × BHFlat) ×
          ((ℕ × ℕ) × (ℕ × ℕ)) =>
        bhFlatStep F z.1.1.1.1.groupParameters (ddhBHCRS F z.1.1.1.1 z.1.1.1.2)
          (ddhBHPK F z.1.1.1.1) (pvwExecWire.decodeQuery z.1.2.1.1 z.1.2.1.2) z.1.2.2 z.2)
      (encProd eH encNatQuad) (encProd encBits encBHFlat) := by
  intro eH
  let eArg := encProd eH encNatQuad
  have hx : ComputableInPolyTime (fun z : (((F.DDHInput × ℕ) × List Bool) ×
      (pvwExecWire.Channel × List Bool) × BHFlat) × ((ℕ × ℕ) × (ℕ × ℕ)) => z.1.1.1.1)
      eArg F.encDDHInput := by unfold eArg eH encHandlerCall; fun_prop
  have hy : ComputableInPolyTime (fun z : (((F.DDHInput × ℕ) × List Bool) ×
      (pvwExecWire.Channel × List Bool) × BHFlat) × ((ℕ × ℕ) × (ℕ × ℕ)) => z.1.1.1.2)
      eArg encNat := by unfold eArg eH encHandlerCall; fun_prop
  have hchan : ComputableInPolyTime (fun z : (((F.DDHInput × ℕ) × List Bool) ×
      (pvwExecWire.Channel × List Bool) × BHFlat) × ((ℕ × ℕ) × (ℕ × ℕ)) => z.1.2.1.1)
      eArg (encFinite pvwExecWire.Channel) := by unfold eArg eH encHandlerCall; fun_prop
  have hreq : ComputableInPolyTime (fun z : (((F.DDHInput × ℕ) × List Bool) ×
      (pvwExecWire.Channel × List Bool) × BHFlat) × ((ℕ × ℕ) × (ℕ × ℕ)) => z.1.2.1.2)
      eArg encBits := by unfold eArg eH encHandlerCall; fun_prop
  have hg : ComputableInPolyTime (fun z : (((F.DDHInput × ℕ) × List Bool) ×
      (pvwExecWire.Channel × List Bool) × BHFlat) × ((ℕ × ℕ) × (ℕ × ℕ)) => z.1.2.2)
      eArg encBHFlat := by unfold eArg eH encHandlerCall; fun_prop
  have hdesc := F.encDDHInput_groupParameters_polyTime hx
  have hwg := PrimeOrderGroupFamily.computableInPolyTime_encode_generator hdesc
  have hwh := F.encDDHInput_leftPublic_polyTime hx
  have hcrs : ComputableInPolyTime (fun z => ddhBHCRS F z.1.1.1.1 z.1.1.1.2) eArg encCRSTriple :=
    encCRSTriple_mk_polyTime hwh
      (F.computableInPolyTime_smul.comp (hdesc.prod (hy.prod hwg)))
      (F.computableInPolyTime_smul.comp (hdesc.prod (hy.prod hwh)))
  have hpk₀ : ComputableInPolyTime (fun z => ddhBHPK F z.1.1.1.1) eArg encPVWRecvMsg :=
    encPVWRecvMsg_mk_polyTime (F.encDDHInput_rightPublic_polyTime hx)
      (F.encDDHInput_candidateShared_polyTime hx)
  refine ComputableInPolyTime.finite_cases
    (tag := fun z : (((F.DDHInput × ℕ) × List Bool) ×
        (pvwExecWire.Channel × List Bool) × BHFlat) × ((ℕ × ℕ) × (ℕ × ℕ)) => z.1.2.1.1)
    (branch := fun c z => bhFlatStep F z.1.1.1.1.groupParameters (ddhBHCRS F z.1.1.1.1 z.1.1.1.2)
      (ddhBHPK F z.1.1.1.1) (pvwExecWire.decodeQuery c z.1.2.1.2) z.1.2.2 z.2)
    hchan fun c => ?_
  rcases c with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · exact computable_bhPartyStep
      (fotBoolPartyPort.queryDecoder.computableInPolyTime.comp hreq) hg
  · exact computable_bhNetStep F hdesc hcrs hpk₀
      (pvwOTRealNetPort.queryDecoder.computableInPolyTime.comp hreq) hg
      (ComputableInPolyTime.snd eH encNatQuad)

private theorem isPPTOn_bhOracle (F : PrimeOrderGroupFamily) :
    IsPPTOn
      (encHandlerCall (encProd (encProd F.encDDHInput encNat) encBits)
        (encFinite pvwExecWire.Channel) encBHFlat)
      (encProd encBits encBHFlat)
      (fun p : ((F.DDHInput × ℕ) × List Bool) × (pvwExecWire.Channel × List Bool) × BHFlat =>
        bhOracle F p.1 p.2.1 p.2.2) := by
  let eA := encProd (encProd F.encDDHInput encNat) encBits
  let eH := encHandlerCall eA (encFinite pvwExecWire.Channel) encBHFlat
  have hx : ComputableInPolyTime
      (fun p : ((F.DDHInput × ℕ) × List Bool) × (pvwExecWire.Channel × List Bool) × BHFlat =>
        p.1.1.1) eH F.encDDHInput := by
    unfold eH eA encHandlerCall
    fun_prop
  exact (isPPTOn_sampleExpQuad F (F.encDDHInput_secParam_polyTime hx)
    (F.encDDHInput_groupParameters_polyTime hx)).map_with (computable_bhFlatStep F)

private theorem runWith_bhOracle_lowerQuery (F : PrimeOrderGroupFamily)
    (a : (F.DDHInput × ℕ) × List Bool) (q : PVWExecQ) (s : PVWBothHonestState) :
    let M := pvwBothHonestMachineSampled F a.1.1.groupParameters (ddhBHCRS F a.1.1 a.1.2)
      a.1.1.secParam (ddhBHPK F a.1.1) false
    ProbOracleComp.runWith (fun cw g => ProbComp.eval (bhOracle F a cw g))
        (pvwExecWire.lowerQuery (pvwDDHReplyBound F a.1.1) q) (.ofState s) =
      (Machine.closeEval ((M.handle q).run s)).map
        (Prod.map id (BHFlat.ofState : M.State → BHFlat)) := by
  intro M
  refine runWith_flatStep_lowerQuery F a.1.1.secParam a.1.1.groupParameters
    (pvwDDHReplyBound F a.1.1) M BHFlat.ofState
    (bhFlatStep F a.1.1.groupParameters (ddhBHCRS F a.1.1 a.1.2) (ddhBHPK F a.1.1)) q s ?_ ?_
  · exact map_pvwBothHonestStep F a.1.1.groupParameters
      ⟨a.1.1.leftPublic, (a.1.2 : ZMod (F.order a.1.1.groupParameters)) •
          F.generator a.1.1.groupParameters,
        (a.1.2 : ZMod (F.order a.1.1.groupParameters)) • a.1.1.leftPublic,
        by simp [ddhBHCRS, F.smul_encode]⟩
      a.1.1.secParam ⟨a.1.1.rightPublic, a.1.1.candidateShared, rfl⟩ q s
  · intro e
    exact (length_bhFlatStep_le F a.1.1.groupParameters (ddhBHCRS F a.1.1 a.1.2)
      (ddhBHPK F a.1.1) q (.ofState s) ((e.1.1.val, e.1.2.val), (e.2.1.val, e.2.2.val))).1

private theorem isPPT_pvwDDHDistinguisherSampled_bh (F : DecodablePrimeOrderGroupFamily)
    {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C) {Z : PVWEnvironment}
    {draw : Computational.Sampler} (hZ : Z.IsPPT fotBoolPartyPort pvwOTRealNetPort)
    (hdraw : IsPPTOn encUnary encBits draw) :
    (pvwDDHDistinguisherSampled F C Z draw).IsPPT := by
  let Fp := F.toPrimeOrderGroupFamily
  have hx : ComputableInPolyTime (fun a : (Fp.DDHInput × ℕ) × List Bool => a.1.1)
      (encProd (encProd Fp.encDDHInput encNat) encBits) Fp.encDDHInput := by fun_prop
  have hB := Fp.computableInPolyTime_elemLenBound (Fp.encDDHInput_groupParameters_polyTime hx)
  have hprep : ComputableInPolyTime
      (fun a : (Fp.DDHInput × ℕ) × List Bool =>
        ({ secParam := a.1.1.secParam, replyBound := pvwDDHReplyBound Fp a.1.1, aux := a.2 } :
          EnvParam)) (encProd (encProd Fp.encDDHInput encNat) encBits) encEnvParam := by
    have _ := Fp.encDDHInput_secParam_polyTime hx
    unfold pvwDDHReplyBound
    fun_prop
  have hres : ComputableInPolyTime
      (fun p : ((Fp.DDHInput × ℕ) × List Bool) × List Bool =>
        9 * Fp.elemLenBound p.1.1.1.groupParameters + 31)
      (encProd (encProd (encProd Fp.encDDHInput encNat) encBits) encBits) encUnary := by
    have hB' := hB.comp (ComputableInPolyTime.fst _ encBits)
    fun_prop
  have hrun := hZ.isPPTOn_runState (oracle := bhOracle Fp)
    (initial := fun _ => BHFlat.ofState {})
    (resources := fun a _ => 9 * Fp.elemLenBound a.1.1.groupParameters + 31)
    hprep (isPPTOn_bhOracle Fp) (.const _) (fun _ _ => True) (fun _ => trivial) hres
    (fun a req g _ y hy => by
      simp only [bhOracle, ProbComp.eval_map, PMF.mem_support_map_iff] at hy
      obtain ⟨e, -, rfl⟩ := hy
      have hlen := length_bhFlatStep_le Fp a.1.1.groupParameters (ddhBHCRS Fp a.1.1 a.1.2)
        (ddhBHPK Fp a.1.1) (pvwExecWire.decodeQuery req.1 req.2) g e
      exact ⟨trivial, hlen.1.trans (Nat.add_le_add_left (show 12 ≤ 31 by decide) _), hlen.2⟩)
  have hclosed : IsPPTOn (encProd (encProd Fp.encDDHInput encNat) encBits) encBool
      (fun a : (Fp.DDHInput × ℕ) × List Bool =>
        (pvwBothHonestMachineSampled Fp a.1.1.groupParameters (ddhBHCRS Fp a.1.1 a.1.2)
          a.1.1.secParam (ddhBHPK Fp a.1.1) false).run (Z a.1.1.secParam a.2)) :=
    (hrun.map (ComputableInPolyTime.fst encBool encBHFlat)).congr fun a =>
      eval_map_fst_runState_eq_eval_run (pvwDDHReplyBound Fp a.1.1) (bhOracle Fp a)
        (pvwBothHonestMachineSampled Fp a.1.1.groupParameters (ddhBHCRS Fp a.1.1 a.1.2)
          a.1.1.secParam (ddhBHPK Fp a.1.1) false)
        BHFlat.ofState {} rfl (runWith_bhOracle_lowerQuery Fp a) (Z a.1.1.secParam a.2)
  have hwithDraw : IsPPTOn (encProd Fp.encDDHInput encNat) encBool (fun xy : Fp.DDHInput × ℕ => do
      let z ← draw xy.1.secParam
      (pvwBothHonestMachineSampled Fp xy.1.groupParameters (ddhBHCRS Fp xy.1 xy.2)
        xy.1.secParam (ddhBHPK Fp xy.1) false).run (Z xy.1.secParam z)) :=
    (hdraw.preprocess (Fp.encDDHInput_secParam_polyTime
      (ComputableInPolyTime.fst Fp.encDDHInput encNat))).bind_with hclosed
  refine (IsPPTOn.bind_with
      (second := fun (x : Fp.DDHInput) (y : ℕ) => do
        let z ← draw x.secParam
        (pvwBothHonestMachineSampled Fp x.groupParameters (ddhBHCRS Fp x y)
          x.secParam (ddhBHPK Fp x) false).run (Z x.secParam z))
      (Fp.isPPTOn_sampleExp (Fp.encDDHInput_secParam_polyTime .id')
        (Fp.encDDHInput_groupParameters_polyTime .id')) hwithDraw).congr fun x => ?_
  simp only [pvwDDHDistinguisherSampled, h1, ↓reduceIte, ddhBHCRS, ddhBHPK, Fp]

/-- The DDH distinguisher `pvwDDHDistinguisherSampled F C Z draw` is uniform strict PPT
(#8377, #5293) for every strict-PPT environment `Z` over `fotBoolPartyPort` and `pvwOTRealNetPort`
and every strict-PPT sampler `draw` of the auxiliary word. -/
theorem isPPT_pvwDDHDistinguisherSampled (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    {Z : PVWEnvironment} {draw : Computational.Sampler}
    (hZ : Z.IsPPT fotBoolPartyPort pvwOTRealNetPort) (hdraw : IsPPTOn encUnary encBits draw) :
    (pvwDDHDistinguisherSampled F C Z draw).IsPPT := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · exact isPPT_pvwDDHDistinguisherSampled_cr F h1 hZ hdraw
  · exact isPPT_pvwDDHDistinguisherSampled_bh F h1 hZ hdraw

/-! ### Source and target profiles -/

/-- Real-world computational UC profile for `pvwOTProtocol F d` with control port `control`
(#8377, #5293). It uses `pvwOTRealNetPort`, admits every strict-PPT adversary, and admits the
testers that satisfy `Computational.AdversaryCap` (the reply cap that lets the adversary be
absorbed into `pvwDDHDistinguisherSampled`). -/
@[expose] def pvwOTSource {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR AdvQ AdvR where
  network := pvwOTRealNetPort
  adversary _ := True
  tester A C Z := Computational.AdversaryCap fotBoolPartyPort pvwOTRealNetPort control A C Z

/-- Ideal-world computational UC profile for `(fot Bool).toProtocol` over arbitrary control port
types (#8377, #5293). It uses `fotBoolIdealNetPort` and imposes no condition other than strict
PPT. -/
@[expose] def pvwOTTarget (AdvQ AdvR : Type) :
    Computational.Profile 2 (OTInput Bool) (OTOutput Bool) OTBackdoor OTBackdoorReply
      AdvQ AdvR where
  network := fotBoolIdealNetPort
  adversary _ := True
  tester _ _ _ := True

/-- The dummy adversary is eligible under `pvwOTSource`. -/
theorem pvwOTSource_eligible_dummy :
    (pvwOTSource pvwOTRealNetPort).Eligible pvwOTRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
        (RoutedNetR (OTOutput Bool) PVWFullNetR)) :=
  ⟨Adversary.isPPT_dummyAdversary 2 pvwOTRealNetPort, trivial⟩

private theorem pvwOTSource_adversaryCap_dummy (C : Finset (Fin 2)) (Z : PVWEnvironment) :
    Computational.AdversaryCap fotBoolPartyPort pvwOTRealNetPort pvwOTRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
        (RoutedNetR (OTOutput Bool) PVWFullNetR)) C Z := by
  apply Computational.ReplyCap.of_global
  simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id] using
    Machine.isReplyBounded_id (n := 2) (WordInterface.exec fotBoolPartyPort pvwOTRealNetPort)

/-- Every strict-PPT environment is admitted by `pvwOTSource` when paired with the dummy adversary,
for every corruption set. -/
theorem pvwOTSource_tests_dummy (C : Finset (Fin 2)) {Z : PVWEnvironment}
    (hZ : Z.IsPPT fotBoolPartyPort pvwOTRealNetPort) :
    (pvwOTSource pvwOTRealNetPort).Tests fotBoolPartyPort pvwOTRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
        (RoutedNetR (OTOutput Bool) PVWFullNetR)) C Z :=
  ⟨hZ, pvwOTSource_adversaryCap_dummy C Z⟩

/-! ### Closeness for every corruption set and the designated witnesses -/

private theorem pvwOT_close_dummy (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n))) (C : Finset (Fin 2))
    (Z : PVWEnvironment)
    (hD : ∀ draw : Computational.Sampler, IsPPTOn encUnary encBits draw →
      (pvwDDHDistinguisherSampled F C Z draw).IsPPT) :
    Computational.Close (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C Z)
      (exec (fot Bool).toProtocol (pvwOTSim F d) C Z) := by
  intro draw hdraw
  have hle := advantage_pvwOT_dummy_sampled_le F d C Z draw
  by_cases h0 : (0 : Fin 2) ∈ C
  · by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h0, h1, ↓reduceIte] at hle
      exact negligible_of_le negligible_zero hle
    · simp only [h0, h1, ↓reduceIte] at hle
      exact negligible_of_le (negligible_const_div_two_pow 6) hle
  · simp only [h0, ↓reduceIte] at hle
    have hord : Negligible (fun κ => (F.order (d κ) : ℝ≥0)⁻¹) :=
      hddh.negligible_expected_inv_order.congr fun κ => by simp [PMF.pure_apply]
    exact negligible_of_le
      (((hddh _ (hD draw hdraw)).add hord).add (negligible_const_div_two_pow 25)) hle

/-- **Designated computational UC witness for the dummy adversary** (original to this library,
#8377, #5293): pairs the dummy adversary directly with the simulator `pvwOTSim F d` (no
forwarding wrapper around the simulator), whose strict-PPT certificate is `pvwOTSim_isPPT`.
With `pvwOTSource_tests_dummy` it covers every strict-PPT environment over `fotBoolPartyPort` and
`pvwOTRealNetPort` and every corruption set. The notion, the model and the role of each hypothesis
are those of `pvwOT_emulatesOn_admissible_of_ddh`. -/
theorem pvwOTDummyWitness_of_ddh (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n))) :
    Computational.Witness fotBoolPartyPort pvwOTRealNetPort
      (pvwOTSource pvwOTRealNetPort)
      (pvwOTTarget (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
        (RoutedNetR (OTOutput Bool) PVWFullNetR))
      (pvwOTProtocol F d) (fot Bool).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
        (RoutedNetR (OTOutput Bool) PVWFullNetR)) (pvwOTSim F d) :=
  ⟨⟨pvwOTSim_isPPT F hd, trivial⟩, fun _ _ hZ => ⟨hZ.1, trivial⟩, fun C _ hZ =>
    pvwOT_close_dummy F d hddh C _ fun _ hdraw =>
      isPPT_pvwDDHDistinguisherSampled F C hZ.1 hdraw⟩

/-- **Designated computational UC witness for an arbitrary eligible adversary** (original to this
library, #8377, #5293): pairs a `pvwOTSource`-eligible adversary `A` (any strict-PPT adversary
over `pvwOTRealNetPort` and the control port `control`) with the simulator
`compSim (pvwOTSim F d) A`, whose strict-PPT certificate is `isPPT_compSim_pvwOTSim`. The notion,
the model and the role of each hypothesis are those of `pvwOT_emulatesOn_admissible_of_ddh`. -/
theorem pvwOTWitness_of_ddh (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    (A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR AdvQ AdvR)
    (hA : (pvwOTSource control).Eligible control A) :
    Computational.Witness fotBoolPartyPort control (pvwOTSource control)
      (pvwOTTarget AdvQ AdvR) (pvwOTProtocol F d) (fot Bool).toProtocol A
      (compSim (pvwOTSim F d) A) :=
  (pvwOTDummyWitness_of_ddh F hd hddh).of_dummy
    ⟨isPPT_compSim_pvwOTSim F hd control hA.1, trivial⟩
    (fun C _ hZ => pvwOTSource_tests_dummy C (hZ.1.absorbAdversary_of_reachable hA.1 C hZ.2))
    (fun _ _ hZ _ => ⟨hZ.1, trivial⟩)

/-- **Computational UC emulation of `fot Bool` by the PVW08 dual-mode DDH 1-out-of-2 OT protocol,
for every control port `control`** (original to this library, #8377, #5293). Under DDH,
`pvwOTProtocol F d` realizes `(fot Bool).toProtocol` in the sense of `Computational.EmulatesOn`
from `pvwOTSource control` to `pvwOTTarget AdvQ AdvR`.

*Notion.* For every strict-PPT adversary `A` over `pvwOTRealNetPort`, the simulator is
`compSim (pvwOTSim F d) A`; it is strict PPT over `fotBoolIdealNetPort`, and for each of the four
corruption sets `C ⊆ Fin 2` and every admitted tester `Z` the executions
`exec (pvwOTProtocol F d) A C Z` and `exec (fot Bool).toProtocol (compSim (pvwOTSim F d) A) C Z`
are `Computational.Close`: negligible distinguishing advantage for every strict-PPT sampler of the
auxiliary input. The admitted testers are the strict-PPT environments over `fotBoolPartyPort` and
`control` that satisfy the reply cap `Computational.AdversaryCap` for `A` and `C`
(`pvwOTSource_tests_dummy`: every strict-PPT environment, when `A` is the dummy adversary).

*Model.* Static corruption, two parties, one session, in the `fcrs`-hybrid model with an
authenticated channel between sender `0` and receiver `1` and approximate exponent sampling
(`PrimeOrderGroupFamily.sampleExp`), in this library's pull-based uniform strict-PPT word model.
No equivalence with ITM UC [Canetti2020] is claimed.

*Hypotheses.* `hd`: the setup `d` is computable in polynomial time from the unary security
parameter, because the simulator hard-wires it. `hddh`: DDH for the deterministic setup
`fun n => PMF.pure (d n)`; it bounds the honest-sender branch (`0 ∉ C`, via the explicit DDH
distinguisher `pvwDDHDistinguisherSampled F C (absorbAdversary C A Z) draw`, certified strict PPT
by `isPPT_pvwDDHDistinguisherSampled`, together with `(F.order (d κ))⁻¹` negligible by
`PrimeOrderGroupFamily.DDH.negligible_expected_inv_order`). When the sender is corrupt (`0 ∈ C`),
`advantage_pvwOT_dummy_sampled_le` gives statistical closeness `0` (`C = {0, 1}`) or `6 / 2 ^ κ`
(`C = {0}`) without DDH. No hypothesis concerns the simulator or the distinguisher. -/
theorem pvwOT_emulatesOn_admissible_of_ddh (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n))) :
    Computational.EmulatesOn fotBoolPartyPort control (pvwOTSource control)
      (pvwOTTarget AdvQ AdvR) (pvwOTProtocol F d) (fot Bool).toProtocol :=
  fun A hA => ⟨compSim (pvwOTSim F d) A, pvwOTWitness_of_ddh F hd control hddh A hA⟩

end Cslib.Crypto.Protocols.UC
