/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Realize
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Corrupted
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.SimBounds
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Closed Strict-PPT Execution Laws for UC Diffie–Hellman Key Exchange

Certifies uniform closed `IsPPT encBool` output laws for untruncated single-session
(`isPPT_real_exec_dh_execCut`, `isPPT_ideal_exec_dh_corrupt_execCut`) and multi-session
(`isPPT_real_exec_dhMulti_execCut`, `isPPT_ideal_exec_dhMulti_corrupt_execCut`) executions
under `AdversaryRequestCostBounded` and `HasPolyRequestCost` (`#10521`, `#5293`, `#11047`),
re-exported by `CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/ExecCut.lean`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-- Extract uniform polynomial-time computable descriptor, element, and order encoding bounds
from an `IsPPTOn encUnary F.encDesc gen` group-description sampler. -/
theorem exists_genBounds_of_isPPTOn (F : DecodablePrimeOrderGroupFamily)
    {gen : ℕ → ProbComp F.Desc} (hgen : IsPPTOn encUnary F.encDesc gen) :
    ∃ descCap elemCap ordCap : ℕ → ℕ,
      ComputableInPolyTime descCap encUnary encUnary ∧
      ComputableInPolyTime elemCap encUnary encUnary ∧
      ComputableInPolyTime ordCap encUnary encUnary ∧
      (∀ κ d, d ∈ (gen κ).eval.support → (F.encDesc d).length ≤ descCap κ) ∧
      (∀ κ d, (F.encDesc d).length ≤ descCap κ →
        ∀ x : F.Carrier d, (F.encode d x).length ≤ elemCap κ) ∧
      (∀ κ d, (F.encDesc d).length ≤ descCap κ →
        (encNat (F.order d)).length ≤ ordCap κ) := by
  obtain ⟨cg, dg, hglen⟩ := hgen.length_le
  obtain ⟨ce, de, helen⟩ := F.toPrimeOrderGroupFamily.exists_length_encode_le
  obtain ⟨co, ko, holen⟩ := F.computableInPolyTime_order.polyBounded_length.exists_le
  let descCap : ℕ → ℕ := fun κ => cg * (κ + 1) ^ dg
  let elemCap : ℕ → ℕ := fun κ => ce * (descCap κ + 1) ^ de
  let ordCap : ℕ → ℕ := fun κ => co * (descCap κ + 1) ^ ko
  refine ⟨descCap, elemCap, ordCap,
    by realize_ppt [descCap], by realize_ppt [elemCap, descCap], by realize_ppt [ordCap, descCap],
    fun κ d hd => ?_, fun κ d hd x => ?_, fun κ d hd => ?_⟩
  · simpa [descCap, encUnary_apply, List.length_replicate] using hglen κ d hd
  · exact (helen d x).trans
      (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (Nat.succ_le_succ hd) de))
  · exact (holen d).trans (Nat.mul_le_mul_left co (Nat.pow_le_pow_left (Nat.succ_le_succ hd) ko))

/-- Encoding length growth bound for a single routed `DuplexState` step whose `send` payloads
have length at most `B`. -/
theorem length_encDuplexState_routed_le {B : ℕ} (C : Finset (Fin 2))
    (a : RoutedNetQ 2 AuthInput DuplexBackdoor) (ax : DuplexState)
    (ha : ∀ i m, a = .inl (i, .send m) → m.length ≤ B) :
    (encDuplexState (DuplexState.routed (fun _ _ => true) C a ax).2).length ≤
      (encDuplexState ax).length + (6 * B + 6) := by
  let st' := (DuplexState.routed (fun _ _ => true) C a ax).2
  have hro := duplexRouted_step_bounds C B a ha ax
  have hslot (j : Fin 2) : (encAuthSlot (st'.get j)).length ≤
      (encAuthSlot (ax.get j)).length + 2 * (B + 1) := by
    rw [length_encAuthSlot, length_encAuthSlot]
    rcases hro.2.1 j with hc | ⟨m, hm, _⟩
    · rw [hc]
      omega
    · dsimp only [st'] at *
      rw [hm]
      enc_len
  have hm0 : (encAuthSlot st'.slot0).length ≤ (encAuthSlot ax.slot0).length + 2 * (B + 1) := by
    simpa [DuplexState.get] using hslot 0
  have hm1 : (encAuthSlot st'.slot1).length ≤ (encAuthSlot ax.slot1).length + 2 * (B + 1) := by
    simpa [DuplexState.get] using hslot 1
  have hs0 : (encNat st'.secParam).length = (encNat ax.secParam).length :=
    congrArg (fun n => (encNat n).length) hro.1
  dsimp only [st'] at hm0 hm1 hs0
  enc_len [encDuplexState_apply, encDuplexStateFields]

/-! ### 5. Closed strict-PPT execution laws (`IsPPT encBool`) -/

section ClosedExecPPT

private enc_structure encDhState (F : DecodablePrimeOrderGroupFamily) : DhState F where
  desc : F.encDesc, exps : encDhExps, started0 : encBool, started1 : encBool

private def dhStateDecoder {F : DecodablePrimeOrderGroupFamily} (descDecoder : Decoder F.encDesc) :
    Decoder (encDhState F) :=
  (descDecoder.pair ((Decoder.nat.pair Decoder.nat).pair (Decoder.bool.pair Decoder.bool))).map
    (fun (desc, ((exp0, exp1), started0, started1)) =>
      { desc, exps := { exp0, exp1 }, started0, started1 })
    (fun s => (s.desc, ((s.exps.exp0, s.exps.exp1), s.started0, s.started1)))
    (fun _ => rfl) (fun _ => rfl)

private def duplexStateDecoder' : Decoder encDuplexState :=
  (Decoder.pair Decoder.nat (Decoder.pair authSlotDecoder authSlotDecoder)).map
    (fun (secParam, slot0, slot1) => { secParam, slot0, slot1 })
    (fun d => (d.secParam, d.slot0, d.slot1))
    (fun _ => rfl) (fun _ => rfl)

private def dhRealStep (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (q : (Fin 2 × KeGroupInput) ⊕ DhNetQ) (s : DhState F × DuplexState) :
    protocolSpec 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) q ×
      (DhState F × DuplexState) :=
  match q with
  | .inl (i, x) =>
    if i ∈ C then (none, s)
    else match x with
      | .params => (some (.inl s.1.desc), s)
      | .key => dhRealKeyStep F i s.1 s.2
  | .inr (.inl ()) => (.inl (some s.1.desc), s)
  | .inr (.inr a) =>
    let step := DuplexState.routed (fun _ _ => true) C a s.2
    (.inr step.1, (s.1, step.2))

@[reducible] private noncomputable def dhRealCut (F : DecodablePrimeOrderGroupFamily)
    (descCap : ℕ → ℕ) (gen : ℕ → ProbComp F.Desc) :
    Protocol 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) := fun κ C =>
  { State := DhState F × DuplexState
    init := (dhReal F gen κ C).init
    handle q s :=
      if (F.encDesc s.1.desc).length ≤ descCap κ then pure (dhRealStep F C q s)
      else pure (match q with
        | .inl _ => (none, s)
        | .inr (.inl ()) => (.inl none, s)
        | .inr (.inr (.inl _)) => (.inr (.inl none), s)
        | .inr (.inr (.inr _)) => (.inr (.inr none), s)) }

private theorem length_encDuplexState_submit_le (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (i : Fin 2) (e E : ℕ) (started : Bool) (ax : DuplexState)
    (he : (F.encode d ((e : ZMod (F.order d)) • F.generator d)).length ≤ E) :
    (encDuplexState (if !started then ax.set i ((ax.get i).submit (fun _ => true)
      (shareWord F d e)) else ax)).length ≤ (encDuplexState ax).length + (4 * E + 8) := by
  have helemL : (shareWord F d e).length ≤ E := shareWord_eq_encode F d e ▸ he
  split_ifs
  · fin_cases i <;> simp only [DuplexState.set, DuplexState.get, AuthSlot.submit, Fin.ext_iff,
      Fin.val_zero, Nat.one_ne_zero, ↓reduceIte] <;> split_ifs <;>
      enc_len [encDuplexState_apply, encDuplexStateFields, encAuthSlot_apply, encAuthSlotFields]
  · exact Nat.le_add_right _ _

private noncomputable def twoPortReqCap {Q1 R1 Q2 R2 : Type} (p1 : WordPort Q1 R1)
    (p2 : WordPort Q2 R2) (w : List Bool) : ℕ :=
  (p1.query (p1.queryDecoder.decode w)).length + (p2.query (p2.queryDecoder.decode w)).length + 1

@[local fun_prop] private theorem twoPortReqCap_pt {Q1 R1 Q2 R2 : Type}
    (p1 : WordPort Q1 R1) (p2 : WordPort Q2 R2) :
    ComputableInPolyTime (twoPortReqCap p1 p2) encBits encUnary := by
  have _ := p1.queryDecoder.computableInPolyTime.encoding_comp
  have _ := p2.queryDecoder.computableInPolyTime.encoding_comp
  realize_ppt [twoPortReqCap]

private lemma protocol_isPPT_of_two_channels {n : ℕ} {In Out NetQ NetR State : Type}
    {party : WordPort (Fin n × In) (Option Out)} {rawNet : WordPort NetQ NetR}
    {init : ℕ → Finset (Fin n) → ProbComp State}
    {handle : ℕ → Finset (Fin n) → (q : (Fin n × In) ⊕ NetQ) →
      StateT State (ProbOracleComp OracleSpec.empty) (protocolSpec n In Out NetQ NetR q)}
    {stateEnc : State ↪ List Bool} (stateDec : Decoder stateEnc)
    (hinit : IsPPTOn (encPPTParam n) encBits (fun p =>
      (WordCodec.ofDecoder stateDec).enc <$> init p.secParam p.corrupted))
    (growth : PPTParam n → List Bool → ℕ)
    (hgr : ComputableInPolyTime (fun p : PPTParam n × List Bool => growth p.1 p.2)
      (encProd (encPPTParam n) encBits) encUnary)
    (hpres : ∀ p req s res, res ∈ OracleComp.support (wordHandle
      (fun κ C => { State, init := init κ C, handle := handle κ C }) WordInterface.empty
      (WordInterface.protocol party rawNet) (fun _ _ => WordCodec.ofDecoder stateDec)
      p req (stateEnc s)) → res.2.length ≤ (stateEnc s).length + growth p req.2)
    (hparty : IsOraclePPTOn (encProd (encProd (encPPTParam n) stateEnc) party.query)
      (encProd party.reply stateEnc)
      (fun x => ProbOracleComp.lowerWith WordInterface.empty x.1.1.replyBound
        ((handle x.1.1.secParam x.1.1.corrupted (.inl x.2)).run x.1.2)))
    (hnet : IsOraclePPTOn (encProd (encProd (encPPTParam n) stateEnc) rawNet.query)
      (encProd rawNet.reply stateEnc)
      (fun x => ProbOracleComp.lowerWith WordInterface.empty x.1.1.replyBound
        ((handle x.1.1.secParam x.1.1.corrupted (.inr x.2)).run x.1.2))) :
    Protocol.IsPPT (fun κ C => { State, init := init κ C, handle := handle κ C }) party rawNet := by
  let iE := WordInterface.protocol party rawNet
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder stateDec
    init := hinit
    normalize := stateDec.computableInPolyTime.encoding_comp.comp (.snd (encPPTParam n) encBits)
    growth := growth
    growth_poly := by
      simpa only [encUnary_apply, List.length_replicate] using hgr.polyBounded_length
    preserve := hpres
    handle := ?_ }⟩
  refine IsOraclePPTOn.finite_cases (tagEncoding := encFinite iE.Channel)
    (tag := fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => x.2.1.1)
    (branch := fun c x => wordHandle (fun κ C => { State, init := init κ C, handle := handle κ C })
      WordInterface.empty iE (fun _ _ => WordCodec.ofDecoder stateDec) x.1 (c, x.2.1.2) x.2.2)
    (by
      unfold encHandlerCall
      realize_ppt) fun c => ?_
  rcases c with ⟨⟩ | ⟨⟩
  · exact PPTCertificate.ofDecoder_branch stateDec party hparty
  · exact PPTCertificate.ofDecoder_branch stateDec rawNet hnet

private theorem dhRealCut_preserve (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (descCap elemCap : ℕ → ℕ) (gen : ℕ → ProbComp F.Desc)
    (helemB : ∀ κ d, (F.encDesc d).length ≤ descCap κ →
      ∀ x : F.Carrier d, (F.encode d x).length ≤ elemCap κ)
    (p : PPTParam 2)
    (req : (WordInterface.protocol (keGroupPartyPort F descDecoder)
      (dhRawNetPort F descDecoder)).Channel × List Bool)
    (s : DhState F × DuplexState) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle (dhRealCut F descCap gen) WordInterface.empty
      (WordInterface.protocol (keGroupPartyPort F descDecoder) (dhRawNetPort F descDecoder))
      (fun _ _ => WordCodec.ofDecoder ((dhStateDecoder descDecoder).pair duplexStateDecoder'))
      p req ((encProd (encDhState F) encDuplexState) s))) :
    res.2.length ≤ (encProd (encDhState F) encDuplexState s).length + (4 * elemCap p.secParam +
      6 * twoPortReqCap (keGroupPartyPort F descDecoder) (dhRawNetPort F descDecoder) req.2 +
      24) := by
  rw [wordHandle, WordCodec.ofDecoder] at hres
  dsimp only at hres
  rw [((dhStateDecoder descDecoder).pair duplexStateDecoder').decode_enc s] at hres
  obtain ⟨⟨r, s'⟩, hrs, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
  rcases req with ⟨c, w⟩
  dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net] at c r hrs ⊢
  by_cases hds : (F.encDesc s.1.desc).length ≤ descCap p.secParam
  · rcases c with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · dsimp only [WordInterface.decodeQuery] at r hrs ⊢
      generalize (keGroupPartyPort F descDecoder).queryDecoder.decode w = q0 at r hrs
      dsimp only [dhRealCut, StateT.run, Pure.pure, StateT.pure] at hrs
      rcases q0 with ⟨i, x⟩
      simp only [hds, ↓reduceIte] at hrs
      by_cases hi : i ∈ p.corrupted
      · simp only [dhRealStep, hi, ↓reduceIte] at hrs
        obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hrs)
        exact Nat.le_add_right _ _
      · rcases x with ⟨⟩ | ⟨⟩ <;> simp only [dhRealStep, hi, ↓reduceIte] at hrs <;>
          obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hrs)
        · exact Nat.le_add_right _ _
        · have hst1 : ((encDhState F) (if !s.1.started i then s.1.setStarted i else s.1)).length =
              (encDhState F s.1).length := by
            split_ifs <;> fin_cases i <;>
              simp [DhState.setStarted, encDhState_apply, encDhStateFields]
          have hdu1 := length_encDuplexState_submit_le F s.1.desc i (s.1.exps.get i)
            (elemCap p.secParam) (s.1.started i) s.2 (helemB p.secParam s.1.desc hds
              ((s.1.exps.get i : ZMod (F.order s.1.desc)) • F.generator s.1.desc))
          enc_len [dhRealKeyStep]
    · dsimp only [WordInterface.decodeQuery] at r hrs ⊢
      generalize hdec : (dhRawNetPort F descDecoder).queryDecoder.decode w = q1 at r hrs
      dsimp only [dhRealCut, StateT.run, Pure.pure, StateT.pure] at hrs
      simp only [hds, ↓reduceIte] at hrs
      rcases q1 with ⟨⟩ | a <;> simp only [dhRealStep] at hrs <;>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hrs)
      · exact Nat.le_add_right _ _
      · have hw : ((dhRawNetPort F descDecoder).query (.inr a)).length ≤ twoPortReqCap
            (keGroupPartyPort F descDecoder) (dhRawNetPort F descDecoder) w := by
          simp only [twoPortReqCap, hdec]
          omega
        have hro := length_encDuplexState_routed_le p.corrupted a s.2 fun i m hm => (by
          rw [hm]
          enc_len [dhRawNetPort_query, duplexNetPort, duplexPartyPort_query, WordPort.sum,
            WordPort.party, authInputPort_query, length_encAuthInput_send] :
          m.length ≤ ((dhRawNetPort F descDecoder).query (.inr a)).length).trans hw
        enc_len
  · rcases c with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
      dsimp only [WordInterface.decodeQuery, dhRealCut, StateT.run, Pure.pure, StateT.pure]
        at r hrs ⊢ <;>
      simp only [hds, ↓reduceIte] at hrs
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hrs)
      exact Nat.le_add_right _ _
    · generalize (dhRawNetPort F descDecoder).queryDecoder.decode w = q1 at hrs
      rcases q1 with ⟨⟩ | (_ | _) <;>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hrs) <;>
        exact Nat.le_add_right _ _

@[local fun_prop] private theorem dhState_desc_pt {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {encα : α ↪ List Bool} {f : α → DhState F}
    (hf : ComputableInPolyTime f encα (encDhState F)) :
    ComputableInPolyTime (fun x => (f x).desc) encα F.encDesc :=
  encDhState_desc_polyTime F hf

@[local fun_prop] private theorem dhState_exps_pt {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {encα : α ↪ List Bool} {f : α → DhState F}
    (hf : ComputableInPolyTime f encα (encDhState F)) :
    ComputableInPolyTime (fun x => (f x).exps) encα encDhExps :=
  encDhState_exps_polyTime F hf

@[local fun_prop] private theorem dhState_started0_pt {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {encα : α ↪ List Bool} {f : α → DhState F}
    (hf : ComputableInPolyTime f encα (encDhState F)) :
    ComputableInPolyTime (fun x => (f x).started0) encα encBool :=
  encDhState_started0_polyTime F hf

@[local fun_prop] private theorem dhState_started1_pt {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {encα : α ↪ List Bool} {f : α → DhState F}
    (hf : ComputableInPolyTime f encα (encDhState F)) :
    ComputableInPolyTime (fun x => (f x).started1) encα encBool :=
  encDhState_started1_polyTime F hf

@[local fun_prop] private theorem dhState_mk_pt {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {encα : α ↪ List Bool} {fd : α → F.Desc} {fe : α → DhExps}
    {f0 f1 : α → Bool} (hfd : ComputableInPolyTime fd encα F.encDesc)
    (hfe : ComputableInPolyTime fe encα encDhExps)
    (hf0 : ComputableInPolyTime f0 encα encBool)
    (hf1 : ComputableInPolyTime f1 encα encBool) :
    ComputableInPolyTime (fun x => (DhState.mk (fd x) (fe x) (f0 x) (f1 x) : DhState F))
      encα (encDhState F) :=
  encDhState_mk_polyTime F hfd hfe hf0 hf1

@[local fun_prop] private theorem dhExps_get_pt {α : Type} {encα : α ↪ List Bool}
    {f : α → DhExps} {g : α → Fin 2}
    (hf : ComputableInPolyTime f encα encDhExps)
    (hg : ComputableInPolyTime g encα (encFinEnum (Fin 2))) :
    ComputableInPolyTime (fun x => (f x).get (g x)) encα encNat := by
  dsimp only [DhExps.get]
  realize_ppt

@[local fun_prop] private theorem dhState_started_pt {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {encα : α ↪ List Bool} {f : α → DhState F} {g : α → Fin 2}
    (hf : ComputableInPolyTime f encα (encDhState F))
    (hg : ComputableInPolyTime g encα (encFinEnum (Fin 2))) :
    ComputableInPolyTime (fun x => (f x).started (g x)) encα encBool := by
  dsimp only [DhState.started]
  realize_ppt

@[local fun_prop] private theorem dhState_setStarted_pt {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {encα : α ↪ List Bool} {f : α → DhState F} {g : α → Fin 2}
    (hf : ComputableInPolyTime f encα (encDhState F))
    (hg : ComputableInPolyTime g encα (encFinEnum (Fin 2))) :
    ComputableInPolyTime (fun x => (f x).setStarted (g x)) encα (encDhState F) := by
  dsimp only [DhState.setStarted]
  realize_ppt

@[local fun_prop] private theorem duplexState_get_pt {α : Type} {encα : α ↪ List Bool}
    {f : α → DuplexState} {g : α → Fin 2}
    (hf : ComputableInPolyTime f encα encDuplexState)
    (hg : ComputableInPolyTime g encα (encFinEnum (Fin 2))) :
    ComputableInPolyTime (fun x => (f x).get (g x)) encα encAuthSlot := by
  dsimp only [DuplexState.get]
  realize_ppt

@[local fun_prop] private theorem duplexState_set_pt {α : Type} {encα : α ↪ List Bool}
    {f : α → DuplexState} {g : α → Fin 2} {h : α → AuthSlot}
    (hf : ComputableInPolyTime f encα encDuplexState)
    (hg : ComputableInPolyTime g encα (encFinEnum (Fin 2)))
    (hh : ComputableInPolyTime h encα encAuthSlot) :
    ComputableInPolyTime (fun x => (f x).set (g x) (h x)) encα encDuplexState := by
  dsimp only [DuplexState.set]
  realize_ppt

@[local fun_prop] private theorem fin2_sub_pt {α : Type} {encα : α ↪ List Bool}
    {f g : α → Fin 2} (hf : ComputableInPolyTime f encα (encFinEnum (Fin 2)))
    (hg : ComputableInPolyTime g encα (encFinEnum (Fin 2))) :
    ComputableInPolyTime (fun x => f x - g x) encα (encFinEnum (Fin 2)) :=
  (ComputableInPolyTime.of_finite (fun p : Fin 2 × Fin 2 => p.1 - p.2)
    (encIn := encProd (encFinEnum (Fin 2)) (encFinEnum (Fin 2)))
    (encOut := encFinEnum (Fin 2))).comp (hf.prod hg)

@[local fun_prop] private theorem submitSlot_pt {α : Type} {encα : α ↪ List Bool}
    {f : α → AuthSlot} {g : α → List Bool}
    (hf : ComputableInPolyTime f encα encAuthSlot)
    (hg : ComputableInPolyTime g encα encBits) :
    ComputableInPolyTime (fun x => (f x).submit (fun _ => true) (g x)) encα encAuthSlot :=
  (computable_authSlot_submit (dom := fun _ _ => true) (by realize_ppt)).comp
    (((ComputableInPolyTime.const 0).prod hg).prod hf)

@[local fun_prop] private theorem shareWord_pt {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {encα : α ↪ List Bool} {fd : α → F.Desc} {fe : α → ℕ}
    (hfd : ComputableInPolyTime fd encα F.encDesc)
    (hfe : ComputableInPolyTime fe encα encNat) :
    ComputableInPolyTime (fun x => shareWord F (fd x) (fe x)) encα encBits :=
  (by realize_ppt [shareWord] : ComputableInPolyTime (fun p : F.Desc × ℕ => shareWord F p.1 p.2)
    (encProd F.encDesc encNat) encBits).comp (hfd.prod hfe)

@[local fun_prop] private theorem deriveKey_pt {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {encα : α ↪ List Bool}
    {fd : α → F.Desc} {fe : α → ℕ} {fw : α → List Bool}
    (hfd : ComputableInPolyTime fd encα F.encDesc)
    (hfe : ComputableInPolyTime fe encα encNat)
    (hfw : ComputableInPolyTime fw encα encBits) :
    ComputableInPolyTime (fun x => deriveKey F (fd x) (fe x) (fw x))
      encα (encSilentOption encBits) :=
  (by realize_ppt [deriveKey] : ComputableInPolyTime (fun p : F.Desc × ℕ × List Bool =>
    deriveKey F p.1 p.2.1 p.2.2) (encProd F.encDesc (encProd encNat encBits))
    (encSilentOption encBits)).comp (hfd.prod (hfe.prod hfw))

@[local fun_prop] private theorem optionElim_deriveKey_pt {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {encα : α ↪ List Bool}
    {fd : α → F.Desc} {fe : α → ℕ} {fo : α → Option (List Bool)}
    (hfd : ComputableInPolyTime fd encα F.encDesc)
    (hfe : ComputableInPolyTime fe encα encNat)
    (hfo : ComputableInPolyTime fo encα (encSilentOption encBits)) :
    ComputableInPolyTime (fun x => (fo x).elim none (deriveKey F (fd x) (fe x)))
      encα (encSilentOption encBits) := by
  realize_ppt

private theorem optionMapInr_pt {α β γ : Type}
    {encα : α ↪ List Bool} {encβ : β ↪ List Bool} {encγ : γ ↪ List Bool}
    {fo : γ → Option β} (hfo : ComputableInPolyTime fo encγ (encSilentOption encβ)) :
    ComputableInPolyTime (fun x => Sum.inr <$> fo x : γ → Option (α ⊕ β))
      encγ (encSilentOption (encSum encα encβ)) := by
  have helim : (fun x => Sum.inr <$> fo x : γ → Option (α ⊕ β)) = fun x =>
      Option.elim (fo x) none (fun y => some (.inr y)) := by
    ext x
    cases fo x <;> rfl
  rw [helim]
  realize_ppt

private theorem dhAuthKeyStep_pt (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {encα : α ↪ List Bool}
    {fd : α → F.Desc} {fi : α → Fin 2} {fe : α → ℕ} {fb : α → Bool} {fax : α → DuplexState}
    (hfd : ComputableInPolyTime fd encα F.encDesc)
    (hfi : ComputableInPolyTime fi encα (encFinEnum (Fin 2)))
    (hfe : ComputableInPolyTime fe encα encNat)
    (hfb : ComputableInPolyTime fb encα encBool)
    (hfax : ComputableInPolyTime fax encα encDuplexState) :
    ComputableInPolyTime
      (fun x => Sum.inr <$> ((if !(fb x) then (fax x).set (fi x)
        (((fax x).get (fi x)).submit (fun _ => true) (shareWord F (fd x) (fe x)))
        else fax x).get (1 - fi x)).read.elim none (deriveKey F (fd x) (fe x)))
      encα (encSilentOption (encSum F.encDesc encBits)) ∧
    ComputableInPolyTime
      (fun x => if !(fb x) then (fax x).set (fi x)
        (((fax x).get (fi x)).submit (fun _ => true) (shareWord F (fd x) (fe x)))
        else fax x) encα encDuplexState := by
  have hax' : ComputableInPolyTime (fun x => if !(fb x) then (fax x).set (fi x)
      (((fax x).get (fi x)).submit (fun _ => true) (shareWord F (fd x) (fe x)))
      else fax x) encα encDuplexState := by
    convert (by realize_ppt : ComputableInPolyTime (fun x => if fb x then fax x else
        (fax x).set (fi x) (((fax x).get (fi x)).submit (fun _ => true)
          (shareWord F (fd x) (fe x)))) encα encDuplexState) using 1
    ext x
    cases fb x <;> rfl
  have _ := computable_authSlot_read
  have hout := optionMapInr_pt (encα := F.encDesc) (optionElim_deriveKey_pt hfd hfe
    (by realize_ppt : ComputableInPolyTime (fun x =>
      ((if !(fb x) then (fax x).set (fi x) (((fax x).get (fi x)).submit (fun _ => true)
        (shareWord F (fd x) (fe x))) else fax x).get (1 - fi x)).read)
      encα (encSilentOption encBits)))
  exact ⟨hout, hax'⟩

@[local fun_prop] private theorem keGroupInput_eq_params_pt (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {α : Type} {encα : α ↪ List Bool} {f : α → KeGroupInput}
    (hf : ComputableInPolyTime f encα (keGroupInputPort F descDecoder).query) :
    ComputableInPolyTime (fun x => decide (f x = .params)) encα encBool := by
  let : Finite KeGroupInput :=
    Finite.of_injective (fun k : KeGroupInput => match k with | .params => false | .key => true)
      (by rintro (_ | _) (_ | _) h <;> cases h <;> rfl)
  exact (ComputableInPolyTime.of_finite (fun k : KeGroupInput => decide (k = .params))).comp hf

private theorem dhRealCut_init_isPPT (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (descCap : ℕ → ℕ) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) :
    IsPPTOn (encPPTParam 2) encBits (fun p =>
      (WordCodec.ofDecoder ((dhStateDecoder descDecoder).pair duplexStateDecoder')).enc <$>
        (dhRealCut F descCap gen p.secParam p.corrupted).init) := by
  have _ := hgen
  have _ := F.computableInPolyTime_order
  refine (by realize_ppt : IsPPTOn (encPPTParam 2) encBits (fun p : PPTParam 2 => do
      let d ← gen p.secParam
      let x0 ← F.sampleExp p.secParam d
      let x1 ← F.sampleExp p.secParam d
      return encProd (encDhState F) encDuplexState ({ desc := d, exps :=
        { exp0 := x0 % F.order d, exp1 := x1 % F.order d } }, { secParam := p.secParam })))
    |>.congr fun p => by
    dsimp only [dhRealCut, dhReal, compose, hybridWrap, dhProtocol, fauthDuplex,
      IdealFunctionality.toProtocol, corruptRouter, Machine.comp, WordCodec.ofDecoder]
    simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
      Function.comp_apply, PMF.bind_bind, PMF.pure_bind]

private theorem dhRealCut_isPPT (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {descCap elemCap : ℕ → ℕ}
    (hdesc : ComputableInPolyTime descCap encUnary encUnary)
    (helem : ComputableInPolyTime elemCap encUnary encUnary)
    (helemB : ∀ κ d, (F.encDesc d).length ≤ descCap κ →
      ∀ x : F.Carrier d, (F.encode d x).length ≤ elemCap κ) :
    (dhRealCut F descCap gen).IsPPT (keGroupPartyPort F descDecoder)
      (dhRawNetPort F descDecoder) := by
  let party := keGroupPartyPort F descDecoder
  let rawNet := dhRawNetPort F descDecoder
  have _ := computable_authSlot_read
  have _ := computable_duplexRouted
  have hpartyR : party.reply = encSilentOption (encSum F.encDesc encBits) :=
    DFunLike.ext _ _ fun r => by cases r <;> rfl
  have hrawR : rawNet.reply = encSum (encSilentOption F.encDesc) (encSum (encSilentOption encBits)
      (encSilentOption encBits)) := DFunLike.ext _ _ fun r => by cases r <;> rfl
  refine protocol_isPPT_of_two_channels ((dhStateDecoder descDecoder).pair duplexStateDecoder')
    (dhRealCut_init_isPPT F descDecoder descCap gen hgen)
    (fun p w => 4 * elemCap p.secParam + 6 * twoPortReqCap party rawNet w + 24)
    (by realize_ppt) (dhRealCut_preserve F descDecoder descCap elemCap gen helemB) ?_ ?_
  · let αCtx := (PPTParam 2 × (DhState F × DuplexState)) × (Fin 2 × KeGroupInput)
    let encCtx : αCtx ↪ List Bool := encProd (encProd (encPPTParam 2)
      (encProd (encDhState F) encDuplexState)) party.query
    refine (IsOraclePPTOn.finite_cases (tagEncoding := encBool)
        (tag := fun x : αCtx => decide (x.2.2 = .params)) (branch := fun b x =>
          ProbOracleComp.lowerWith WordInterface.empty x.1.1.replyBound
            (((dhRealCut F descCap gen x.1.1.secParam x.1.1.corrupted).handle
              (.inl (x.2.1, cond b .params .key))).run x.1.2))
        (by realize_ppt) fun b => by
          rw [hpartyR]
          cases b
          · have hk := dhAuthKeyStep_pt F (encα := encCtx) (fd := fun x : αCtx => x.1.2.1.desc)
              (fi := fun x : αCtx => x.2.1) (fe := fun x : αCtx => x.1.2.1.exps.get x.2.1)
              (fb := fun x : αCtx => x.1.2.1.started x.2.1) (fax := fun x : αCtx => x.1.2.2)
              (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
            have _ := hk.1
            have _ := hk.2
            simp only [dhRealStep, dhRealKeyStep, StateT.run, Bool.cond_false,
              ProbOracleComp.lowerWith_ite, ProbOracleComp.lowerWith_pure]
            realize_ppt
          · simp only [dhRealStep, StateT.run, Bool.cond_true,
              ProbOracleComp.lowerWith_ite, ProbOracleComp.lowerWith_pure]
            realize_ppt).congr
      fun ⟨_, _, k⟩ _ _ _ => congrArg (fun m => ProbOracleComp.runWith _ m _) (by cases k <;> rfl)
  · refine (by
      rw [hrawR]
      realize_ppt : ComputableInPolyTime (fun x : (PPTParam 2 × (DhState F × DuplexState)) ×
          DhNetQ => if (F.encDesc x.1.2.1.desc).length ≤ descCap x.1.1.secParam then
          Sum.elim (fun _ => (.inl (some x.1.2.1.desc), x.1.2)) (fun a =>
            ((fun st => (.inr st.1, (x.1.2.1, st.2))) (DuplexState.routed (fun _ _ => true)
              x.1.1.corrupted a x.1.2.2))) x.2
        else Sum.elim (fun _ => (.inl none, x.1.2)) (Sum.elim (fun _ => (.inr (.inl none), x.1.2))
          (fun _ => (.inr (.inr none), x.1.2))) x.2) (encProd (encProd (encPPTParam 2)
        (encProd (encDhState F) encDuplexState)) rawNet.query) (encProd rawNet.reply (encProd
        (encDhState F) encDuplexState))).isOraclePPTOn.congr fun x _ _ _ =>
      congrArg (fun m => ProbOracleComp.runWith _ m _) (by
        dsimp only [dhRealCut, dhRealStep, StateT.run, StateT.pure]
        rcases x.2 with ⟨⟩ | (_ | _) <;> split_ifs <;> simp [ProbOracleComp.lowerWith_pure])

private theorem dhRealCut_step_kernel (F : DecodablePrimeOrderGroupFamily)
    (descCap : ℕ → ℕ) (gen : ℕ → ProbComp F.Desc) (C : Finset (Fin 2)) (κ : ℕ)
    (s1 : DhState F) (s2 : DuplexState) (hds : (F.encDesc s1.desc).length ≤ descCap κ)
    (q : (Fin 2 × KeGroupInput) ⊕ RoutedNetQ 2 KeGroupInput DhNetQ) :
    Machine.closeEval (((dhRealMachine F gen κ C).handle q).run (s1, s2)) =
      Machine.closeEval (((corruptRouter C (dhRealCut F descCap gen κ C)).handle q).run
        (s1, s2)) := by
  dsimp only [dhRealMachine]
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (⟨⟨⟩⟩ | a))
  · have hL := closeEval_corruptRouter_inl C (dhReal F gen κ C) i x (s1, s2)
    have hR := closeEval_corruptRouter_inl C (dhRealCut F descCap gen κ C) i x (s1, s2)
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte] at hL hR
      exact hL.trans hR.symm
    · simp only [hi, ↓reduceIte] at hR
      rw [hR]
      dsimp only [dhRealCut, dhRealStep, StateT.run, StateT.pure]
      simp only [hds, hi, ↓reduceIte, Machine.closeEval_pure]
      cases x
      · exact (congrArg Machine.closeEval (dhRealMachine_handle_params F gen κ C hi s1 s2)).trans
          (Machine.closeEval_pure _)
      · exact (congrArg Machine.closeEval (dhRealMachine_handle_key F gen κ C hi s1 s2)).trans
          (Machine.closeEval_pure _)
  · refine ((congrArg Machine.closeEval (dhRealMachine_handle_inr_inl F gen κ C i x s1 s2)).trans
      (Machine.closeEval_pure _)).trans (Eq.symm ?_)
    by_cases hi : i ∈ C
    · rw [closeEval_corruptRouter_inr_inl_mem C (dhRealCut F descCap gen κ C) hi]
      dsimp only [dhRealCut, dhRealStep, StateT.run, StateT.pure]
      simp only [hds, hi, ↓reduceIte, Machine.closeEval_pure, PMF.map, Function.comp_def,
        PMF.pure_bind]
      rfl
    · exact closeEval_corruptRouter_inr_inl_notMem C (dhRealCut F descCap gen κ C) hi _ _
  · rw [closeEval_corruptRouter_inr_inr C (dhRealCut F descCap gen κ C) (.inl ())]
    dsimp only [dhRealCut, dhRealStep, StateT.run, StateT.pure]
    simp only [hds, ↓reduceIte, Machine.closeEval_pure, PMF.map, Function.comp_def, PMF.pure_bind]
    exact (congrArg Machine.closeEval (dhRealMachine_handle_net_params F gen κ C s1 s2)).trans
      (Machine.closeEval_pure _)
  · rw [closeEval_corruptRouter_inr_inr C (dhRealCut F descCap gen κ C) (.inr a)]
    dsimp only [dhRealCut, dhRealStep, StateT.run, StateT.pure]
    simp only [hds, ↓reduceIte, Machine.closeEval_pure, PMF.map, Function.comp_def, PMF.pure_bind]
    exact (congrArg Machine.closeEval (dhRealMachine_handle_net_duplex F gen κ C a s1 s2)).trans
      (Machine.closeEval_pure _)

private theorem eval_exec_dhReal_eq_cut (F : DecodablePrimeOrderGroupFamily)
    (descCap : ℕ → ℕ) (gen : ℕ → ProbComp F.Desc)
    (hgenB : ∀ κ d, d ∈ (gen κ).eval.support → (F.encDesc d).length ≤ descCap κ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (dhReal F gen) A C Z κ z).eval = (exec (dhRealCut F descCap gen) A C Z κ z).eval := by
  rw [exec_eq_exec_dummy (dhReal F gen), exec_eq_exec_dummy (dhRealCut F descCap gen),
    exec_dummyAdversary, exec_dummyAdversary]
  refine Machine.eval_run_eq_of_kernel (dhRealMachine F gen κ C)
    (corruptRouter C (dhRealCut F descCap gen κ C))
    (fun s => (F.encDesc s.1.desc).length ≤ descCap κ)
    PMF.pure (fun q s hds => ?_) (fun q s hds ⟨r', s'⟩ hy => ?_) ?_ (fun s hs => ?_)
    (absorbAdversary C A Z κ z)
  · refine (PMF.pure_bind _ _).trans ((dhRealCut_step_kernel F descCap gen C κ s.1 s.2 hds
      q).trans ?_)
    exact (PMF.bind_pure _).symm.trans (congrArg (PMF.bind _) (funext fun y =>
      (PMF.pure_bind y.2 (fun x => PMF.pure (y.1, x))).symm))
  · change (r', s') ∈ (Machine.closeEval (((corruptRouter C
      (dhRealCut F descCap gen κ C)).handle q).run s)).support at hy
    change DhState F × DuplexState at s s'
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | q')
    · rw [closeEval_corruptRouter_inl C (dhRealCut F descCap gen κ C)] at hy
      split_ifs at hy with hi
      · exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hy)).2 ▸ hds
      · dsimp only [dhRealCut, dhRealStep, StateT.run, StateT.pure] at hy
        simp only [hds, ↓reduceIte, hi, Machine.closeEval_pure] at hy
        have heq := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hy)
        cases x
        · exact heq.2 ▸ hds
        · have hkeyd : (dhRealKeyStep F i s.1 s.2).2.1.desc = s.1.desc := by
            dsimp only [dhRealKeyStep, DhState.setStarted]
            split_ifs <;> rfl
          exact heq.2 ▸ hkeyd.symm ▸ hds
    · by_cases hi : i ∈ C
      · rw [closeEval_corruptRouter_inr_inl_mem C (dhRealCut F descCap gen κ C) hi] at hy
        dsimp only [dhRealCut, dhRealStep, StateT.run, StateT.pure] at hy
        simp only [hds, hi, ↓reduceIte, Machine.closeEval_pure, PMF.map, Function.comp_def,
          PMF.pure_bind] at hy
        exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hy)).2 ▸ hds
      · rw [closeEval_corruptRouter_inr_inl_notMem C (dhRealCut F descCap gen κ C) hi] at hy
        exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hy)).2 ▸ hds
    · rcases q' with ⟨⟨⟩⟩ | a <;>
        rw [closeEval_corruptRouter_inr_inr C (dhRealCut F descCap gen κ C)] at hy <;>
        dsimp only [dhRealCut, dhRealStep, StateT.run, StateT.pure] at hy <;>
        simp only [hds, ↓reduceIte, Machine.closeEval_pure, PMF.map, Function.comp_def,
          PMF.pure_bind] at hy <;>
        exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hy)).2 ▸ hds
  · dsimp only [dhRealMachine, corruptRouter, dhRealCut]
    exact (PMF.bind_pure _).symm
  · simp only [corruptRouter, dhRealCut, dhReal, compose, hybridWrap, dhProtocol, fauthDuplex,
      IdealFunctionality.toProtocol, Machine.comp, StateT.run, ProbComp.eval_bind,
      ProbComp.eval_pure, bind_assoc, pure_bind] at hs
    supp_cases hs with ⟨d, hd, _, -, _, -, rfl⟩
    exact hgenB κ d hd

/-- Under `hgen`, `A.IsPPT`, `AdversaryRequestCostBounded A`, `Z.IsPPT`, and
`HasPolyRequestCost Z`, one uniform closed strict-PPT machine realizes the output law of
untruncated `exec (dhReal F gen) A C Z` for every `C : Finset (Fin 2)` (no
`SteadyAdversaryAdmissible` or `DhAdversaryAdmissible` required, `#10521`, `#5293`). -/
theorem isPPT_real_exec_dh_execCut (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR}
    (hA : A.IsPPT (dhRealNetPort F descDecoder) control)
    (hAcost : AdversaryRequestCostBounded (dhRealNetPort F descDecoder) control A)
    (C : Finset (Fin 2))
    {Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR}
    (hZ : Z.IsPPT (keGroupPartyPort F descDecoder) control)
    (hcost : HasPolyRequestCost (keGroupPartyPort F descDecoder) control Z) :
    IsPPT encBool (fun κ z => exec (dhReal F gen) A C Z κ z) := by
  obtain ⟨descCap, elemCap, _, hdesc, helem, _, hgenB, helemB, _⟩ :=
    exists_genBounds_of_isPPTOn F hgen
  have hP := dhRealCut_isPPT F descDecoder gen hgen hdesc helem helemB
  have hCapA := (hA.liftAdversary (party := keGroupPartyPort F descDecoder)).replyCapOn_of_cost C Z
    hcost
  have hCapP := hP.corruptRouter
    (WordPort.computable_partyIndex (keGroupInputPort F descDecoder)) |>.replyCapOn_of_cost C
    (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary (keGroupPartyPort F descDecoder)
      (dhRealNetPort F descDecoder) control hAcost C Z hcost)
  exact (isPPT_exec_of_reachable (WordPort.computable_partyIndex (keGroupInputPort F descDecoder))
    hP hA hZ C hCapA hCapP).congr fun κ z =>
      (eval_exec_dhReal_eq_cut F descCap gen hgenB A C Z κ z).symm

/-- For every nonempty corruption set `C.Nonempty`, the output law of untruncated ideal execution
`exec (fkeGroup F gen).toProtocol (compSim (dhSim F) A) C Z` is realized by one uniform closed
strict-PPT machine under `AdversaryRequestCostBounded` (`#10521`, `#5293`). -/
theorem isPPT_ideal_exec_dh_corrupt_execCut (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR}
    (hA : A.IsPPT (dhRealNetPort F descDecoder) control)
    (hAcost : AdversaryRequestCostBounded (dhRealNetPort F descDecoder) control A)
    {C : Finset (Fin 2)} (hC : C.Nonempty)
    {Z : Environment 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR}
    (hZ : Z.IsPPT (keGroupPartyPort F descDecoder) control)
    (hcost : HasPolyRequestCost (keGroupPartyPort F descDecoder) control Z) :
    IsPPT encBool (fun κ z =>
      exec (fkeGroup F gen).toProtocol (compSim (dhSim F) A) C Z κ z) :=
  (isPPT_real_exec_dh_execCut F descDecoder gen hgen control hA hAcost C hZ hcost).congr
    fun κ z => eval_exec_dh_eq_of_nonempty F gen A hC Z κ z

private enc_structure encDhSessionState : DhSessionState where
  exps : (encSilentOption encDhExps), started0 : encBool, started1 : encBool

attribute [local fun_prop] encDhSessionState_exps_polyTime encDhSessionState_started0_polyTime
  encDhSessionState_started1_polyTime encDhSessionState_mk_polyTime

private def dhSessionStateDecoder : Decoder encDhSessionState :=
  ((Decoder.option ((Decoder.pair Decoder.nat Decoder.nat).map
      (fun p => { exp0 := p.1, exp1 := p.2 }) (fun e => (e.exp0, e.exp1))
      (fun _ => rfl) (fun _ => rfl))).pair (Decoder.bool.pair Decoder.bool)).map
    (fun (exps, started0, started1) => { exps, started0, started1 })
    (fun s => (s.exps, s.started0, s.started1))
    (fun _ => rfl) (fun _ => rfl)

private enc_structure encDhMultiState (F : DecodablePrimeOrderGroupFamily)
    (SID : Type) (encSID : SID ↪ List Bool) : DhMultiState F SID where
  secParam : encNat, desc : F.encDesc, sessions : (encAssocList encSID encDhSessionState)

private def dhMultiStateDecoder {F : DecodablePrimeOrderGroupFamily}
    (descDecoder : Decoder F.encDesc) {SID : Type} {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) : Decoder (encDhMultiState F SID encSID) :=
  (Decoder.nat.pair (descDecoder.pair (Decoder.list (sidDecoder.pair dhSessionStateDecoder)))).map
    (fun (secParam, desc, sessions) => { secParam, desc, sessions })
    (fun s => (s.secParam, s.desc, s.sessions))
    (fun _ => rfl) (fun _ => rfl)

private def dhMultiDuplexAssocOut (κ : ℕ) (C : Finset (Fin 2)) {SID : Type} [DecidableEq SID]
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (authTbl : List (SID × DuplexState)) :
    RoutedNetR (List Bool) (Option (List Bool)) × List (SID × DuplexState) :=
  let sid := routedNetSID a
  let step := DuplexState.routed (fun _ _ => true) C (routedNetToSingle a)
    ((assocGet authTbl sid).getD { secParam := κ })
  match a with
  | .inl (i, _) =>
    if i ∈ C then (step.1, assocSet authTbl sid step.2) else (.inl none, authTbl)
  | .inr _ => (step.1, assocSet authTbl sid step.2)

private noncomputable def dhMultiRealAssocCutInit (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (SID : Type) (κ : ℕ) (_ : Finset (Fin 2)) :
    ProbComp (DhMultiState F SID × List (SID × DuplexState)) := do
  let d ← gen κ
  pure ({ secParam := κ, desc := d, sessions := [] }, [])

private noncomputable def dhMultiAssocKeyStep (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] (κ : ℕ) (i : Fin 2) (sid : SID) (e : DhExps)
    (s : DhMultiState F SID × List (SID × DuplexState)) :
    Option (F.Desc ⊕ List Bool) × (DhMultiState F SID × List (SID × DuplexState)) :=
  let sess := (assocGet s.1.sessions sid).getD {}
  let st := (assocGet s.2 sid).getD { secParam := κ }
  let step := dhMultiRealKeyStep F s.1.desc i e sess st
  (step.1, ({ s.1 with sessions := assocSet s.1.sessions sid step.2.1 }, assocSet s.2 sid step.2.2))

private noncomputable def dhMultiRealAssocCutHandle (F : DecodablePrimeOrderGroupFamily)
    (descCap : ℕ → ℕ) (SID : Type) [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × SubSessionInput SID KeGroupInput) ⊕ DhMultiNetQ SID) :
    StateT (DhMultiState F SID × List (SID × DuplexState)) (ProbOracleComp OracleSpec.empty)
      (protocolSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiNetQ SID) (DhNetR F) q) := fun s =>
  if s.1.secParam == κ && (F.encDesc s.1.desc).length ≤ descCap κ then
    match q with
    | .inl (i, req) =>
      if i ∈ C then pure (none, s)
      else match req.input with
        | .params => pure (some (.inl s.1.desc), s)
        | .key => do
          let sess := (assocGet s.1.sessions req.ssid).getD {}
          let e ← ProbOracleComp.sample (dhResolveExps F κ s.1.desc sess.exps)
          pure (dhMultiAssocKeyStep F κ i req.ssid e s)
    | .inr (.inl ()) => pure (.inl (some s.1.desc), s)
    | .inr (.inr a) =>
      let stepOut := dhMultiDuplexAssocOut κ C a s.2
      pure (.inr stepOut.1, (s.1, stepOut.2))
  else
    pure (match q with
      | .inl _ => (none, s)
      | .inr (.inl ()) => (.inl none, s)
      | .inr (.inr (.inl _)) => (.inr (.inl none), s)
      | .inr (.inr (.inr _)) => (.inr (.inr none), s))

@[reducible] private noncomputable def dhMultiRealAssocCut (F : DecodablePrimeOrderGroupFamily)
    (descCap : ℕ → ℕ) (gen : ℕ → ProbComp F.Desc) (SID : Type) [DecidableEq SID] :
    Protocol 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) := fun κ C =>
  { State := DhMultiState F SID × List (SID × DuplexState)
    init := dhMultiRealAssocCutInit F gen SID κ C
    handle := dhMultiRealAssocCutHandle F descCap SID κ C }

attribute [local fun_prop] computable_assocGet computable_assocSet

private theorem length_encDuplexState_default (κ : ℕ) :
    (encDuplexState { secParam := κ }).length ≤ 2 * κ + 12 := by
  have := length_encNat_le_self κ
  enc_len [encDuplexState_apply, encDuplexStateFields, encAuthSlot_apply, encAuthSlotFields]

private theorem dhMultiAssocCut_key_preserve (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (ordCap elemCap : ℕ → ℕ) (p : PPTParam 2) (w : List Bool)
    (s : DhMultiState F SID × List (SID × DuplexState)) (i : Fin 2) (sid0 : SID) (e : DhExps)
    (hord0 : (encNat e.exp0).length ≤ ordCap p.secParam)
    (hord1 : (encNat e.exp1).length ≤ ordCap p.secParam)
    (helem : (F.encode s.1.desc ((e.get i : ZMod (F.order s.1.desc)) • F.generator s.1.desc)).length
      ≤ elemCap p.secParam)
    (hsid : (encSID sid0).length ≤ twoPortReqCap
      (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRawNetPort F descDecoder sidDecoder) w) :
    let sess0 := (assocGet s.1.sessions sid0).getD {}
    let st0 := (assocGet s.2 sid0).getD { secParam := p.secParam }
    let step := dhMultiRealKeyStep F s.1.desc i e sess0 st0
    (encProd (encDhMultiState F SID encSID) (encList (encProd encSID encDuplexState))
      ({ s.1 with sessions := assocSet s.1.sessions sid0 step.2.1 },
        assocSet s.2 sid0 step.2.2)).length ≤
      (encProd (encDhMultiState F SID encSID) (encList (encProd encSID encDuplexState)) s).length +
        (32 * twoPortReqCap (keGroupMultiPartyPort F descDecoder sidDecoder)
          (dhMultiRawNetPort F descDecoder sidDecoder) w +
          24 * ordCap p.secParam + 16 * elemCap p.secParam + 16 * p.secParam + 168) := by
  intro sess0 st0 step
  have hsessLen (v : DhSessionState) : (encDhSessionState step.2.1).length ≤
      (encDhSessionState v).length + (6 * ordCap p.secParam + 8) := by
    dsimp only [step, dhMultiRealKeyStep, DhSessionState.started, DhSessionState.setStarted]
    fin_cases i <;> dsimp only <;> split_ifs <;> rcases hve : v.exps with _ | _ <;>
      enc_len [encDhSessionState_apply, encDhSessionStateFields, encSilentOption_some,
        encSilentOption_none, encDhExps_apply, encDhExpsFields, encBool_apply]
  have htbl1 := length_encList_assocSet_le encSID encDhSessionState s.1.sessions sid0
    {} step.2.1 (6 * ordCap p.secParam + 8) (fun _ => hsessLen _) (fun v _ => hsessLen v)
  have hstLen := length_encDuplexState_submit_le F s.1.desc i (e.get i) (elemCap p.secParam)
    (sess0.started i) st0 helem
  have htbl2 := length_encList_assocSet_le encSID encDuplexState s.2 sid0
    { secParam := p.secParam } step.2.2 (4 * elemCap p.secParam + 8)
    (fun hg => by simpa [step, st0, dhMultiRealKeyStep, hg] using hstLen)
    (fun _ hg => by simpa [step, st0, dhMultiRealKeyStep, hg] using hstLen)
  have hk0 : (encDhSessionState ({} : DhSessionState)).length ≤ 8 := by
    enc_len [encDhSessionState_apply, encDhSessionStateFields, encSilentOption_none, encBool_apply]
  have hve2 := length_encDuplexState_default p.secParam
  dsimp only [encAssocList] at htbl1 htbl2
  enc_len [encDhMultiState_apply, encDhMultiStateFields, encAssocList]

private theorem dhMultiAssocCut_net_preserve (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (ordCap elemCap : ℕ → ℕ) (p : PPTParam 2) (w : List Bool)
    (s : DhMultiState F SID × List (SID × DuplexState))
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (hw : ((dhMultiRealNetPort F descDecoder sidDecoder).query (.inr (.inr a))).length ≤
      twoPortReqCap (keGroupMultiPartyPort F descDecoder sidDecoder)
        (dhMultiRawNetPort F descDecoder sidDecoder) w) :
    (encProd (encDhMultiState F SID encSID) (encList (encProd encSID encDuplexState))
      (s.1, (dhMultiDuplexAssocOut p.secParam p.corrupted a s.2).2)).length ≤
      (encProd (encDhMultiState F SID encSID) (encList (encProd encSID encDuplexState)) s).length +
        (32 * twoPortReqCap (keGroupMultiPartyPort F descDecoder sidDecoder)
          (dhMultiRawNetPort F descDecoder sidDecoder) w +
          24 * ordCap p.secParam + 16 * elemCap p.secParam + 16 * p.secParam + 168) := by
  let cap := twoPortReqCap (keGroupMultiPartyPort F descDecoder sidDecoder)
    (dhMultiRawNetPort F descDecoder sidDecoder) w
  have hle := length_routed_send_and_sid_le F descDecoder sidDecoder a
  let st0 := (assocGet s.2 (routedNetSID a)).getD { secParam := p.secParam }
  have hstLen := length_encDuplexState_routed_le p.corrupted (routedNetToSingle a) st0
    fun _ _ h => (h ▸ hle.2).trans hw
  have htbl2 := length_encList_assocSet_le encSID encDuplexState s.2 (routedNetSID a)
    { secParam := p.secParam } (DuplexState.routed (fun _ _ => true) p.corrupted
      (routedNetToSingle a) st0).2 (6 * cap + 6)
    (fun hg => by simpa [st0, hg] using hstLen) (fun _ hg => by simpa [st0, hg] using hstLen)
  have hsid : (encSID (routedNetSID a)).length ≤ cap := hle.1.trans hw
  have hve2 := length_encDuplexState_default p.secParam
  dsimp only [st0, dhMultiDuplexAssocOut, encAssocList] at htbl2 ⊢
  rcases a with ⟨i, _⟩ | _
  · by_cases hi : i ∈ p.corrupted <;> simp only [hi, ↓reduceIte] <;>
      enc_len [encDhMultiState_apply, encDhMultiStateFields, encAssocList]
  · enc_len [encDhMultiState_apply, encDhMultiStateFields, encAssocList]

private theorem dhMultiRealAssocCut_preserve (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (descCap elemCap ordCap : ℕ → ℕ) (gen : ℕ → ProbComp F.Desc)
    (helemB : ∀ κ d, (F.encDesc d).length ≤ descCap κ →
      ∀ x : F.Carrier d, (F.encode d x).length ≤ elemCap κ)
    (hordB : ∀ κ d, (F.encDesc d).length ≤ descCap κ → (encNat (F.order d)).length ≤ ordCap κ)
    (p : PPTParam 2)
    (req : (WordInterface.protocol (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRawNetPort F descDecoder sidDecoder)).Channel × List Bool)
    (s : DhMultiState F SID × List (SID × DuplexState)) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle
      (fun κ C =>
        { State := DhMultiState F SID × List (SID × DuplexState)
          init := dhMultiRealAssocCutInit F gen SID κ C
          handle := dhMultiRealAssocCutHandle F descCap SID κ C })
      WordInterface.empty
      (WordInterface.protocol (keGroupMultiPartyPort F descDecoder sidDecoder)
        (dhMultiRawNetPort F descDecoder sidDecoder))
      (fun _ _ => WordCodec.ofDecoder ((dhMultiStateDecoder descDecoder sidDecoder).pair
        (Decoder.list (sidDecoder.pair duplexStateDecoder'))))
      p req ((encProd (encDhMultiState F SID encSID)
        (encList (encProd encSID encDuplexState))) s))) :
    res.2.length ≤
      (encProd (encDhMultiState F SID encSID) (encList (encProd encSID encDuplexState)) s).length +
        (32 * twoPortReqCap (keGroupMultiPartyPort F descDecoder sidDecoder)
          (dhMultiRawNetPort F descDecoder sidDecoder) req.2 +
          24 * ordCap p.secParam + 16 * elemCap p.secParam + 16 * p.secParam + 168) := by
  dsimp only [wordHandle, WordCodec.ofDecoder] at hres
  rw [((dhMultiStateDecoder descDecoder sidDecoder).pair
    (Decoder.list (sidDecoder.pair duplexStateDecoder'))).decode_enc s] at hres
  obtain ⟨⟨r, s'⟩, hrs, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
  rcases req with ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, w⟩ <;> dsimp only [WordInterface.protocol, WordInterface.sum,
    WordInterface.net, WordInterface.decodeQuery] at hrs
  · generalize hdec0 : (keGroupMultiPartyPort F descDecoder sidDecoder).queryDecoder.decode w = q0
      at hrs
    dsimp only [dhMultiRealAssocCutHandle, StateT.run, StateT.bind, StateT.pure] at hrs
    rcases q0 with ⟨i, inp⟩
    by_cases hguard : (s.1.secParam == p.secParam &&
        (F.encDesc s.1.desc).length ≤ descCap p.secParam) = true <;>
      simp only [hguard, ↓reduceIte] at hrs
    · by_cases hi : i ∈ p.corrupted <;> simp only [hi, ↓reduceIte] at hrs
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hrs)
        exact Nat.le_add_right _ _
      · cases hinp : inp.input <;> simp only [hinp] at hrs
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hrs)
          exact Nat.le_add_right _ _
        · simp only [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] at hrs
          supp_cases hrs with ⟨e, he, heq⟩
          obtain ⟨_, rfl⟩ := Prod.mk.inj heq
          have hds' := of_decide_eq_true (Bool.and_eq_true_iff.mp hguard).2
          have hlt := mem_support_dhResolveExps
            (ProbOracleComp.support_sample _ ▸ ProbOracleComp.support_lowerWith_subset _ _ _ he)
          have hsidw : (encSID inp.ssid).length ≤ twoPortReqCap
              (keGroupMultiPartyPort F descDecoder sidDecoder)
              (dhMultiRawNetPort F descDecoder sidDecoder) w := by
            rw [twoPortReqCap, hdec0]
            enc_len [keGroupMultiPartyPort, WordPort.party, keGroupMultiInputPort,
              subSessionInputPort, encSubSessionInput_apply, encSubSessionInputFields]
          exact dhMultiAssocCut_key_preserve F descDecoder sidDecoder ordCap elemCap p w s i
            inp.ssid e ((length_encNat_mono hlt.1.le).trans (hordB _ _ hds'))
            ((length_encNat_mono hlt.2.le).trans (hordB _ _ hds')) (helemB _ _ hds' _) hsidw
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hrs)
      exact Nat.le_add_right _ _
  · generalize hdec : (dhMultiRawNetPort F descDecoder sidDecoder).queryDecoder.decode w = q1
      at hrs
    dsimp only [dhMultiRealAssocCutHandle, StateT.run, StateT.bind, StateT.pure, Pure.pure] at hrs
    by_cases hguard : (s.1.secParam == p.secParam &&
        (F.encDesc s.1.desc).length ≤ descCap p.secParam) = true <;>
      simp only [hguard, ↓reduceIte] at hrs
    · rcases q1 with ⟨⟩ | a <;>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hrs)
      · exact Nat.le_add_right _ _
      · refine dhMultiAssocCut_net_preserve F descDecoder sidDecoder ordCap elemCap p w s a ?_
        rw [twoPortReqCap, hdec]
        enc_len [dhMultiRealNetPort, WordPort.sum]
    · rcases q1 with ⟨⟩ | (_ | _) <;>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (WordInterface.eq_of_mem_lowerWith_pure hrs) <;>
        exact Nat.le_add_right _ _

@[local fun_prop] private theorem dhMultiState_secParam_pt
    {F : DecodablePrimeOrderGroupFamily} {SID : Type} {encSID : SID ↪ List Bool}
    {α : Type} {encα : α ↪ List Bool} {f : α → DhMultiState F SID}
    (hf : ComputableInPolyTime f encα (encDhMultiState F SID encSID)) :
    ComputableInPolyTime (fun x => (f x).secParam) encα encNat :=
  encDhMultiState_secParam_polyTime F SID encSID hf

@[local fun_prop] private theorem dhMultiState_desc_pt
    {F : DecodablePrimeOrderGroupFamily} {SID : Type} {encSID : SID ↪ List Bool}
    {α : Type} {encα : α ↪ List Bool} {f : α → DhMultiState F SID}
    (hf : ComputableInPolyTime f encα (encDhMultiState F SID encSID)) :
    ComputableInPolyTime (fun x => (f x).desc) encα F.encDesc :=
  encDhMultiState_desc_polyTime F SID encSID hf

@[local fun_prop] private theorem dhMultiState_sessions_pt
    {F : DecodablePrimeOrderGroupFamily} {SID : Type} {encSID : SID ↪ List Bool}
    {α : Type} {encα : α ↪ List Bool} {f : α → DhMultiState F SID}
    (hf : ComputableInPolyTime f encα (encDhMultiState F SID encSID)) :
    ComputableInPolyTime (fun x => (f x).sessions) encα (encAssocList encSID encDhSessionState) :=
  encDhMultiState_sessions_polyTime F SID encSID hf

@[local fun_prop] private theorem dhMultiState_mk_pt
    {F : DecodablePrimeOrderGroupFamily} {SID : Type} {encSID : SID ↪ List Bool}
    {α : Type} {encα : α ↪ List Bool} {fs : α → ℕ} {fd : α → F.Desc}
    {ft : α → List (SID × DhSessionState)}
    (hfs : ComputableInPolyTime fs encα encNat) (hfd : ComputableInPolyTime fd encα F.encDesc)
    (hft : ComputableInPolyTime ft encα (encAssocList encSID encDhSessionState)) :
    ComputableInPolyTime (fun x => (DhMultiState.mk (fs x) (fd x) (ft x) : DhMultiState F SID))
      encα (encDhMultiState F SID encSID) :=
  encDhMultiState_mk_polyTime F SID encSID hfs hfd hft

@[local fun_prop] private theorem dhSessionState_exps_pt {α : Type} {encα : α ↪ List Bool}
    {f : α → DhSessionState} (hf : ComputableInPolyTime f encα encDhSessionState) :
    ComputableInPolyTime (fun x => (f x).exps) encα (encSilentOption encDhExps) :=
  encDhSessionState_exps_polyTime hf

@[local fun_prop] private theorem dhSessionState_mk_pt {α : Type} {encα : α ↪ List Bool}
    {fe : α → Option DhExps} {f0 f1 : α → Bool}
    (hfe : ComputableInPolyTime fe encα (encSilentOption encDhExps))
    (hf0 : ComputableInPolyTime f0 encα encBool)
    (hf1 : ComputableInPolyTime f1 encα encBool) :
    ComputableInPolyTime (fun x => (DhSessionState.mk (fe x) (f0 x) (f1 x) : DhSessionState))
      encα encDhSessionState :=
  encDhSessionState_mk_polyTime hfe hf0 hf1

@[local fun_prop] private theorem optionGetD_pt {V α : Type} {encV : V ↪ List Bool}
    {encα : α ↪ List Bool} {fo : α → Option V} {fd : α → V}
    (hfo : ComputableInPolyTime fo encα (encSilentOption encV))
    (hfd : ComputableInPolyTime fd encα encV) :
    ComputableInPolyTime (fun x => (fo x).getD (fd x)) encα encV := by
  have h : (fun x => (fo x).getD (fd x)) = fun x => Option.elim (fo x) (fd x) id := by
    ext x
    cases fo x <;> rfl
  rw [h]
  realize_ppt

@[local fun_prop] private theorem dhSessionState_started_pt
    {α : Type} {encα : α ↪ List Bool} {f : α → DhSessionState} {g : α → Fin 2}
    (hf : ComputableInPolyTime f encα encDhSessionState)
    (hg : ComputableInPolyTime g encα (encFinEnum (Fin 2))) :
    ComputableInPolyTime (fun x => (f x).started (g x)) encα encBool := by
  dsimp only [DhSessionState.started]
  realize_ppt

@[local fun_prop] private theorem dhSessionState_setStarted_pt
    {α : Type} {encα : α ↪ List Bool} {f : α → DhSessionState} {g : α → Fin 2}
    (hf : ComputableInPolyTime f encα encDhSessionState)
    (hg : ComputableInPolyTime g encα (encFinEnum (Fin 2))) :
    ComputableInPolyTime (fun x => (f x).setStarted (g x)) encα encDhSessionState := by
  dsimp only [DhSessionState.setStarted]
  realize_ppt

@[local fun_prop] private theorem dhSessionState_withExps_pt
    {α : Type} {encα : α ↪ List Bool} {f : α → DhSessionState} {fe : α → Option DhExps}
    (hf : ComputableInPolyTime f encα encDhSessionState)
    (hfe : ComputableInPolyTime fe encα (encSilentOption encDhExps)) :
    ComputableInPolyTime (fun x => DhSessionState.mk (fe x) (f x).started0 (f x).started1)
      encα encDhSessionState :=
  encDhSessionState_mk_polyTime hfe (encDhSessionState_started0_polyTime hf)
    (encDhSessionState_started1_polyTime hf)

private theorem dhMultiRealAssocCut_init_isPPT (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (descCap : ℕ → ℕ) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) :
    IsPPTOn (encPPTParam 2) encBits (fun p =>
      (WordCodec.ofDecoder ((dhMultiStateDecoder descDecoder sidDecoder).pair
        (Decoder.list (sidDecoder.pair duplexStateDecoder')))).enc <$>
        (dhMultiRealAssocCut F descCap gen SID p.secParam p.corrupted).init) := by
  have _ := hgen
  refine (by realize_ppt : IsPPTOn (encPPTParam 2) encBits (fun p : PPTParam 2 => do
      let d ← gen p.secParam
      return encProd (encDhMultiState F SID encSID) (encAssocList encSID encDuplexState)
        ({ secParam := p.secParam, desc := d, sessions := [] }, []))).congr fun p => by
    dsimp only [dhMultiRealAssocCut, dhMultiRealAssocCutInit, dhMultiReal, compose, dhMultiProtocol,
      hybridWrap, IdealFunctionality.multiSessionProtocol, corruptRouter, Machine.comp,
      WordCodec.ofDecoder]
    simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
      Function.comp_apply, PMF.bind_bind, PMF.pure_bind]

private theorem dhMultiRealAssocCut_isPPT (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {descCap elemCap ordCap : ℕ → ℕ}
    (hdesc : ComputableInPolyTime descCap encUnary encUnary)
    (helem : ComputableInPolyTime elemCap encUnary encUnary)
    (hord : ComputableInPolyTime ordCap encUnary encUnary)
    (helemB : ∀ κ d, (F.encDesc d).length ≤ descCap κ →
      ∀ x : F.Carrier d, (F.encode d x).length ≤ elemCap κ)
    (hordB : ∀ κ d, (F.encDesc d).length ≤ descCap κ → (encNat (F.order d)).length ≤ ordCap κ) :
    (dhMultiRealAssocCut F descCap gen SID).IsPPT
      (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRawNetPort F descDecoder sidDecoder) := by
  let party := keGroupMultiPartyPort F descDecoder sidDecoder
  let rawNet := dhMultiRawNetPort F descDecoder sidDecoder
  let encS := encProd (encDhMultiState F SID encSID) (encAssocList encSID encDuplexState)
  have _ := isPPTOn_dhResolveExps F
  have _ := computable_authSlot_read
  have _ := computable_duplexRouted
  have _ := computable_routedNetSID sidDecoder
  have _ := computable_routedNetToSingle sidDecoder
  refine protocol_isPPT_of_two_channels ((dhMultiStateDecoder descDecoder sidDecoder).pair
      (Decoder.list (sidDecoder.pair duplexStateDecoder'))) (dhMultiRealAssocCut_init_isPPT F
      descDecoder sidDecoder descCap gen hgen) (fun p w => 32 * twoPortReqCap party rawNet w + 24 *
      ordCap p.secParam + 16 * elemCap p.secParam + 16 * p.secParam + 168) (by realize_ppt)
    (dhMultiRealAssocCut_preserve F descDecoder sidDecoder descCap elemCap ordCap gen helemB hordB)
    ?_ ?_
  · refine (IsOraclePPTOn.finite_cases (tagEncoding := encBool) (tag := fun x :
        (PPTParam 2 × (DhMultiState F SID × List (SID × DuplexState))) ×
        (Fin 2 × SubSessionInput SID KeGroupInput) => decide (x.2.2.input = KeGroupInput.params))
        (branch := fun b x => ProbOracleComp.lowerWith WordInterface.empty x.1.1.replyBound
          ((dhMultiRealAssocCutHandle F descCap SID x.1.1.secParam x.1.1.corrupted (.inl (x.2.1,
            ⟨x.2.2.ssid, cond b .params .key⟩))).run x.1.2)) (by realize_ppt) fun b => by
          rw [show party.reply = encSilentOption (encSum F.encDesc encBits) from
            DFunLike.ext _ _ fun r => by cases r <;> rfl]
          cases b
          · have hk := dhAuthKeyStep_pt F (encα := encProd (encProd (encProd (encPPTParam 2) encS)
                party.query) encDhExps) (fd := fun x : ((PPTParam 2 × (DhMultiState F SID ×
                List (SID × DuplexState))) × (Fin 2 × SubSessionInput SID KeGroupInput)) ×
                DhExps => x.1.1.2.1.desc) (fi := fun x => x.1.2.1) (fe := fun x => x.2.get
                x.1.2.1) (fb := fun x => ((assocGet x.1.1.2.1.sessions x.1.2.2.ssid).getD
                {}).started x.1.2.1) (fax := fun x => (assocGet x.1.1.2.2 x.1.2.2.ssid).getD
                { secParam := x.1.1.1.secParam })
              (by fun_prop) (by fun_prop) (by fun_prop) (by realize_ppt) (by realize_ppt)
            have _ := hk.1
            have _ := hk.2
            simp only [dhMultiRealAssocCutHandle, dhMultiAssocKeyStep, dhMultiRealKeyStep,
              StateT.run, Bool.cond_false, ProbOracleComp.lowerWith_ite,
              ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample,
              ProbOracleComp.lowerWith_pure]
            realize_ppt
          · simp only [dhMultiRealAssocCutHandle, StateT.run, Bool.cond_true,
              ProbOracleComp.lowerWith_ite, ProbOracleComp.lowerWith_pure]
            realize_ppt).congr fun ⟨_, _, ⟨_, k⟩⟩ _ _ _ =>
      congrArg (fun m => ProbOracleComp.runWith _ m _) (by cases k <;> rfl)
  · refine (by
      rw [show rawNet.reply = encSum (encSilentOption F.encDesc) (encSum (encSilentOption encBits)
          (encSilentOption encBits)) from DFunLike.ext _ _ fun r => by rcases r with _ | (_ | _) <;>
        simp [rawNet, dhMultiRawNetPort_reply, WordPort.sum, duplexMultiPartyPort_reply,
          duplexPartyPort_reply, duplexBackdoorPort_reply]]
      dsimp only [dhMultiDuplexAssocOut]
      realize_ppt : ComputableInPolyTime (fun x : (PPTParam 2 × (DhMultiState F SID ×
          List (SID × DuplexState))) × DhMultiNetQ SID => if x.1.2.1.secParam == x.1.1.secParam &&
          (F.encDesc x.1.2.1.desc).length ≤ descCap x.1.1.secParam then Sum.elim (fun _ => (.inl
          (some x.1.2.1.desc), x.1.2)) (fun a => (fun st => (.inr st.1, (x.1.2.1, st.2)))
          (dhMultiDuplexAssocOut x.1.1.secParam x.1.1.corrupted a x.1.2.2)) x.2 else Sum.elim
          (fun _ => (.inl none, x.1.2)) (Sum.elim (fun _ => (.inr (.inl none), x.1.2))
          (fun _ => (.inr (.inr none), x.1.2))) x.2)
        (encProd (encProd (encPPTParam 2) encS) rawNet.query) (encProd rawNet.reply encS)
      ).isOraclePPTOn.congr fun x _ _ _ => congrArg (fun m => ProbOracleComp.runWith _ m _) (by
        dsimp only [dhMultiRealAssocCutHandle, dhMultiDuplexAssocOut, StateT.run, StateT.pure]
        rcases x.2 with ⟨⟩ | (_ | _) <;> split_ifs <;> simp [ProbOracleComp.lowerWith_pure])

private theorem dhMultiRealAssocCut_step_kernel (F : DecodablePrimeOrderGroupFamily)
    (descCap : ℕ → ℕ) (gen : ℕ → ProbComp F.Desc) (SID : Type) [DecidableEq SID]
    (C : Finset (Fin 2)) (κ : ℕ) (s1 : DhMultiState F SID) (s2 : List (SID × DuplexState))
    (hsp : s1.secParam = κ) (hds : (F.encDesc s1.desc).length ≤ descCap κ)
    (q : (Fin 2 × SubSessionInput SID KeGroupInput) ⊕ DhMultiRealQ SID) :
    Machine.closeEval (((dhMultiRealMachine F gen SID κ C).handle q).run (s1, assocGet s2)) =
      (Machine.closeEval (((corruptRouter C (dhMultiRealAssocCut F descCap gen SID κ C)).handle
        q).run (s1, s2))).map (fun p => (p.1, (p.2.1, assocGet p.2.2))) := by
  have hguard : (s1.secParam == κ && (F.encDesc s1.desc).length ≤ descCap κ) = true :=
    Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hsp, decide_eq_true hds⟩
  have hupd (sid0 : SID) (st' : DuplexState) : assocGet (assocSet s2 sid0 st') = Function.update
      (assocGet s2) sid0 (some st') := funext fun sid' => by
    by_cases hsid : sid' = sid0 <;> simp [hsid, assocGet_assocSet_self, assocGet_assocSet_ne]
  let mapS : ∀ {α : Type}, α × DhMultiState F SID × List (SID × DuplexState) → α ×
      DhMultiState F SID × (SID → Option DuplexState) := fun p => (p.1, (p.2.1, assocGet p.2.2))
  let P := dhMultiRealAssocCut F descCap gen SID κ C
  have hp {α : Type} {a : α} {lhs rhs} (hl : lhs = PMF.pure (mapS (a, s1, s2)))
      (hr : rhs = PMF.pure (a, s1, s2)) : lhs = rhs.map mapS :=
    hl.trans ((PMF.pure_map mapS (a, s1, s2)).symm.trans (congrArg (PMF.map _) hr.symm))
  change _ = (Machine.closeEval (((corruptRouter C P).handle q).run (s1, s2))).map mapS
  rcases q with ⟨i, ⟨sid, inp⟩⟩ | (⟨i, req⟩ | (⟨⟨⟩⟩ | a))
  · have hL := closeEval_corruptRouter_inl C (dhMultiReal F gen SID κ C) i ⟨sid, inp⟩
      (s1, assocGet s2)
    have hR := closeEval_corruptRouter_inl C P i ⟨sid, inp⟩ (s1, s2)
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte] at hL hR
      exact hL.trans ((PMF.pure_map mapS _).symm.trans (congrArg (PMF.map _) hR.symm))
    · simp only [hi, ↓reduceIte] at hR
      cases inp
      · exact hp ((congrArg Machine.closeEval (dhMultiRealMachine_handle_inl_params F gen κ C hi sid
            (s1, assocGet s2))).trans (Machine.closeEval_pure _)) (by
          rw [hR]
          simp only [P, dhMultiRealAssocCutHandle, StateT.run, hguard, hi, ↓reduceIte,
            Machine.closeEval_pure])
      · refine (dhMultiRealMachine_handle_inl_key F gen κ C hi sid s1 (assocGet s2)).trans
          (Eq.symm ?_)
        rw [hR]
        simp only [P, dhMultiRealAssocCutHandle, StateT.run, hguard, hi, ↓reduceIte]
        rw [Machine.closeEval_bind, Machine.closeEval_sample, PMF.map_bind]
        conv_rhs => simp only [hsp]
        refine (congrArg (PMF.bind _) (funext fun e => ?_)).trans (PMF.bind_pure_comp _ _)
        simp only [Machine.closeEval_pure, PMF.pure_map, dhMultiAssocKeyStep, mapS, hsp, hupd]
        rfl
  · refine hp ((congrArg Machine.closeEval (dhMultiRealMachine_handle_inr_inl F gen κ C i req s1
        (assocGet s2))).trans (Machine.closeEval_pure _)) ?_
    by_cases hi : i ∈ C
    · rw [closeEval_corruptRouter_inr_inl_mem C P hi]
      simp only [P, dhMultiRealAssocCutHandle, StateT.run, hguard, hi, ↓reduceIte,
        Machine.closeEval_pure, PMF.pure_map]
    · exact closeEval_corruptRouter_inr_inl_notMem C P hi req (s1, s2)
  · exact hp ((congrArg Machine.closeEval (dhMultiRealMachine_handle_inr_inr_inl F gen κ C
        (s1, assocGet s2))).trans (Machine.closeEval_pure _)) (by
      rw [closeEval_corruptRouter_inr_inr C P (.inl ())]
      simp only [P, dhMultiRealAssocCutHandle, StateT.run, hguard, ↓reduceIte,
        Machine.closeEval_pure, PMF.pure_map])
  · refine (dhMultiRealMachine_handle_inr_inr_inr F gen κ C a s1 (assocGet s2)).trans (Eq.symm ?_)
    rw [closeEval_corruptRouter_inr_inr C P (.inr a)]
    simp only [P, dhMultiRealAssocCutHandle, StateT.run, hguard, ↓reduceIte, Machine.closeEval_pure]
    rw [PMF.pure_map, PMF.pure_map]
    rcases a with ⟨i, ⟨sid0, x0⟩⟩ | ⟨sid0, b0⟩
    · by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte, dhMultiDuplexAssocOut, routedNetSID, routedNetToSingle, mapS]
        rw [hupd]
        rfl
      · simp only [hi, ↓reduceIte, dhMultiDuplexAssocOut, mapS]
        rfl
    · simp only [dhMultiDuplexAssocOut, routedNetSID, routedNetToSingle, mapS, hupd]
      rfl

private theorem eval_exec_dhMultiReal_eq_assocCut (F : DecodablePrimeOrderGroupFamily)
    (descCap : ℕ → ℕ) (gen : ℕ → ProbComp F.Desc) (SID : Type) [DecidableEq SID]
    (hgenB : ∀ κ d, d ∈ (gen κ).eval.support → (F.encDesc d).length ≤ descCap κ)
    {AdvQ AdvR : Type} (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (dhMultiReal F gen SID) A C Z κ z).eval =
      (exec (dhMultiRealAssocCut F descCap gen SID) A C Z κ z).eval := by
  rw [exec_eq_exec_dummy (dhMultiReal F gen SID), exec_eq_exec_dummy
    (dhMultiRealAssocCut F descCap gen SID), exec_dummyAdversary, exec_dummyAdversary]
  refine Machine.eval_run_eq_of_kernel (dhMultiRealMachine F gen SID κ C)
    (corruptRouter C (dhMultiRealAssocCut F descCap gen SID κ C))
    (fun s => s.1.secParam = κ ∧ (F.encDesc s.1.desc).length ≤ descCap κ)
    (fun s => PMF.pure (s.1, assocGet s.2)) (fun q s hs => ?_)
    (fun q s ⟨hsp, hds⟩ ⟨r', s'⟩ hy => ?_) ?_ (fun s hs => ?_) (absorbAdversary C A Z κ z)
  · refine (PMF.pure_bind _ _).trans ((dhMultiRealAssocCut_step_kernel F descCap gen SID C κ s.1
      s.2 hs.1 hs.2 q).trans ?_)
    simp only [PMF.map, Function.comp_def]
    exact congrArg (PMF.bind _) (funext fun y =>
      (PMF.pure_bind (y.2.1, assocGet y.2.2) (fun x => PMF.pure (y.1, x))).symm)
  · have hguard : (s.1.secParam == κ && (F.encDesc s.1.desc).length ≤ descCap κ) = true :=
      Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hsp, decide_eq_true hds⟩
    let P := dhMultiRealAssocCut F descCap gen SID κ C
    change (r', s') ∈ (Machine.closeEval (((corruptRouter C P).handle q).run s)).support at hy
    change DhMultiState F SID × List (SID × DuplexState) at s s'
    have hp {α : Type} {x : α} {t : List (SID × DuplexState)} {y : α × DhMultiState F SID ×
        List (SID × DuplexState)} (hm : y ∈ (PMF.pure (x, s.1, t)).support) :
        y.2.1.secParam = κ ∧ (F.encDesc y.2.1.desc).length ≤ descCap κ :=
      (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)).2 ▸ ⟨hsp, hds⟩
    rcases q with ⟨i, req⟩ | q'
    · rw [closeEval_corruptRouter_inl C P] at hy
      split_ifs at hy with hi
      · exact hp hy
      · simp only [P, dhMultiRealAssocCutHandle, StateT.run, hguard, ↓reduceIte, hi] at hy
        cases hrq : req.input <;> simp only [hrq] at hy
        · rw [Machine.closeEval_pure] at hy
          exact hp hy
        · rw [Machine.closeEval_bind, Machine.closeEval_sample] at hy
          supp_cases hy with ⟨e, -, heq⟩
          rw [Machine.closeEval_pure] at heq
          exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp heq)).2 ▸ ⟨hsp, hds⟩
    · rcases q' with ⟨i, _⟩ | ⟨⟨⟩ | _⟩
      · by_cases hi : i ∈ C
        · rw [closeEval_corruptRouter_inr_inl_mem C P hi] at hy
          simp only [P, dhMultiRealAssocCutHandle, StateT.run, hguard, hi, ↓reduceIte,
            Machine.closeEval_pure, PMF.pure_map] at hy
          exact hp hy
        · rw [closeEval_corruptRouter_inr_inl_notMem C P hi] at hy
          exact hp hy
      all_goals
        rw [closeEval_corruptRouter_inr_inr C P] at hy
        simp only [P, dhMultiRealAssocCutHandle, StateT.run, hguard, ↓reduceIte,
          Machine.closeEval_pure, PMF.pure_map] at hy
        exact hp hy
  · simp only [dhMultiRealMachine, corruptRouter, dhMultiRealAssocCut, dhMultiRealAssocCutInit,
      dhMultiReal, compose, dhMultiProtocol, hybridWrap, IdealFunctionality.multiSessionProtocol,
      Machine.comp, StateT.run, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind]
    exact congrArg (PMF.bind _) (funext fun d => congrArg PMF.pure (Prod.ext rfl (funext fun sid =>
      (assocGet_nil sid).symm)))
  · simp only [corruptRouter, dhMultiRealAssocCut, dhMultiRealAssocCutInit, ProbComp.eval_bind,
      ProbComp.eval_pure] at hs
    supp_cases hs with ⟨d, hd, rfl⟩
    exact ⟨rfl, hgenB κ d hd⟩

/-- Under `hgen`, `A.IsPPT`, `AdversaryRequestCostBounded A`, `Z.IsPPT`, and
`HasPolyRequestCost Z`, one uniform closed strict-PPT machine realizes the output law of
untruncated `exec (dhMultiReal F gen SID) A C Z` for every `C : Finset (Fin 2)` (no
`SteadyAdversaryAdmissible` or `DhMultiAdversaryAdmissible` required, `#10521`, `#11047`). -/
theorem isPPT_real_exec_dhMulti_execCut (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR}
    (hA : A.IsPPT (dhMultiRealNetPort F descDecoder sidDecoder) control)
    (hAcost : AdversaryRequestCostBounded (dhMultiRealNetPort F descDecoder sidDecoder) control A)
    (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR}
    (hZ : Z.IsPPT (keGroupMultiPartyPort F descDecoder sidDecoder) control)
    (hcost : HasPolyRequestCost (keGroupMultiPartyPort F descDecoder sidDecoder) control Z) :
    IsPPT encBool (fun κ z => exec (dhMultiReal F gen SID) A C Z κ z) := by
  obtain ⟨descCap, elemCap, ordCap, hdesc, helem, hord, hgenB, helemB, hordB⟩ :=
    exists_genBounds_of_isPPTOn F hgen
  have hP := dhMultiRealAssocCut_isPPT F descDecoder sidDecoder gen hgen hdesc helem hord helemB
    hordB
  have hCapA :=
    (hA.liftAdversary (party := keGroupMultiPartyPort F descDecoder sidDecoder)).replyCapOn_of_cost
      C Z hcost
  have hCapP := (hP.corruptRouter
    (WordPort.computable_partyIndex
      (keGroupMultiInputPort F descDecoder sidDecoder))).replyCapOn_of_cost
      C (absorbAdversary C A Z)
      (hasPolyRequestCost_absorbAdversary (keGroupMultiPartyPort F descDecoder sidDecoder)
        (dhMultiRealNetPort F descDecoder sidDecoder) control hAcost C Z hcost)
  exact (isPPT_exec_of_reachable
    (WordPort.computable_partyIndex (keGroupMultiInputPort F descDecoder sidDecoder))
    hP hA hZ C hCapA hCapP).congr fun κ z =>
      (eval_exec_dhMultiReal_eq_assocCut F descCap gen SID hgenB A C Z κ z).symm

/-- For every nonempty corruption set `C.Nonempty`, the output law of untruncated multi-session
ideal execution `exec (fkeGroupMulti F gen SID).toProtocol (compSim (dhMultiSim F SID) A) C Z` is
realized by one uniform closed strict-PPT machine under `AdversaryRequestCostBounded` (`#10521`,
`#11047`). -/
theorem isPPT_ideal_exec_dhMulti_corrupt_execCut (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool}
    (sidDecoder : Decoder encSID) (gen : ℕ → ProbComp F.Desc)
    (hgen : IsPPTOn encUnary F.encDesc gen) {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR}
    (hA : A.IsPPT (dhMultiRealNetPort F descDecoder sidDecoder) control)
    (hAcost : AdversaryRequestCostBounded (dhMultiRealNetPort F descDecoder sidDecoder) control A)
    {C : Finset (Fin 2)} (hC : C.Nonempty)
    {Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR}
    (hZ : Z.IsPPT (keGroupMultiPartyPort F descDecoder sidDecoder) control)
    (hcost : HasPolyRequestCost (keGroupMultiPartyPort F descDecoder sidDecoder) control Z) :
    IsPPT encBool (fun κ z =>
      exec (fkeGroupMulti F gen SID).toProtocol (compSim (dhMultiSim F SID) A) C Z κ z) :=
  (isPPT_real_exec_dhMulti_execCut F descDecoder sidDecoder gen hgen control hA hAcost C hZ
    hcost).congr fun κ z => eval_exec_dhMulti_eq_of_nonempty F gen C hC A Z κ z

end ClosedExecPPT

end Cslib.Crypto.Protocols.UC

end
