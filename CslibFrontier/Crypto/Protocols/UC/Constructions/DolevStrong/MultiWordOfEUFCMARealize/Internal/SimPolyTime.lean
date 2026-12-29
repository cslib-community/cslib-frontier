/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordOfEUFCMARealize.Internal.SimPotential
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.LookupUpdate
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BoundedTable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.Certificates
import CslibFrontier.Tactic.RealizePPT

/-!
# Internal Polynomial-Time and Oracle-PPT Certificates for `multiDSWordSimOfEUFCMA`

Internal module backing `MultiWordOfEUFCMARealize` (`#1212`). Certifies:

* polynomial-time packing and unpacking of the two-table excess-padded state codec from
  `MultiWordOfEUFCMARealize.Internal.SimPotential` (`cpt_mJointUnpack` and `cpt_mJointPack`);
* uniform strict oracle-PPT execution of a single `msgCap`-gated `stepParty` activation of
  `dsWordSim` over `encDSWordState` (`oppt_mStep_single`);
* uniform strict oracle-PPT execution of a single `k`-tagged `syncSigSim (keyTaggedWordSig S n)`
  activation interpreted against `mDSSubMachine` via
  `IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth` and `mSub_fits`
  (`oppt_mSub_single`);
* the combined unpacked four-branch handler `mSimRawProg`, its strict oracle-PPT certificate
  `oppt_mSim_raw`, and its exact `runWith` agreement `runWith_mSimRawProg_eq` with
  `multiDSWordSimOfEUFCMA`.

External callers should import `MultiWordOfEUFCMARealize` rather than this module.
-/

public section

namespace Cslib.Crypto.Protocols.UC.DolevStrong.MultiWordOfEUFCMA.Internal

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.DolevStrong
open Cslib.Probability Turing.MultiTapeTM
open Cslib.ForMathlib.List (upsertAssoc)

/-! ### Argument and result records -/

/-- Input bundle for a single-session `stepParty` simulator activation. -/
structure MStepArg (m : ℕ) where
  /-- Active PPT parameter. -/
  param : PPTParam (m + 1)
  /-- Target session key. -/
  key : MultiBCSid (m + 1)
  /-- Stepped party index. -/
  party : Fin (m + 1)
  /-- Decoded single-session `DSWordState`. -/
  st : DSWordState (m + 1)

/-- Input bundle for a single-session `keyTaggedWordSig` `syncSigSim` activation. -/
structure MSubArg (m : ℕ) where
  /-- Active PPT parameter. -/
  param : PPTParam (m + 1)
  /-- Shared honest key table. -/
  keys : Fin (m + 1) → SyncSigKeyPair
  /-- Target session key. -/
  key : MultiBCSid (m + 1)
  /-- Session shadow `SyncNetState`. -/
  net : SyncNetState (m + 1) (SyncSignedChain (m + 1))
  /-- Raw encoded session `DSWordState`. -/
  wD : List Bool
  /-- Unkeyed `SyncSigFullNetQ` query. -/
  iq : SyncSigFullNetQ (m + 1)

/-- Output bundle of a single-session `keyTaggedWordSig` `syncSigSim` activation. -/
structure MSubOut (m : ℕ) where
  /-- Untagged `SyncSigRealR` reply. -/
  rep : SyncSigRealR (m + 1)
  /-- Untagged updated shadow `SyncNetState`. -/
  net : SyncNetState (m + 1) (SyncSignedChain (m + 1))
  /-- Whether `mDSSubMachine` executed at least one admitted step. -/
  touched : Bool
  /-- Re-encoded updated `DSWordState`. -/
  wD : List Bool

noncomputable section

/-- Framed encoding of `MStepArg m` at threshold `t` and sender `sd`. -/
enc_structure encMStepArg (m : ℕ) (t : ℕ) (sd : Fin (m + 1)) : MStepArg m where
  param : (encPPTParam (m + 1)), key : (encMultiBCSid (m + 1)),
  party : (encFinEnum (Fin (m + 1))), st : (encDSWordState (m + 1) t sd)

/-- Framed encoding of `MSubArg m`. -/
enc_structure encMSubArg (m : ℕ) : MSubArg m where
  param : (encPPTParam (m + 1)), keys : (encSyncSigKeys (m + 1)),
  key : (encMultiBCSid (m + 1)), net : (encSyncNetState m), wD : encBits,
  iq : (syncSigFullNetPort (m + 1)).query

/-- Framed encoding of `MSubOut m`. -/
enc_structure encMSubOut (m : ℕ) : MSubOut m where
  rep : (syncSigRealNetPort (m + 1)).reply, net : (encSyncNetState m),
  touched : encBool, wD : encBits

/-! ### Shared polynomial-time table, key-table, and public-key combinators -/

private theorem cpt_lookupGetD {γ K V : Type} [DecidableEq K]
    {eg : γ ↪ List Bool} {eK : K ↪ List Bool} {eV : V ↪ List Bool}
    {tbl : γ → List (K × V)} {key : γ → K} {dflt : γ → V}
    (htbl : ComputableInPolyTime tbl eg (encList (encProd eK eV)))
    (hkey : ComputableInPolyTime key eg eK)
    (hdflt : ComputableInPolyTime dflt eg eV) :
    ComputableInPolyTime (fun x => ((tbl x).lookup (key x)).getD (dflt x)) eg eV :=
  ((ComputableInPolyTime.listLookup_with htbl hkey).optionElimWithInput
    (body := fun _ v => v) hdflt (.snd eg eV)).of_enc_eq fun x => by
      cases (tbl x).lookup (key x) <;> rfl

private theorem cpt_lookupNet {m : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    {tbl : γ → MNetTbl m} {key : γ → MultiBCSid (m + 1)} {cor : γ → Finset (Fin (m + 1))}
    (htbl : ComputableInPolyTime tbl eg (encMNetTbl m))
    (hkey : ComputableInPolyTime key eg (encMultiBCSid (m + 1)))
    (hcor : ComputableInPolyTime cor eg (encFinite (Finset (Fin (m + 1))))) :
    ComputableInPolyTime (fun x => ((tbl x).lookup (key x)).getD { corrupt := cor x })
      eg (encSyncNetState m) :=
  cpt_lookupGetD htbl hkey ((ComputableInPolyTime.of_finite
    (encIn := encFinite (Finset (Fin (m + 1)))) (encOut := encSyncNetState m)
    fun C => { corrupt := C }).comp hcor)

private theorem cpt_lookupDSWord {m t : ℕ} (sd : Fin (m + 1)) {γ : Type} {eg : γ ↪ List Bool}
    {raw : γ → List (MultiBCSid (m + 1) × List Bool)} {key : γ → MultiBCSid (m + 1)}
    {cor : γ → Finset (Fin (m + 1))}
    (hraw : ComputableInPolyTime raw eg (encMultiBCRawTable (m + 1)))
    (hkey : ComputableInPolyTime key eg (encMultiBCSid (m + 1)))
    (hcor : ComputableInPolyTime cor eg (encFinite (Finset (Fin (m + 1))))) :
    ComputableInPolyTime (fun x => ((raw x).lookup (key x)).getD
      (encDSWordState (m + 1) t sd (multiDSInitSession (cor x)))) eg encBits :=
  cpt_lookupGetD hraw hkey ((ComputableInPolyTime.of_finite
    (encIn := encFinite (Finset (Fin (m + 1)))) (encOut := encBits)
    fun C => encDSWordState (m + 1) t sd (multiDSInitSession C)).comp hcor)

private theorem cpt_mapKeys {n : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    {fkeys : γ → Fin n → SyncSigKeyPair} {g : γ → List Bool → List Bool}
    (hkeys : ComputableInPolyTime fkeys eg (encSyncSigKeys n))
    (hg : ComputableInPolyTime (fun z : γ × List Bool => g z.1 z.2) (encProd eg encBits) encBits) :
    ComputableInPolyTime (fun x i => (⟨g x (fkeys x i).pk, g x (fkeys x i).sk⟩ : SyncSigKeyPair))
      eg (encSyncSigKeys n) :=
  ComputableInPolyTime.finFn fun i =>
    let hkp := (ComputableInPolyTime.finFn_apply encSyncSigKeyPair i).comp hkeys
    let hpk := (by realize_ppt :
      ComputableInPolyTime SyncSigKeyPair.pk encSyncSigKeyPair encBits).comp hkp
    let hsk := (by realize_ppt :
      ComputableInPolyTime SyncSigKeyPair.sk encSyncSigKeyPair encBits).comp hkp
    ((hg.comp (ComputableInPolyTime.id'.prod hpk)).prod
      (hg.comp (ComputableInPolyTime.id'.prod hsk))).of_enc_eq fun _ => rfl

private theorem cpt_mapPks {m : ℕ} {γ : Type} {eg : γ ↪ List Bool}
    {fnet : γ → SyncNetState (m + 1) (SyncSignedChain (m + 1))} {g : γ → List Bool → List Bool}
    (hnet : ComputableInPolyTime fnet eg (encSyncNetState m))
    (hg : ComputableInPolyTime (fun z : γ × List Bool => g z.1 z.2) (encProd eg encBits) encBits) :
    ComputableInPolyTime
      (fun x => { fnet x with pks := fun i => ((fnet x).pks i).map (g x) })
      eg (encSyncNetState m) := by
  have hsome : ComputableInPolyTime (fun w : List Bool => some w) encBits
      (encSilentOption encBits) := by realize_ppt
  have hpks0 := (by realize_ppt : ComputableInPolyTime SyncNetState.pks (encSyncNetState m)
    (encSyncSigPks (m + 1))).comp hnet
  have hpks : ComputableInPolyTime (fun x i => ((fnet x).pks i).map (g x))
      eg (encSyncSigPks (m + 1)) :=
    ComputableInPolyTime.finFn fun i =>
      (((ComputableInPolyTime.finFn_apply (encSilentOption encBits) i).comp
        hpks0).optionElimWithInput (body := fun x pk => some (g x pk)) (.const none)
        (hsome.comp hg)).of_enc_eq fun x => by
          dsimp only [Function.comp_apply]
          cases (fnet x).pks i <;> rfl
  realize_ppt

/-! ### Polynomial-time `mJointUnpack` and `mJointPack` -/

/-- `mJointUnpack` is polynomial-time computable in `(param, stateWord)`. -/
theorem cpt_mJointUnpack (S : WordSignatureScheme) (m t : ℕ) :
    ComputableInPolyTime
      (fun x : PPTParam (m + 1) × List Bool => mJointUnpack S t x.1.secParam x.2)
      (encProd (encPPTParam (m + 1)) encBits) (encMJointParts m) := by
  let eIn := encProd (encPPTParam (m + 1)) encBits
  have hr := (mRawDec m).computableInPolyTime.comp
    ((Decoder.bits.pair Decoder.unary).computableInPolyTime.comp
      (.snd (encPPTParam (m + 1)) encBits)).fst'
  have hK : ComputableInPolyTime (fun z : (PPTParam (m + 1) × List Bool) × List Bool =>
      syncSigKeyBound S z.1.1.secParam) (encProd eIn encBits) encUnary :=
    (computable_syncSigKeyBound S).comp (by realize_ppt)
  have hw := ComputableInPolyTime.snd eIn encBits
  have hcw : ComputableInPolyTime (fun z : (PPTParam (m + 1) × List Bool) × List Bool =>
      mClampWord (syncSigKeyBound S z.1.1.secParam) z.2) (encProd eIn encBits) encBits :=
    ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.unary_le' (ComputableInPolyTime.length_bits.comp hw) hK) hw (.const [])
  have hnorm (sd : Fin (m + 1)) : ComputableInPolyTime
      (fun p : Unit × List Bool => (mDSEntryCodec m t sd).enc ((mDSEntryCodec m t sd).decode p.2))
      (encProd encUnit encBits) encBits :=
    (dsWordStateDecoder (m + 1) t sd).computableInPolyTime.encoding_comp.comp (.snd _ _)
  have hrawD := (computable_multiBCTable_normRaw (fun _ : Unit => mDSEntryCodec m t) hnorm).comp
    ((ComputableInPolyTime.const ()).prod hr.snd'.snd')
  exact ((cpt_mapKeys hr.fst' hcw).prod (hr.snd'.fst'.prod hrawD)).of_enc_eq fun _ => rfl

private theorem cpt_mMsgWeight (cS dS : ℕ) {γ : Type} {eg : γ ↪ List Bool}
    {fK fkl fl : γ → ℕ} (hK : ComputableInPolyTime fK eg encUnary)
    (hkl : ComputableInPolyTime fkl eg encUnary) (hl : ComputableInPolyTime fl eg encUnary) :
    ComputableInPolyTime (fun x => mMsgWeight cS dS (fK x) (fkl x) (fl x)) eg encUnary := by
  realize_ppt [mMsgWeight]

private theorem cpt_mSetPot {n : ℕ} (cS dS : ℕ) {γ : Type} {eg : γ ↪ List Bool}
    {fK fkl : γ → ℕ} {fP : γ → Finset (SyncSignedChain n)}
    (hK : ComputableInPolyTime fK eg encUnary) (hkl : ComputableInPolyTime fkl eg encUnary)
    (hP : ComputableInPolyTime fP eg (encSignedChainSet n)) :
    ComputableInPolyTime (fun x => mSetPot cS dS (fK x) (fkl x) (fP x)) eg encUnary := by
  have hf := ComputableInPolyTime.fst eg (encSyncSignedChain n)
  have hml := ComputableInPolyTime.length_bits.comp ((by realize_ppt :
    ComputableInPolyTime SyncSignedChain.msg (encSyncSignedChain n) encBits).comp (.snd eg _))
  exact (ComputableInPolyTime.unary_sum.comp (ComputableInPolyTime.mapWithInput
    (f := fun x (sc : SyncSignedChain n) => mMsgWeight cS dS (fK x) (fkl x) sc.msg.length)
    (hP.of_enc_eq (g := fun x => sortedFinsetList (encSyncSignedChain n) (fP x)) fun _ => rfl)
    (cpt_mMsgWeight cS dS (hK.comp hf) (hkl.comp hf) hml))).of_enc_eq
    fun x => congrArg encUnary (sum_sortedFinsetList_eq (encSyncSignedChain n) (fP x) _).symm

private theorem cpt_mNetPot {m : ℕ} (cS dS : ℕ) {γ : Type} {eg : γ ↪ List Bool}
    {fK fkl : γ → ℕ} {fnet : γ → SyncNetState (m + 1) (SyncSignedChain (m + 1))}
    (hK : ComputableInPolyTime fK eg encUnary) (hkl : ComputableInPolyTime fkl eg encUnary)
    (hnet : ComputableInPolyTime fnet eg (encSyncNetState m)) :
    ComputableInPolyTime (fun x => mNetPot cS dS (fK x) (fkl x) (fnet x)) eg encUnary := by
  let eFn := encFinFn (m + 1) (encSignedChainSet (m + 1))
  have hfn {g} (hg : ComputableInPolyTime g (encSyncNetState m) eFn) :=
    ComputableInPolyTime.unary_finSum fun j =>
      cpt_mSetPot cS dS hK hkl ((ComputableInPolyTime.finFn_apply _ j).comp (hg.comp hnet))
  have _ := hfn (g := SyncNetState.outbox) (by realize_ppt)
  have _ := hfn (g := SyncNetState.injected) (by realize_ppt)
  have _ := cpt_mSetPot cS dS hK hkl ((by realize_ppt : ComputableInPolyTime
    SyncNetState.prevHonest (encSyncNetState m) (encSignedChainSet (m + 1))).comp hnet)
  have _ := hfn (g := SyncNetState.prevInjected) (by realize_ppt)
  realize_ppt [mNetPot]

private theorem cpt_mR0Len {n t : ℕ} [NeZero n] (sd : Fin n) :
    ComputableInPolyTime (mR0Len sd t) (encDSWordState n t sd) encUnary := by
  have hinsp : ComputableInPolyTime (mInspLen sd) (encDSWordState n t sd) encUnary :=
    (ComputableInPolyTime.length_bits.comp ((computable_dsSyncSigStepRouted (t := t) sd).comp
      (((ComputableInPolyTime.const (∅ : Finset (Fin n))).prod .id').prod
        (.const (.inr (.inspectParty sd))))).fst'.encoding_comp).of_enc_eq fun _ => rfl
  have _ := hinsp.comp (ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.decide_eq' (computable_dsWordState_currentRound sd) (.const 0))
    .id' ((computable_stepHonestPartyWord sd).comp (ComputableInPolyTime.id'.prod (.const sd))))
  realize_ppt [mR0Len]

/-- `mJointPack` is polynomial-time computable in `MJointCtx m`. -/
theorem cpt_mJointPack (S : WordSignatureScheme) (m t cS dS : ℕ) :
    ComputableInPolyTime
      (fun x : MJointCtx m => mJointPack S t cS dS x.param.secParam x.param.corrupted x.parts)
      (encMJointCtx m) encBits := by
  let eC := encMJointCtx m
  let eK := encMultiBCSid (m + 1)
  have hf := ComputableInPolyTime.fst eC eK
  have hk := ComputableInPolyTime.snd eC eK
  have hK := (computable_syncSigKeyBound S).comp (by realize_ppt :
    ComputableInPolyTime (fun z : MJointCtx m × MultiBCSid (m + 1) => z.1.param.secParam)
      (encProd eC eK) encUnary)
  have hkl := ComputableInPolyTime.length_bits.comp hk.encoding_comp
  have htblA : ComputableInPolyTime (fun x : MJointCtx m => x.parts.tblA) eC (encMNetTbl m) :=
    by realize_ppt
  have hrawD : ComputableInPolyTime (fun x : MJointCtx m => x.parts.rawD) eC
      (encMultiBCRawTable (m + 1)) := by realize_ppt
  have hcor : ComputableInPolyTime (fun z : MJointCtx m × MultiBCSid (m + 1) =>
      z.1.param.corrupted) (encProd eC eK) (encFinite (Finset (Fin (m + 1)))) := by realize_ppt
  have hnet := cpt_lookupNet (htblA.comp hf) hk hcor
  have hpow : ComputableInPolyTime (fun z : MJointCtx m × MultiBCSid (m + 1) =>
      mSessFactor (m + 1) t ^ syncNetStepsLeft (t + 1)
        ((z.1.parts.tblA.lookup z.2).getD { corrupt := z.1.param.corrupted }))
      (encProd eC eK) encUnary :=
    ((ComputableInPolyTime.binary_boundedTable (fun j => mSessFactor (m + 1) t ^ j)
      (syncNetMaxSteps (m + 1) (t + 1))).comp (ComputableInPolyTime.unary_to_binary.comp
        ((computable_syncNetStepsLeft m (t + 1)).comp hnet))).of_enc_eq fun _ => by
      simp [Function.comp_apply, syncNetStepsLeft_le]
  have hds := (computable_multiBCSid_sender hk).finite_cases fun sd =>
    let hst := (dsWordStateDecoder (m + 1) t sd).computableInPolyTime.comp
      (cpt_lookupDSWord (t := t) sd (hrawD.comp hf) hk hcor)
    (ComputableInPolyTime.length_bits.comp hst.encoding_comp).prod ((cpt_mR0Len sd).comp hst)
  have hrawL := ((ComputableInPolyTime.const 8).unary_mul'
    (ComputableInPolyTime.length_bits.comp hnet.encoding_comp)).unary_add'
    ((ComputableInPolyTime.const 4).unary_mul' hds.fst')
  have hr0P := ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.decide_eq' ((by realize_ppt : ComputableInPolyTime
      SyncNetState.currentRound (encSyncNetState m) encNat).comp hnet) (.const 0))
    (hds.snd'.unary_mul' (cpt_mMsgWeight cS dS hK hkl hds.snd')) (.const 0)
  have hbase := ((hrawL.unary_add' (hK.unary_add' (.const 1))).unary_add'
    (cpt_mNetPot cS dS hK hkl hnet)).unary_add' hr0P
  have hex := (hpow.unary_mul' hbase).unary_sub' hrawL
  have hks : ComputableInPolyTime (fun x : MJointCtx m => mActiveKeys x.parts.tblA x.parts.rawD)
      eC (encList eK) :=
    ComputableInPolyTime.dedup ((ComputableInPolyTime.listAppend eK).comp
      ((ComputableInPolyTime.mapWithInput (f := fun _ => Prod.fst) htblA
        (ComputableInPolyTime.snd eC (encProd eK (encSyncNetState m))).fst').prod
       (ComputableInPolyTime.mapWithInput (f := fun _ => Prod.fst) hrawD
        (ComputableInPolyTime.snd eC (encProd eK encBits)).fst')))
  have hparts : ComputableInPolyTime MJointCtx.parts eC (encMJointParts m) := by realize_ppt
  exact (hparts.encoding_comp.prod
    (ComputableInPolyTime.unary_sum.comp (ComputableInPolyTime.mapWithInput hks hex))).encoding_comp

/-! ### Single-session `stepParty` oracle-PPT certificate -/

private theorem cpt_mBCBackQ {n : ℕ} [NeZero n] {γ : Type} {eg : γ ↪ List Bool}
    {fk : γ → MultiBCSid n} {fb : γ → BroadcastBackQ n (List Bool)}
    (hk : ComputableInPolyTime fk eg (encMultiBCSid n))
    (hb : ComputableInPolyTime fb eg (broadcastBackPort n .bits).query) :
    ComputableInPolyTime (fun x => (Sum.inr (fk x, fb x) : MBCIdealQ n))
      eg (multiBCNetPort n).query :=
  (ComputableInPolyTime.sumInr (multiBCPartyPort n).query (multiBCBackPort n).query).comp
    (hk.prod hb)

private theorem cpt_mStepArg_fields {m t : ℕ} (sd : Fin (m + 1)) {msgCap : ℕ → ℕ}
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    let eA := encMStepArg m t sd
    ComputableInPolyTime (fun a : MStepArg m => a.param.replyBound) eA encUnary ∧
      ComputableInPolyTime MStepArg.key eA (encMultiBCSid (m + 1)) ∧
      ComputableInPolyTime MStepArg.party eA (encFinEnum (Fin (m + 1))) ∧
      ComputableInPolyTime MStepArg.st eA (encDSWordState (m + 1) t sd) ∧
      ComputableInPolyTime (fun a : MStepArg m => msgCap a.param.secParam) eA encNat :=
  ⟨by realize_ppt, by realize_ppt, by realize_ppt, by realize_ppt, hmsgCap.comp (by realize_ppt)⟩

private theorem oppt_mStep_r0 {m t : ℕ} (sd : Fin (m + 1)) {msgCap : ℕ → ℕ}
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    IsOraclePPTOn (Operation := Unit) (encMStepArg m t sd) (encDSWordState (m + 1) t sd) fun a =>
      ProbOracleComp.lowerWith (mIdealIface (m + 1)) a.param.replyBound (do
        let r ← queryNet (Sum.inr (a.key, BroadcastBackQ.poll) : MBCIdealQ (m + 1))
        match pollSubmitted r with
        | some msg =>
          if msg.length ≤ msgCap a.param.secParam then do
            let _ ← queryNet (Sum.inr (a.key, BroadcastBackQ.finalize) : MBCIdealQ (m + 1))
            pure (stepHonestPartyWord sd t a.party { a.st.1 with senderInput := some msg } a.st.2)
          else pure a.st
        | none => pure a.st) := by
  let port := multiBCNetPort (m + 1)
  obtain ⟨hlim, hk, hi, hst, hmc⟩ := cpt_mStepArg_fields (t := t) sd hmsgCap
  refine port.lowerWith_bind
    (port.isOraclePPTOn_netCall (cpt_mBCBackQ hk (.const BroadcastBackQ.poll)) hlim) ?_
  have hf := ComputableInPolyTime.fst (encMStepArg m t sd) port.reply
  have hfa := hf.comp (ComputableInPolyTime.fst (encProd (encMStepArg m t sd) port.reply) encBits)
  have hmsg := ComputableInPolyTime.snd (encProd (encMStepArg m t sd) port.reply) encBits
  have hst' := (computable_stepHonestPartyWord sd).comp
    (((computable_dsWordState_setSenderInput (t := t) sd).comp
      ((hst.comp hfa).prod hmsg)).prod (hi.comp hfa))
  have hle := ComputableInPolyTime.binary_le'
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length_bits.comp hmsg))
    (hmc.comp hfa)
  exact ((mIdealIface (m + 1)).isOraclePPTOn_lowerWith_optionCases encBits
    (lim := fun z : MStepArg m × MBCIdealR (m + 1) => z.1.param.replyBound)
    (hs := fun z msg => if msg.length ≤ msgCap z.1.param.secParam then
        queryNet (.inr (z.1.key, .finalize)) >>= fun _ => pure (stepHonestPartyWord sd t z.1.party
          { z.1.st.1 with senderInput := some msg } z.1.st.2)
      else pure z.1.st)
    (hn := fun z => pure z.1.st)
    ((computable_pollSubmitted (m + 1)).comp (.snd (encMStepArg m t sd) port.reply))
    (port.lowerWith_ite hle
      ((mIdealIface (m + 1)).isOraclePPTOn_lowerWith_queryIgnore _ (.const ())
        ((cpt_mBCBackQ hk (.const BroadcastBackQ.finalize)).comp hfa).encoding_comp (hlim.comp hfa)
        (port.lowerWith_pure hst'))
      (port.lowerWith_pure (hst.comp hfa)))
    (port.lowerWith_pure (hst.comp hf))).of_eq fun ⟨_, r⟩ => by
      dsimp only [Function.comp_apply]
      cases pollSubmitted r <;> rfl

private theorem oppt_mStep_fin {m t : ℕ} (sd : Fin (m + 1)) {msgCap : ℕ → ℕ}
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    IsOraclePPTOn (Operation := Unit) (encMStepArg m t sd) (encDSWordState (m + 1) t sd) fun a =>
      ProbOracleComp.lowerWith (mIdealIface (m + 1)) a.param.replyBound (
        let res := stepHonestPartyWord sd t a.party a.st.1 a.st.2
        let out := (res.1.decided t a.party).getD none
        let tail := queryNet (Sum.inr (a.key, BroadcastBackQ.deliver a.party) : MBCIdealQ (m + 1))
          >>= fun _ => pure res
        if bcBackQFits (n := m + 1) (msgCap a.param.secParam) (.corruptBroadcast out) = true then
          queryNet (Sum.inr (a.key, BroadcastBackQ.corruptBroadcast out) : MBCIdealQ (m + 1)) >>=
            fun _ => tail
        else tail) := by
  let port := multiBCNetPort (m + 1)
  obtain ⟨hlim, hk, hi, hst, hmc⟩ := cpt_mStepArg_fields (t := t) sd hmsgCap
  have hstep := (computable_stepHonestPartyWord (t := t) sd).comp (hst.prod hi)
  have hout := (by realize_ppt : ComputableInPolyTime
    (fun o : Option (Option (List Bool)) => o.getD none)
    (encSilentOption (encSilentOption encBits)) (encSilentOption encBits)).comp
    ((computable_dsWordState_decided (t := t) sd).comp (hstep.prod hi))
  let eBQ := encSum (encSilentOption (encSilentOption encBits))
    (encSilentOption (encFinEnum (Fin (m + 1))))
  have hcb : ComputableInPolyTime (fun a : MStepArg m =>
      BroadcastBackQ.corruptBroadcast (n := m + 1)
        (((stepHonestPartyWord sd t a.party a.st.1 a.st.2).1.decided t a.party).getD none))
      (encMStepArg m t sd) (broadcastBackPort (m + 1) .bits).query :=
    ((by realize_ppt : ComputableInPolyTime (fun o => Sum.inl (some o))
      (encSilentOption encBits) eBQ).comp hout).of_enc_eq fun _ => rfl
  have hdl : ComputableInPolyTime (fun a : MStepArg m =>
      BroadcastBackQ.deliver (M := List Bool) a.party)
      (encMStepArg m t sd) (broadcastBackPort (m + 1) .bits).query :=
    ((by realize_ppt : ComputableInPolyTime (fun i => Sum.inr (some i))
      (encFinEnum (Fin (m + 1))) eBQ).comp hi).of_enc_eq fun _ => rfl
  have htail := (mIdealIface (m + 1)).isOraclePPTOn_lowerWith_queryIgnore _ (.const ())
    (cpt_mBCBackQ hk hdl).encoding_comp hlim (port.lowerWith_pure hstep)
  exact port.lowerWith_ite
    (ComputableInPolyTime.decide_eq' ((computable_bcBackQFits (m + 1)).comp (hmc.prod hcb))
      (.const true))
    ((mIdealIface (m + 1)).isOraclePPTOn_lowerWith_queryIgnore _ (.const ())
      (cpt_mBCBackQ hk hcb).encoding_comp hlim htail) htail

/-- Uniform strict oracle-PPT certificate for one lifted `msgCap`-gated `stepParty` activation of
`dsWordSim` over `encDSWordState`. -/
theorem oppt_mStep_single {m t : ℕ} (sd : Fin (m + 1)) {msgCap : ℕ → ℕ}
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    IsOraclePPTOn (Operation := Unit) (encMStepArg m t sd) (encDSWordState (m + 1) t sd) fun a =>
      (fun r => (r.2.hybrid, r.2.syncSig)) <$>
        ProbOracleComp.lowerWith (mIdealIface (m + 1)) a.param.replyBound
          (ProbOracleComp.simulate (multiDSLiftSimQuery a.key (msgCap a.param.secParam))
            (((dsWordSim (m + 1) sd t a.param.secParam a.param.corrupted).handle
              (.inr (.inl (.stepParty a.party)))).run ⟨a.st.1, a.st.2⟩)) := by
  let port := multiBCNetPort (m + 1)
  obtain ⟨_, _, hi, hst, _⟩ := cpt_mStepArg_fields (t := t) sd hmsgCap
  have hcur := (computable_dsWordState_currentRound sd).comp hst
  have hnr := (computable_dsWordState_nextRound sd).comp (hst.prod hi)
  have hr0 := ((ComputableInPolyTime.decide_eq' hcur (.const 0)).bool_and'
    ((ComputableInPolyTime.decide_eq' hnr (.const 0)).bool_and'
      (ComputableInPolyTime.decide_eq' hi (.const sd)))).of_enc_eq (encD := encBool)
    (g := fun a => decide (a.st.2.currentRound = 0 ∧ a.st.1.nextRound a.party = 0 ∧ a.party = sd))
    fun _ => by simp
  have hfin := ((ComputableInPolyTime.decide_eq' hcur (.const (t + 1))).bool_and'
    (ComputableInPolyTime.decide_eq' hnr (.const (t + 1)))).of_enc_eq (encD := encBool)
    (g := fun a : MStepArg m =>
      decide (a.st.2.currentRound = t + 1 ∧ a.st.1.nextRound a.party = t + 1)) fun _ => by simp
  refine (port.lowerWith_ite (computable_finset_mem (by realize_ppt : ComputableInPolyTime
        (fun a : MStepArg m => a.param.corrupted) (encMStepArg m t sd) (encFinite _)) hi)
    (port.lowerWith_pure hst) <| port.lowerWith_ite hr0 (oppt_mStep_r0 sd hmsgCap) <|
      port.lowerWith_ite hfin (oppt_mStep_fin sd hmsgCap)
        (port.lowerWith_pure ((computable_stepHonestPartyWord sd).comp (hst.prod hi)))).of_eq
    fun a => (congrArg (ProbOracleComp.lowerWith (mIdealIface (m + 1)) a.param.replyBound) ?_).trans
      (ProbOracleComp.lowerWith_map _ _ _ _)
  have hdl : bcBackQFits (msgCap a.param.secParam) (.deliver a.party) = true := rfl
  dsimp only [dsWordSim, StateT.run]
  split_ifs with _ _ _ hcb <;> try rfl
  · simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, multiDSLiftSimQuery,
      bcBackQFits, ↓reduceIte, bind_map_left, map_bind]
    refine congrArg (queryNet _ >>= ·) (funext fun r => ?_)
    rcases r with _ | (⟨_ | msg, _, _⟩ | _) <;>
      dsimp only [pollSubmitted, multiDSClampReply] <;> try rfl
    by_cases hle : msg.length ≤ msgCap a.param.secParam <;>
      simp [hle, multiDSLiftSimQuery, bcBackQFits]
  all_goals simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure, multiDSLiftSimQuery, hcb, hdl, Bool.false_eq_true, ↓reduceIte,
    pure_bind, bind_map_left, map_bind, map_pure]

/-! ### Single-session `keyTaggedWordSig` `syncSigSim` oracle-PPT certificate -/

/-- Uniform strict oracle-PPT certificate for the pure `msgCap`-gated `mDSSubMachine` word handler
indexed by `MSubArg m`. -/
theorem oppt_mSub_handler {m t : ℕ} (sd : Fin (m + 1)) {msgCap : ℕ → ℕ}
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    IsOraclePPTOn (Operation := Unit) (encHandlerCall (encMSubArg m) (encFinite Unit) encBits)
      (encProd encBits encBits) fun z =>
      wordHandle (mDSSubMachine (m + 1) sd t msgCap) (mIdealIface (m + 1)) (mSigSubIface (m + 1))
        (fun _ _ => WordCodec.ofDecoder (Decoder.bool.pair (dsWordStateDecoder (m + 1) t sd)))
        z.1.param z.2.1 z.2.2 := by
  let n := m + 1
  let eA := encMSubArg m
  let eR := encProd (encProd (encFinite Unit) encBits) encBits
  have hhf := ComputableInPolyTime.fst eA eR
  have hhr := ComputableInPolyTime.snd eA eR
  have hhiq := (syncSigIdealNetPort n).queryDecoder.computableInPolyTime.comp hhr.fst'.snd'
  have hhs := (Decoder.bool.pair (dsWordStateDecoder n t sd)).computableInPolyTime.comp hhr.snd'
  have hhC := (by realize_ppt : ComputableInPolyTime (fun a : MSubArg m => a.param.corrupted)
    eA (encFinite (Finset (Fin n)))).comp hhf
  have hhmc := hmsgCap.comp ((by realize_ppt : ComputableInPolyTime
    (fun a : MSubArg m => a.param.secParam) eA encUnary).comp hhf)
  have hlift : ComputableInPolyTime (fun iq : SyncSigIdealQ n =>
      (Sum.inr (multiSyncSigLiftIdealQ ⟨0, 0⟩ iq) : MultiDSFullNetQ n))
      (syncSigIdealNetPort n).query (multiDSFullNetPort n).query :=
    ((ComputableInPolyTime.sumInr (multiDSNetPort n).query
      (multiSyncSigIdealNetPort n).query).comp
      (ComputableInPolyTime.sumElim
        ((ComputableInPolyTime.sumInl (multiSyncSigPartyPort n).query
          (multiSyncSigBackPort n).query).comp ((ComputableInPolyTime.fst _ _).prod
          ((ComputableInPolyTime.const (⟨0, 0⟩ : MultiBCSid n)).prod (.snd _ _))))
        ((ComputableInPolyTime.sumInr (multiSyncSigPartyPort n).query
          (multiSyncSigBackPort n).query).comp
          ((ComputableInPolyTime.const (⟨0, 0⟩ : MultiBCSid n)).prod .id')))).of_enc_eq fun iq => by
      rcases iq with ⟨_, _⟩ | _ <;> rfl
  have hfitC : ComputableInPolyTime (fun z => mSubFits z.1.param.corrupted
      (msgCap z.1.param.secParam) ((syncSigIdealNetPort n).queryDecoder.decode z.2.1.2))
      (encProd eA eR) encBool :=
    ((computable_multiDSNetQFits n).comp
      ((hhC.prod ((ComputableInPolyTime.const 1).prod hhmc)).prod (hlift.comp hhiq))).of_enc_eq
      fun z => by
        dsimp only [Function.comp_apply]
        rcases (syncSigIdealNetPort n).queryDecoder.decode z.2.1.2 with ⟨_, _⟩ | _ <;>
          simp [multiDSNetQFits, multiSyncSigLiftIdealQ, mSubFits]
  have hrejC : ComputableInPolyTime (fun z =>
      (syncSigIdealNetPort n).reply
        (mSubReject ((syncSigIdealNetPort n).queryDecoder.decode z.2.1.2)))
      (encProd eA eR) encBits :=
    ((ComputableInPolyTime.sumElim (.const (.inl none)) .id').comp
      ((computable_multiDSNetReject n).comp (hlift.comp hhiq))).encoding_comp.of_enc_eq fun z => by
      dsimp only [Function.comp_apply]
      rcases (syncSigIdealNetPort n).queryDecoder.decode z.2.1.2 with ⟨_, _⟩ | _ <;> rfl
  have hdsC := (computable_dsSyncSigStepRouted (t := t) sd).comp ((hhC.prod hhs.snd').prod hhiq)
  exact (ComputableInPolyTime.ite hfitC
    (hdsC.fst'.encoding_comp.prod ((ComputableInPolyTime.const true).prod hdsC.snd').encoding_comp)
    (hrejC.prod hhs.encoding_comp)).isOraclePPTOn.of_eq fun z => by
    simp only [wordHandle, mDSSubMachine, StateT.run, mSubStep, mSigSubIface, WordInterface.net,
      ProbOracleComp.lowerWith_pure, map_pure]
    split_ifs <;> rfl

/-- Single-session `keyTaggedWordSig` `syncSigSim` activation interpreted against `mDSSubMachine`,
with reply and shadow public keys untagged into `MSubOut m`. -/
def mSubSingleProg {m : ℕ} (S : WordSignatureScheme) (t : ℕ) (sd : Fin (m + 1))
    (msgCap : ℕ → ℕ) (a : MSubArg m) : FunctionOracleComp Unit (MSubOut m) :=
  let st0 := (dsWordStateDecoder (m + 1) t sd).decode a.wD
  (fun ((rep, sA'), (touched, st')) =>
    (⟨Sum.map id (untagSyncSigFullNetR (m + 1)) rep, untagSyncNet (m + 1) sA'.net,
      touched, encDSWordState (m + 1) t sd st'⟩ : MSubOut m)) <$>
    ProbOracleComp.lowerWith (mIdealIface (m + 1)) a.param.replyBound
      ((mDSSubMachine (m + 1) sd t msgCap a.param.secParam a.param.corrupted).runFrom
        (((syncSigSim (keyTaggedWordSig S (m + 1)) (m + 1) sd (t + 1)
          a.param.secParam a.param.corrupted).handle
          (.inr (tagSyncSigFullNetQ a.key a.iq))).run
          ⟨tagSyncSigKeys a.key a.keys, tagSyncSigNet a.key a.net⟩)
        (false, st0))

private theorem cpt_mSub_prep {m t : ℕ} (sd : Fin (m + 1)) :
    let n := m + 1
    let lim (a : MSubArg m) :=
      (encDSWordState n t sd ((dsWordStateDecoder n t sd).decode a.wD)).length +
        (n + 8) * (n + 4) + 4
    ComputableInPolyTime (fun a : MSubArg m =>
        ((⟨a.param.secParam, lim a, a.param.corrupted⟩,
          (⟨tagSyncSigKeys a.key a.keys, tagSyncSigNet a.key a.net⟩ : SyncSigSimState n)),
          (Sum.inr (tagSyncSigFullNetQ a.key a.iq) : SyncSigRealQ n)))
        (encMSubArg m) (encProd (encSyncSigSimCtx m) (syncSigRealNetPort n).query) ∧
      ComputableInPolyTime (fun a : MSubArg m =>
        encProd encBool (encDSWordState n t sd) (false, (dsWordStateDecoder n t sd).decode a.wD))
        (encMSubArg m) encBits := by
  let n := m + 1
  let eA := encMSubArg m
  have hA : ComputableInPolyTime (fun a : MSubArg m => (a.param, a.keys, a.key, a.net, a.wD, a.iq))
      eA (encProd (encPPTParam n) (encProd (encSyncSigKeys n) (encProd (encMultiBCSid n)
        (encProd (encSyncNetState m) (encProd encBits (syncSigFullNetPort n).query))))) :=
    ComputableInPolyTime.id'.of_enc_eq fun _ => rfl
  have hk := hA.snd'.snd'.fst'
  have hst0 := (dsWordStateDecoder n t sd).computableInPolyTime.comp hA.snd'.snd'.snd'.snd'.fst'
  have hlim := ((ComputableInPolyTime.length_bits.comp hst0.encoding_comp).unary_add'
    (.const ((n + 8) * (n + 4)))).unary_add' (.const 4)
  have hsetP : ComputableInPolyTime
      (fun z : PPTParam n × ℕ => (⟨z.1.secParam, z.2, z.1.corrupted⟩ : PPTParam n))
      (encProd (encPPTParam n) encUnary) (encPPTParam n) := by realize_ppt
  have htagW := (computable_tagSyncSigMsg n).comp
    ((hk.comp (.fst eA encBits)).prod (.snd eA encBits))
  have hsA : ComputableInPolyTime (fun a : MSubArg m =>
      (⟨tagSyncSigKeys a.key a.keys, tagSyncSigNet a.key a.net⟩ : SyncSigSimState n))
      eA (encSyncSigSimRaw m) :=
    ((cpt_mapKeys hA.snd'.fst' htagW).prod
      (cpt_mapPks hA.snd'.snd'.snd'.fst' htagW)).of_enc_eq fun _ => rfl
  have htagQ := (ComputableInPolyTime.sumInr (syncSigPartyPort n).query
    (syncSigFullNetPort n).query).comp
      ((computable_tagSyncSigFullNetQ n).comp (hk.prod hA.snd'.snd'.snd'.snd'.snd'))
  exact ⟨(((hsetP.comp (hA.fst'.prod hlim)).prod hsA).prod htagQ).of_enc_eq fun _ => rfl,
    ((ComputableInPolyTime.const false).prod hst0).encoding_comp.of_enc_eq fun _ => rfl⟩

private theorem cpt_mSub_fin {m t : ℕ} (sd : Fin (m + 1)) :
    let n := m + 1
    let subDec := Decoder.bool.pair (dsWordStateDecoder n t sd)
    ComputableInPolyTime (fun z : (SyncSigRealR n × SyncSigSimState n) × List Bool =>
      (⟨Sum.map id (untagSyncSigFullNetR n) z.1.1, untagSyncNet n z.1.2.net,
        (subDec.decode z.2).1, encDSWordState n t sd (subDec.decode z.2).2⟩ : MSubOut m))
      (encProd (encProd (syncSigRealNetPort n).reply (encSyncSigSimRaw m)) encBits)
      (encMSubOut m) := by
  let n := m + 1
  let eSR := encProd (syncSigRealNetPort n).reply (encSyncSigSimRaw m)
  have huntagN := cpt_mapPks (g := fun _ w => untagKeyWord n w)
    (ComputableInPolyTime.id' (encIn := encSyncNetState m))
    (((multiBCSidDecoder n).pair Decoder.bits).computableInPolyTime.snd'.comp
      (.snd (encSyncNetState m) encBits))
  have huntagR := ComputableInPolyTime.sumElim
    (ComputableInPolyTime.sumInl (syncSigPartyPort n).reply (syncSigFullNetPort n).reply)
    ((ComputableInPolyTime.sumInr (syncSigPartyPort n).reply (syncSigFullNetPort n).reply).comp
      (computable_untagSyncSigFullNetR m))
  have hsf := ComputableInPolyTime.fst eSR encBits
  have hsd' := (Decoder.bool.pair (dsWordStateDecoder n t sd)).computableInPolyTime.comp
    (ComputableInPolyTime.snd eSR encBits)
  have hnetP : ComputableInPolyTime SyncSigSimState.net (encSyncSigSimRaw m) (encSyncNetState m) :=
    by realize_ppt
  exact ((huntagR.comp hsf.fst').prod ((huntagN.comp (hnetP.comp hsf.snd')).prod
    (hsd'.fst'.prod hsd'.snd'.encoding_comp))).of_enc_eq fun ⟨⟨r, _⟩, _⟩ => by cases r <;> rfl

/-- Uniform strict oracle-PPT certificate for `mSubSingleProg`. -/
theorem oppt_mSub_single {m t : ℕ} (S : WordSignatureScheme) (sd : Fin (m + 1))
    {msgCap : ℕ → ℕ} (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    IsOraclePPTOn (Operation := Unit) (encMSubArg m) (encMSubOut m)
      (mSubSingleProg S t sd msgCap) := by
  let eSub := encProd encBool (encDSWordState (m + 1) t sd)
  let subDec : Decoder eSub := Decoder.bool.pair (dsWordStateDecoder (m + 1) t sd)
  let subCod : StateCodec (mDSSubMachine (m + 1) sd t msgCap) :=
    fun _ _ => WordCodec.ofDecoder subDec
  obtain ⟨hprep, hinit⟩ := cpt_mSub_prep (t := t) sd
  have hqP := (syncSigIdealNetPort (m + 1)).polyBounded_decodeQuery (encMSubArg m)
  have hsim := IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth
    (isOraclePPTOn_syncSigSim_handle (keyTaggedWordSig S (m + 1)) sd (t + 1)) (External := Unit)
    (operationEncoding := encFinite Unit) (stateEncoding := encBits)
    (handler := fun a => wordHandle (mDSSubMachine (m + 1) sd t msgCap) (mIdealIface (m + 1))
      (mSigSubIface (m + 1)) subCod a.param) hprep (oppt_mSub_handler sd hmsgCap) hinit
    (fun _ w => w ∈ Set.range eSub) (fun _ => ⟨_, rfl⟩)
    (growth := fun _ w => dsGrowthConst (m + 1) t * (((syncSigIdealNetPort (m + 1)).query
      ((syncSigIdealNetPort (m + 1)).queryDecoder.decode w)).length + 1))
    (by growth_poly [hqP]) fun a req _ ⟨st, hst⟩ _ hres => by
      subst hst
      simp only [wordHandle, mDSSubMachine, StateT.run, subCod, subDec.decode_enc,
        ProbOracleComp.lowerWith_pure, map_pure, mSigSubIface, WordInterface.net, mSubStep] at hres
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
      refine ⟨⟨_, rfl⟩, ?_⟩
      split_ifs
      · have hg := (length_dsSyncSigStepRouted_le (t := t) sd a.param.corrupted
          ((syncSigIdealNetPort (m + 1)).queryDecoder.decode req.2) st.2).2
        change (eSub (true, _)).length ≤ (eSub st).length + _
        simp only [eSub, length_encProd]
        exact (Nat.add_le_add_left hg 3).trans (Nat.add_assoc 3 _ _).ge
      · exact Nat.le_add_right _ _
  refine (hsim.map (cpt_mSub_fin (t := t) sd)).congr fun a σ o sO => ?_
  set st0 := (dsWordStateDecoder (m + 1) t sd).decode a.wD
  let lim := (encDSWordState (m + 1) t sd st0).length + (m + 1 + 8) * (m + 1 + 4) + 4
  let sA0 : SyncSigSimState (m + 1) := ⟨tagSyncSigKeys a.key a.keys, tagSyncSigNet a.key a.net⟩
  let prog := ((syncSigSim (keyTaggedWordSig S (m + 1)) (m + 1) sd (t + 1)
    a.param.secParam a.param.corrupted).handle (.inr (tagSyncSigFullNetQ a.key a.iq))).run sA0
  have heq := runWith_wordHandle_lowerWith_eq_runWith_lowerWith_runFrom_of_repliesFit
    (mDSSubMachine (m + 1) sd t msgCap) (mIdealIface (m + 1)) (mSigSubIface (m + 1)) subCod a.param
    lim prog o (false, st0) sO
    ((mSub_fits (keyTaggedWordSig S (m + 1)) sd t a.param.secParam a.param.replyBound msgCap
      a.param.corrupted (tagSyncSigFullNetQ a.key a.iq) sA0 st0).1 σ o sO)
  refine ((ProbOracleComp.runWith_map o _ _ sO).trans
    ((congrArg (PMF.map _) heq).trans (PMF.map_comp _ _ _))).trans ?_
  refine (congrArg (PMF.map · _) (funext fun ⟨⟨r, st'⟩, sO'⟩ => ?_)).trans
    (ProbOracleComp.runWith_map o _ _ sO).symm
  exact congrArg (fun p : Bool × DSWordState (m + 1) =>
    ((⟨Sum.map id (untagSyncSigFullNetR (m + 1)) r.1, untagSyncNet (m + 1) r.2.net,
      p.1, encDSWordState (m + 1) t sd p.2⟩ : MSubOut m), sO')) (subDec.decode_enc st')

/-! ### Combined unpacked four-branch handler -/

/-- Unpacked four-branch word-level handler for `multiDSWordSimOfEUFCMA`. -/
def mSimRawProg {m : ℕ} (S : WordSignatureScheme) (t : ℕ) (cap msgCap : ℕ → ℕ)
    (x : MJointCtx m × RoutedNetQ (m + 1) (MultiBCInput (m + 1)) (MultiDSSigFullNetQ (m + 1))) :
    FunctionOracleComp Unit (List Bool × MJointParts m) :=
  let p := x.1.param
  let u := x.1.parts
  match x.2 with
  | .inl _ => pure ((multiDSSigRoutedNetPort (m + 1)).reply (.inl none), u)
  | .inr (.inl dq) =>
    let k := dq.1
    let i := DSNetQ.equivFin (m + 1) dq.2
    if decide (k.sid < cap p.secParam) && decide (i ∉ p.corrupted) then
      let st0 := (dsWordStateDecoder (m + 1) t k.sender).decode ((u.rawD.lookup k).getD
        (encDSWordState (m + 1) t k.sender (multiDSInitSession p.corrupted)))
      (fun st' => ((multiDSSigRoutedNetPort (m + 1)).reply (.inr (.inl .ack)),
        { u with rawD := upsertAssoc k (encDSWordState (m + 1) t k.sender st') u.rawD })) <$>
        ((fun r => (r.2.hybrid, r.2.syncSig)) <$>
          ProbOracleComp.lowerWith (mIdealIface (m + 1)) p.replyBound
            (ProbOracleComp.simulate (multiDSLiftSimQuery k (msgCap p.secParam))
              (((dsWordSim (m + 1) k.sender t p.secParam p.corrupted).handle
                (.inr (.inl (.stepParty i)))).run ⟨st0.1, st0.2⟩)))
    else pure ((multiDSSigRoutedNetPort (m + 1)).reply (.inr (.inl .ack)), u)
  | .inr (.inr (.inl _)) =>
    pure ((multiDSSigRoutedNetPort (m + 1)).reply (.inr (.inr (.inl none))), u)
  | .inr (.inr (.inr nq)) =>
    if multiSyncSigNetQFits p.corrupted (cap p.secParam) nq = true then
      let kp := multiSyncSigFullNetQEquiv (m + 1) nq
      let net0 := (u.tblA.lookup kp.1).getD { corrupt := p.corrupted }
      let wD0 := (u.rawD.lookup kp.1).getD
        (encDSWordState (m + 1) t kp.1.sender (multiDSInitSession p.corrupted))
      (fun res : MSubOut m =>
        ((multiDSSigRoutedNetPort (m + 1)).reply (.inr (.inr res.rep)),
          ⟨u.keys, upsertAssoc kp.1 res.net u.tblA,
            if res.touched then upsertAssoc kp.1 res.wD u.rawD else u.rawD⟩)) <$>
        mSubSingleProg S t kp.1.sender msgCap ⟨p, u.keys, kp.1, net0, wD0, kp.2⟩
    else pure ((multiDSSigRoutedNetPort (m + 1)).reply
      (.inr (.inr (.inr (multiSyncSigNetReject nq)))), u)

private theorem cpt_mCtx_fst {m : ℕ} {Q : Type} (eQ : Q ↪ List Bool) :
    let eIn := encProd (encMJointCtx m) eQ
    ComputableInPolyTime (fun x : MJointCtx m × Q => x.1.param) eIn (encPPTParam (m + 1)) ∧
      ComputableInPolyTime (fun x : MJointCtx m × Q => x.1.param.corrupted)
        eIn (encFinite (Finset (Fin (m + 1)))) ∧
      ComputableInPolyTime (fun x : MJointCtx m × Q => x.1.param.secParam) eIn encUnary ∧
      ComputableInPolyTime (fun x : MJointCtx m × Q => x.1.parts) eIn (encMJointParts m) ∧
      ComputableInPolyTime (fun x : MJointCtx m × Q => x.1.parts.keys)
        eIn (encSyncSigKeys (m + 1)) ∧
      ComputableInPolyTime (fun x : MJointCtx m × Q => x.1.parts.tblA) eIn (encMNetTbl m) ∧
      ComputableInPolyTime (fun x : MJointCtx m × Q => x.1.parts.rawD)
        eIn (encMultiBCRawTable (m + 1)) :=
  ⟨by realize_ppt, by realize_ppt, by realize_ppt, by realize_ppt,
    by realize_ppt, by realize_ppt, by realize_ppt⟩

private theorem oppt_mSim_const {m : ℕ} {Q : Type} (eQ : Q ↪ List Bool) (rep : List Bool) :
    IsOraclePPTOn (Operation := Unit) (encProd (encMJointCtx m) eQ)
      (encProd encBits (encMJointParts m)) (fun x => pure (rep, x.1.parts)) :=
  ((ComputableInPolyTime.const rep).prod (cpt_mCtx_fst eQ).2.2.2.1).isOraclePPTOn

private theorem oppt_mSim_step {m t : ℕ} (S : WordSignatureScheme) {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    IsOraclePPTOn (Operation := Unit) (encProd (encMJointCtx m) (multiDSNetPort (m + 1)).query)
      (encProd encBits (encMJointParts m))
      (fun x => mSimRawProg S t cap msgCap (x.1, .inr (.inl x.2))) := by
  let n := m + 1
  let eIn := encProd (encMJointCtx m) (multiDSNetPort n).query
  have hq := ComputableInPolyTime.snd (encMJointCtx m) (multiDSNetPort n).query
  have hk := hq.fst'
  have hi : ComputableInPolyTime (fun x : MJointCtx m × MultiDSNetQ n =>
      DSNetQ.equivFin n x.2.2) eIn (encFinEnum (Fin n)) := hq.snd'.of_enc_eq fun _ => rfl
  obtain ⟨hp, hcor, hκ, _, _, _, hrawD⟩ := cpt_mCtx_fst (m := m) (multiDSNetPort n).query
  have hg := (ComputableInPolyTime.binary_lt' (computable_multiBCSid_sid hk)
    (hcap.comp hκ)).bool_and' ((ComputableInPolyTime.of_finite
      (encIn := encProd (encFinEnum (Fin n)) (encFinite (Finset (Fin n)))) (encOut := encBool)
      fun p => decide (p.1 ∉ p.2)).comp (hi.prod hcor))
  have hrun := IsOraclePPTOn.finite_cases (computable_multiBCSid_sender hk) fun sd =>
    let hst := (dsWordStateDecoder n t sd).computableInPolyTime.comp
      (cpt_lookupDSWord (t := t) sd hrawD hk hcor)
    let harg : ComputableInPolyTime (fun x : MJointCtx m × MultiDSNetQ n =>
        (⟨x.1.param, x.2.1, DSNetQ.equivFin n x.2.2,
          (dsWordStateDecoder n t sd).decode ((x.1.parts.rawD.lookup x.2.1).getD
            (encDSWordState n t sd (multiDSInitSession x.1.param.corrupted)))⟩ : MStepArg m))
        eIn (encMStepArg m t sd) := (hp.prod (hk.prod (hi.prod hst))).of_enc_eq fun _ => rfl
    ((oppt_mStep_single (t := t) sd hmsgCap).preprocess harg).map
      ComputableInPolyTime.id'.encoding_comp
  let post (x : MJointCtx m × MultiDSNetQ n) (w : List Bool) :=
    ((multiDSSigRoutedNetPort n).reply (.inr (.inl .ack)),
      { x.1.parts with rawD := upsertAssoc x.2.1 w x.1.parts.rawD })
  have hpost : ComputableInPolyTime (fun z => post z.1 z.2)
      (encProd eIn encBits) (encProd encBits (encMJointParts m)) :=
    have _ := ComputableInPolyTime.upsertAssoc_with (hk.comp (.fst eIn encBits))
      (.snd eIn encBits) (hrawD.comp (.fst eIn encBits))
    by realize_ppt [post]
  exact (IsOraclePPTOn.cond hg (hrun.map_with (f := post) hpost)
    (oppt_mSim_const _ ((multiDSSigRoutedNetPort n).reply (.inr (.inl .ack))))).of_eq fun _ => by
    dsimp only [Function.comp_apply, mSimRawProg, post]
    split_ifs <;> first | exact Functor.map_map _ _ _ | rfl

private theorem oppt_mSim_sub {m t : ℕ} (S : WordSignatureScheme) {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encMJointCtx m) (multiSyncSigFullNetPort (m + 1)).query)
      (encProd encBits (encMJointParts m))
      (fun x => mSimRawProg S t cap msgCap (x.1, .inr (.inr (.inr x.2)))) := by
  let n := m + 1
  let eIn := encProd (encMJointCtx m) (multiSyncSigFullNetPort n).query
  have hnq := ComputableInPolyTime.snd (encMJointCtx m) (multiSyncSigFullNetPort n).query
  have hkp := (computable_multiSyncSigFullNetQEquiv n).comp hnq
  obtain ⟨hp, hcor, hκ, hparts, hkeys, htblA, hrawD⟩ :=
    cpt_mCtx_fst (m := m) (multiSyncSigFullNetPort n).query
  have hg := (computable_multiSyncSigNetQFits n).comp ((hcor.prod (hcap.comp hκ)).prod hnq)
  have hnet0 := cpt_lookupNet htblA hkp.fst' hcor
  have hrun := IsOraclePPTOn.finite_cases (computable_multiBCSid_sender hkp.fst') fun sd =>
    let hwD := cpt_lookupDSWord (t := t) sd hrawD hkp.fst' hcor
    let harg : ComputableInPolyTime (fun x : MJointCtx m × MultiSyncSigFullNetQ n =>
        (⟨x.1.param, x.1.parts.keys, (multiSyncSigFullNetQEquiv n x.2).1,
          (x.1.parts.tblA.lookup (multiSyncSigFullNetQEquiv n x.2).1).getD
            { corrupt := x.1.param.corrupted },
          (x.1.parts.rawD.lookup (multiSyncSigFullNetQEquiv n x.2).1).getD
            (encDSWordState n t sd (multiDSInitSession x.1.param.corrupted)),
          (multiSyncSigFullNetQEquiv n x.2).2⟩ : MSubArg m)) eIn (encMSubArg m) :=
      (hp.prod (hkeys.prod (hkp.fst'.prod (hnet0.prod (hwD.prod hkp.snd'))))).of_enc_eq fun _ => rfl
    (oppt_mSub_single (t := t) S sd hmsgCap).preprocess harg
  have hwrap := (ComputableInPolyTime.sumInr (multiBCPartyPort n).reply
    (multiDSSigFullNetPort n).reply).comp
    (ComputableInPolyTime.sumInr (multiDSNetPort n).reply (multiSyncSigRealNetPort n).reply)
  have hpf := ComputableInPolyTime.fst eIn (encMSubOut m)
  have hps := ComputableInPolyTime.snd eIn (encMSubOut m)
  have hupA := ComputableInPolyTime.upsertAssoc_with (hkp.fst'.comp hpf)
    ((by realize_ppt : ComputableInPolyTime MSubOut.net (encMSubOut m) (encSyncNetState m)).comp
      hps) (htblA.comp hpf)
  have hupD := ComputableInPolyTime.ite
    ((by realize_ppt : ComputableInPolyTime MSubOut.touched (encMSubOut m) encBool).comp hps)
    (ComputableInPolyTime.upsertAssoc_with (hkp.fst'.comp hpf)
      ((by realize_ppt : ComputableInPolyTime MSubOut.wD (encMSubOut m) encBits).comp hps)
      (hrawD.comp hpf)) (hrawD.comp hpf)
  have hrep := (hwrap.comp ((by realize_ppt : ComputableInPolyTime MSubOut.rep (encMSubOut m)
    (syncSigRealNetPort n).reply).comp hps)).encoding_comp
  have hpost : ComputableInPolyTime (fun z : (MJointCtx m × MultiSyncSigFullNetQ n) × MSubOut m =>
      ((multiDSSigRoutedNetPort n).reply (.inr (.inr z.2.rep)),
        (⟨z.1.1.parts.keys, upsertAssoc (multiSyncSigFullNetQEquiv n z.1.2).1 z.2.net
            z.1.1.parts.tblA,
          if z.2.touched then upsertAssoc (multiSyncSigFullNetQEquiv n z.1.2).1 z.2.wD
            z.1.1.parts.rawD else z.1.1.parts.rawD⟩ : MJointParts m)))
      (encProd eIn (encMSubOut m)) (encProd encBits (encMJointParts m)) :=
    hrep.prod (((hkeys.comp hpf).prod (hupA.prod hupD)).of_enc_eq fun _ => rfl)
  have hrej := (hwrap.comp ((ComputableInPolyTime.sumInr (multiSyncSigPartyPort n).reply
    (multiSyncSigFullNetPort n).reply).comp
      ((computable_multiSyncSigNetReject n).comp hnq))).encoding_comp
  exact IsOraclePPTOn.cond hg (hrun.map_with hpost) (hrej.prod hparts).isOraclePPTOn

/-- Uniform strict oracle-PPT certificate for `mSimRawProg`. -/
theorem oppt_mSim_raw {m t : ℕ} (S : WordSignatureScheme) {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encMJointCtx m) (multiDSSigRoutedNetPort (m + 1)).query)
      (encProd encBits (encMJointParts m)) (mSimRawProg S t cap msgCap) :=
  IsOraclePPTOn.of_sum_snd (oppt_mSim_const _ ((multiDSSigRoutedNetPort (m + 1)).reply (.inl none)))
    (IsOraclePPTOn.of_sum_snd (oppt_mSim_step S hcap hmsgCap)
      (IsOraclePPTOn.of_sum_snd
        (oppt_mSim_const _ ((multiDSSigRoutedNetPort (m + 1)).reply (.inr (.inr (.inl none)))))
        (oppt_mSim_sub S hcap hmsgCap)))

/-- Under every stateful oracle `o`, `mSimRawProg` on `mPartsOf t s` produces the exact same output
distribution as the lowered `multiDSWordSimOfEUFCMA` handler projected through `reply` and
`mPartsOf`. -/
theorem runWith_mSimRawProg_eq {m t : ℕ} {σ : Type} (S : WordSignatureScheme)
    (cap msgCap : ℕ → ℕ) (p : PPTParam (m + 1)) (s : MSimState S (m + 1) p.secParam)
    (q : RoutedNetQ (m + 1) (MultiBCInput (m + 1)) (MultiDSSigFullNetQ (m + 1)))
    (o : Unit × List Bool → σ → PMF (List Bool × σ)) (sO : σ) :
    ProbOracleComp.runWith o (mSimRawProg S t cap msgCap (⟨p, mPartsOf t s⟩, q)) sO =
      ProbOracleComp.runWith o
        ((fun res : RoutedNetR (BroadcastOutput (List Bool)) (DSSigFullNetR (m + 1)) ×
            MSimState S (m + 1) p.secParam =>
            ((multiDSSigRoutedNetPort (m + 1)).reply res.1, mPartsOf t res.2)) <$>
          ProbOracleComp.lowerWith (mIdealIface (m + 1)) p.replyBound
            (((multiDSWordSimOfEUFCMA S (m + 1) t cap msgCap p.secParam p.corrupted).handle
              q).run s)) sO := by
  let n := m + 1
  rcases q with pq | (⟨k, ⟨i⟩⟩ | (pq | nq))
  · rw [(mHandle_outer_eq S t p.secParam cap msgCap p.corrupted s).1 pq]
    rfl
  · rw [(mHandle_outer_eq S t p.secParam cap msgCap p.corrupted s).2.1 (k, .stepParty i)]
    dsimp only [mSimRawProg, multiDSWordSim, StateT.run, DSNetQ.equivFin, Equiv.coe_fn_mk]
    by_cases hg : k.sid < cap p.secParam ∧ i ∉ p.corrupted
    · rw [ite_eq_left (by simp [hg.1, hg.2]), ite_eq_left (by simp [multiDSNetQFits, hg.1, hg.2]),
        mPartsOf_lookupD_eq]
      simp only [ProbOracleComp.lowerWith_map, Functor.map_map]
      refine ((congrArg (ProbOracleComp.runWith o · sO) (Functor.map_map _ _ _)).trans
        (ProbOracleComp.runWith_map o _ _ sO)).trans (Eq.trans ?_
        ((congrArg (ProbOracleComp.runWith o · sO) (Functor.map_map _ _ _)).trans
          (ProbOracleComp.runWith_map o _ _ sO)).symm)
      refine PMF.map_congr_on_support _ _ _ fun ⟨y, sO'⟩ hy => ?_
      have hack := (mStepParty_support_le t (msgCap p.secParam) p k i _
        (ProbOracleComp.mem_support_of_mem o hy)).1
      exact congrArg (·, sO') (Prod.ext
        (congrArg (fun r => (multiDSSigRoutedNetPort n).reply (outerReply r)) hack.symm)
        (congrArg (MJointParts.mk s.1.keys.keys s.1.sessions) (mPartsOf_upsertD_eq t s k y.2)))
    · refine (congrArg (fun pr => ProbOracleComp.runWith o pr sO) (ite_eq_right fun h =>
        hg ⟨of_decide_eq_true (Bool.and_elim_left h),
          of_decide_eq_true (Bool.and_elim_right h)⟩)).trans ?_
      rw [ite_eq_right (by simpa [multiDSNetQFits] using hg)]
      rfl
  · rw [(mHandle_outer_eq S t p.secParam cap msgCap p.corrupted s).2.2 pq]
    rfl
  · rw [mHandle_sub_inr_eq]
    dsimp only [mSimRawProg]
    by_cases hg : multiSyncSigNetQFits p.corrupted (cap p.secParam) nq = true
    · rw [ite_eq_left hg, ite_eq_left hg]
      set kp := multiSyncSigFullNetQEquiv n nq
      set N := mDSSubMachine n kp.1.sender t msgCap p.secParam p.corrupted
      set sD := multiDSSimGetSession p.corrupted s.2 kp.1
      have htag := (Machine.runFrom_map N _ _ _).symm.trans
        ((congrArg (fun pr => N.runFrom pr (false, (sD.hybrid, sD.syncSig)))
          (untag_simHandle_keyTagged S kp.1 (t + 1) p.secParam p.corrupted kp.2
            s.1.keys.keys (s.1.getSession p.corrupted kp.1))).trans (Machine.runFrom_map N _ _ _))
      have hlow := (ProbOracleComp.lowerWith_map (mIdealIface n) p.replyBound _ _).symm.trans
        ((congrArg (ProbOracleComp.lowerWith (mIdealIface n) p.replyBound) htag).trans
          (ProbOracleComp.lowerWith_map (mIdealIface n) p.replyBound _ _))
      let g (z : (SyncSigRealR n × SyncNetState n (SyncSignedChain n)) ×
          (Bool × DSWordState n)) : List Bool × MJointParts m :=
        ((multiDSSigRoutedNetPort n).reply (.inr (.inr z.1.1)),
          ⟨s.1.keys.keys, upsertAssoc kp.1 z.1.2 s.1.sessions,
            if z.2.1 then upsertAssoc kp.1 (encDSWordState n t kp.1.sender z.2.2)
              (mPartsOf t s).rawD else (mPartsOf t s).rawD⟩)
      refine congrArg (fun pr => ProbOracleComp.runWith o pr sO) ?_
      dsimp only [mSubSingleProg]
      rw [mPartsOf_lookupD_eq]
      refine (Functor.map_map _ _ _).trans (((Functor.map_map _ g _).symm.trans
        ((congrArg (g <$> ·) hlow).trans (Functor.map_map _ g _))).trans ?_)
      refine (congrArg (· <$> _) (funext fun ⟨⟨_, _⟩, ⟨fl, st'⟩⟩ => ?_)).trans
        ((congrArg (_ <$> ·) (ProbOracleComp.lowerWith_map _ _ _ _)).trans
          (Functor.map_map _ _ _)).symm
      cases fl <;> first | rfl | exact Prod.ext rfl (congrArg (MJointParts.mk s.1.keys.keys _)
        (mPartsOf_upsertD_eq t s kp.1 ⟨st'.1, st'.2⟩))
    · rw [ite_eq_right hg, ite_eq_right hg]
      rfl

end

end Cslib.Crypto.Protocols.UC.DolevStrong.MultiWordOfEUFCMA.Internal

end
