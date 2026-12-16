/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.DrawnTransfer
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.Simulators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Environment-independent factorizations for plain-model Yao security

This module isolates the environment-independent two-stage preparation and glue programs used to
transfer finite control bounds from a corrupted-evaluator environment of `Yao.kdfDDHProbFamily` to
the `prv.sim`, KDF, and DDH reductions of
`CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/DrawnTransfer.lean`, together with their strict
PPT certificates and distributional factorization lemmas.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Yao.encPlainYaoGarbleInput`
* `Cslib.Crypto.Protocols.MPC.Yao.encPlainYaoGuessTuple`
* `Cslib.Crypto.Protocols.MPC.Yao.kdfDDHProbEnvToPrvSimGuessPrep`
* `Cslib.Crypto.Protocols.MPC.Yao.kdfDDHDrawnTransferKDFGlue`
* `Cslib.Crypto.Protocols.MPC.Yao.kdfDDHDrawnTransferDDHGlue`

## Main results

* `Cslib.Crypto.Protocols.MPC.Yao.isPPTOn_kdfDDHProbEnvToPrvSimGuessPrep`
* `Cslib.Crypto.Protocols.MPC.Yao.eval_kdfDDHProbEnvToPrvSim_guess_factor`
* `Cslib.Crypto.Protocols.MPC.Yao.isPPTOn_kdfDDHDrawnTransferKDFGlue`
* `Cslib.Crypto.Protocols.MPC.Yao.eval_roundEnvToKDFDistinguisher_padHidingEnv_factor`
* `Cslib.Crypto.Protocols.MPC.Yao.isPPTOn_kdfDDHDrawnTransferDDHGlue`
* `Cslib.Crypto.Protocols.MPC.Yao.eval_roundEnvToDDHDistinguisher_padTransferEnv_factor`
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Yao

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto Cslib.Crypto.Garbling
open _root_.Cslib.Crypto.Protocols.MPC.Composition
open DrawnTransfer.Internal Turing.MultiTapeTM

variable {Fn : Type} {Gs : Scheme Fn}

/-! ### Common encodings -/

/-- Encoding of `(k, f, coins)` triples passed to `Scheme.gb`. -/
abbrev encPlainYaoGarbleInput {Fn : Type} (encFn : Fn ↪ List Bool) :
    (ℕ × Fn × List Bool) ↪ List Bool :=
  encProd encUnary (encProd encFn encBits)

/-- Encoding of normalized 5-tuples passed from Yao transfer glues to the environment. -/
abbrev encPlainYaoGuessTuple (F : PrimeOrderGroupFamily) :
    (ℕ × F.Desc × List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encUnary (encProd F.encDesc (encProd encBits (encProd encBits encBits)))

/-! ### `prv.sim` guessing-stage factorization -/

/-- Environment-independent second-stage preparation for `Yao.kdfDDHProbEnvToPrvSim`. -/
noncomputable def kdfDDHProbEnvToPrvSimGuessPrep (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (p : ℕ × KDFDDHProbPrvSimState F × Option PrvView) :
    ProbComp (ℕ × F.Desc × List Bool × List Bool × List Bool) :=
  let (n, st, optV) := p
  let V := optV.getD ⟨[], [], []⟩
  let x₁ := BitString.ofList (c n).evaluatorLen st.evaluatorInput
  do
    let suff ← (evaluatorTransferItems (Gs.inLen (c n).fn) (c n).garblerLen
      (List.ofFn x₁) V).mapM (evaluatorTransferWords F H msgLen n st.desc)
    return (n, st.desc, st.envState, encPi encBits (fun _ : ({1} : Finset (Fin 2)) =>
      encPlainViewWords (evaluatorPlainViewWords (Gs.inLen (c n).fn) (c n).garblerLen
        (List.ofFn x₁) V suff)), encPi encBits fun _ : Fin 2 => st.output)

section PPT

/-- Uniform strict-PPT certificate for `kdfDDHProbEnvToPrvSimGuessPrep`. -/
theorem isPPTOn_kdfDDHProbEnvToPrvSimGuessPrep {encFn : Fn ↪ List Bool}
    {F : PrimeOrderGroupFamily} {H : F.Desc × List Bool → List Bool} {msgLen : ℕ → ℕ}
    {c : ℕ → Params Gs} (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd (encKDFDDHProbPrvSimState F) (encSilentOption encPrvView)))
      (encPlainYaoGuessTuple F)
      (kdfDDHProbEnvToPrvSimGuessPrep F H msgLen c) := by
  let eIn := encProd encUnary (encProd (encKDFDDHProbPrvSimState F) (encSilentOption encPrvView))
  let p₀ := ComputableInPolyTime.fst encUnary
    (encProd (encKDFDDHProbPrvSimState F) (encSilentOption encPrvView))
  let pSt := (ComputableInPolyTime.fst (encKDFDDHProbPrvSimState F)
    (encSilentOption encPrvView)).comp (ComputableInPolyTime.snd encUnary _)
  have hV : ComputableInPolyTime (fun p : ℕ × KDFDDHProbPrvSimState F × Option PrvView =>
      p.2.2.getD ⟨[], [], []⟩) eIn encPrvView := by
    have := @encPrvView_mk_polyTime
    polytime
  let hk := (encParams_evaluatorLen_polyTime hc hinLen).comp p₀
  let hx₁ := ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsAppend
    (encKDFDDHProbPrvSimState_evaluatorInput_polyTime F pSt)
    ((ComputableInPolyTime.bitsReplicate false).comp hk)) hk
  let hitems := evaluatorTransferItems_polyTime (hinLen.comp (encParams_fn_polyTime (hc.comp p₀)))
    (encParams_garblerLen_polyTime (hc.comp p₀)) hx₁ hV
  let hstep := (isPPTOn_evaluatorTransferWords F hH hmsgLen).preprocess
    (((p₀.comp (.fst eIn (encProd encBool encBits))).prod
      (encKDFDDHProbPrvSimState_desc_polyTime F (pSt.comp (.fst _ _)))).prod (.snd _ _))
  let pFst := ComputableInPolyTime.fst eIn (encList encTransferWords)
  let pSt' := pSt.comp pFst
  let hword := evaluatorSimWord_polyTime (hinLen.comp (encParams_fn_polyTime
    (hc.comp (p₀.comp pFst)))) (encParams_garblerLen_polyTime (hc.comp (p₀.comp pFst)))
    (hx₁.comp pFst) (hV.comp pFst) (.snd _ _)
  let hret := (p₀.comp pFst).prod ((encKDFDDHProbPrvSimState_desc_polyTime F pSt').prod
    ((encKDFDDHProbPrvSimState_envState_polyTime F pSt').prod (hword.prod
      ((ComputableInPolyTime.pi fun _ : Fin 2 =>
        encKDFDDHProbPrvSimState_output_polyTime F pSt').encoding_comp))))
  exact ((hstep.mapMWith (program := fun p => evaluatorTransferWords F H msgLen p.1 p.2.1.desc)
    hitems).bind_pair hret.isPPTOn).congr fun ⟨n, st, optV⟩ => by
    simp only [kdfDDHProbEnvToPrvSimGuessPrep, pmf_norm]
    rw [BitString.ofFn_ofList_eq_take]

end PPT

/-- Distributional factorization of `(kdfDDHProbEnvToPrvSim ...).guess` through
`kdfDDHProbEnvToPrvSimGuessPrep` whenever `Z.guess` agrees with `W`. -/
theorem eval_kdfDDHProbEnvToPrvSim_guess_factor (F : PrimeOrderGroupFamily)
    (setup : ℕ → ProbComp F.Desc) (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (c : ℕ → Params Gs) (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool)) (MaskedOTCoins (F.Carrier d))
      (OTOut (List Bool)) J) (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (Z : Environment (kdfDDHProbFamily Gs F H c) {1})
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool)
    (hWeq : ∀ x : GuessInput (kdfDDHProbFamily Gs F H c) {1},
      Z.guess x.secParam x.desc x.state (x.views, x.outputs) = W (x.secParam, x.desc, x.state,
        (kdfDDHProbEncoding Gs F H c).view.encCoalition x.secParam x.desc {1} x.views,
        (kdfDDHProbEncoding Gs F H c).output.encAll x.secParam x.desc x.outputs))
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n)))
    (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (n : ℕ) (st : KDFDDHProbPrvSimState F) (optV : Option PrvView) :
    ProbComp.eval ((kdfDDHProbEnvToPrvSim F setup H c Sm S₂ Z n).guess st optV) =
      ProbComp.eval (kdfDDHProbEnvToPrvSimGuessPrep F H msgLen c (n, (st, optV)) >>= W) := by
  let V := optV.getD ⟨[], [], []⟩
  let x₁ := BitString.ofList (c n).evaluatorLen st.evaluatorInput
  have hexp := eval_expandSimSteps_kdfDDHProb_singleton F H c Sm S₂ n st.desc 1
    (fun j => Fin.cases (motive := fun i => Input (c n) i) (fun _ => false) (fun _ => x₁) j.val)
    (singletonView (viewOfPrvView (c n) x₁ V)) (fun t => evaluatorTransferWords F H msgLen n st.desc
      (x₁ t, (BitString.listRows (Gs.inLen (c n).fn)
        (V.input.length / Gs.inLen (c n).fn) V.input).getD ((c n).garblerLen + t) []))
    (fun _ => eval_transferWords_maskedOT_evaluator F H msgLen n st.desc (Sm n st.desc)
      (S₂ n st.desc) (hSm n st.desc) (hS₂ n st.desc)
      ((subCoalition_refl _).trans (subCoalition_refl {1})) _ _)
  rw [mapM_finRange_evaluatorTransferItems (c n) x₁ V
    (evaluatorTransferWords F H msgLen n st.desc)] at hexp
  have hbind := congrArg (PMF.bind · fun vw => ProbComp.eval (W (n, st.desc, st.envState, vw,
    encPi encBits fun _ : Fin 2 => st.output))) hexp.symm
  rw [show (inputEncoding Gs).rep n (c n) 1 (Fin.cases (motive := fun i => Input (c n) i)
    (fun _ => false) (fun _ => x₁) 1) = List.ofFn x₁ from rfl] at hbind
  simp only [kdfDDHProbEnvToPrvSim, kdfDDHProbEnvToPrvSimGuessPrep, composeDistinguisher, pmf_norm,
    show (1 : Fin 2) ≠ 0 by decide, dite_false, dite_true, List.singleton_append, List.append_nil,
    evaluatorPlainViewWords] at hbind ⊢
  refine (congrArg (PMF.bind _) (funext fun _ => congrArg ProbComp.eval ?_)).trans hbind.symm
  rw [hWeq ⟨n, st.desc, st.envState, _, fun _ => st.output⟩]
  rfl

/-! ### KDF and DDH distinguisher middle glues -/

section Glue

private def ddhOTIn1 {α : Type} (σ : Bool) : (s : ({1} : Finset (Fin 2))) → OTIn α s
  | ⟨1, _⟩ => σ

private def ddhOTOut1 {α : Type} (u : α) : (s : ({1} : Finset (Fin 2))) → OTOut α s
  | ⟨1, _⟩ => u

private theorem ddhOTIn1_encCoalition (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (σ : Bool) :
    F.ddhOTEncoding.input.encCoalition n d {1} (ddhOTIn1 σ) =
      encPi (Index := ({1} : Finset (Fin 2))) encBits (fun _ => encBool σ) := by
  refine (F.ddhOTEncoding.input.encCoalition_singleton n d 1 (ddhOTIn1 σ)).trans
    (congrArg (encPi (Index := ({1} : Finset (Fin 2))) encBits) (funext fun ⟨_, hs⟩ => ?_))
  obtain rfl := Finset.mem_singleton.mp hs
  rfl

private theorem ddhOTOut1_encCoalition (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (u : F.Carrier d) :
    F.ddhOTEncoding.output.encCoalition n d {1} (ddhOTOut1 u) =
      encPi (Index := ({1} : Finset (Fin 2))) encBits (fun _ => F.encode d u) := by
  refine (F.ddhOTEncoding.output.encCoalition_singleton n d 1 (ddhOTOut1 u)).trans
    (congrArg (encPi (Index := ({1} : Finset (Fin 2))) encBits) (funext fun ⟨_, hs⟩ => ?_))
  obtain rfl := Finset.mem_singleton.mp hs
  rfl

private noncomputable def ddhChallengeSample (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ProbComp ((List Bool × List Bool) × List Bool × List Bool × List Bool) := do
  let pw ← (fun r => (F.encode d r.1, F.encode d r.2)) <$> F.kdfPadsProb n d
  let bBits ← F.sampleExpBits n d
  let rBits ← F.sampleExpBits n d
  let sBits ← F.sampleExpBits n d
  return (pw, bBits, rBits, sBits)

private theorem isPPTOn_ddhChallengeSample {F : PrimeOrderGroupFamily} : IsPPTOn
    (encProd encUnary F.encDesc) (encProd (encProd encBits encBits)
      (encProd encBits (encProd encBits encBits))) (fun p => ddhChallengeSample F p.1 p.2) := by
  have := @F.isPPTOn_kdfPadsProb
  have := @F.isPPTOn_sampleExpBits
  realize_ppt [ddhChallengeSample]

/-- Environment-independent KDF-reduction middle glue for `kdfDDHDrawnTransferEnv`. -/
noncomputable def kdfDDHDrawnTransferKDFGlue (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs) (L : ℕ → ℕ)
    (p : F.KDFInput × ((Fin 2 → List Bool) × List Bool)) :
    ProbComp (ℕ × F.Desc × List Bool × List Bool × List Bool) :=
  let (k, in0, inState) := p
  let n := k.secParam
  let d := k.groupParameters
  do
    let step ← drawnTransferChallengeStep Gs F H c L n d in0 inState
    match step with
    | .inl fin => return fin
    | .inr ch =>
      let σ := ch.choiceBit
      let mChosen := if σ then ch.message₁ else ch.message₀
      let padMsg := F.kdfMask H d k.leftPublic mChosen
      let unchosen := BitString.listXor k.key.length [k.key, if σ then ch.message₀ else ch.message₁]
      let masked₀ := if σ then unchosen else padMsg
      let masked₁ := if σ then padMsg else unchosen
      let sub ← F.ddhOTReceiverSimProb n d (ddhOTIn1 σ) (ddhOTOut1 k.leftPublic)
      let pv : DDHOTReceiverViewWords := F.ddhOTEncoding.view.rep n d 1
        (sub ⟨1, Finset.mem_singleton_self 1⟩)
      finishPausedDrawnTransfer Gs F H msgLen n d ch.state ⟨pv, masked₀, masked₁⟩ mChosen

/-- Uniform strict-PPT certificate for `kdfDDHDrawnTransferKDFGlue`. -/
theorem isPPTOn_kdfDDHDrawnTransferKDFGlue {encFn : Fn ↪ List Bool} {F : PrimeOrderGroupFamily}
    {H : F.Desc × List Bool → List Bool} {msgLen : ℕ → ℕ} {c : ℕ → Params Gs} {L : ℕ → ℕ}
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun (k, f) => Gs.coins k f) (encProd encUnary encFn) encUnary)
    (hgb : ComputableInPolyTime (fun (k, f, coins) => Gs.gb k f coins)
      (encPlainYaoGarbleInput encFn) Scheme.encGarbled)
    (hevalGarbled : ComputableInPolyTime (fun (F, X) => Gs.evalGarbled F X)
      (encProd encBits encBits) encBits)
    (hdecode : ComputableInPolyTime (fun (d, Y) => Gs.decode d Y)
      (encProd encBits encBits) (encSilentOption encBits))
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary) :
    IsPPTOn (encProd F.encKDFInput (encProd (encPi (Index := Fin 2) encBits) encBits))
      (encPlainYaoGuessTuple F)
      (kdfDDHDrawnTransferKDFGlue F H msgLen c L) := by
  let encMidIn := encProd (encPi (Index := Fin 2) encBits) encBits
  let encIn := encProd F.encKDFInput encMidIn
  let hkIn₀ := ComputableInPolyTime.fst F.encKDFInput encMidIn
  let hstep := (isPPTOn_drawnTransferChallengeStep hc hinLen hcoins hgb hevalGarbled hdecode hH
    hL).preprocess (((F.encKDFInput_secParam_polyTime hkIn₀).prod
      (F.encKDFInput_groupParameters_polyTime hkIn₀)).prod (.snd _ _))
  let encMid := encProd encIn encMaskedOTChallengeChoice
  let hkIn := hkIn₀.comp (.fst encIn encMaskedOTChallengeChoice)
  let hk := F.encKDFInput_secParam_polyTime hkIn
  let hd := F.encKDFInput_groupParameters_polyTime hkIn
  let hch := ComputableInPolyTime.snd encIn encMaskedOTChallengeChoice
  let hσ := encMaskedOTChallengeChoice_choiceBit_polyTime hch
  let hm₀ := encMaskedOTChallengeChoice_message₀_polyTime hch
  let hm₁ := encMaskedOTChallengeChoice_message₁_polyTime hch
  let hleft := F.encKDFInput_leftPublic_polyTime hkIn
  let hpadMsg := ((by realize_ppt : ComputableInPolyTime (fun p :
      (F.Desc × List Bool) × List Bool => BitString.listXor (H p.1).length [H p.1, p.2])
      (encProd (encProd F.encDesc encBits) encBits) encBits).comp
    ((hd.prod hleft).prod (hσ.ite' hm₁ hm₀))).of_enc_eq fun _ => rfl
  let hunch := (by realize_ppt : ComputableInPolyTime (fun p : List Bool × List Bool =>
      BitString.listXor p.1.length [p.1, p.2]) (encProd encBits encBits) encBits).comp
    ((F.encKDFInput_key_polyTime hkIn).prod (hσ.ite' hm₀ hm₁))
  let encView₁ := encDPi fun i : ({1} : Finset (Fin 2)) => F.ddhOTEncoding.view.enc i
  let hsim := F.isPPT_ddhOTReceiverSimProb.preprocess <| encSimInput_mk_polyTime F.ddhOTEncoding
    hk hd ((ComputableInPolyTime.pi fun _ : ({1} : Finset (Fin 2)) =>
      hσ.encoding_comp).encoding_comp.of_enc_eq
      fun _ => congrArg encBits (ddhOTIn1_encCoalition F _ _ _))
    ((ComputableInPolyTime.pi fun _ : ({1} : Finset (Fin 2)) => hleft).encoding_comp.of_enc_eq
      fun _ => congrArg encBits (ddhOTOut1_encCoalition F _ _ _))
  let qMid := ComputableInPolyTime.fst encMid encView₁
  let hpv : ComputableInPolyTime (fun a : _ × ((i : ({1} : Finset (Fin 2))) → DDHOTViewWords i) =>
      (a.2 ⟨1, Finset.mem_singleton_self 1⟩ : DDHOTReceiverViewWords))
      (encProd encMid encView₁) encDDHOTReceiverViewWords :=
    ((ComputableInPolyTime.pi_apply (Index := ({1} : Finset (Fin 2))) encBits
      ⟨1, Finset.mem_singleton_self 1⟩).comp ((ComputableInPolyTime.of_eq (f := fun v
        (i : ({1} : Finset (Fin 2))) => (F.ddhOTEncoding.view.enc i) (v i)) fun _ => rfl).comp
      (.snd _ _))).of_enc_eq fun _ => rfl
  have hpaused : IsPPTOn encMid (encPlainYaoGuessTuple F) (fun ⟨⟨k, _⟩, ch⟩ => do
      let σ := ch.choiceBit
      let mChosen := if σ then ch.message₁ else ch.message₀
      let padMsg := F.kdfMask H k.groupParameters k.leftPublic mChosen
      let unchosen := BitString.listXor k.key.length [k.key, if σ then ch.message₀ else ch.message₁]
      let sub ← F.ddhOTReceiverSimProb k.secParam k.groupParameters
        (ddhOTIn1 σ) (ddhOTOut1 k.leftPublic)
      finishPausedDrawnTransfer Gs F H msgLen k.secParam k.groupParameters ch.state
        ⟨F.ddhOTEncoding.view.rep k.secParam k.groupParameters 1
            (sub ⟨1, Finset.mem_singleton_self 1⟩),
          if σ then unchosen else padMsg, if σ then padMsg else unchosen⟩ mChosen) :=
    (hsim.bind_pair (isPPTOn_finishPausedDrawnTransfer hevalGarbled hdecode hH hmsgLen
      (hk.comp qMid) (hd.comp qMid) ((encMaskedOTChallengeChoice_state_polyTime hch).comp qMid)
      (encMaskedOTDDHProbReceiverViewWords_mk_polyTime hpv
        ((hσ.comp qMid).ite' (hunch.comp qMid) (hpadMsg.comp qMid))
        ((hσ.comp qMid).ite' (hpadMsg.comp qMid) (hunch.comp qMid)))
      ((hσ.ite' hm₁ hm₀).comp qMid))).congr fun ⟨⟨_, _⟩, _⟩ => by
        simp only [ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map]
        rfl
  exact (hstep.bind_pair (IsPPTOn.sumElimSnd
    (ComputableInPolyTime.snd encIn (encPlainYaoGuessTuple F)).isPPTOn hpaused)).congr fun p => by
    simp only [kdfDDHDrawnTransferKDFGlue, pmf_norm]
    exact congrArg (PMF.bind _) (funext fun step => by cases step <;> rfl)

/-- Environment-independent DDH-reduction middle glue for `kdfDDHDrawnTransferEnv`. -/
noncomputable def kdfDDHDrawnTransferDDHGlue (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs) (L : ℕ → ℕ)
    (p : F.DDHInput × ((Fin 2 → List Bool) × List Bool)) :
    ProbComp (ℕ × F.Desc × List Bool × List Bool × List Bool) :=
  let (x, in0, inState) := p
  let n := x.secParam
  let d := x.groupParameters
  do
    let step ← drawnTransferChallengeStep Gs F H c L n d in0 inState
    match step with
    | .inl fin => return fin
    | .inr ch =>
      let σ := ch.choiceBit
      let (pw, bBits, rBits, sBits) ← ddhChallengeSample F n d
      let pv := F.ddhOTReceiverViewWordsOf x pw.1 pw.2 σ bBits rBits sBits
      let masked₀ := BitString.listXor (H (d, pw.1)).length [H (d, pw.1), ch.message₀]
      let masked₁ := BitString.listXor (H (d, pw.2)).length [H (d, pw.2), ch.message₁]
      let pChosen := if σ then pw.2 else pw.1
      let mChosen := if σ then masked₁ else masked₀
      let midOut := BitString.listXor (H (d, pChosen)).length [H (d, pChosen), mChosen]
      finishPausedDrawnTransfer Gs F H msgLen n d ch.state ⟨pv, masked₀, masked₁⟩ midOut

/-- Uniform strict-PPT certificate for `kdfDDHDrawnTransferDDHGlue`. -/
theorem isPPTOn_kdfDDHDrawnTransferDDHGlue {encFn : Fn ↪ List Bool} {F : PrimeOrderGroupFamily}
    {H : F.Desc × List Bool → List Bool} {msgLen : ℕ → ℕ} {c : ℕ → Params Gs} {L : ℕ → ℕ}
    (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hinLen : ComputableInPolyTime Gs.inLen encFn encUnary)
    (hcoins : ComputableInPolyTime (fun (k, f) => Gs.coins k f) (encProd encUnary encFn) encUnary)
    (hgb : ComputableInPolyTime (fun (k, f, coins) => Gs.gb k f coins)
      (encPlainYaoGarbleInput encFn) Scheme.encGarbled)
    (hevalGarbled : ComputableInPolyTime (fun (F, X) => Gs.evalGarbled F X)
      (encProd encBits encBits) encBits)
    (hdecode : ComputableInPolyTime (fun (d, Y) => Gs.decode d Y)
      (encProd encBits encBits) (encSilentOption encBits))
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary) :
    IsPPTOn (encProd F.encDDHInput (encProd (encPi (Index := Fin 2) encBits) encBits))
      (encPlainYaoGuessTuple F)
      (kdfDDHDrawnTransferDDHGlue F H msgLen c L) := by
  let encIn := encProd F.encDDHInput (encProd (encPi (Index := Fin 2) encBits) encBits)
  let hx₀ := ComputableInPolyTime.fst F.encDDHInput (encProd (encPi (Index := Fin 2) encBits)
    encBits)
  let hn₀ := F.encDDHInput_secParam_polyTime hx₀
  let hd₀ := F.encDDHInput_groupParameters_polyTime hx₀
  let hstep := (isPPTOn_drawnTransferChallengeStep hc hinLen hcoins hgb hevalGarbled hdecode hH
    hL).preprocess ((hn₀.prod hd₀).prod (.snd _ _))
  let encMid := encProd encIn encMaskedOTChallengeChoice
  let encSamp := encProd (encProd encBits encBits) (encProd encBits (encProd encBits encBits))
  let hx := (ComputableInPolyTime.fst F.encDDHInput _).comp (.fst encIn
    encMaskedOTChallengeChoice)
  let hn := F.encDDHInput_secParam_polyTime hx
  let hd := F.encDDHInput_groupParameters_polyTime hx
  let hsamp := isPPTOn_ddhChallengeSample.preprocess (hn.prod hd)
  let qMid := ComputableInPolyTime.fst encMid encSamp
  let qCoins := ComputableInPolyTime.snd encMid encSamp
  let hchT := (ComputableInPolyTime.snd encIn encMaskedOTChallengeChoice).comp qMid
  let hσT := encMaskedOTChallengeChoice_choiceBit_polyTime hchT
  let hdT := hd.comp qMid
  have hmask : ComputableInPolyTime (fun p : (F.Desc × List Bool) × List Bool =>
      BitString.listXor (H p.1).length [H p.1, p.2])
      (encProd (encProd F.encDesc encBits) encBits) encBits := by realize_ppt
  let qPw := (ComputableInPolyTime.fst (encProd encBits encBits) _).comp qCoins
  let qExps := (ComputableInPolyTime.snd (encProd encBits encBits) _).comp qCoins
  let hp₀ := (ComputableInPolyTime.fst encBits encBits).comp qPw
  let hp₁ := (ComputableInPolyTime.snd encBits encBits).comp qPw
  let hm₀Mask := (hmask.comp ((hdT.prod hp₀).prod
    (encMaskedOTChallengeChoice_message₀_polyTime hchT))).of_enc_eq fun _ => rfl
  let hm₁Mask := (hmask.comp ((hdT.prod hp₁).prod
    (encMaskedOTChallengeChoice_message₁_polyTime hchT))).of_enc_eq fun _ => rfl
  let hmidOut := (hmask.comp ((hdT.prod (hσT.ite' hp₁ hp₀)).prod
    (hσT.ite' hm₁Mask hm₀Mask))).of_enc_eq fun _ => rfl
  let qRS := (ComputableInPolyTime.snd encBits (encProd encBits encBits)).comp qExps
  let hrvw := encMaskedOTDDHProbReceiverViewWords_mk_polyTime (F.ddhOTReceiverViewWordsOf_polyTime
    (hx.comp qMid) hp₀ hp₁ hσT ((ComputableInPolyTime.fst _ _).comp qExps)
    ((ComputableInPolyTime.fst _ _).comp qRS) ((ComputableInPolyTime.snd _ _).comp qRS))
    hm₀Mask hm₁Mask
  let hpaused := hsamp.bind_pair (isPPTOn_finishPausedDrawnTransfer hevalGarbled hdecode hH hmsgLen
    (hn.comp qMid) hdT (encMaskedOTChallengeChoice_state_polyTime hchT) hrvw hmidOut)
  exact (hstep.bind_pair (IsPPTOn.sumElimSnd
    (ComputableInPolyTime.snd encIn (encPlainYaoGuessTuple F)).isPPTOn hpaused)).congr fun p => by
    simp only [kdfDDHDrawnTransferDDHGlue, pmf_norm]
    exact congrArg (PMF.bind _) (funext fun step => by cases step <;> rfl)

end Glue

/-! ### Factorization identities for `roundEnvToKDFDistinguisher` and
`roundEnvToDDHDistinguisher` -/

section FactorProofs

open Cslib.Probability.PMF

private theorem otOut_cases_one (F : PrimeOrderGroupFamily) (d : F.Desc)
    (z : OTOut (F.Carrier d) 0) (s : ∀ i : Fin 1, OTOut (F.Carrier d) i.succ) :
    Fin.cases (motive := OTOut (F.Carrier d)) z s 1 = s 0 := rfl

private theorem maskedOTFinal_cases_one (G : Type)
    (f₀ : MaskedOTFinal G (List Bool) 0 → OTOut (List Bool) 0)
    (f₁ : ∀ j : Fin 1, MaskedOTFinal G (List Bool) j.succ → OTOut (List Bool) j.succ)
    (v : MaskedOTFinal G (List Bool) 1) :
    @Eq (List Bool) (Fin.cases (motive := fun i => MaskedOTFinal G (List Bool) i →
      OTOut (List Bool) i) f₀ f₁ 1 v) (f₁ 0 v) := rfl

private theorem maskedOTQuery_zero {M G : Type} (p : OTIn M 0 × MaskedOTCoins G 0) :
    maskedOTQuery (M := M) (G := G) 0 p = p.2 := rfl

private theorem ddhOTEncoding_view_rep_one (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (v : PartyView (OTIn (F.Carrier d)) (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
      (ddhOTSchedule (F.Carrier d)) 1) :
    F.ddhOTEncoding.view.rep n d 1 v = F.ddhOTReceiverViewWords d v := rfl

private theorem ch_query_zero (ch : MaskedOTChallengeChoice) :
    ch.query 0 = (ch.message₀, ch.message₁) := rfl

private theorem ch_query_one (ch : MaskedOTChallengeChoice) : ch.query 1 = ch.choiceBit := rfl

private theorem otOutputs_ch_query_one (ch : MaskedOTChallengeChoice) :
    otOutputs ch.query 1 = if ch.choiceBit = true then ch.message₁ else ch.message₀ := rfl

private theorem maskedOTDDHProbReceiverViewWords_pushRestrict
    (F : PrimeOrderGroupFamily) (d : F.Desc) {I : Finset (Fin 2)} (hmem : (1 : Fin 2) ∈ I)
    (inp : OTIn (List Bool) 1) (c₀ : MaskedOTCoins (F.Carrier d) 1)
    (c_sub : (s : subCoalition (Function.Embedding.refl (Fin 2)) I) →
      DDHOTCoinsWith DDHOTSenderBitCoins (List Bool) s.val)
    (r_sub : (s : subCoalition (Function.Embedding.refl (Fin 2)) I) →
      (ddhOTSchedule (F.Carrier d)).Received s.val)
    (r_tail : Schedule.Received [Round.message (0 : Fin 2) (1 : Fin 2) (List Bool × List Bool)] 1) :
    F.maskedOTDDHProbReceiverViewWords encBits d
        ⟨inp, (c₀, pushTupleRestrict (Function.Embedding.refl (Fin 2)) I c_sub ⟨1, hmem⟩, ()),
          Schedule.Received.append
            (pushScheduleReceivedRestrict (Function.Embedding.refl (Fin 2)) I
              (ddhOTSchedule (F.Carrier d)) r_sub ⟨1, hmem⟩) r_tail⟩ =
      ⟨F.ddhOTReceiverViewWords d
          ⟨inp, c_sub ⟨1, mem_subCoalition.mpr hmem⟩, r_sub ⟨1, mem_subCoalition.mpr hmem⟩⟩,
        encBits (r_tail.1 rfl).1, encBits (r_tail.1 rfl).2⟩ := rfl

private theorem eval_bind_ddhOTReceiverSimProb (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {J₁ : Finset (Fin 2)} (hJ : J₁ = {1})
    (S₂ : (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (hS₂ : S₂ {1} = F.ddhOTReceiverSimProb n d)
    {q₁ : (i : J₁) → OTIn (F.Carrier d) i.val} {o₁ : (i : J₁) → OTOut (F.Carrier d) i.val}
    {q₂ : (i : ({1} : Finset (Fin 2))) → OTIn (F.Carrier d) i.val}
    {o₂ : (i : ({1} : Finset (Fin 2))) → OTOut (F.Carrier d) i.val}
    {f₁ : ((i : J₁) → PartyView (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (ddhOTSchedule (F.Carrier d)) i.val) →
      PMF Bool}
    {f₂ : ((i : ({1} : Finset (Fin 2))) → PartyView (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (ddhOTSchedule (F.Carrier d)) i.val) →
      PMF Bool}
    (hq : ∀ s : J₁, q₁ s = q₂ ⟨s.val, hJ ▸ s.property⟩)
    (ho : ∀ s : J₁, o₁ s = o₂ ⟨s.val, hJ ▸ s.property⟩)
    (hf : ∀ v, (v ⟨1, Finset.mem_singleton_self 1⟩).input = q₂ ⟨1, Finset.mem_singleton_self 1⟩ →
      f₁ (fun s => v ⟨s.val, hJ ▸ s.property⟩) = f₂ v) :
    (ProbComp.eval (S₂ J₁ q₁ o₁)).bind f₁ =
      (ProbComp.eval (F.ddhOTReceiverSimProb n d q₂ o₂)).bind f₂ := by
  subst hJ
  rw [hS₂, show q₁ = q₂ from funext hq, show o₁ = o₂ from funext ho]
  simp only [PrimeOrderGroupFamily.ddhOTReceiverSimProb, ddhOTReceiverSimWithCoinsOf, pmf_norm]
  iterate 6 refine congrArg (PMF.bind _) (funext fun _ => ?_)
  exact hf _ rfl

/-- Two-stage factorization of `roundEnvToKDFDistinguisher` through `kdfDDHDrawnTransferKDFGlue`. -/
theorem eval_roundEnvToKDFDistinguisher_padHidingEnv_factor (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool)) (MaskedOTCoins (F.Carrier d))
      (OTOut (List Bool)) J) (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (Z : Environment (kdfDDHProbFamily Gs F H c) {1}) (L : ℕ → ℕ)
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool)
    (hWeq : ∀ x : GuessInput (kdfDDHProbFamily Gs F H c) {1},
      Z.guess x.secParam x.desc x.state (x.views, x.outputs) = W (x.secParam, x.desc, x.state,
        (kdfDDHProbEncoding Gs F H c).view.encCoalition x.secParam x.desc {1} x.views,
        (kdfDDHProbEncoding Gs F H c).output.encAll x.secParam x.desc x.outputs))
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n))) (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (k : F.KDFInput) :
    ProbComp.eval (F.roundEnvToKDFDistinguisher H
      (F.padHidingEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))
      k.secParam k.groupParameters k.leftPublic k.rightPublic k.key) =
    ProbComp.eval (do
      let c₁ ← (fun ch => ((fun i : Fin 2 =>
        (kdfDDHProbEncoding Gs F H c).input.rep k.secParam k.groupParameters i (ch.inputs i)),
        ch.state)) <$> Z.choose k.secParam k.groupParameters
      kdfDDHDrawnTransferKDFGlue F H msgLen c L (k, c₁) >>= W) := by
  rw [eval_roundEnvToKDFDistinguisher_kdfDDHDrawnTransferEnv_eq_step hWeq hSm hS₂ k]
  simp only [PrimeOrderGroupFamily.roundEnvToKDFDistinguisher, PrimeOrderGroupFamily.padHidingEnv,
    PrimeOrderGroupFamily.MaskedOTDDHProbRoundEnv.toRoundEnv, drawnTransferStepRoundEnv,
    kdfDDHDrawnTransferKDFGlue, pmf_norm]
  pmf_swap with chZ
  refine bind_congr_on_support _ _ _ fun step hstep => ?_
  cases step with
  | inl fin =>
    simp only [Sum.map_inl, id, pmf_norm]
  | inr ch =>
    rcases mem_support_drawnTransferChallengeStep_inr hstep with ⟨hcs, hcr⟩
    have hcoal : ch.coalition = ({1} : Finset (Fin 2)) :=
      (MaskedOTChallengeChoice.coalition_eq_receiver_iff _).mpr ⟨hcs, hcr⟩
    simp only [Sum.map_inr, maskedOTPadTest, composeDistinguisher, maskedOTReceiverView,
      singletonView, maskedOT, expandSimSteps, pmf_norm]
    simp only [hcoal, ↓reduceDIte, pmf_norm]
    refine eval_bind_ddhOTReceiverSimProb F k.secParam k.groupParameters
      (Finset.ext fun _ => by
        rw [mem_subCoalition, hcoal]
        rfl) (S₂ k.secParam k.groupParameters)
      (hS₂ k.secParam k.groupParameters)
      (fun ⟨_, hs⟩ => by
        obtain rfl := Finset.mem_singleton.mp (mem_subCoalition.mp (by rwa [hcoal] at hs))
        rfl)
      (fun ⟨_, hs⟩ => by
        obtain rfl := Finset.mem_singleton.mp (mem_subCoalition.mp (by rwa [hcoal] at hs))
        rfl)
      fun v_sub hv_in => ?_
    erw [maskedOTDDHProbReceiverViewWords_pushRestrict]
    simp only [ch_query_zero, ch_query_one, otOutputs_ch_query_one]
    erw [ddhOTEncoding_view_rep_one]
    by_cases hσ : ch.choiceBit = true
    · simp only [PrimeOrderGroupFamily.kdfMask, PrimeOrderGroupFamily.ddhOTReceiverViewWords,
        hv_in, ddhOTIn1, maskedOTSimMsg, Turing.MultiTapeTM.encBits_apply, hσ, ↓reduceIte]
    · simp only [PrimeOrderGroupFamily.kdfMask, PrimeOrderGroupFamily.ddhOTReceiverViewWords,
        hv_in, ddhOTIn1, maskedOTSimMsg, Turing.MultiTapeTM.encBits_apply, hσ,
        Bool.false_eq_true, ↓reduceIte]

private theorem eval_pi_one_kdfPadsProb (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ProbComp.eval (OracleComp.pi (Fin.cases (motive := fun i =>
      ProbComp (MaskedOTCoins (F.Carrier d) i)) (F.kdfPadsProb n d) (fun _ => pure ()))) =
    (ProbComp.eval (F.kdfPadsProb n d)).bind fun pads =>
      PMF.pure (Fin.cons (α := MaskedOTCoins (F.Carrier d)) pads (fun _ => ())) := by
  rw [OracleComp.pi_succ, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun pads => ?_)
  refine (ProbComp.eval_map _ _).trans ?_
  exact (congrArg (PMF.map (Fin.cons pads))
    (ProbComp.eval_pi_pure (α := fun i : Fin 1 => MaskedOTCoins (F.Carrier d) i.succ) _)).trans
    (PMF.pure_map (f := Fin.cons pads) _)

/-- Two-stage factorization of `roundEnvToDDHDistinguisher` through `kdfDDHDrawnTransferDDHGlue`. -/
theorem eval_roundEnvToDDHDistinguisher_padTransferEnv_factor (F : PrimeOrderGroupFamily)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (c : ℕ → Params Gs)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool)) (MaskedOTCoins (F.Carrier d))
      (OTOut (List Bool)) J) (S₂ : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) →
      CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J)
    (Z : Environment (kdfDDHProbFamily Gs F H c) {1}) (L : ℕ → ℕ)
    (W : ℕ × F.Desc × List Bool × List Bool × List Bool → ProbComp Bool)
    (hWeq : ∀ x : GuessInput (kdfDDHProbFamily Gs F H c) {1},
      Z.guess x.secParam x.desc x.state (x.views, x.outputs) = W (x.secParam, x.desc, x.state,
        (kdfDDHProbEncoding Gs F H c).view.encCoalition x.secParam x.desc {1} x.views,
        (kdfDDHProbEncoding Gs F H c).output.encAll x.secParam x.desc x.outputs))
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPadsProb n d)
      (BitString.sampleList (msgLen n))) (hS₂ : ∀ n d, S₂ n d {1} = F.ddhOTReceiverSimProb n d)
    (x : F.DDHInput) :
    ProbComp.eval (F.roundEnvToDDHDistinguisher
      (F.padTransferEnv H F.kdfPadsProb S₂ (kdfDDHDrawnTransferEnv F H c Sm S₂ Z L))
      x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared) =
    ProbComp.eval (do
      let c₁ ← (fun ch => ((fun i : Fin 2 =>
        (kdfDDHProbEncoding Gs F H c).input.rep x.secParam x.groupParameters i (ch.inputs i)),
        ch.state)) <$> Z.choose x.secParam x.groupParameters
      kdfDDHDrawnTransferDDHGlue F H msgLen c L (x, c₁) >>= W) := by
  rw [eval_roundEnvToDDHDistinguisher_kdfDDHDrawnTransferEnv_eq_step hWeq hSm hS₂ x]
  simp only [PrimeOrderGroupFamily.roundEnvToDDHDistinguisher,
    PrimeOrderGroupFamily.padTransferEnv,
    PrimeOrderGroupFamily.MaskedOTDDHProbRoundEnv.toRoundEnv, drawnTransferStepRoundEnv,
    kdfDDHDrawnTransferDDHGlue, ddhChallengeSample, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun chZ => ?_)
  refine bind_congr_on_support _ _ _ fun step hstep => ?_
  cases step with
  | inl fin =>
    simp only [Sum.elim_inl, Sum.map_inl, id, pmf_norm]
  | inr ch =>
    rcases mem_support_drawnTransferChallengeStep_inr hstep with ⟨hcs, hcr⟩
    have hcoal : ch.coalition = ({1} : Finset (Fin 2)) :=
      (MaskedOTChallengeChoice.coalition_eq_receiver_iff _).mpr ⟨hcs, hcr⟩
    have hsub : subCoalition (Function.Embedding.refl (Fin 2)) ({1} : Finset (Fin 2)) = {1} :=
      Finset.ext fun _ => mem_subCoalition
    simp only [Sum.elim_inr, Sum.map_inr, composeRoundEnvProg, maskedOT, roundEnvProg, pmf_norm]
    simp only [hcoal, hsub, ↓reduceDIte, PrimeOrderGroupFamily.ddhOTProbReduction,
      ddhOTReductionWithCoinsOf, roundDistinguisher, kernelProg, pmf_norm]
    rw [eval_pi_one_kdfPadsProb, PMF.bind_bind]
    pmf_swap
    rename_i pads bBits rBits sBits
    have hcons0 : (Fin.cons (α := MaskedOTCoins (F.Carrier x.groupParameters))
        pads (fun _ => ()) 0) = pads := rfl
    have hq1 : ch.query 1 = ch.choiceBit := rfl
    have hmq1 : ∀ c : MaskedOTCoins (F.Carrier x.groupParameters) 1,
        maskedOTQuery (M := List Bool) (G := F.Carrier x.groupParameters) 1
          (ch.choiceBit, c) = ch.choiceBit := fun _ => rfl
    have hpv := F.ddhOTReceiverViewWordsOf_eq x pads.1 pads.2 ch.choiceBit bBits rBits sBits
    refine congrArg (PMF.bind · _) (congrArg ProbComp.eval (congrArg₂
      (finishPausedDrawnTransfer Gs F H msgLen x.secParam x.groupParameters ch.state) ?_ ?_))
    · erw [maskedOTDDHProbReceiverViewWords_pushRestrict]
      simp only [PrimeOrderGroupFamily.kdfMask, maskedOTMsg, singletonView]
      dsimp only [Function.Embedding.refl, DFunLike.coe, id]
      simp only [ch_query_zero, maskedOTQuery_zero, hcons0, hq1, hmq1]
      exact congrArg (fun pv => MaskedOTDDHProbReceiverViewWords.mk pv _ _) hpv.symm
    · simp only [PrimeOrderGroupFamily.kdfMask, maskedOTMsg, maskedOTOutput]
      erw [maskedOTFinal_cases_one]
      dsimp only [Function.Embedding.refl, DFunLike.coe, id]
      simp only [Round.deliverOracle, Round.deliverMessage, otOutputs]
      repeat erw [otOut_cases_one F x.groupParameters]
      simp only [ch_query_zero, maskedOTQuery_zero, hcons0, hq1, hmq1]
      by_cases hσ : ch.choiceBit = true
      · simp only [hσ, ↓reduceIte]
      · simp only [hσ, Bool.false_eq_true, ↓reduceIte]

end FactorProofs

end Cslib.Crypto.Protocols.MPC.Yao
