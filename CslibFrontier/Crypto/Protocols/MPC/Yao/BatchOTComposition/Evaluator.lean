/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Yao.BatchOTComposition
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Privacy
public import CslibFrontier.Crypto.Primitives.Garbling.HalfGates.PrvSim
import CslibFrontier.Crypto.Protocols.MPC.EmptyCoalition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Subsingleton
import CslibFrontier.Tactic.RealizePPT

/-!
# Semi-honest security of batched-OT Yao composition for empty, evaluator, and full coalitions

Asymptotic stand-alone semi-honest security (`ProtocolFamily.SemiHonestSecure`, uniform strict PPT)
for `composedOneSidedFamily G c OT` and `composedFamily G c OT` (#6045, #5293) over deterministic
polynomial-time parameter schedules `c : ℕ → Params G` against `∅`, `{1}`, and `Finset.univ`,
complementing `{0}` in `CslibFrontier.Crypto.Protocols.MPC.Yao.BatchOTComposition`. Every theorem
is a modular step parametric in `OT` and its oracle world `W₂`: `∅` and `Finset.univ` allow
arbitrary `setup : ℕ → PMF Desc`, while `{1}` and all-coalition results require a uniform
strict-PPT sampler `samp : ℕ → ProbComp Desc`. `Scheme.PrvSimSecureUniversal` (`∃ S ∀ B`) is novel
to this library (`manual/programs-crypto-and-probability/assumptions.md`); `Scheme.PrvSimSecure`
(`∀ B ∃ S`) corollaries yield a simulator that may depend on `Z`, still assuming `∃ S_OT ∀ Z`
`ProtocolFamily.SemiHonestSecure` of `batchOTFamily`. Neither `PointPermute.scheme` nor
`HalfGates.scheme` is the double-encryption scheme of [LindellPinkas2009]. Non-uniform adversaries
and UC composition are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Yao.composedOneSidedEvaluatorSim`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedEvaluatorSim`: composed `{1}` simulators.
* `Cslib.Crypto.Protocols.MPC.Yao.ComposedReductionState`,
  `Cslib.Crypto.Protocols.MPC.Yao.encComposedReductionState`: reduction state and its encoding.
* `Cslib.Crypto.Protocols.MPC.Yao.composedOneSidedEvaluatorToPrvSim`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedEvaluatorToPrvSim`: two-stage `prv.sim` reductions.

## Main results

* `Cslib.Crypto.Protocols.MPC.Yao.composedOneSidedFamily_semiHonestSecure_empty`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedFamily_semiHonestSecure_empty`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedOneSidedFamily_semiHonestSecure_univ`,
  `Cslib.Crypto.Protocols.MPC.Yao.composedFamily_semiHonestSecure_univ`: `∅` and `Finset.univ`.
* `Cslib.Crypto.Protocols.MPC.Yao.isPPT_composedOneSidedEvaluatorSim`,
  `Cslib.Crypto.Protocols.MPC.Yao.isPPT_composedEvaluatorSim`,
  `Cslib.Crypto.Protocols.MPC.Yao.isPPT_composedOneSidedEvaluatorToPrvSim`,
  `Cslib.Crypto.Protocols.MPC.Yao.isPPT_composedEvaluatorToPrvSim`: strict-PPT certificates.
* `Cslib.Crypto.Protocols.MPC.Yao.eval_prvSimExperiment_composedOneSidedEvaluatorToPrvSim`,
  `Cslib.Crypto.Protocols.MPC.Yao.eval_prvSimExperiment_composedEvaluatorToPrvSim`: exact
  two-world (`b : Bool`) game equalities for `0 < n`.
* `Scheme.PrvSimSecureUniversal.composedOneSidedFamily_semiHonestSecure_evaluator`,
  `Scheme.PrvSimSecureUniversal.composedFamily_semiHonestSecure_evaluator`,
  `Cslib.Crypto.Garbling.Scheme.PrvSimSecureUniversal.composedOneSidedFamily_semiHonestSecure`,
  `Cslib.Crypto.Garbling.Scheme.PrvSimSecureUniversal.composedFamily_semiHonestSecure`:
  `{1}` and all-coalition steps under novel `Scheme.PrvSimSecureUniversal`.
* `Cslib.Crypto.Garbling.Scheme.PrvSimSecure.exists_sim_composedOneSidedFamily_evaluator`,
  `Cslib.Crypto.Garbling.Scheme.PrvSimSecure.exists_sim_composedFamily_evaluator`: `∀ Z ∃ S` steps.
* `Cslib.Crypto.PseudorandomFunction.composedOneSidedYao_semiHonestSecure_pointPermute`,
  `Cslib.Crypto.PseudorandomFunction.composedYao_semiHonestSecure_pointPermute`,
  `Cslib.Crypto.CircularCorrelationRobust.composedOneSidedYao_semiHonestSecure_halfGates`,
  `Cslib.Crypto.CircularCorrelationRobust.composedYao_semiHonestSecure_halfGates`: concrete
  all-coalition steps under standard garbling assumptions and `batchOTFamily` security.

## References

* [Y. Lindell, B. Pinkas, *A Proof of Security of Yao's Protocol for Two-Party
  Computation*][LindellPinkas2009] (ePrint 2004/175, §4.2, p. 15).
* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
  (§7.1, p. 35).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Yao
open Cslib Cslib.Probability Cslib.Probability.PMF Cslib.Crypto.Garbling
  _root_.Cslib.Crypto.Protocols.MPC.Composition Turing.MultiTapeTM
open ComputableInPolyTime (fst snd dpi dpi_apply bitsAppend bitsTakeWithInput bitsReplicate)
open Finset (mem_singleton mem_singleton_self mem_univ)
variable {Fn Λ : Type} {G : Scheme Fn} {Desc : Type} {spec₂ : ℕ → Desc → MultiOracleSpec} {sc₂ :
  (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)} {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}
attribute [local fun_prop] Scheme.encGarbled_encInfo_polyTime encPrvView_input_polyTime
private abbrev BS (c : Params G) : MultiOracleSpec := batchOTSpec c.evaluatorLen (List Bool)
private abbrev BF (c : Params G) := batchOTFunctionality c.evaluatorLen (List Bool)
private abbrev BW (c : Params G) := batchOTWorld c.evaluatorLen (List Bool)
private abbrev BRecv (s : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)) :=
  PartyEncoding Desc 2 fun n d i => (s n d).Received i
private abbrev U2 := ↥(Finset.univ : Finset (Fin 2))
private abbrev S1 := ↥({1} : Finset (Fin 2))
private abbrev s1 : S1 := ⟨1, mem_singleton_self 1⟩
private abbrev u0 : U2 := ⟨0, mem_univ 0⟩
private abbrev u1 : U2 := ⟨1, mem_univ 1⟩
private abbrev m1 (s : S1) := (mem_singleton.mp s.property).symm
private abbrev refl2 : Fin 2 ↪ Fin 2 := Function.Embedding.refl (Fin 2)
private abbrev subI {I : Finset (Fin 2)} (s : subCoalition refl2 I) : I :=
  ⟨s.val, mem_subCoalition.mp s.property⟩
private abbrev OTQ (c : Params G) (s : Fin 2) := (BS c).Query () s
private abbrev OTA (c : Params G) (s : Fin 2) := (BS c).Answer () s
private abbrev MsgR (c : Params G) := Round.message (spec := BS c) (0 : Fin 2) (1 : Fin 2) Message
private abbrev OTR (c : Params G) := Round.oracle (spec := BS c) () refl2
private abbrev vTail (b : Bool) (c : Params G) : Schedule 2 (BS c) :=
  b.casesOn [] [Round.message 1 0 (List Bool)]
private abbrev vSc (b : Bool) (c : Params G) : Schedule 2 (BS c) := MsgR c :: OTR c :: vTail b c
private noncomputable abbrev vTailSteps (b : Bool) (c : Params G) : Steps (fun i => ((Input c i ×
    Coins i) × (MsgR c).Received i) × (OTR c).Received i) (fun _ => List Bool) (vTail b c) :=
    b.casesOn (.done (oneSidedFinalOutput G c)) (.message (fun (((_, msg), ot) : AfterTransfer c
    1) => evaluatorOutput G (msg rfl) (ot 1 rfl)) (.done (finalOutput G c)))
private noncomputable abbrev vProt (b : Bool) (n : ℕ) (c : Params G) : Protocol 2 (BS c) (vSc b c)
    (Input c) Coins (fun _ => List Bool) := b.casesOn (oneSidedProtocol G n c) (protocol G n c)
private abbrev vOuts (b : Bool) (y : List Bool) : Fin 2 → List Bool :=
  b.casesOn (oneSidedOutputs y) fun _ => y
private abbrev vFunc (b : Bool) (c : Params G) : Functionality 2 (Input c) (fun _ => List Bool) :=
  b.casesOn (oneSidedFunctionality G c) (functionality G c)
private abbrev vGRep (b : Bool) : Type := b.casesOn ComposedOneSidedGarblerView ComposedGarblerView
private abbrev vGEnc (b : Bool) : vGRep b ↪ List Bool :=
  b.casesOn encComposedOneSidedGarblerView encComposedGarblerView
private abbrev vVRep (b : Bool) : Fin 2 → Type :=
  fun i => Fin.cases (motive := fun _ => Type) (vGRep b) (fun _ => ComposedEvaluatorView) i
private abbrev vViewOfPrv (b : Bool) (c : Params G) (x₁ : BitString c.evaluatorLen) (V : PrvView) :
    PartyView (Input c) Coins (vSc b c) 1 :=
  b.casesOn (oneSidedViewOfPrvView c x₁ V) (viewOfPrvView c x₁ V)
section SubTypes
variable {sp : MultiOracleSpec}
private abbrev OTView (c : Params G) (sc : Schedule 2 sp) (C₂ : Fin 2 → Type) (s : Fin 2) :=
  PartyView ((BS c).Query ()) C₂ sc s
private abbrev OTSim (c : Params G) (sc : Schedule 2 sp) (C₂ : Fin 2 → Type) := (_ : Unit) → (J :
    Finset (Fin 2)) → CoalitionSimulator sc ((BS c).Query ()) C₂ ((BS c).Answer ()) J
private abbrev CompView (c : Params G) (sc : Schedule 2 sp) (C₂ : Fin 2 → Type)
    (sc₁ : Schedule 2 (BS c)) (I : Finset (Fin 2)) :=
  ((i : I) → PartyView (Input c) (Schedule.ComposedCoins (fun _ : Unit => C₂) Coins sc₁)
    (Schedule.compose (fun _ : Unit => sc) sc₁) i) × ((i : Fin 2) → List Bool)
private abbrev vTailCoins (b : Bool) (c : Params G) (C₂ : Fin 2 → Type) (i : Fin 2) :
    Schedule.SubCoins (fun _ : Unit => C₂) (vTail b c) i := b.casesOn () ()
private abbrev vTailRecv (b : Bool) (c : Params G) (sc : Schedule 2 sp) (i : Fin 2) (r : (vTail b
    c).Received i) : Schedule.Received (Schedule.compose (fun _ : Unit => sc) (vTail b c)) i :=
    Bool.casesOn (motive := fun b => (vTail b c).Received i → Schedule.Received (Schedule.compose
    (spec₁ := BS c) (fun _ => sc) (vTail b c)) i) b (fun x => x) (fun x => x) r
private noncomputable abbrev vDist (b : Bool) (n : ℕ) (c : Params G) {sc : Schedule 2 sp}
    {C₂ : Fin 2 → Type} (S₂ : OTSim c sc C₂) (I : Finset (Fin 2)) (x : (i : Fin 2) → Input c i)
    (r : (i : Fin 2) → Coins i) (D : CompView c sc C₂ (vSc b c) I → ProbComp Bool) :=
  b.casesOn (motive := fun b => (CompView c sc C₂ (vSc b c) I → ProbComp Bool) → _)
    (oneSidedTransferDistinguisher n c S₂ I x r) (transferDistinguisher n c S₂ I x r) D
private abbrev pushC {c : Params G} {sc : Schedule 2 sp} {C₂ : Fin 2 → Type} {I : Finset (Fin 2)}
    (otV : (s : I) → OTView c sc C₂ s.val) (i : I) :=
  pushTupleRestrict refl2 I (fun s => (otV (subI s)).coins) i
private abbrev pushR {c : Params G} (sc : Schedule 2 sp) {C₂ : Fin 2 → Type} {I : Finset (Fin 2)}
    (otV : (s : I) → OTView c sc C₂ s.val) (i : I) :=
  pushScheduleReceivedRestrict refl2 I sc (fun s => (otV (subI s)).received) i
private theorem kernelRun_vProt_bind (b : Bool) (n : ℕ) (c : Params G) {sc : Schedule 2 sp} {C₂ :
    Fin 2 → Type} (κ : Unit → (J : Finset (Fin 2)) → ((s : Fin 2) → OTQ c s) → PMF (((s : J) →
    OTView c sc C₂ s.val) × ((s : Fin 2) → OTA c s))) (S₂ : OTSim c sc C₂) (I : Finset (Fin 2)) {x
    r} (D : CompView c sc C₂ (vSc b c) I → ProbComp Bool) : (kernelRun κ I (vProt b n c).steps (fun
    i => (x i, r i))).bind (fun res => (D (fun i : I => ⟨x i.val, (r i.val, (res.fst i).fst),
    (res.fst i).snd⟩, res.snd)).eval) = (κ () (subCoalition refl2 I) (transferQueries n c x
    r)).bind fun otRes => (vDist b n c S₂ I x r D otRes).eval := by
  cases b
  · simp only [vProt, vDist, oneSidedProtocol, kernelRun, oneSidedTransferDistinguisher,
      roundDistinguisher, kernelProg, pure_bind, pmf_norm]
    rfl
  · simp only [vProt, vDist, protocol, kernelRun, transferDistinguisher, roundDistinguisher,
      kernelProg, pure_bind, pmf_norm]
    rfl
end SubTypes
private theorem pmf_bind_congr {α β : Type} {p : PMF α} {f g : α → PMF β} (h : ∀ x, f x = g x) :
    p.bind f = p.bind g := congrArg (PMF.bind p) (funext h)
private theorem fin2_forall {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ j, P j :=
  Fin.cases (motive := P) h0 (Fin.cases (motive := fun k => P k.succ) h1 fun k => k.elim0)
private theorem fin2_univ_forall {P : U2 → Prop} (h0 : P u0) (h1 : P u1) (s : U2) : P s :=
  fin2_forall (P := fun j => ∀ h : j ∈ Finset.univ, P ⟨j, h⟩) (fun _ => h0) (fun _ => h1)
    s.val s.property
private theorem fin2_s1_forall {P : S1 → Prop} (h1 : P s1) (s : S1) : P s :=
  (Subtype.ext (mem_singleton.mp s.property) : s = s1) ▸ h1
private theorem ofFn_ofList_polyTime {γ : Type} {enc : γ ↪ List Bool} {len : γ → ℕ} {w : γ → List
    Bool} (hlen : ComputableInPolyTime len enc encUnary) (hw : ComputableInPolyTime w enc
    encBits) : ComputableInPolyTime (fun a => List.ofFn (BitString.ofList (len a) (w a))) enc
    encBits := (bitsTakeWithInput (bitsAppend hw ((bitsReplicate false).comp hlen)) hlen).of_enc_eq
    fun a => congrArg encBits (BitString.ofFn_ofList_eq_take (len a) (w a))
private theorem simIn_pt {P : ProtocolFamily 2} (E : P.Encoding) {I : Finset (Fin 2)} (i : I) :
    ComputableInPolyTime (fun x : SimInput P I => E.input.rep x.secParam x.desc i (x.inputs i))
      (encSimInput E) (E.input.enc i) :=
  E.input.encCoalition_apply_polyTime (encSimInput_inputs_polyTime (I := I) E .id') i
private theorem simOut_pt {P : ProtocolFamily 2} (E : P.Encoding) {I : Finset (Fin 2)} (i : I) :
    ComputableInPolyTime (fun x : SimInput P I => E.output.rep x.secParam x.desc i (x.outputs i))
      (encSimInput E) (E.output.enc i) :=
  E.output.encCoalition_apply_polyTime (encSimInput_outputs_polyTime (I := I) E .id') i
private theorem dpi_univ_pt {γ : Type} {enc : γ ↪ List Bool} {R : Fin 2 → Type} {eR : (i : Fin 2) →
    R i ↪ List Bool} {w₀ : γ → R 0} {w₁ : γ → R 1} (h0 : ComputableInPolyTime w₀ enc (eR 0)) (h1 :
    ComputableInPolyTime w₁ enc (eR 1)) : ComputableInPolyTime (fun g (i : U2) => Fin.cases
    (motive := R) (w₀ g) (Fin.cases (motive := fun k => R k.succ) (w₁ g) fun k => k.elim0) i.val)
    enc (encDPi fun i : U2 => eR i.val) := dpi (enc := fun i : U2 => eR i.val) (fin2_univ_forall h0
    h1)
private theorem dpi_s1_pt {γ : Type} {enc : γ ↪ List Bool} {R : Fin 2 → Type} {eR : (i : Fin 2) → R
    i ↪ List Bool} {w : γ → R 1} (h : ComputableInPolyTime w enc (eR 1)) : ComputableInPolyTime
    (fun g (i : S1) => m1 i ▸ w g) enc (encDPi fun i : S1 => eR i.val) := dpi (enc := fun i : S1 =>
    eR i.val) (fin2_s1_forall h)
private theorem vFunc_eq (b : Bool) (c : Params G) : vFunc b c = Functionality.ofDeterministic fun
    z => vOuts b (G.ev c.fn (circuitInput z)) := by cases b <;> rfl

/-! ### Empty and full coalitions (`∅` and `Finset.univ`) -/
private abbrev vViews (b : Bool) (n : ℕ) (c : Params G) (x : (i : Fin 2) → Input c i)
    (y coins : List Bool) (i : Fin 2) : PartyView (Input c) Coins (vSc b c) i :=
  b.casesOn (oneSidedViews G n c x coins i) (Fin.cases (motive := PartyView (Input c) Coins
    (schedule c)) (garblerView c (x 0) coins y) (Fin.cases (motive := fun j => PartyView (Input c)
      Coins (schedule c) j.succ) (evaluatorView c (x 1) (garblerMessage G n c (x 0) coins)
        (fun j => garblerOffer G n c coins j (x 1 j))) fun k => k.elim0) i)
private theorem realJoint_vProt (b : Bool) (I : Finset (Fin 2)) (n : ℕ) (c : Params G) (x : (i :
    Fin 2) → Input c i) : (vProt b n c).realJoint (BW c) I x = (BitString.uniformList (G.coins n
    c.fn)).map fun coins => (I.restrict (vViews b n c x (runOutput G n c x coins) coins), vOuts b
    (runOutput G n c x coins)) := by
  cases b
  · exact realJoint_oneSided G I n c x
  · simp only [vProt, vOuts, Protocol.realJoint, Protocol.evalWith_eq,
      show (protocol G n c).sampleCoins = (oneSidedProtocol G n c).sampleCoins from rfl,
      eval_pi_sampleCoins, pmf_norm]
    refine pmf_bind_congr fun coins => ?_
    have hsteps : (protocol G n c).steps.evalWith (BW c) (fun i => (x i, coinTuple coins i)) =
      PMF.pure fun i => Schedule.Received.append (sc₁ := oneSidedSchedule c) (Round.deliverMessage
      (garblerMessage G n c (x 0) coins) i, Round.deliverOracle (spec := BS c) (op := ()) refl2
      (batchOTAnswer fun s => transferQuery G n c s ((x s, coinTuple coins s), Round.deliverMessage
      (garblerMessage G n c (x 0) coins) s)) i, ()) (Round.deliverMessage (runOutput G n c x coins)
      i, ()) := by
      refine (Steps.evalWith_message _ _ _ _).trans ((congrArg (PMF.map _)
        (Steps.evalWith_oracle _ _ _ _)).trans ?_)
      simp only [pmf_norm, Steps.evalWith_message, Steps.evalWith_done, BW, batchOTWorld]
      rfl
    simp only [hsteps, pmf_norm]
    refine congrArg PMF.pure (Prod.ext (funext fun ⟨i, _⟩ => ?_) (funext (fin2_forall rfl rfl)))
    fin_cases i
    · exact PartyView.ext rfl rfl (congrArg (Schedule.Received.append · _) (Prod.ext
        (Round.received_message_eq_of_ne (by simp) _ _) (Prod.ext
          (Round.received_oracle_ext (fin2_forall (fun _ => rfl) (fun h => absurd h (by simp))))
          rfl)))
    · exact PartyView.ext rfl rfl (congrArg₂ Schedule.Received.append (Prod.ext rfl (Prod.ext
        (Round.received_oracle_ext (fin2_forall (fun _ => rfl) (fun _ => rfl))) rfl))
        (Prod.ext (Round.received_message_eq_of_ne (by simp) _ _) rfl))
private theorem idealJoint_empty_congr {m : ℕ} {sp : MultiOracleSpec} {sc : Schedule m sp} {In
    Coins Out : Fin m → Type} (f : Functionality m In Out) (S₁ S₂ : CoalitionSimulator sc In Coins
    Out ∅) (x : (i : Fin m) → In i) : (idealJoint f ∅ S₁ x).eval = (idealJoint f ∅ S₂ x).eval := by
  simp only [idealJoint, pmf_norm]
  exact pmf_bind_congr fun _ => congrArg (PMF.bind · _) (eq_of_subsingleton _ _)
private noncomputable def vFullSim (b : Bool) (n : ℕ) (c : Params G) : CoalitionSimulator (vSc b c)
    (Input c) Coins (fun _ => List Bool) Finset.univ := fun xI yI => do
    let coins ← BitString.sampleList (G.coins n c.fn)
    return Finset.univ.restrict (vViews b n c (fun i => xI ⟨i, mem_univ i⟩) (yI u0) coins)
private theorem idealJoint_vEmpty (b : Bool) (hproj : G.encode = projectiveEncode)
    (hcorrect : G.Correct) {n : ℕ} (hn : 0 < n) (c : Params G) (x : (i : Fin 2) → Input c i) :
    (idealJoint (vFunc b c) ∅ (fun _ _ => pure fun i => isEmptyElim i) x).eval =
      (vProt b n c).realJoint (BW c) ∅ x := by
  rw [realJoint_vProt, ← PMF.bind_pure_comp, vFunc_eq]
  simp only [idealJoint, Functionality.ofDeterministic, pmf_norm]
  refine ((bind_congr_on_support _ _ (fun _ => PMF.pure ((fun i : (∅ : Finset (Fin 2)) =>
    isEmptyElim i), vOuts b (G.ev c.fn (circuitInput x)))) fun coins hc => ?_).trans
      (PMF.bind_const _ _)).symm
  simp only [runOutput_eq hproj hcorrect hn c x (BitString.mem_support_uniformList_iff.mp hc)]
  exact congrArg PMF.pure (Prod.ext (funext fun i => nomatch i.property) rfl)
private theorem idealJoint_vFull (b : Bool) (hproj : G.encode = projectiveEncode)
    (hcorrect : G.Correct) {n : ℕ} (hn : 0 < n) (c : Params G) (x : (i : Fin 2) → Input c i) :
    (idealJoint (vFunc b c) Finset.univ (vFullSim b n c) x).eval =
      (vProt b n c).realJoint (BW c) Finset.univ x := by
  have hvy : ∀ y r, vViews b n c x (vOuts b y 0) r = vViews b n c x y r :=
    fun _ _ => by cases b <;> rfl
  rw [realJoint_vProt, ← PMF.bind_pure_comp, vFunc_eq]
  simp only [idealJoint, Functionality.ofDeterministic, vFullSim, BitString.eval_sampleList,
    pmf_norm]
  refine bind_congr_on_support _ _ _ fun coins hc => ?_
  simp only [Finset.restrict, runOutput_eq hproj hcorrect hn c x
    (BitString.mem_support_uniformList_iff.mp hc), hvy]
private def fullMsgAndOffers (g : Scheme.Garbled) (N glen k : ℕ) (x₀ x₁ : List Bool) : List (List
    Bool) × List (List Bool × List Bool) × List (List Bool) := ((List.range glen).map fun i =>
    projectiveToken g.encInfo N i (x₀.getD i false), (List.range k).map fun j => (projectiveToken
    g.encInfo N (glen + j) false, projectiveToken g.encInfo N (glen + j) true), (List.range k).map
    fun j => projectiveToken g.encInfo N (glen + j) (x₁.getD j false))
@[local fun_prop] private theorem projectiveToken_polyTime : ComputableInPolyTime (fun ((encInfo,
    N), i, b) => projectiveToken encInfo N i b) (encProd (encProd encBits encUnary) (encProd
    encUnary encBool)) encBits := by polytime [projectiveToken]
private theorem fullMsgAndOffers_polyTime {γ : Type} {enc : γ ↪ List Bool} {g : γ → Scheme.Garbled}
    {N glen k : γ → ℕ} {x₀ x₁ : γ → List Bool} (hg : ComputableInPolyTime g enc Scheme.encGarbled)
    (hN : ComputableInPolyTime N enc encUnary) (hglen : ComputableInPolyTime glen enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hx₀ : ComputableInPolyTime x₀ enc encBits) (hx₁ :
    ComputableInPolyTime x₁ enc encBits) : ComputableInPolyTime (fun a => fullMsgAndOffers (g a) (N
    a) (glen a) (k a) (x₀ a) (x₁ a)) enc (encProd (encList encBits) (encProd (encList (encProd
    encBits encBits)) (encList encBits))) := by realize_ppt [fullMsgAndOffers]
private theorem fullMsgAndOffers_eq (n : ℕ) (c : Params G) (x₀ : BitString c.garblerLen) (x₁ :
    BitString c.evaluatorLen) (gC : List Bool) : fullMsgAndOffers (G.gb n c.fn gC) (G.inLen c.fn)
    c.garblerLen c.evaluatorLen (List.ofFn x₀) (List.ofFn x₁) = ((garblerMessage G n c x₀
    gC).labels, List.ofFn fun j => (garblerOffer G n c gC j false, garblerOffer G n c gC j true),
    List.ofFn fun j => garblerOffer G n c gC j (x₁ j)) := by
  refine Prod.ext (List.ext_getElem (by simp [fullMsgAndOffers, garblerMessage]) fun i h₁ _ => ?_)
    (Prod.ext (List.ext_getElem (by simp [fullMsgAndOffers]) fun _ _ _ => by
      simp [fullMsgAndOffers, garblerOffer])
    (List.ext_getElem (by simp [fullMsgAndOffers]) fun j h₁ _ => ?_))
  · have hi : i < c.garblerLen := by simpa [fullMsgAndOffers] using h₁
    simp [fullMsgAndOffers, garblerMessage, List.getD_eq_getElem?_getD, hi]
  · have hj : j < c.evaluatorLen := by simpa [fullMsgAndOffers] using h₁
    simp [fullMsgAndOffers, garblerOffer, List.getD_eq_getElem?_getD, hj]
private theorem partyEnc_univ_polyTime {γ : Type} {enc : γ ↪ List Bool} {T : ℕ → Desc → Fin 2 →
    Type} (F : PartyEncoding Desc 2 T) (nOf : γ → ℕ) (dOf : γ → Desc) (v : (g : γ) → (i : U2) → T
    (nOf g) (dOf g) i.val) {w₀ : γ → F.Rep 0} {w₁ : γ → F.Rep 1} (h0 : ComputableInPolyTime w₀ enc
    (F.enc 0)) (h1 : ComputableInPolyTime w₁ enc (F.enc 1)) (he0 : ∀ g, F.rep (nOf g) (dOf g) 0 (v
    g u0) = w₀ g) (he1 : ∀ g, F.rep (nOf g) (dOf g) 1 (v g u1) = w₁ g) : ComputableInPolyTime (fun
    g => F.encCoalition (nOf g) (dOf g) Finset.univ (v g)) enc encBits := (dpi_univ_pt (eR :=
    F.enc) h0 h1).encoding_comp.of_enc_eq fun g => by
    change encBits (encDPi (fun i : U2 => F.enc i.val)
      fun i => F.rep (nOf g) (dOf g) i.val (v g i)) = _
    exact congrArg (fun f => encBits (encDPi (fun i : U2 => F.enc i.val) f))
      (funext (fin2_univ_forall (he0 g) (he1 g)))
private noncomputable def fullOTIn {c : Params G} (gC : List Bool) (n : ℕ)
    (x₁ : BitString c.evaluatorLen) (j : U2) : OTQ c j.val :=
  Fin.cases (motive := OTQ c) (garblerOffer G n c gC) (fun _ => x₁) j.val
private noncomputable def fullOTOut {c : Params G} (gC : List Bool) (n : ℕ)
    (x₁ : BitString c.evaluatorLen) (j : U2) : OTA c j.val :=
  Fin.cases (motive := OTA c) () (fun _ k => garblerOffer G n c gC k (x₁ k)) j.val
private def vBuild0 (b : Bool) (x₀ gC y₀ : List Bool) (otS : BatchOTSenderView) : vGRep b :=
  b.casesOn ⟨x₀, gC, otS.coins, otS.received⟩ ⟨x₀, gC, otS.coins, otS.received, y₀⟩
private theorem vBuild0_pt {γ : Type} {enc : γ ↪ List Bool} (b : Bool) {x₀ gC y₀ : γ → List Bool}
    {otS : γ → BatchOTSenderView} (hx₀ : ComputableInPolyTime x₀ enc encBits)
    (hgC : ComputableInPolyTime gC enc encBits) (hy₀ : ComputableInPolyTime y₀ enc encBits)
    (hotS : ComputableInPolyTime otS enc encBatchOTSenderView) :
    ComputableInPolyTime (fun a => vBuild0 b (x₀ a) (gC a) (y₀ a) (otS a)) enc (vGEnc b) := by
  cases b
  · exact encComposedOneSidedGarblerView_mk_polyTime hx₀ hgC
      (encBatchOTSenderView_coins_polyTime hotS) (encBatchOTSenderView_received_polyTime hotS)
  · exact encComposedGarblerView_mk_polyTime hx₀ hgC
      (encBatchOTSenderView_coins_polyTime hotS) (encBatchOTSenderView_received_polyTime hotS) hy₀
section SharedOT
variable {encFn : Fn ↪ List Bool} (c : ℕ → Params G) {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂
  n d) (sc₂ n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d) ((batchOTSpec
  (c n).evaluatorLen (List Bool)).Answer ())} {encDesc : Desc ↪ List Bool} {coinsOT : PartyEncoding
  Desc 2 Coins₂} {recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i}
private noncomputable abbrev otRRep (coinsOT : PartyEncoding Desc 2 Coins₂) (recvOT : BRecv sc₂)
    (n : ℕ) (d : Desc) (v : OTView (c n) (sc₂ n d) (Coins₂ n d) 1) : BatchOTReceiverView :=
  ⟨List.ofFn v.input, coinsOT.enc 1 (coinsOT.rep n d 1 v.coins),
    recvOT.enc 1 (recvOT.rep n d 1 v.received)⟩
private noncomputable abbrev vFam (b : Bool) (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d)
    (sc₂ n d) ((BS (c n)).Query ()) (Coins₂ n d) ((BS (c n)).Answer ())) : ProtocolFamily 2 :=
    ⟨Desc, spec₂, fun n d => Schedule.compose (fun _ => sc₂ n d) (vSc b (c n)), fun n _ => Input (c
    n), fun n d => Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (vSc b (c n)), fun _ _ _ =>
    List Bool, fun n d => (vProt b n (c n)).compose (fun _ => OT n d)⟩
private noncomputable abbrev vEnc (b : Bool) (encDesc : Desc ↪ List Bool) (coinsOT : PartyEncoding
    Desc 2 Coins₂) (recvOT : BRecv sc₂) : (vFam c b OT).Encoding := ⟨encDesc, ⟨(inputEncoding
    G).Rep, (inputEncoding G).enc, fun n _ => (inputEncoding G).rep n (c n)⟩, ⟨(outputEncoding
    G).Rep, (outputEncoding G).enc, fun n _ => (outputEncoding G).rep n (c n)⟩, ⟨vVRep b, fun i =>
    Fin.cases (motive := fun i => vVRep b i ↪ List Bool) (vGEnc b) (fun _ =>
    encComposedEvaluatorView) i, b.casesOn (motive := fun b => ∀ n d i, PartyView (Input (c n))
    (Schedule.ComposedCoins (fun _ => Coins₂ n d) Coins (vSc b (c n))) (Schedule.compose (fun _ =>
    sc₂ n d) (vSc b (c n))) i ↪ vVRep b i) (composedOneSidedEncoding G c (OT := OT) encDesc coinsOT
    recvOT).view.rep (composedEncoding G c (OT := OT) encDesc coinsOT recvOT).view.rep⟩⟩
private noncomputable abbrev vEnv (b : Bool) (I : Finset (Fin 2))
    (Z : Environment (vFam c b OT) I) : Environment (batchOTFamily c OT) I :=
  b.casesOn (motive := fun b => Environment (vFam c b OT) I → Environment (batchOTFamily c OT) I)
    (oneSidedTransferEnv G c OT I) (transferEnv G c OT I) Z
private noncomputable def liftOTSim (W₂ : WorldFamily (batchOTFamily c OT)) {I : Finset (Fin 2)}
    (S_OT : SimulatorFamily (batchOTFamily c OT) I) (n : ℕ) (d : Desc) :
    OTSim (c n) (sc₂ n d) (Coins₂ n d) := fun _ J => if h : J = I then h.symm ▸ S_OT n d
  else fun xI _ => pure (Classical.choose ((OT n d).realJoint (W₂ n d) J fun i =>
    if hi : i ∈ J then xI ⟨i, hi⟩ else Fin.cases (motive := OTQ (c n)) (fun _ _ => [])
      (fun _ _ => false) i).support_nonempty).fst
private theorem enc_recvOT_pull_push (recvOT : BRecv sc₂) (n d) (I : Finset (Fin 2)) (vs : (i :
    I) → OTView (c n) (sc₂ n d) (Coins₂ n d) i.val) (i : Fin 2) (hi : i ∈ I) : recvOT.enc i
    (recvOT.rep n d i (pullScheduleReceived refl2 (sc₂ n d) rfl (pushR (sc₂ n d) vs ⟨i, hi⟩))) =
    recvOT.enc i (recvOT.rep n d i (vs ⟨i, hi⟩).received) := congrArg (fun r => recvOT.enc i
    (recvOT.rep n d i r)) (pullScheduleReceived_pushScheduleReceivedRestrict refl2 I (sc₂ n d) (fun
    t => (vs (subI t)).received) (s := i) hi)
private theorem vEnc_view1_push (b : Bool) (n : ℕ) (d : Desc) {I : Finset (Fin 2)} (hi : (1 : Fin
    2) ∈ I) (x₁ : BitString (c n).evaluatorLen) (msg : Message) (otV : (s : I) → OTView (c n) (sc₂
    n d) (Coins₂ n d) s.val) (tc : Schedule.SubCoins (fun _ => Coins₂ n d) (vTail b (c n)) 1) (tr :
    Schedule.Received (Schedule.compose (fun _ => sc₂ n d) (vTail b (c n))) 1) : (vEnc c (OT := OT)
    b encDesc coinsOT recvOT).view.rep n d 1 ⟨x₁, ((), (pushC otV ⟨1, hi⟩, tc)), ((fun _ => msg),
    (pushR (sc₂ n d) otV ⟨1, hi⟩).append tr)⟩ = ⟨List.ofFn x₁, msg.fn, msg.labels, msg.decInfo,
    coinsOT.enc 1 (coinsOT.rep n d 1 (otV ⟨1, hi⟩).coins), recvOT.enc 1 (recvOT.rep n d 1 (otV ⟨1,
    hi⟩).received)⟩ := by
  cases b
  · change composedOneSidedEvaluatorViewWords c coinsOT recvOT n d _ = _
    simp only [composedOneSidedEvaluatorViewWords, Schedule.Received.split_append]
    exact congrArg (ComposedEvaluatorView.mk _ _ _ _ _)
      (enc_recvOT_pull_push c recvOT n d I otV 1 hi)
  · change composedEvaluatorViewWords c coinsOT recvOT n d _ = _
    simp only [composedEvaluatorViewWords, Schedule.Received.split_append]
    exact congrArg (ComposedEvaluatorView.mk _ _ _ _ _)
      (enc_recvOT_pull_push c recvOT n d I otV 1 hi)
private theorem eval_expand_vProt (b : Bool) (W₂ : WorldFamily (batchOTFamily c OT)) {I : Finset
    (Fin 2)} (S_OT : SimulatorFamily (batchOTFamily c OT) I) (n : ℕ) (d : Desc) (st : (i : I) →
    Input (c n) i.val × Coins i.val) (recv : (i : I) → (vSc b (c n)).Received i.val) (qOT : (s :
    I) → OTQ (c n) s.val) (aOT : (s : I) → OTA (c n) s.val) (hq : ∀ s : I, transferQuery G n (c n)
    s.val (st s, (recv s).fst) = qOT s) (ha : ∀ s : I, (recv s).snd.fst s.val rfl = aOT s) :
    (expandSimSteps (liftOTSim c W₂ S_OT n d) I (vProt b n (c n)).steps st recv).eval = (S_OT n d
    qOT aOT).eval.bind fun otV => PMF.pure fun i => ((pushC otV i, vTailCoins b (c n) (Coins₂ n d)
    i.val), ((recv i).fst, (pushR (sc₂ n d) otV i).append (vTailRecv b (c n) (sc₂ n d) i.val (recv
    i).snd.snd))) := by
  have hsteps : (vProt b n (c n)).steps = .message (fun (x₀, r₀) => garblerMessage G n (c n) x₀ r₀)
      (.oracle (transferQuery G n (c n)) (vTailSteps b (c n))) := by cases b <;> rfl
  have hrest : ∀ st', expandSimSteps (liftOTSim c W₂ S_OT n d) I (vTailSteps b (c n)) st'
      (fun i => (recv i).snd.snd) = pure fun i => (vTailCoins b (c n) (Coins₂ n d) i.val,
        vTailRecv b (c n) (sc₂ n d) i.val (recv i).snd.snd) := fun _ => by
    cases b <;> simp only [vTailCoins, vTailRecv, expandSimSteps, pure_bind]
  rw [hsteps, expandSimSteps, expandSimSteps.eq_def]
  simp only [hrest, pure_bind, pmf_norm]
  have hstep : ∀ {α : Type} (J : Finset (Fin 2)) (hJ : J = I) (q : (s : J) → OTQ (c n) s.val) (a :
    (s : J) → OTA (c n) s.val) (f : ((s : I) → OTView (c n) (sc₂ n d) (Coins₂ n d) s.val) → α), (∀
    s : J, q s = qOT ⟨s.val, hJ ▸ s.property⟩) → (∀ s : J, a s = aOT ⟨s.val, hJ ▸ s.property⟩) →
    (liftOTSim c W₂ S_OT n d () J q a).eval.bind (fun x => PMF.pure (f fun s => x ⟨s.val, hJ.symm ▸
    s.property⟩)) = (S_OT n d qOT aOT).eval.bind (fun x => PMF.pure (f x)) := by
      rintro α J rfl q a f hqq haa
      simp only [liftOTSim, ↓reduceDIte, show q = qOT from funext hqq,
        show a = aOT from funext haa]
  exact hstep _ (subCoalition_refl I) _ _ (fun otV i => ((pushC otV i, vTailCoins b (c n) (Coins₂ n
    d) i.val), ((recv i).fst, (pushR (sc₂ n d) otV i).append (vTailRecv b (c n) (sc₂ n d) i.val
    (recv i).snd.snd)))) (fun s => hq (subI s)) (fun s => ha (subI s))
private theorem eval_batchOTGame_vEnv (b : Bool) (W₂ : WorldFamily (batchOTFamily c OT))
    (setup : ℕ → PMF Desc) (I : Finset (Fin 2)) (S_OT : SimulatorFamily (batchOTFamily c OT) I)
    (Z : Environment (vFam c b OT) I) (n : ℕ) (real : Bool) :
    (if real then (batchOTFamily c OT).realGame W₂ setup I (vEnv c b I Z) n
      else (batchOTFamily c OT).idealGame (fun m _ => BF (c m)) setup I S_OT (vEnv c b I Z) n) =
      (setup n).bind fun d => (Z.choose n d).eval.bind fun ch => (ProbComp.eval (OracleComp.pi
        (vProt b n (c n)).sampleCoins)).bind fun r => (if real then (OT n d).realJoint (W₂ n d)
        (subCoalition refl2 I) (transferQueries n (c n) ch.inputs r)
            else (idealJoint (BF (c n)) (subCoalition refl2 I)
              ((subCoalition_refl I).symm ▸ S_OT n d) (transferQueries n (c n) ch.inputs r)).eval
          ).bind fun otRes => (vDist b n (c n) (liftOTSim c W₂ S_OT n d) I ch.inputs r
            (Z.guess n d ch.state) otRes).eval := by
  cases b
  · exact eval_batchOTGame_oneSidedTransferEnv c OT W₂ setup I S_OT (liftOTSim c W₂ S_OT) Z n real
  · exact eval_batchOTGame_transferEnv c OT W₂ setup I S_OT (liftOTSim c W₂ S_OT) Z n real
private theorem vRealGame_eq (b : Bool) (W₂ : WorldFamily (batchOTFamily c OT)) (setup : ℕ → PMF
    Desc) (I : Finset (Fin 2)) (S_OT : SimulatorFamily (batchOTFamily c OT) I) (Z : Environment
    (vFam c b OT) I) (n : ℕ) : (vFam c b OT).realGame W₂ setup I Z n = (batchOTFamily c
    OT).realGame W₂ setup I (vEnv c b I Z) n := by
  have h := eval_batchOTGame_vEnv c b W₂ setup I S_OT Z n true
  simp only [↓reduceIte, ProtocolFamily.realGame, vFam, Protocol.realJoint_compose_eq_kernelRun,
    pmf_norm] at h ⊢
  rw [h]
  exact pmf_bind_congr fun _ => pmf_bind_congr fun _ => pmf_bind_congr fun _ =>
    kernelRun_vProt_bind b n (c n) _ _ I _
private theorem vHybridGame_eq (b : Bool) (W₂ : WorldFamily (batchOTFamily c OT)) (setup : ℕ → PMF
    Desc) (I : Finset (Fin 2)) (S_OT : SimulatorFamily (batchOTFamily c OT) I) (Z : Environment
    (vFam c b OT) I) (n : ℕ) : (setup n).bind (fun d => (Z.choose n d).eval.bind fun ch => ((vProt
    b n (c n)).realJoint (BW (c n)) I ch.inputs).bind fun r => (composeDistinguisher (vProt b n (c
    n)) (liftOTSim c W₂ S_OT n d) I ch.inputs (Z.guess n d ch.state) r).eval) = (batchOTFamily c
    OT).idealGame (fun m _ => BF (c m)) setup I S_OT (vEnv c b I Z) n := by
  have h := eval_batchOTGame_vEnv c b W₂ setup I S_OT Z n false
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [h]
  refine pmf_bind_congr fun d => pmf_bind_congr fun ch => ?_
  rw [Protocol.bind_realJoint_composeDistinguisher_eq_kernelRun]
  refine pmf_bind_congr fun r => ?_
  simpa only [show BW (c n) () = BF (c n) from rfl, liftOTSim,
    dite_eq_left (subCoalition_refl I)] using kernelRun_vProt_bind b n (c n)
      (fun op J q => (idealJoint (BW (c n) op) J (liftOTSim c W₂ S_OT n d op J) q).eval)
      (liftOTSim c W₂ S_OT n d) I (x := ch.inputs) (r := r) (Z.guess n d ch.state)
private noncomputable def vComposedFullSim (b : Bool) (W₂ : WorldFamily (batchOTFamily c OT))
    (S_OT : SimulatorFamily (batchOTFamily c OT) Finset.univ) :
    SimulatorFamily (vFam c b OT) Finset.univ := fun n d =>
  composeSim (vProt b n (c n)) (vFullSim b n (c n)) (liftOTSim c W₂ S_OT n d)
private theorem isPPT_vFullSim (b : Bool) (W₂ : WorldFamily (batchOTFamily c OT))
    (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    {S_OT : SimulatorFamily (batchOTFamily c OT) Finset.univ}
    (hS_OT : S_OT.IsPPT (batchOTEncoding c encDesc coinsOT recvOT)) :
    (vComposedFullSim c b W₂ S_OT).IsPPT (vEnc c b encDesc coinsOT recvOT) := by
  let E_c := vEnc c (OT := OT) b encDesc coinsOT recvOT
  let E_ot := batchOTEncoding (OT := OT) c encDesc coinsOT recvOT
  let E_x := encSimInput (I := Finset.univ) E_c
  have p1 := fst E_x encBits
  have hn0 := encSimInput_secParam_polyTime (I := Finset.univ) E_c .id'
  have hc' := hc.comp (hn0.comp p1)
  have hfn := encParams_fn_polyTime hc'
  have hg := heff.gb.comp ((hn0.comp p1).prod (hfn.prod (snd E_x encBits)))
  have hx0 := (simIn_pt E_c u0).comp p1
  have hx1 := (simIn_pt E_c u1).comp p1
  have hmo := fullMsgAndOffers_polyTime hg (heff.inLen.comp hfn)
    (encParams_garblerLen_polyTime hc') (encParams_evaluatorLen_polyTime hc' heff.inLen) hx0 hx1
  have hmeq (p : SimInput (vFam c b OT) Finset.univ × List Bool) :=
    fullMsgAndOffers_eq p.fst.secParam (c p.fst.secParam) (p.fst.inputs u0) (p.fst.inputs u1) p.snd
  have hpiIn := partyEnc_univ_polyTime E_ot.input (fun p : SimInput (vFam c b OT) Finset.univ ×
    List Bool => p.fst.secParam) (fun p => p.fst.desc) (fun p => fullOTIn p.snd p.fst.secParam
    (p.fst.inputs u1)) hmo.snd'.fst' hx1 (fun p => (congrArg (Prod.fst ∘ Prod.snd) (hmeq p)).symm)
    fun _ => rfl
  have hpiOut := partyEnc_univ_polyTime E_ot.output (fun p : SimInput (vFam c b OT) Finset.univ ×
    List Bool => p.fst.secParam) (fun p => p.fst.desc) (fun p => fullOTOut p.snd p.fst.secParam
    (p.fst.inputs u1)) (.const ()) hmo.snd'.snd' (fun _ => rfl) fun p => (congrArg (Prod.snd ∘
    Prod.snd) (hmeq p)).symm
  have hOT := hS_OT.preprocess (encSimInput_mk_polyTime E_ot (hn0.comp p1)
    ((encSimInput_desc_polyTime E_c .id').comp p1) hpiIn hpiOut)
  have pf := fst (encProd E_x encBits) (encDPi fun i : U2 => E_ot.view.enc i)
  have hot (j : U2) := (dpi_apply (fun i : U2 => E_ot.view.enc i) j).comp
    (snd (encProd E_x encBits) (encDPi fun i : U2 => E_ot.view.enc i))
  have hb0 := vBuild0_pt b (hx0.comp pf) pf.snd' ((simOut_pt E_c u0).comp pf.fst') (hot u0)
  have hb1 := encComposedEvaluatorView_mk_polyTime (hx1.comp pf) (Scheme.encGarbled_fn_polyTime
    (hg.comp pf)) (hmo.fst'.comp pf) (Scheme.encGarbled_decInfo_polyTime (hg.comp pf))
    (encBatchOTReceiverView_coins_polyTime (hot u1)) (encBatchOTReceiverView_received_polyTime (hot
    u1))
  refine ((isPPTOn_sampleList.preprocess (heff.coins.comp
    (hn0.prod (encParams_fn_polyTime (hc.comp hn0))))).bind_pair
    (hOT.map_pair (dpi_univ_pt (eR := E_c.view.enc) hb0 hb1))).congr fun ⟨n, d, xI, yI⟩ => ?_
  simp only [E_ot, batchOTEncoding, vComposedFullSim, composeSim, vFullSim, pmf_norm]
  refine pmf_bind_congr fun gC => ?_
  rw [eval_expand_vProt c b W₂ S_OT n d _ _ (fullOTIn gC n (xI u1)) (fullOTOut gC n (xI u1))
    (by cases b <;> exact fin2_univ_forall rfl rfl)
    (by cases b <;> exact fin2_univ_forall rfl rfl)]
  simp only [pmf_norm]
  refine pmf_bind_congr fun otV => congrArg PMF.pure (funext (fin2_univ_forall ?_ ?_))
  · have h0 := (enc_recvOT_pull_push c recvOT n d Finset.univ otV 0 (mem_univ 0)).symm
    cases b
    · change _ = composedOneSidedGarblerViewWords c coinsOT recvOT n d _
      simp only [composedOneSidedGarblerViewWords, Schedule.Received.split_append, vBuild0]
      exact congrArg (ComposedOneSidedGarblerView.mk _ _ _) h0
    · change _ = composedGarblerViewWords c coinsOT recvOT n d _
      simp only [composedGarblerViewWords, Schedule.Received.split_append, vBuild0]
      exact congrArg (fun r => ComposedGarblerView.mk _ _ _ r _) h0
  · refine Eq.trans (congrArg (fun l => ComposedEvaluatorView.mk (List.ofFn (xI u1)) (G.gb n (c
      n).fn gC).fn l (G.gb n (c n).fn gC).decInfo (coinsOT.enc 1 (coinsOT.rep n d 1 (otV
      u1).coins)) (recvOT.enc 1 (recvOT.rep n d 1 (otV u1).received))) (congrArg Prod.fst (hmeq
      (⟨n, d, xI, yI⟩, gC)))) ?_
    cases b
    · exact (vEnc_view1_push c (OT := OT) (encDesc := encDesc) false n d (mem_univ 1)
        (xI u1) (garblerMessage G n (c n) (xI u0) gC) otV _ _).symm
    · exact (vEnc_view1_push c (OT := OT) (encDesc := encDesc) true n d (mem_univ 1)
        (xI u1) (garblerMessage G n (c n) (xI u0) gC) otV _ _).symm
private theorem vEmptyUniv_sec (b : Bool) (heff : G.IsEfficient encFn) (hc : ComputableInPolyTime c
    encUnary (encParams encFn)) (W₂ : WorldFamily (batchOTFamily c OT)) (setup : ℕ → PMF Desc) {I :
    Finset (Fin 2)} (hOT : (batchOTFamily c OT).SemiHonestSecure W₂ (fun n _ => BF (c n)) setup I
    (batchOTEncoding c encDesc coinsOT recvOT)) (S_of : SimulatorFamily (batchOTFamily c OT) I →
    SimulatorFamily (vFam c b OT) I) (hS_ppt : ∀ {S_OT}, S_OT.IsPPT (batchOTEncoding c encDesc
    coinsOT recvOT) → (S_of S_OT).IsPPT (vEnc c b encDesc coinsOT recvOT)) (S₁ : (n : ℕ) →
    CoalitionSimulator (vSc b (c n)) (Input (c n)) Coins (fun _ => List Bool) I) (hS₁ : ∀ {n}, 0 <
    n → ∀ x, (idealJoint (vFunc b (c n)) I (S₁ n) x).eval = (vProt b n (c n)).realJoint (BW (c n))
    I x) (hS_c : ∀ {S_OT n d x}, (idealJoint (vFunc b (c n)) I (S_of S_OT n d) x).eval =
    (idealJoint (vFunc b (c n)) I (composeSim (vProt b n (c n)) (S₁ n) (liftOTSim c W₂ S_OT n d))
    x).eval) : (vFam c b OT).SemiHonestSecure W₂ (fun n _ => vFunc b (c n)) setup I (vEnc c b
    encDesc coinsOT recvOT) := by
  obtain ⟨S_OT, hS_OT_ppt, hS_OT_sec⟩ := hOT
  refine ⟨S_of S_OT, hS_ppt hS_OT_ppt, fun Z hZ => negligible_of_eventually_le (hS_OT_sec _
    (b.casesOn (motive := fun b => ∀ {Z : Environment (vFam c b OT) I}, Z.IsPPT (vEnc c b encDesc
    coinsOT recvOT) → (vEnv c b I Z).IsPPT _) (isPPT_oneSidedTransferEnv heff hc)
    (isPPT_transferEnv heff hc) hZ)) ?_⟩
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have hideal : (vFam c b OT).idealGame (fun m _ => vFunc b (c m)) setup I (S_of S_OT) Z n =
      (batchOTFamily c OT).idealGame (fun m _ => BF (c m)) setup I S_OT (vEnv c b I Z) n := by
    rw [← vHybridGame_eq c b W₂ setup I S_OT Z n]
    simp only [ProtocolFamily.idealGame, pmf_norm]
    refine pmf_bind_congr fun d => pmf_bind_congr fun ch => ?_
    rw [hS_c, ← ProbComp.eval_bind (idealJoint _ _ _ _) (Z.guess n d ch.state),
      eval_idealJoint_composeSim_bind, ProbComp.eval_bind, hS₁ hn ch.inputs]
  rw [vRealGame_eq c b W₂ setup I S_OT Z n, hideal]
end SharedOT
section EmptyUnivPublic
variable {encFn : Fn ↪ List Bool} (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct)
  (heff : G.IsEfficient encFn) (c : ℕ → Params G) (hc : ComputableInPolyTime c encUnary (encParams
  encFn)) (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d) ((batchOTSpec (c
  n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d) ((batchOTSpec (c n).evaluatorLen (List
  Bool)).Answer ())) (W₂ : WorldFamily (batchOTFamily c OT)) (setup : ℕ → PMF Desc) (encDesc : Desc
  ↪ List Bool) (coinsOT : PartyEncoding Desc 2 Coins₂) (recvOT : PartyEncoding Desc 2 fun n d i =>
  (sc₂ n d).Received i)
include encFn hproj hcorrect heff c hc OT W₂ setup encDesc coinsOT recvOT

/-- Asymptotic semi-honest security against `∅` for `composedOneSidedFamily G c OT` (#6045, #5293)
over arbitrary `setup : ℕ → PMF Desc` (uniform strict-PPT notion, deterministic `c`). -/
theorem composedOneSidedFamily_semiHonestSecure_empty (hOT : (batchOTFamily c OT).SemiHonestSecure
    W₂ (fun n _ => batchOTFunctionality (c n).evaluatorLen (List Bool)) setup ∅ (batchOTEncoding c
    encDesc coinsOT recvOT)) : (composedOneSidedFamily G c OT).SemiHonestSecure W₂ (fun n _ =>
    oneSidedFunctionality G (c n)) setup ∅ (composedOneSidedEncoding G c encDesc coinsOT recvOT) :=
    vEmptyUniv_sec c false heff hc W₂ setup hOT (fun _ => SimulatorFamily.empty _) (fun _ =>
    SimulatorFamily.isPPT_empty _) (fun _ _ _ => pure fun i => isEmptyElim i) (fun hn =>
    idealJoint_vEmpty false hproj hcorrect hn _) (fun {_ _ _ _} => idealJoint_empty_congr _ _ _ _)

/-- Asymptotic semi-honest security against `∅` for two-output `composedFamily G c OT` (#6045,
#5293) over arbitrary `setup : ℕ → PMF Desc` (uniform strict-PPT notion, deterministic `c`). -/
theorem composedFamily_semiHonestSecure_empty (hOT : (batchOTFamily c OT).SemiHonestSecure W₂ (fun
    n _ => batchOTFunctionality (c n).evaluatorLen (List Bool)) setup ∅ (batchOTEncoding c encDesc
    coinsOT recvOT)) : (composedFamily G c OT).SemiHonestSecure W₂ (fun n _ => functionality G (c
    n)) setup ∅ (composedEncoding G c encDesc coinsOT recvOT) := vEmptyUniv_sec c true heff hc W₂
    setup hOT (fun _ => SimulatorFamily.empty _) (fun _ => SimulatorFamily.isPPT_empty _) (fun _ _
    _ => pure fun i => isEmptyElim i) (fun hn => idealJoint_vEmpty true hproj hcorrect hn _) (fun
    {_ _ _ _} => idealJoint_empty_congr _ _ _ _)

/-- Asymptotic semi-honest security against `Finset.univ` for `composedOneSidedFamily G c OT`
(#6045, #5293) over arbitrary `setup : ℕ → PMF Desc` (uniform strict-PPT, deterministic `c`). -/
theorem composedOneSidedFamily_semiHonestSecure_univ (hOT : (batchOTFamily c OT).SemiHonestSecure
    W₂ (fun n _ => batchOTFunctionality (c n).evaluatorLen (List Bool)) setup Finset.univ
    (batchOTEncoding c encDesc coinsOT recvOT)) : (composedOneSidedFamily G c OT).SemiHonestSecure
    W₂ (fun n _ => oneSidedFunctionality G (c n)) setup Finset.univ (composedOneSidedEncoding G c
    encDesc coinsOT recvOT) := vEmptyUniv_sec c false heff hc W₂ setup hOT (vComposedFullSim c
    false W₂) (isPPT_vFullSim c false W₂ heff hc) (fun n => vFullSim false n (c n)) (fun hn =>
    idealJoint_vFull false hproj hcorrect hn _) rfl

/-- Asymptotic semi-honest security against `Finset.univ` for two-output `composedFamily G c OT`
(#6045, #5293) over arbitrary `setup : ℕ → PMF Desc` (uniform strict-PPT, deterministic `c`). -/
theorem composedFamily_semiHonestSecure_univ (hOT : (batchOTFamily c OT).SemiHonestSecure W₂ (fun n
    _ => batchOTFunctionality (c n).evaluatorLen (List Bool)) setup Finset.univ (batchOTEncoding c
    encDesc coinsOT recvOT)) : (composedFamily G c OT).SemiHonestSecure W₂ (fun n _ =>
    functionality G (c n)) setup Finset.univ (composedEncoding G c encDesc coinsOT recvOT) :=
    vEmptyUniv_sec c true heff hc W₂ setup hOT (vComposedFullSim c true W₂) (isPPT_vFullSim c true
    W₂ heff hc) (fun n => vFullSim true n (c n)) (fun hn => idealJoint_vFull true hproj hcorrect hn
    _) rfl
end EmptyUnivPublic

/-! ### Corrupted evaluator (`{1}`): simulators, reductions, and game equalities -/
section EvalSimDefs
variable (c : ℕ → Params G) {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d)
  ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d) ((batchOTSpec (c
  n).evaluatorLen (List Bool)).Answer ())} (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ) (W₂ :
  WorldFamily (batchOTFamily c OT)) (S_OT : SimulatorFamily (batchOTFamily c OT) {1})

/-- Composed simulator for `{1}` in `composedOneSidedFamily G c OT`: runs
`oneSidedEvaluatorSim G Φ S` and expands the batched-OT round via `composeSim` using `S_OT` (`W₂`
only inhabits the unreachable `J ≠ {1}` fallback of `composeSim`). -/
noncomputable def composedOneSidedEvaluatorSim : SimulatorFamily (composedOneSidedFamily G c OT)
    {1} := fun n d => composeSim (oneSidedProtocol G n (c n)) (oneSidedEvaluatorSim G Φ S n (c n))
    (liftOTSim c W₂ S_OT n d)

/-- Composed simulator for `{1}` in `composedFamily G c OT`: two-output twin of
`composedOneSidedEvaluatorSim`, appending the empty receive record for the return round. -/
noncomputable def composedEvaluatorSim : SimulatorFamily (composedFamily G c OT) {1} := fun n d =>
  composeSim (protocol G n (c n)) (evaluatorSim G Φ S n (c n)) (liftOTSim c W₂ S_OT n d)
end EvalSimDefs

/-- State passed between `choose` and `guess` in `composedOneSidedEvaluatorToPrvSim` and
`composedEvaluatorToPrvSim`: public parameters `d`, environment state, evaluator input bits, and
evaluated output word. -/
structure ComposedReductionState (Desc : Type) where
  /-- The sampled public parameters of the composed protocol family. -/
  desc : Desc
  /-- The outer environment's saved state. -/
  envState : List Bool
  /-- The word of the evaluator's input bits. -/
  evaluatorInput : List Bool
  /-- The evaluated output word on the chosen inputs. -/
  output : List Bool

/-- Encoding of `ComposedReductionState Desc`: all fields framed except the last. -/
enc_structure encComposedReductionState (encDesc : Desc ↪ List Bool) :
    ComposedReductionState Desc where
  desc : encDesc, envState : encBits, evaluatorInput : encBits, output : encBits
section EvalRedDefs
variable (samp : ℕ → ProbComp Desc) (c : ℕ → Params G) {OT : (n : ℕ) → (d : Desc) → Protocol 2
  (spec₂ n d) (sc₂ n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d)
  ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())} (S_OT : SimulatorFamily (batchOTFamily
  c OT) {1})

/-- **Reduction to garbling simulation privacy (`prv.sim`)** for `{1}` in
`composedOneSidedFamily G c OT`: `choose` draws `d ← samp k`, `ch ← Z.choose k d`, saves
`(d, ch.state, x₁, G.ev (c k).fn x)`, and queries `((c k).fn, x)`; `guess` invokes `S_OT k d` on
the garbled tokens and calls `Z.guess` with `oneSidedOutputs st.output`. -/
@[expose] noncomputable def composedOneSidedEvaluatorToPrvSim
    (Z : Environment (composedOneSidedFamily G c OT) {1}) (k : ℕ) :
    PrvSimAdversary Fn (ComposedReductionState Desc) where
  choose _ := do
    let d ← samp k
    let ch ← Z.choose k d
    return (⟨(c k).fn, circuitInput ch.inputs⟩,
      ⟨d, ch.state, List.ofFn (ch.inputs 1), G.ev (c k).fn (circuitInput ch.inputs)⟩)
  guess st V := do
    let ck := c k
    let V' := V.getD ⟨[], [], []⟩
    let tokens := BitString.listRows (G.inLen ck.fn) (V'.input.length / G.inLen ck.fn) V'.input
    let x₁ := BitString.ofList ck.evaluatorLen st.evaluatorInput
    let otV ← S_OT k st.desc (fun s => (mem_singleton.mp s.property).symm ▸ x₁) (fun s =>
      (mem_singleton.mp s.property).symm ▸ fun j => tokens.getD (ck.garblerLen + j) [])
    let view1 : PartyView (Input ck) (Schedule.ComposedCoins (fun _ => Coins₂ k st.desc) Coins
      (oneSidedSchedule ck)) (Schedule.compose (fun _ => sc₂ k st.desc) (oneSidedSchedule ck)) 1 :=
      ⟨x₁, ((), (pushTupleRestrict (.refl _) {1} (fun s => (otV ⟨s.val, mem_subCoalition.mp
      s.property⟩).coins) ⟨1, mem_singleton_self 1⟩, ())), ((fun _ => ⟨V'.fn, tokens.take
      ck.garblerLen, V'.decInfo⟩), (pushScheduleReceivedRestrict (.refl _) {1} (sc₂ k st.desc) (fun
      s => (otV ⟨s.val, mem_subCoalition.mp s.property⟩).received) ⟨1, mem_singleton_self
      1⟩).append ())⟩
    Z.guess k st.desc st.envState (fun i : ({1} : Finset (Fin 2)) =>
      (mem_singleton.mp i.property).symm ▸ view1, oneSidedOutputs st.output)

/-- **Reduction to garbling simulation privacy (`prv.sim`)** for `{1}` in `composedFamily G c OT`:
two-output twin of `composedOneSidedEvaluatorToPrvSim`. -/
@[expose] noncomputable def composedEvaluatorToPrvSim (Z : Environment (composedFamily G c OT) {1})
    (k : ℕ) : PrvSimAdversary Fn (ComposedReductionState Desc) where
  choose _ := do
    let d ← samp k
    let ch ← Z.choose k d
    return (⟨(c k).fn, circuitInput ch.inputs⟩,
      ⟨d, ch.state, List.ofFn (ch.inputs 1), G.ev (c k).fn (circuitInput ch.inputs)⟩)
  guess st V := do
    let ck := c k
    let V' := V.getD ⟨[], [], []⟩
    let tokens := BitString.listRows (G.inLen ck.fn) (V'.input.length / G.inLen ck.fn) V'.input
    let x₁ := BitString.ofList ck.evaluatorLen st.evaluatorInput
    let otV ← S_OT k st.desc (fun s => (mem_singleton.mp s.property).symm ▸ x₁) (fun s =>
      (mem_singleton.mp s.property).symm ▸ fun j => tokens.getD (ck.garblerLen + j) [])
    let view1 : PartyView (Input ck) (Schedule.ComposedCoins (fun _ => Coins₂ k st.desc) Coins
      (schedule ck)) (Schedule.compose (fun _ => sc₂ k st.desc) (schedule ck)) 1 := ⟨x₁, ((),
      (pushTupleRestrict (.refl _) {1} (fun s => (otV ⟨s.val, mem_subCoalition.mp
      s.property⟩).coins) ⟨1, mem_singleton_self 1⟩, ())), ((fun _ => ⟨V'.fn, tokens.take
      ck.garblerLen, V'.decInfo⟩), (pushScheduleReceivedRestrict (.refl _) {1} (sc₂ k st.desc) (fun
      s => (otV ⟨s.val, mem_subCoalition.mp s.property⟩).received) ⟨1, mem_singleton_self
      1⟩).append (fun h => absurd h (by decide), ()))⟩
    Z.guess k st.desc st.envState (fun i : ({1} : Finset (Fin 2)) =>
      (mem_singleton.mp i.property).symm ▸ view1, fun _ => st.output)
end EvalRedDefs
private abbrev defPrv : PrvView := ⟨[], [], []⟩
private abbrev prvRows (ck : Params G) (V : PrvView) : List (List Bool) :=
  BitString.listRows (G.inLen ck.fn) (V.input.length / G.inLen ck.fn) V.input
private def msgLabels (N g : ℕ) (V : PrvView) : List (List Bool) :=
  (BitString.listRows N (V.input.length / N) V.input).take g
private def evalTokens (N g : ℕ) (V : PrvView) : List (List Bool) := (List.range (N - g)).map fun
    j => (BitString.listRows N (V.input.length / N) V.input).getD (g + j) []
private theorem evalTokens_pt {γ : Type} {enc : γ ↪ List Bool} {N g : γ → ℕ} {V : γ → PrvView}
    (hN : ComputableInPolyTime N enc encUnary) (hg : ComputableInPolyTime g enc encUnary) (hV :
    ComputableInPolyTime V enc encPrvView) : ComputableInPolyTime (fun a => evalTokens (N a) (g a)
    (V a)) enc (encList encBits) := by realize_ppt [evalTokens]
private theorem evalTokens_getD_eq (ck : Params G) (V : PrvView) :
    (fun j : Fin ck.evaluatorLen => (evalTokens (G.inLen ck.fn) ck.garblerLen V).getD j []) =
      fun j : Fin ck.evaluatorLen => (prvRows ck V).getD (ck.garblerLen + j.val) [] :=
  funext fun _ => by simp [evalTokens, prvRows, List.getD_eq_getElem?_getD]
private def evalSimView (c : ℕ → Params G) (k : ℕ) (inW : List Bool) (V : PrvView)
    (otR : BatchOTReceiverView) : ComposedEvaluatorView :=
  ⟨inW, V.fn, msgLabels (G.inLen (c k).fn) (c k).garblerLen V, V.decInfo, otR.coins, otR.received⟩
private theorem evalSimView_pt {encFn : Fn ↪ List Bool} {c : ℕ → Params G} {α : Type} {encα : α ↪
    List Bool} {k : α → ℕ} {inW : α → List Bool} {V : α → PrvView} {otR : α → BatchOTReceiverView}
    (hinLen : ComputableInPolyTime G.inLen encFn encUnary) (hc : ComputableInPolyTime c encUnary
    (encParams encFn)) (hk : ComputableInPolyTime k encα encUnary) (hinW : ComputableInPolyTime inW
    encα encBits) (hV : ComputableInPolyTime V encα encPrvView) (hotR : ComputableInPolyTime otR
    encα encBatchOTReceiverView) : ComputableInPolyTime (fun a => evalSimView c (k a) (inW a) (V a)
    (otR a)) encα encComposedEvaluatorView :=
  have hN : ComputableInPolyTime (fun a => G.inLen (c (k a)).fn) encα encUnary :=
    hinLen.comp (encParams_fn_polyTime (hc.comp hk))
  have hg : ComputableInPolyTime (fun a => (c (k a)).garblerLen) encα encUnary :=
    encParams_garblerLen_polyTime (hc.comp hk)
  encComposedEvaluatorView_mk_polyTime hinW (encPrvView_fn_polyTime hV)
    (by realize_ppt [msgLabels]) (encPrvView_decInfo_polyTime hV)
    (encBatchOTReceiverView_coins_polyTime hotR) (encBatchOTReceiverView_received_polyTime hotR)
private abbrev EvalOTArg (Desc : Type) := (ℕ × Desc) × (List Bool × List (List Bool))
private abbrev PrvGuessArg (Desc : Type) := ℕ × ComposedReductionState Desc × Option PrvView
private abbrev encPrvGuessArg (encDesc : Desc ↪ List Bool) :=
  encProd encUnary (encProd (encComposedReductionState encDesc) (encSilentOption encPrvView))
section EvalCore
variable {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool} {Φ : SideInfo Fn Λ} {S : ℕ → PrvSimulator
  Λ} {samp : ℕ → ProbComp Desc} {c : ℕ → Params G} {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n
  d) (sc₂ n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d) ((batchOTSpec
  (c n).evaluatorLen (List Bool)).Answer ())} {W₂ : WorldFamily (batchOTFamily c OT)} {encDesc :
  Desc ↪ List Bool} {coinsOT : PartyEncoding Desc 2 Coins₂} {recvOT : PartyEncoding Desc 2 fun n d
  i => (sc₂ n d).Received i} {S_OT : SimulatorFamily (batchOTFamily c OT) {1}}
private noncomputable abbrev vEvalSim (b : Bool) (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
    (W₂ : WorldFamily (batchOTFamily c OT)) (S_OT : SimulatorFamily (batchOTFamily c OT) {1}) :
    SimulatorFamily (vFam c b OT) {1} :=
  b.casesOn (composedOneSidedEvaluatorSim c Φ S W₂ S_OT) (composedEvaluatorSim c Φ S W₂ S_OT)
private theorem vEvalSim_eq (b : Bool) (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
    (W₂ : WorldFamily (batchOTFamily c OT)) (n : ℕ) (d : Desc) :
    vEvalSim b Φ S W₂ S_OT n d = composeSim (vProt b n (c n)) (fun x y => do
      let V ← S n (y s1) (Φ.phi (c n).fn)
      return singletonView (vViewOfPrv b (c n) (x s1) V)) (liftOTSim c W₂ S_OT n d) := by
        cases b <;> rfl
private noncomputable abbrev vEvalToPrvSim (b : Bool) (samp : ℕ → ProbComp Desc) (S_OT :
    SimulatorFamily (batchOTFamily c OT) {1}) (Z : Environment (vFam c b OT) {1}) (k : ℕ) :
    PrvSimAdversary Fn (ComposedReductionState Desc) := b.casesOn (motive := fun b => Environment
    (vFam c b OT) {1} → _) (fun Z => composedOneSidedEvaluatorToPrvSim samp c S_OT Z k) (fun Z =>
    composedEvaluatorToPrvSim samp c S_OT Z k) Z
private noncomputable abbrev vEvalView1 (b : Bool) (k : ℕ) (d : Desc) (x₁ : BitString (c
    k).evaluatorLen) (V : PrvView) (otV : (s : S1) → OTView (c k) (sc₂ k d) (Coins₂ k d) s.val) :
    PartyView (Input (c k)) (Schedule.ComposedCoins (fun _ => Coins₂ k d) Coins (vSc b (c k)))
    (Schedule.compose (fun _ => sc₂ k d) (vSc b (c k))) 1 := ⟨x₁, ((), (pushC otV s1, vTailCoins b
    (c k) (Coins₂ k d) 1)), ((fun _ => ⟨V.fn, (prvRows (c k) V).take (c k).garblerLen, V.decInfo⟩),
    (pushR (sc₂ k d) otV s1).append (b.casesOn (motive := fun b => Schedule.Received
    (Schedule.compose (fun _ : Unit => sc₂ k d) (vTail b (c k))) 1) () (fun h => absurd h
    (by decide), ())))⟩
private theorem vEvalToPrvSim_choose (b : Bool) (samp : ℕ → ProbComp Desc) (Z : Environment (vFam c
    b OT) {1}) (k : ℕ) : (vEvalToPrvSim b samp S_OT Z k).choose () = (do
      let d ← samp k
      let ch ← Z.choose k d
      return (⟨(c k).fn, circuitInput ch.inputs⟩, ⟨d, ch.state, List.ofFn (ch.inputs 1), G.ev (c
        k).fn (circuitInput ch.inputs)⟩)) := by cases b <;> rfl
private theorem vEvalToPrvSim_guess (b : Bool) (samp : ℕ → ProbComp Desc) (Z : Environment (vFam c
    b OT) {1}) (k : ℕ) (st : ComposedReductionState Desc) (V : Option PrvView) : (vEvalToPrvSim b
    samp S_OT Z k).guess st V = (do
      let V' := V.getD defPrv
      let x₁ := BitString.ofList (c k).evaluatorLen st.evaluatorInput
      let otV ← S_OT k st.desc (fun s => m1 s ▸ x₁)
        (fun s => m1 s ▸ fun j => (prvRows (c k) V').getD ((c k).garblerLen + j) [])
      Z.guess k st.desc st.envState (fun i : S1 => m1 i ▸ vEvalView1 b k st.desc x₁ V' otV, vOuts b
        st.output)) := by cases b <;> rfl
private theorem vEnc_vEvalView1 (b : Bool) (k : ℕ) (d : Desc) (x₁ : BitString (c k).evaluatorLen)
    (V : PrvView) (otV : (s : S1) → OTView (c k) (sc₂ k d) (Coins₂ k d) s.val) : (fun i : S1 => m1
    i ▸ evalSimView c k (List.ofFn x₁) V (otRRep c coinsOT recvOT k d (otV s1))) = fun i : S1 =>
    (vEnc c (OT := OT) b encDesc coinsOT recvOT).view.rep k d i (m1 i ▸ vEvalView1 b k d x₁ V
    otV) := funext (fin2_s1_forall (by
    dsimp only [s1, m1, evalSimView, msgLabels, otRRep, vEvalView1]
    exact (vEnc_view1_push c (OT := OT) (encDesc := encDesc) (coinsOT := coinsOT)
      (recvOT := recvOT) b k d (mem_singleton_self 1) x₁
      ⟨V.fn, (prvRows (c k) V).take (c k).garblerLen, V.decInfo⟩ otV _ _).symm))
private theorem isPPTOn_evalOTView (hinLen : ComputableInPolyTime G.inLen encFn encUnary) (hc :
    ComputableInPolyTime c encUnary (encParams encFn)) (hS_OT : S_OT.IsPPT (batchOTEncoding c
    encDesc coinsOT recvOT)) : IsPPTOn (encProd (encProd encUnary encDesc) (encProd encBits
    (encList encBits))) encBatchOTReceiverView fun ((n, d), (w, toks)) => do
        let otV ← S_OT n d (fun s => m1 s ▸ BitString.ofList (c n).evaluatorLen w)
          (fun s => m1 s ▸ fun j => toks.getD j [])
        return otRRep c coinsOT recvOT n d (otV s1) := by
  let E_in := encProd (encProd encUnary encDesc) (encProd encBits (encList encBits))
  let E_ot := batchOTEncoding (OT := OT) c encDesc coinsOT recvOT
  have hn : ComputableInPolyTime (fun p : EvalOTArg Desc => p.fst.fst) E_in encUnary := by polytime
  have hd : ComputableInPolyTime (fun p : EvalOTArg Desc => p.fst.snd) E_in encDesc := by polytime
  have hel : ComputableInPolyTime (fun p : EvalOTArg Desc => (c p.fst.fst).evaluatorLen) E_in
      encUnary := encParams_evaluatorLen_polyTime (hc.comp hn) hinLen
  have hbits := ofFn_ofList_polyTime hel (snd (encProd encUnary encDesc) _).fst'
  have hpad : ComputableInPolyTime (fun p : EvalOTArg Desc =>
      (List.range (c p.fst.fst).evaluatorLen).map fun j => p.snd.snd.getD j []) E_in
      (encList encBits) := by realize_ppt
  have hpiIn : ComputableInPolyTime (fun p : EvalOTArg Desc => E_ot.input.encCoalition p.fst.fst
      p.fst.snd {1} (fun s => m1 s ▸ BitString.ofList (c p.fst.fst).evaluatorLen p.snd.fst)) E_in
      encBits := (dpi_s1_pt (eR := E_ot.input.enc) hbits).encoding_comp.of_enc_eq fun p => by
    change encBits (encDPi (fun i : S1 => E_ot.input.enc i.val) fun i => E_ot.input.rep p.fst.fst
      p.fst.snd i.val (m1 i ▸ BitString.ofList (c p.fst.fst).evaluatorLen p.snd.fst)) = _
    exact congrArg (fun f => encBits (encDPi (fun i : S1 => E_ot.input.enc i.val) f))
      (funext (fin2_s1_forall rfl))
  have hpiOut : ComputableInPolyTime (fun p : EvalOTArg Desc => E_ot.output.encCoalition p.fst.fst
      p.fst.snd {1} (fun s => m1 s ▸ fun j => p.snd.snd.getD j [])) E_in encBits :=
    (dpi_s1_pt (eR := E_ot.output.enc) hpad).encoding_comp.of_enc_eq fun p => by
      change encBits (encDPi (fun i : S1 => E_ot.output.enc i.val) fun i => E_ot.output.rep
        p.fst.fst p.fst.snd i.val (m1 i ▸ fun j => p.snd.snd.getD j [])) = _
      exact congrArg (fun f => encBits (encDPi (fun i : S1 => E_ot.output.enc i.val) f))
        (funext (fin2_s1_forall (by
          change List.ofFn _ = _
          exact List.ext_getElem (by simp) fun _ _ _ => by simp [List.getD_eq_getElem?_getD])))
  exact ((hS_OT.preprocess (encSimInput_mk_polyTime E_ot hn hd hpiIn hpiOut)).map
    (dpi_apply (fun i : S1 => E_ot.view.enc i) s1)).congr fun ((n, d), (w, toks)) => by
      simp only [E_ot, batchOTEncoding, pmf_norm, ← PMF.bind_pure_comp]
      symm
      exact ProbComp.eval_bind (S_OT n d _ _) fun otV =>
        pure (otRRep c coinsOT recvOT n d (otV s1))
private theorem isPPT_vEvalSim (b : Bool) (hinLen : ComputableInPolyTime G.inLen encFn encUnary)
    (hΦ : ComputableInPolyTime Φ.phi encFn encΛ) (hS : IsPPTOn (encProd encUnary (encProd encBits
    encΛ)) encPrvView (fun (k, y, φ) => S k y φ)) (hc : ComputableInPolyTime c encUnary (encParams
    encFn)) (hS_OT : S_OT.IsPPT (batchOTEncoding c encDesc coinsOT recvOT)) : (vEvalSim b Φ S W₂
    S_OT).IsPPT (vEnc c b encDesc coinsOT recvOT) := by
  let E_c := vEnc c (OT := OT) b encDesc coinsOT recvOT
  let E_x := encSimInput (I := {1}) E_c
  have px := fst E_x encPrvView
  have pf := fst (encProd E_x encPrvView) encBatchOTReceiverView
  have hk := encSimInput_secParam_polyTime (I := {1}) E_c .id'
  have hcV := hc.comp (hk.comp px)
  have hS_step := hS.preprocess
    (hk.prod ((simOut_pt E_c s1).prod (hΦ.comp (encParams_fn_polyTime (hc.comp hk)))))
  have hOT_step := (isPPTOn_evalOTView hinLen hc hS_OT).preprocess
    (((hk.comp px).prod ((encSimInput_desc_polyTime (I := {1}) E_c .id').comp px)).prod
      (((simIn_pt E_c s1).comp px).prod (evalTokens_pt (hinLen.comp (encParams_fn_polyTime hcV))
        (encParams_garblerLen_polyTime hcV) (snd E_x encPrvView))))
  have hview := evalSimView_pt hinLen hc (hk.comp pf.fst') ((simIn_pt E_c s1).comp pf.fst')
    pf.snd' (snd (encProd E_x encPrvView) encBatchOTReceiverView)
  refine (hS_step.bind_pair (hOT_step.map_pair
    (dpi_s1_pt (eR := E_c.view.enc) hview))).congr fun ⟨n, d, xI, yI⟩ => ?_
  rw [vEvalSim_eq]
  simp only [composeSim, pmf_norm, Function.comp_def]
  refine pmf_bind_congr fun V => ?_
  rw [eval_expand_vProt c b W₂ S_OT n d _ _ (fun s => m1 s ▸ xI s1) (fun s => m1 s ▸ fun j =>
    (prvRows (c n) V).getD ((c n).garblerLen + j) []) (by cases b <;> exact fin2_s1_forall rfl)
    (by cases b <;> exact fin2_s1_forall rfl), evalTokens_getD_eq (c n) V]
  simp only [show BitString.ofList (c n).evaluatorLen (E_c.input.rep n d 1 (xI s1)) = xI s1 from
    BitString.ofList_ofFn _, pmf_norm]
  refine pmf_bind_congr fun otV => congrArg PMF.pure (funext (fin2_s1_forall ?_))
  cases b
  · exact congrFun (vEnc_vEvalView1 (OT := OT) (encDesc := encDesc) (coinsOT := coinsOT)
      (recvOT := recvOT) false n d (xI s1) V otV) s1
  · exact congrFun (vEnc_vEvalView1 (OT := OT) (encDesc := encDesc) (coinsOT := coinsOT)
      (recvOT := recvOT) true n d (xI s1) V otV) s1
private theorem isPPT_vEvalToPrvSim_choose (b : Bool) {Z : Environment (vFam c b OT) {1}} (hev :
    ComputableInPolyTime (fun (f, x) => G.ev f x) (encProd encFn encBits) encBits) (hc :
    ComputableInPolyTime c encUnary (encParams encFn)) (hsamp : IsPPTOn encUnary encDesc samp)
    (hZ : Z.IsPPT (vEnc c b encDesc coinsOT recvOT)) : IsPPTOn (encProd encUnary encUnit) (encProd
    (encQuery Fn encFn) (encComposedReductionState encDesc)) (fun (k, q) => (vEvalToPrvSim b samp
    S_OT Z k).choose q) := by
  let E_c := vEnc c (OT := OT) b encDesc coinsOT recvOT
  let E₁ := encProd (encProd encUnary encUnit) encDesc
  let E_dp := encProd (encDPi E_c.input.enc) encBits
  have pf := fst E₁ E_dp
  have ps := snd E₁ E_dp
  have hfn := encParams_fn_polyTime (hc.comp pf.fst'.fst')
  have hx1 := (dpi_apply E_c.input.enc 1).comp ps.fst'
  have hxx := bitsAppend ((dpi_apply E_c.input.enc 0).comp ps.fst') hx1
  have hfin := (encQuery_mk_polyTime Fn encFn hfn hxx).prod
    (encComposedReductionState_mk_polyTime encDesc pf.snd' ps.snd' hx1 (hev.comp (hfn.prod hxx)))
  refine ((hsamp.preprocess (fst encUnary encUnit)).bind_pair ((hZ.choose.preprocess ((fst (encProd
    encUnary encUnit) encDesc).fst'.prod (snd _ encDesc))).map_pair hfin)).congr fun (k, ()) => ?_
  dsimp only
  rw [vEvalToPrvSim_choose]
  simp only [circuitInput, pmf_norm]
  rfl
private theorem isPPT_vEvalToPrvSim_guess (b : Bool) {Z : Environment (vFam c b OT) {1}} (hinLen :
    ComputableInPolyTime G.inLen encFn encUnary) (hc : ComputableInPolyTime c encUnary (encParams
    encFn)) (hS_OT : S_OT.IsPPT (batchOTEncoding c encDesc coinsOT recvOT)) (hZ : Z.IsPPT (vEnc c b
    encDesc coinsOT recvOT)) : IsPPTOn (encPrvGuessArg encDesc) encBool (fun (k, st, v) =>
    (vEvalToPrvSim b samp S_OT Z k).guess st v) := by
  let E_c := vEnc c (OT := OT) b encDesc coinsOT recvOT
  let E_sv := encProd (encComposedReductionState encDesc) (encSilentOption encPrvView)
  have pf := fst (encPrvGuessArg encDesc) encBatchOTReceiverView
  have hk := fst encUnary E_sv
  have hst := (snd encUnary E_sv).fst'
  have hV := (ComputableInDegree.optionGetD encPrvView defPrv).computableInPolyTime.comp
    (snd encUnary E_sv).snd'
  have hOT_step := (isPPTOn_evalOTView hinLen hc hS_OT).preprocess
    ((hk.prod (encComposedReductionState_desc_polyTime encDesc hst)).prod
      ((encComposedReductionState_evaluatorInput_polyTime encDesc hst).prod
        (evalTokens_pt (hinLen.comp (encParams_fn_polyTime (hc.comp hk)))
          (encParams_garblerLen_polyTime (hc.comp hk)) hV)))
  obtain ⟨W, hW, hWeq⟩ := hZ.guess.exists_bool_factor (encGuessInput_apply (I := {1}) E_c)
  have hstf := hst.comp pf
  have houtW := encComposedReductionState_output_polyTime encDesc hstf
  have hout0 : ComputableInPolyTime (fun p : PrvGuessArg Desc × BatchOTReceiverView =>
      vOuts b p.fst.snd.fst.output 0) (encProd (encPrvGuessArg encDesc) encBatchOTReceiverView)
      encBits := b.casesOn (motive := fun b => ComputableInPolyTime (fun p : PrvGuessArg Desc ×
        BatchOTReceiverView => vOuts b p.fst.snd.fst.output 0) _ encBits) (.const []) houtW
  have hout := (dpi (enc := E_c.output.enc) (values := fun (p : PrvGuessArg Desc ×
      BatchOTReceiverView) j => vOuts b p.fst.snd.fst.output j)
    (fin2_forall hout0 (by cases b <;> exact houtW))).encoding_comp
  have hhv := (dpi_s1_pt (eR := E_c.view.enc) (evalSimView_pt hinLen hc (hk.comp pf)
    (ofFn_ofList_polyTime (encParams_evaluatorLen_polyTime (hc.comp (hk.comp pf)) hinLen)
      (encComposedReductionState_evaluatorInput_polyTime encDesc hstf))
    (hV.comp pf) (snd _ _))).encoding_comp
  refine (hOT_step.bind_pair (hW.preprocess ((hk.comp pf).prod
    ((encComposedReductionState_desc_polyTime encDesc hstf).prod
      ((encComposedReductionState_envState_polyTime encDesc hstf).prod
        (hhv.prod hout)))))).congr fun (k, st, V) => ?_
  dsimp only
  rw [vEvalToPrvSim_guess]
  simp only [pmf_norm, Function.comp_def, evalTokens_getD_eq (c k) (V.getD defPrv)]
  refine pmf_bind_congr fun otV => congrArg ProbComp.eval ?_
  rw [hWeq ⟨k, st.desc, st.envState, fun i : S1 => m1 i ▸ vEvalView1 b k st.desc (BitString.ofList
    (c k).evaluatorLen st.evaluatorInput) (V.getD defPrv) otV, vOuts b st.output⟩]
  exact congrArg (fun f => W (k, st.desc, st.envState, encDPi (fun i : S1 => E_c.view.enc i.val) f,
    encDPi E_c.output.enc (vOuts b st.output))) (vEnc_vEvalView1 (OT := OT) (encDesc := encDesc) b
      k st.desc (BitString.ofList (c k).evaluatorLen st.evaluatorInput) (V.getD defPrv) otV)
private theorem eval_prvSimExperiment_v (b : Bool) (hproj : G.encode = projectiveEncode)
    (hcorrect : G.Correct) {n : ℕ} (hn : 0 < n) (samp : ℕ → ProbComp Desc) (W₂ : WorldFamily
    (batchOTFamily c OT)) (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ) (Z : Environment (vFam c b
    OT) {1}) (w : Bool) : (prvSimExperiment G Φ n (S n) (vEvalToPrvSim b samp S_OT Z n) w).eval =
      if w then (batchOTFamily c OT).idealGame (fun m _ => BF (c m)) (fun m => (samp m).eval) {1}
          S_OT (vEnv c b {1} Z) n
      else (vFam c b OT).idealGame (fun m _ => vFunc b (c m)) (fun m => (samp m).eval) {1}
          (vEvalSim b Φ S W₂ S_OT) Z n := by
  have hguess : ∀ d (xI : (i : Fin 2) → Input (c n) i) zSt V out,
      ((vEvalToPrvSim b samp S_OT Z n).guess ⟨d, zSt, List.ofFn (xI 1), out⟩ (some V)).eval =
      (composeDistinguisher (vProt b n (c n)) (liftOTSim c W₂ S_OT n d) {1} xI
        (Z.guess n d zSt) (singletonView (vViewOfPrv b (c n) (xI 1) V), vOuts b out)).eval := by
    intro d xI zSt V out
    rw [vEvalToPrvSim_guess]
    simp only [composeDistinguisher, Option.getD_some, ProbComp.eval_bind]
    rw [show BitString.ofList (c n).evaluatorLen (List.ofFn (xI 1)) = xI 1 from
      BitString.ofList_ofFn _, eval_expand_vProt c b W₂ S_OT n d _ _ (fun s => m1 s ▸ xI 1) (fun
      s => m1 s ▸ fun j => (prvRows (c n) V).getD ((c n).garblerLen + j) [])
      (by cases b <;> exact fin2_s1_forall rfl) (by cases b <;> exact fin2_s1_forall rfl)]
    simp only [pmf_norm]
    refine pmf_bind_congr fun _ => congrArg (fun f => (Z.guess n d zSt (f, vOuts b out)).eval)
      (funext (fin2_s1_forall ?_))
    cases b <;> rfl
  cases w
  · have hout1 : ∀ y, vOuts b y 1 = y := fun _ => by cases b <;> rfl
    simp only [Bool.false_eq_true, ↓reduceIte, prvSimExperiment, vEvalToPrvSim_choose,
      ProtocolFamily.idealGame, length_circuitInput, pmf_norm]
    refine pmf_bind_congr fun d => pmf_bind_congr fun ch => ?_
    rw [vEvalSim_eq, ← ProbComp.eval_bind (idealJoint _ _ _ _) (Z.guess n d ch.state),
      eval_idealJoint_composeSim_bind, ProbComp.eval_bind, vFunc_eq]
    simp only [idealJoint, Functionality.ofDeterministic, Finset.restrict, hout1, pmf_norm]
    exact pmf_bind_congr fun V => hguess d ch.inputs ch.state V _
  · have hrealJ : ∀ x, (vProt b n (c n)).realJoint (BW (c n)) {1} x = (BitString.uniformList
      (G.coins n (c n).fn)).map fun coins => (singletonView (vViewOfPrv b (c n) (x 1) ⟨(G.gb n (c
      n).fn coins).fn, G.encode (G.gb n (c n).fn coins).encInfo (circuitInput x), (G.gb n (c n).fn
      coins).decInfo⟩), vOuts b (runOutput G n (c n) x coins)) := fun x => by
      cases b
      · simp only [vProt, vViewOfPrv, vOuts, realJoint_oneSided_evaluator,
          oneSidedViewOfPrvView_gb hproj]
      · simp only [vProt, vViewOfPrv, vOuts, realJoint_evaluator, viewOfPrvView_gb hproj]
    simp only [↓reduceIte, ← vHybridGame_eq c b W₂ (fun m => (samp m).eval) {1} S_OT Z n,
      prvSimExperiment, vEvalToPrvSim_choose, length_circuitInput, Scheme.prvView, Scheme.garble,
      BitString.eval_sampleList, hrealJ, pmf_norm]
    refine pmf_bind_congr fun d => pmf_bind_congr fun ch =>
      bind_congr_on_support _ _ _ fun coins hcoins => ?_
    rw [runOutput_eq hproj hcorrect hn (c n) ch.inputs
      (BitString.mem_support_uniformList_iff.mp hcoins)]
    exact hguess d ch.inputs ch.state _ _
private theorem vEval_negl (b : Bool) (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct)
    (W₂ : WorldFamily (batchOTFamily c OT)) (samp : ℕ → ProbComp Desc) (Φ : SideInfo Fn Λ) (S : ℕ →
    PrvSimulator Λ) (Z : Environment (vFam c b OT) {1}) (hOT : Negligible fun n => Game.advantage
    ((batchOTFamily c OT).realGame W₂ (fun m => (samp m).eval) {1} (vEnv c b {1} Z) n)
    ((batchOTFamily c OT).idealGame (fun m _ => BF (c m)) (fun m => (samp m).eval) {1} S_OT (vEnv c
    b {1} Z) n)) (hPrv : Negligible fun n => prvSimAdvantage G Φ n (S n) (vEvalToPrvSim b samp S_OT
    Z n)) : Negligible fun n => Game.advantage ((vFam c b OT).realGame W₂ (fun m => (samp m).eval)
    {1} Z n) ((vFam c b OT).idealGame (fun m _ => vFunc b (c m)) (fun m => (samp m).eval) {1}
    (vEvalSim b Φ S W₂ S_OT) Z n) := by
  refine negligible_of_eventually_le (hOT.add hPrv) ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  dsimp only [Pi.add_apply]
  unfold prvSimAdvantage Experiment.advantage
  have ht := eval_prvSimExperiment_v b hproj hcorrect hn samp W₂ Φ S (S_OT := S_OT) Z true
  have hf := eval_prvSimExperiment_v b hproj hcorrect hn samp W₂ Φ S (S_OT := S_OT) Z false
  simp only [↓reduceIte, Bool.false_eq_true] at ht hf
  rw [vRealGame_eq c b W₂ _ {1} S_OT Z n, ← ht, ← hf]
  simpa only [Game.advantage_comm (prvSimExperiment _ _ _ _ _ true).eval] using
    Game.advantage_triangle ((batchOTFamily c OT).realGame W₂ (fun m => (samp m).eval) {1} (vEnv c
    b {1} Z) n) (prvSimExperiment G Φ n (S n) (vEvalToPrvSim b samp S_OT Z n) true).eval
    (prvSimExperiment G Φ n (S n) (vEvalToPrvSim b samp S_OT Z n) false).eval

/-- **The composed one-sided evaluator simulator is uniform strict PPT** for
`composedOneSidedEncoding` under polynomial-time `G.inLen`, `Φ.phi`, `c` and uniform strict-PPT
`S`, `S_OT`. -/
theorem isPPT_composedOneSidedEvaluatorSim (hinLen : ComputableInPolyTime G.inLen encFn encUnary)
    (hΦ : ComputableInPolyTime Φ.phi encFn encΛ) (hS : IsPPTOn (encProd encUnary (encProd encBits
    encΛ)) encPrvView (fun (k, y, φ) => S k y φ)) (hc : ComputableInPolyTime c encUnary (encParams
    encFn)) (hS_OT : S_OT.IsPPT (batchOTEncoding c encDesc coinsOT recvOT)) :
    (composedOneSidedEvaluatorSim c Φ S W₂ S_OT).IsPPT (composedOneSidedEncoding G c encDesc
    coinsOT recvOT) := isPPT_vEvalSim false hinLen hΦ hS hc hS_OT

/-- **The composed two-output evaluator simulator is uniform strict PPT** for `composedEncoding`
under polynomial-time `G.inLen`, `Φ.phi`, `c` and uniform strict-PPT `S`, `S_OT`. -/
theorem isPPT_composedEvaluatorSim (hinLen : ComputableInPolyTime G.inLen encFn encUnary) (hΦ :
    ComputableInPolyTime Φ.phi encFn encΛ) (hS : IsPPTOn (encProd encUnary (encProd encBits encΛ))
    encPrvView (fun (k, y, φ) => S k y φ)) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hS_OT : S_OT.IsPPT (batchOTEncoding c encDesc coinsOT recvOT)) : (composedEvaluatorSim c Φ S
    W₂ S_OT).IsPPT (composedEncoding G c encDesc coinsOT recvOT) := isPPT_vEvalSim true hinLen hΦ
    hS hc hS_OT

/-- **The one-sided evaluator reduction is uniform strict PPT** under polynomial-time `G.inLen`,
`G.ev`, `c` and uniform strict-PPT `samp`, `S_OT`, `Z`. -/
theorem isPPT_composedOneSidedEvaluatorToPrvSim {Z : Environment (composedOneSidedFamily G c OT)
    {1}} (hinLen : ComputableInPolyTime G.inLen encFn encUnary) (hev : ComputableInPolyTime (fun
    (f, x) => G.ev f x) (encProd encFn encBits) encBits) (hc : ComputableInPolyTime c encUnary
    (encParams encFn)) (hsamp : IsPPTOn encUnary encDesc samp) (hS_OT : S_OT.IsPPT (batchOTEncoding
    c encDesc coinsOT recvOT)) (hZ : Z.IsPPT (composedOneSidedEncoding G c encDesc coinsOT
    recvOT)) : TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encPrvView) encBool
    (encComposedReductionState encDesc) (composedOneSidedEvaluatorToPrvSim samp c S_OT Z) :=
    ⟨isPPT_vEvalToPrvSim_choose false hev hc hsamp hZ, isPPT_vEvalToPrvSim_guess false hinLen hc
    hS_OT hZ⟩

/-- **The two-output evaluator reduction is uniform strict PPT** under polynomial-time `G.inLen`,
`G.ev`, `c` and uniform strict-PPT `samp`, `S_OT`, `Z`. -/
theorem isPPT_composedEvaluatorToPrvSim {Z : Environment (composedFamily G c OT) {1}} (hinLen :
    ComputableInPolyTime G.inLen encFn encUnary) (hev : ComputableInPolyTime (fun (f, x) => G.ev f
    x) (encProd encFn encBits) encBits) (hc : ComputableInPolyTime c encUnary (encParams encFn))
    (hsamp : IsPPTOn encUnary encDesc samp) (hS_OT : S_OT.IsPPT (batchOTEncoding c encDesc coinsOT
    recvOT)) (hZ : Z.IsPPT (composedEncoding G c encDesc coinsOT recvOT)) : TwoStage.IsPPT encUnit
    (encQuery Fn encFn) (encSilentOption encPrvView) encBool (encComposedReductionState encDesc)
    (composedEvaluatorToPrvSim samp c S_OT Z) := ⟨isPPT_vEvalToPrvSim_choose true hev hc hsamp hZ,
    isPPT_vEvalToPrvSim_guess true hinLen hc hS_OT hZ⟩
end EvalCore
section EvalGameEq
variable (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct) {n : ℕ} (hn : 0 < n) (samp :
  ℕ → ProbComp Desc) (c : ℕ → Params G) {OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n
  d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d) ((batchOTSpec (c
  n).evaluatorLen (List Bool)).Answer ())} (W₂ : WorldFamily (batchOTFamily c OT)) (Φ : SideInfo Fn
  Λ) (S : ℕ → PrvSimulator Λ) (S_OT : SimulatorFamily (batchOTFamily c OT) {1})
include hproj hcorrect hn samp c W₂ Φ S S_OT

/-- **Exact two-world (`b : Bool`) game equality for `composedOneSidedEvaluatorToPrvSim`**
(`0 < n`): `b = true` equals the `S_OT`-simulated `batchOTFamily` ideal game of
`oneSidedTransferEnv`, and `b = false` equals the composed ideal game of
`composedOneSidedEvaluatorSim`. -/
theorem eval_prvSimExperiment_composedOneSidedEvaluatorToPrvSim (Z : Environment
    (composedOneSidedFamily G c OT) {1}) (b : Bool) : ProbComp.eval (prvSimExperiment G Φ n (S n)
    (composedOneSidedEvaluatorToPrvSim samp c S_OT Z n) b) =
      if b then (batchOTFamily c OT).idealGame
          (fun m _ => batchOTFunctionality (c m).evaluatorLen (List Bool))
          (fun m => ProbComp.eval (samp m)) {1} S_OT (oneSidedTransferEnv G c OT {1} Z) n
      else (composedOneSidedFamily G c OT).idealGame (fun m _ => oneSidedFunctionality G (c m))
        (fun m => ProbComp.eval (samp m)) {1} (composedOneSidedEvaluatorSim c Φ S W₂ S_OT) Z n :=
  eval_prvSimExperiment_v false hproj hcorrect hn samp W₂ Φ S Z b

/-- **Exact two-world (`b : Bool`) game equality for `composedEvaluatorToPrvSim`**: two-output twin
of `eval_prvSimExperiment_composedOneSidedEvaluatorToPrvSim`. -/
theorem eval_prvSimExperiment_composedEvaluatorToPrvSim
    (Z : Environment (composedFamily G c OT) {1}) (b : Bool) :
    ProbComp.eval (prvSimExperiment G Φ n (S n) (composedEvaluatorToPrvSim samp c S_OT Z n) b) =
      if b then (batchOTFamily c OT).idealGame (fun m _ => batchOTFunctionality (c m).evaluatorLen
        (List Bool)) (fun m => ProbComp.eval (samp m)) {1} S_OT (transferEnv G c OT {1} Z) n
      else (composedFamily G c OT).idealGame (fun m _ => functionality G (c m))
          (fun m => ProbComp.eval (samp m)) {1} (composedEvaluatorSim c Φ S W₂ S_OT) Z n :=
  eval_prvSimExperiment_v true hproj hcorrect hn samp W₂ Φ S Z b
end EvalGameEq
end Cslib.Crypto.Protocols.MPC.Yao

/-! ### Asymptotic modular composition theorems and instances -/

namespace Cslib.Crypto.Garbling
open Probability Protocols.MPC Protocols.MPC.Yao Turing.MultiTapeTM
variable {Fn Λ : Type} {G : Scheme Fn} {Desc : Type} {spec₂ : ℕ → Desc → MultiOracleSpec} {sc₂ :
  (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)} {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}
private theorem fin2_finset_cases :
    ∀ J : Finset (Fin 2), J = ∅ ∨ J = {0} ∨ J = {1} ∨ J = Finset.univ := by decide
section GarblingUnivSec
variable {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool} {Φ : SideInfo Fn Λ} (hG :
  G.PrvSimSecureUniversal Φ encFn encΛ) (heff : G.IsEfficient encFn) (hproj : G.encode =
  projectiveEncode) (hcorrect : G.Correct) (hΦ : ComputableInPolyTime Φ.phi encFn encΛ) (c : ℕ →
  Params G) (hc : ComputableInPolyTime c encUnary (encParams encFn)) (OT : (n : ℕ) → (d : Desc) →
  Protocol 2 (spec₂ n d) (sc₂ n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂
  n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Answer ())) (W₂ : WorldFamily (batchOTFamily c
  OT)) (samp : ℕ → ProbComp Desc) (encDesc : Desc ↪ List Bool) (hsamp : IsPPTOn encUnary encDesc
  samp) (coinsOT : PartyEncoding Desc 2 Coins₂) (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n
  d).Received i)
include hG heff hproj hcorrect hΦ c hc OT W₂ samp encDesc hsamp coinsOT recvOT

/-- Step towards Theorem 7 of [LindellPinkas2009] (ePrint 2004/175, §4.2, p. 15) and Theorem 14 of
[BellareHoangRogaway2012] (§7.1, p. 35) for `{1}` in `composedOneSidedFamily G c OT` (#6045,
#5293), under novel `Scheme.PrvSimSecureUniversal`, uniform strict-PPT `samp`, and
`ProtocolFamily.SemiHonestSecure` of `batchOTFamily`. -/
theorem Scheme.PrvSimSecureUniversal.composedOneSidedFamily_semiHonestSecure_evaluator (hOT :
    (batchOTFamily c OT).SemiHonestSecure W₂ (fun n _ => batchOTFunctionality (c n).evaluatorLen
    (List Bool)) (fun n => ProbComp.eval (samp n)) {1} (batchOTEncoding c encDesc coinsOT
    recvOT)) : (composedOneSidedFamily G c OT).SemiHonestSecure W₂ (fun n _ =>
    oneSidedFunctionality G (c n)) (fun n => ProbComp.eval (samp n)) {1} (composedOneSidedEncoding
    G c encDesc coinsOT recvOT) :=
  let ⟨S, hSp, hSs⟩ := hG
  let ⟨S_OT, hOp, hOs⟩ := hOT
  ⟨composedOneSidedEvaluatorSim c Φ S W₂ S_OT, isPPT_composedOneSidedEvaluatorSim heff.inLen hΦ hSp
    hc hOp, fun Z hZ => vEval_negl false hproj hcorrect W₂ samp Φ S Z (hOs _
    (isPPT_oneSidedTransferEnv heff hc hZ)) (hSs _ (encComposedReductionState encDesc) _
    (isPPT_composedOneSidedEvaluatorToPrvSim heff.inLen heff.ev hc hsamp hOp hZ))⟩

/-- Step towards Theorem 7 of [LindellPinkas2009] (ePrint 2004/175, §4.2, p. 15) for `{1}` in
`composedFamily G c OT` (#6045, #5293), under novel `Scheme.PrvSimSecureUniversal`, uniform
strict-PPT `samp`, and `ProtocolFamily.SemiHonestSecure` of `batchOTFamily`. -/
theorem Scheme.PrvSimSecureUniversal.composedFamily_semiHonestSecure_evaluator (hOT :
    (batchOTFamily c OT).SemiHonestSecure W₂ (fun n _ => batchOTFunctionality (c n).evaluatorLen
    (List Bool)) (fun n => ProbComp.eval (samp n)) {1} (batchOTEncoding c encDesc coinsOT
    recvOT)) : (composedFamily G c OT).SemiHonestSecure W₂ (fun n _ => functionality G (c n)) (fun
    n => ProbComp.eval (samp n)) {1} (composedEncoding G c encDesc coinsOT recvOT) :=
  let ⟨S, hSp, hSs⟩ := hG
  let ⟨S_OT, hOp, hOs⟩ := hOT
  ⟨composedEvaluatorSim c Φ S W₂ S_OT, isPPT_composedEvaluatorSim heff.inLen hΦ hSp hc hOp,
    fun Z hZ => vEval_negl true hproj hcorrect W₂ samp Φ S Z
      (hOs _ (isPPT_transferEnv heff hc hZ)) (hSs _ (encComposedReductionState encDesc) _
        (isPPT_composedEvaluatorToPrvSim heff.inLen heff.ev hc hsamp hOp hZ))⟩

/-- Step towards Theorem 7 of [LindellPinkas2009] (ePrint 2004/175, §4.2, p. 15) and Theorem 14 of
[BellareHoangRogaway2012] (§7.1, p. 35) across **every** static coalition `I` for
`composedOneSidedFamily G c OT` (#6045, #5293), under novel `Scheme.PrvSimSecureUniversal`, uniform
strict-PPT `samp`, and `ProtocolFamily.SemiHonestSecure` of `batchOTFamily`. -/
theorem Scheme.PrvSimSecureUniversal.composedOneSidedFamily_semiHonestSecure (I : Finset (Fin 2))
    (hOT : (batchOTFamily c OT).SemiHonestSecure W₂ (fun n _ => batchOTFunctionality (c
    n).evaluatorLen (List Bool)) (fun n => ProbComp.eval (samp n)) I (batchOTEncoding c encDesc
    coinsOT recvOT)) : (composedOneSidedFamily G c OT).SemiHonestSecure W₂ (fun n _ =>
    oneSidedFunctionality G (c n)) (fun n => ProbComp.eval (samp n)) I (composedOneSidedEncoding G
    c encDesc coinsOT recvOT) := by
  rcases fin2_finset_cases I with rfl | rfl | rfl | rfl
  · exact composedOneSidedFamily_semiHonestSecure_empty hproj hcorrect heff _ hc _ _ _ _ _ _ hOT
  · exact composedOneSidedFamily_semiHonestSecure_garbler hproj hcorrect heff _ hc _ _ _ _ _ _ hOT
  · exact hG.composedOneSidedFamily_semiHonestSecure_evaluator heff hproj hcorrect hΦ _ hc _ _ _ _
      hsamp _ _ hOT
  · exact composedOneSidedFamily_semiHonestSecure_univ hproj hcorrect heff _ hc _ _ _ _ _ _ hOT

/-- Step towards Theorem 7 of [LindellPinkas2009] (ePrint 2004/175, §4.2, p. 15) across **every**
static coalition `I` for `composedFamily G c OT` (#6045, #5293), under novel
`Scheme.PrvSimSecureUniversal`, uniform strict-PPT `samp`, and `ProtocolFamily.SemiHonestSecure` of
`batchOTFamily`. -/
theorem Scheme.PrvSimSecureUniversal.composedFamily_semiHonestSecure (I : Finset (Fin 2)) (hOT :
    (batchOTFamily c OT).SemiHonestSecure W₂ (fun n _ => batchOTFunctionality (c n).evaluatorLen
    (List Bool)) (fun n => ProbComp.eval (samp n)) I (batchOTEncoding c encDesc coinsOT recvOT)) :
    (composedFamily G c OT).SemiHonestSecure W₂ (fun n _ => functionality G (c n)) (fun n =>
    ProbComp.eval (samp n)) I (composedEncoding G c encDesc coinsOT recvOT) := by
  rcases fin2_finset_cases I with rfl | rfl | rfl | rfl
  · exact composedFamily_semiHonestSecure_empty hproj hcorrect heff _ hc _ _ _ _ _ _ hOT
  · exact composedFamily_semiHonestSecure_garbler hproj hcorrect heff _ hc _ _ _ _ _ _ hOT
  · exact hG.composedFamily_semiHonestSecure_evaluator heff hproj hcorrect hΦ _ hc _ _ _ _ hsamp _
      _ hOT
  · exact composedFamily_semiHonestSecure_univ hproj hcorrect heff _ hc _ _ _ _ _ _ hOT
end GarblingUnivSec
section GarblingExistsEvalSec
variable {encFn : Fn ↪ List Bool} {encΛ : Λ ↪ List Bool} {Φ : SideInfo Fn Λ} (hG : G.PrvSimSecure Φ
  encFn encΛ) (heff : G.IsEfficient encFn) (hproj : G.encode = projectiveEncode) (hcorrect :
  G.Correct) (hΦ : ComputableInPolyTime Φ.phi encFn encΛ) (c : ℕ → Params G) (hc :
  ComputableInPolyTime c encUnary (encParams encFn)) (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂
  n d) (sc₂ n d) ((batchOTSpec (c n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d) ((batchOTSpec
  (c n).evaluatorLen (List Bool)).Answer ())) (W₂ : WorldFamily (batchOTFamily c OT)) (samp : ℕ →
  ProbComp Desc) (encDesc : Desc ↪ List Bool) (hsamp : IsPPTOn encUnary encDesc samp) (coinsOT :
  PartyEncoding Desc 2 Coins₂) (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i)
  (hOT : (batchOTFamily c OT).SemiHonestSecure W₂ (fun n _ => batchOTFunctionality (c
  n).evaluatorLen (List Bool)) (fun n => ProbComp.eval (samp n)) {1} (batchOTEncoding c encDesc
  coinsOT recvOT))
include hG heff hproj hcorrect hΦ c hc OT W₂ samp encDesc hsamp coinsOT recvOT hOT

/-- Step towards Theorem 14 of [BellareHoangRogaway2012] (§7.1, p. 35): standard-quantifier
(`∀ Z ∃ S`) corrupted-evaluator composition for `composedOneSidedFamily G c OT` (#6045, #5293)
under `Scheme.PrvSimSecure` (`S_fam` may depend on `Z`), deterministic polynomial-time `c`, uniform
strict-PPT `samp`, and `∃ S_OT ∀ Z` `ProtocolFamily.SemiHonestSecure` of `batchOTFamily`. -/
theorem Scheme.PrvSimSecure.exists_sim_composedOneSidedFamily_evaluator (Z : Environment
    (composedOneSidedFamily G c OT) {1}) (hZ : Z.IsPPT (composedOneSidedEncoding G c encDesc
    coinsOT recvOT)) : ∃ S_fam : SimulatorFamily (composedOneSidedFamily G c OT) {1}, S_fam.IsPPT
    (composedOneSidedEncoding G c encDesc coinsOT recvOT) ∧ Negligible fun n => Game.advantage
    ((composedOneSidedFamily G c OT).realGame W₂ (fun m => ProbComp.eval (samp m)) {1} Z n)
    ((composedOneSidedFamily G c OT).idealGame (fun m _ => oneSidedFunctionality G (c m)) (fun m =>
    ProbComp.eval (samp m)) {1} S_fam Z n) := by
  obtain ⟨S_OT, hOp, hOs⟩ := hOT
  obtain ⟨S, hSp, hSs⟩ := hG _ (encComposedReductionState encDesc) _
    (isPPT_composedOneSidedEvaluatorToPrvSim heff.inLen heff.ev hc hsamp hOp hZ)
  exact ⟨composedOneSidedEvaluatorSim c Φ S W₂ S_OT, isPPT_composedOneSidedEvaluatorSim heff.inLen
    hΦ hSp hc hOp, vEval_negl false hproj hcorrect W₂ samp Φ S Z
      (hOs _ (isPPT_oneSidedTransferEnv heff hc hZ)) hSs⟩

/-- Standard-quantifier (`∀ Z ∃ S`) corrupted-evaluator composition step for two-output
`composedFamily G c OT` (#6045, #5293) under `Scheme.PrvSimSecure` (`S_fam` may depend on `Z`),
deterministic polynomial-time `c`, uniform strict-PPT `samp`, and `∃ S_OT ∀ Z`
`ProtocolFamily.SemiHonestSecure` of `batchOTFamily`. -/
theorem Scheme.PrvSimSecure.exists_sim_composedFamily_evaluator (Z : Environment (composedFamily G
    c OT) {1}) (hZ : Z.IsPPT (composedEncoding G c encDesc coinsOT recvOT)) : ∃ S_fam :
    SimulatorFamily (composedFamily G c OT) {1}, S_fam.IsPPT (composedEncoding G c encDesc coinsOT
    recvOT) ∧ Negligible fun n => Game.advantage ((composedFamily G c OT).realGame W₂ (fun m =>
    ProbComp.eval (samp m)) {1} Z n) ((composedFamily G c OT).idealGame (fun m _ => functionality G
    (c m)) (fun m => ProbComp.eval (samp m)) {1} S_fam Z n) := by
  obtain ⟨S_OT, hOp, hOs⟩ := hOT
  obtain ⟨S, hSp, hSs⟩ := hG _ (encComposedReductionState encDesc) _
    (isPPT_composedEvaluatorToPrvSim heff.inLen heff.ev hc hsamp hOp hZ)
  exact ⟨composedEvaluatorSim c Φ S W₂ S_OT, isPPT_composedEvaluatorSim heff.inLen hΦ hSp hc hOp,
    vEval_negl true hproj hcorrect W₂ samp Φ S Z (hOs _ (isPPT_transferEnv heff hc hZ)) hSs⟩
end GarblingExistsEvalSec
end Cslib.Crypto.Garbling

namespace Cslib.Crypto
open Garbling Protocols.MPC Protocols.MPC.Yao Probability Turing.MultiTapeTM
variable {Desc : Type} {spec₂ : ℕ → Desc → MultiOracleSpec} {sc₂ : (n : ℕ) → (d : Desc) → Schedule
  2 (spec₂ n d)} {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}
section PointPermuteYaoSec
variable {family : List Bool → List Bool → List Bool} (h : PseudorandomFunction family) (c : ℕ →
  Params (PointPermute.scheme family)) (hc : ComputableInPolyTime c encUnary (encParams
  encValidCircuit)) (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d) ((batchOTSpec (c
  n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d) ((batchOTSpec (c n).evaluatorLen (List
  Bool)).Answer ())) (W₂ : WorldFamily (batchOTFamily c OT)) (samp : ℕ → ProbComp Desc) (encDesc :
  Desc ↪ List Bool) (hsamp : IsPPTOn encUnary encDesc samp) (coinsOT : PartyEncoding Desc 2 Coins₂)
  (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) (I : Finset (Fin 2)) (hOT :
  (batchOTFamily c OT).SemiHonestSecure W₂ (fun n _ => batchOTFunctionality (c n).evaluatorLen
  (List Bool)) (fun n => ProbComp.eval (samp n)) I (batchOTEncoding c encDesc coinsOT recvOT))
include h c hc OT W₂ samp encDesc hsamp coinsOT recvOT I hOT

/-- Step towards #6045 and #5293: all-coalition stand-alone uniform strict-PPT semi-honest security
of `composedOneSidedFamily` over `PointPermute.scheme family` and `OT`, under
`PseudorandomFunction family`, `ProtocolFamily.SemiHonestSecure` of `batchOTFamily`, deterministic
polynomial-time `c`, and uniform strict-PPT `samp` (parametric in `OT` and `W₂`). -/
theorem PseudorandomFunction.composedOneSidedYao_semiHonestSecure_pointPermute :
    (composedOneSidedFamily (PointPermute.scheme family) c OT).SemiHonestSecure W₂ (fun n _ =>
    oneSidedFunctionality (PointPermute.scheme family) (c n)) (fun n => ProbComp.eval (samp n)) I
    (composedOneSidedEncoding (PointPermute.scheme family) c encDesc coinsOT recvOT) :=
    Scheme.PrvSimSecureUniversal.composedOneSidedFamily_semiHonestSecure ⟨PointPermute.simWord
    family, PointPermute.isPPTOn_simWord h.polyTime, fun _ _ _ =>
    h.negligible_prvSimAdvantage_simWord⟩ (PointPermute.scheme_isEfficient h.polyTime) rfl
    (PointPermute.scheme_isValid family).correct phiTopo_polyTime _ hc _ _ _ _ hsamp _ _ I hOT

/-- Step towards #6045 and #5293: all-coalition stand-alone uniform strict-PPT semi-honest security
of two-output `composedFamily` over `PointPermute.scheme family` and `OT`, under
`PseudorandomFunction family`, `ProtocolFamily.SemiHonestSecure` of `batchOTFamily`, deterministic
polynomial-time `c`, and uniform strict-PPT `samp` (parametric in `OT` and `W₂`). -/
theorem PseudorandomFunction.composedYao_semiHonestSecure_pointPermute : (composedFamily
    (PointPermute.scheme family) c OT).SemiHonestSecure W₂ (fun n _ => functionality
    (PointPermute.scheme family) (c n)) (fun n => ProbComp.eval (samp n)) I (composedEncoding
    (PointPermute.scheme family) c encDesc coinsOT recvOT) :=
    Scheme.PrvSimSecureUniversal.composedFamily_semiHonestSecure ⟨PointPermute.simWord family,
    PointPermute.isPPTOn_simWord h.polyTime, fun _ _ _ => h.negligible_prvSimAdvantage_simWord⟩
    (PointPermute.scheme_isEfficient h.polyTime) rfl (PointPermute.scheme_isValid family).correct
    phiTopo_polyTime _ hc _ _ _ _ hsamp _ _ I hOT
end PointPermuteYaoSec
section HalfGatesYaoSec
variable {hash : List Bool → List Bool → List Bool} (h : CircularCorrelationRobust hash) (c : ℕ →
  Params (HalfGates.scheme hash)) (hc : ComputableInPolyTime c encUnary (encParams
  encXorAndCircuit)) (OT : (n : ℕ) → (d : Desc) → Protocol 2 (spec₂ n d) (sc₂ n d) ((batchOTSpec (c
  n).evaluatorLen (List Bool)).Query ()) (Coins₂ n d) ((batchOTSpec (c n).evaluatorLen (List
  Bool)).Answer ())) (W₂ : WorldFamily (batchOTFamily c OT)) (samp : ℕ → ProbComp Desc) (encDesc :
  Desc ↪ List Bool) (hsamp : IsPPTOn encUnary encDesc samp) (coinsOT : PartyEncoding Desc 2 Coins₂)
  (recvOT : PartyEncoding Desc 2 fun n d i => (sc₂ n d).Received i) (I : Finset (Fin 2)) (hOT :
  (batchOTFamily c OT).SemiHonestSecure W₂ (fun n _ => batchOTFunctionality (c n).evaluatorLen
  (List Bool)) (fun n => ProbComp.eval (samp n)) I (batchOTEncoding c encDesc coinsOT recvOT))
include h c hc OT W₂ samp encDesc hsamp coinsOT recvOT I hOT

/-- Step towards #6045 and #5293: all-coalition stand-alone uniform strict-PPT semi-honest security
of `composedOneSidedFamily` over `HalfGates.scheme hash` and `OT`, under
`CircularCorrelationRobust hash`, `ProtocolFamily.SemiHonestSecure` of `batchOTFamily`,
deterministic polynomial-time `c`, and uniform strict-PPT `samp` (parametric in `OT` and `W₂`). -/
theorem CircularCorrelationRobust.composedOneSidedYao_semiHonestSecure_halfGates :
    (composedOneSidedFamily (HalfGates.scheme hash) c OT).SemiHonestSecure W₂ (fun n _ =>
    oneSidedFunctionality (HalfGates.scheme hash) (c n)) (fun n => ProbComp.eval (samp n)) I
    (composedOneSidedEncoding (HalfGates.scheme hash) c encDesc coinsOT recvOT) :=
    Scheme.PrvSimSecureUniversal.composedOneSidedFamily_semiHonestSecure (Φ := SideInfo.circ
    (HalfGates.scheme hash)) ⟨HalfGates.simWord hash, HalfGates.isPPTOn_simWord h.polyTime, fun _ _
    _ => h.negligible_prvSimAdvantage_simWord⟩ (HalfGates.scheme_isEfficient h.polyTime) rfl
    (HalfGates.scheme_correct hash) .id' _ hc _ _ _ _ hsamp _ _ I hOT

/-- Step towards #6045 and #5293: all-coalition stand-alone uniform strict-PPT semi-honest security
of two-output `composedFamily` over `HalfGates.scheme hash` and `OT`, under
`CircularCorrelationRobust hash`, `ProtocolFamily.SemiHonestSecure` of `batchOTFamily`,
deterministic polynomial-time `c`, and uniform strict-PPT `samp` (parametric in `OT` and `W₂`). -/
theorem CircularCorrelationRobust.composedYao_semiHonestSecure_halfGates : (composedFamily
    (HalfGates.scheme hash) c OT).SemiHonestSecure W₂ (fun n _ => functionality (HalfGates.scheme
    hash) (c n)) (fun n => ProbComp.eval (samp n)) I (composedEncoding (HalfGates.scheme hash) c
    encDesc coinsOT recvOT) := Scheme.PrvSimSecureUniversal.composedFamily_semiHonestSecure (Φ :=
    SideInfo.circ (HalfGates.scheme hash)) ⟨HalfGates.simWord hash, HalfGates.isPPTOn_simWord
    h.polyTime, fun _ _ _ => h.negligible_prvSimAdvantage_simWord⟩ (HalfGates.scheme_isEfficient
    h.polyTime) rfl (HalfGates.scheme_correct hash) .id' _ hc _ _ _ _ hsamp _ _ I hOT
end HalfGatesYaoSec
end Cslib.Crypto
