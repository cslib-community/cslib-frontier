/-
Copyright (c) 2026 Peter Rindal, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Protocols.UC.Computational
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.MaliciousGMW2WordOfHCom2
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.MaliciousGMW2WordOfHComAnd
import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Crypto.Protocols.UC.PPT.Execution
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Tactic.RealizePPT

/-!
# UC PPT composition and hybrid simulator tests
-/

set_option linter.privateModule false

/-!
## Two calls to a strict-PPT composed simulator

The outer adversary submits its saved bit and retains the current request on acknowledgment.
The inner simulator complements each submitted bit. Both the strict-PPT result and the trace
below use the literal `compSim` from UC. The first network acknowledgment controls the second
network request. The second acknowledgment controls the state for a subsequent activation.

A second simulator installs a uniform κ-bit key and later reads its first bit. Its unpadded state
grows on install. A polynomial state capacity certifies it against every strict-PPT caller.
-/

namespace CslibFrontierTests.Crypto.UCPPTComposition

open Cslib Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

/-- Commands and acknowledgments use one bit each. -/
def bitPort : WordPort Bool Bool := ⟨encBool, Decoder.bool, encBool, Decoder.bool⟩

/-- One-bit machine specified by its network command and its update on acknowledgment. -/
def bitMachine (send : Bool × Bool → Bool) (save : (Bool × Bool) × Bool → Bool) :
    Adversary 1 Bool Bool Bool Bool := fun _ _ => {
  State := Bool
  init := pure false
  handle q s := (fun ack => (ack, save ((q, s), ack))) <$>
    ProbOracleComp.query (spec := netSpec Bool Bool) (send (q, s)) }

private def bitCodec (send save) : StateCodec (bitMachine send save) := fun _ _ =>
  ⟨encBool, Decoder.bool.decode, Decoder.bool.decode_enc⟩

private noncomputable def bitCertificate (send save) :
    PPTCertificate (bitMachine send save)
      (WordInterface.net bitPort) (WordInterface.net bitPort) := by
  let T := PPTParam 1 × (Unit × List Bool) × List Bool
  let E := encHandlerCall (encPPTParam 1) (encFinite Unit) encBits
  let pre := fun x : T => (Decoder.bool.decode x.2.1.2, Decoder.bool.decode x.2.2)
  let B := encProd encBool encBool
  have hp : ComputableInPolyTime pre E B := by
    apply ComputableInPolyTime.prod
    all_goals apply Decoder.bool.computableInPolyTime.comp
    all_goals unfold T E encHandlerCall; fun_prop
  have hb : ComputableInPolyTime (fun x : T => x.1.replyBound) E encUnary := by
    unfold T E encHandlerCall; fun_prop
  have hsend := ComputableInPolyTime.of_finite send (encIn := B) (encOut := encBool)
  have hsave := ComputableInPolyTime.of_finite save (encIn := encProd B encBool) (encOut := encBool)
  have hquery := (IsOraclePPTOn.query_take () (hsend.comp hp).encoding_comp hb).map
    Decoder.bool.computableInPolyTime
  have hreturned := ComputableInPolyTime.snd E encBool
  have hnext := hsave.comp ((hp.comp (ComputableInPolyTime.fst E encBool)).prod hreturned)
  have impl := hquery.map_with (f := fun x ack => (encBool ack, encBool (save (pre x, ack))))
    (hreturned.encoding_comp.prod hnext.encoding_comp)
  refine { codec := bitCodec send save
           init := (ComputableInPolyTime.const (encIn := encPPTParam 1) (encOut := encBits)
             (encBool false)).isPPTOn
           normalize := Decoder.bool.computableInPolyTime.encoding_comp.comp
             (ComputableInPolyTime.snd (encPPTParam 1) encBits)
           handle := ?_
           growth _ _ := 0
           growth_poly := PolyBounded.const 0
           preserve := ?_ }
  · refine impl.congr fun x σ o t => ?_
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp [wordHandle, bitMachine, bitCodec, bitPort, pre, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.net, Functor.map_map]
    rfl
  · intro p rq s v hv
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hv
    rfl

/-- Send the saved bit and retain the latest request on acknowledgment. -/
abbrev outer := bitMachine Prod.snd (fun ((q, _), ack) => q && ack)

/-- Complement the received command and remember its original value. -/
abbrev relay := bitMachine (fun (q, _) => !q) (fun ((q, _), _) => q)

/-- The command-translating simulator composed with the stateful adversary is strict PPT. -/
theorem compSim_isPPT : (compSim relay outer).IsPPT bitPort bitPort := by
  apply PPTCertificate.isPPT_comp_of_computableCap_nongrowing
    (A := outer) (D := relay) (bitCertificate _ _) (bitCertificate _ _) (fun _ => 1)
  · exact ComputableInPolyTime.const 1
  · intro _ _ _ _ _; exact le_rfl
  · intro _ _ _ _ _; exact le_rfl

/-- Submit two adversary requests in order, retaining both responses. -/
def twoCalls (q₁ q₂ : Bool) :
    ProbOracleComp (netSpec Bool Bool) (Bool × Bool) := do
  let a ← ProbOracleComp.query (spec := netSpec Bool Bool) q₁
  let b ← ProbOracleComp.query (spec := netSpec Bool Bool) q₂
  return (a, b)

/-- The first acknowledgment controls the second network request when the first input is true.
The result records both acknowledgments and the two persistent states. -/
theorem compSim_twoCalls (κ : ℕ) (C : Finset (Fin 1)) (q₁ q₂ : Bool) :
    ((compSim relay outer) κ C).runFrom (twoCalls q₁ q₂) (false, false) =
      (do let a ← ProbOracleComp.query (spec := netSpec Bool Bool) true
          let b ← ProbOracleComp.query (spec := netSpec Bool Bool) (!(q₁ && a))
          return ((a, b), (q₂ && b, q₁ && a))) := by
  rfl

/-! ### A key allocated on one activation and read on the next -/

/-- Draw new key material only on install and return an observation of the selected key. -/
noncomputable def keyStep (κ : ℕ) (install : Bool) (saved : List Bool) :
    ProbComp (Bool × List Bool) :=
  (fun fresh =>
    let key := if install then fresh else saved
    (key.headD false, key)) <$> BitString.sampleList (if install then κ else 0)

/-- Install samples a fresh uniform key of length κ. Read returns its first bit, or false if empty.
Both commands return one bit, and the state encoding stores the actual key word. -/
noncomputable def keyRelay : Adversary 1 Bool Bool Bool Bool := fun κ _ => {
  State := List Bool
  init := pure []
  handle q s := ProbOracleComp.sample (keyStep κ q s) }

private def keyCodec : StateCodec keyRelay := fun _ _ => ⟨encBits, id, fun _ => rfl⟩

private theorem keyStep_size (κ : ℕ) (q : Bool) (s : List Bool) (v : Bool × List Bool)
    (hv : v ∈ (keyStep κ q s).eval.support) : v.2.length ≤ max κ s.length := by
  rw [keyStep, ProbComp.eval_map, PMF.mem_support_map_iff] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  rw [BitString.eval_sampleList] at hw
  have len := BitString.length_of_mem_support_uniformList hw
  cases q <;> simp_all

private noncomputable def keyCertificate :
    PPTCertificate keyRelay (WordInterface.net bitPort) (WordInterface.net bitPort) := by
  let T := PPTParam 1 × (Unit × List Bool) × List Bool
  let E := encHandlerCall (encPPTParam 1) (encFinite Unit) encBits
  let install := fun x : T => Decoder.bool.decode x.2.1.2
  have qi : ComputableInPolyTime install E encBool := by
    apply Decoder.bool.computableInPolyTime.comp
    unfold T E encHandlerCall; fun_prop
  have sec : ComputableInPolyTime (fun x : T => x.1.secParam) E encUnary := by
    unfold T E encHandlerCall; fun_prop
  have old : ComputableInPolyTime (fun x : T => x.2.2) E encBits := by
    unfold T E encHandlerCall; fun_prop
  have count := qi.ite' sec (ComputableInPolyTime.const (encOut := encUnary) 0)
  let input := ComputableInPolyTime.fst E encBits
  let fresh := ComputableInPolyTime.snd E encBits
  have kept := (qi.comp input).ite' fresh (old.comp input)
  have head := ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false
  have impl := IsPPTOn.of_seeded count (((head.comp kept).encoding_comp).prod kept)
  refine { codec := keyCodec
           init := (ComputableInPolyTime.const (encIn := encPPTParam 1) (encOut := encBits)
             ([] : List Bool)).isPPTOn
           normalize := ComputableInPolyTime.snd (encPPTParam 1) encBits
           handle := ?_
           growth p _ := p.secParam
           growth_poly := ?_
           preserve := ?_ }
  · refine impl.isOraclePPTOn.congr fun x σ o t => ?_
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [wordHandle, keyRelay, keyStep, keyCodec, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_sample, ← ProbOracleComp.sample_map, Functor.map_map]
    rfl
  · simpa only [encUnary_apply, List.length_replicate] using
      (show ComputableInPolyTime (fun x : PPTParam 1 × List Bool => x.1.secParam)
        (encProd (encPPTParam 1) encBits) encUnary by fun_prop).polyBounded_length
  · intro p req s r hr
    obtain ⟨v, hv, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    simp only [keyRelay, StateT.run, keyCodec, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_sample,
      ProbOracleComp.support_sample] at hv
    have bound := keyStep_size _ _ _ _ hv
    change v.2.length ≤ max p.secParam s.length at bound
    change v.2.length ≤ s.length + p.secParam
    omega

/-- Install and read each return exactly one encoded bit. -/
theorem keyRelay_replyBounded :
    Machine.IsReplyBounded keyRelay (WordInterface.net bitPort) (WordInterface.net bitPort) :=
  ⟨fun _ => 1, PolyBounded.const 1, fun _ _ _ _ _ => le_rfl⟩

/-- Any strict-PPT caller can use the key simulator with its natural variable-length state. -/
theorem keyRelay_comp_isPPT {Q R : Type} (control : WordPort Q R)
    {A : Adversary 1 Q R Bool Bool} (hA : A.IsPPT bitPort control) :
    (compSim keyRelay A).IsPPT bitPort control := by
  obtain ⟨a⟩ := hA
  apply PPTCertificate.isPPT_comp_of_replyBounded_boundedState a keyCertificate
    keyRelay_replyBounded PPTParam.secParam
  · simpa only [encUnary_apply, List.length_replicate] using
      (show ComputableInPolyTime (PPTParam.secParam : PPTParam 1 → ℕ)
        (encPPTParam 1) encUnary by fun_prop).polyBounded_length
  · intro p q s v hv
    simp only [keyRelay, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_sample,
      ProbOracleComp.support_sample] at hv
    exact keyStep_size _ _ _ _ hv

/-- A tester can absorb the actual composed adversary when the outer caller bounds its replies. -/
theorem absorbKeyRelay_isPPT {In Out Q R : Type}
    {party : WordPort (Fin 1 × In) (Option Out)} {control : WordPort Q R}
    {A : Adversary 1 Q R Bool Bool} {Z : Environment 1 In Out Q R}
    (hz : Z.IsPPT party control) (ha : A.IsPPT bitPort control)
    (bound : Machine.IsReplyBounded A (WordInterface.net bitPort) (WordInterface.net control))
    (C : Finset (Fin 1)) :
    (absorbAdversary C (compSim keyRelay A) Z).IsPPT party bitPort :=
  hz.absorbAdversary (keyRelay_comp_isPPT control ha) (bound.comp keyRelay_replyBounded) C

/-- On the unpadded encoding, a supported install violates per-call non-growth already at κ = 1. -/
theorem keyRelay_allocates :
    ¬ ∀ v ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net bitPort) 0
      (((keyRelay 1 ∅).handle true).run [])), v.2.length ≤ ([] : List Bool).length := by
  intro h
  have growing := h (true, [true]) (by
    simp only [keyRelay, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_sample,
      ProbOracleComp.support_sample, keyStep, ite_true, ProbComp.eval_map,
      BitString.eval_sampleList]
    apply (PMF.mem_support_map_iff _ _ _).mpr
    exact ⟨[true], BitString.mem_support_uniformList_iff.mpr rfl, rfl⟩)
  exact Nat.not_succ_le_zero 0 growing

private theorem forward_key_handle (κ : ℕ) (C : Finset (Fin 1)) (q : Bool)
    (s : (keyRelay κ C).State) :
    (((compSim keyRelay (dummyAdversary 1 Bool Bool) κ C).handle q).run (PUnit.unit, s)) =
      (fun v => (v.1, (PUnit.unit, v.2))) <$> ProbOracleComp.sample (keyStep κ q s) := by
  change Equiv.prodAssoc _ _ _ <$> (keyRelay κ C).runFrom
    ((fun r => (r, PUnit.unit)) <$> ProbOracleComp.query (spec := netSpec Bool Bool) q) s = _
  erw [Machine.runFrom_map, Machine.runFrom_query, Functor.map_map]
  rfl

/-- Install and then read through the actual composite. Both replies expose the same sampled bit. -/
theorem keyRelay_twoCalls (κ : ℕ) (C : Finset (Fin 1)) :
    (compSim keyRelay (dummyAdversary 1 Bool Bool) κ C).runFrom
      (twoCalls true false) (PUnit.unit, []) =
      (fun key : List Bool => ((key.headD false, key.headD false), (PUnit.unit, key))) <$>
        ProbOracleComp.sample (spec := netSpec Bool Bool) (BitString.sampleList κ) := by
  unfold twoCalls
  erw [Machine.runFrom_bind, Machine.runFrom_query, forward_key_handle]
  simp only [keyStep, ↓reduceIte, ProbOracleComp.sample_map, Functor.map_map,
    bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query]
  erw [bind_map_left]
  conv_rhs => rw [map_eq_pure_bind]
  apply bind_congr
  intro key
  erw [forward_key_handle]
  simp [keyStep, BitString.sampleList]
  rfl

/-- The caller can see a true second reply at κ = 1. Resetting the simulator before the read
removes that event, even when the caller observes only the read reply. -/
theorem keyRelay_detectsReset (C : Finset (Fin 1)) :
    true ∈ OracleComp.support ((fun v => v.1.2) <$>
      (compSim keyRelay (dummyAdversary 1 Bool Bool) 1 C).runFrom
        (twoCalls true false) (PUnit.unit, [])) ∧
    true ∉ OracleComp.support (Prod.fst <$>
      (compSim keyRelay (dummyAdversary 1 Bool Bool) 1 C).runFrom
        (ProbOracleComp.query (spec := netSpec Bool Bool) false) (PUnit.unit, [])) := by
  constructor
  · rw [keyRelay_twoCalls]
    apply OracleComp.mem_supportWith_map_iff.mpr
    refine ⟨((true, true), (PUnit.unit, [true])), ?_, rfl⟩
    apply OracleComp.mem_supportWith_map_iff.mpr
    refine ⟨[true], ?_, rfl⟩
    change [true] ∈ OracleComp.support
      (ProbOracleComp.sample (spec := netSpec Bool Bool) (BitString.sampleList 1))
    rw [ProbOracleComp.support_sample, BitString.eval_sampleList]
    exact BitString.mem_support_uniformList_iff.mpr rfl
  · erw [Machine.runFrom_query, forward_key_handle]
    change true ∉ OracleComp.support (pure false : ProbOracleComp (netSpec Bool Bool) Bool)
    simp

end CslibFrontierTests.Crypto.UCPPTComposition

/-!
## Tests for `hybridSim` Strict-PPT and Reply-Bound Closure

Strict private `module` client (0 public declarations) exercising
`Cslib.Crypto.Protocols.UC.PPTCertificate.hybridSim`, `Adversary.IsPPT.hybridSim`, and
`Machine.IsReplyBounded.hybridSim` via a stateful `Bool`-toggling subroutine simulator
`toggleSubSim` lifted through `hybridSim`, verifying strict PPT, global reply bounds, and
behavioral pass-through vs. subroutine routing.
-/
namespace CslibFrontierTests.Crypto.UCPPTHybridSim

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Computational
  Cslib.Probability Turing.MultiTapeTM

/-! ### Shared word ports -/

private def msgPort : WordPort (List Bool) (List Bool) :=
  ⟨encBits, Decoder.bits, encBits, Decoder.bits⟩

private def unitPort : WordPort Unit Unit :=
  ⟨encUnit, Decoder.unit, encUnit, Decoder.unit⟩

private def boolPort : WordPort Bool Bool :=
  ⟨encBool, Decoder.bool, encBool, Decoder.bool⟩

private def echoPartyPort : WordPort (Fin 2 × List Bool) (Option (List Bool)) :=
  WordPort.party msgPort

private def bitPartyPort : WordPort (Fin 2 × Bool) (Option Bool) :=
  WordPort.party boolPort

private def bitNetPort : WordPort (RoutedNetQ 2 Bool Unit) (RoutedNetR Bool Unit) :=
  WordPort.sum bitPartyPort unitPort

/-! ### Stateful `hybridSim` simulator tests -/

/-- Stateful 1-bit subroutine simulator that flips its `Bool` state on every subroutine query and
answers `.inl (some s)`. -/
private def toggleSubSim :
    Adversary 2 (RoutedNetQ 2 Bool Unit) (RoutedNetR Bool Unit)
      (RoutedNetQ 2 Bool Unit) (RoutedNetR Bool Unit) :=
  fun _ _ =>
    { State := Bool
      init := pure false
      handle _ s := pure (.inl (some s), !s) }

private theorem toggleSubSim_isPPT : toggleSubSim.IsPPT bitNetPort bitNetPort := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hst : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      Decoder.bool.decode x.2.2) EArg encBool :=
    Decoder.bool.computableInPolyTime.comp (by unfold EArg encHandlerCall; fun_prop)
  have hrep : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      bitNetPort.reply (.inl (some (Decoder.bool.decode x.2.2)))) EArg encBits :=
    ((ComputableInPolyTime.sumInl bitPartyPort.reply unitPort.reply).comp
      ((ComputableInPolyTime.optionSome encBool).comp hst)).encoding_comp
  have hnext : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      encBool (!(Decoder.bool.decode x.2.2))) EArg encBits :=
    (ComputableInPolyTime.bool_not.comp hst).encoding_comp
  refine ⟨{
    codec := fun _ _ => ⟨encBool, Decoder.bool.decode, Decoder.bool.decode_enc⟩
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
      (encBool false)).isPPTOn
    handle := (hrep.prod hnext).isPPTOn.isOraclePPTOn.congr fun x _ o t =>
      congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
        simp only [wordHandle, toggleSubSim, WordInterface.net, StateT.run,
          ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure, ProbOracleComp.sample_pure]
        exact (map_pure _ _).symm)
    normalize := (Decoder.bool.computableInPolyTime.comp
      (ComputableInPolyTime.snd _ _)).encoding_comp
    growth _ _ := 0
    growth_poly := PolyBounded.const 0
    preserve _ _ _ _ hout := by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hout
      exact Nat.le_refl _ }⟩

private theorem toggleSubSim_isReplyBounded :
    Machine.IsReplyBounded toggleSubSim (WordInterface.net bitNetPort)
      (WordInterface.net bitNetPort) :=
  ⟨fun _ => 3, PolyBounded.const 3, fun _ _ s x hx => by
    let s' : Bool := s
    simp only [toggleSubSim, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_pure] at hx
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
    change (bitNetPort.reply (.inl (some s'))).length ≤ 3
    dsimp only [bitNetPort, WordPort.sum, bitPartyPort, WordPort.party, boolPort]
    cases s' <;> decide⟩

/-- `Adversary.IsPPT.hybridSim` and `Machine.IsReplyBounded.hybridSim` certify `hybridSim
toggleSubSim` on the composed outer port, while pass-through queries preserve `toggleSubSim`'s
`Bool` state and subroutine queries flip it. -/
example :
    (hybridSim (In := List Bool) (Out := List Bool) (NetQ := Unit) (NetR := Unit)
        toggleSubSim).IsPPT
      (outerNetPort echoPartyPort unitPort bitPartyPort unitPort)
      (outerNetPort echoPartyPort unitPort bitPartyPort unitPort) ∧
    Machine.IsReplyBounded
      (hybridSim (In := List Bool) (Out := List Bool) (NetQ := Unit) (NetR := Unit) toggleSubSim)
      (WordInterface.net (outerNetPort echoPartyPort unitPort bitPartyPort unitPort))
      (WordInterface.net (outerNetPort echoPartyPort unitPort bitPartyPort unitPort)) ∧
    (((hybridSim (In := List Bool) (Out := List Bool) (NetQ := Unit) (NetR := Unit)
        toggleSubSim 0 ∅).handle (Sum.inr (Sum.inr (Sum.inr ())))).run false =
      pure (Sum.inr (Sum.inr (Sum.inl (some false))), true)) ∧
    (((hybridSim (In := List Bool) (Out := List Bool) (NetQ := Unit) (NetR := Unit)
        toggleSubSim 0 ∅).handle (Sum.inr (Sum.inl ()))).run false =
      (fun r => (outerReply r, false)) <$> queryNet (Sum.inr (Sum.inl ()))) :=
  ⟨toggleSubSim_isPPT.hybridSim echoPartyPort unitPort,
   toggleSubSim_isReplyBounded.hybridSim echoPartyPort unitPort,
   rfl,
   (StateT.run_lift _ _).trans ((bind_pure_comp _ _).trans (Functor.map_map _ _ _))⟩

/- `toggleSubSim` composes with a steady adversary, before and after lifting that adversary past the
outer network, using only the strict-PPT certificate of `toggleSubSim`. -/
example :
    (compSim toggleSubSim (dummyAdversary 2 _ _)).IsPPT bitNetPort bitNetPort ∧
      SteadyAdversaryAdmissible (outerNetPort echoPartyPort unitPort bitPartyPort unitPort)
        (outerNetPort echoPartyPort unitPort bitPartyPort unitPort)
        (hybridSim (dummyAdversary 2 _ _)) :=
  ⟨(steadyAdversaryAdmissible_dummy 2 bitNetPort).isPPT_compSim toggleSubSim_isPPT,
    (steadyAdversaryAdmissible_dummy 2 bitNetPort).hybridSim echoPartyPort unitPort⟩

/-- Word-interface cap-boundary check for `subNetPortMap`: truncating a composed outer reply
before both `true` routing tags yields the default subroutine reply `.inl none`, while keeping both
tags exposes and decodes the inner payload cleanly. -/
example :
    let outerPort := outerNetPort echoPartyPort unitPort bitPartyPort unitPort
    let pm := subNetPortMap echoPartyPort unitPort bitPartyPort unitPort
    let payload := bitNetPort.reply (.inl (some true))
    let outerWord := outerPort.reply (.inr (.inr (.inl (some true))))
    pm.replyMap () (List.take 1 outerWord) = bitNetPort.reply (.inl none) ∧
    (WordInterface.net bitNetPort).decodeReply (.inr ())
        (pm.replyMap () (List.take 1 outerWord)) =
      .inl none ∧
    pm.replyMap () (List.take outerWord.length outerWord) = payload ∧
    (WordInterface.net bitNetPort).decodeReply (.inr ())
        (pm.replyMap () (List.take outerWord.length outerWord)) =
      .inl (some true) := by
  intro outerPort pm payload outerWord
  have hfull : List.take outerWord.length outerWord = outerWord :=
    List.take_of_length_le (Nat.le_refl _)
  refine ⟨rfl, ?_, ?_, ?_⟩
  · exact bitNetPort.replyDecoder.decode_enc (.inl none)
  · rw [hfull]; rfl
  · rw [hfull]; exact bitNetPort.replyDecoder.decode_enc (.inl (some true))

end CslibFrontierTests.Crypto.UCPPTHybridSim

/-!
## Authenticated GMW over committed AND and string oblivious transfer

`authGMW2WordProtocolOfHComAnd` replaces the `fHComMulWord` calls of the two-party
authenticated-GMW hybrid by the protocol over `fHComAndWord` and `fMulOTWord`. The tests pin its
routed network encoding, instantiate every certificate and emulation theorem at a growing capacity,
and check that a zero-state `RuntimeBudget` is rejected.
-/

namespace CslibFrontierTests.Crypto.UCAuthGMW2OfHComAnd

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Growing capacity used by the tests. -/
def cap (κ : ℕ) : ℕ := 2 * κ + 6

theorem cap_computable : ComputableInPolyTime cap encUnary encNat := by
  unfold cap
  realize_ppt

theorem cap_polynomiallyBounded : PolynomiallyBounded cap := by
  unfold cap
  fun_prop

/-- Dummy adversary at the routed network port of the composed protocol. -/
abbrev dummy : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
    AuthGMW2OfHComAndNetQ AuthGMW2OfHComAndNetR
    (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfHComAndNetQ)
    (RoutedNetR AuthGMWOutput AuthGMW2OfHComAndNetR) := dummyAdversary 2 _ _

/-- Environment that outputs the first bit of its auxiliary input. -/
def headEnv : Environment 2 (AuthGMWInput 2) AuthGMWOutput
    (RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfHComAndNetQ)
    (RoutedNetR AuthGMWOutput AuthGMW2OfHComAndNetR) :=
  fun _ z => pure (z.headD false)

theorem headEnv_isPPT : headEnv.IsPPT (authGMWPartyPort 2) authGMW2OfHComAndRealNetPort := by
  have hhead : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
      encEnvParam encBool := by
    realize_ppt
  exact hhead.isOraclePPTOn.congr fun _ _ _ _ => rfl

/- Multiplication-layer commands, outer scheduling commands, and acknowledgements carry one routing
tag per composition layer, and the total decoder recovers the outer command. -/
example :
    authGMW2OfHComAndRealNetPort.query (.inr (.inr (.inr (.outer (.initR 0))))) =
        [true, true, true, false, false, false, false] ∧
      authGMW2OfHComAndRealNetPort.reply (.inr (.inr (.inr (.inl .ack)))) =
        [true, true, true, false, true] ∧
      authGMW2OfHComAndRealNetPort.queryDecoder.decode
        (authGMW2OfHComAndRealNetPort.query (.inr (.inl .abort))) = .inr (.inl .abort) :=
  ⟨by decide +kernel, by decide +kernel, rfl⟩

/- Total round trip of the composed real-network port, including subroutine session queries. -/
example (q : RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfHComAndNetQ) :
    authGMW2OfHComAndRealNetPort.queryDecoder.decode (authGMW2OfHComAndRealNetPort.query q) = q :=
  authGMW2OfHComAndRealNetPort.queryDecoder.decode_enc q

/- Protocol, dummy simulator, and simulator against the dummy adversary are strict PPT. -/
example :
    (authGMW2WordProtocolOfHComAnd cap).IsPPT
        (authGMWPartyPort 2) authGMW2OfHComAndCompNetPort ∧
      (authGMW2WordSimOfHComAnd cap).IsPPT
        (authGMWIdealNetPort 2) authGMW2OfHComAndRealNetPort ∧
      (compSim (authGMW2WordSimOfHComAnd cap) dummy).IsPPT
        (authGMWIdealNetPort 2) authGMW2OfHComAndRealNetPort :=
  ⟨authGMW2WordProtocolOfHComAnd_isPPT cap_computable,
    authGMW2WordSimOfHComAnd_isPPT cap_computable,
    isPPT_compSim_authGMW2WordSimOfHComAnd cap_computable authGMW2OfHComAndSource_eligible_dummy.2⟩

/- Both asymptotic emulation theorems and the dummy-adversary closeness hold at `cap`. -/
example {Q R : Type} (control : WordPort Q R) (C : Finset (Fin 2)) :
    Computational.EmulatesOn (authGMWPartyPort 2) control (authGMW2OfHComAndSource control)
        (authGMW2Target Q R) (authGMW2WordProtocolOfHComAnd cap) (fAuthGMWWord 2 cap).toProtocol ∧
      Computational.EmulatesOn (authGMWPartyPort 2) control (authGMW2OfHComAndSource control)
        (authGMW2Target Q R) (authGMW2WordProtocolOfHComAnd cap) (fAuthGMW 2 cap).toProtocol ∧
      Computational.Close (exec (authGMW2WordProtocolOfHComAnd cap) dummy C headEnv)
        (exec (fAuthGMWWord 2 cap).toProtocol (authGMW2WordSimOfHComAnd cap) C headEnv) :=
  ⟨authGMW2OfHComAnd_emulatesOn_fAuthGMWWord_of_syncBarrier cap_computable
      cap_polynomiallyBounded _,
    authGMW2OfHComAnd_emulatesOn_of_syncBarrier cap_computable cap_polynomiallyBounded _,
    (authGMW2OfHComAndDummyWitness_of_syncBarrier cap_computable cap_polynomiallyBounded).close C _
      ⟨headEnv_isPPT, trivial⟩⟩

/- Concrete emulation: a polynomial schedule of runtime budgets admits the environment together with
a sampler of growing output length, and the simulator meets the statistical bound at each budget. -/
example (C : Finset (Fin 2)) :
    let port := authGMW2OfHComAndRealNetPort
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    ∃ S, ∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
        ∀ κ, (authGMW2OfHComAndRuntimeSource port).tester κ (budget κ) dummy C headEnv draw ∧
          Game.advantage
            (Computational.sampled
              (exec (authGMW2WordProtocolOfHComAnd cap) dummy C headEnv) draw κ)
            (Computational.sampled (exec (fAuthGMWWord 2 cap).toProtocol S C headEnv) draw κ) ≤
              (authGMW2MulCap cap κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  intro port draw
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule headEnv_isPPT hdraw (fun _ => 0) (.const 0)
  obtain ⟨S, w⟩ := authGMW2OfHComAnd_concreteEmulates_of_syncBarrier cap_computable port dummy
    authGMW2OfHComAndSource_eligible_dummy
  refine ⟨S, budget, hpoly, fun κ => ?_⟩
  have ht : (authGMW2OfHComAndRuntimeSource port).tester κ (budget κ) dummy C headEnv draw :=
    ⟨trivial, Nat.zero_le _, hrun κ⟩
  exact ⟨ht, w.bound κ (budget κ) C headEnv draw ht⟩

/- The error vanishes when nobody or everybody is corrupted, already at capacity `0`. -/
example (z : List Bool) :
    (exec (authGMW2WordProtocolOfHComAnd fun _ => 0) dummy ∅ headEnv 0 z).eval =
        (exec (fAuthGMWWord 2 fun _ => 0).toProtocol
          (authGMW2WordSimOfHComAnd fun _ => 0) ∅ headEnv 0 z).eval ∧
      (exec (authGMW2WordProtocolOfHComAnd cap) dummy {0, 1} headEnv 5 z).eval =
        (exec (fAuthGMWWord 2 cap).toProtocol
          (authGMW2WordSimOfHComAnd cap) {0, 1} headEnv 5 z).eval :=
  ⟨eval_exec_authGMW2WordProtocolOfHComAnd_eq _ (by decide) headEnv 0 z,
    eval_exec_authGMW2WordProtocolOfHComAnd_eq cap (by decide) headEnv 5 z⟩

/- The concrete source profile rejects a zero-state runtime budget for every environment. -/
example {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput
      AuthGMW2OfHComAndNetQ AuthGMW2OfHComAndNetR Q R) (C : Finset (Fin 2))
    (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput Q R) (draw : Computational.Sampler) :
    ¬ (authGMW2OfHComAndRuntimeSource control).tester 0
      ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ A C Z draw :=
  fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun

/- Superpolynomial binary capacities keep the strict-PPT certificates and concrete emulation. -/
example {Q R : Type} (control : WordPort Q R) :
    (authGMW2WordProtocolOfHComAnd fun κ => 2 ^ κ).IsPPT
        (authGMWPartyPort 2) authGMW2OfHComAndCompNetPort ∧
      Computational.ConcreteEmulates (authGMW2OfHComAndRuntimeSource control)
        (authGMW2RuntimeTarget control) (authGMW2WordProtocolOfHComAnd fun κ => 2 ^ κ)
        (fAuthGMWWord 2 fun κ => 2 ^ κ).toProtocol (fun _ b => b)
        (fun κ _ => (authGMW2MulCap (fun κ => 2 ^ κ) κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  ⟨authGMW2WordProtocolOfHComAnd_isPPT .binary_two_pow,
    authGMW2OfHComAnd_concreteEmulates_of_syncBarrier .binary_two_pow control⟩

end CslibFrontierTests.Crypto.UCAuthGMW2OfHComAnd

/-!
## Two-party malicious GMW over committed AND and string oblivious transfer

`maliciousGMW2WordProtocolOfHComAnd` composes `maliciousGMWAuthHybrid` with
`authGMW2WordProtocolOfHComAnd` to realize `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` directly
over `fHComAndWord` and `fMulOTWord`. The tests instantiate a closed concrete two-party circuit,
verify the routed port encoding, prove `0 < err < 1` at `κ = 12`, exercise `dummyAdversary`
eligibility, strict-PPT certificates, concrete `RuntimeBudget` and asymptotic emulation across all
four static corruption sets, exact zero error when both parties share corruption status, and
zero-state `RuntimeBudget` rejection.
-/

namespace CslibFrontierTests.Crypto.UCMaliciousGMW2OfHComAnd

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
  Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Closed two-party, one-bit test circuit computing `(x₀ ∧ x₁, x₀ ∨ x₁)`. -/
def andOrCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) :=
  { size := 2
    program :=
      .gate
        (.gate .empty ⟨.and, fun | 0 => .input 0 | 1 => .input 1⟩)
        ⟨.or, fun | 0 => .input 0 | 1 => .input 1⟩
    outputs := fun | 0 => .gate ⟨0, by decide⟩ | 1 => .gate ⟨1, by decide⟩ }

/-- Dummy adversary at the routed real-network port of `maliciousGMW2WordProtocolOfHComAnd 1 1`. -/
abbrev dummy : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
    MaliciousGMW2OfHComAndNetQ MaliciousGMW2OfHComAndNetR
    (RoutedNetQ 2 (SFEInput (BitString 1)) MaliciousGMW2OfHComAndNetQ)
    (RoutedNetR (SFEOutput (BitString 1)) MaliciousGMW2OfHComAndNetR) :=
  dummyAdversary 2 _ _

/-- Environment outputting the first bit of its auxiliary input. -/
def headEnv : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
    (RoutedNetQ 2 (SFEInput (BitString 1)) MaliciousGMW2OfHComAndNetQ)
    (RoutedNetR (SFEOutput (BitString 1)) MaliciousGMW2OfHComAndNetR) :=
  fun _ z => pure (z.headD false)

theorem headEnv_isPPT :
    headEnv.IsPPT (sfePartyPort 2 1 1) (maliciousGMW2WordOfHComAndRealNetPort 1 1) := by
  have hhead : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
      encEnvParam encBool := by
    realize_ppt
  exact hhead.isOraclePPTOn.congr fun _ _ _ _ => rfl

/- Routed network query encoding pin and total decoder round-trip. -/
example (q : RoutedNetQ 2 (SFEInput (BitString 1)) MaliciousGMW2OfHComAndNetQ) :
    (maliciousGMW2WordOfHComAndRealNetPort 1 1).query
        (.inr (.inr (.inr (.inr (.inr (.outer (.initR 0))))))) =
        [true, true, true, true, true, false, false, false, false] ∧
      (maliciousGMW2WordOfHComAndRealNetPort 1 1).queryDecoder.decode
        ((maliciousGMW2WordOfHComAndRealNetPort 1 1).query q) = q :=
  ⟨by decide +kernel,
    (maliciousGMW2WordOfHComAndRealNetPort 1 1).queryDecoder.decode_enc q⟩

/- Concrete non-vacuous error bound at `κ = 12` on `andOrCircuit` (`gmwCapVal = 14`,
`authGMW2MulCap = 85`, `err = 85 * 14 / 8192 = 1190 / 8192 ∈ (0, 1)`). -/
example :
    let err : ℝ≥0 :=
      (authGMW2MulCap (gmwCap 2 1 1 andOrCircuit) 12 : ℝ≥0) * ((12 + 2 : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ (12 + 1)
    0 < err ∧ err < 1 := by
  intro err
  have hcap : authGMW2MulCap (gmwCap 2 1 1 andOrCircuit) 12 = 85 := by
    rw [authGMW2MulCap, gmwCap, gmwCapVal_eq, gmwOutBase_eq]
    decide
  have herr : err = ((1190 : ℕ) : ℝ≥0) / ((8192 : ℕ) : ℝ≥0) := by
    dsimp only [err]
    rw [hcap]
    push_cast
    rw [inv_pow, ← div_eq_mul_inv]
    norm_num
  rw [herr]
  exact ⟨div_pos (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide)),
    (div_lt_one (Nat.cast_pos.mpr (by decide))).mpr (Nat.cast_lt.mpr (by decide))⟩

/- Dummy-adversary eligibility, strict-PPT certificates, asymptotic emulation, and closeness on
`andOrCircuit` across all four static corruption sets. -/
example {Q R : Type} (control : WordPort Q R) (Cset : Finset (Fin 2)) :
    (maliciousGMW2WordOfHComAndSource 1 1
        (maliciousGMW2WordOfHComAndRealNetPort 1 1)).Eligible
        (maliciousGMW2WordOfHComAndRealNetPort 1 1) dummy ∧
      (maliciousGMW2WordProtocolOfHComAnd 1 1 andOrCircuit).IsPPT
        (sfePartyPort 2 1 1) maliciousGMW2WordOfHComAndCompNetPort ∧
      (maliciousGMW2WordDummySimOfHComAnd 1 1 andOrCircuit).IsPPT
        (gmwAuthIdealNetPort 2 1 1) (maliciousGMW2WordOfHComAndRealNetPort 1 1) ∧
      (compSim (maliciousGMW2WordDummySimOfHComAnd 1 1 andOrCircuit) dummy).IsPPT
        (gmwAuthIdealNetPort 2 1 1) (maliciousGMW2WordOfHComAndRealNetPort 1 1) ∧
      Computational.EmulatesOn (sfePartyPort 2 1 1) control
        (maliciousGMW2WordOfHComAndSource 1 1 control) (maliciousGMWAuthTarget 2 1 1 Q R)
        (maliciousGMW2WordProtocolOfHComAnd 1 1 andOrCircuit)
        (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol ∧
      Computational.Close
        (exec (maliciousGMW2WordProtocolOfHComAnd 1 1 andOrCircuit) dummy Cset headEnv)
        (exec (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol
          (maliciousGMW2WordDummySimOfHComAnd 1 1 andOrCircuit) Cset headEnv) :=
  ⟨maliciousGMW2WordOfHComAndSource_eligible_dummy 1 1,
    maliciousGMW2WordProtocolOfHComAnd_isPPT_of_fixedFinite 1 1 andOrCircuit,
    maliciousGMW2WordDummySimOfHComAnd_isPPT_of_fixedFinite 1 1 andOrCircuit,
    isPPT_compSim_maliciousGMW2WordSimOfHComAnd_of_fixedFinite 1 1 andOrCircuit
      (maliciousGMW2WordOfHComAndSource_eligible_dummy 1 1).2,
    maliciousGMW2WordOfHComAnd_emulatesOn_of_syncBarrier andOrCircuit control,
    (maliciousGMW2WordOfHComAndDummyWitness_of_syncBarrier andOrCircuit).close Cset headEnv
      ⟨headEnv_isPPT, trivial⟩⟩

/- Concrete `RuntimeBudget` emulation along a polynomial schedule with growing sampler output. -/
example (Cset : Finset (Fin 2)) :
    let port := maliciousGMW2WordOfHComAndRealNetPort 1 1
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    ∃ S, ∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
        ∀ κ, (maliciousGMW2WordOfHComAndRuntimeSource 1 1 port).tester κ (budget κ)
            dummy Cset headEnv draw ∧
          Game.advantage
            (Computational.sampled
              (exec (maliciousGMW2WordProtocolOfHComAnd 1 1 andOrCircuit) dummy Cset headEnv)
              draw κ)
            (Computational.sampled
              (exec (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol S
                Cset headEnv) draw κ) ≤
            (authGMW2MulCap (gmwCap 2 1 1 andOrCircuit) κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) *
              (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  intro port draw
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule headEnv_isPPT hdraw (fun _ => 0) (.const 0)
  obtain ⟨S, w⟩ := maliciousGMW2WordOfHComAnd_concreteEmulates_of_syncBarrier andOrCircuit port
    dummy (maliciousGMW2WordOfHComAndSource_eligible_dummy 1 1)
  refine ⟨S, budget, hpoly, fun κ => ?_⟩
  have ht : (maliciousGMW2WordOfHComAndRuntimeSource 1 1 port).tester κ (budget κ) dummy Cset
      headEnv draw :=
    ⟨trivial, Nat.zero_le _, hrun κ⟩
  exact ⟨ht, w.bound κ (budget κ) Cset headEnv draw ht⟩

/- Exact zero error when both parties are honest or both are corrupted. -/
example (z : List Bool) :
    (exec (maliciousGMW2WordProtocolOfHComAnd 1 1 andOrCircuit) dummy ∅ headEnv 0 z).eval =
        (exec (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol
          (maliciousGMW2WordDummySimOfHComAnd 1 1 andOrCircuit) ∅ headEnv 0 z).eval ∧
      (exec (maliciousGMW2WordProtocolOfHComAnd 1 1 andOrCircuit) dummy {0, 1} headEnv 12
          z).eval =
        (exec (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol
          (maliciousGMW2WordDummySimOfHComAnd 1 1 andOrCircuit) {0, 1} headEnv 12 z).eval :=
  ⟨eval_exec_maliciousGMW2WordProtocolOfHComAnd_eq 1 1 andOrCircuit (by decide) headEnv 0 z,
    eval_exec_maliciousGMW2WordProtocolOfHComAnd_eq 1 1 andOrCircuit (by decide) headEnv 12 z⟩

/- Zero-state `RuntimeBudget` rejection across all adversaries, environments, and samplers. -/
example {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      MaliciousGMW2OfHComAndNetQ MaliciousGMW2OfHComAndNetR Q R)
    (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R)
    (draw : Computational.Sampler) :
    ¬ (maliciousGMW2WordOfHComAndRuntimeSource 1 1 control).tester 0
      ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ A Cset Z draw :=
  fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun

end CslibFrontierTests.Crypto.UCMaliciousGMW2OfHComAnd

/-!
## Two-party malicious GMW over homomorphic commitments and string oblivious transfer

`maliciousGMW2WordProtocolOfHCom2` composes `maliciousGMWAuthHybrid` with
`authGMW2WordProtocolOfHCom2` to emulate `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` directly
over `fHCom2Word` and `fMulOTWord`. The tests reuse `andOrCircuit` to verify routed network port
round-trips across both `fHCom2Word` and `fMulOTWord` layers, prove concrete `0 < err < 1` and
strict tightening at equal corruption status (`∅` and `{0, 1}`) at `κ = 20`, check
`Negligible`, dummy-adversary eligibility, fixed-instance strict-PPT certificates, concrete
`RuntimeBudget` and asymptotic emulation across all four static corruption sets, and zero-state
`RuntimeBudget` rejection.
-/

namespace CslibFrontierTests.Crypto.UCMaliciousGMW2OfHCom2

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
  Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- Closed two-party, one-bit test circuit reused from `UCMaliciousGMW2OfHComAnd`. -/
abbrev andOrCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) :=
  UCMaliciousGMW2OfHComAnd.andOrCircuit

/-- Dummy adversary at the routed real-network port of `maliciousGMW2WordProtocolOfHCom2 1 1`. -/
abbrev dummy : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
    MaliciousGMW2OfHCom2NetQ MaliciousGMW2OfHCom2NetR
    (RoutedNetQ 2 (SFEInput (BitString 1)) MaliciousGMW2OfHCom2NetQ)
    (RoutedNetR (SFEOutput (BitString 1)) MaliciousGMW2OfHCom2NetR) :=
  dummyAdversary 2 _ _

/-- Environment outputting the first bit of its auxiliary input. -/
def headEnv : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
    (RoutedNetQ 2 (SFEInput (BitString 1)) MaliciousGMW2OfHCom2NetQ)
    (RoutedNetR (SFEOutput (BitString 1)) MaliciousGMW2OfHCom2NetR) :=
  fun _ z => pure (z.headD false)

theorem headEnv_isPPT :
    headEnv.IsPPT (sfePartyPort 2 1 1) (maliciousGMW2WordOfHCom2RealNetPort 1 1) := by
  have hhead : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
      encEnvParam encBool := by
    realize_ppt
  exact hhead.isOraclePPTOn.congr fun _ _ _ _ => rfl

/- Routed network port round-trips on outer scheduling, `fHCom2Word` (session `0`), and `fMulOTWord`
(session `1`) queries, plus total decoder round-trip. -/
example (q : RoutedNetQ 2 (SFEInput (BitString 1)) MaliciousGMW2OfHCom2NetQ) :
    let port := maliciousGMW2WordOfHCom2RealNetPort 1 1
    let qHCom2 : RoutedNetQ 2 (SFEInput (BitString 1)) MaliciousGMW2OfHCom2NetQ :=
      .inr (.inr (.inr (.inr (.inr (.sub 0 (.inr (.inr (.inl (0, .commit 2 true)))))))))
    let qOT : RoutedNetQ 2 (SFEInput (BitString 1)) MaliciousGMW2OfHCom2NetQ :=
      .inr (.inr (.inr (.inr (.inr (.sub 1 (.inr (⟨⟨⟨0, 0, 0, 0⟩, 0, 0⟩, .query⟩ :
        SubSessionBackdoor MulOTSID OTBackdoor)))))))
    port.queryDecoder.decode (port.query qHCom2) = qHCom2 ∧
      port.queryDecoder.decode (port.query qOT) = qOT ∧
      port.queryDecoder.decode (port.query q) = q :=
  ⟨Decoder.decode_enc _ _, Decoder.decode_enc _ _, Decoder.decode_enc _ _⟩

/- Concrete non-vacuous error bound at `κ = 20` on `andOrCircuit` (`0 < err < 1`, strictly
tightened when `0 ∈ Cset ↔ 1 ∈ Cset`), `Negligible`, and pointwise advantage bounds across
corruption sets. -/
example {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      MaliciousGMW2OfHCom2NetQ MaliciousGMW2OfHCom2NetR Q R)
    (Z : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R)
    (z : List Bool) :
    let err := hComMulOfHCom2Err (authGMW2MulCap (gmwCap 2 1 1 andOrCircuit)) 20
    let andErr :=
      (mulExtCap (authGMW2MulCap (gmwCap 2 1 1 andOrCircuit)) 20 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 20
    (0 < andErr ∧ andErr < err ∧ err < 1) ∧
      Negligible (hComMulOfHCom2Err (authGMW2MulCap (gmwCap 2 1 1 andOrCircuit))) ∧
      advantage (maliciousGMW2WordProtocolOfHCom2 1 1 andOrCircuit)
        (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol
        dummy (maliciousGMW2WordDummySimOfHCom2 1 1 andOrCircuit) ∅ headEnv 20 z ≤ andErr ∧
      advantage (maliciousGMW2WordProtocolOfHCom2 1 1 andOrCircuit)
        (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol
        dummy (maliciousGMW2WordDummySimOfHCom2 1 1 andOrCircuit) {0, 1} headEnv 20 z ≤ andErr ∧
      advantage (maliciousGMW2WordProtocolOfHCom2 1 1 andOrCircuit)
        (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol
        A (compSim (maliciousGMW2WordDummySimOfHCom2 1 1 andOrCircuit) A) {0} Z 20 z < 1 ∧
      advantage (maliciousGMW2WordProtocolOfHCom2 1 1 andOrCircuit)
        (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol
        A (compSim (maliciousGMW2WordDummySimOfHCom2 1 1 andOrCircuit) A) {1} Z 20 z < 1 := by
  intro err andErr
  have hcap : authGMW2MulCap (gmwCap 2 1 1 andOrCircuit) 20 = 85 := by
    rw [authGMW2MulCap, gmwCap, gmwCapVal_eq, gmwOutBase_eq]
    decide
  have herr : 0 < andErr ∧ andErr < err ∧ err < 1 := by
    norm_num [err, andErr, hComMulOfHCom2Err, mulExtCap, mulSlotStride, mulCheckReps, mulOTLen,
      hcap]
  refine ⟨herr, negligible_maliciousGMW2WordOfHCom2Err 1 1 andOrCircuit,
    advantage_maliciousGMW2WordOfHCom2_dummy_le_of_iff 1 1 andOrCircuit (by decide) headEnv 20 z,
    advantage_maliciousGMW2WordOfHCom2_dummy_le_of_iff 1 1 andOrCircuit (by decide) headEnv 20 z,
    (advantage_maliciousGMW2WordOfHCom2_compSim_le 1 1 andOrCircuit A {0} Z 20 z).trans_lt
      herr.2.2,
    (advantage_maliciousGMW2WordOfHCom2_compSim_le 1 1 andOrCircuit A {1} Z 20 z).trans_lt
      herr.2.2⟩

/- Dummy-adversary eligibility, strict-PPT certificates, asymptotic emulation, and closeness on
`andOrCircuit` across all four static corruption sets. -/
example {Q R : Type} (control : WordPort Q R) (Cset : Finset (Fin 2)) :
    (maliciousGMW2WordOfHCom2Source 1 1
        (maliciousGMW2WordOfHCom2RealNetPort 1 1)).Eligible
        (maliciousGMW2WordOfHCom2RealNetPort 1 1) dummy ∧
      (maliciousGMW2WordProtocolOfHCom2 1 1 andOrCircuit).IsPPT
        (sfePartyPort 2 1 1) maliciousGMW2WordOfHCom2CompNetPort ∧
      (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).IsPPT
        (sfePartyPort 2 1 1) (sfeBackPort 2) ∧
      (maliciousGMW2WordDummySimOfHCom2 1 1 andOrCircuit).IsPPT
        (gmwAuthIdealNetPort 2 1 1) (maliciousGMW2WordOfHCom2RealNetPort 1 1) ∧
      (compSim (maliciousGMW2WordDummySimOfHCom2 1 1 andOrCircuit) dummy).IsPPT
        (gmwAuthIdealNetPort 2 1 1) (maliciousGMW2WordOfHCom2RealNetPort 1 1) ∧
      Computational.EmulatesOn (sfePartyPort 2 1 1) control
        (maliciousGMW2WordOfHCom2Source 1 1 control) (maliciousGMWAuthTarget 2 1 1 Q R)
        (maliciousGMW2WordProtocolOfHCom2 1 1 andOrCircuit)
        (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol ∧
      Computational.Close
        (exec (maliciousGMW2WordProtocolOfHCom2 1 1 andOrCircuit) dummy Cset headEnv)
        (exec (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol
          (maliciousGMW2WordDummySimOfHCom2 1 1 andOrCircuit) Cset headEnv) ∧
      Computational.Close
        (exec (maliciousGMW2WordProtocolOfHCom2 1 1 andOrCircuit) dummy Cset headEnv)
        (exec (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol
          (compSim (maliciousGMW2WordDummySimOfHCom2 1 1 andOrCircuit) dummy) Cset headEnv) :=
  let hD := maliciousGMW2WordOfHCom2Source_eligible_dummy 1 1
  ⟨hD,
    maliciousGMW2WordProtocolOfHCom2_isPPT_of_fixedFinite 1 1 andOrCircuit,
    fsfe_circuitFunctionality_isPPT_of_fixedFinite 2 1 1 andOrCircuit,
    maliciousGMW2WordDummySimOfHCom2_isPPT_of_fixedFinite 1 1 andOrCircuit,
    isPPT_compSim_maliciousGMW2WordSimOfHCom2_of_fixedFinite 1 1 andOrCircuit hD.2,
    maliciousGMW2WordOfHCom2_emulatesOn_of_syncBarrier andOrCircuit control,
    (maliciousGMW2WordOfHCom2DummyWitness_of_syncBarrier andOrCircuit).close Cset headEnv
      ⟨headEnv_isPPT, trivial⟩,
    (maliciousGMW2WordOfHCom2Witness_of_syncBarrier andOrCircuit _ hD).close Cset headEnv
      ⟨headEnv_isPPT, trivial⟩⟩

/- Concrete `RuntimeBudget` emulation along a polynomial schedule with growing sampler for both
`maliciousGMW2WordOfHCom2DummyConcreteWitness_of_syncBarrier` and
`maliciousGMW2WordOfHCom2_concreteEmulates_of_syncBarrier`, with advantage strictly below `1` at
`κ = 20`. -/
example (Cset : Finset (Fin 2)) :
    let port := maliciousGMW2WordOfHCom2RealNetPort 1 1
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    ∃ S, ∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
        (∀ κ, (maliciousGMW2WordOfHCom2RuntimeSource 1 1 port).tester κ (budget κ)
            dummy Cset headEnv draw ∧
          Game.advantage
            (Computational.sampled
              (exec (maliciousGMW2WordProtocolOfHCom2 1 1 andOrCircuit) dummy Cset headEnv)
              draw κ)
            (Computational.sampled
              (exec (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol
                (maliciousGMW2WordDummySimOfHCom2 1 1 andOrCircuit) Cset headEnv) draw κ) ≤
            hComMulOfHCom2Err (authGMW2MulCap (gmwCap 2 1 1 andOrCircuit)) κ ∧
          Game.advantage
            (Computational.sampled
              (exec (maliciousGMW2WordProtocolOfHCom2 1 1 andOrCircuit) dummy Cset headEnv)
              draw κ)
            (Computational.sampled
              (exec (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol S
                Cset headEnv) draw κ) ≤
            hComMulOfHCom2Err (authGMW2MulCap (gmwCap 2 1 1 andOrCircuit)) κ) ∧
        Game.advantage
          (Computational.sampled
            (exec (maliciousGMW2WordProtocolOfHCom2 1 1 andOrCircuit) dummy Cset headEnv)
            draw 20)
          (Computational.sampled
            (exec (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol S
              Cset headEnv) draw 20) < 1 := by
  intro port draw
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule headEnv_isPPT hdraw (fun _ => 0) (.const 0)
  have wd := maliciousGMW2WordOfHCom2DummyConcreteWitness_of_syncBarrier andOrCircuit
  obtain ⟨S, w⟩ := maliciousGMW2WordOfHCom2_concreteEmulates_of_syncBarrier andOrCircuit port
    dummy (maliciousGMW2WordOfHCom2Source_eligible_dummy 1 1)
  have hcap : authGMW2MulCap (gmwCap 2 1 1 andOrCircuit) 20 = 85 := by
    rw [authGMW2MulCap, gmwCap, gmwCapVal_eq, gmwOutBase_eq]
    decide
  refine ⟨S, budget, hpoly, fun κ => ?_, ?_⟩
  · have ht : (maliciousGMW2WordOfHCom2RuntimeSource 1 1 port).tester κ (budget κ) dummy Cset
        headEnv draw :=
      ⟨trivial, Nat.zero_le _, hrun κ⟩
    exact ⟨ht, wd.bound κ (budget κ) Cset headEnv draw ht,
      w.bound κ (budget κ) Cset headEnv draw ht⟩
  · have ht20 : (maliciousGMW2WordOfHCom2RuntimeSource 1 1 port).tester 20 (budget 20) dummy Cset
        headEnv draw :=
      ⟨trivial, Nat.zero_le _, hrun 20⟩
    refine (w.bound 20 (budget 20) Cset headEnv draw ht20).trans_lt ?_
    norm_num [hComMulOfHCom2Err, mulExtCap, mulSlotStride, mulCheckReps, mulOTLen, hcap]

/- Zero-state `RuntimeBudget` rejection across all adversaries, environments, and samplers. -/
example {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      MaliciousGMW2OfHCom2NetQ MaliciousGMW2OfHCom2NetR Q R)
    (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R)
    (draw : Computational.Sampler) :
    ¬ (maliciousGMW2WordOfHCom2RuntimeSource 1 1 control).tester 0
      ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ A Cset Z draw :=
  fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun

end CslibFrontierTests.Crypto.UCMaliciousGMW2OfHCom2
