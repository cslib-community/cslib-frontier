/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.ExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyRealize
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.UCDHKeyExchange

/-!
# UC Diffie-Hellman key exchange PPT, multi-session, and exec-cut tests
-/

set_option linter.privateModule false

/-!
## Tests for strict-PPT certificates and computational UC emulation of Diffie–Hellman key exchange

Concrete off-image descriptor-decoder checks, explicit port wire-layout checks, non-dummy and
dummy adversary admissibility discharges, concrete execution of a nonempty-reply environment on a
two-group Schnorr family, and full instantiations of `isPPT_dhSim`, `isPPT_compSim_dhSim`,
`isPPT_dhSampledDistinguisher`, `dhDummyWitness_of_ddh`, and `dh_emulatesOn_admissible_of_ddh`.

Note: deterministic binary-input primality testing (AKS) is not formalized in this repository, so
no total deterministic polynomial-time `Decoder schnorrDecodableGroups.encDesc` is constructed over
all binary triples `(p, q, g)`. Instead, we build a concrete `DecodablePrimeOrderGroupFamily`
`twoSchnorrGroups` restricting `schnorrDecodableGroups` to the two real prime-order Schnorr groups
`d23 = (23, 11, 2)` and `d47 = (47, 23, 2)` while retaining `schnorrDecodableGroups`'s exact
binary-triple descriptor encoding `encDesc` and an explicit concrete `Decoder` for it. Because
DDH fails on any finite/constant small-order setup, `twoSchnorrGroups` is used only for concrete
PPT, wire-layout, execution, and admissibility checks without `DDH`;
`dh_emulatesOn_admissible_of_ddh` and `dhDummyWitness_of_ddh` are instantiated parametrically over
`schnorrDecodableGroups` and over arbitrary `DecodablePrimeOrderGroupFamily` instances for any
supplied `descDecoder` and `gen`.
-/

section

namespace CslibFrontierTests.Crypto.UCDHKeyExchangePPT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.UCDHKeyExchange
  (d23 d23_ne_d47 encTwoDesc td23 td47 twoDescDecoder twoSchnorrGroups)

/-! ### Concrete off-image decoder and port wire-layout checks -/

private noncomputable abbrev pPort := keGroupPartyPort twoSchnorrGroups twoDescDecoder
private noncomputable abbrev rPort := dhRealNetPort twoSchnorrGroups twoDescDecoder
private noncomputable abbrev iPort := dhIdealNetPort twoSchnorrGroups twoDescDecoder
private noncomputable abbrev bPort := keBackdoorPort twoSchnorrGroups twoDescDecoder

-- Concrete off-image fallback checks for `twoDescDecoder`.
example :
    twoDescDecoder.decode [] = td23 ∧
      twoDescDecoder.decode [true, false, true] = td23 := by
  constructor
  · have hne : ([] : List Bool) ≠ encTwoDesc td47 := by
      intro h
      have hlen : 0 < (encTwoDesc td47).length := by
        change 0 < (encProd encNat (encProd encNat encNat) (47, 23, 2)).length
        rw [length_encProd]; omega
      rw [← h] at hlen; exact Nat.lt_irrefl 0 hlen
    simp only [twoDescDecoder, beq_iff_eq, hne, ↓reduceIte]; rfl
  · have hne : ([true, false, true] : List Bool) ≠ encTwoDesc td47 := by
      intro h
      have hlen : 3 < (encTwoDesc td47).length := by
        change 3 < (encProd encNat (encProd encNat encNat) (47, 23, 2)).length
        rw [length_encProd, length_encProd]
        have : (encNat 47).length = 6 := by decide
        dsimp only
        omega
      rw [← h] at hlen; simp at hlen
    simp only [twoDescDecoder, beq_iff_eq, hne, ↓reduceIte]; rfl

-- Concrete `keGroupPartyPort` and `keBackdoorPort` wire-layout checks on explicit bit words.
example :
    pPort.query (0, .params) = [false, false] ∧
      pPort.query (1, .key) = [true, true, false, true] ∧
      pPort.queryDecoder.decode [false, false] = (0, .params) ∧
      pPort.queryDecoder.decode [true, true, false, true] = (1, .key) ∧
      bPort.query .status = [false] ∧
      bPort.query (.deliver 1) = [true, false, true] ∧
      bPort.query (.setKey [true, false]) = [true, true, true, false] := by
  have hq0 : pPort.query (0, .params) = [false, false] := by
    rw [pPort, keGroupPartyPort_query]; decide
  have hq1 : pPort.query (1, .key) = [true, true, false, true] := by
    rw [pPort, keGroupPartyPort_query]; decide
  refine ⟨hq0, hq1, ?_, ?_,
    by rw [bPort, keBackdoorPort_query]; decide,
    by rw [bPort, keBackdoorPort_query]; decide,
    by rw [bPort, keBackdoorPort_query]; decide⟩
  · rw [← hq0]; exact pPort.queryDecoder.decode_enc (0, .params)
  · rw [← hq1]; exact pPort.queryDecoder.decode_enc (1, .key)

-- External `module` definitional unfolding of all eight exposed `DHKeyExchange.Ports` definitions,
-- including off-image behavior of `authInputDecoder` on malformed word `[false, true]`.
example :
    encAuthInput (.send [true, false]) = [true, true, false] ∧
      authInputDecoder.decode [false, true] = .send [true] ∧
      (keGroupInputPort twoSchnorrGroups twoDescDecoder).query .key = [true] ∧
      authInputPort.queryDecoder = authInputDecoder ∧
      duplexPartyPort = WordPort.party authInputPort ∧
      duplexBackdoorPort.query (.release 1) = [true, true, false, true] ∧
      (dhRawNetPort twoSchnorrGroups twoDescDecoder).query (.inl ()) = [false] ∧
      (keBackdoorPort twoSchnorrGroups twoDescDecoder).query (.deliver 1) = [true, false, true] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Non-vacuity discharges, concrete execution, and headline theorem instantiations -/

/-- Concrete sampler flipping a constant choice on `twoSchnorrGroups` (`td23` on even `κ`, `td47`
on odd `κ`; only for non-vacuity testing since small-order setups fail DDH). -/
private noncomputable def sampleTwoGen : ℕ → ProbComp twoSchnorrGroups.Desc :=
  fun κ => pure (if κ % 2 == 0 then td23 else td47)

private def constAux : Computational.Sampler := fun _ => pure [true, false]

private theorem isPPTOn_constAux : IsPPTOn encUnary encBits constAux :=
  (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) [true, false]).isPPTOn

-- Direct instantiation of `isPPT_dhSim`, `isPPT_compSim_dhSim`, and `dhSource_eligible_dummy`.
example :
    (dhSim twoSchnorrGroups).IsPPT iPort rPort ∧
      (compSim (dhSim twoSchnorrGroups)
        (dummyAdversary 2 DhRealQ (DhRealR twoSchnorrGroups))).IsPPT iPort rPort ∧
      (dhSource twoSchnorrGroups twoDescDecoder rPort).Eligible rPort
        (dummyAdversary 2 DhRealQ (DhRealR twoSchnorrGroups)) :=
  ⟨isPPT_dhSim twoSchnorrGroups twoDescDecoder,
    isPPT_compSim_dhSim twoSchnorrGroups twoDescDecoder
      (dhAdversaryAdmissible_dummy twoSchnorrGroups twoDescDecoder),
    dhSource_eligible_dummy twoSchnorrGroups twoDescDecoder⟩

-- Concrete non-dummy passive adversary (Bool control port, ignores queries and returns `true`).
private noncomputable def passiveAdv :
    ExecAdversary 2 KeGroupInput (twoSchnorrGroups.Desc ⊕ List Bool) DhNetQ
      (DhNetR twoSchnorrGroups) Bool Bool :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle _ s := pure (true, s) }

private def boolPort : WordPort Bool Bool := ⟨encBool, Decoder.bool, encBool, Decoder.bool⟩

private theorem passiveAdv_admissible :
    DhAdversaryAdmissible twoSchnorrGroups twoDescDecoder boolPort passiveAdv where
  steady :=
    ⟨{ codec := fun _ _ => punitWordCodec
       init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits) []).isPPTOn
       handle := (ComputableInPolyTime.const (encIn := encHandlerCall (encPPTParam 2)
         (encFinite Unit) encBits) (encOut := encProd encBits encBits) (encBool true, []))
         |>.isPPTOn.isOraclePPTOn
       normalize := ComputableInPolyTime.const (encIn := encProd (encPPTParam 2) encBits)
         (encOut := encBits) []
       growth := fun _ _ => 0
       growth_poly := PolyBounded.const 0
       preserve := fun _ _ _ _ hr => by
         unfold wordHandle at hr
         obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
         exact Nat.le_refl 0 }, fun _ _ _ => le_rfl⟩
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ _ => OracleComp.QueriesSatisfy.pure _⟩

private theorem passiveAdv_isReplyBounded :
    Machine.IsReplyBounded passiveAdv (WordInterface.net rPort) (WordInterface.net boolPort) :=
  ⟨fun _ => 1, PolyBounded.const 1, fun _ _ _ _ hx => by
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
    exact le_rfl⟩

private theorem dhSource_tests_passiveAdv (C : Finset (Fin 2))
    {Z : Environment 2 KeGroupInput (twoSchnorrGroups.Desc ⊕ List Bool) Bool Bool}
    (hZ : Z.IsPPT pPort boolPort) :
    (dhSource twoSchnorrGroups twoDescDecoder boolPort).Tests pPort boolPort passiveAdv C Z :=
  ⟨hZ, Computational.ReplyCap.of_global Z C
    (passiveAdv_isReplyBounded.liftRight (iL := WordInterface.net pPort))⟩

-- Nonempty-reply environment: asks honest party `0` for `.params` and accepts only
-- `some (.inl td47)`.
private noncomputable def accept47 (r : Option (twoSchnorrGroups.Desc ⊕ List Bool)) : Bool :=
  pPort.reply r == pPort.reply (some (.inl td47))

private theorem accept47_eq_true_iff (r : Option (twoSchnorrGroups.Desc ⊕ List Bool)) :
    accept47 r = true ↔ r = some (.inl td47) := by
  unfold accept47
  rw [beq_iff_eq]
  exact pPort.reply.injective.eq_iff

private theorem accept47_td23 : accept47 (some (.inl td23)) = false := by
  cases h : accept47 (some (.inl td23)) with
  | false => rfl
  | true =>
    have hEq := (accept47_eq_true_iff _).mp h
    exact (d23_ne_d47 (congrArg Subtype.val (Sum.inl.inj (Option.some.inj hEq)))).elim

private theorem accept47_td47 : accept47 (some (.inl td47)) = true :=
  (accept47_eq_true_iff _).mpr rfl

private noncomputable def params47Env {AdvQ AdvR : Type} :
    Environment 2 KeGroupInput (twoSchnorrGroups.Desc ⊕ List Bool) AdvQ AdvR :=
  fun _ _ => accept47 <$> queryParty (0 : Fin 2) .params

private theorem isPPT_params47Env {AdvQ AdvR : Type} (adv : WordPort AdvQ AdvR) :
    (params47Env (AdvQ := AdvQ) (AdvR := AdvR)).IsPPT pPort adv := by
  have hrb : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hacc : ComputableInPolyTime accept47 pPort.reply encBool :=
    (ComputableInPolyTime.beq ComputableInPolyTime.id'
      (.const (pPort.reply (some (.inl td47))))).comp
      (ComputableInPolyTime.of_eq (encIn := pPort.reply) (encOut := encBits)
        (f := pPort.reply) fun _ => rfl)
  have hq : IsOraclePPTOn (Operation := Unit ⊕ Unit) encEnvParam pPort.reply fun e =>
      pPort.replyDecoder.decode <$>
        (List.take e.replyBound <$>
          ProbOracleComp.query (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool)
            (.inl (), pPort.query (0, .params))) :=
    (IsOraclePPTOn.query_take (Sum.inl () : Unit ⊕ Unit)
      (.const (pPort.query (0, .params))) hrb).map
      pPort.replyDecoder.computableInPolyTime
  refine (hq.map hacc).congr fun e _ o t => ?_
  simp only [params47Env, queryParty, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.exec,
    WordInterface.sum, WordInterface.net]
  rfl

private theorem eval_exec_dhReal_params47 {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KeGroupInput (twoSchnorrGroups.Desc ⊕ List Bool) DhNetQ
      (DhNetR twoSchnorrGroups) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (sA : (A κ ∅).State) (hinit : (A κ ∅).init = pure sA) :
    (exec (dhReal twoSchnorrGroups sampleTwoGen) A ∅ params47Env κ z).eval =
      PMF.pure (if κ % 2 == 0 then false else true) := by
  rw [exec_eq_exec_dummy, exec_dummyAdversary]
  have habs : absorbAdversary ∅ A params47Env κ z = params47Env κ z := by
    change (ProbOracleComp.sample (A κ ∅).init >>= fun s =>
      Prod.fst <$> (liftAdversary (A κ ∅)).runFrom
        (accept47 <$> queryParty (0 : Fin 2) KeGroupInput.params) s) =
        accept47 <$> queryParty (0 : Fin 2) KeGroupInput.params
    rw [hinit, ProbOracleComp.sample_pure, pure_bind]
    erw [Machine.runFrom_map, Machine.runFrom_query]
    change Prod.fst <$> (Prod.map accept47 id <$>
      ((fun r => (r, sA)) <$> queryParty (0 : Fin 2) KeGroupInput.params)) = _
    simp only [Functor.map_map, Prod.map_apply]
  rw [habs]
  change (Machine.closeProgram
    (ProbOracleComp.sample (dhRealMachine twoSchnorrGroups sampleTwoGen κ ∅).init >>= fun s =>
      Prod.fst <$> (dhRealMachine twoSchnorrGroups sampleTwoGen κ ∅).runFrom
        (accept47 <$> queryParty (0 : Fin 2) KeGroupInput.params) s)).eval = _
  have hstep (s : (dhRealMachine twoSchnorrGroups sampleTwoGen κ ∅).State) :
      Prod.fst <$> (dhRealMachine twoSchnorrGroups sampleTwoGen κ ∅).runFrom
        (accept47 <$> queryParty (0 : Fin 2) KeGroupInput.params) s =
        pure (accept47 (some (.inl s.1.desc))) := by
    rw [Machine.runFrom_map, Machine.runFrom_query]
    erw [dhRealMachine_handle_params _ _ _ _ (Finset.notMem_empty 0) s.1 s.2]
    rfl
  simp_rw [hstep, Machine.closeProgram_bind, Machine.closeProgram_sample,
    Machine.closeProgram_pure]
  have hfin :
      ((dhRealMachine twoSchnorrGroups sampleTwoGen κ ∅).init >>= fun s =>
        pure (accept47 (some (.inl s.1.desc)))) =
        (do
          let d ← sampleTwoGen κ
          let _ ← twoSchnorrGroups.sampleExp κ d
          let _ ← twoSchnorrGroups.sampleExp κ d
          pure (accept47 (some (.inl d)))) := by
    simp only [dhRealMachine, corruptRouter, dhReal, compose, hybridWrap, dhProtocol, fauthDuplex,
      IdealFunctionality.toProtocol, Machine.comp, bind_assoc, pure_bind]
  rw [hfin]
  simp only [sampleTwoGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_const]
  cases κ % 2 == 0
  · simp [accept47_td47]
  · simp [accept47_td23]

-- Concrete nonempty-reply tester admission, `isPPT_dhSampledDistinguisher` (both `dummyAdversary`
-- and `passiveAdv`), and execution outputs without DDH: `false` at `κ = 0`, `true` at `κ = 1`.
example :
    (dhSource twoSchnorrGroups twoDescDecoder rPort).Tests pPort rPort
        (dummyAdversary 2 DhRealQ (DhRealR twoSchnorrGroups)) ∅ params47Env ∧
      (dhSampledDistinguisher twoSchnorrGroups
        (dummyAdversary 2 DhRealQ (DhRealR twoSchnorrGroups)) params47Env constAux).IsPPT ∧
      (dhSource twoSchnorrGroups twoDescDecoder boolPort).Tests pPort boolPort
        passiveAdv ∅ params47Env ∧
      (dhSampledDistinguisher twoSchnorrGroups passiveAdv params47Env constAux).IsPPT ∧
      (exec (dhReal twoSchnorrGroups sampleTwoGen)
        (dummyAdversary 2 DhRealQ (DhRealR twoSchnorrGroups)) ∅ params47Env 0 []).eval =
        PMF.pure false ∧
      (exec (dhReal twoSchnorrGroups sampleTwoGen)
        (dummyAdversary 2 DhRealQ (DhRealR twoSchnorrGroups)) ∅ params47Env 1 []).eval =
        PMF.pure true ∧
      (exec (dhReal twoSchnorrGroups sampleTwoGen) passiveAdv ∅ params47Env 0 []).eval =
        PMF.pure false ∧
      (exec (dhReal twoSchnorrGroups sampleTwoGen) passiveAdv ∅ params47Env 1 []).eval =
        PMF.pure true := by
  have hdElig := dhSource_eligible_dummy twoSchnorrGroups twoDescDecoder
  have hdTest := dhSource_tests_dummy twoSchnorrGroups twoDescDecoder ∅ (isPPT_params47Env rPort)
  have hpTest := dhSource_tests_passiveAdv ∅ (isPPT_params47Env boolPort)
  refine ⟨hdTest,
    isPPT_dhSampledDistinguisher twoSchnorrGroups twoDescDecoder
      hdElig.1 hdTest.1 hdTest.2 isPPTOn_constAux,
    hpTest,
    isPPT_dhSampledDistinguisher twoSchnorrGroups twoDescDecoder
      ⟨passiveAdv_admissible.steady.choose⟩ hpTest.1 hpTest.2 isPPTOn_constAux,
    ?_, ?_, ?_, ?_⟩
  · simpa using eval_exec_dhReal_params47
      (dummyAdversary 2 DhRealQ (DhRealR twoSchnorrGroups)) 0 [] PUnit.unit rfl
  · simpa using eval_exec_dhReal_params47
      (dummyAdversary 2 DhRealQ (DhRealR twoSchnorrGroups)) 1 [] PUnit.unit rfl
  · simpa using eval_exec_dhReal_params47 passiveAdv 0 [] PUnit.unit rfl
  · simpa using eval_exec_dhReal_params47 passiveAdv 1 [] PUnit.unit rfl

-- Verify `isPPT_compSim_dhSim` and eligibility for the non-dummy adversary (`boolPort`).
example : (compSim (dhSim twoSchnorrGroups) passiveAdv).IsPPT iPort boolPort :=
  isPPT_compSim_dhSim twoSchnorrGroups twoDescDecoder passiveAdv_admissible

example : (dhSource twoSchnorrGroups twoDescDecoder boolPort).Eligible boolPort passiveAdv :=
  ⟨⟨passiveAdv_admissible.steady.choose⟩, passiveAdv_admissible⟩

-- Parametric instantiation over full `schnorrDecodableGroups` for any `descDecoder` and `gen`.
example (descDecoder : Decoder schnorrDecodableGroups.encDesc)
    (gen : ℕ → ProbComp schnorrDecodableGroups.Desc)
    (hddh : schnorrDecodableGroups.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)) :
    Computational.EmulatesOn
      (keGroupPartyPort schnorrDecodableGroups descDecoder)
      (dhRealNetPort schnorrDecodableGroups descDecoder)
      (dhSource schnorrDecodableGroups descDecoder
        (dhRealNetPort schnorrDecodableGroups descDecoder))
      (dhTarget schnorrDecodableGroups descDecoder DhRealQ (DhRealR schnorrDecodableGroups))
      (dhReal schnorrDecodableGroups gen) (fkeGroup schnorrDecodableGroups gen).toProtocol :=
  dh_emulatesOn_admissible_of_ddh schnorrDecodableGroups descDecoder gen
    (dhRealNetPort schnorrDecodableGroups descDecoder) hddh

-- Parametric ordinary-`module` instantiation of `dh_emulatesOn_admissible_of_ddh` and
-- `dhDummyWitness_of_ddh` over an arbitrary `DecodablePrimeOrderGroupFamily` `F`.
example (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => (gen n).eval)) :
    Computational.EmulatesOn (keGroupPartyPort F descDecoder) (dhRealNetPort F descDecoder)
        (dhSource F descDecoder (dhRealNetPort F descDecoder))
        (dhTarget F descDecoder DhRealQ (DhRealR F))
        (dhReal F gen) (fkeGroup F gen).toProtocol ∧
      Computational.Witness (keGroupPartyPort F descDecoder) (dhRealNetPort F descDecoder)
        (dhSource F descDecoder (dhRealNetPort F descDecoder))
        (dhTarget F descDecoder DhRealQ (DhRealR F))
        (dhReal F gen) (fkeGroup F gen).toProtocol
        (dummyAdversary 2 DhRealQ (DhRealR F)) (dhSim F) :=
  ⟨dh_emulatesOn_admissible_of_ddh F descDecoder gen (dhRealNetPort F descDecoder) hddh,
    dhDummyWitness_of_ddh F descDecoder gen hddh⟩

end CslibFrontierTests.Crypto.UCDHKeyExchangePPT

end

/-!
## Tests for tight multi-session UC Diffie–Hellman key exchange

Concrete multi-session non-interference, port wire-layout checks, non-dummy and dummy adversary
admissibility and tester discharges, and concrete execution of a nonempty-reply multi-session
environment on `twoSchnorrGroups` (`SID := Bool`).

Note: `twoSchnorrGroups` is a finite constant family used only for concrete PPT, wire-layout,
execution, and admissibility checks without `DDH` (any finite/constant setup fails DDH).
-/
namespace CslibFrontierTests.Crypto.UCMultiDHKeyExchange

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal
open CslibFrontierTests.Crypto.UCDHKeyExchange
  (d23_ne_d47 td23 td47 twoDescDecoder twoSchnorrGroups)

/-! ### Multi-session non-interference and port roundtrips -/

private noncomputable abbrev pPort :=
  keGroupMultiPartyPort twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool

private noncomputable abbrev rPort :=
  dhMultiRealNetPort twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool

private noncomputable abbrev bPort :=
  keMultiBackdoorPort twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool

-- Multi-session non-interference: updating distinct `Bool` sessions keeps each session's
-- `KeState` and `DhSessionState` isolated via `assocGet_assocSet`.
example (s0 s1 : DhSessionState) (h01 : s0 ≠ s1) (k0 k1 : KeState) (hk01 : k0 ≠ k1) :
    let m := assocSet (assocSet ([] : List (Bool × DhSessionState)) false s0) true s1
    let mk := assocSet (assocSet ([] : List (Bool × KeState)) false k0) true k1
    assocGet m false = some s0 ∧ assocGet m true = some s1 ∧ assocGet m false ≠ assocGet m true ∧
      assocGet mk false = some k0 ∧ assocGet mk true = some k1 ∧
      assocGet mk false ≠ assocGet mk true := by
  intro m mk
  have hfalse : assocGet m false = some s0 := by
    dsimp only [m]
    rw [assocGet_assocSet_ne _ (by decide : false ≠ true), assocGet_assocSet_self]
  have htrue : assocGet m true = some s1 := assocGet_assocSet_self ..
  have hkfalse : assocGet mk false = some k0 := by
    dsimp only [mk]
    rw [assocGet_assocSet_ne _ (by decide : false ≠ true), assocGet_assocSet_self]
  have hktrue : assocGet mk true = some k1 := assocGet_assocSet_self ..
  exact ⟨hfalse, htrue, fun h => h01 (Option.some.inj (hfalse.symm.trans (h.trans htrue))),
    hkfalse, hktrue, fun h => hk01 (Option.some.inj (hkfalse.symm.trans (h.trans hktrue)))⟩

-- Concrete multi-session wire-layout and explicit bitstring decoder checks over `SID := Bool`.
example :
    pPort.query (0, ⟨false, .params⟩) = [false, true, false, false, false] ∧
      pPort.query (1, ⟨true, .key⟩) = [true, true, false, true, true, false, true] ∧
      bPort.query (.inl ()) = [false] ∧
      bPort.query (.inr ⟨true, .status⟩) = [true, true, true, false, false] ∧
      rPort.query (.inr (.inl ())) = [true, false] ∧
      pPort.queryDecoder.decode [false, true, false, false, false] = (0, ⟨false, .params⟩) ∧
      pPort.queryDecoder.decode [true, true, false, true, true, false, true] = (1, ⟨true, .key⟩) ∧
      bPort.queryDecoder.decode [false] = .inl () ∧
      bPort.queryDecoder.decode [true, true, true, false, false] = .inr ⟨true, .status⟩ ∧
      rPort.queryDecoder.decode [true, false] = .inr (.inl ()) := by
  have hp0 : pPort.query (0, ⟨false, .params⟩) = [false, true, false, false, false] := by
    simp only [pPort, keGroupMultiPartyPort, WordPort.party, keGroupMultiInputPort_query,
      keGroupInputPort]
    decide
  have hp1 : pPort.query (1, ⟨true, .key⟩) = [true, true, false, true, true, false, true] := by
    simp only [pPort, keGroupMultiPartyPort, WordPort.party, keGroupMultiInputPort_query,
      keGroupInputPort]
    decide
  have hb0 : bPort.query (.inl ()) = [false] := by
    simp only [bPort, keMultiBackdoorPort_query]
    decide
  have hb1 : bPort.query (.inr ⟨true, .status⟩) = [true, true, true, false, false] := by
    simp only [bPort, keMultiBackdoorPort_query]
    decide
  have hr0 : rPort.query (.inr (.inl ())) = [true, false] := by
    simp only [rPort, dhMultiRealNetPort, WordPort.sum, encSum_inr, dhMultiRawNetPort_query]
    decide
  refine ⟨hp0, hp1, hb0, hb1, hr0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hp0]
    exact pPort.queryDecoder.decode_enc _
  · rw [← hp1]
    exact pPort.queryDecoder.decode_enc _
  · rw [← hb0]
    exact bPort.queryDecoder.decode_enc _
  · rw [← hb1]
    exact bPort.queryDecoder.decode_enc _
  · rw [← hr0]
    exact rPort.queryDecoder.decode_enc _

/-! ### Sampler and concrete execution checks -/

private noncomputable def sampleTwoGen : ℕ → ProbComp twoSchnorrGroups.Desc :=
  fun κ => pure (if κ == 0 then td23 else td47)

private theorem isPPTOn_sampleTwoGen :
    IsPPTOn encUnary twoSchnorrGroups.encDesc sampleTwoGen := by
  have hcond : ComputableInPolyTime (fun κ : ℕ => κ == 0) encUnary encBool :=
    ComputableInPolyTime.unary_beq ComputableInPolyTime.id' (.const 0)
  exact (hcond.ite' (.const td23) (.const td47)).isPPTOn

-- Concrete non-dummy passive adversary (`Bool` control port, ignores queries and returns `true`).
private noncomputable def passiveAdv :
    ExecAdversary 2 (SubSessionInput Bool KeGroupInput) (twoSchnorrGroups.Desc ⊕ List Bool)
      (DhMultiNetQ Bool) (DhNetR twoSchnorrGroups) Bool Bool :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle _ s := pure (true, s) }

private def boolPort : WordPort Bool Bool := ⟨encBool, Decoder.bool, encBool, Decoder.bool⟩

private theorem passiveAdv_admissible :
    DhMultiAdversaryAdmissible twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool
      boolPort passiveAdv where
  steady :=
    ⟨{ codec := fun _ _ => punitWordCodec
       init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits) []).isPPTOn
       handle := (ComputableInPolyTime.const (encIn := encHandlerCall (encPPTParam 2)
         (encFinite Unit) encBits) (encOut := encProd encBits encBits) (encBool true, []))
         |>.isPPTOn.isOraclePPTOn
       normalize := ComputableInPolyTime.const (encIn := encProd (encPPTParam 2) encBits)
         (encOut := encBits) []
       growth := fun _ _ => 0
       growth_poly := PolyBounded.const 0
       preserve := fun _ _ _ _ hr => by
         unfold wordHandle at hr
         obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
         exact Nat.le_refl 0 }, fun _ _ _ => le_rfl⟩
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

private theorem passiveAdv_isReplyBounded :
    Machine.IsReplyBounded passiveAdv (WordInterface.net rPort) (WordInterface.net boolPort) :=
  ⟨fun _ => 1, PolyBounded.const 1, fun _ _ _ _ hx => by
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
    exact le_rfl⟩

private theorem dhMultiSource_tests_passiveAdv (C : Finset (Fin 2))
    {Z : Environment 2 (SubSessionInput Bool KeGroupInput) (twoSchnorrGroups.Desc ⊕ List Bool)
      Bool Bool}
    (hZ : Z.IsPPT pPort boolPort) :
    (dhMultiSource twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool
      boolPort).Tests pPort boolPort passiveAdv C Z :=
  ⟨hZ, Computational.ReplyCap.of_global Z C
    (passiveAdv_isReplyBounded.liftRight (iL := WordInterface.net pPort))⟩

-- Nonempty-reply multi-session environment: asks honest party `0` on session `true` for `.params`
-- and accepts only `some (.inl td47)`.
private noncomputable def accept47 (r : Option (twoSchnorrGroups.Desc ⊕ List Bool)) : Bool :=
  pPort.reply r == pPort.reply (some (.inl td47))

private theorem accept47_eq_true_iff (r : Option (twoSchnorrGroups.Desc ⊕ List Bool)) :
    accept47 r = true ↔ r = some (.inl td47) := by
  unfold accept47
  rw [beq_iff_eq]
  exact pPort.reply.injective.eq_iff

private theorem accept47_td23 : accept47 (some (.inl td23)) = false := by
  cases h : accept47 (some (.inl td23)) with
  | false => rfl
  | true =>
    have hEq := (accept47_eq_true_iff _).mp h
    exact (d23_ne_d47 (congrArg Subtype.val (Sum.inl.inj (Option.some.inj hEq)))).elim

private theorem accept47_td47 : accept47 (some (.inl td47)) = true :=
  (accept47_eq_true_iff _).mpr rfl

private noncomputable def params47Env {AdvQ AdvR : Type} :
    Environment 2 (SubSessionInput Bool KeGroupInput) (twoSchnorrGroups.Desc ⊕ List Bool)
      AdvQ AdvR :=
  fun _ _ => accept47 <$> queryParty (0 : Fin 2) ⟨true, .params⟩

private theorem isPPT_params47Env {AdvQ AdvR : Type} (adv : WordPort AdvQ AdvR) :
    (params47Env (AdvQ := AdvQ) (AdvR := AdvR)).IsPPT pPort adv := by
  have hrb : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hacc : ComputableInPolyTime accept47 pPort.reply encBool :=
    (ComputableInPolyTime.beq ComputableInPolyTime.id'
      (.const (pPort.reply (some (.inl td47))))).comp
      (ComputableInPolyTime.of_eq (encIn := pPort.reply) (encOut := encBits)
        (f := pPort.reply) fun _ => rfl)
  have hq : IsOraclePPTOn (Operation := Unit ⊕ Unit) encEnvParam pPort.reply fun e =>
      pPort.replyDecoder.decode <$>
        (List.take e.replyBound <$>
          ProbOracleComp.query (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool)
            (.inl (), pPort.query (0, ⟨true, .params⟩))) :=
    (IsOraclePPTOn.query_take (Sum.inl () : Unit ⊕ Unit)
      (.const (pPort.query (0, ⟨true, .params⟩))) hrb).map
      pPort.replyDecoder.computableInPolyTime
  refine (hq.map hacc).congr fun e _ o t => ?_
  simp only [params47Env, queryParty, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.exec,
    WordInterface.sum, WordInterface.net]
  rfl

private theorem eval_exec_dhMultiReal_params47 {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput Bool KeGroupInput) (twoSchnorrGroups.Desc ⊕ List Bool)
      (DhMultiNetQ Bool) (DhNetR twoSchnorrGroups) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (sA : (A κ ∅).State) (hinit : (A κ ∅).init = pure sA) :
    (exec (dhMultiReal twoSchnorrGroups sampleTwoGen Bool) A ∅ params47Env κ z).eval =
      PMF.pure (if κ == 0 then false else true) := by
  rw [exec_eq_exec_dummy, exec_dummyAdversary]
  have habs : absorbAdversary ∅ A params47Env κ z = params47Env κ z := by
    change (ProbOracleComp.sample (A κ ∅).init >>= fun s =>
      Prod.fst <$> (liftAdversary (A κ ∅)).runFrom
        (accept47 <$> queryParty (0 : Fin 2)
          ({ ssid := true, input := .params } : SubSessionInput Bool KeGroupInput)) s) =
        accept47 <$> queryParty (0 : Fin 2)
          ({ ssid := true, input := .params } : SubSessionInput Bool KeGroupInput)
    rw [hinit, ProbOracleComp.sample_pure, pure_bind]
    erw [Machine.runFrom_map, Machine.runFrom_query]
    change Prod.fst <$> (Prod.map accept47 id <$>
      ((fun r => (r, sA)) <$> queryParty (0 : Fin 2)
        ({ ssid := true, input := .params } : SubSessionInput Bool KeGroupInput))) = _
    simp only [Functor.map_map, Prod.map_apply]
  rw [habs]
  change (Machine.closeProgram
    (ProbOracleComp.sample (dhMultiRealMachine twoSchnorrGroups sampleTwoGen Bool κ ∅).init >>=
      fun s => Prod.fst <$>
        (dhMultiRealMachine twoSchnorrGroups sampleTwoGen Bool κ ∅).runFrom
          (accept47 <$> queryParty (0 : Fin 2) ⟨true, .params⟩) s)).eval = _
  have hstep (s : (dhMultiRealMachine twoSchnorrGroups sampleTwoGen Bool κ ∅).State) :
      Prod.fst <$> (dhMultiRealMachine twoSchnorrGroups sampleTwoGen Bool κ ∅).runFrom
        (accept47 <$> queryParty (0 : Fin 2) ⟨true, .params⟩) s =
        pure (accept47 (some (.inl s.1.desc))) := by
    rw [Machine.runFrom_map, Machine.runFrom_query]
    erw [dhMultiRealMachine_handle_inl_params twoSchnorrGroups sampleTwoGen κ ∅
      (Finset.notMem_empty 0) true s]
    rfl
  simp_rw [hstep, Machine.closeProgram_bind, Machine.closeProgram_sample,
    Machine.closeProgram_pure]
  have hfin :
      ((dhMultiRealMachine twoSchnorrGroups sampleTwoGen Bool κ ∅).init >>= fun s =>
        pure (accept47 (some (.inl s.1.desc)))) =
        (sampleTwoGen κ >>= fun d => pure (accept47 (some (.inl d)))) := by
    simp only [dhMultiRealMachine, corruptRouter, dhMultiReal, compose, hybridWrap, dhMultiProtocol,
      IdealFunctionality.multiSessionProtocol, Machine.comp, bind_assoc, pure_bind]
  rw [hfin]
  simp only [sampleTwoGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  cases κ == 0
  · simp [accept47_td47]
  · simp [accept47_td23]

-- Concrete multi-session tester admissions and execution outputs without DDH (`false` at `κ = 0`,
-- `true` at `κ = 1`), alongside `sampleTwoGen` PPT and `passiveAdv` admissibility/eligibility.
example :
    IsPPTOn encUnary twoSchnorrGroups.encDesc sampleTwoGen ∧
      (dhMultiSource twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool rPort).Tests
        pPort rPort (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups))
        ∅ params47Env ∧
      (dhMultiSource twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool boolPort).Tests
        pPort boolPort passiveAdv ∅ params47Env ∧
      (dhMultiSource twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool boolPort).Eligible
        boolPort passiveAdv ∧
      (exec (dhMultiReal twoSchnorrGroups sampleTwoGen Bool)
        (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups))
        ∅ params47Env 0 []).eval = PMF.pure false ∧
      (exec (dhMultiReal twoSchnorrGroups sampleTwoGen Bool)
        (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups))
        ∅ params47Env 1 []).eval = PMF.pure true ∧
      (exec (dhMultiReal twoSchnorrGroups sampleTwoGen Bool)
        passiveAdv ∅ params47Env 0 []).eval = PMF.pure false ∧
      (exec (dhMultiReal twoSchnorrGroups sampleTwoGen Bool)
        passiveAdv ∅ params47Env 1 []).eval = PMF.pure true := by
  refine ⟨isPPTOn_sampleTwoGen,
    dhMultiSource_tests_dummy twoSchnorrGroups twoDescDecoder Decoder.bool ∅
      (isPPT_params47Env rPort),
    dhMultiSource_tests_passiveAdv ∅ (isPPT_params47Env boolPort),
    ⟨⟨passiveAdv_admissible.steady.choose⟩, passiveAdv_admissible⟩,
    ?_, ?_, ?_, ?_⟩
  · simpa using eval_exec_dhMultiReal_params47
      (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups)) 0 [] PUnit.unit rfl
  · simpa using eval_exec_dhMultiReal_params47
      (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups)) 1 [] PUnit.unit rfl
  · simpa using eval_exec_dhMultiReal_params47 passiveAdv 0 [] PUnit.unit rfl
  · simpa using eval_exec_dhMultiReal_params47 passiveAdv 1 [] PUnit.unit rfl

/-! ### Concrete `RuntimeBudget` security, extraction, and impossibility checks -/

private noncomputable def twoGroupStepCheck (a : ℕ) (d : twoSchnorrGroups.Desc)
    (u v w : List Bool) : Bool :=
  if u == twoSchnorrGroups.smul
      (d, a, twoSchnorrGroups.encode d (twoSchnorrGroups.generator d)) then
    if twoSchnorrGroups.isElem (d, v) then w == twoSchnorrGroups.smul (d, a, v) else false
  else false

private noncomputable def twoGroupDDHCheckAux :
    ℕ → twoSchnorrGroups.Desc → List Bool → List Bool → List Bool → Bool
  | 0, _, _, _, _ => false
  | a + 1, d, u, v, w =>
    if twoGroupDDHCheckAux a d u v w then true else twoGroupStepCheck a d u v w

private noncomputable def twoGroupDDHCheck (d : twoSchnorrGroups.Desc)
    (u v w : List Bool) : Bool :=
  twoGroupDDHCheckAux 23 d u v w

private theorem twoGroupStepCheck_eq_true_iff (a : ℕ) (d : twoSchnorrGroups.Desc)
    (u v w : List Bool) :
    twoGroupStepCheck a d u v w = true ↔
      u = twoSchnorrGroups.smul
          (d, a, twoSchnorrGroups.encode d (twoSchnorrGroups.generator d)) ∧
        twoSchnorrGroups.isElem (d, v) = true ∧ w = twoSchnorrGroups.smul (d, a, v) := by
  unfold twoGroupStepCheck
  split_ifs with hu hv <;> simp_all [beq_iff_eq]

private theorem twoGroupDDHCheckAux_eq_true_iff (n : ℕ) (d : twoSchnorrGroups.Desc)
    (u v w : List Bool) :
    twoGroupDDHCheckAux n d u v w = true ↔
      ∃ a < n, twoGroupStepCheck a d u v w = true := by
  induction n with
  | zero => simp [twoGroupDDHCheckAux]
  | succ k ih =>
    unfold twoGroupDDHCheckAux
    by_cases hk : twoGroupDDHCheckAux k d u v w = true
    · obtain ⟨a, ha, hstep⟩ := ih.mp hk
      simp only [hk, ↓reduceIte, true_iff]
      exact ⟨a, Nat.lt_succ_of_lt ha, hstep⟩
    · simp only [hk]
      constructor
      · intro hstep; exact ⟨k, Nat.lt_succ_self k, hstep⟩
      · rintro ⟨a, ha, hstep⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
        · exact absurd (ih.mpr ⟨a, hlt, hstep⟩) hk
        · exact hstep

private theorem twoSchnorrGroups_order_le (d : twoSchnorrGroups.Desc) :
    twoSchnorrGroups.order d ≤ 23 := by
  rcases d with ⟨raw, rfl | rfl⟩ <;>
    simp [twoSchnorrGroups, schnorrDecodableGroups, schnorrGroups,
      CslibFrontierTests.Crypto.UCDHKeyExchange.d23,
      CslibFrontierTests.Crypto.UCDHKeyExchange.d47]

private theorem twoGroupDDHCheck_real (κ : ℕ) :
    ∀ d ∈ (sampleTwoGen κ).eval.support, ∀ a b : ZMod (twoSchnorrGroups.order d),
      twoGroupDDHCheck d (twoSchnorrGroups.encode d (a • twoSchnorrGroups.generator d))
        (twoSchnorrGroups.encode d (b • twoSchnorrGroups.generator d))
        (twoSchnorrGroups.encode d ((a * b) • twoSchnorrGroups.generator d)) = true := by
  intro d _ a b
  unfold twoGroupDDHCheck
  rw [twoGroupDDHCheckAux_eq_true_iff]
  refine ⟨a.val, lt_of_lt_of_le (ZMod.val_lt a) (twoSchnorrGroups_order_le d), ?_⟩
  rw [twoGroupStepCheck_eq_true_iff]
  refine ⟨?_, twoSchnorrGroups.isElem_encode d _, ?_⟩
  · rw [twoSchnorrGroups.smul_encode, ZMod.natCast_zmod_val a]
  · rw [twoSchnorrGroups.smul_encode, ZMod.natCast_zmod_val a, smul_smul]

private theorem twoGroupDDHCheck_uniq (d : twoSchnorrGroups.Desc) (u v w₁ w₂ : List Bool)
    (h₁ : twoGroupDDHCheck d u v w₁ = true) (h₂ : twoGroupDDHCheck d u v w₂ = true) :
    w₁ = w₂ := by
  unfold twoGroupDDHCheck at h₁ h₂
  rw [twoGroupDDHCheckAux_eq_true_iff] at h₁ h₂
  obtain ⟨a₁, _, h₁'⟩ := h₁
  obtain ⟨a₂, _, h₂'⟩ := h₂
  rw [twoGroupStepCheck_eq_true_iff] at h₁' h₂'
  rcases h₁' with ⟨hu₁, hv, hw₁⟩
  rcases h₂' with ⟨hu₂, _, hw₂⟩
  have heq_u :
      twoSchnorrGroups.smul (d, a₁, twoSchnorrGroups.encode d (twoSchnorrGroups.generator d)) =
      twoSchnorrGroups.smul (d, a₂, twoSchnorrGroups.encode d (twoSchnorrGroups.generator d)) :=
    hu₁.symm.trans hu₂
  rw [twoSchnorrGroups.smul_encode, twoSchnorrGroups.smul_encode] at heq_u
  have ha : (a₁ : ZMod (twoSchnorrGroups.order d)) = (a₂ : ZMod (twoSchnorrGroups.order d)) :=
    twoSchnorrGroups.smul_generator_injective d (twoSchnorrGroups.encode_injective d heq_u)
  obtain ⟨y, _, rfl⟩ := twoSchnorrGroups.exists_decode_eq_some_of_isElem hv
  rw [hw₁, hw₂, twoSchnorrGroups.smul_encode, twoSchnorrGroups.smul_encode, ha]

private theorem computableInPolyTime_twoGroupDDHCheck :
    ComputableInPolyTime (fun x : twoSchnorrGroups.Desc × List Bool × List Bool × List Bool =>
      twoGroupDDHCheck x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encProd twoSchnorrGroups.encDesc (encProd encBits (encProd encBits encBits))) encBool := by
  let enc := encProd twoSchnorrGroups.encDesc (encProd encBits (encProd encBits encBits))
  let x := ComputableInPolyTime.id' (encIn := enc)
  have hd : ComputableInPolyTime
      (fun p : twoSchnorrGroups.Desc × List Bool × List Bool × List Bool => p.1)
      enc twoSchnorrGroups.encDesc := x.fst'
  have hu : ComputableInPolyTime
      (fun p : twoSchnorrGroups.Desc × List Bool × List Bool × List Bool => p.2.1)
      enc encBits := x.snd'.fst'
  have hv : ComputableInPolyTime
      (fun p : twoSchnorrGroups.Desc × List Bool × List Bool × List Bool => p.2.2.1)
      enc encBits := x.snd'.snd'.fst'
  have hw : ComputableInPolyTime
      (fun p : twoSchnorrGroups.Desc × List Bool × List Bool × List Bool => p.2.2.2)
      enc encBits := x.snd'.snd'.snd'
  have hg := twoSchnorrGroups.computableInPolyTime_encode_generator hd
  have hvis := twoSchnorrGroups.computableInPolyTime_isElem_app hd hv
  have hstep : ∀ a : ℕ, ComputableInPolyTime
      (fun p : twoSchnorrGroups.Desc × List Bool × List Bool × List Bool =>
        twoGroupStepCheck a p.1 p.2.1 p.2.2.1 p.2.2.2) enc encBool := fun a => by
    have hsm1 := twoSchnorrGroups.computableInPolyTime_smul_comp hd (.const a) hg
    have hsm2 := twoSchnorrGroups.computableInPolyTime_smul_comp hd (.const a) hv
    exact (ComputableInPolyTime.beq hu hsm1).ite'
      (hvis.ite' (ComputableInPolyTime.beq hw hsm2) (.const false)) (.const false)
  have haux : ∀ n : ℕ, ComputableInPolyTime
      (fun p : twoSchnorrGroups.Desc × List Bool × List Bool × List Bool =>
        twoGroupDDHCheckAux n p.1 p.2.1 p.2.2.1 p.2.2.2) enc encBool := fun n => by
    induction n with
    | zero => exact .const false
    | succ k ih => exact ih.ite' (.const true) (hstep k)
  exact haux 23

private theorem sampleTwoGen_invOrder_le (κ : ℕ) :
    (∑' d : twoSchnorrGroups.Desc,
      (sampleTwoGen κ).eval d * (twoSchnorrGroups.order d : ℝ≥0∞)⁻¹).toNNReal ≤
      (11 : ℝ≥0)⁻¹ := by
  let d₀ : twoSchnorrGroups.Desc := if κ == 0 then td23 else td47
  have hev : (sampleTwoGen κ).eval = PMF.pure d₀ := by
    simp [sampleTwoGen, d₀, ProbComp.eval_pure]
  rw [hev]
  have hts : (∑' d : twoSchnorrGroups.Desc,
      PMF.pure d₀ d * (twoSchnorrGroups.order d : ℝ≥0∞)⁻¹) =
      (twoSchnorrGroups.order d₀ : ℝ≥0∞)⁻¹ := by
    simp [PMF.pure_apply]
  rw [hts]
  have h11 : 11 ≤ twoSchnorrGroups.order d₀ := by
    cases hκ : (κ == 0) <;>
      simp [d₀, hκ, twoSchnorrGroups, schnorrDecodableGroups, schnorrGroups, td23, td47,
        CslibFrontierTests.Crypto.UCDHKeyExchange.d23,
        CslibFrontierTests.Crypto.UCDHKeyExchange.d47]
  have hle : (twoSchnorrGroups.order d₀ : ℝ≥0∞)⁻¹ ≤ ((11 : ℝ≥0) : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_le_inv.mpr (by exact_mod_cast h11)
  have hnn : ((twoSchnorrGroups.order d₀ : ℝ≥0∞)⁻¹).toNNReal ≤
      (((11 : ℝ≥0) : ℝ≥0∞)⁻¹).toNNReal :=
    ENNReal.toNNReal_mono (by simp) hle
  simpa only [ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast, ENNReal.toNNReal_coe] using hnn

private theorem finite_twoCarrier (d : twoSchnorrGroups.Desc) :
    Finite (twoSchnorrGroups.Carrier d) :=
  Nat.finite_of_card_ne_zero (by
    rw [twoSchnorrGroups.card_carrier]
    exact (twoSchnorrGroups.prime_order d).ne_zero)

private noncomputable def twoDescBits : ℕ :=
  max (twoSchnorrGroups.encDesc td23).length (twoSchnorrGroups.encDesc td47).length

private noncomputable def twoElemBits : ℕ :=
  let f23 := @Fintype.ofFinite (twoSchnorrGroups.Carrier td23) (finite_twoCarrier td23)
  let f47 := @Fintype.ofFinite (twoSchnorrGroups.Carrier td47) (finite_twoCarrier td47)
  max (f23.elems.sup fun x => (twoSchnorrGroups.encode td23 x).length)
    (f47.elems.sup fun x => (twoSchnorrGroups.encode td47 x).length)

private noncomputable abbrev twoDummyReplyCap : ℕ :=
  dhMultiDummyReplyCap twoDescBits twoElemBits

private theorem twoDesc_length_le (d : twoSchnorrGroups.Desc) :
    (twoSchnorrGroups.encDesc d).length ≤ twoDescBits := by
  rcases d with ⟨raw, rfl | rfl⟩
  · exact le_max_left _ _
  · exact le_max_right _ _

private theorem twoElem_length_le (d : twoSchnorrGroups.Desc)
    (x : twoSchnorrGroups.Carrier d) :
    (twoSchnorrGroups.encode d x).length ≤ twoElemBits := by
  let f23 := @Fintype.ofFinite (twoSchnorrGroups.Carrier td23) (finite_twoCarrier td23)
  let f47 := @Fintype.ofFinite (twoSchnorrGroups.Carrier td47) (finite_twoCarrier td47)
  rcases d with ⟨raw, rfl | rfl⟩
  · exact (Finset.le_sup (f := fun y => (twoSchnorrGroups.encode td23 y).length)
      (f23.complete x)).trans (le_max_left _ _)
  · exact (Finset.le_sup (f := fun y => (twoSchnorrGroups.encode td47 y).length)
      (f47.complete x)).trans (le_max_right _ _)

private theorem twoDummyReplyCap_ge : 29 ≤ twoDummyReplyCap := by
  have h47 : (twoSchnorrGroups.encDesc td47).length = 26 := by
    change (encProd encNat (encProd encNat encNat) (47, 23, 2)).length = 26
    rw [length_encProd, length_encProd]
    have h1 : (encNat 47).length = 6 := by decide
    have h2 : (encNat 23).length = 5 := by decide
    have h3 : (encNat 2).length = 2 := by decide
    dsimp only at h1 h2 h3 ⊢
    omega
  have hdesc : 26 ≤ twoDescBits := h47 ▸ le_max_right _ _
  dsimp only [twoDummyReplyCap, dhMultiDummyReplyCap]
  omega

private theorem eventually_half_add_invOrder_add_poly_lt_one {f : ℕ → ℕ}
    (hf : PolynomiallyBounded f) :
    ∃ κ₀, ∀ κ ≥ κ₀,
      (1 : ℝ≥0) / 2 + (f κ : ℝ≥0) / 2 ^ κ +
        (∑' d : twoSchnorrGroups.Desc,
          (sampleTwoGen κ).eval d * (twoSchnorrGroups.order d : ℝ≥0∞)⁻¹).toNNReal < 1 := by
  have hneg : Negligible (fun κ => (f κ : ℝ≥0) / 2 ^ κ) :=
    Negligible.polynomiallyBounded_div hf negligible_inv_two_pow
  have htend : Filter.Tendsto (fun κ => (f κ : ℝ≥0) / 2 ^ κ) Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul] using hneg 0
  obtain ⟨κ₀, hκ₀⟩ := Filter.eventually_atTop.mp
    (htend.eventually_lt_const (by norm_num : (0 : ℝ≥0) < 1 / 4))
  refine ⟨κ₀, fun κ hκ => ?_⟩
  have hlt : (f κ : ℝ≥0) / 2 ^ κ < 1 / 4 := hκ₀ κ hκ
  have hord := sampleTwoGen_invOrder_le κ
  rw [← NNReal.coe_lt_coe] at hlt ⊢
  rw [← NNReal.coe_le_coe] at hord
  push_cast at hlt hord ⊢
  linarith

private theorem isPPTOn_unaryDraw :
    IsPPTOn encUnary encBits (fun κ => pure (List.replicate κ true)) :=
  ((ComputableInPolyTime.id' (encIn := encUnary)).of_enc_eq fun κ => by
    simp only [encUnary_apply, encBits_apply]).isPPTOn

private noncomputable def overlongReply : DhMultiRealR twoSchnorrGroups :=
  .inl (some (.inr (List.replicate (twoDummyReplyCap + 1) true)))

private noncomputable def overlongAdv :
    ExecAdversary 2 (SubSessionInput Bool KeGroupInput) (twoSchnorrGroups.Desc ⊕ List Bool)
      (DhMultiNetQ Bool) (DhNetR twoSchnorrGroups) (DhMultiRealQ Bool)
      (DhMultiRealR twoSchnorrGroups) :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle _ s := pure (overlongReply, s) }

private theorem overlongAdv_admissible :
    DhMultiAdversaryAdmissible twoSchnorrGroups twoDescDecoder Decoder.bool rPort overlongAdv where
  steady := ⟨{
    codec := fun _ _ =>
      { enc := encUnit, decode := Decoder.unit.decode, decode_enc := fun _ => rfl }
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits) []).isPPTOn
    handle := (ComputableInPolyTime.const (encIn := encHandlerCall (encPPTParam 2)
      (encFinite Unit) encBits) (encOut := encProd encBits encBits)
      (rPort.reply overlongReply, [])).isPPTOn.isOraclePPTOn
    normalize := ComputableInPolyTime.const (encIn := encProd (encPPTParam 2) encBits)
      (encOut := encBits) []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hr => by
      unfold wordHandle at hr
      obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      exact Nat.le_refl 0 }, fun _ _ _ => le_rfl⟩
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

private theorem overlongAdv_isReplyBounded :
    Machine.IsReplyBounded overlongAdv (WordInterface.net rPort) (WordInterface.net rPort) :=
  ⟨fun _ => (rPort.reply overlongReply).length, PolyBounded.const _, fun _ _ _ _ hx => by
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
    exact le_rfl⟩

private theorem not_dhMultiNetReplyBounded_overlongAdv (κ : ℕ) :
    ¬ DhMultiNetReplyBounded twoSchnorrGroups twoDescDecoder Decoder.bool rPort
      twoDescBits twoElemBits twoDummyReplyCap overlongAdv κ := by
  intro hb
  have hnone : (rPort.reply (.inl none)).length ≤ twoDummyReplyCap := by
    have hge := twoDummyReplyCap_ge
    have hlen : (rPort.reply (.inl none)).length ≤ 2 := by
      simp [rPort, dhMultiRealNetPort, WordPort.sum, keGroupMultiPartyPort_reply,
        keGroupPartyPort_reply]
    omega
  let netOracle : DhMultiRealQ Bool → StateT Unit PMF (DhMultiRealR twoSchnorrGroups) :=
    fun _ _ => PMF.pure (.inl none, ())
  have hnet : ∀ nq (s : Unit), True → ∀ y ∈ (netOracle nq s).support,
      (rPort.reply y.1).length ≤ twoDummyReplyCap ∧ True := by
    intro _ _ _ y hy
    simp only [netOracle, PMF.mem_support_pure_iff] at hy
    subst hy
    exact ⟨hnone, trivial⟩
  have hmem : ((overlongReply, PUnit.unit), ()) ∈
      (ProbOracleComp.runWith netOracle
        (((overlongAdv κ ∅).handle (.inr (.inl ()))).run PUnit.unit) ()).support := by
    change ((overlongReply, PUnit.unit), ()) ∈ (PMF.pure ((overlongReply, PUnit.unit), ())).support
    simp
  have hle := hb (.inr (.inl ())) PUnit.unit netOracle (fun _ => True) hnet () trivial
    overlongReply PUnit.unit () hmem
  have hbad : twoDummyReplyCap + 1 ≤ (rPort.reply overlongReply).length := by
    simp [overlongReply, rPort, dhMultiRealNetPort, WordPort.sum, keGroupMultiPartyPort_reply,
      keGroupPartyPort_reply]
  omega

private def replayAdv :
    ExecAdversary 2 (SubSessionInput Bool KeGroupInput) (twoSchnorrGroups.Desc ⊕ List Bool)
      (DhMultiNetQ Bool) (DhNetR twoSchnorrGroups) Bool Bool :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle _ s := do
        let r ← ProbOracleComp.query (spec := netSpec (DhMultiRealQ Bool)
          (DhMultiRealR twoSchnorrGroups)) (.inr (.inr (.inr ⟨false, .leak 1⟩)))
        match r with
        | .inr (.inr (.inr (some m))) =>
          let _ ← ProbOracleComp.query (spec := netSpec (DhMultiRealQ Bool)
            (DhMultiRealR twoSchnorrGroups)) (.inr (.inr (.inl (0, ⟨true, .send m⟩))))
          pure (false, s)
        | _ => pure (false, s) }

private theorem not_dhMultiAdversaryAdmissible_replayAdv :
    ¬ DhMultiAdversaryAdmissible twoSchnorrGroups twoDescDecoder Decoder.bool boolPort
      replayAdv := by
  intro h
  obtain ⟨budget, _, hsend⟩ := h.sends
  have hc := hsend ⟨0, 0, {0}⟩ [] PUnit.unit
  let m : List Bool := List.replicate (budget ⟨0, 0, {0}⟩ [] + 1) true
  have hc2 := ((OracleComp.IsCostBounded.liftBind_iff.mp hc).2
    (.inr (.inr (.inr (some m)))))
  have hcost : (WordInterface.net rPort).requestCost
      (Sum.inr (.inr (.inr (.inl (0, ⟨true, .send m⟩))))) ≤ budget ⟨0, 0, {0}⟩ [] :=
    (OracleComp.IsCostBounded.liftBind_iff.mp hc2).1.trans (Nat.sub_le _ _)
  have hlen : m.length ≤
      (rPort.query (.inr (.inr (.inl (0, ⟨true, .send m⟩))))).length := by
    simp only [rPort, dhMultiRealNetPort, WordPort.sum, dhMultiRawNetPort_query,
      duplexMultiNetPort, duplexMultiPartyPort_query, WordPort.party, subSessionInputPort,
      encSubSessionInput_apply, encSubSessionInputFields, authInputPort, encSum_inr, encSum_inl,
      length_encProd, List.length_cons, length_encAuthInput_send]
    omega
  simp only [WordInterface.net, WordInterface.requestCost, Sum.elim_inr, m,
    List.length_replicate] at hcost hlen
  omega

private noncomputable def expReplyAdv :
    ExecAdversary 2 (SubSessionInput Bool KeGroupInput) (twoSchnorrGroups.Desc ⊕ List Bool)
      (DhMultiNetQ Bool) (DhNetR twoSchnorrGroups) (DhMultiRealQ Bool)
      (DhMultiRealR twoSchnorrGroups) :=
  fun κ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle _ s := pure (.inl (some (.inr (List.replicate (2 ^ κ) true))), s) }

private theorem not_withinAdvControlTime_expReplyAdv {κ replyCap reqCap envSteps : ℕ}
    {b : StageControlBudget} (hlt : b.steps < 2 ^ κ) :
    ¬ Computational.WithinAdvControlTime rPort rPort κ replyCap reqCap envSteps b expReplyAdv := by
  rintro ⟨codec, TInit, initCap, growthCap, THandle, _, _, _, M, hInitCtrl, hInitLe, _, _, _,
    hHandleLe, hM⟩
  let st := (codec κ ∅).enc PUnit.unit
  have hst : st.length ≤ initCap + envSteps * growthCap := by
    have hmem : st ∈ (ProbComp.eval ((codec κ ∅).enc <$> (expReplyAdv κ ∅).init)).support := by
      simp [st, expReplyAdv, ProbComp.eval_pure]
    exact ((hInitCtrl.length_le ⟨κ, 0, ∅⟩ hmem).trans (hInitLe 0 (Nat.zero_le _) ∅).2).trans
      (Nat.le_add_right _ _)
  have hTle : THandle (⟨κ, 0, ∅⟩, ((), []), st) ≤ b.steps :=
    hHandleLe 0 (Nat.zero_le _) ∅ () [] st (Nat.zero_le _) hst
  let bad : DhMultiRealR twoSchnorrGroups := .inl (some (.inr (List.replicate (2 ^ κ) true)))
  let out : List Bool := encProd encBits encBits (rPort.reply bad, st)
  let nop : (WordInterface.net rPort).Channel × List Bool → StateT Unit PMF (List Bool) :=
    fun _ _ => PMF.pure ([], ())
  have hstep : wordHandle expReplyAdv (WordInterface.net rPort) (WordInterface.net rPort)
      codec ⟨κ, 0, ∅⟩ ((), []) st = pure (rPort.reply bad, st) := by
    change (fun result : DhMultiRealR twoSchnorrGroups × (expReplyAdv κ ∅).State =>
        (rPort.reply result.1, (codec κ ∅).enc result.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net rPort) 0
          (pure (bad, (codec κ ∅).decode st)) =
      pure (rPort.reply bad, st)
    rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate, OracleComp.substitute_pure,
      show (codec κ ∅).decode st = (PUnit.unit : (expReplyAdv κ ∅).State) from
        (codec κ ∅).decode_enc PUnit.unit, map_pure]
  have hmem : (out, ()) ∈ (ProbOracleComp.runWith nop
      (M.runOracle (THandle (⟨κ, 0, ∅⟩, ((), []), st))
        (encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net rPort).Channel) encBits
          (⟨κ, 0, ∅⟩, ((), []), st))) ()).support := by
    rw [← (hM ⟨κ, 0, ∅⟩ ((), []) st Unit nop ()).1, hstep, map_pure,
      ProbOracleComp.runWith_pure]
    simp [out]
  have hout := (M.length_output_runOracle_le nop _ _ _ () () hmem).trans hTle
  have hlen : 2 ^ κ ≤ out.length := by
    simp only [out, length_encProd, encBits_apply, bad, rPort, dhMultiRealNetPort, WordPort.sum,
      keGroupMultiPartyPort_reply, keGroupPartyPort_reply, encSum_inl, encSilentOption_some,
      encSum_inr, List.length_cons, List.length_replicate]
    omega
  omega

private theorem not_isPPT_expReplyAdv : ¬ expReplyAdv.IsPPT rPort rPort := by
  intro hPPT
  obtain ⟨budget, hpoly, _, hrun⟩ := Computational.exists_polyFullRuntimeSchedule hPPT
    (isPPT_params47Env rPort) isPPTOn_unaryDraw (fun _ => 0) (.const 0)
  have htend : Filter.Tendsto (fun κ => ((budget κ).adv.steps : ℝ≥0) / 2 ^ κ)
      Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul] using
      (Negligible.polynomiallyBounded_div hpoly.adv_poly.steps_poly negligible_inv_two_pow) 0
  obtain ⟨κ, hκ⟩ := (htend.eventually_lt_const (by norm_num : (0 : ℝ≥0) < 1)).exists
  have hlt : (budget κ).adv.steps < 2 ^ κ := by
    have hpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ κ := pow_pos (by norm_num) κ
    have hmul : ((budget κ).adv.steps : ℝ≥0) < (2 : ℝ≥0) ^ κ := by
      simpa only [one_mul] using (div_lt_iff₀ hpos).mp hκ
    exact_mod_cast hmul
  exact not_withinAdvControlTime_expReplyAdv hlt (hrun κ).2

-- Impossibility separations on `twoSchnorrGroups` (`ucWithinCalls` pinned at `qZ = 7` with positive
-- error `1 / 2`, `ConcreteWitness` under `FullRuntimeBudget` with connected `budget`, and
-- `ConcreteEmulates` under positive budget-dependent error).
example (S : ExecAdversary 2 (SubSessionInput Bool KeGroupInput) (twoSchnorrGroups.Desc ⊕ List Bool)
    (KeMultiBackdoor Bool) (KeGroupStatus twoSchnorrGroups)
    (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups)) :
    29 ≤ twoDummyReplyCap ∧
      ¬ Game.IndistinguishableWithin
        (ucDummyGame (dhMultiReal twoSchnorrGroups sampleTwoGen Bool))
        (ucGame (fkeGroupMulti twoSchnorrGroups sampleTwoGen Bool).toProtocol S)
        ucWithinCalls (fun _ q => if q = 7 then (1 : ℝ≥0) / 2 else 1) ∧
      (∃ budget : ℕ → Computational.FullRuntimeBudget,
        Computational.FullRuntimeBudget.IsPolynomial budget ∧
        (∀ κ, twoDummyReplyCap ≤ (budget κ).replyCap) ∧
        (∀ (minCap₂ : ℕ → ℕ)
          (Φ : ℕ → Computational.FullRuntimeBudget → Computational.RuntimeBudget)
          (ε : ℕ → Computational.FullRuntimeBudget → ℝ≥0) (κ : ℕ),
          ε κ (budget κ) + (11 : ℝ≥0)⁻¹ < 1 →
          ¬ Computational.ConcreteWitness
            (dhMultiConcreteSource twoSchnorrGroups twoDescDecoder Decoder.bool rPort
              (fun _ => twoDescBits) (fun _ => twoElemBits) (fun _ => 0))
            (dhMultiConcreteTarget twoSchnorrGroups twoDescDecoder Decoder.bool rPort minCap₂)
            (dhMultiReal twoSchnorrGroups sampleTwoGen Bool)
            (fkeGroupMulti twoSchnorrGroups sampleTwoGen Bool).toProtocol
            (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups))
            S Φ ε)) ∧
      ¬ Computational.ConcreteEmulates
        (dhMultiConcreteSource twoSchnorrGroups twoDescDecoder Decoder.bool rPort
          (fun _ => twoDescBits) (fun _ => twoElemBits) (fun _ => 0))
        (dhMultiConcreteTarget twoSchnorrGroups twoDescDecoder Decoder.bool rPort (fun _ => 10))
        (dhMultiReal twoSchnorrGroups sampleTwoGen Bool)
        (fkeGroupMulti twoSchnorrGroups sampleTwoGen Bool).toProtocol
        (fun _ b => b.toRuntimeBudget)
        (fun κ b => (1 : ℝ≥0) / 2 + (b.env.steps : ℝ≥0) / 2 ^ κ) := by
  have hhalf : ∀ κ, (1 : ℝ≥0) / 2 + (∑' d : twoSchnorrGroups.Desc,
      (sampleTwoGen κ).eval d * (twoSchnorrGroups.order d : ℝ≥0∞)⁻¹).toNNReal < 1 := fun κ => by
    have hord := sampleTwoGen_invOrder_le κ
    rw [← NNReal.coe_lt_coe]
    rw [← NNReal.coe_le_coe] at hord
    push_cast at hord ⊢
    linarith
  refine ⟨twoDummyReplyCap_ge,
    not_dhMulti_indistinguishableWithin_ucWithinCalls twoSchnorrGroups sampleTwoGen Bool true
      S (κ := 1) (qZ := 7) (le_refl 7) (by simpa using hhalf 1), ?_, ?_⟩
  · obtain ⟨budget, hpoly, hcap, hnot⟩ := not_dhMulti_concreteWitness_of_check twoSchnorrGroups
      twoDescDecoder Decoder.bool sampleTwoGen true twoGroupDDHCheck
      computableInPolyTime_twoGroupDDHCheck (.const twoDescBits) (.const twoElemBits) (.const 0)
    refine ⟨budget, hpoly, fun κ => (le_max_right 0 _).trans (hcap κ),
      fun minCap₂ Φ ε κ hε => hnot (minCap₂ := minCap₂) S Φ ε κ (twoGroupDDHCheck_real κ)
        (fun d _ => twoGroupDDHCheck_uniq d)
        ((add_le_add_right (sampleTwoGen_invOrder_le κ) _).trans_lt hε)⟩
  · refine not_dhMulti_concreteEmulates_of_check twoSchnorrGroups twoDescDecoder Decoder.bool
      sampleTwoGen true twoGroupDDHCheck computableInPolyTime_twoGroupDDHCheck
      (minCap₂ := fun _ => 10) (.const twoDescBits) (.const twoElemBits) (.const 0)
      (fun _ b => b.toRuntimeBudget)
      (fun κ b => (1 : ℝ≥0) / 2 + (b.env.steps : ℝ≥0) / 2 ^ κ) fun budget hpoly _ => ?_
    obtain ⟨κ₀, hκ₀⟩ :=
      eventually_half_add_invOrder_add_poly_lt_one hpoly.runtime_poly.env_poly.steps_poly
    exact ⟨κ₀, twoGroupDDHCheck_real κ₀, fun d _ => twoGroupDDHCheck_uniq d, hκ₀ κ₀ le_rfl⟩

-- Positive dummy and non-dummy `dhMultiConcreteSource` admissions (with `dhMultiDummyReplyCap`
-- enforced even at `minCap = 0`), negative oversized-reply trigger rejection for `overlongAdv`
-- (eligible in `dhMultiSource` yet rejected by `dhMultiConcreteSource.tester`), and corrupted
-- `dhMulti_corrupt_concreteEmulates_admissible` + `dhMulti_corrupt_dummy_concreteWitness` paired
-- with negative `replayAdv` exclusion from `DhMultiAdversaryAdmissible`.
example :
    (∃ budget : ℕ → Computational.FullRuntimeBudget,
      Computational.FullRuntimeBudget.IsPolynomial budget ∧
      (∀ κ, twoDummyReplyCap ≤ (budget κ).replyCap) ∧
      ∀ κ, (dhMultiConcreteSource twoSchnorrGroups twoDescDecoder Decoder.bool rPort
        (fun _ => twoDescBits) (fun _ => twoElemBits) (fun _ => 0)).tester κ (budget κ)
        (dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups)) ∅
        (dhMultiKeyCheckEnv twoSchnorrGroups Bool true twoGroupDDHCheck)
        (fun n => pure (List.replicate n true))) ∧
    (∃ budget : ℕ → Computational.FullRuntimeBudget,
      Computational.FullRuntimeBudget.IsPolynomial budget ∧
      (∀ κ, twoDummyReplyCap ≤ (budget κ).replyCap) ∧
      ∀ κ, (dhMultiConcreteSource twoSchnorrGroups twoDescDecoder Decoder.bool boolPort
        (fun _ => twoDescBits) (fun _ => twoElemBits) (fun _ => 0)).tester κ (budget κ)
        passiveAdv ∅ params47Env (fun n => pure (List.replicate n true))) ∧
    ((dhMultiSource twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool rPort).Eligible
      rPort overlongAdv ∧
      (dhMultiSource twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool rPort).tester
        overlongAdv ∅ (dhMultiKeyCheckEnv twoSchnorrGroups Bool true twoGroupDDHCheck) ∧
      ∀ κ (b : Computational.FullRuntimeBudget) Z draw, b.replyCap ≤ twoDummyReplyCap →
        ¬ (dhMultiConcreteSource twoSchnorrGroups twoDescDecoder Decoder.bool rPort
          (fun _ => twoDescBits) (fun _ => twoElemBits) (fun _ => 0)).tester
          κ b overlongAdv ∅ Z draw) ∧
    (Computational.ConcreteEmulates
      (dhMultiCorruptConcreteSource twoSchnorrGroups twoDescDecoder Decoder.bool rPort
        (fun _ => 20))
      (dhMultiConcreteTarget twoSchnorrGroups twoDescDecoder Decoder.bool rPort (fun _ => 10))
      (dhMultiReal twoSchnorrGroups sampleTwoGen Bool)
      (fkeGroupMulti twoSchnorrGroups sampleTwoGen Bool).toProtocol
      (fun _ b => b) (fun _ _ => 0) ∧
      ¬ (dhMultiCorruptConcreteSource twoSchnorrGroups twoDescDecoder Decoder.bool boolPort
        (fun _ => 0)).adversary replayAdv) := by
  have hEnvPPT := isPPT_dhMultiKeyCheckEnv twoSchnorrGroups twoDescDecoder Decoder.bool true
    twoGroupDDHCheck computableInPolyTime_twoGroupDDHCheck
  obtain ⟨bD, hpolyD, hcapD, hctD⟩ := dhMultiConcreteSource_admits_polyFullRuntimeSchedule
    twoSchnorrGroups twoDescDecoder Decoder.bool (control := rPort)
    (.const twoDescBits) (.const twoElemBits) (.const 0) (.const twoDummyReplyCap)
    (dhMultiSource_eligible_dummy twoSchnorrGroups twoDescDecoder Decoder.bool).1 hEnvPPT
    (dhMultiSource_tests_dummy twoSchnorrGroups twoDescDecoder Decoder.bool ∅ hEnvPPT).2
    isPPTOn_unaryDraw (fun _ κ =>
      dhMultiNetReplyBounded_dummy twoSchnorrGroups twoDescDecoder Decoder.bool
        twoDescBits twoElemBits κ)
  obtain ⟨bP, hpolyP, hcapP, hctP⟩ := dhMultiConcreteSource_admits_polyFullRuntimeSchedule
    twoSchnorrGroups twoDescDecoder Decoder.bool (control := boolPort)
    (.const twoDescBits) (.const twoElemBits) (.const 0) (.const 1)
    ⟨passiveAdv_admissible.steady.choose⟩ (isPPT_params47Env boolPort)
    (dhMultiSource_tests_passiveAdv ∅ (isPPT_params47Env boolPort)).2 isPPTOn_unaryDraw
    (fun _ κ => dhMultiNetReplyBounded_of_forall_reply_le twoSchnorrGroups twoDescDecoder
      Decoder.bool boolPort twoDescBits twoElemBits 1 passiveAdv κ (by rintro (_ | _) <;> decide))
  refine ⟨⟨bD, hpolyD, fun κ => (le_max_right _ _).trans (hcapD κ), hctD⟩,
    ⟨bP, hpolyP, fun κ => ((le_max_right 0 _).trans (le_max_left _ _)).trans (hcapP κ), hctP⟩,
    ⟨⟨⟨overlongAdv_admissible.steady.choose⟩, overlongAdv_admissible⟩,
      Computational.ReplyCap.of_global _ ∅
        (overlongAdv_isReplyBounded.liftRight (iL := WordInterface.net pPort)),
      fun κ b _ _ hle ht =>
        not_dhMultiNetReplyBounded_overlongAdv κ ((ht.2 rfl).mono hle)⟩,
    dhMulti_corrupt_concreteEmulates_admissible twoSchnorrGroups twoDescDecoder Decoder.bool
      sampleTwoGen rPort (fun _ => by omega),
    fun h => not_dhMultiAdversaryAdmissible_replayAdv h.2⟩

-- Positive uniform finite-control `WithinDDHControl` reduction on `dummyAdversary` +
-- `dhMultiKeyCheckEnv` (certifying one uniform lowered `DDHDistinguisher`, non-vacuous zero-state
-- rejection, parametric concrete `(B, εDDH)`-DDH instantiation, and eventual `< 1` additive slack).
example :
    let dummy := dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups)
    let L : ℕ → ℕ := fun _ => twoDummyReplyCap
    let draw : Computational.Sampler := fun n => pure (List.replicate n true)
    let Z := dhMultiKeyCheckEnv twoSchnorrGroups Bool true twoGroupDDHCheck
    ∃ (Q : ℕ → ℕ) (B : ControlTime.ControlProfile),
      ComputableInPolyTime Q encUnary encUnary ∧
      PolynomiallyBounded Q ∧
      PolynomiallyBounded B.profile ∧
      (dhMultiLoweredDDHDistinguisher twoSchnorrGroups twoDescDecoder Decoder.bool L Q dummy Z
        draw).IsPPT ∧
      (∀ κ, twoSchnorrGroups.toPrimeOrderGroupFamily.WithinDDHControl κ B
        (dhMultiLoweredDDHDistinguisher twoSchnorrGroups twoDescDecoder Decoder.bool L Q dummy Z
          draw)) ∧
      (∀ κ, ¬ twoSchnorrGroups.toPrimeOrderGroupFamily.WithinDDHControl κ ⟨B.tapes, 0, B.profile⟩
        (dhMultiLoweredDDHDistinguisher twoSchnorrGroups twoDescDecoder Decoder.bool L Q dummy Z
          draw)) ∧
      (∀ {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (twoSchnorrGroups.toPrimeOrderGroupFamily.ddhRealGame (fun n => (sampleTwoGen n).eval))
          (twoSchnorrGroups.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (sampleTwoGen n).eval))
          (PrimeOrderGroupFamily.WithinDDHControl twoSchnorrGroups.toPrimeOrderGroupFamily) εDDH →
        ∀ κ, Game.advantage
            (Computational.sampled (exec (dhMultiReal twoSchnorrGroups sampleTwoGen Bool)
              dummy ∅ Z) draw κ)
            (Computational.sampled
              (exec (fkeGroupMulti twoSchnorrGroups sampleTwoGen Bool).toProtocol
                (dhMultiSim twoSchnorrGroups Bool) ∅ Z) draw κ) ≤
          εDDH κ B +
            (∑' d : twoSchnorrGroups.Desc,
              ((sampleTwoGen κ).eval d).toNNReal * (twoSchnorrGroups.order d : ℝ≥0)⁻¹) +
            (10 * (Q κ + 1) : ℝ≥0) / 2 ^ κ) ∧
      (∃ κ₀, ∀ κ ≥ κ₀,
        (∑' d : twoSchnorrGroups.Desc,
          ((sampleTwoGen κ).eval d).toNNReal * (twoSchnorrGroups.order d : ℝ≥0)⁻¹) +
          (10 * (Q κ + 1) : ℝ≥0) / 2 ^ κ < 1) := by
  obtain ⟨Q, B, hQcomp, hQpoly, hBpoly, hD, hBctrl, hle⟩ :=
    exists_withinDDHControl_dhMulti_dummy_le twoSchnorrGroups twoDescDecoder Decoder.bool
      (L := fun _ => twoDummyReplyCap) (.const twoDummyReplyCap)
      (dhMultiKeyCheckEnv twoSchnorrGroups Bool true twoGroupDDHCheck)
      (fun n => pure (List.replicate n true))
      (isPPT_dhMultiKeyCheckEnv twoSchnorrGroups twoDescDecoder Decoder.bool true twoGroupDDHCheck
        computableInPolyTime_twoGroupDDHCheck)
      isPPTOn_unaryDraw
  obtain ⟨κ₀, hκ₀⟩ := eventually_half_add_invOrder_add_poly_lt_one
    ((PolynomiallyBounded.const 10).mul (hQpoly.add (.const 1)))
  refine ⟨Q, B, hQcomp, hQpoly, hBpoly, hD, hBctrl,
    fun _ => not_computesInControlTimeOn_zero_states,
    fun hDDH κ => hle sampleTwoGen hDDH κ twoDescBits twoElemBits
      (fun d _ => twoDesc_length_le d) (fun d _ => twoElem_length_le d) le_rfl,
    κ₀, fun κ hκ => ?_⟩
  have hord : (∑' d : twoSchnorrGroups.Desc,
      ((sampleTwoGen κ).eval d).toNNReal * (twoSchnorrGroups.order d : ℝ≥0)⁻¹) =
      (∑' d : twoSchnorrGroups.Desc,
        (sampleTwoGen κ).eval d * (twoSchnorrGroups.order d : ℝ≥0∞)⁻¹).toNNReal := by
    let d₀ : twoSchnorrGroups.Desc := if κ == 0 then td23 else td47
    have hev : (sampleTwoGen κ).eval = PMF.pure d₀ := by
      simp [sampleTwoGen, d₀, ProbComp.eval_pure]
    rw [hev]
    simp [PMF.pure_apply, apply_ite ENNReal.toNNReal]
  have hlt := hκ₀ κ hκ
  rw [hord]
  rw [← NNReal.coe_lt_coe] at hlt ⊢
  push_cast at hlt ⊢
  linarith

-- Positive general-adversary `exists_withinDDHControl_dhMulti_le` on `passiveAdv`, parametric
-- `WithinDDHControl` asymptotic recovery (`dhMulti_emulatesOn_admissible_of_ddhControlWithin`,
-- `dhMultiDummyWitness_of_ddhControlWithin`), and negative adversary finite-control / PPT checks
-- (`not_withinAdvControlTime_zero_states` plus `expReplyAdv`, which satisfies
-- `(expReplyAdv κ ∅).IsBounded 0` yet fails `WithinAdvControlTime` at `steps < 2 ^ κ` and `IsPPT`).
example (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID)
    (gen : ℕ → ProbComp F.Desc) (hgen : IsPPTOn encUnary F.encDesc gen)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => (gen n).eval))
      (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => (gen n).eval))
      (PrimeOrderGroupFamily.WithinDDHControl F.toPrimeOrderGroupFamily) εDDH)
    (hneg : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εDDH κ B) :
    (∃ (Q : ℕ → ℕ) (B : ControlTime.ControlProfile),
      PolynomiallyBounded Q ∧ PolynomiallyBounded B.profile ∧
      ∀ κ, twoSchnorrGroups.toPrimeOrderGroupFamily.WithinDDHControl κ B
        (dhMultiLoweredDDHDistinguisher twoSchnorrGroups twoDescDecoder Decoder.bool
          (fun _ => twoDummyReplyCap) Q passiveAdv params47Env
          (fun n => pure (List.replicate n true)))) ∧
    Computational.EmulatesOn (keGroupMultiPartyPort F descDecoder sidDecoder) control
      (dhMultiSource F descDecoder sidDecoder control)
      (dhMultiTarget F descDecoder sidDecoder AdvQ AdvR)
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol ∧
    Computational.Witness (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder)
      (dhMultiSource F descDecoder sidDecoder (dhMultiRealNetPort F descDecoder sidDecoder))
      (dhMultiTarget F descDecoder sidDecoder (DhMultiRealQ SID) (DhMultiRealR F))
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
      (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) (dhMultiSim F SID) ∧
    (∀ κ rc rq es t s,
      ¬ Computational.WithinAdvControlTime rPort boolPort κ rc rq es ⟨t, 0, s⟩ passiveAdv) ∧
    ((∀ κ, (expReplyAdv κ ∅).IsBounded 0) ∧
      (∀ κ rc rq es (b : StageControlBudget), b.steps < 2 ^ κ →
        ¬ Computational.WithinAdvControlTime rPort rPort κ rc rq es b expReplyAdv) ∧
      ¬ expReplyAdv.IsPPT rPort rPort) := by
  obtain ⟨Q, B, _, hQpoly, hBpoly, _, hBctrl, _, _⟩ :=
    exists_withinDDHControl_dhMulti_le twoSchnorrGroups twoDescDecoder Decoder.bool boolPort
      (L := fun _ => twoDummyReplyCap) (.const twoDummyReplyCap) passiveAdv params47Env
      (fun n => pure (List.replicate n true)) ⟨passiveAdv_admissible.steady.choose⟩
      (isPPT_params47Env boolPort)
      (dhMultiSource_tests_passiveAdv ∅ (isPPT_params47Env boolPort)).2 isPPTOn_unaryDraw
  exact ⟨⟨Q, B, hQpoly, hBpoly, hBctrl⟩,
    dhMulti_emulatesOn_admissible_of_ddhControlWithin F descDecoder sidDecoder gen hgen control
      hDDH hneg,
    dhMultiDummyWitness_of_ddhControlWithin F descDecoder sidDecoder gen hgen hDDH hneg,
    fun _ _ _ _ _ _ => Computational.not_withinAdvControlTime_zero_states,
    ⟨fun _ => ⟨OracleComp.IsCostBounded.pure _ 0, fun _ _ => OracleComp.IsCostBounded.pure _ 0⟩,
      fun _ _ _ _ _ hlt => not_withinAdvControlTime_expReplyAdv hlt,
      not_isPPT_expReplyAdv⟩⟩

end CslibFrontierTests.Crypto.UCMultiDHKeyExchange

namespace CslibFrontierTests.Crypto.UCDHKeyExchangeExecCut

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Cslib.Crypto.Protocols.UC.Computational
open CslibFrontierTests.Crypto.UCDHKeyExchange
open Turing.MultiTapeTM
open scoped NNReal ENNReal

section Helpers

private def bitsPort : WordPort (List Bool) (List Bool) where
  query := encBits
  queryDecoder := Decoder.bits
  reply := encBits
  replyDecoder := Decoder.bits

private def bitsWordCodec : WordCodec (List Bool) where
  enc := encBits
  decode := id
  decode_enc _ := rfl

private theorem lowerWith_iterate {ι σ : Type} {E : ι → Type}
    (I : WordInterface E) (limit : ℕ) (n : ℕ)
    (step : σ → ProbOracleComp E σ) (init : σ) :
    ProbOracleComp.lowerWith I limit (OracleComp.iterate n step init) =
      OracleComp.iterate n (fun s => ProbOracleComp.lowerWith I limit (step s)) init := by
  induction n with
  | zero => rfl
  | succ n ih => simp [OracleComp.iterate, ih]

private theorem hasPolyRequestCost_params47Env :
    HasPolyRequestCost UCDHKeyExchangePPT.pPort UCDHKeyExchangePPT.boolPort
      UCDHKeyExchangePPT.params47Env := by
  let q0 : (Fin 2 × KeGroupInput) ⊕ Bool := Sum.inl (0, KeGroupInput.params)
  let c : ℕ := ((WordInterface.exec UCDHKeyExchangePPT.pPort UCDHKeyExchangePPT.boolPort).request
    q0).length + 1
  refine ⟨fun _ => c, ComputableInPolyTime.const c, fun _ _ => ?_⟩
  change OracleComp.IsCostBounded _ (queryParty (0 : Fin 2) KeGroupInput.params >>= fun r =>
    pure (UCDHKeyExchangePPT.accept47 r)) c
  refine (OracleComp.IsCostBounded.liftBind (Sum.inr q0) _ 0
    fun _ => OracleComp.IsCostBounded.pure _ 0).mono ?_
  simp [c, q0, WordInterface.requestCost]

private theorem hasPolyRequestCost_mParams47Env :
    HasPolyRequestCost UCMultiDHKeyExchange.pPort UCMultiDHKeyExchange.boolPort
      UCMultiDHKeyExchange.params47Env := by
  let q0 : (Fin 2 × SubSessionInput Bool KeGroupInput) ⊕ Bool :=
    Sum.inl (0, ⟨true, KeGroupInput.params⟩)
  let c : ℕ := ((WordInterface.exec UCMultiDHKeyExchange.pPort
    UCMultiDHKeyExchange.boolPort).request q0).length + 1
  refine ⟨fun _ => c, ComputableInPolyTime.const c, fun _ _ => ?_⟩
  change OracleComp.IsCostBounded _
    (queryParty (0 : Fin 2) (⟨true, KeGroupInput.params⟩ : SubSessionInput Bool KeGroupInput) >>=
      fun r => pure (UCDHKeyExchangePPT.accept47 r)) c
  refine (OracleComp.IsCostBounded.liftBind (Sum.inr q0) _ 0
    fun _ => OracleComp.IsCostBounded.pure _ 0).mono ?_
  simp [c, q0, WordInterface.requestCost]

private def scalePollEnv {PIn POut Q R : Type} (inp : Fin 2 × PIn) :
    Environment 2 PIn POut Q R := fun κ z =>
  OracleComp.iterate (κ + z.length + 1)
    (fun _ : PUnit =>
      queryParty (Out := POut) (AdvQ := Q) (AdvR := R) inp.1 inp.2 >>= fun _ => pure PUnit.unit)
    PUnit.unit >>= fun _ => pure true

private theorem isPPT_scalePollEnv {PIn POut Q R : Type}
    (party : WordPort (Fin 2 × PIn) (Option POut)) (control : WordPort Q R)
    (inp : Fin 2 × PIn) :
    (scalePollEnv (POut := POut) (Q := Q) (R := R) inp).IsPPT party control := by
  let iE := WordInterface.exec party control
  let q0 : (Fin 2 × PIn) ⊕ Q := Sum.inl inp
  have hq : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encUnit) encBits
      fun p : EnvParam × PUnit =>
        iE.reply q0 <$> ProbOracleComp.lowerWith iE p.1.replyBound (ProbOracleComp.query q0) :=
    iE.isOraclePPTOn_lowerWith_query
      (ComputableInPolyTime.const (encIn := encProd encEnvParam encUnit) (iE.channel q0))
      (ComputableInPolyTime.const (encIn := encProd encEnvParam encUnit) (iE.request q0))
      (by realize_ppt)
  have hstepE : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encUnit) encUnit
      fun p : EnvParam × PUnit =>
        ProbOracleComp.lowerWith iE p.1.replyBound
          (queryParty (Out := POut) (AdvQ := Q) (AdvR := R) inp.1 inp.2 >>=
            fun _ => pure PUnit.unit) :=
    (hq.map_discard (ComputableInPolyTime.const PUnit.unit)).congr fun p _ o t => by
      simp only [queryParty, q0, map_eq_pure_bind, bind_assoc, ProbOracleComp.lowerWith_bind,
        ProbOracleComp.lowerWith_pure, pure_bind]
  have hloop : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encUnit fun e : EnvParam =>
      OracleComp.iterate (e.secParam + e.aux.length + 1) (fun _ : PUnit =>
        ProbOracleComp.lowerWith iE e.replyBound
          (queryParty (Out := POut) (AdvQ := Q) (AdvR := R) inp.1 inp.2 >>=
            fun _ => pure PUnit.unit))
        PUnit.unit :=
    IsOraclePPTOn.iterateWith_of_bounded_growth
      (input := encEnvParam) (stateEncoding := encUnit)
      (count := fun e : EnvParam => e.secParam + e.aux.length + 1)
      (by realize_ppt) (ComputableInPolyTime.const PUnit.unit) hstepE
      (growth := fun _ => 0)
      (ComputableInPolyTime.const (encIn := encEnvParam) 0).polyBounded
      (fun _ _ _ _ => le_rfl)
  refine (hloop.map_discard (ComputableInPolyTime.const true)).congr fun e _ o t => ?_
  dsimp only [iE]
  simp only [scalePollEnv, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure,
    map_eq_pure_bind, lowerWith_iterate]

private theorem hasPolyRequestCost_scalePollEnv {PIn POut Q R : Type}
    (party : WordPort (Fin 2 × PIn) (Option POut)) (control : WordPort Q R)
    (inp : Fin 2 × PIn) :
    HasPolyRequestCost party control
      (scalePollEnv (POut := POut) (Q := Q) (R := R) inp) := by
  let q0 : (Fin 2 × PIn) ⊕ Q := Sum.inl inp
  let c : ℕ := ((WordInterface.exec party control).request q0).length + 1
  have hiter : ∀ k, OracleComp.IsCostBounded (WordInterface.exec party control).requestCost
      (OracleComp.iterate k
        (fun _ : PUnit =>
          queryParty (Out := POut) (AdvQ := Q) (AdvR := R) inp.1 inp.2 >>=
            fun _ => pure PUnit.unit)
        PUnit.unit) (k * c) := by
    intro k
    induction k with
    | zero => simpa [OracleComp.iterate] using OracleComp.IsCostBounded.pure _ 0
    | succ k ih =>
      have h1 : OracleComp.IsCostBounded (WordInterface.exec party control).requestCost
          (queryParty (Out := POut) (AdvQ := Q) (AdvR := R) inp.1 inp.2 >>=
            fun _ => pure PUnit.unit) c := by
        change OracleComp.IsCostBounded _ (ProbOracleComp.query q0 >>= fun _ => pure PUnit.unit) c
        refine (OracleComp.IsCostBounded.liftBind (Sum.inr q0) _ 0
          fun _ => OracleComp.IsCostBounded.pure _ 0).mono ?_
        simp [c, q0, WordInterface.requestCost]
      simpa [OracleComp.iterate, Nat.succ_mul] using ih.bind fun _ => h1
  refine ⟨fun x : ℕ × List Bool => (x.1 + x.2.length + 1) * c, by realize_ppt, fun κ z => ?_⟩
  have h := (hiter (κ + z.length + 1)).bind fun _ => OracleComp.IsCostBounded.pure true 0
  simpa [scalePollEnv] using h

end Helpers

section StashMinimalHypothesis

private noncomputable def dhExtractDuplex (F : DecodablePrimeOrderGroupFamily) :
    DhRealR F → List Bool :=
  Sum.elim (fun _ => []) (Sum.elim (fun _ => []) (Sum.elim (Option.elim · [] id) (fun _ => [])))

private noncomputable def mkDhStashAdv {PIn NQ' : Type} :
    ExecAdversary 2 PIn (twoSchnorrGroups.Desc ⊕ List Bool) (Unit ⊕ NQ')
      (DhNetR twoSchnorrGroups) (List Bool) (List Bool) := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ _ => do
      let r ← ProbOracleComp.query
        (spec := netSpec (RoutedNetQ 2 PIn (Unit ⊕ NQ')) (DhRealR twoSchnorrGroups))
        (.inr (.inl ()))
      pure ([], dhExtractDuplex twoSchnorrGroups r) }

private noncomputable abbrev dhStashAdv :
    ExecAdversary 2 KeGroupInput (twoSchnorrGroups.Desc ⊕ List Bool) DhNetQ
      (DhNetR twoSchnorrGroups) (List Bool) (List Bool) :=
  mkDhStashAdv

private noncomputable abbrev dhMultiStashAdv :
    ExecAdversary 2 (SubSessionInput Bool KeGroupInput) (twoSchnorrGroups.Desc ⊕ List Bool)
      (DhMultiNetQ Bool) (DhNetR twoSchnorrGroups) (List Bool) (List Bool) :=
  mkDhStashAdv

private theorem length_tail_le (l : List Bool) : l.tail.length ≤ l.length := by
  simp [List.length_tail]

private theorem decode_dhExtractDuplex_length_le_ss (v : List Bool) :
    (dhExtractDuplex twoSchnorrGroups (UCDHKeyExchangePPT.rPort.replyDecoder.decode v)).length ≤
      v.length := by
  dsimp only [UCDHKeyExchangePPT.rPort, dhRealNetPort, WordPort.sum, dhRawNetPort,
    duplexNetPort, duplexPartyPort, WordPort.party, authInputPort, Decoder.sum, Decoder.option,
    Decoder.bits, dhExtractDuplex]
  split_ifs <;> first | exact Nat.zero_le _ |
    exact (length_tail_le _).trans ((length_tail_le _).trans
      ((length_tail_le _).trans (length_tail_le _)))

private theorem decode_dhExtractDuplex_length_le_ms (v : List Bool) :
    (dhExtractDuplex twoSchnorrGroups
      ((dhMultiRealNetPort twoSchnorrGroups twoDescDecoder Decoder.bool).replyDecoder.decode
        v)).length ≤ v.length := by
  dsimp only [dhMultiRealNetPort, WordPort.sum, dhMultiRawNetPort, duplexMultiNetPort,
    duplexMultiPartyPort, WordPort.party, subSessionInputPort, authInputPort, Decoder.sum,
    Decoder.option, Decoder.bits, dhExtractDuplex]
  split_ifs <;> first | exact Nat.zero_le _ |
    exact (length_tail_le _).trans ((length_tail_le _).trans
      ((length_tail_le _).trans (length_tail_le _)))

private noncomputable abbrev encDhRealR :=
  encSum (encSilentOption (encSum twoSchnorrGroups.encDesc encBits))
    (encSum (encSilentOption twoSchnorrGroups.encDesc)
      (encSum (encSilentOption encBits) (encSilentOption encBits)))

private theorem computable_dhExtractDuplex :
    ComputableInPolyTime (dhExtractDuplex twoSchnorrGroups) encDhRealR encBits := by
  realize_ppt [dhExtractDuplex]

private theorem mkDhStashAdv_isPPT {PIn NQ' : Type}
    (net : WordPort (RoutedNetQ 2 PIn (Unit ⊕ NQ')) (DhRealR twoSchnorrGroups))
    (hnetR : net.reply = encDhRealR)
    (hlen : ∀ v, (dhExtractDuplex twoSchnorrGroups (net.replyDecoder.decode v)).length ≤
      v.length) :
    (mkDhStashAdv (PIn := PIn) (NQ' := NQ')).IsPPT net bitsPort := by
  have _ : ComputableInPolyTime net.replyDecoder.decode encBits net.reply :=
    net.replyDecoder.computableInPolyTime
  have _ : ComputableInPolyTime (dhExtractDuplex twoSchnorrGroups) net.reply encBits := by
    rw [hnetR]
    exact computable_dhExtractDuplex
  have _ : ComputableInPolyTime bitsPort.reply encBits encBits := ComputableInPolyTime.id'
  have _ : ComputableInPolyTime bitsPort.queryDecoder.decode encBits encBits :=
    bitsPort.queryDecoder.computableInPolyTime
  have hinit : IsPPTOn (encPPTParam 2) encBits
      (fun p : PPTParam 2 => bitsWordCodec.enc <$>
        (mkDhStashAdv (PIn := PIn) (NQ' := NQ') p.secParam p.corrupted).init) :=
    (ComputableInPolyTime.const (bitsWordCodec.enc ([] : List Bool))).isPPTOn.congr fun _ => rfl
  have hpoly : PolyBounded
      (fun pair : PPTParam 2 × List Bool => ((encProd (encPPTParam 2) encBits) pair).length)
      (fun pair => pair.1.replyBound) :=
    (by realize_ppt : ComputableInPolyTime
      (fun pair : PPTParam 2 × List Bool => pair.1.replyBound)
      (encProd (encPPTParam 2) encBits) encUnary).polyBounded
  refine ⟨{
    codec := fun _ _ => bitsWordCodec
    init := hinit
    handle := by
      change IsOraclePPTOn
        (encHandlerCall (encPPTParam 2) (encFinite (WordInterface.net bitsPort).Channel) encBits)
        (encProd encBits encBits) fun x =>
          (fun result : List Bool × List Bool => (bitsPort.reply result.1, result.2)) <$>
            ProbOracleComp.lowerWith (WordInterface.net net) x.1.replyBound
              (ProbOracleComp.query
                  (spec := netSpec (RoutedNetQ 2 PIn (Unit ⊕ NQ')) (DhRealR twoSchnorrGroups))
                  (.inr (.inl ())) >>=
                fun r => pure ([], dhExtractDuplex twoSchnorrGroups r))
      simp only [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure, map_bind, map_pure]
      realize_ppt
    normalize := ComputableInPolyTime.snd (encPPTParam 2) encBits
    growth := fun p _ => p.replyBound
    growth_poly := hpoly
    preserve := by
      intro p req s r hr
      change r ∈ OracleComp.support ((fun result : List Bool × List Bool =>
          (bitsPort.reply result.1, result.2)) <$>
        (ProbOracleComp.lowerWith (WordInterface.net net) p.replyBound
            (ProbOracleComp.query
              (spec := netSpec (RoutedNetQ 2 PIn (Unit ⊕ NQ')) (DhRealR twoSchnorrGroups))
              (.inr (.inl ()))) >>=
          fun r₀ => pure ([], dhExtractDuplex twoSchnorrGroups r₀))) at hr
      rw [OracleComp.mem_supportWith_map_iff] at hr
      rcases hr with ⟨⟨x, s'⟩, hx, rfl⟩
      rw [OracleComp.mem_supportWith_bind_iff] at hx
      rcases hx with ⟨r₀, hr₀, hres⟩
      rcases Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hres) with ⟨_, rfl⟩
      rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
        OracleComp.mem_supportWith_map_iff] at hr₀
      rcases hr₀ with ⟨bs, hbs, rfl⟩
      rw [OracleComp.mem_supportWith_map_iff] at hbs
      rcases hbs with ⟨raw, _, rfl⟩
      exact (hlen _).trans ((List.length_take_le p.replyBound raw).trans (Nat.le_add_left _ _)) }⟩

private theorem dhStashAdv_isPPT :
    dhStashAdv.IsPPT UCDHKeyExchangePPT.rPort bitsPort :=
  mkDhStashAdv_isPPT UCDHKeyExchangePPT.rPort
    (DFunLike.ext _ _ fun r => by
      rcases r with (_ | (_ | _)) | (_ | ((_ | _) | (_ | _))) <;> rfl)
    decode_dhExtractDuplex_length_le_ss

private theorem dhMultiStashAdv_isPPT :
    dhMultiStashAdv.IsPPT (dhMultiRealNetPort twoSchnorrGroups twoDescDecoder Decoder.bool)
      bitsPort :=
  mkDhStashAdv_isPPT (dhMultiRealNetPort twoSchnorrGroups twoDescDecoder Decoder.bool)
    (DFunLike.ext _ _ fun r => by
      rcases r with (_ | (_ | _)) | (_ | ((_ | _) | (_ | _))) <;> rfl)
    decode_dhExtractDuplex_length_le_ms

private theorem mkDhStashAdv_cost {PIn NQ' : Type}
    (net : WordPort (RoutedNetQ 2 PIn (Unit ⊕ NQ')) (DhRealR twoSchnorrGroups)) :
    AdversaryRequestCostBounded net bitsPort (mkDhStashAdv (PIn := PIn) (NQ' := NQ')) := by
  let q0 : RoutedNetQ 2 PIn (Unit ⊕ NQ') := Sum.inr (Sum.inl ())
  let c : ℕ := ((WordInterface.net net).request q0).length + 1
  refine ⟨fun _ _ => c,
    (ComputableInPolyTime.const (encIn := encProd (encPPTParam 2) encBits) c).polyBounded,
    fun _ _ _ => ?_⟩
  change OracleComp.IsCostBounded _
    (ProbOracleComp.query
        (spec := netSpec (RoutedNetQ 2 PIn (Unit ⊕ NQ')) (DhRealR twoSchnorrGroups)) q0 >>=
      fun r => pure ([], dhExtractDuplex twoSchnorrGroups r)) c
  refine (OracleComp.IsCostBounded.liftBind (Sum.inr q0) _ 0
    fun _ => OracleComp.IsCostBounded.pure _ 0).mono ?_
  simp [c, WordInterface.requestCost]

private theorem dhStashAdv_cost :
    AdversaryRequestCostBounded UCDHKeyExchangePPT.rPort bitsPort dhStashAdv :=
  mkDhStashAdv_cost UCDHKeyExchangePPT.rPort

private theorem dhMultiStashAdv_cost :
    AdversaryRequestCostBounded
      (dhMultiRealNetPort twoSchnorrGroups twoDescDecoder Decoder.bool) bitsPort
      dhMultiStashAdv :=
  mkDhStashAdv_cost (dhMultiRealNetPort twoSchnorrGroups twoDescDecoder Decoder.bool)

private def bitWordBox (M : ℕ) (v : List Bool) (hv : v.length ≤ M) :
    Fin (M + 1) × (Fin M → Bool) :=
  (⟨v.length, Nat.lt_succ_of_le hv⟩, fun i => v.getD i false)

private theorem bitWordBox_injective (M : ℕ) :
    ∀ v₁ v₂ (h₁ : v₁.length ≤ M) (h₂ : v₂.length ≤ M),
      bitWordBox M v₁ h₁ = bitWordBox M v₂ h₂ → v₁ = v₂ := by
  intro v₁ v₂ h₁ h₂ heq
  have hlen : v₁.length = v₂.length := congrArg (fun p => p.1.val) heq
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have hiM : i < M := lt_of_lt_of_le hi₁ h₁
  have hb := congrFun (congrArg Prod.snd heq) ⟨i, hiM⟩
  simpa [bitWordBox, List.getD_eq_getElem?_getD, hi₁, hi₂] using hb

private theorem card_bits_box_lt (M : ℕ) :
    Fintype.card (Fin (M + 1) × (Fin M → Bool)) < Fintype.card (Fin (2 * M + 2) → Bool) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hpow : M + 1 < 2 ^ (M + 2) := lt_of_lt_of_le (by omega) Nat.lt_two_pow_self
  have hmul := Nat.mul_lt_mul_of_pos_right hpow (pow_pos (by decide : 0 < 2) M)
  simpa [two_mul, pow_add, Nat.mul_comm, Nat.mul_assoc] using hmul

private theorem not_steadyGrowth_mkDhStashAdv {PIn NQ' : Type}
    (net : WordPort (RoutedNetQ 2 PIn (Unit ⊕ NQ')) (DhRealR twoSchnorrGroups))
    (hfit : ∀ w : List Bool, (net.reply (.inr (.inr (.inl (some w))))).length ≤ w.length + 16) :
    ¬ ∃ a : PPTCertificate (mkDhStashAdv (PIn := PIn) (NQ' := NQ'))
        (WordInterface.net net) (WordInterface.net bitsPort),
      ∀ (p : PPTParam 2) (b : ℕ) (req : List Bool),
        a.growth { secParam := p.secParam, replyBound := b, corrupted := p.corrupted } req ≤
          a.growth p req := by
  intro ⟨a, hsteady⟩
  let s0 : (mkDhStashAdv (PIn := PIn) (NQ' := NQ') 0 ∅).State := ([] : List Bool)
  let M : ℕ := ((a.codec 0 ∅).enc s0).length + a.growth ⟨0, 0, ∅⟩ []
  let K : ℕ := 2 * M + 2
  have hencLen : ∀ f : Fin K → Bool,
      ((a.codec 0 ∅).enc (List.ofFn f)).length ≤ M := by
    intro f
    let w := List.ofFn f
    let r₀ : DhRealR twoSchnorrGroups := .inr (.inr (.inl (some w)))
    let qUnit : (WordInterface.net bitsPort).Channel := (WordInterface.net bitsPort).channel []
    have hmem : (bitsPort.reply [], (a.codec 0 ∅).enc w) ∈
        OracleComp.support (wordHandle (mkDhStashAdv (PIn := PIn) (NQ' := NQ'))
          (WordInterface.net net) (WordInterface.net bitsPort)
          a.codec ⟨0, K + 16, ∅⟩ (qUnit, []) ((a.codec 0 ∅).enc s0)) := by
      dsimp only [wordHandle]
      rw [(a.codec 0 ∅).decode_enc]
      refine OracleComp.mem_supportWith_map_iff.mpr ⟨([], w), ?_, rfl⟩
      dsimp only [mkDhStashAdv]
      change (([], w) : List Bool × List Bool) ∈
        OracleComp.support (ProbOracleComp.lowerWith _ _
          ((ProbOracleComp.query (Sum.inr (Sum.inl ())) :
              ProbOracleComp (netSpec (RoutedNetQ 2 PIn (Unit ⊕ NQ'))
                (DhRealR twoSchnorrGroups)) _) >>=
            fun r =>
              pure (([], dhExtractDuplex twoSchnorrGroups r) : List Bool × List Bool)))
      rw [ProbOracleComp.lowerWith_bind]
      simp only [ProbOracleComp.lowerWith_pure]
      refine OracleComp.mem_supportWith_bind_iff.mpr ⟨r₀, ?_, ?_⟩
      · rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, WordInterface.lowerQuery]
        have hw : (net.reply r₀).length ≤ K + 16 := by
          simpa only [w, r₀, List.length_ofFn] using hfit w
        exact (WordInterface.net net).mem_support_decodeReply_query (.inr (.inl ())) r₀ hw _
      · simp [r₀, dhExtractDuplex]
    have hpres := a.preserve ⟨0, K + 16, ∅⟩ (qUnit, []) s0 _ hmem
    exact hpres.trans (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ (K + 16) []) _)
  let φ : (Fin K → Bool) → Fin (M + 1) × (Fin M → Bool) :=
    fun f => bitWordBox M ((a.codec 0 ∅).enc (List.ofFn f)) (hencLen f)
  have hinj : Function.Injective φ := fun f₁ f₂ h => by
    have he := bitWordBox_injective M _ _ (hencLen f₁) (hencLen f₂) h
    exact List.ofFn_injective (Function.LeftInverse.injective (a.codec 0 ∅).decode_enc he)
  exact (not_le_of_gt (card_bits_box_lt M)) (Fintype.card_le_of_injective φ hinj)

private theorem not_steadyGrowth_dhStashAdv :
    ¬ ∃ a : PPTCertificate dhStashAdv (WordInterface.net UCDHKeyExchangePPT.rPort)
        (WordInterface.net bitsPort),
      ∀ (p : PPTParam 2) (b : ℕ) (req : List Bool),
        a.growth { secParam := p.secParam, replyBound := b, corrupted := p.corrupted } req ≤
          a.growth p req :=
  not_steadyGrowth_mkDhStashAdv UCDHKeyExchangePPT.rPort fun w => by
    dsimp only [UCDHKeyExchangePPT.rPort, dhRealNetPort, WordPort.sum, dhRawNetPort,
      duplexNetPort, duplexPartyPort, WordPort.party, authInputPort]
    enc_len

private theorem not_steady_dhStashAdv :
    ¬ SteadyAdversaryAdmissible UCDHKeyExchangePPT.rPort bitsPort dhStashAdv :=
  fun h => not_steadyGrowth_dhStashAdv h.steady

private theorem not_steadyGrowth_dhMultiStashAdv :
    ¬ ∃ a : PPTCertificate dhMultiStashAdv
        (WordInterface.net (dhMultiRealNetPort twoSchnorrGroups twoDescDecoder Decoder.bool))
        (WordInterface.net bitsPort),
      ∀ (p : PPTParam 2) (b : ℕ) (req : List Bool),
        a.growth { secParam := p.secParam, replyBound := b, corrupted := p.corrupted } req ≤
          a.growth p req :=
  not_steadyGrowth_mkDhStashAdv
    (dhMultiRealNetPort twoSchnorrGroups twoDescDecoder Decoder.bool) fun w => by
    simp only [WordPort.sum, dhMultiRawNetPort, duplexMultiNetPort,
      duplexMultiPartyPort_reply]
    dsimp only [duplexPartyPort, WordPort.party, authInputPort]
    enc_len

private theorem not_steady_dhMultiStashAdv :
    ¬ SteadyAdversaryAdmissible
      (dhMultiRealNetPort twoSchnorrGroups twoDescDecoder Decoder.bool) bitsPort dhMultiStashAdv :=
  fun h => not_steadyGrowth_dhMultiStashAdv h.steady

private example (C : Finset (Fin 2)) (hC : C.Nonempty) :
    let gen := UCMultiDHKeyExchange.sampleTwoGen
    let Z : Environment 2 KeGroupInput (twoSchnorrGroups.Desc ⊕ List Bool) (List Bool)
      (List Bool) := scalePollEnv (0, KeGroupInput.params)
    ¬ SteadyAdversaryAdmissible UCDHKeyExchangePPT.rPort bitsPort dhStashAdv ∧
    ¬ DhAdversaryAdmissible twoSchnorrGroups twoDescDecoder bitsPort dhStashAdv ∧
    ExecCap UCDHKeyExchangePPT.pPort (dhRawNetPort twoSchnorrGroups twoDescDecoder) bitsPort
      (dhReal twoSchnorrGroups gen) dhStashAdv C Z ∧
    IsPPT encBool (fun κ z => exec (dhReal twoSchnorrGroups gen) dhStashAdv C Z κ z) ∧
    IsPPT encBool (fun κ z => exec (fkeGroup twoSchnorrGroups gen).toProtocol
      (compSim (dhSim twoSchnorrGroups) dhStashAdv) C Z κ z) := by
  intro gen Z
  have hgen := UCMultiDHKeyExchange.isPPTOn_sampleTwoGen
  have hZ := isPPT_scalePollEnv UCDHKeyExchangePPT.pPort bitsPort (0, KeGroupInput.params)
  have hZcost :=
    hasPolyRequestCost_scalePollEnv UCDHKeyExchangePPT.pPort bitsPort (0, KeGroupInput.params)
  refine ⟨not_steady_dhStashAdv, fun h => not_steadyGrowth_dhStashAdv h.steady,
    execCap_dhReal_of_cost twoSchnorrGroups twoDescDecoder gen hgen
      dhStashAdv_isPPT dhStashAdv_cost C Z hZcost,
    isPPT_real_exec_dh_execCut twoSchnorrGroups twoDescDecoder gen hgen bitsPort
      dhStashAdv_isPPT dhStashAdv_cost C hZ hZcost,
    isPPT_ideal_exec_dh_corrupt_execCut twoSchnorrGroups twoDescDecoder gen hgen bitsPort
      dhStashAdv_isPPT dhStashAdv_cost hC hZ hZcost⟩

private example (C : Finset (Fin 2)) (hC : C.Nonempty) :
    let gen := UCMultiDHKeyExchange.sampleTwoGen
    let net := dhMultiRealNetPort twoSchnorrGroups twoDescDecoder Decoder.bool
    let rawNet := dhMultiRawNetPort twoSchnorrGroups twoDescDecoder Decoder.bool
    let Z : Environment 2 (SubSessionInput Bool KeGroupInput)
      (twoSchnorrGroups.Desc ⊕ List Bool) (List Bool) (List Bool) :=
      scalePollEnv (0, ⟨true, KeGroupInput.params⟩)
    ¬ SteadyAdversaryAdmissible net bitsPort dhMultiStashAdv ∧
    ¬ DhMultiAdversaryAdmissible twoSchnorrGroups twoDescDecoder Decoder.bool bitsPort
      dhMultiStashAdv ∧
    ExecCap UCMultiDHKeyExchange.pPort rawNet bitsPort
      (dhMultiReal twoSchnorrGroups gen Bool) dhMultiStashAdv C Z ∧
    IsPPT encBool
      (fun κ z => exec (dhMultiReal twoSchnorrGroups gen Bool) dhMultiStashAdv C Z κ z) ∧
    IsPPT encBool (fun κ z => exec (fkeGroupMulti twoSchnorrGroups gen Bool).toProtocol
      (compSim (dhMultiSim twoSchnorrGroups Bool) dhMultiStashAdv) C Z κ z) := by
  intro gen net rawNet Z
  have hgen := UCMultiDHKeyExchange.isPPTOn_sampleTwoGen
  have hZ :=
    isPPT_scalePollEnv UCMultiDHKeyExchange.pPort bitsPort (0, ⟨true, KeGroupInput.params⟩)
  have hZcost := hasPolyRequestCost_scalePollEnv UCMultiDHKeyExchange.pPort bitsPort
    (0, ⟨true, KeGroupInput.params⟩)
  refine ⟨not_steady_dhMultiStashAdv, not_steady_dhMultiStashAdv,
    execCap_dhMultiReal_of_cost twoSchnorrGroups twoDescDecoder Decoder.bool gen hgen
      dhMultiStashAdv_isPPT dhMultiStashAdv_cost C Z hZcost,
    isPPT_real_exec_dhMulti_execCut twoSchnorrGroups twoDescDecoder Decoder.bool gen hgen bitsPort
      dhMultiStashAdv_isPPT dhMultiStashAdv_cost C hZ hZcost,
    isPPT_ideal_exec_dhMulti_corrupt_execCut twoSchnorrGroups twoDescDecoder Decoder.bool gen hgen
      bitsPort dhMultiStashAdv_isPPT dhMultiStashAdv_cost hC hZ hZcost⟩

end StashMinimalHypothesis

section PositiveCoverage

private example (C : Finset (Fin 2)) (minCap₁ minCap₂ : ℕ → ℕ)
    (hcap : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    let gen := UCMultiDHKeyExchange.sampleTwoGen
    let D := dummyAdversary 2 DhRealQ (DhRealR twoSchnorrGroups)
    (dhExecCutSource twoSchnorrGroups twoDescDecoder UCDHKeyExchangePPT.rPort).Eligible
      UCDHKeyExchangePPT.rPort D ∧
    ProtocolCap UCDHKeyExchangePPT.pPort (keBackdoorPort twoSchnorrGroups twoDescDecoder)
      (fkeGroup twoSchnorrGroups gen).toProtocol
      (dhSim twoSchnorrGroups) C UCDHKeyExchangePPT.params47Env ∧
    ExecCap UCDHKeyExchangePPT.pPort (keBackdoorPort twoSchnorrGroups twoDescDecoder)
      UCDHKeyExchangePPT.boolPort (fkeGroup twoSchnorrGroups gen).toProtocol
      (compSim (dhSim twoSchnorrGroups) UCDHKeyExchangePPT.passiveAdv) C
      UCDHKeyExchangePPT.params47Env ∧
    ConcreteWitness
      (dhCorruptExecCutRuntimeSource twoSchnorrGroups twoDescDecoder
        UCDHKeyExchangePPT.rPort minCap₁)
      (dhExecCutRuntimeTarget twoSchnorrGroups twoDescDecoder gen
        UCDHKeyExchangePPT.rPort minCap₂)
      (dhReal twoSchnorrGroups gen) (fkeGroup twoSchnorrGroups gen).toProtocol
      D (dhSim twoSchnorrGroups) (fun _ b => b) (fun _ _ => 0) ∧
    ConcreteWitness
      (dhCorruptExecCutRuntimeSource twoSchnorrGroups twoDescDecoder
        UCDHKeyExchangePPT.boolPort minCap₁)
      (dhExecCutRuntimeTarget twoSchnorrGroups twoDescDecoder gen
        UCDHKeyExchangePPT.boolPort minCap₂)
      (dhReal twoSchnorrGroups gen) (fkeGroup twoSchnorrGroups gen).toProtocol
      UCDHKeyExchangePPT.passiveAdv
      (compSim (dhSim twoSchnorrGroups) UCDHKeyExchangePPT.passiveAdv)
      (fun _ b => b) (fun _ _ => 0) := by
  intro gen D
  have hgen := UCMultiDHKeyExchange.isPPTOn_sampleTwoGen
  refine ⟨dhSource_eligible_dummy twoSchnorrGroups twoDescDecoder,
    protocolCap_fkeGroup twoSchnorrGroups twoDescDecoder gen hgen _ C _,
    execCap_fkeGroup_of_cost twoSchnorrGroups twoDescDecoder gen hgen
      (isPPT_compSim_dhSim twoSchnorrGroups twoDescDecoder
        UCDHKeyExchangePPT.passiveAdv_admissible)
      C _ hasPolyRequestCost_params47Env,
    dh_corrupt_execCut_dummy_concreteWitness twoSchnorrGroups twoDescDecoder gen hgen hcap,
    dh_corrupt_execCut_concreteWitness twoSchnorrGroups twoDescDecoder gen hgen
      UCDHKeyExchangePPT.boolPort hcap UCDHKeyExchangePPT.passiveAdv
      ⟨⟨UCDHKeyExchangePPT.passiveAdv_admissible.steady.choose⟩,
        UCDHKeyExchangePPT.passiveAdv_admissible⟩⟩

private example {Q R : Type} (control : WordPort Q R) (minCap₁ minCap₂ : ℕ → ℕ)
    (hcap : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    let gen := UCMultiDHKeyExchange.sampleTwoGen
    ConcreteEmulates
      (dhCorruptExecCutRuntimeSource twoSchnorrGroups twoDescDecoder control minCap₁)
      (dhExecCutRuntimeTarget twoSchnorrGroups twoDescDecoder gen control minCap₂)
      (dhReal twoSchnorrGroups gen) (fkeGroup twoSchnorrGroups gen).toProtocol
      (fun _ b => b) (fun _ _ => 0) ∧
    ConcreteEmulates
      (dhMultiCorruptExecCutRuntimeSource twoSchnorrGroups twoDescDecoder Decoder.bool control
        minCap₁)
      (dhMultiExecCutRuntimeTarget twoSchnorrGroups twoDescDecoder Decoder.bool gen control minCap₂)
      (dhMultiReal twoSchnorrGroups gen Bool) (fkeGroupMulti twoSchnorrGroups gen Bool).toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  ⟨dh_corrupt_execCut_concreteEmulates_admissible twoSchnorrGroups twoDescDecoder
      UCMultiDHKeyExchange.sampleTwoGen UCMultiDHKeyExchange.isPPTOn_sampleTwoGen control hcap,
    dhMulti_corrupt_execCut_concreteEmulates_admissible twoSchnorrGroups twoDescDecoder Decoder.bool
      UCMultiDHKeyExchange.sampleTwoGen UCMultiDHKeyExchange.isPPTOn_sampleTwoGen control hcap⟩

private example (C : Finset (Fin 2)) (minCap₁ minCap₂ : ℕ → ℕ)
    (hcap : ∀ κ, minCap₂ κ ≤ minCap₁ κ) :
    let gen := UCMultiDHKeyExchange.sampleTwoGen
    let D := dummyAdversary 2 (DhMultiRealQ Bool) (DhMultiRealR twoSchnorrGroups)
    (dhMultiExecCutSource twoSchnorrGroups twoDescDecoder Decoder.bool
      UCMultiDHKeyExchange.rPort).Eligible UCMultiDHKeyExchange.rPort D ∧
    ProtocolCap UCMultiDHKeyExchange.pPort
      (keMultiBackdoorPort twoSchnorrGroups twoDescDecoder Decoder.bool)
      (fkeGroupMulti twoSchnorrGroups gen Bool).toProtocol
      (dhMultiSim twoSchnorrGroups Bool) C UCMultiDHKeyExchange.params47Env ∧
    ExecCap UCMultiDHKeyExchange.pPort
      (keMultiBackdoorPort twoSchnorrGroups twoDescDecoder Decoder.bool)
      UCMultiDHKeyExchange.boolPort (fkeGroupMulti twoSchnorrGroups gen Bool).toProtocol
      (compSim (dhMultiSim twoSchnorrGroups Bool) UCMultiDHKeyExchange.passiveAdv) C
      UCMultiDHKeyExchange.params47Env ∧
    ConcreteWitness
      (dhMultiCorruptExecCutRuntimeSource twoSchnorrGroups twoDescDecoder Decoder.bool
        UCMultiDHKeyExchange.rPort minCap₁)
      (dhMultiExecCutRuntimeTarget twoSchnorrGroups twoDescDecoder Decoder.bool gen
        UCMultiDHKeyExchange.rPort minCap₂)
      (dhMultiReal twoSchnorrGroups gen Bool) (fkeGroupMulti twoSchnorrGroups gen Bool).toProtocol
      D (dhMultiSim twoSchnorrGroups Bool) (fun _ b => b) (fun _ _ => 0) ∧
    ConcreteWitness
      (dhMultiCorruptExecCutRuntimeSource twoSchnorrGroups twoDescDecoder Decoder.bool
        UCMultiDHKeyExchange.boolPort minCap₁)
      (dhMultiExecCutRuntimeTarget twoSchnorrGroups twoDescDecoder Decoder.bool gen
        UCMultiDHKeyExchange.boolPort minCap₂)
      (dhMultiReal twoSchnorrGroups gen Bool) (fkeGroupMulti twoSchnorrGroups gen Bool).toProtocol
      UCMultiDHKeyExchange.passiveAdv
      (compSim (dhMultiSim twoSchnorrGroups Bool) UCMultiDHKeyExchange.passiveAdv)
      (fun _ b => b) (fun _ _ => 0) := by
  intro gen D
  have hgen := UCMultiDHKeyExchange.isPPTOn_sampleTwoGen
  refine ⟨dhMultiSource_eligible_dummy twoSchnorrGroups twoDescDecoder Decoder.bool,
    protocolCap_fkeGroupMulti twoSchnorrGroups twoDescDecoder Decoder.bool gen hgen _ C _,
    execCap_fkeGroupMulti_of_cost twoSchnorrGroups twoDescDecoder Decoder.bool gen hgen
      (isPPT_compSim_dhMultiSim twoSchnorrGroups twoDescDecoder Decoder.bool
        UCMultiDHKeyExchange.passiveAdv_admissible)
      C _ hasPolyRequestCost_mParams47Env,
    dhMulti_corrupt_execCut_dummy_concreteWitness twoSchnorrGroups twoDescDecoder Decoder.bool gen
      hgen hcap,
    dhMulti_corrupt_execCut_concreteWitness twoSchnorrGroups twoDescDecoder Decoder.bool gen hgen
      UCMultiDHKeyExchange.boolPort hcap UCMultiDHKeyExchange.passiveAdv
      ⟨⟨UCMultiDHKeyExchange.passiveAdv_admissible.steady.choose⟩,
        UCMultiDHKeyExchange.passiveAdv_admissible⟩⟩

private example (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID)
    (gen : ℕ → ProbComp F.Desc) (hgen : IsPPTOn encUnary F.encDesc gen)
    {Q R : Type} (control : WordPort Q R)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun κ => (gen κ).eval)) :
    Witness (keGroupPartyPort F descDecoder) (dhRealNetPort F descDecoder)
      (dhExecCutSource F descDecoder (dhRealNetPort F descDecoder))
      (dhExecCutTarget F descDecoder gen (dhRealNetPort F descDecoder))
      (dhReal F gen) (fkeGroup F gen).toProtocol
      (dummyAdversary 2 DhRealQ (DhRealR F)) (dhSim F) ∧
    EmulatesOn (keGroupPartyPort F descDecoder) control
      (dhExecCutSource F descDecoder control) (dhExecCutTarget F descDecoder gen control)
      (dhReal F gen) (fkeGroup F gen).toProtocol ∧
    Witness (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder)
      (dhMultiExecCutSource F descDecoder sidDecoder
        (dhMultiRealNetPort F descDecoder sidDecoder))
      (dhMultiExecCutTarget F descDecoder sidDecoder gen
        (dhMultiRealNetPort F descDecoder sidDecoder))
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
      (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) (dhMultiSim F SID) ∧
    EmulatesOn (keGroupMultiPartyPort F descDecoder sidDecoder) control
      (dhMultiExecCutSource F descDecoder sidDecoder control)
      (dhMultiExecCutTarget F descDecoder sidDecoder gen control)
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol :=
  ⟨dh_execCut_dummy_witness_of_ddh F descDecoder gen hgen hddh,
    dh_emulatesOn_execCut_admissible_of_ddh F descDecoder gen hgen control hddh,
    dhMulti_execCut_dummy_witness_of_ddh F descDecoder sidDecoder gen hgen hddh,
    dhMulti_emulatesOn_execCut_admissible_of_ddh F descDecoder sidDecoder gen hgen control hddh⟩

private example (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID)
    (gen : ℕ → ProbComp F.Desc) (hgen : IsPPTOn encUnary F.encDesc gen)
    {Q R : Type} (control : WordPort Q R)
    {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame fun κ => (gen κ).eval)
      (F.toPrimeOrderGroupFamily.ddhRandomGame fun κ => (gen κ).eval)
      (PrimeOrderGroupFamily.WithinDDHControl F.toPrimeOrderGroupFamily) εDDH)
    (hneg : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible (fun κ => εDDH κ B)) :
    Witness (keGroupMultiPartyPort F descDecoder sidDecoder)
      (dhMultiRealNetPort F descDecoder sidDecoder)
      (dhMultiExecCutSource F descDecoder sidDecoder
        (dhMultiRealNetPort F descDecoder sidDecoder))
      (dhMultiExecCutTarget F descDecoder sidDecoder gen
        (dhMultiRealNetPort F descDecoder sidDecoder))
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol
      (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) (dhMultiSim F SID) ∧
    EmulatesOn (keGroupMultiPartyPort F descDecoder sidDecoder) control
      (dhMultiExecCutSource F descDecoder sidDecoder control)
      (dhMultiExecCutTarget F descDecoder sidDecoder gen control)
      (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol :=
  ⟨dhMulti_execCut_dummy_witness_of_ddh F descDecoder sidDecoder gen hgen
      (PrimeOrderGroupFamily.ddh_of_controlWithin hDDH hneg),
    dhMulti_emulatesOn_execCut_admissible_of_ddh F descDecoder sidDecoder gen hgen control
      (PrimeOrderGroupFamily.ddh_of_controlWithin hDDH hneg)⟩

end PositiveCoverage

section ForgedRefutations

open Classical in
private theorem one_div_eleven_ne_dyadic (m t : ℕ) : (1 : ℚ) / 11 ≠ (m : ℚ) / 2 ^ t := by
  intro h
  have h11 : 11 ∣ 2 ^ t := by
    refine ⟨m, ?_⟩
    have hq : ((2 ^ t : ℕ) : ℚ) = (11 * m : ℕ) := by
      have hne : (2 ^ t : ℚ) ≠ 0 := by positivity
      field_simp at h
      push_cast
      linarith
    exact_mod_cast hq
  have h2 : 11 ∣ 2 := (by decide : Nat.Prime 11).dvd_of_dvd_pow h11
  revert h2
  decide

private noncomputable abbrev td23Desc : twoSchnorrGroups.Desc := td23

private noncomputable def constGen23 : ℕ → ProbComp twoSchnorrGroups.Desc :=
  fun _ => pure td23Desc

open Classical in
private theorem constGen23_inv_sum (κ : ℕ) :
    ∑' d : twoSchnorrGroups.Desc,
      ((constGen23 κ).eval d).toNNReal * (twoSchnorrGroups.order d : ℝ≥0)⁻¹ = (11 : ℝ≥0)⁻¹ := by
  have hsupp : ∀ d, ((constGen23 κ).eval d).toNNReal = if d = td23Desc then 1 else 0 := fun d => by
    dsimp only [constGen23]
    rw [ProbComp.eval_pure, PMF.pure_apply, eq_comm]
    split_ifs <;> simp
  simp only [hsupp, ite_mul, one_mul, zero_mul]
  rw [tsum_ite_eq]
  rfl

private example (Φ : ℕ → FullRuntimeBudget → RuntimeBudget)
    (ε : ℕ → FullRuntimeBudget → ℝ≥0)
    (hneg : ∀ b, FullRuntimeBudget.IsPolynomial b → Negligible (fun κ => ε κ (b κ))) :
    HasPolyRequestCost UCMultiDHKeyExchange.pPort UCMultiDHKeyExchange.rPort
      (dhMultiKeyCheckEnv twoSchnorrGroups Bool true UCMultiDHKeyExchange.twoGroupDDHCheck) ∧
    (∀ m t : ℕ, (1 : ℚ) / 11 ≠ (m : ℚ) / 2 ^ t) ∧
    ¬ ConcreteEmulates
      (dhMultiExecCutFullConcreteSource twoSchnorrGroups twoDescDecoder Decoder.bool
        UCMultiDHKeyExchange.rPort (fun _ => UCMultiDHKeyExchange.twoDescBits)
        (fun _ => UCMultiDHKeyExchange.twoElemBits)
        (fun _ => UCMultiDHKeyExchange.twoDummyReplyCap))
      (dhMultiExecCutRuntimeTarget twoSchnorrGroups twoDescDecoder Decoder.bool constGen23
        UCMultiDHKeyExchange.rPort (fun _ => UCMultiDHKeyExchange.twoDummyReplyCap))
      (dhMultiReal twoSchnorrGroups constGen23 Bool)
      (fkeGroupMulti twoSchnorrGroups constGen23 Bool).toProtocol Φ ε := by
  refine ⟨hasPolyRequestCost_dhMultiKeyCheckEnv twoSchnorrGroups twoDescDecoder Decoder.bool true
      UCMultiDHKeyExchange.twoGroupDDHCheck,
    one_div_eleven_ne_dyadic,
    not_dhMulti_execCut_concreteEmulates_of_check twoSchnorrGroups twoDescDecoder Decoder.bool
      constGen23 true UCMultiDHKeyExchange.twoGroupDDHCheck
      UCMultiDHKeyExchange.computableInPolyTime_twoGroupDDHCheck
      (by fun_prop) (by fun_prop) (by fun_prop) Φ ε fun budget hpoly _ => ?_⟩
  obtain ⟨κ, hκ⟩ := (((hneg budget hpoly) 0).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 2))).exists
  have hmem23 : td23Desc ∈ (UCMultiDHKeyExchange.sampleTwoGen 0).eval.support := by
    dsimp only [UCMultiDHKeyExchange.sampleTwoGen]
    rw [show ((if (0 : ℕ) % 2 == 0 then td23 else td47) :
          twoSchnorrGroups.Desc) = td23Desc from rfl,
      ProbComp.eval_pure, PMF.support_pure]
    rfl
  refine ⟨κ, fun d hd a b => ?_, fun d hd u v w₁ w₂ h1 h2 => ?_, ?_⟩
  · rw [constGen23, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    exact UCMultiDHKeyExchange.twoGroupDDHCheck_real 0 td23Desc hmem23 a b
  · rw [constGen23, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    exact UCMultiDHKeyExchange.twoGroupDDHCheck_uniq td23Desc u v w₁ w₂ h1 h2
  · rw [constGen23_inv_sum]
    simp only [pow_zero, one_mul] at hκ
    have hκR : (ε κ (budget κ) : ℝ) < 1 / 2 := hκ
    have hlt : (ε κ (budget κ) : ℝ) + (11 : ℝ)⁻¹ < 1 := by linarith
    exact_mod_cast hlt

private example :
    ¬ (dhMultiExecCutSource twoSchnorrGroups twoDescDecoder Decoder.bool
        UCMultiDHKeyExchange.boolPort).Eligible
        UCMultiDHKeyExchange.boolPort UCMultiDHKeyExchange.replayAdv ∧
    ¬ (dhMultiExecCutSource twoSchnorrGroups twoDescDecoder Decoder.bool
        UCMultiDHKeyExchange.rPort).Eligible
        UCMultiDHKeyExchange.rPort UCMultiDHKeyExchange.expReplyAdv ∧
    ¬ (dhMultiCorruptExecCutRuntimeSource twoSchnorrGroups twoDescDecoder Decoder.bool
        UCMultiDHKeyExchange.rPort (fun _ => 1)).tester 0 ⟨⟨1, 1, 1⟩, ⟨1, 1, 1⟩, 0, 0⟩
        UCMultiDHKeyExchange.overlongAdv {0} UCMultiDHKeyExchange.params47Env
        (fun _ => pure []) := by
  refine ⟨fun h => UCMultiDHKeyExchange.not_dhMultiAdversaryAdmissible_replayAdv h.2,
    fun h => UCMultiDHKeyExchange.not_isPPT_expReplyAdv h.1, fun h => ?_⟩
  have hlt : 1 ≤ 0 := h.2.1
  exact absurd hlt (by decide)

end ForgedRefutations

section EchoDoublingSeparation

private def dhDoublingAdv {PIn POut NQ NR : Type} :
    ExecAdversary 2 PIn POut NQ NR (List Bool) (List Bool) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle := fun q _ => pure (q ++ q, PUnit.unit) }

private theorem dhDoublingAdv_cost {PIn POut NQ NR : Type}
    (net : WordPort (RoutedNetQ 2 PIn NQ) (RoutedNetR POut NR)) :
    AdversaryRequestCostBounded net bitsPort
      (dhDoublingAdv (PIn := PIn) (POut := POut) (NQ := NQ) (NR := NR)) := by
  refine ⟨fun _ _ => 0,
    (ComputableInPolyTime.const (encIn := encProd (encPPTParam 2) encBits) 0).polyBounded,
    fun _ _ _ => ?_⟩
  change OracleComp.IsCostBounded _ (pure _) 0
  exact OracleComp.IsCostBounded.pure _ 0

private theorem dhDoublingAdv_steady {PIn POut NQ NR : Type}
    (net : WordPort (RoutedNetQ 2 PIn NQ) (RoutedNetR POut NR)) :
    SteadyAdversaryAdmissible net bitsPort
      (dhDoublingAdv (PIn := PIn) (POut := POut) (NQ := NQ) (NR := NR)) := by
  have _ : ComputableInPolyTime bitsPort.reply encBits encBits := ComputableInPolyTime.id'
  have _ : ComputableInPolyTime bitsPort.queryDecoder.decode encBits encBits :=
    bitsPort.queryDecoder.computableInPolyTime
  refine ⟨⟨{
      codec := fun _ _ => punitWordCodec
      init := by
        dsimp only [dhDoublingAdv, punitWordCodec]
        exact (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
      handle := by
        dsimp only [wordHandle, dhDoublingAdv, punitWordCodec, StateT.run]
        simp only [ProbOracleComp.lowerWith_pure, map_pure]
        change IsOraclePPTOn (Operation := (WordInterface.net net).Channel)
          (encHandlerCall (encPPTParam 2)
            (encFinite (WordInterface.net bitsPort).Channel) encBits)
          (encProd encBits encBits)
          (fun x => pure (x.2.1.2 ++ x.2.1.2, ([] : List Bool)))
        realize_ppt
      normalize := by
        dsimp only [punitWordCodec]
        realize_ppt
      growth := fun _ _ => 0
      growth_poly :=
        (ComputableInPolyTime.const (encIn := encProd (encPPTParam 2) encBits) 0).polyBounded
      preserve := fun _ _ _ _ hr => by
        rcases hr with ⟨_, _, rfl⟩
        dsimp only [punitWordCodec]
        exact Nat.le_add_right _ _ },
      fun _ _ _ => le_rfl⟩,
    ⟨fun _ _ => 0, ComputableInPolyTime.const 0,
      fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩⟩

private theorem dhDoublingAdv_dhAdmissible (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    DhAdversaryAdmissible F descDecoder bitsPort
      (dhDoublingAdv (PIn := KeGroupInput) (POut := F.Desc ⊕ List Bool) (NQ := DhNetQ)
        (NR := DhNetR F)) :=
  ⟨(dhDoublingAdv_steady _).steady,
    ⟨fun _ _ => 0, ComputableInPolyTime.const 0,
      fun _ _ _ _ => by
        dsimp only [dhDoublingAdv, StateT.run]
        exact OracleComp.QueriesSatisfy.pure _⟩⟩

private theorem dhDoublingAdv_compSim_step {PIn POut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (S : ExecAdversary 2 PIn POut NQ₂ NR₂ (RoutedNetQ 2 PIn NQ₁) (RoutedNetR POut NR₁)) :
    ∀ κ C (q : List Bool) s, ∃ s',
      (((compSim S (dhDoublingAdv (PIn := PIn) (POut := POut) (NQ := NQ₁) (NR := NR₁)) κ
        C).handle q).run s) = pure (q ++ q, s') := by
  intro κ C q s
  refine ⟨(PUnit.unit, s.2), ?_⟩
  dsimp only [compSim, Machine.comp, dhDoublingAdv, StateT.run]
  rw [Machine.runFrom_pure, map_pure]
  rfl

private def dhFeedbackEnv {PIn POut : Type} :
    Environment 2 PIn POut (List Bool) (List Bool) := fun κ _ =>
  OracleComp.iterate (κ + 1)
    (fun w : List Bool => queryAdv (In := PIn) (Out := POut) w) [true] >>= fun _ => pure true

private theorem dhFeedbackEnv_isPPT {PIn POut : Type}
    (party : WordPort (Fin 2 × PIn) (Option POut)) :
    (dhFeedbackEnv (PIn := PIn) (POut := POut)).IsPPT party bitsPort := by
  let iE := WordInterface.exec party bitsPort
  let inv (e : EnvParam) (_ : ℕ) (w : List Bool) : Prop := w.length ≤ max 1 e.replyBound
  have _ : ComputableInPolyTime bitsPort.query encBits encBits := ComputableInPolyTime.id'
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      fun p : EnvParam × List Bool =>
        ProbOracleComp.lowerWith iE p.1.replyBound (queryAdv (In := PIn) (Out := POut) p.2) :=
    (iE.isOraclePPTOn_lowerWith_query
      (query := fun p : EnvParam × List Bool => Sum.inr p.2)
      (ComputableInPolyTime.const (encIn := encProd encEnvParam encBits) (iE.channel (Sum.inr [])))
      (ComputableInPolyTime.snd encEnvParam encBits)
      (by realize_ppt : ComputableInPolyTime (fun p : EnvParam × List Bool => p.1.replyBound)
        (encProd encEnvParam encBits) encUnary)).congr fun p _ o t => by
      dsimp only [queryAdv]
      rw [show ⇑(iE.reply (Sum.inr p.2)) = id from rfl, id_map]
  have hloop : IsOraclePPTOn (Operation := iE.Channel) encEnvParam encBits fun e : EnvParam =>
      OracleComp.iterate (e.secParam + 1) (fun w : List Bool =>
        ProbOracleComp.lowerWith iE e.replyBound (queryAdv (In := PIn) (Out := POut) w))
        [true] := by
    refine (IsOraclePPTOn.iterateWith_spec
      (input := encEnvParam) (stateEncoding := encBits)
      (count := fun e : EnvParam => e.secParam + 1) (initial := fun _ => [true])
      (by realize_ppt) (ComputableInPolyTime.const [true]) hstep inv
      (fun _ => Nat.le_max_left 1 _) (fun e _ _ _ _ w hw => ?_)
      (size := fun e : EnvParam => max 1 e.replyBound)
      ((by realize_ppt : ComputableInPolyTime (fun e : EnvParam => max 1 e.replyBound)
        encEnvParam encUnary).polyBounded)
      (fun _ _ _ _ hw => hw)).1
    simp only [queryAdv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_query,
      WordInterface.lowerQuery, OracleComp.mem_supportWith_map_iff] at hw
    rcases hw with ⟨bs, ⟨raw, _, rfl⟩, rfl⟩
    dsimp only [inv, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      WordInterface.decodeReply, bitsPort, Decoder.bits]
    exact (List.length_take_le e.replyBound raw).trans (Nat.le_max_right 1 _)
  refine (hloop.map_discard (ComputableInPolyTime.const true)).congr fun e _ o t => ?_
  dsimp only [iE]
  simp only [dhFeedbackEnv, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure,
    map_eq_pure_bind, lowerWith_iterate]

private theorem iterate_succ_left {ι : Type _} {spec : OracleSpec ι} {State : Type _}
    (n : ℕ) (step : State → OracleComp spec State) (w : State) :
    OracleComp.iterate (n + 1) step w = step w >>= OracleComp.iterate n step := by
  induction n generalizing w with
  | zero => simp [OracleComp.iterate]
  | succ n ih =>
    calc OracleComp.iterate (n + 2) step w
        = OracleComp.iterate (n + 1) step w >>= step := rfl
      _ = (step w >>= OracleComp.iterate n step) >>= step := by rw [ih w]
      _ = step w >>= fun w' => (OracleComp.iterate n step w' >>= step) := bind_assoc _ _ _
      _ = step w >>= OracleComp.iterate (n + 1) step := rfl

private theorem mem_support_liftAdversary_doubling {PIn POut NetQ NetR : Type}
    {party : WordPort (Fin 2 × PIn) (Option POut)} {net : WordPort NetQ NetR}
    (A : Adversary 2 (List Bool) (List Bool) NetQ NetR)
    {κ : ℕ} {C : Finset (Fin 2)} {b : ℕ} {w₀ : List Bool}
    {s s' : (A κ C).State} (hs' : (((A κ C).handle w₀).run s) = pure (w₀ ++ w₀, s')) :
    ((w₀ ++ w₀, s'), PUnit.unit) ∈
      (ProbOracleComp.runWith (fun _ _ => pure ([], PUnit.unit))
        (ProbOracleComp.lowerWith (WordInterface.exec party net) b
          (((liftAdversary (Out := POut) (A κ C)).handle (Sum.inr w₀)).run s))
        PUnit.unit).support := by
  have heq : (((liftAdversary (n := 2) (In := PIn) (Out := POut) (A κ C)).handle
      (Sum.inr w₀)).run s) = pure (w₀ ++ w₀, s') := by
    dsimp only [liftAdversary, Machine.liftRight]
    change Machine.liftRightProgram _ (((A κ C).handle w₀).run s) = _
    rw [hs']
    rfl
  rw [heq]
  change (((w₀ ++ w₀, s'), PUnit.unit) : (List Bool × (A κ C).State) × PUnit) ∈
    (ProbOracleComp.runWith (fun _ _ => pure ([], PUnit.unit))
      (ProbOracleComp.lowerWith (WordInterface.exec party net) b
        (pure ((w₀ ++ w₀, s') : List Bool × (A κ C).State))) PUnit.unit).support
  rw [ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
  simp

private theorem two_pow_mul_le_of_repliesFitOn {PIn POut NetQ NetR : Type}
    {party : WordPort (Fin 2 × PIn) (Option POut)} {net : WordPort NetQ NetR}
    (A : Adversary 2 (List Bool) (List Bool) NetQ NetR)
    (hstep : ∀ κ C q s, ∃ s', (((A κ C).handle q).run s) = pure (q ++ q, s'))
    {κ : ℕ} {C : Finset (Fin 2)} {b cap : ℕ} :
    ∀ (t : ℕ) (w₀ : List Bool) (s : (liftAdversary (Out := POut) (A κ C)).State),
      RepliesFitOn (liftAdversary (Out := POut) (A κ C))
        (WordInterface.exec party net) (WordInterface.exec party bitsPort)
        b cap (fun _ _ => pure ([], PUnit.unit))
        (OracleComp.iterate (t + 1) (fun w : List Bool => queryAdv w) w₀ >>=
          fun _ => pure true)
        s PUnit.unit →
      2 ^ (t + 1) * w₀.length ≤ cap := by
  intro t
  induction t with
  | zero =>
    intro w₀ s hfit
    rw [iterate_succ_left, bind_assoc] at hfit
    cases hfit with
    | query hq _ =>
      obtain ⟨s', hs'⟩ := hstep κ C w₀ s
      have hlen := hq _ (mem_support_liftAdversary_doubling A hs')
      simpa [WordInterface.exec, WordInterface.sum, WordInterface.net, bitsPort,
        List.length_append, two_mul] using hlen
  | succ t ih =>
    intro w₀ s hfit
    rw [iterate_succ_left, bind_assoc] at hfit
    cases hfit with
    | query _ hcont =>
      obtain ⟨s', hs'⟩ := hstep κ C w₀ s
      have ihb := ih (w₀ ++ w₀) s' (hcont _ (mem_support_liftAdversary_doubling A hs'))
      have hpow : 2 ^ (t + 1 + 1) * w₀.length =
          2 ^ (t + 1) * (w₀.length + w₀.length) := by ring
      rw [hpow]
      simpa [List.length_append] using ihb

private theorem not_adversaryCap_dhFeedbackEnv {PIn POut NetQ NetR : Type}
    {party : WordPort (Fin 2 × PIn) (Option POut)} {net : WordPort NetQ NetR}
    (A : Adversary 2 (List Bool) (List Bool) NetQ NetR)
    (hstep : ∀ κ C q s, ∃ s', (((A κ C).handle q).run s) = pure (q ++ q, s'))
    (C : Finset (Fin 2)) :
    ¬ AdversaryCap party net bitsPort A C dhFeedbackEnv := by
  intro ⟨cap, hcapPoly, hreach⟩
  have hfn : ComputableInPolyTime (fun κ => cap ⟨κ, 0, []⟩) encUnary encUnary :=
    hcapPoly.comp (by realize_ppt)
  obtain ⟨c, d, hc⟩ := hfn.polyBounded.exists_le
  obtain ⟨κ, hκ⟩ := (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow
    (c : ℝ) d (by norm_num : (1 : ℝ) < 2)).exists
  obtain ⟨s₀, hs₀⟩ := PMF.support_nonempty ((A κ C).init.eval)
  have hle := two_pow_mul_le_of_repliesFitOn A hstep κ [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ _ => pure ([], PUnit.unit)) PUnit.unit s₀ hs₀)
  have hpow : (2 : ℝ) ^ κ ≤ (cap ⟨κ, 0, []⟩ : ℝ) := by
    have : 2 ^ κ ≤ cap ⟨κ, 0, []⟩ := (Nat.pow_le_pow_right (by decide) (Nat.le_succ κ)).trans
      (by simpa using hle)
    exact_mod_cast this
  have hcκ : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by simpa using hc κ
  have hcR : (cap ⟨κ, 0, []⟩ : ℝ) ≤ (c : ℝ) * ((κ : ℝ) + 1) ^ d := by exact_mod_cast hcκ
  linarith

private example (C : Finset (Fin 2)) :
    let gen := UCMultiDHKeyExchange.sampleTwoGen
    let A : ExecAdversary 2 KeGroupInput (twoSchnorrGroups.Desc ⊕ List Bool) DhNetQ
      (DhNetR twoSchnorrGroups) (List Bool) (List Bool) := dhDoublingAdv
    let S := compSim (dhSim twoSchnorrGroups) A
    (dhTarget twoSchnorrGroups twoDescDecoder (List Bool) (List Bool)).Tests
      UCDHKeyExchangePPT.pPort bitsPort S C dhFeedbackEnv ∧
    ¬ (dhExecCutTarget twoSchnorrGroups twoDescDecoder gen bitsPort).Tests
      UCDHKeyExchangePPT.pPort bitsPort S C dhFeedbackEnv ∧
    ¬ (dhExecCutSource twoSchnorrGroups twoDescDecoder bitsPort).Tests
      UCDHKeyExchangePPT.pPort bitsPort A C dhFeedbackEnv := by
  intro gen A S
  have hgen := UCMultiDHKeyExchange.isPPTOn_sampleTwoGen
  have hTgt : (dhTarget twoSchnorrGroups twoDescDecoder (List Bool) (List Bool)).Tests
      UCDHKeyExchangePPT.pPort bitsPort S C dhFeedbackEnv :=
    ⟨dhFeedbackEnv_isPPT UCDHKeyExchangePPT.pPort, trivial⟩
  have hNoCut : ¬ (dhExecCutTarget twoSchnorrGroups twoDescDecoder gen bitsPort).Tests
      UCDHKeyExchangePPT.pPort bitsPort S C dhFeedbackEnv := by
    intro h
    dsimp only [dhExecCutTarget] at h
    rw [Profile.tests_execCut_iff] at h
    exact not_adversaryCap_dhFeedbackEnv S (dhDoublingAdv_compSim_step _) C h.2.1
  refine ⟨hTgt, hNoCut, fun hSrc => ?_⟩
  have hcap := (execCap_dhReal_of_cost twoSchnorrGroups twoDescDecoder gen hgen
    ⟨(dhDoublingAdv_steady UCDHKeyExchangePPT.rPort).steady.choose⟩
    (dhDoublingAdv_cost UCDHKeyExchangePPT.rPort) C dhFeedbackEnv hSrc.2).1
  exact not_adversaryCap_dhFeedbackEnv A (fun _ _ q s => ⟨s, rfl⟩) C hcap

private example (C : Finset (Fin 2)) :
    let gen := UCMultiDHKeyExchange.sampleTwoGen
    let A : ExecAdversary 2 (SubSessionInput Bool KeGroupInput)
      (twoSchnorrGroups.Desc ⊕ List Bool) (DhMultiNetQ Bool) (DhNetR twoSchnorrGroups)
      (List Bool) (List Bool) := dhDoublingAdv
    let S := compSim (dhMultiSim twoSchnorrGroups Bool) A
    (dhMultiTarget twoSchnorrGroups twoDescDecoder Decoder.bool (List Bool) (List Bool)).Tests
      UCMultiDHKeyExchange.pPort bitsPort S C dhFeedbackEnv ∧
    ¬ (dhMultiExecCutTarget twoSchnorrGroups twoDescDecoder Decoder.bool gen bitsPort).Tests
      UCMultiDHKeyExchange.pPort bitsPort S C dhFeedbackEnv ∧
    ¬ (dhMultiExecCutSource twoSchnorrGroups twoDescDecoder Decoder.bool bitsPort).Tests
      UCMultiDHKeyExchange.pPort bitsPort A C dhFeedbackEnv := by
  intro gen A S
  have hgen := UCMultiDHKeyExchange.isPPTOn_sampleTwoGen
  have hTgt :
      (dhMultiTarget twoSchnorrGroups twoDescDecoder Decoder.bool (List Bool) (List Bool)).Tests
        UCMultiDHKeyExchange.pPort bitsPort S C dhFeedbackEnv :=
    ⟨dhFeedbackEnv_isPPT UCMultiDHKeyExchange.pPort, trivial⟩
  have hNoCut : ¬ (dhMultiExecCutTarget twoSchnorrGroups twoDescDecoder Decoder.bool gen
      bitsPort).Tests UCMultiDHKeyExchange.pPort bitsPort S C dhFeedbackEnv := by
    intro h
    dsimp only [dhMultiExecCutTarget] at h
    rw [Profile.tests_execCut_iff] at h
    exact not_adversaryCap_dhFeedbackEnv S (dhDoublingAdv_compSim_step _) C h.2.1
  refine ⟨hTgt, hNoCut, fun hSrc => ?_⟩
  have hcap := (execCap_dhMultiReal_of_cost twoSchnorrGroups twoDescDecoder Decoder.bool gen hgen
    ⟨(dhDoublingAdv_steady _).steady.choose⟩ (dhDoublingAdv_cost _) C dhFeedbackEnv hSrc.2).1
  exact not_adversaryCap_dhFeedbackEnv A (fun _ _ q s => ⟨s, rfl⟩) C hcap

private example (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    (gen : ℕ → ProbComp F.Desc) (hgen : IsPPTOn encUnary F.encDesc gen)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun κ => (gen κ).eval)) (C : Finset (Fin 2)) :
    let A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F)
      (List Bool) (List Bool) := dhDoublingAdv
    let S := compSim (dhSim F) A
    ¬ (dhSource F descDecoder bitsPort).Tests (keGroupPartyPort F descDecoder)
      bitsPort A C dhFeedbackEnv ∧
    (dhTarget F descDecoder (List Bool) (List Bool)).Tests (keGroupPartyPort F descDecoder)
      bitsPort S C dhFeedbackEnv ∧
    ¬ (dhExecCutTarget F descDecoder gen bitsPort).Tests (keGroupPartyPort F descDecoder)
      bitsPort S C dhFeedbackEnv ∧
    ¬ (dhExecCutSource F descDecoder bitsPort).Tests (keGroupPartyPort F descDecoder)
      bitsPort A C dhFeedbackEnv := by
  intro A S
  have hw := dh_execCut_witness_of_ddh F descDecoder gen hgen bitsPort hddh A
    ⟨⟨(dhDoublingAdv_dhAdmissible F descDecoder).steady.choose⟩,
      dhDoublingAdv_dhAdmissible F descDecoder⟩
  have hNoSrc : ¬ (dhSource F descDecoder bitsPort).Tests (keGroupPartyPort F descDecoder)
      bitsPort A C dhFeedbackEnv :=
    fun hSrc => not_adversaryCap_dhFeedbackEnv A (fun _ _ q s => ⟨s, rfl⟩) C hSrc.2
  have hNoCut : ¬ (dhExecCutTarget F descDecoder gen bitsPort).Tests
      (keGroupPartyPort F descDecoder) bitsPort S C dhFeedbackEnv := by
    intro h
    dsimp only [dhExecCutTarget] at h
    rw [Profile.tests_execCut_iff] at h
    exact not_adversaryCap_dhFeedbackEnv S (dhDoublingAdv_compSim_step _) C h.2.1
  exact ⟨hNoSrc, ⟨dhFeedbackEnv_isPPT _, trivial⟩, hNoCut,
    fun hSrc => hNoCut (hw.carry C dhFeedbackEnv hSrc)⟩

private example (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)
    {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool} (sidDecoder : Decoder encSID)
    (gen : ℕ → ProbComp F.Desc) (hgen : IsPPTOn encUnary F.encDesc gen)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun κ => (gen κ).eval)) (C : Finset (Fin 2)) :
    let A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) (List Bool) (List Bool) := dhDoublingAdv
    let S := compSim (dhMultiSim F SID) A
    (dhMultiTarget F descDecoder sidDecoder (List Bool) (List Bool)).Tests
      (keGroupMultiPartyPort F descDecoder sidDecoder) bitsPort S C dhFeedbackEnv ∧
    ¬ (dhMultiExecCutTarget F descDecoder sidDecoder gen bitsPort).Tests
      (keGroupMultiPartyPort F descDecoder sidDecoder) bitsPort S C dhFeedbackEnv ∧
    ¬ (dhMultiExecCutSource F descDecoder sidDecoder bitsPort).Tests
      (keGroupMultiPartyPort F descDecoder sidDecoder) bitsPort A C dhFeedbackEnv := by
  intro A S
  have hw := dhMulti_execCut_witness_of_ddh F descDecoder sidDecoder gen hgen bitsPort hddh A
    ⟨⟨(dhDoublingAdv_steady _).steady.choose⟩, dhDoublingAdv_steady _⟩
  have hNoCut : ¬ (dhMultiExecCutTarget F descDecoder sidDecoder gen bitsPort).Tests
      (keGroupMultiPartyPort F descDecoder sidDecoder) bitsPort S C dhFeedbackEnv := by
    intro h
    dsimp only [dhMultiExecCutTarget] at h
    rw [Profile.tests_execCut_iff] at h
    exact not_adversaryCap_dhFeedbackEnv S (dhDoublingAdv_compSim_step _) C h.2.1
  exact ⟨⟨dhFeedbackEnv_isPPT _, trivial⟩, hNoCut,
    fun hSrc => hNoCut (hw.carry C dhFeedbackEnv hSrc)⟩

end EchoDoublingSeparation

end CslibFrontierTests.Crypto.UCDHKeyExchangeExecCut

/-!
## Uniform circuit-family `n`-party malicious GMW over `(fMultiHComWord, fHComMulWord)`

External `module`-mode client tests for `AuthGMWMultiParty.MaliciousGMWCircuitFamilyRealize`
(`#1212`, `#5285`, `#10521`), reusing `UCDHKeyExchangeExecCut`'s `bitsPort`, `bitWordBox`,
`dhDoublingAdv`, and `dhFeedbackEnv` helpers:
1. Computability of `maliciousGMWCircuitFamilyWordProtocol` and `maliciousGMWCircuitFamilyWordSim`,
   and routed network-port round-trips plus session-wire separation at `n = 1` and `n = 3`.
2. Strict-PPT and emulation certificates across `n = 1, 2, 3` and arbitrary control ports on a
   growing `.and` circuit family (`wIn κ = wOut κ = κ + 1`, `size = n * (κ + 1)`), plus zero-output
   and zero-width families.
3. Exact zero-error `n = 0` (exponential output width, empty total party port) and `n = 1`
   (arbitrary non-uniform family) boundaries, all eight corruption sets at `n = 3`, and
   non-negligibility of `authGMWWordErr` at exponential input width.
4. Interactive six-query `(κ, z)`-scaling environment (unbounded by any constant request cost in
   either `κ` or `z`), `RuntimeBudget` inhabitation, `0 < err < 1` at `κ = 20`, arbitrary pure
   environment for real-side `ExecCap`, zero-state budget rejection, and `n = 1` instantiation.
5. Non-steady reply-storing adversary (`cfStoreReplyAdv`) accepted by real-side `ExecCap` and both
   closed `IsPPT` output laws while rejected by both source profiles (at `n = 1` and `n = 3`).
6. Premature-output protocol refutation contrasted with `PMF.pure false` for the real protocol, and
   the `#10521` echo-doubling separation at `n = 2` for every static corruption set.
-/

namespace CslibFrontierTests.Crypto.UCMaliciousGMWCircuitFamilyWord

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal
open UCDHKeyExchangeExecCut
  (bitsPort bitWordBox bitWordBox_injective card_bits_box_lt dhDoublingAdv dhDoublingAdv_cost
    dhDoublingAdv_steady dhDoublingAdv_compSim_step dhFeedbackEnv dhFeedbackEnv_isPPT
    not_adversaryCap_dhFeedbackEnv)

private abbrev cfWidth : ℕ → ℕ := fun κ => κ + 1

private theorem cfWidth_polyTime : ComputableInPolyTime cfWidth encUnary encUnary :=
  ComputableInPolyTime.unary_add' .id' (.const 1)

private def cfUnaryDraw : Computational.Sampler := fun κ => pure (encUnary κ)

private theorem cfUnaryDraw_isPPTOn : IsPPTOn encUnary encBits cfUnaryDraw :=
  (show ComputableInPolyTime encUnary encUnary encBits by realize_ppt).isPPTOn

private def cfAndInputZeroProg (totalW : ℕ) (ht : 0 < totalW) :
    (m : ℕ) → m ≤ totalW → Program Boolean.signature totalW m
  | 0, _ => .empty
  | k + 1, hk =>
    (cfAndInputZeroProg totalW ht k (Nat.le_of_succ_le hk)).gate
      ⟨.and, fun s => if s = 0 then .input ⟨k, by omega⟩ else .input ⟨0, ht⟩⟩

private theorem code_cfAndInputZeroProg (totalW : ℕ) (ht : 0 < totalW) :
    ∀ (m : ℕ) (hm : m ≤ totalW),
      (cfAndInputZeroProg totalW ht m hm).code =
        (List.range m).map fun j => (Boolean.Op.and, [j, 0])
  | 0, _ => rfl
  | k + 1, hk => by
    rw [cfAndInputZeroProg, Program.code_gate,
      code_cfAndInputZeroProg totalW ht k (Nat.le_of_succ_le hk),
      List.range_succ, List.map_append, List.map_singleton]
    rfl

private def cfGrowingAndFamily (n : ℕ) [NeZero n] (κ : ℕ) :
    Circuit Boolean.signature (n * cfWidth κ) (n * cfWidth κ) where
  size := n * (κ + 1)
  program := cfAndInputZeroProg (n * (κ + 1))
    (Nat.mul_pos (NeZero.pos n) (Nat.succ_pos κ)) (n * (κ + 1)) le_rfl
  outputs u := .gate ⟨u.val, u.isLt⟩

private theorem computable_cfGrowingAndFamily_code (n : ℕ) [NeZero n] :
    ComputableInPolyTime (fun κ => (cfGrowingAndFamily n κ).code) encUnary Boolean.encCode := by
  have hm : ComputableInPolyTime (fun κ : ℕ => n * (κ + 1)) encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (.const n) cfWidth_polyTime
  have hgates : ComputableInPolyTime
      (fun κ : ℕ => (List.range (n * (κ + 1))).map fun j => (Boolean.Op.and, [j, 0]))
      encUnary (encList Boolean.encGate) :=
    ComputableInPolyTime.listTabulate hm
      ((ComputableInPolyTime.const Boolean.Op.and).prod
        (ComputableInPolyTime.cons' (ComputableInPolyTime.unary_to_binary.comp (.snd _ _))
          (.const [0])))
  have houts : ComputableInPolyTime
      (fun κ : ℕ => (List.range (n * (κ + 1))).map fun u => n * (κ + 1) + u)
      encUnary (encList encNat) :=
    ComputableInPolyTime.listTabulate hm
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (hm.comp (.fst _ _)) (.snd _ _)))
  refine (hgates.prod houts).of_enc_eq fun κ => congrArg Boolean.encCode ?_
  refine Prod.ext ?_ ?_
  · simp only [cfGrowingAndFamily, Circuit.code, code_cfAndInputZeroProg]
  · refine List.ext_getElem
      (by simp only [cfGrowingAndFamily, Circuit.code, List.length_ofFn, List.length_map,
        List.length_range]) fun u _ _ => ?_
    simp only [cfGrowingAndFamily, Circuit.code, List.getElem_ofFn, List.getElem_map,
      List.getElem_range, Wire.toNat_gate]

private theorem gmwCircuitFamilyCap_cfGrowingAnd (n : ℕ) [NeZero n] (κ : ℕ) :
    gmwCircuitFamilyCap n cfWidth cfWidth (cfGrowingAndFamily n) κ = 6 * (n * (κ + 1)) + 2 := by
  simp only [gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, cfGrowingAndFamily, cfWidth]
  omega

private theorem cfWordErr_growingAnd_20 :
    (0 < authGMWWordErr 2 (gmwCircuitFamilyCap 2 cfWidth cfWidth (cfGrowingAndFamily 2)) 20 ∧
      authGMWWordErr 2 (gmwCircuitFamilyCap 2 cfWidth cfWidth (cfGrowingAndFamily 2)) 20 < 1) ∧
    (0 < authGMWWordErr 3 (gmwCircuitFamilyCap 3 cfWidth cfWidth (cfGrowingAndFamily 3)) 20 ∧
      authGMWWordErr 3 (gmwCircuitFamilyCap 3 cfWidth cfWidth (cfGrowingAndFamily 3)) 20 < 1) := by
  simp only [authGMWWordErr, gmwCircuitFamilyCap_cfGrowingAnd]
  norm_num

/-- Computable instantiation of `maliciousGMWCircuitFamilyWordProtocol` (no `noncomputable`). -/
private def cfWordProto3 :
    Protocol 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWRealQ 3) (Unit ⊕ AuthGMWRealR 3) :=
  maliciousGMWCircuitFamilyWordProtocol 3 cfWidth cfWidth (cfGrowingAndFamily 3)

/-- Computable instantiation of `maliciousGMWCircuitFamilyWordSim` (no `noncomputable`). -/
private def cfWordSim3 :
    Adversary 3
      (RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ AuthGMWRealQ 3))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWRealR 3))
      (GMWCircuitFamilyIdealQ 3) (GMWCircuitFamilyIdealR 3) :=
  maliciousGMWCircuitFamilyWordSim 3 cfWidth cfWidth (cfGrowingAndFamily 3)

/-- Session-`0` `fMultiHComWord` commit query routed through the real network port. -/
private def cfMHCommitQuery (n : ℕ) [NeZero n] :
    RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWRealQ n) :=
  .inr (.inr (.inr (.sub 0 (.inl (0, .commit 2 true)))))

/-- Session-`0` `fMultiHComWord` backdoor status query routed through the real network port. -/
private def cfMHBackQuery (n : ℕ) [NeZero n] :
    RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWRealQ n) :=
  .inr (.inr (.inr (.sub 0 (.inr (.queryCommit 0 2)))))

/-- First pairwise `fHComMulWord` session query at `n = 3`. -/
private def cfMulQuery3 :
    RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ AuthGMWRealQ 3) :=
  .inr (.inr (.inr (.sub (⟨0, by decide⟩ : Fin (pairCount 3)).succ (.inl (1, .queryMul 4)))))

/-- Routed port round-trips and session-wire separation at `n = 1` (`pairCount 1 = 0`) and `n = 3`
(`pairCount 3 = 3`), covering party input, outer `Unit`, outer `AuthGMWNetQ.abort`, session-`0`
`fMultiHComWord` (party and backdoor, plus `openedLin` reply), and session-`1` `fHComMulWord`. -/
private example :
    let p1 := maliciousGMWCircuitFamilyWordRealNetPort 1
    let p3 := maliciousGMWCircuitFamilyWordRealNetPort 3
    let qUnit1 : RoutedNetQ 1 (SFEInput (List Bool)) (Unit ⊕ AuthGMWRealQ 1) := .inr (.inl ())
    let qAbort3 : RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ AuthGMWRealQ 3) :=
      .inr (.inr (.inr (.outer .abort)))
    let rOpen3 : RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWRealR 3) :=
      .inr (.inr (.inr (.inr ⟨0, .inl (some (.openedLin 0 [1, 3] true))⟩)))
    p1.queryDecoder.decode (p1.query (.inl (0, .input [true, false]))) =
        .inl (0, .input [true, false]) ∧
      p1.queryDecoder.decode (p1.query qUnit1) = qUnit1 ∧
      p1.queryDecoder.decode (p1.query (cfMHCommitQuery 1)) = cfMHCommitQuery 1 ∧
      p1.queryDecoder.decode (p1.query (cfMHBackQuery 1)) = cfMHBackQuery 1 ∧
      p3.queryDecoder.decode (p3.query qAbort3) = qAbort3 ∧
      p3.queryDecoder.decode (p3.query (cfMHCommitQuery 3)) = cfMHCommitQuery 3 ∧
      p3.queryDecoder.decode (p3.query cfMulQuery3) = cfMulQuery3 ∧
      p3.replyDecoder.decode (p3.reply rOpen3) = rOpen3 ∧
      p3.query (cfMHCommitQuery 3) ≠ p3.query cfMulQuery3 ∧
      p3.query qAbort3 ≠ p3.query (cfMHCommitQuery 3) := by
  intro p1 p3 qUnit1 qAbort3 rOpen3
  refine ⟨Decoder.decode_enc _ _, Decoder.decode_enc _ _, Decoder.decode_enc _ _,
    Decoder.decode_enc _ _, Decoder.decode_enc _ _, Decoder.decode_enc _ _,
    Decoder.decode_enc _ _, Decoder.decode_enc _ _, ?_, ?_⟩
  · intro h
    have h' := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (p3.query.injective h)))
    injection h' with hi
    exact Fin.succ_ne_zero _ hi.symm
  · intro h
    have h' := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (p3.query.injective h)))
    cases h'

private theorem cfWord_certificates (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    let C := cfGrowingAndFamily n
    let port := maliciousGMWCircuitFamilyWordRealNetPort n
    let P := maliciousGMWCircuitFamilyWordProtocol n cfWidth cfWidth C
    let F := (fsfeCircuitFamily n cfWidth cfWidth C).toProtocol
    let Sim := maliciousGMWCircuitFamilyWordSim n cfWidth cfWidth C
    P.IsPPT (sfeFamilyPartyPort n)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWRealNetPort n)) ∧
      Sim.IsPPT (sfeFamilyIdealNetPort n) port ∧
      (compSim Sim (dummyAdversary n _ _)).IsPPT (sfeFamilyIdealNetPort n) port ∧
      Computational.ConcreteEmulates (maliciousGMWCircuitFamilyWordRuntimeSource n ctl)
        (maliciousGMWCircuitFamilyRuntimeTarget n ctl) P F (fun _ b => b)
        (fun κ _ => authGMWWordErr n (gmwCircuitFamilyCap n cfWidth cfWidth C) κ) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
        (maliciousGMWCircuitFamilyWordSource n ctl)
        (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) P F ∧
      Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
        (maliciousGMWCircuitFamilyWordExecCutSource n ctl)
        (maliciousGMWCircuitFamilyExecCutTarget n cfWidth cfWidth C ctl) P F ∧
      Negligible (authGMWWordErr n (gmwCircuitFamilyCap n cfWidth cfWidth C)) := by
  intro C port P F Sim
  have hC := computable_cfGrowingAndFamily_code n
  exact ⟨maliciousGMWCircuitFamilyWordProtocol_isPPT n C cfWidth_polyTime hC,
    maliciousGMWCircuitFamilyWordSim_isPPT n C cfWidth_polyTime hC,
    isPPT_compSim_maliciousGMWCircuitFamilyWordSim n C cfWidth_polyTime hC
      (maliciousGMWCircuitFamilyWordSource_eligible_dummy n).2,
    maliciousGMWCircuitFamilyWord_concreteEmulates_of_syncBarrier n C cfWidth_polyTime hC ctl,
    maliciousGMWCircuitFamilyWord_emulatesOn_admissible_of_syncBarrier n C cfWidth_polyTime hC ctl,
    maliciousGMWCircuitFamilyWord_emulatesOn_execCut_admissible_of_syncBarrier n C cfWidth_polyTime
      hC ctl,
    negligible_authGMWWordErr n
      (computableInPolyTime_gmwCircuitFamilyCap_unary n cfWidth_polyTime hC).polynomiallyBounded⟩

/-- Strict-PPT and emulation certificates across `n = 1, 2, 3` over an arbitrary control port. -/
private example {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :=
  And.intro (cfWord_certificates 1 ctl)
    (And.intro (cfWord_certificates 2 ctl) (cfWord_certificates 3 ctl))

/-- Asymmetric zero-output-width (`wIn = κ + 1, wOut = 0`) and zero-width (`wIn = wOut = 0`)
uniform circuit families, plus growing-size and computable `n = 3` certificate checks. -/
private example {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    let z0 : ℕ → ℕ := fun _ => 0
    let C2 : (κ : ℕ) → Circuit Boolean.signature (2 * cfWidth κ) (2 * z0 κ) :=
      fun _ => ⟨.empty, fun u => absurd u.isLt (by simp [z0])⟩
    let C1 : (κ : ℕ) → Circuit Boolean.signature (1 * z0 κ) (1 * z0 κ) :=
      fun _ => ⟨.empty, fun u => absurd u.isLt (by simp [z0])⟩
    (cfGrowingAndFamily 3 2).size = 9 ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl
        (maliciousGMWCircuitFamilyWordExecCutSource 2 ctl)
        (maliciousGMWCircuitFamilyExecCutTarget 2 cfWidth z0 C2 ctl)
        (maliciousGMWCircuitFamilyWordProtocol 2 cfWidth z0 C2)
        (fsfeCircuitFamily 2 cfWidth z0 C2).toProtocol ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 1) ctl
        (maliciousGMWCircuitFamilyWordExecCutSource 1 ctl)
        (maliciousGMWCircuitFamilyExecCutTarget 1 z0 z0 C1 ctl)
        (maliciousGMWCircuitFamilyWordProtocol 1 z0 z0 C1)
        (fsfeCircuitFamily 1 z0 z0 C1).toProtocol ∧
      cfWordProto3.IsPPT (sfeFamilyPartyPort 3)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWRealNetPort 3)) ∧
      cfWordSim3.IsPPT (sfeFamilyIdealNetPort 3) (maliciousGMWCircuitFamilyWordRealNetPort 3) := by
  intro z0 C2 C1
  have hC2 : ComputableInPolyTime (fun κ => (C2 κ).code) encUnary Boolean.encCode :=
    (ComputableInPolyTime.const (([], []) : Cslib.Complexity.CircuitCode)).of_enc_eq fun _ => rfl
  have hC1 : ComputableInPolyTime (fun κ => (C1 κ).code) encUnary Boolean.encCode :=
    (ComputableInPolyTime.const (([], []) : Cslib.Complexity.CircuitCode)).of_enc_eq fun _ => rfl
  obtain ⟨hP3, hS3, _⟩ := cfWord_certificates 3 ctl
  exact ⟨rfl,
    maliciousGMWCircuitFamilyWord_emulatesOn_execCut_admissible_of_syncBarrier 2 C2
      cfWidth_polyTime hC2 ctl,
    maliciousGMWCircuitFamilyWord_emulatesOn_execCut_admissible_of_syncBarrier 1 C1
      (.const 0) hC1 ctl,
    hP3, hS3⟩

/-- `n = 0` and `n = 1` exact zero-error boundaries (including exponential `wOut κ = 2 ^ κ` at
`n = 0`, arbitrary non-uniform circuit family at `n = 1`, and emptiness of a total party `WordPort`
at `n = 0`). -/
private example {AdvQ AdvR : Type} (wIn1 wOut1 : ℕ → ℕ)
    (C1 : (k : ℕ) → Circuit Boolean.signature (1 * wIn1 k) (1 * wOut1 k))
    (A0 : ExecAdversary 0 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWRealQ 0) (Unit ⊕ AuthGMWRealR 0) AdvQ AdvR)
    (Z0 : Environment 0 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (ZD0 : Environment 0 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 0 (SFEInput (List Bool)) (Unit ⊕ AuthGMWRealQ 0))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWRealR 0)))
    (A1 : ExecAdversary 1 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWRealQ 1) (Unit ⊕ AuthGMWRealR 1) AdvQ AdvR)
    (Z1 : Environment 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (Cset0 : Finset (Fin 0)) (Cset1 : Finset (Fin 1)) (κ : ℕ) (z : List Bool) :
    let wIn0 : ℕ → ℕ := fun _ => 0
    let wOut0 : ℕ → ℕ := fun k => 2 ^ k
    let C0 : (k : ℕ) → Circuit Boolean.signature (0 * wIn0 k) (0 * wOut0 k) :=
      fun _ => ⟨.empty, fun u => absurd u.isLt (by simp)⟩
    let P0 := maliciousGMWCircuitFamilyWordProtocol 0 wIn0 wOut0 C0
    let F0 := (fsfeCircuitFamily 0 wIn0 wOut0 C0).toProtocol
    let S0 := maliciousGMWCircuitFamilyWordSim 0 wIn0 wOut0 C0
    let P1 := maliciousGMWCircuitFamilyWordProtocol 1 wIn1 wOut1 C1
    let F1 := (fsfeCircuitFamily 1 wIn1 wOut1 C1).toProtocol
    let S1 := maliciousGMWCircuitFamilyWordSim 1 wIn1 wOut1 C1
    authGMWWordErr 0 (gmwCircuitFamilyCap 0 wIn0 wOut0 C0) κ = 0 ∧
      authGMWWordErr 1 (gmwCircuitFamilyCap 1 wIn1 wOut1 C1) κ = 0 ∧
      advantage P0 F0 (dummyAdversary 0 _ _) S0 Cset0 ZD0 κ z = 0 ∧
      (exec P0 A0 Cset0 Z0 κ z).eval = (exec F0 (compSim S0 A0) Cset0 Z0 κ z).eval ∧
      (exec P1 A1 Cset1 Z1 κ z).eval = (exec F1 (compSim S1 A1) Cset1 Z1 κ z).eval ∧
      Negligible (authGMWWordErr 0 (gmwCircuitFamilyCap 0 wIn0 wOut0 C0)) ∧
      IsEmpty (WordPort (Fin 0 × SFEInput (List Bool)) (Option (SFEOutput (List Bool)))) := by
  intro wIn0 wOut0 C0 P0 F0 S0 P1 F1 S1
  have h0D := advantage_maliciousGMWCircuitFamilyWord_dummy_le 0 wIn0 wOut0 C0 Cset0 ZD0 κ z
  have h0A := advantage_maliciousGMWCircuitFamilyWord_compSim_le 0 wIn0 wOut0 C0 A0 Cset0 Z0 κ z
  have h1A := advantage_maliciousGMWCircuitFamilyWord_compSim_le 1 wIn1 wOut1 C1 A1 Cset1 Z1 κ z
  have hc1 : Cset1.card * (1 - Cset1.card) = 0 := by
    rcases Cset1.card with _ | _ <;> simp
  simp only [Nat.zero_sub, Nat.cast_zero, mul_zero, zero_mul] at h0D h0A
  simp only [hc1, Nat.cast_zero, mul_zero, zero_mul] at h1A
  exact ⟨by simp [authGMWWordErr], by simp [authGMWWordErr],
    le_antisymm h0D zero_le,
    Game.advantage_eq_zero_iff.mp (le_antisymm h0A zero_le),
    Game.advantage_eq_zero_iff.mp (le_antisymm h1A zero_le),
    negligible_authGMWWordErr 0 ((PolynomiallyBounded.const 2).mono_of_le fun _ => by
      simp [gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, C0]),
    ⟨fun p => (p.queryDecoder.decode []).1.elim0⟩⟩

/-- Pointwise bounds across all eight corruption sets at `n = 3`: exact `PMF` equality at `∅` and
`Finset.univ` for an arbitrary non-uniform circuit family; sharp `Cset`-dependent bound strictly
tighter than `authGMWWordErr` on all six partial corruption sets (including dishonest majority);
and non-negligibility of `authGMWWordErr` on an exponential-input-width family `wIn κ = 2 ^ κ`. -/
private example {AdvQ AdvR : Type} (wIn wOut : ℕ → ℕ)
    (C : (k : ℕ) → Circuit Boolean.signature (3 * wIn k) (3 * wOut k))
    (A : ExecAdversary 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWRealQ 3) (Unit ⊕ AuthGMWRealR 3) AdvQ AdvR)
    (Z : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    let P := maliciousGMWCircuitFamilyWordProtocol 3 wIn wOut C
    let F := (fsfeCircuitFamily 3 wIn wOut C).toProtocol
    let S := maliciousGMWCircuitFamilyWordSim 3 wIn wOut C
    let cap3 := gmwCircuitFamilyCap 3 cfWidth cfWidth (cfGrowingAndFamily 3)
    let Cexp : (k : ℕ) → Circuit Boolean.signature (3 * 2 ^ k) (3 * 0) :=
      fun _ => ⟨.empty, fun u => absurd u.isLt (by simp)⟩
    (exec P A ∅ Z κ z).eval = (exec F (compSim S A) ∅ Z κ z).eval ∧
      (exec P A Finset.univ Z κ z).eval = (exec F (compSim S A) Finset.univ Z κ z).eval ∧
      (∀ Cset ∈ ([{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}] : List (Finset (Fin 3))),
        advantage cfWordProto3
            (fsfeCircuitFamily 3 cfWidth cfWidth (cfGrowingAndFamily 3)).toProtocol
            A (compSim cfWordSim3 A) Cset Z κ z ≤
          (cap3 κ : ℝ≥0) * ((2 * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) ∧
        (cap3 κ : ℝ≥0) * ((2 * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) <
          authGMWWordErr 3 cap3 κ) ∧
      ¬ Negligible
        (authGMWWordErr 3 (gmwCircuitFamilyCap 3 (fun k => 2 ^ k) (fun _ => 0) Cexp)) := by
  intro P F S cap3 Cexp
  have he := advantage_maliciousGMWCircuitFamilyWord_compSim_le 3 wIn wOut C A ∅ Z κ z
  have hu := advantage_maliciousGMWCircuitFamilyWord_compSim_le 3 wIn wOut C A Finset.univ Z κ z
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul] at he
  simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, Nat.cast_zero, mul_zero,
    zero_mul] at hu
  refine ⟨Game.advantage_eq_zero_iff.mp (le_antisymm he zero_le),
    Game.advantage_eq_zero_iff.mp (le_antisymm hu zero_le), fun Cset hCset => ?_,
    fun hneg => ?_⟩
  · have hprod : Cset.card * (3 - Cset.card) = 2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hCset
      rcases hCset with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine ⟨?_, ?_⟩
    · have hadv := advantage_maliciousGMWCircuitFamilyWord_compSim_le
        3 cfWidth cfWidth (cfGrowingAndFamily 3) A Cset Z κ z
      rw [hprod] at hadv
      exact hadv
    · have hcapPos : (0 : ℝ≥0) < (cap3 κ : ℝ≥0) := by
        dsimp only [cap3]
        rw [gmwCircuitFamilyCap_cfGrowingAnd]
        positivity
      have hpowPos : (0 : ℝ≥0) < (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by positivity
      have hmid : ((2 * (κ + 5) : ℕ) : ℝ≥0) < ((3 * (3 - 1) * (κ + 5) : ℕ) : ℝ≥0) := by
        exact_mod_cast (show 2 * (κ + 5) < 3 * (3 - 1) * (κ + 5) by omega)
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hmid hcapPos) hpowPos
  · refine not_negligible_const one_ne_zero (negligible_of_le hneg fun k => ?_)
    have hcap : 2 ^ (k + 1) ≤ gmwCircuitFamilyCap 3 (fun j => 2 ^ j) (fun _ => 0) Cexp k := by
      simp only [gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, Cexp, pow_succ]
      omega
    have h1 : (2 : ℝ≥0) ^ (k + 1) ≤
        (gmwCircuitFamilyCap 3 (fun j => 2 ^ j) (fun _ => 0) Cexp k : ℝ≥0) := by
      exact_mod_cast hcap
    have h2 : (1 : ℝ≥0) ≤ ((3 * (3 - 1) * (k + 5) : ℕ) : ℝ≥0) := by
      exact_mod_cast (show 1 ≤ 3 * (3 - 1) * (k + 5) by omega)
    calc (1 : ℝ≥0) = (2 : ℝ≥0) ^ (k + 1) * 1 * (2 : ℝ≥0)⁻¹ ^ (k + 1) := by
            rw [mul_one, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul' h1 h2) zero_le

private theorem computable_sfeFamilyParty_input {n : ℕ} [NeZero n] {α : Type}
    {enc : α ↪ List Bool} {val : α → List Bool}
    (hval : ComputableInPolyTime val enc encBits) (i : Fin n) :
    ComputableInPolyTime (fun a => (i, SFEInput.input (val a))) enc
      (sfeFamilyPartyPort n).query :=
  (ComputableInPolyTime.const i).prod
    (((ComputableInPolyTime.optionSome encBits).comp hval).of_enc_eq fun _ => rfl)

private theorem computable_cfWordReal_input (n : ℕ) [NeZero n] (i : Fin n) :
    ComputableInPolyTime (fun κ : ℕ =>
      (maliciousGMWCircuitFamilyWordRealNetPort n).query
        (.inl (i, .input (List.replicate (κ + 1) true)))) encUnary encBits :=
  ((ComputableInPolyTime.sumInl (sfeFamilyPartyPort n).query
    (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMWRealNetPort n)).query).comp
    (computable_sfeFamilyParty_input cfWidth_polyTime.encoding_comp i)).encoding_comp

/-- Interactive six-query environment scaling in both `κ` and `z.length`: submits a valid
`(κ + 1)`-bit input carrying `z.headD false` on party `i`, submits `z` itself on party `i`, sends a
`κ`-dependent control query `q κ` plus two fixed control queries `q₁, q₂`, and polls party `i`. -/
private def cfWordPollEnv (n : ℕ) (i : Fin n) {Q R : Type}
    (q : ℕ → Q) (q₁ q₂ : Q) :
    Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R := fun κ z => do
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ Q R)
    (.inl (i, .input (z.headD false :: List.replicate κ true)))
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ Q R) (.inl (i, .input z))
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ Q R) (.inr (q κ))
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ Q R) (.inr q₁)
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ Q R) (.inr q₂)
  let o ← ProbOracleComp.query (spec := execSpec n _ _ Q R) (.inl (i, .query))
  pure (o.isSome || z.headD false)

private theorem cfWordPollEnv_isPPT (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type}
    (ctl : WordPort Q R) {q : ℕ → Q}
    (hq : ComputableInPolyTime (fun κ => ctl.query (q κ)) encUnary encBits) (q₁ q₂ : Q) :
    (cfWordPollEnv n i q q₁ q₂).IsPPT (sfeFamilyPartyPort n) ctl := by
  let iE := WordInterface.exec (sfeFamilyPartyPort n) ctl
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hκ : ComputableInPolyTime EnvParam.secParam encEnvParam encUnary := by fun_prop
  have hz : ComputableInPolyTime EnvParam.aux encEnvParam encBits := by fun_prop
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_sfeFamilyParty_input (hb.encoding_comp.bitsAppend hκ.encoding_comp) i).encoding_comp
    hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_sfeFamilyParty_input hz i).encoding_comp hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ()) (hq.comp hκ) hlim
  have hq₄ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (ctl.query q₁)) hlim
  have hq₅ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (ctl.query q₂)) hlim
  have hq₆ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfeFamilyPartyPort n).query (i, .query))) hlim
  have _ := (sfeFamilyPartyPort n).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((sfeFamilyPartyPort n).replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  exact (hq₁.seq (hq₂.seq (hq₃.seq (hq₄.seq (hq₅.seq (hq₆.bind_with
    (second := fun e u => pure (((sfeFamilyPartyPort n).replyDecoder.decode u).isSome ||
      e.aux.headD false)) hfin.isOraclePPTOn)))))).congr fun e _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [cfWordPollEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

private theorem cfWordPollEnv_hasPolyCost (n : ℕ) [NeZero n] (i : Fin n) {Q R : Type}
    (ctl : WordPort Q R) {q : ℕ → Q}
    (hq : ComputableInPolyTime (fun κ => ctl.query (q κ)) encUnary encBits) (q₁ q₂ : Q) :
    HasPolyRequestCost (sfeFamilyPartyPort n) ctl (cfWordPollEnv n i q q₁ q₂) := by
  have hb : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.headD false)
      (encProd encUnary encBits) encBool := by realize_ppt
  have hk : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 true)
      (encProd encUnary encBits) encBits :=
    (ComputableInPolyTime.fst encUnary encBits).encoding_comp
  have hw : ComputableInPolyTime
      (fun p : ℕ × List Bool => p.2.headD false :: List.replicate p.1 true)
      (encProd encUnary encBits) encBits :=
    (hb.encoding_comp.bitsAppend hk).of_enc_eq fun _ => rfl
  have _ := (computable_sfeFamilyParty_input hw i).encoding_comp
  have _ := (computable_sfeFamilyParty_input
    (ComputableInPolyTime.snd encUnary encBits) i).encoding_comp
  have _ : ComputableInPolyTime (fun p : ℕ × List Bool => ctl.query (q p.1))
      (encProd encUnary encBits) encBits := hq.comp (.fst encUnary encBits)
  exact ⟨fun p =>
      ((sfeFamilyPartyPort n).query (i, .input (p.2.headD false ::
        List.replicate p.1 true))).length + 1 +
      ((((sfeFamilyPartyPort n).query (i, .input p.2)).length + 1) +
      (((ctl.query (q p.1)).length + 1) +
      (((ctl.query q₁).length + 1) +
      (((ctl.query q₂).length + 1) +
      ((((sfeFamilyPartyPort n).query (i, .query)).length + 1) + 0))))),
    by realize_ppt, fun _ _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ =>
              (OracleComp.IsCostBounded.query _).bind fun _ =>
                (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

private abbrev cfWordRealPollEnv3 :
    Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ AuthGMWRealQ 3))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWRealR 3)) :=
  cfWordPollEnv 3 2 (fun κ => .inl (0, .input (List.replicate (κ + 1) true)))
    (cfMHCommitQuery 3) cfMulQuery3

private theorem computable_bitsPort_replicate :
    ComputableInPolyTime (fun κ : ℕ => bitsPort.query (List.replicate κ true))
      encUnary encBits :=
  (show ComputableInPolyTime (fun κ : ℕ => κ) encUnary encUnary by fun_prop).encoding_comp

/-- `cfWordRealPollEnv3` genuinely scales in both `κ` and `z`: neither
`κ ↦ cfWordRealPollEnv3 κ []` nor `z ↦ cfWordRealPollEnv3 0 z` has any constant
`WordInterface.requestCost` bound. -/
private example :
    let cost := (WordInterface.exec (sfeFamilyPartyPort 3)
      (maliciousGMWCircuitFamilyWordRealNetPort 3)).requestCost
    (¬ ∃ K, ∀ κ, OracleComp.IsCostBounded cost (cfWordRealPollEnv3 κ []) K) ∧
      (¬ ∃ K, ∀ z, OracleComp.IsCostBounded cost (cfWordRealPollEnv3 0 z) K) := by
  intro cost
  have hlen (v : List Bool) :
      v.length ≤ ((sfeFamilyPartyPort 3).query ((2 : Fin 3), .input v)).length := by
    change v.length ≤ (encProd (encFinEnum (Fin 3)) sfeFamilyInputPort.query (2, .input v)).length
    rw [length_encProd]
    change v.length ≤ _ + (true :: v).length
    simp only [List.length_cons]
    omega
  refine ⟨fun ⟨K, hK⟩ => ?_, fun ⟨K, hK⟩ => ?_⟩
  · have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp (hK K)).1
    have hv := hlen (([] : List Bool).headD false :: List.replicate K true)
    dsimp only [cost, WordInterface.exec, WordInterface.sum, WordInterface.net,
      WordInterface.requestCost, Sum.elim_inr, Sum.elim_inl] at h1
    simp only [List.length_cons, List.length_replicate] at hv
    omega
  · have h2 := (OracleComp.IsCostBounded.liftBind_iff.mp
      ((OracleComp.IsCostBounded.liftBind_iff.mp (hK (List.replicate K true))).2 none)).1
    have hv := hlen (List.replicate K true)
    dsimp only [cost, WordInterface.exec, WordInterface.sum, WordInterface.net,
      WordInterface.requestCost, Sum.elim_inr, Sum.elim_inl] at h2
    simp only [List.length_replicate] at hv
    omega

/-- Positive `RuntimeBudget`, uncapped asymptotic, and `Profile.execCut` instantiation on the
`(κ, z)`-scaling `cfWordRealPollEnv3` (querying both session-`0` `fMultiHComWord` and session-`1`
`fHComMulWord`) and `cfUnaryDraw` at `n = 3` for every `Cset : Finset (Fin 3)`, with `0 < err < 1`
at `κ = 20`, arbitrary pure environment for real-side `ExecCap`, both closed `IsPPT` output laws,
and zero-state `RuntimeBudget` rejection (for both `env` and `sampler`). -/
private example (Cset : Finset (Fin 3)) (f : ℕ → List Bool → Bool) :
    let C := cfGrowingAndFamily 3
    let port := maliciousGMWCircuitFamilyWordRealNetPort 3
    let P := maliciousGMWCircuitFamilyWordProtocol 3 cfWidth cfWidth C
    let F := (fsfeCircuitFamily 3 cfWidth cfWidth C).toProtocol
    let Sim := maliciousGMWCircuitFamilyWordSim 3 cfWidth cfWidth C
    let D := dummyAdversary 3
      (RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ AuthGMWRealQ 3))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWRealR 3))
    let Z := cfWordRealPollEnv3
    let err := authGMWWordErr 3 (gmwCircuitFamilyCap 3 cfWidth cfWidth C)
    let advD (κ : ℕ) := Game.advantage
      (Computational.sampled (exec P D Cset Z) cfUnaryDraw κ)
      (Computational.sampled (exec F Sim Cset Z) cfUnaryDraw κ)
    let advC (κ : ℕ) := Game.advantage
      (Computational.sampled (exec P D Cset Z) cfUnaryDraw κ)
      (Computational.sampled (exec F (compSim Sim D) Cset Z) cfUnaryDraw κ)
    let badEnv : Computational.RuntimeBudget := ⟨⟨1, 0, 1⟩, ⟨1, 1, 1⟩, 0, 0⟩
    let badSmp : Computational.RuntimeBudget := ⟨⟨1, 1, 1⟩, ⟨1, 0, 1⟩, 0, 0⟩
    (∃ b, Computational.RuntimeBudget.IsPolynomial b ∧
      ∀ κ, (maliciousGMWCircuitFamilyRuntimeTarget 3 port).tester κ (b κ) Sim Cset Z
          cfUnaryDraw ∧ advD κ ≤ err κ ∧ advC κ ≤ err κ) ∧
      0 < err 20 ∧ advD 20 < 1 ∧ Negligible advD ∧ Negligible advC ∧
      (maliciousGMWCircuitFamilyExecCutTarget 3 cfWidth cfWidth C port).Tests
        (sfeFamilyPartyPort 3) port Sim Cset Z ∧
      (maliciousGMWCircuitFamilyExecCutTarget 3 cfWidth cfWidth C port).Tests
        (sfeFamilyPartyPort 3) port (compSim Sim D) Cset Z ∧
      Computational.ExecCap (sfeFamilyPartyPort 3)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWRealNetPort 3))
        port P D Cset (fun κ z => pure (f κ z)) ∧
      IsPPT encBool (fun κ z => exec F (compSim Sim D) Cset Z κ z) ∧
      IsPPT encBool (fun κ z => exec P D Cset Z κ z) ∧
      ¬ (maliciousGMWCircuitFamilyWordRuntimeSource 3 port).tester 0 badEnv D Cset Z cfUnaryDraw ∧
      ¬ (maliciousGMWCircuitFamilyWordRuntimeSource 3 port).tester 0 badSmp D Cset Z
        cfUnaryDraw := by
  intro C port P F Sim D Z err advD advC badEnv badSmp
  have hC := computable_cfGrowingAndFamily_code 3
  have hD := maliciousGMWCircuitFamilyWordSource_eligible_dummy 3
  have hq := computable_cfWordReal_input 3 0
  have hZppt : Z.IsPPT (sfeFamilyPartyPort 3) port := cfWordPollEnv_isPPT 3 2 port hq _ _
  have hZcost : HasPolyRequestCost (sfeFamilyPartyPort 3) port Z :=
    cfWordPollEnv_hasPolyCost 3 2 port hq _ _
  obtain ⟨b, hbPoly, hbFloor, hbRun⟩ :=
    Computational.exists_polyRuntimeSchedule hZppt cfUnaryDraw_isPPTOn (fun _ => 0) (.const 0)
  have wcD := maliciousGMWCircuitFamilyWord_dummy_concreteWitness_of_syncBarrier 3 C
    cfWidth_polyTime hC
  have wcA := maliciousGMWCircuitFamilyWord_concreteWitness_of_syncBarrier 3 C
    cfWidth_polyTime hC port hD
  have wD := maliciousGMWCircuitFamilyWord_dummy_witness_of_syncBarrier 3 C cfWidth_polyTime hC
  have wA := maliciousGMWCircuitFamilyWord_witness_of_syncBarrier 3 C cfWidth_polyTime hC port hD
  have weD := maliciousGMWCircuitFamilyWord_execCut_dummy_witness_of_syncBarrier 3 C
    cfWidth_polyTime hC
  have weA := maliciousGMWCircuitFamilyWord_execCut_admissible_witness_of_syncBarrier 3 C
    cfWidth_polyTime hC port hD
  have htest (κ : ℕ) : (maliciousGMWCircuitFamilyWordRuntimeSource 3 port).tester κ (b κ) D Cset Z
      cfUnaryDraw := ⟨trivial, hbFloor κ, hbRun κ⟩
  have hcostF : HasPolyRequestCost (sfeFamilyPartyPort 3) port (fun κ z => pure (f κ z)) :=
    ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩
  obtain ⟨_, hpos3, hlt3⟩ := cfWordErr_growingAnd_20
  dsimp only [advD, advC, err, P, F, Sim, D]
  have h20 := wcD.bound 20 (b 20) Cset Z cfUnaryDraw (htest 20)
  exact ⟨⟨b, hbPoly, fun κ =>
      ⟨wcD.carry κ (b κ) Cset Z cfUnaryDraw (htest κ),
        wcD.bound κ (b κ) Cset Z cfUnaryDraw (htest κ),
        wcA.bound κ (b κ) Cset Z cfUnaryDraw (htest κ)⟩⟩,
    hpos3, h20.trans_lt hlt3,
    wD.close Cset Z ⟨hZppt, trivial⟩ cfUnaryDraw cfUnaryDraw_isPPTOn,
    wA.close Cset Z ⟨hZppt, trivial⟩ cfUnaryDraw cfUnaryDraw_isPPTOn,
    weD.carry Cset Z ⟨hZppt, hZcost⟩,
    weA.carry Cset Z ⟨hZppt, hZcost⟩,
    execCap_maliciousGMWCircuitFamilyWordProtocol_of_cost 3 C cfWidth_polyTime hC hD.1
      hD.2.requestCostBounded Cset hcostF,
    isPPT_ideal_exec_maliciousGMWCircuitFamilyWord_of_cost 3 C cfWidth_polyTime hC hD.1
      hD.2.requestCostBounded Cset hZppt hZcost,
    isPPT_real_exec_maliciousGMWCircuitFamilyWord_of_cost 3 C cfWidth_polyTime hC hD.1
      hD.2.requestCostBounded Cset hZppt hZcost,
    fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun,
    fun ⟨_, _, _, hsmp, _⟩ => Computational.not_withinSamplerControlTime_zero_states hsmp⟩

/-- Positive `n = 1` (`pairCount 1 = 0`) interactive instantiation across every
`Cset : Finset (Fin 1)`: exact zero sampled advantage and `Profile.execCut` acceptance. -/
private example (Cset : Finset (Fin 1)) :
    let C := cfGrowingAndFamily 1
    let port := maliciousGMWCircuitFamilyWordRealNetPort 1
    let P := maliciousGMWCircuitFamilyWordProtocol 1 cfWidth cfWidth C
    let F := (fsfeCircuitFamily 1 cfWidth cfWidth C).toProtocol
    let Sim := maliciousGMWCircuitFamilyWordSim 1 cfWidth cfWidth C
    let Z := cfWordPollEnv 1 0 (fun κ => .inl (0, .input (List.replicate (κ + 1) true)))
      (cfMHCommitQuery 1) (cfMHBackQuery 1)
    (maliciousGMWCircuitFamilyExecCutTarget 1 cfWidth cfWidth C port).Tests
        (sfeFamilyPartyPort 1) port Sim Cset Z ∧
      ∀ κ, Game.advantage
        (Computational.sampled (exec P (dummyAdversary 1 _ _) Cset Z) cfUnaryDraw κ)
        (Computational.sampled (exec F Sim Cset Z) cfUnaryDraw κ) = 0 := by
  intro C port P F Sim Z
  have hC := computable_cfGrowingAndFamily_code 1
  have hq := computable_cfWordReal_input 1 0
  have hZppt : Z.IsPPT (sfeFamilyPartyPort 1) port := cfWordPollEnv_isPPT 1 0 port hq _ _
  have hZcost : HasPolyRequestCost (sfeFamilyPartyPort 1) port Z :=
    cfWordPollEnv_hasPolyCost 1 0 port hq _ _
  obtain ⟨b, _, hbFloor, hbRun⟩ :=
    Computational.exists_polyRuntimeSchedule hZppt cfUnaryDraw_isPPTOn (fun _ => 0) (.const 0)
  have wcD := maliciousGMWCircuitFamilyWord_dummy_concreteWitness_of_syncBarrier 1 C
    cfWidth_polyTime hC
  refine ⟨(maliciousGMWCircuitFamilyWord_execCut_dummy_witness_of_syncBarrier 1 C
      cfWidth_polyTime hC).carry Cset Z ⟨hZppt, hZcost⟩, fun κ => ?_⟩
  exact le_antisymm ((wcD.bound κ (b κ) Cset Z cfUnaryDraw ⟨trivial, hbFloor κ, hbRun κ⟩).trans_eq
    (by simp [authGMWWordErr])) zero_le

/-- Stateful adversary storing the encoded reply of a fixed party-`0` `.query` call in its state:
strict PPT and `AdversaryRequestCostBounded`, yet not `SteadyAdversaryAdmissible`. -/
private noncomputable def cfStoreReplyAdv (n : ℕ) [NeZero n] :
    ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) (List Bool) (List Bool) := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => do
      let r ← ProbOracleComp.query
        (spec := netSpec (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWRealQ n))
          (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWRealR n)))
        (.inl ((0 : Fin n), .query))
      return (s, (maliciousGMWCircuitFamilyWordRealNetPort n).reply r) }

private theorem cfStoreReplyAdv_isPPT (n : ℕ) [NeZero n] :
    (cfStoreReplyAdv n).IsPPT (maliciousGMWCircuitFamilyWordRealNetPort n) bitsPort := by
  let net := maliciousGMWCircuitFamilyWordRealNetPort n
  let iN := WordInterface.net net
  let iE := WordInterface.net bitsPort
  let EArg := encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits
  let q0 : RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWRealQ n) := .inl ((0 : Fin n), .query)
  obtain ⟨bound, hbound_poly, hbound_le⟩ := iN.exists_polyBounded_reply_take (n := n)
  obtain ⟨c, d, hcd⟩ := hbound_poly.exists_le
  have hq : IsOraclePPTOn (Operation := iN.Channel) EArg encBits fun x =>
      iN.reply q0 <$> ProbOracleComp.lowerWith iN x.1.replyBound
        (ProbOracleComp.query (spec := netSpec _ _) q0) :=
    iN.isOraclePPTOn_lowerWith_query (.const (iN.channel q0)) (.const (iN.request q0)) (by
      unfold EArg encHandlerCall
      fun_prop)
  have hmap : IsOraclePPTOn EArg (encProd encBits encBits) fun x =>
      (fun w => (x.2.2, w)) <$>
        (iN.reply q0 <$> ProbOracleComp.lowerWith iN x.1.replyBound
          (ProbOracleComp.query (spec := netSpec _ _) q0)) :=
    hq.map_with (f := fun x w => (x.2.2, w)) (by realize_ppt)
  have hfst := (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length
  have hgrow : PolyBounded (fun x => (encProd (encPPTParam n) encBits x).length)
      (fun x => bound x.1) :=
    ((PolyBounded.const c).mul ((hfst.add (.const 1)).pow d)).mono fun x => hcd x.1
  refine ⟨{ codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
            init := (ComputableInPolyTime.const (encIn := encPPTParam n)
              ([] : List Bool)).isPPTOn.congr fun _ => by
                dsimp only [cfStoreReplyAdv]
                simp only [map_pure]
                rfl
            handle := hmap.of_eq fun x => by
              dsimp only [wordHandle, cfStoreReplyAdv, StateT.run, iN, net]
              rw [ProbOracleComp.lowerWith_bind]
              simp only [Functor.map_map, ProbOracleComp.lowerWith_pure]
              rfl
            normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
            growth := fun p _ => bound p
            growth_poly := hgrow
            preserve := fun p _ _ y hy => ?_ }⟩
  rw [wordHandle] at hy
  dsimp only [cfStoreReplyAdv, StateT.run] at hy
  rw [ProbOracleComp.lowerWith_bind] at hy
  simp only [ProbOracleComp.lowerWith_pure] at hy
  obtain ⟨z, hz, hyz⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  obtain ⟨r, hr, hzr⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
  rw [OracleComp.eq_of_mem_supportWith_pure hzr] at hyz
  subst hyz
  obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound q0 hr
  have hb := hbound_le p q0 u
  rw [List.take_of_length_le hu] at hb
  exact hb.trans (Nat.le_add_left _ _)

private theorem cfStoreReplyAdv_cost (n : ℕ) [NeZero n] :
    AdversaryRequestCostBounded (maliciousGMWCircuitFamilyWordRealNetPort n) bitsPort
      (cfStoreReplyAdv n) :=
  ⟨fun _ _ => ((maliciousGMWCircuitFamilyWordRealNetPort n).query
      (.inl ((0 : Fin n), .query))).length + 1,
    .const _, fun _ _ _ => by
      dsimp only [cfStoreReplyAdv, StateT.run, ProbOracleComp.query, OracleComp.query]
      exact ((OracleComp.IsCostBounded.query
        (cost := (WordInterface.net (maliciousGMWCircuitFamilyWordRealNetPort n)).requestCost)
        (Sum.inr (Sum.inl ((0 : Fin n), SFEInput.query)))).bind
        fun _ => .pure _ 0).mono (by simp [WordInterface.net, WordInterface.requestCost])⟩

private theorem not_steady_cfStoreReplyAdv (n : ℕ) [NeZero n] :
    ¬ SteadyAdversaryAdmissible (maliciousGMWCircuitFamilyWordRealNetPort n) bitsPort
      (cfStoreReplyAdv n) := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let net := maliciousGMWCircuitFamilyWordRealNetPort n
  let s0 : (cfStoreReplyAdv n 0 ∅).State := ([] : List Bool)
  let M := ((cert.codec 0 ∅).enc s0).length + cert.growth ⟨0, 0, ∅⟩ []
  let replyOf : (Fin (2 * M + 2) → Bool) → List Bool := fun f =>
    net.reply (.inl (some (.output (List.ofFn f))))
  let cap := (Finset.univ : Finset (Fin (2 * M + 2) → Bool)).sup fun f => (replyOf f).length
  let req0 : (WordInterface.net bitsPort).Channel × List Bool := ((), [])
  have hlen (f : Fin (2 * M + 2) → Bool) : ((cert.codec 0 ∅).enc (replyOf f)).length ≤ M := by
    have hmem : (encBits [], (cert.codec 0 ∅).enc (replyOf f)) ∈ OracleComp.support
        (wordHandle (cfStoreReplyAdv n) (WordInterface.net net) (WordInterface.net bitsPort)
          cert.codec ⟨0, cap, ∅⟩ req0 ((cert.codec 0 ∅).enc s0)) := by
      rw [wordHandle, WordCodec.decode_enc]
      dsimp only [cfStoreReplyAdv, StateT.run, s0]
      rw [ProbOracleComp.lowerWith_bind]
      refine OracleComp.mem_supportWith_map_iff.mpr ⟨([], replyOf f), ?_, rfl⟩
      refine OracleComp.mem_supportWith_bind_iff.mpr ⟨.inl (some (.output (List.ofFn f))), ?_, ?_⟩
      · exact (WordInterface.net net).mem_support_lowerWith_query
          (.inl ((0 : Fin n), .query)) (.inl (some (.output (List.ofFn f)))) cap
          (Finset.le_sup (f := fun g => (replyOf g).length) (Finset.mem_univ f))
      · rw [ProbOracleComp.lowerWith_pure]
        exact Set.mem_singleton _
    exact (cert.preserve ⟨0, cap, ∅⟩ req0 s0 _ hmem).trans
      (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ cap []) _)
  let φ (f : Fin (2 * M + 2) → Bool) := bitWordBox M ((cert.codec 0 ∅).enc (replyOf f)) (hlen f)
  have hφ : Function.Injective φ := fun f₁ f₂ h => by
    have hrep := (cert.codec 0 ∅).enc.injective (bitWordBox_injective M _ _ _ _ h)
    have hr := net.reply.injective hrep
    exact List.ofFn_injective (SFEOutput.output.inj (Option.some.inj (Sum.inl.inj hr)))
  exact not_lt_of_ge (Fintype.card_le_of_injective φ hφ) (card_bits_box_lt M)

/-- Negative half of the non-steady adversary witness at `n = 1` and `n = 3`: `cfStoreReplyAdv`
fails `SteadyAdversaryAdmissible` and is rejected by both source profiles. -/
private example :
    (¬ SteadyAdversaryAdmissible (maliciousGMWCircuitFamilyWordRealNetPort 1) bitsPort
        (cfStoreReplyAdv 1) ∧
      ¬ (maliciousGMWCircuitFamilyWordSource 1 bitsPort).Eligible bitsPort (cfStoreReplyAdv 1) ∧
      ¬ (maliciousGMWCircuitFamilyWordExecCutSource 1 bitsPort).Eligible bitsPort
        (cfStoreReplyAdv 1)) ∧
    (¬ SteadyAdversaryAdmissible (maliciousGMWCircuitFamilyWordRealNetPort 3) bitsPort
        (cfStoreReplyAdv 3) ∧
      ¬ (maliciousGMWCircuitFamilyWordSource 3 bitsPort).Eligible bitsPort (cfStoreReplyAdv 3) ∧
      ¬ (maliciousGMWCircuitFamilyWordExecCutSource 3 bitsPort).Eligible bitsPort
        (cfStoreReplyAdv 3)) :=
  let h1 := not_steady_cfStoreReplyAdv 1
  let h3 := not_steady_cfStoreReplyAdv 3
  ⟨⟨h1, fun h => h1 h.2, fun h => h1 h.2⟩, ⟨h3, fun h => h3 h.2, fun h => h3 h.2⟩⟩

/-- Positive half of the non-steady adversary witness: `cfStoreReplyAdv` is accepted by real-side
`ExecCap` and both steadiness-free closed `IsPPT` output laws (instantiated at `n = 1` and
`n = 3`). -/
private theorem cfStoreReply_accepted (n : ℕ) [NeZero n] (i : Fin n) (Cset : Finset (Fin n)) :
    let C := cfGrowingAndFamily n
    let P := maliciousGMWCircuitFamilyWordProtocol n cfWidth cfWidth C
    let F := (fsfeCircuitFamily n cfWidth cfWidth C).toProtocol
    let Sim := maliciousGMWCircuitFamilyWordSim n cfWidth cfWidth C
    let A := cfStoreReplyAdv n
    let Z := cfWordPollEnv n i (R := List Bool) (fun κ => List.replicate κ true) [true] [false]
    Computational.ExecCap (sfeFamilyPartyPort n)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWRealNetPort n))
        bitsPort P A Cset Z ∧
      IsPPT encBool (fun κ z => exec F (compSim Sim A) Cset Z κ z) ∧
      IsPPT encBool (fun κ z => exec P A Cset Z κ z) := by
  intro C P F Sim A Z
  have hC := computable_cfGrowingAndFamily_code n
  have hZppt : Z.IsPPT (sfeFamilyPartyPort n) bitsPort :=
    cfWordPollEnv_isPPT n i bitsPort computable_bitsPort_replicate _ _
  have hZcost : HasPolyRequestCost (sfeFamilyPartyPort n) bitsPort Z :=
    cfWordPollEnv_hasPolyCost n i bitsPort computable_bitsPort_replicate _ _
  have hAppt := cfStoreReplyAdv_isPPT n
  have hAcost := cfStoreReplyAdv_cost n
  exact ⟨execCap_maliciousGMWCircuitFamilyWordProtocol_of_cost n C cfWidth_polyTime hC hAppt hAcost
      Cset hZcost,
    isPPT_ideal_exec_maliciousGMWCircuitFamilyWord_of_cost n C cfWidth_polyTime hC hAppt hAcost
      Cset hZppt hZcost,
    isPPT_real_exec_maliciousGMWCircuitFamilyWord_of_cost n C cfWidth_polyTime hC hAppt hAcost
      Cset hZppt hZcost⟩

private example (Cset1 : Finset (Fin 1)) := cfStoreReply_accepted 1 0 Cset1

private example (Cset3 : Finset (Fin 3)) := cfStoreReply_accepted 3 2 Cset3

/-- Broken two-party protocol returning `some (.output [])` immediately on every party query. -/
private def cfEagerProtocol :
    Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWRealQ 2) (Unit ⊕ AuthGMWRealR 2) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle
      | .inl _ => fun _ => pure (some (.output []), PUnit.unit)
      | .inr _ => fun _ => pure (.inl (), PUnit.unit) }

/-- One-query environment polling honest party `0` without activating the adversary. -/
private def cfPollOnceEnv :
    Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 2 (SFEInput (List Bool)) (Unit ⊕ AuthGMWRealQ 2))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWRealR 2)) := fun _ _ => do
  let o ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inl ((0 : Fin 2), .query))
  pure o.isSome

private theorem cfPollOnceEnv_isPPT :
    cfPollOnceEnv.IsPPT (sfeFamilyPartyPort 2) (maliciousGMWCircuitFamilyWordRealNetPort 2) := by
  let iE := WordInterface.exec (sfeFamilyPartyPort 2) (maliciousGMWCircuitFamilyWordRealNetPort 2)
  have hq := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfeFamilyPartyPort 2).query ((0 : Fin 2), .query)))
    (show ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary by fun_prop)
  have _ := (sfeFamilyPartyPort 2).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun u : List Bool =>
      ((sfeFamilyPartyPort 2).replyDecoder.decode u).isSome) encBits encBool := by realize_ppt
  refine (hq.map hfin).congr fun _ _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  dsimp only [cfPollOnceEnv, ProbOracleComp.lowerWith, iE]
  rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
  rfl

private theorem eval_exec_fsfe_cfPollOnce
    (S : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor 2) (SFEBackdoorReply 2)
      (RoutedNetQ 2 (SFEInput (List Bool)) (Unit ⊕ AuthGMWRealQ 2))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWRealR 2))) (κ : ℕ) (z : List Bool) :
    (exec (fsfeCircuitFamily 2 cfWidth cfWidth (cfGrowingAndFamily 2)).toProtocol S ∅
      cfPollOnceEnv κ z).eval = PMF.pure false := by
  let F := (fsfeCircuitFamily 2 cfWidth cfWidth (cfGrowingAndFamily 2)).toProtocol
  let mkSt (s : (S κ ∅).State) : (execMachine F S κ ∅).State :=
    (s, ({ secParam := κ } : SFEFamilyState 2))
  change (exec F S ∅ cfPollOnceEnv κ z).eval = PMF.pure false
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  have hinit : (execMachine F S κ ∅).init.eval = (S κ ∅).init.eval.map mkSt := by
    simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter, F,
      IdealFunctionality.toProtocol, fsfeCircuitFamily, mkSt]
  rw [hinit, PMF.bind_map]
  refine (congrArg (PMF.bind _) (funext fun s => ?_)).trans (PMF.bind_const _ _)
  dsimp only [Function.comp_apply, cfPollOnceEnv]
  rw [Machine.runFrom_bind, Machine.runFrom_query,
    execMachine_handle_inl_of_notMem F S κ ∅ (Finset.notMem_empty _)]
  let res : Option (SFEOutput (List Bool)) × (F κ ∅).State :=
    SFEFamilyState.input cfWidth cfWidth (cfGrowingAndFamily 2) (0 : Fin 2) .query { secParam := κ }
  have hq : ((F κ ∅).handle (.inl ((0 : Fin 2), .query))).run (mkSt s).2 = pure res := rfl
  rw [hq, map_pure, pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  exact congrArg PMF.pure (by simp [res, SFEFamilyState.input, SFEState.partyOutput])

/-- Refutation and contrast at `n = 2`, `Cset = ∅`: `maliciousGMWCircuitFamilyWordProtocol` returns
`PMF.pure false` on `cfPollOnceEnv` (matching `fsfeCircuitFamily`), whereas `cfEagerProtocol`
returns `PMF.pure true` and is rejected by `ConcreteEmulates`, uncapped `EmulatesOn`, and
`Profile.execCut` `EmulatesOn`. -/
private example (κ : ℕ) (z : List Bool) :
    let C := cfGrowingAndFamily 2
    let port := maliciousGMWCircuitFamilyWordRealNetPort 2
    let F := (fsfeCircuitFamily 2 cfWidth cfWidth C).toProtocol
    (exec (maliciousGMWCircuitFamilyWordProtocol 2 cfWidth cfWidth C) (dummyAdversary 2 _ _) ∅
        cfPollOnceEnv κ z).eval = PMF.pure false ∧
      ¬ Computational.ConcreteEmulates (maliciousGMWCircuitFamilyWordRuntimeSource 2 port)
        (maliciousGMWCircuitFamilyRuntimeTarget 2 port) cfEagerProtocol F (fun _ b => b)
        (fun k _ => authGMWWordErr 2 (gmwCircuitFamilyCap 2 cfWidth cfWidth C) k) ∧
      ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) port
        (maliciousGMWCircuitFamilyWordSource 2 port) (maliciousGMWCircuitFamilyTarget 2 _ _)
        cfEagerProtocol F ∧
      ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) port
        (maliciousGMWCircuitFamilyWordExecCutSource 2 port)
        (maliciousGMWCircuitFamilyExecCutTarget 2 cfWidth cfWidth C port) cfEagerProtocol F := by
  intro C port F
  have hD := maliciousGMWCircuitFamilyWordSource_eligible_dummy 2
  have hcost : HasPolyRequestCost (sfeFamilyPartyPort 2) port cfPollOnceEnv :=
    ⟨fun _ => ((sfeFamilyPartyPort 2).query ((0 : Fin 2), .query)).length + 1 + 0, .const _,
      fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩
  have heager (k : ℕ) (u : List Bool) :
      (exec cfEagerProtocol (dummyAdversary 2 _ _) ∅ cfPollOnceEnv k u).eval = PMF.pure true := by
    rw [exec_dummyAdversary]
    simp [Machine.run, cfPollOnceEnv, corruptRouter, routeNet, cfEagerProtocol, StateT.run,
      Machine.runFrom_query, Machine.link]
  have hadv1 (S) (k : ℕ) : Game.advantage
      (Computational.sampled (exec cfEagerProtocol (dummyAdversary 2 _ _) ∅ cfPollOnceEnv)
        cfUnaryDraw k)
      (Computational.sampled (exec F S ∅ cfPollOnceEnv) cfUnaryDraw k) = 1 := by
    simp [-exec_dummyAdversary, Computational.sampled, cfUnaryDraw, heager,
      eval_exec_fsfe_cfPollOnce, F, C, Game.advantage_pure_false, Game.succProbability]
  have hok : advantage (maliciousGMWCircuitFamilyWordProtocol 2 cfWidth cfWidth C) F
      (dummyAdversary 2 _ _) (maliciousGMWCircuitFamilyWordSim 2 cfWidth cfWidth C) ∅
      cfPollOnceEnv κ z = 0 := by
    have h := advantage_maliciousGMWCircuitFamilyWord_dummy_le 2 cfWidth cfWidth C ∅
      cfPollOnceEnv κ z
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul] at h
    exact le_antisymm h zero_le
  obtain ⟨⟨_, hlt2⟩, _⟩ := cfWordErr_growingAnd_20
  refine ⟨(Game.advantage_eq_zero_iff.mp hok).trans (eval_exec_fsfe_cfPollOnce _ κ z),
    fun hem => ?_, fun hem => ?_, fun hem => ?_⟩
  · obtain ⟨S, w⟩ := hem _ hD
    obtain ⟨b, _, hbFloor, hbRun⟩ := Computational.exists_polyRuntimeSchedule
      cfPollOnceEnv_isPPT cfUnaryDraw_isPPTOn (fun _ => 0) (.const 0)
    have hle := w.bound 20 (b 20) ∅ cfPollOnceEnv cfUnaryDraw ⟨trivial, hbFloor 20, hbRun 20⟩
    exact not_lt_of_ge ((hadv1 S 20).symm.le.trans hle) hlt2
  · obtain ⟨S, w⟩ := hem _ hD
    exact not_negligible_const one_ne_zero (negligible_of_le
      (w.close ∅ cfPollOnceEnv ⟨cfPollOnceEnv_isPPT, trivial⟩ cfUnaryDraw cfUnaryDraw_isPPTOn)
      fun k => (hadv1 S k).symm.le)
  · obtain ⟨S, w⟩ := hem _ hD
    exact not_negligible_const one_ne_zero (negligible_of_le
      (w.close ∅ cfPollOnceEnv ⟨cfPollOnceEnv_isPPT, hcost⟩ cfUnaryDraw cfUnaryDraw_isPPTOn)
      fun k => (hadv1 S k).symm.le)

/-- Target-hardening echo-doubling separation (`#10521`) at `n = 2` for every static corruption set
`Cset`, reusing `UCDHKeyExchangeExecCut`'s `bitsPort`, `dhDoublingAdv`, and `dhFeedbackEnv`:
`dhDoublingAdv` is eligible and succeeds with the cost-bounded `cfWordPollEnv` under the hardened
profiles (and both closed `IsPPT` laws), and is accepted with `dhFeedbackEnv` by the uncapped
profiles, whereas `dhDoublingAdv` and `compSim Sim dhDoublingAdv` both fail `AdversaryCap` against
`dhFeedbackEnv`, real-side `ExecCap` fails, both `maliciousGMWCircuitFamilyExecCutTarget` and
`maliciousGMWCircuitFamilyWordExecCutSource` reject it, and no `Computational.Witness` carries the
uncapped source into the `Profile.execCut` target for that pair. -/
private example (Cset : Finset (Fin 2)) :
    let C := cfGrowingAndFamily 2
    let P := maliciousGMWCircuitFamilyWordProtocol 2 cfWidth cfWidth C
    let F := (fsfeCircuitFamily 2 cfWidth cfWidth C).toProtocol
    let Sim := maliciousGMWCircuitFamilyWordSim 2 cfWidth cfWidth C
    let A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWRealQ 2) (Unit ⊕ AuthGMWRealR 2) (List Bool) (List Bool) := dhDoublingAdv
    let S := compSim Sim A
    let Zok := cfWordPollEnv 2 1 (R := List Bool) (fun κ => List.replicate κ true) [true] [false]
    let fb : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (List Bool) (List Bool) := dhFeedbackEnv
    (maliciousGMWCircuitFamilyWordExecCutSource 2 bitsPort).Eligible bitsPort A ∧
      (maliciousGMWCircuitFamilyExecCutTarget 2 cfWidth cfWidth C bitsPort).Tests
        (sfeFamilyPartyPort 2) bitsPort S Cset Zok ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec P A Cset Zok) cfUnaryDraw κ)
        (Computational.sampled (exec F S Cset Zok) cfUnaryDraw κ)) ∧
      IsPPT encBool (fun κ z => exec F S Cset Zok κ z) ∧
      IsPPT encBool (fun κ z => exec P A Cset Zok κ z) ∧
      (maliciousGMWCircuitFamilyWordSource 2 bitsPort).Tests
        (sfeFamilyPartyPort 2) bitsPort A Cset fb ∧
      (maliciousGMWCircuitFamilyTarget 2 (List Bool) (List Bool)).Tests
        (sfeFamilyPartyPort 2) bitsPort S Cset fb ∧
      ¬ Computational.ExecCap (sfeFamilyPartyPort 2)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWRealNetPort 2))
        bitsPort P A Cset fb ∧
      ¬ (maliciousGMWCircuitFamilyExecCutTarget 2 cfWidth cfWidth C bitsPort).Tests
        (sfeFamilyPartyPort 2) bitsPort S Cset fb ∧
      ¬ (maliciousGMWCircuitFamilyWordExecCutSource 2 bitsPort).Tests
        (sfeFamilyPartyPort 2) bitsPort A Cset fb ∧
      ¬ Computational.Witness (sfeFamilyPartyPort 2) bitsPort
        (maliciousGMWCircuitFamilyWordSource 2 bitsPort)
        (maliciousGMWCircuitFamilyExecCutTarget 2 cfWidth cfWidth C bitsPort) P F A S := by
  intro C P F Sim A S Zok fb
  have hC := computable_cfGrowingAndFamily_code 2
  have hSteady := dhDoublingAdv_steady (maliciousGMWCircuitFamilyWordRealNetPort 2)
  have hAppt : A.IsPPT (maliciousGMWCircuitFamilyWordRealNetPort 2) bitsPort :=
    ⟨hSteady.steady.choose⟩
  have hAcost := dhDoublingAdv_cost (maliciousGMWCircuitFamilyWordRealNetPort 2)
  have hElig : (maliciousGMWCircuitFamilyWordExecCutSource 2 bitsPort).Eligible bitsPort A :=
    ⟨hAppt, hSteady⟩
  have hZppt : Zok.IsPPT (sfeFamilyPartyPort 2) bitsPort :=
    cfWordPollEnv_isPPT 2 1 bitsPort computable_bitsPort_replicate _ _
  have hZcost : HasPolyRequestCost (sfeFamilyPartyPort 2) bitsPort Zok :=
    cfWordPollEnv_hasPolyCost 2 1 bitsPort computable_bitsPort_replicate _ _
  have hw := maliciousGMWCircuitFamilyWord_execCut_admissible_witness_of_syncBarrier 2 C
    cfWidth_polyTime hC bitsPort hElig
  have hfb : fb.IsPPT (sfeFamilyPartyPort 2) bitsPort := dhFeedbackEnv_isPPT (sfeFamilyPartyPort 2)
  have hNoReal : ¬ Computational.ExecCap (sfeFamilyPartyPort 2)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWRealNetPort 2))
      bitsPort P A Cset fb :=
    fun h => not_adversaryCap_dhFeedbackEnv A (fun _ _ _ s => ⟨s, rfl⟩) Cset h.1
  have hNoTgt : ¬ (maliciousGMWCircuitFamilyExecCutTarget 2 cfWidth cfWidth C bitsPort).Tests
      (sfeFamilyPartyPort 2) bitsPort S Cset fb := by
    intro h
    dsimp only [maliciousGMWCircuitFamilyExecCutTarget] at h
    rw [Computational.Profile.tests_execCut_iff] at h
    exact not_adversaryCap_dhFeedbackEnv S (dhDoublingAdv_compSim_step Sim) Cset h.2.1
  exact ⟨hElig, hw.carry Cset Zok ⟨hZppt, hZcost⟩,
    hw.close Cset Zok ⟨hZppt, hZcost⟩ cfUnaryDraw cfUnaryDraw_isPPTOn,
    isPPT_ideal_exec_maliciousGMWCircuitFamilyWord_of_cost 2 C cfWidth_polyTime hC hAppt hAcost
      Cset hZppt hZcost,
    isPPT_real_exec_maliciousGMWCircuitFamilyWord_of_cost 2 C cfWidth_polyTime hC hAppt hAcost
      Cset hZppt hZcost,
    ⟨hfb, trivial⟩, ⟨hfb, trivial⟩, hNoReal, hNoTgt,
    fun hSrc => hNoTgt (hw.carry Cset fb hSrc),
    fun wBad => hNoTgt (wBad.carry Cset fb ⟨hfb, trivial⟩)⟩

end CslibFrontierTests.Crypto.UCMaliciousGMWCircuitFamilyWord
