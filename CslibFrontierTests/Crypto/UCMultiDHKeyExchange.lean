/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession
import CslibFrontierTests.Crypto.UCDHKeyExchange

/-!
# Tests for tight multi-session UC Diffie–Hellman key exchange

Concrete multi-session non-interference, port wire-layout checks, non-dummy and dummy adversary
admissibility and tester discharges, and concrete execution of a nonempty-reply multi-session
environment on `twoSchnorrGroups` (`SID := Bool`).

Note: `twoSchnorrGroups` is a finite constant family used only for concrete PPT, wire-layout,
execution, and admissibility checks without `DDH` (any finite/constant setup fails DDH).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCMultiDHKeyExchange

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.UCDHKeyExchange
  (d23_ne_d47 td23 td47 twoDescDecoder twoSchnorrGroups)

/-! ### Multi-session non-interference and port roundtrips -/

private noncomputable abbrev pPort :=
  keGroupMultiPartyPort twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool

private noncomputable abbrev rPort :=
  dhMultiRealNetPort twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool

private noncomputable abbrev iPort :=
  dhMultiIdealNetPort twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool

private noncomputable abbrev bPort :=
  keMultiBackdoorPort twoSchnorrGroups twoDescDecoder (SID := Bool) Decoder.bool

-- Multi-session non-interference: updating distinct `Bool` sessions keeps each session's
-- `KeState` and `DhSessionState` isolated via `assocGet_assocSet`.
example (s0 s1 : DhSessionState) (h01 : s0 ≠ s1) :
    let m := assocSet (assocSet ([] : List (Bool × DhSessionState)) false s0) true s1
    assocGet m false = some s0 ∧ assocGet m true = some s1 ∧
      (assocGet m false ≠ assocGet m true) := by
  intro m
  have hfalse : assocGet m false = some s0 := rfl
  have htrue : assocGet m true = some s1 := rfl
  exact ⟨hfalse, htrue, by rw [hfalse, htrue]; exact fun h => h01 (Option.some.inj h)⟩

-- Concrete multi-session wire-layout and decoder roundtrip checks over `SID := Bool`.
example :
    pPort.queryDecoder.decode (pPort.query (0, ⟨false, .params⟩)) = (0, ⟨false, .params⟩) ∧
      pPort.queryDecoder.decode (pPort.query (1, ⟨true, .key⟩)) = (1, ⟨true, .key⟩) ∧
      bPort.queryDecoder.decode (bPort.query (.inl ())) = .inl () ∧
      bPort.queryDecoder.decode (bPort.query (.inr ⟨true, .status⟩)) = .inr ⟨true, .status⟩ ∧
      rPort.queryDecoder.decode (rPort.query (.inr (.inl ()))) = .inr (.inl ()) :=
  ⟨pPort.queryDecoder.decode_enc _, pPort.queryDecoder.decode_enc _,
    bPort.queryDecoder.decode_enc _, bPort.queryDecoder.decode_enc _,
    rPort.queryDecoder.decode_enc _⟩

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

end CslibFrontierTests.Crypto.UCMultiDHKeyExchange
