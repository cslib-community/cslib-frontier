/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Protocol
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Function-Table Execution Model for Hashed-DH (`2HashDH`) UC OPRF

This module lifts the real execution `oprfReal` onto the `RandomOracle.answer` function-table
`StateT (RealFnState F d) PMF` handler `realFnHandler`, parameterized by a fixed sampled group
description `d : F.Desc` and uniform server key `k : ZMod (F.order d)` for every static corruption
set `C : Finset (Fin 2)` (`eval_exec_oprfReal_eq_realFn`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.OPRF.OPRFExecSpec`: environment execution spec for dummy-adversary
  executions of `oprfReal` and `oprfSim`.
* `Cslib.Crypto.Protocols.UC.OPRF.RealPending`, `Cslib.Crypto.Protocols.UC.OPRF.RealFnState`,
  `Cslib.Crypto.Protocols.UC.OPRF.stepROFn`, `Cslib.Crypto.Protocols.UC.OPRF.realFnHandler`:
  function-table real execution model for all `C : Finset (Fin 2)`.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.eval_exec_oprfReal_eq_realFn`: universal function-table
  presentation of the real `oprfReal` execution for every `C : Finset (Fin 2)`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC hybrid execution and dummy
  adversary.
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC

/-! ### Execution oracle specification and scalar decoding -/

/-- Environment oracle signature for dummy-adversary executions of `oprfReal` and `oprfSim`. -/
abbrev OPRFExecSpec (F : DecodablePrimeOrderGroupFamily) :
    (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F) → Type :=
  execSpec 2 OPRFInput (OPRFOutput F.Desc)
    (RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (RoutedNetR (OPRFOutput F.Desc) (OPRFRealNetR F))

private noncomputable def decodeScalar (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sc : UnitScalar) : (ZMod (F.order d))ˣ :=
  if h : (sc.fwd : ZMod (F.order d)) ≠ 0 then Units.mk0 _ h else 1

private theorem decodeScalar_ofUnit (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (r : (ZMod (F.order d))ˣ) : decodeScalar F d (UnitScalar.ofUnit r) = r := by
  unfold decodeScalar UnitScalar.ofUnit
  have hne : ((r.val.val : ℕ) : ZMod (F.order d)) ≠ 0 := by
    rw [ZMod.natCast_zmod_val]; exact r.ne_zero
  rw [dite_eq_left_of_eq_true (eq_true hne)]; exact Units.ext (ZMod.natCast_zmod_val _)

/-! ### Universal function-table real execution model (`RealFnState`, all `C`) -/

/-- Active honest-client session in `RealFnState F d`. -/
structure RealPending (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) : Type where
  /-- Honest client input `x`. -/
  input : List Bool
  /-- Blinding unit `r : (ZMod (F.order d))ˣ`. -/
  blind : (ZMod (F.order d))ˣ
  /-- Blinding message `a = r • H₁(d, x)` exposed on the network. -/
  blindedMsg : List Bool

/-- Function-table state of `oprfReal` for fixed `d` and `k`, keeping the full RO as one total
function `OPRFROQuery F → Option OPRFROValue`. -/
structure RealFnState (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) : Type where
  /-- Authorized tickets of server `0`. -/
  allowed : ℕ := 0
  /-- Answered blinded requests of server `0`. -/
  used : ℕ := 0
  /-- Outgoing server response `b = k • a`. -/
  serverResp : Option (List Bool) := none
  /-- Pending honest-client session. -/
  clientPending : Option (RealPending F d) := none
  /-- Delivered honest-client digest ready for `poll`. -/
  clientReady : Option ℕ := none
  /-- Lazy random-oracle function table. -/
  ro : OPRFROQuery F → Option OPRFROValue := fun _ => none

open Classical in
/-- Single `oprfRO` query step on `RealFnState.ro`. -/
@[expose] noncomputable def stepROFn (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (roQ : OPRFROQuery F) (ro : OPRFROQuery F → Option OPRFROValue) :
    PMF (OPRFROValue × (OPRFROQuery F → Option OPRFROValue)) :=
  RandomOracle.answer (fun q => (oprfROSample F outBits κ q).eval) roQ ro

/-- Function-table execution handler of `oprfReal` for every `C`, fixed `d`, and fixed `k`. -/
@[expose] noncomputable def realFnHandler (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) :
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      StateT (RealFnState F d) PMF (OPRFExecSpec F q)
  | .inl (i, x), s =>
    if i ∈ C then PMF.pure (none, s)
    else if i = 0 then match x with
      | .params => PMF.pure (some (.params d), s)
      | .allow => PMF.pure (none, { s with allowed := s.allowed + 1 })
      | .serverEval inp =>
        (stepROFn F outBits κ (.hashGroup d inp) s.ro).bind fun (hVal, ro₁) =>
          let u := F.smul (d, k.val, extractGroupElem (some hVal))
          (stepROFn F outBits κ (.hashOut inp u) ro₁).map fun (yVal, ro₂) =>
            (some (.value (extractDigest (some yVal))), { s with ro := ro₂ })
      | .eval _ | .poll => PMF.pure (none, s)
    else match x with
      | .params => PMF.pure (some (.params d), s)
      | .eval inp => match s.clientPending with
        | none =>
          (stepROFn F outBits κ (.hashGroup d inp) s.ro).bind fun (hVal, ro₁) =>
            (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun r =>
              let a := blindWord F d (UnitScalar.ofUnit r) (extractGroupElem (some hVal))
              (none, { s with
                clientPending := some { input := inp, blind := r, blindedMsg := a }
                clientReady := none, ro := ro₁ })
        | some _ => PMF.pure (none, s)
      | .poll => PMF.pure (s.clientReady.map .value, s)
      | .serverEval _ | .allow => PMF.pure (none, s)
  | .inr (.inl _), s => PMF.pure (.inl none, s)
  | .inr (.inr (.inl .readParams)), s => PMF.pure (.inr (.inl (.params d)), s)
  | .inr (.inr (.inl .readBlinded)), s =>
    PMF.pure (.inr (.inl (.msg (s.clientPending.map (·.blindedMsg)))), s)
  | .inr (.inr (.inl .readResponse)), s => PMF.pure (.inr (.inl (.msg s.serverResp)), s)
  | .inr (.inr (.inl (.deliverToServer a))), s =>
    let authOk : Bool :=
      if (1 : Fin 2) ∈ C then true
      else s.serverResp.isNone && (s.clientPending.map (·.blindedMsg) == some a)
    if (0 : Fin 2) ∉ C ∧ s.used < s.allowed ∧ authOk = true ∧ F.isElem (d, a) = true then
      PMF.pure (.inr (.inl .ack), { s with
        serverResp := some (F.smul (d, k.val, a)), used := s.used + 1 })
    else PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inl (.deliverToClient b))), s =>
    match s.clientPending with
    | some sess =>
      let authOk : Bool := if (0 : Fin 2) ∈ C then true else s.serverResp == some b
      if (1 : Fin 2) ∉ C ∧ authOk = true ∧ F.isElem (d, b) = true then
        (stepROFn F outBits κ
            (.hashOut sess.input (unblindWord F d (.ofUnit sess.blind) b)) s.ro).map
          fun (yVal, ro₁) =>
            (.inr (.inl .ack), { s with
              serverResp := if (0 : Fin 2) ∈ C then s.serverResp else none
              clientPending := none, clientReady := some (extractDigest (some yVal)), ro := ro₁ })
      else PMF.pure (.inr (.inl .ack), s)
    | none => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inr (.inr (.inl (i, roQ)))), s =>
    if i ∈ C then
      (stepROFn F outBits κ roQ s.ro).map fun (v, ro') =>
        (.inr (.inr (.inl (some v))), { s with ro := ro' })
    else PMF.pure (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inr (.inr roQ))), s =>
    (stepROFn F outBits κ roQ s.ro).map fun (v, ro') =>
      (.inr (.inr (.inr v)), { s with ro := ro' })

private noncomputable def toRealFn (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (st : OPRFProtoState F × RandomOracleState (OPRFROQuery F) OPRFROValue) : RealFnState F d where
  allowed := st.1.allowed
  used := st.1.used
  serverResp := st.1.serverResp
  clientPending := st.1.clientPending.map fun s =>
    { input := s.input, blind := decodeScalar F d s.blind, blindedMsg := s.blindedMsg }
  clientReady := st.1.clientReady
  ro := RandomOracle.ofList st.2.cache

private def RealInv (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (d : F.Desc)
    (k : ZMod (F.order d))
    (st : OPRFProtoState F × RandomOracleState (OPRFROQuery F) OPRFROValue) : Prop :=
  st.1.desc = d ∧ st.1.key = k.val ∧ st.2.secParam = κ ∧
  (∀ sess, st.1.clientPending = some sess → ∃ r : (ZMod (F.order d))ˣ, sess.blind = .ofUnit r)

private noncomputable def oprfRealHandler (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      StateT (OPRFProtoState F × RandomOracleState (OPRFROQuery F) OPRFROValue) PMF
        (OPRFExecSpec F q) :=
  fun q s => Machine.closeEval (((corruptRouter C (oprfReal F gen outBits κ C)).handle q).run s)

private noncomputable def runRO {α : Type} (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (partySpec 2 (OPRFROQuery F) OPRFROValue) α)
    (ro : RandomOracleState (OPRFROQuery F) OPRFROValue) :
    PMF (α × RandomOracleState (OPRFROQuery F) OPRFROValue) :=
  Machine.closeEval ((corruptRouter C ((oprfRO F outBits).toProtocol κ C)).runFrom
    (liftParty prog) ro)

private theorem runRO_pure {α : Type} (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (a : α)
    (ro : RandomOracleState (OPRFROQuery F) OPRFROValue) :
    runRO F outBits κ C (pure a) ro = PMF.pure (a, ro) := by
  unfold runRO; rw [liftParty_pure]; erw [Machine.runFrom_pure]; exact Machine.closeEval_pure _

private theorem runRO_bind {α β : Type} (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2))
    (p : ProbOracleComp (partySpec 2 (OPRFROQuery F) OPRFROValue) α)
    (next : α → ProbOracleComp (partySpec 2 (OPRFROQuery F) OPRFROValue) β)
    (ro : RandomOracleState (OPRFROQuery F) OPRFROValue) :
    runRO F outBits κ C (p >>= next) ro =
      (runRO F outBits κ C p ro).bind fun r => runRO F outBits κ C (next r.1) r.2 := by
  unfold runRO; rw [liftParty_bind]; erw [Machine.runFrom_bind]; exact Machine.closeEval_bind _ _

private theorem runRO_sample {α : Type} (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (p : ProbComp α)
    (ro : RandomOracleState (OPRFROQuery F) OPRFROValue) :
    runRO F outBits κ C (ProbOracleComp.sample p) ro = p.eval.map (·, ro) := by
  unfold runRO; rw [liftParty_sample]; erw [Machine.runFrom_sample, Machine.closeEval_map]
  rw [Machine.closeEval_sample]; rfl

private theorem runRO_callRO (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) {i : Fin 2} (hi : i ∉ C) (roQ : OPRFROQuery F)
    (ro : RandomOracleState (OPRFROQuery F) OPRFROValue) :
    runRO F outBits κ C (callRO i roQ) ro =
      ((evalRandomOracle (oprfROSample F outBits) roQ).run ro).eval.map
        fun r => (some r.1, r.2) := by
  unfold runRO callRO
  rw [liftParty_query]
  erw [Machine.runFrom_query]
  rw [corruptRouter_handle_inl_of_notMem C _ hi]
  change Machine.closeEval (ProbOracleComp.sample
    ((evalRandomOracle (oprfROSample F outBits) roQ).run ro >>= fun r =>
      pure (some r.1, r.2))) = _
  rw [Machine.closeEval_sample, ProbComp.eval_bind]; rfl

open Classical in
private theorem evalRO_map_ofList (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (roQ : OPRFROQuery F) (ro : RandomOracleState (OPRFROQuery F) OPRFROValue)
    (hsec : ro.secParam = κ) :
    ((evalRandomOracle (oprfROSample F outBits) roQ).run ro).eval.map
        (fun r => (r.1, RandomOracle.ofList r.2.cache)) =
      stepROFn F outBits κ roQ (RandomOracle.ofList ro.cache) := by
  rw [eval_evalRandomOracle, hsec, PMF.map_comp]
  exact RandomOracle.memoize_map_ofList _ roQ ro.cache

private theorem real_handle_ro_corrupt (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (roQ : OPRFROQuery F) (p : OPRFProtoState F)
    (ro : RandomOracleState (OPRFROQuery F) OPRFROValue) :
    oprfRealHandler F gen outBits κ C (.inr (.inr (.inr (.inl (i, roQ))))) (p, ro) =
      if i ∈ C then
        ((evalRandomOracle (oprfROSample F outBits) roQ).run ro).eval.map
          fun r => (.inr (.inr (.inl (some r.1))), (p, r.2))
      else PMF.pure (.inr (.inr (.inl none)), (p, ro)) := by
  have hch := corruptRouter_handle_inr_inr C (oprfReal F gen outBits κ C) (.inr (.inl (i, roQ)))
  change Machine.closeEval (((corruptRouter C (oprfReal F gen outBits κ C)).handle
    (.inr (.inr (.inr (.inl (i, roQ)))))).run (p, ro)) = _
  erw [hch, StateT.run_map]; rw [Machine.closeEval_map]
  change (Machine.closeEval ((((hybridWrap (oprfHybrid F gen κ C)).comp
    (corruptRouter C ((oprfRO F outBits).toProtocol κ C))).handle
      (.inr (.inr (.inl (i, roQ))))).run (p, ro))).map _ = _
  erw [Machine.closeEval_comp_handle]
  have hrun : (((hybridWrap (NQ := RoutedNetQ 2 (OPRFROQuery F) (OPRFROQuery F))
      (NR := RoutedNetR OPRFROValue OPRFROValue) (oprfHybrid F gen κ C)).handle
      (.inr (.inr (.inl (i, roQ))))).run p) =
      (fun a => (Sum.inr a, p)) <$>
        ProbOracleComp.query (spec := protocolSpec 2 (OPRFROQuery F) OPRFROValue
          (RoutedNetQ 2 (OPRFROQuery F) (OPRFROQuery F))
          (RoutedNetR OPRFROValue OPRFROValue)) (.inr (.inl (i, roQ))) := by
    simp only [hybridWrap]; rfl
  rw [hrun]; erw [Machine.runFrom_map, Machine.runFrom_query, Machine.closeEval_map,
    PMF.map_comp, PMF.map_comp]
  by_cases hi : i ∈ C
  · erw [corruptRouter_handle_inr_inl_of_mem C _ hi, StateT.run_map]
    rw [Machine.closeEval_map]; erw [PMF.map_comp]
    change (Machine.closeEval (ProbOracleComp.sample
      ((evalRandomOracle (oprfROSample F outBits) roQ).run ro >>= fun r =>
        pure (some r.1, r.2)))).map _ = _
    rw [Machine.closeEval_sample, ProbComp.eval_bind]; erw [PMF.map_bind]
    simp only [ProbComp.eval_pure, hi, ↓reduceIte]
    rw [← PMF.bind_pure_comp]; congr 1; funext a; erw [PMF.pure_map]; rfl
  · erw [corruptRouter_handle_inr_inl_of_notMem C _ hi, StateT.run_pure]
    rw [Machine.closeEval_pure, PMF.pure_map]
    simp only [hi, ↓reduceIte]; rfl

private theorem real_handle_ro_backdoor (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (roQ : OPRFROQuery F) (p : OPRFProtoState F)
    (ro : RandomOracleState (OPRFROQuery F) OPRFROValue) :
    oprfRealHandler F gen outBits κ C (.inr (.inr (.inr (.inr roQ)))) (p, ro) =
      ((evalRandomOracle (oprfROSample F outBits) roQ).run ro).eval.map
        fun r => (.inr (.inr (.inr r.1)), (p, r.2)) := by
  have hsub : Machine.closeEval ((((hybridWrap (oprfHybrid F gen κ C)).comp
      (corruptRouter C ((oprfRO F outBits).toProtocol κ C))).handle
        (.inr (.inr (.inr roQ)))).run (p, ro)) =
      ((evalRandomOracle (oprfROSample F outBits) roQ).run ro).eval.map
        fun r => (.inr (.inr r.1), (p, r.2)) := by
    erw [Machine.closeEval_comp_handle]
    have hrun : (((hybridWrap (NQ := RoutedNetQ 2 (OPRFROQuery F) (OPRFROQuery F))
        (NR := RoutedNetR OPRFROValue OPRFROValue) (oprfHybrid F gen κ C)).handle
        (.inr (.inr (.inr roQ)))).run p) =
        (fun a => ((Sum.inr a, p) :
          protocolSpec 2 OPRFInput (OPRFOutput F.Desc)
            (OPRFNetQ ⊕ RoutedNetQ 2 (OPRFROQuery F) (OPRFROQuery F))
            (OPRFNetR F.Desc ⊕ RoutedNetR OPRFROValue OPRFROValue)
            (.inr (.inr (.inr roQ))) ×
            (hybridWrap (oprfHybrid F gen κ C)).State)) <$>
          ProbOracleComp.query (spec := protocolSpec 2 (OPRFROQuery F) OPRFROValue
            (RoutedNetQ 2 (OPRFROQuery F) (OPRFROQuery F))
            (RoutedNetR OPRFROValue OPRFROValue)) (.inr (.inr roQ)) := by
      simp only [hybridWrap]; rfl
    have hro : Machine.closeEval
        (((corruptRouter C ((oprfRO F outBits).toProtocol κ C)).handle (.inr (.inr roQ))).run ro) =
        ((evalRandomOracle (oprfROSample F outBits) roQ).run ro).eval.map
          fun r => (.inr r.1, r.2) := by
      erw [corruptRouter_handle_inr_inr, StateT.run_map, Machine.closeEval_map]
      change (PMF.map (fun r : OPRFROValue × RandomOracleState (OPRFROQuery F) OPRFROValue =>
          ((Sum.inr r.1 : RoutedNetR OPRFROValue OPRFROValue), r.2))
        (Machine.closeEval (ProbOracleComp.sample
          ((evalRandomOracle (oprfROSample F outBits) roQ).run ro)))) = _
      rw [Machine.closeEval_sample]
    rw [hrun]; erw [Machine.runFrom_map, Machine.runFrom_query, Machine.closeEval_map,
      PMF.map_comp, hro, PMF.map_comp]
    rfl
  have hch := corruptRouter_handle_inr_inr C (oprfReal F gen outBits κ C) (.inr (.inr roQ))
  change Machine.closeEval (((corruptRouter C (oprfReal F gen outBits κ C)).handle
    (.inr (.inr (.inr (.inr roQ))))).run (p, ro)) = _
  erw [hch, StateT.run_map]; rw [Machine.closeEval_map]
  change (Machine.closeEval ((((hybridWrap (oprfHybrid F gen κ C)).comp
    (corruptRouter C ((oprfRO F outBits).toProtocol κ C))).handle
      (.inr (.inr (.inr roQ)))).run (p, ro))).map _ = _
  rw [hsub]; erw [PMF.map_comp]; rfl

private theorem real_handle_inl (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : OPRFInput)
    (p : OPRFProtoState F) (ro : RandomOracleState (OPRFROQuery F) OPRFROValue) :
    oprfRealHandler F gen outBits κ C (.inl (i, x)) (p, ro) =
      if i ∈ C then PMF.pure (none, (p, ro))
      else (runRO F outBits κ C (oprfHybridHandle F C (.inl (i, x)) p) ro).map
        (Equiv.prodAssoc _ _ _) := by
  by_cases hi : i ∈ C
  · have hch := corruptRouter_handle_inl_of_mem C (oprfReal F gen outBits κ C) hi x
    change Machine.closeEval (((corruptRouter C (oprfReal F gen outBits κ C)).handle
      (.inl (i, x))).run (p, ro)) = _
    erw [hch, StateT.run_pure]; rw [Machine.closeEval_pure]; simp only [hi, ↓reduceIte]; rfl
  · have hch := corruptRouter_handle_inl_of_notMem C (oprfReal F gen outBits κ C) hi x
    change Machine.closeEval (((corruptRouter C (oprfReal F gen outBits κ C)).handle
      (.inl (i, x))).run (p, ro)) = _
    erw [hch]
    change Machine.closeEval ((((hybridWrap (oprfHybrid F gen κ C)).comp
      (corruptRouter C ((oprfRO F outBits).toProtocol κ C))).handle (.inl (i, x))).run
        (p, ro)) = _
    erw [Machine.closeEval_comp_handle]; simp only [hybridWrap, oprfHybrid, hi, ↓reduceIte]; rfl

private theorem real_handle_inr_inl (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : OPRFInput) (p : OPRFProtoState F)
    (ro : RandomOracleState (OPRFROQuery F) OPRFROValue) :
    oprfRealHandler F gen outBits κ C (.inr (.inl (i, x))) (p, ro) =
      PMF.pure (.inl none, (p, ro)) := by
  by_cases hi : i ∈ C
  · have hch := corruptRouter_handle_inr_inl_of_mem C (oprfReal F gen outBits κ C) hi x
    change Machine.closeEval (((corruptRouter C (oprfReal F gen outBits κ C)).handle
      (.inr (.inl (i, x)))).run (p, ro)) = _
    erw [hch, StateT.run_map]; rw [Machine.closeEval_map]
    change (Machine.closeEval ((((hybridWrap (oprfHybrid F gen κ C)).comp
      (corruptRouter C ((oprfRO F outBits).toProtocol κ C))).handle
        (.inl (i, x))).run (p, ro))).map _ = _
    erw [Machine.closeEval_comp_handle, PMF.map_comp]
    change (runRO F outBits κ C (oprfHybridHandle F C (.inl (i, x)) p) ro).map _ = _
    by_cases h0 : i = 0
    · subst h0; simp only [oprfHybridHandle, hi, ↓reduceIte, runRO_pure]; erw [PMF.pure_map]; rfl
    · have h1 : i = 1 := by omega
      subst h1; simp only [oprfHybridHandle, h0, hi, ↓reduceIte, runRO_pure]
      erw [PMF.pure_map]; rfl
  · have hch := corruptRouter_handle_inr_inl_of_notMem C (oprfReal F gen outBits κ C) hi x
    change Machine.closeEval (((corruptRouter C (oprfReal F gen outBits κ C)).handle
      (.inr (.inl (i, x)))).run (p, ro)) = _
    erw [hch, StateT.run_pure]; exact Machine.closeEval_pure _

private theorem real_handle_net (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (netQ : OPRFNetQ)
    (p : OPRFProtoState F) (ro : RandomOracleState (OPRFROQuery F) OPRFROValue) :
    oprfRealHandler F gen outBits κ C (.inr (.inr (.inl netQ))) (p, ro) =
      (runRO F outBits κ C (oprfHybridHandle F C (.inr netQ) p) ro).map
        fun r => (.inr (.inl r.1.1), (r.1.2, r.2)) := by
  have hsub : Machine.closeEval ((((hybridWrap (oprfHybrid F gen κ C)).comp
      (corruptRouter C ((oprfRO F outBits).toProtocol κ C))).handle
        (.inr (.inl netQ))).run (p, ro)) =
      (runRO F outBits κ C (oprfHybridHandle F C (.inr netQ) p) ro).map
        fun r => (.inl r.1.1, (r.1.2, r.2)) := by
    erw [Machine.closeEval_comp_handle]
    have hrun : (((hybridWrap (NQ := RoutedNetQ 2 (OPRFROQuery F) (OPRFROQuery F))
        (NR := RoutedNetR OPRFROValue OPRFROValue) (oprfHybrid F gen κ C)).handle
        (.inr (.inl netQ))).run p) =
        liftParty (oprfHybridHandle F C (.inr netQ) p) >>= fun r =>
          pure ((Sum.inl r.1, r.2) :
            protocolSpec 2 OPRFInput (OPRFOutput F.Desc)
              (OPRFNetQ ⊕ RoutedNetQ 2 (OPRFROQuery F) (OPRFROQuery F))
              (OPRFNetR F.Desc ⊕ RoutedNetR OPRFROValue OPRFROValue)
              (.inr (.inl netQ)) ×
              (hybridWrap (oprfHybrid F gen κ C)).State) := by
      change liftParty (oprfHybridHandle F C (.inr netQ) p >>= fun r =>
        pure (Sum.inl r.1, r.2)) = _
      rw [liftParty_bind]; rfl
    rw [hrun]; erw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.map_bind]
    change (runRO F outBits κ C (oprfHybridHandle F C (.inr netQ) p) ro).bind _ = _
    rw [← PMF.bind_pure_comp]
    congr 1; funext ⟨⟨_, _⟩, _⟩
    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    rfl
  have hch := corruptRouter_handle_inr_inr C (oprfReal F gen outBits κ C) (.inl netQ)
  change Machine.closeEval (((corruptRouter C (oprfReal F gen outBits κ C)).handle
    (.inr (.inr (.inl netQ)))).run (p, ro)) = _
  erw [hch, StateT.run_map]; rw [Machine.closeEval_map]
  change (Machine.closeEval ((((hybridWrap (oprfHybrid F gen κ C)).comp
    (corruptRouter C ((oprfRO F outBits).toProtocol κ C))).handle
      (.inr (.inl netQ))).run (p, ro))).map _ = _
  rw [hsub]; erw [PMF.map_comp]; rfl

private theorem real_handle_eq (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (p : OPRFProtoState F) (ro : RandomOracleState (OPRFROQuery F) OPRFROValue) :
    oprfRealHandler F gen outBits κ C q (p, ro) =
      match q with
      | .inl (i, x) =>
        if i ∈ C then PMF.pure (none, (p, ro))
        else (runRO F outBits κ C (oprfHybridHandle F C (.inl (i, x)) p) ro).map
          (Equiv.prodAssoc _ _ _)
      | .inr (.inl _) => PMF.pure (.inl none, (p, ro))
      | .inr (.inr (.inl netQ)) =>
        (runRO F outBits κ C (oprfHybridHandle F C (.inr netQ) p) ro).map
          fun r => (.inr (.inl r.1.1), (r.1.2, r.2))
      | .inr (.inr (.inr (.inl (i, roQ)))) =>
        if i ∈ C then
          ((evalRandomOracle (oprfROSample F outBits) roQ).run ro).eval.map
            fun r => (.inr (.inr (.inl (some r.1))), (p, r.2))
        else PMF.pure (.inr (.inr (.inl none)), (p, ro))
      | .inr (.inr (.inr (.inr roQ))) =>
        ((evalRandomOracle (oprfROSample F outBits) roQ).run ro).eval.map
          fun r => (.inr (.inr (.inr r.1)), (p, r.2)) := by
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · exact real_handle_inl F gen outBits κ C i x p ro
  · exact real_handle_inr_inl F gen outBits κ C i x p ro
  · exact real_handle_net F gen outBits κ C netQ p ro
  · exact real_handle_ro_corrupt F gen outBits κ C i roQ p ro
  · exact real_handle_ro_backdoor F gen outBits κ C roQ p ro

private theorem real_step_inl (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (i : Fin 2) (x : OPRFInput) (p : OPRFProtoState F)
    (ro : RandomOracleState (OPRFROQuery F) OPRFROValue) (hst : RealInv F κ d k (p, ro)) :
    (oprfRealHandler F gen outBits κ C (.inl (i, x)) (p, ro)).map (Prod.map id (toRealFn F d)) =
      realFnHandler F outBits κ C d k (.inl (i, x)) (toRealFn F d (p, ro)) := by
  have hdesc : p.desc = d := hst.1
  have hkey : p.key = k.val := hst.2.1
  have hsec : ro.secParam = κ := hst.2.2.1
  rw [real_handle_eq]
  by_cases hi : i ∈ C
  · simp [hi, realFnHandler]
  · simp only [hi, ↓reduceIte, realFnHandler]
    by_cases h0 : i = 0
    · subst h0
      cases x with
      | params | allow | eval _ | poll =>
        simp only [oprfHybridHandle, hi, hdesc, hkey, ↓reduceIte, runRO_pure, PMF.pure_map]
        rfl
      | serverEval inp =>
        simp only [oprfHybridHandle, hi, hdesc, hkey, ↓reduceIte, runRO_pure, runRO_bind,
          runRO_callRO F outBits κ C hi, PMF.pure_map, PMF.map_bind, PMF.bind_map,
          Equiv.prodAssoc_apply, Prod.map_apply, id_eq, Function.comp_apply, toRealFn]
        rw [← evalRO_map_ofList F outBits κ (.hashGroup d inp) ro hsec, PMF.bind_map]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨hVal, ro₁⟩ hmem => ?_
        have hsec₁ := (evalRandomOracle_secParam_eq _ _ _ hmem).trans hsec
        dsimp only [Function.comp_apply]
        rw [← evalRO_map_ofList F outBits κ (.hashOut _ _) ro₁ hsec₁, PMF.map_comp]
        rfl
    · have h1 : i = 1 := by omega
      subst h1
      cases x with
      | params | serverEval _ | allow | poll =>
        simp only [oprfHybridHandle, h0, hi, hdesc, ↓reduceIte, runRO_pure, PMF.pure_map]
        rfl
      | eval inp =>
        rcases p with ⟨pdesc, pkey, pallow, pused, presp, ppend, pready⟩
        dsimp only at hdesc hkey
        subst hdesc
        cases hp : ppend with
        | some _ =>
          simp only [oprfHybridHandle, h0, hi, ↓reduceIte, runRO_pure, PMF.pure_map]
          rfl
        | none =>
          simp only [oprfHybridHandle, h0, hi, ↓reduceIte, runRO_bind,
            runRO_callRO F outBits κ C hi, runRO_sample, runRO_pure, ProbComp.eval_uniform,
            PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_apply, toRealFn,
            Option.map_none]
          rw [← evalRO_map_ofList F outBits κ (.hashGroup pdesc inp) ro hsec, PMF.bind_map]
          congr 1; funext ⟨hVal, ro₁⟩
          dsimp only [Function.comp_apply]
          rw [← PMF.bind_pure_comp]
          congr 1; funext r
          simp only [Equiv.prodAssoc_apply, Prod.map_apply, id_eq, toRealFn, Option.map_some,
            decodeScalar_ofUnit]
          rfl

private theorem real_step_net (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (netQ : OPRFNetQ) (p : OPRFProtoState F)
    (ro : RandomOracleState (OPRFROQuery F) OPRFROValue) (hst : RealInv F κ d k (p, ro)) :
    (oprfRealHandler F gen outBits κ C (.inr (.inr (.inl netQ))) (p, ro)).map
        (Prod.map id (toRealFn F d)) =
      realFnHandler F outBits κ C d k (.inr (.inr (.inl netQ))) (toRealFn F d (p, ro)) := by
  have hdesc : p.desc = d := hst.1
  have hkey : p.key = k.val := hst.2.1
  have hsec : ro.secParam = κ := hst.2.2.1
  have hsess := hst.2.2.2
  rw [real_handle_eq]
  cases netQ with
  | readParams | readResponse =>
    simp [oprfHybridHandle, hdesc, runRO_pure, realFnHandler, toRealFn]
  | readBlinded =>
    simp [oprfHybridHandle, runRO_pure, realFnHandler, toRealFn, Option.map_map, Function.comp_def]
  | deliverToServer a =>
    have hmap : Option.map (fun p : RealPending F d => p.blindedMsg)
        (Option.map (fun s =>
          ({ input := s.input, blind := decodeScalar F d s.blind,
             blindedMsg := s.blindedMsg } : RealPending F d)) p.clientPending) =
        Option.map (fun x => x.blindedMsg) p.clientPending := by cases p.clientPending <;> rfl
    simp only [oprfHybridHandle, hdesc, hkey, realFnHandler, toRealFn, hmap]
    split_ifs <;> simp [runRO_pure, toRealFn]
  | deliverToClient b =>
    cases hp : p.clientPending with
    | none => simp [oprfHybridHandle, hp, runRO_pure, realFnHandler, toRealFn]
    | some sess =>
      obtain ⟨r, hr⟩ := hsess sess hp
      by_cases hcond : (1 : Fin 2) ∉ C ∧
          (if (0 : Fin 2) ∈ C then true else p.serverResp == some b) = true ∧
          F.isElem (d, b) = true
      · simp only [oprfHybridHandle, hp, hdesc, hcond, hr, not_false_eq_true, and_self, ↓reduceIte,
          runRO_bind, runRO_callRO F outBits κ C hcond.1, runRO_pure, PMF.map_bind, PMF.bind_map,
          PMF.pure_map, Function.comp_apply, realFnHandler, toRealFn, Option.map_some,
          decodeScalar_ofUnit]
        rw [← evalRO_map_ofList F outBits κ
            (.hashOut sess.input (unblindWord F d (UnitScalar.ofUnit r) b)) ro hsec,
          PMF.map_comp]
        rfl
      · simp only [oprfHybridHandle, hp, hdesc, hcond, ↓reduceIte, runRO_pure, PMF.pure_map,
          realFnHandler, toRealFn, Option.map_some, Prod.map_apply, id_eq]

private theorem real_keep_inl (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (i : Fin 2) (x : OPRFInput) (p : OPRFProtoState F)
    (ro : RandomOracleState (OPRFROQuery F) OPRFROValue) (hst : RealInv F κ d k (p, ro))
    (y : Option (OPRFOutput F.Desc) ×
      (OPRFProtoState F × RandomOracleState (OPRFROQuery F) OPRFROValue))
    (hy : y ∈ (oprfRealHandler F gen outBits κ C (.inl (i, x)) (p, ro)).support) :
    RealInv F κ d k y.2 := by
  have hdesc : p.desc = d := hst.1
  have hkey : p.key = k.val := hst.2.1
  have hsec : ro.secParam = κ := hst.2.2.1
  have hsess := hst.2.2.2
  rw [real_handle_eq] at hy
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, PMF.mem_support_pure_iff] at hy
    rw [hy]; exact ⟨hdesc, hkey, hsec, hsess⟩
  · simp only [hi, ↓reduceIte] at hy
    by_cases h0 : i = 0
    · subst h0
      cases x with
      | params | allow | eval _ | poll =>
        simp only [oprfHybridHandle, hi, ↓reduceIte, runRO_pure, PMF.pure_map,
          Equiv.prodAssoc_apply, PMF.mem_support_pure_iff] at hy
        rw [hy]; exact ⟨hdesc, hkey, hsec, hsess⟩
      | serverEval _ =>
        simp only [oprfHybridHandle, hi, ↓reduceIte, runRO_bind, runRO_callRO F outBits κ C hi,
          runRO_pure, PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_apply,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
        rcases hy with ⟨⟨_, ro₁⟩, h1m, ⟨_, ro₂⟩, h2m, rfl⟩
        exact ⟨hdesc, hkey, (evalRandomOracle_secParam_eq _ _ _ h2m).trans
          ((evalRandomOracle_secParam_eq _ _ _ h1m).trans hsec), hsess⟩
    · have h1 : i = 1 := by omega
      subst h1
      cases x with
      | params | serverEval _ | allow | poll =>
        simp only [oprfHybridHandle, h0, hi, ↓reduceIte, runRO_pure, PMF.pure_map,
          Equiv.prodAssoc_apply, PMF.mem_support_pure_iff] at hy
        rw [hy]; exact ⟨hdesc, hkey, hsec, hsess⟩
      | eval _ =>
        cases hp : p.clientPending with
        | some _ =>
          simp only [oprfHybridHandle, h0, hi, hp, ↓reduceIte, runRO_pure, PMF.pure_map,
            Equiv.prodAssoc_apply, PMF.mem_support_pure_iff] at hy
          rw [hy]; exact ⟨hdesc, hkey, hsec, hsess⟩
        | none =>
          rcases p with ⟨pdesc, pkey, pallow, pused, presp, ppend, pready⟩
          dsimp only at hdesc hkey hp
          subst hdesc
          simp only [oprfHybridHandle, h0, hi, hp, ↓reduceIte, runRO_bind,
            runRO_callRO F outBits κ C hi, runRO_sample, runRO_pure, ProbComp.eval_uniform,
            PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_apply,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hy
          rcases hy with ⟨⟨_, ro₁⟩, h1m, r, -, rfl⟩
          exact ⟨rfl, hkey, (evalRandomOracle_secParam_eq _ _ _ h1m).trans hsec,
            fun _ hs => by cases hs; exact ⟨r, rfl⟩⟩

private theorem real_keep (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F))
    (st : OPRFProtoState F × RandomOracleState (OPRFROQuery F) OPRFROValue)
    (hst : RealInv F κ d k st) (y : OPRFExecSpec F q × _)
    (hy : y ∈ (oprfRealHandler F gen outBits κ C q st).support) : RealInv F κ d k y.2 := by
  rcases st with ⟨p, ro⟩
  rcases q with ⟨i, x⟩ | (⟨_, _⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · exact real_keep_inl F gen outBits κ C d k i x p ro hst y hy
  · rw [real_handle_eq, PMF.mem_support_pure_iff] at hy; rw [hy]; exact hst
  · have hdesc : p.desc = d := hst.1
    have hkey : p.key = k.val := hst.2.1
    have hsec : ro.secParam = κ := hst.2.2.1
    have hsess := hst.2.2.2
    rw [real_handle_eq] at hy
    cases netQ with
    | readParams | readBlinded | readResponse =>
      simp only [oprfHybridHandle, runRO_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hy
      rw [hy]; exact ⟨hdesc, hkey, hsec, hsess⟩
    | deliverToServer a =>
      dsimp only [oprfHybridHandle] at hy; split_ifs at hy <;> (
        simp only [runRO_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hy
        rw [hy]; exact ⟨hdesc, hkey, hsec, hsess⟩)
    | deliverToClient b =>
      cases hp : p.clientPending with
      | none =>
        simp only [oprfHybridHandle, hp, runRO_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hy
        rw [hy]; exact ⟨hdesc, hkey, hsec, hsess⟩
      | some sess =>
        by_cases hcond : (1 : Fin 2) ∉ C ∧
            (if (0 : Fin 2) ∈ C then true else p.serverResp == some b) = true ∧
            F.isElem (d, b) = true
        · simp only [oprfHybridHandle, hp, hdesc, hcond, not_false_eq_true, and_self, ↓reduceIte,
            runRO_bind, runRO_callRO F outBits κ C hcond.1, runRO_pure, PMF.map_bind,
            PMF.bind_map, PMF.pure_map, Function.comp_apply, PMF.mem_support_bind_iff,
            PMF.mem_support_pure_iff] at hy
          rcases hy with ⟨⟨_, ro₁⟩, h1m, rfl⟩
          exact ⟨rfl, hkey, (evalRandomOracle_secParam_eq _ _ _ h1m).trans hsec,
            fun _ hs => by cases hs⟩
        · simp only [oprfHybridHandle, hp, hdesc, hcond, ↓reduceIte, runRO_pure, PMF.pure_map,
            PMF.mem_support_pure_iff] at hy
          rw [hy]; exact ⟨hdesc, hkey, hsec, hsess⟩
  · rw [real_handle_eq] at hy
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, PMF.mem_support_map_iff] at hy
      rcases hy with ⟨⟨_, ro₁⟩, h1m, rfl⟩
      exact ⟨hst.1, hst.2.1, (evalRandomOracle_secParam_eq _ _ _ h1m).trans hst.2.2.1, hst.2.2.2⟩
    · simp only [hi, ↓reduceIte, PMF.mem_support_pure_iff] at hy; rw [hy]; exact hst
  · rw [real_handle_eq, PMF.mem_support_map_iff] at hy
    rcases hy with ⟨⟨_, ro₁⟩, h1m, rfl⟩
    exact ⟨hst.1, hst.2.1, (evalRandomOracle_secParam_eq _ _ _ h1m).trans hst.2.2.1, hst.2.2.2⟩

/-- **Universal function-table real execution equation:** for every corruption set `C`, adversary
`A`, environment `Z`, and `(κ, z)`, the real `oprfReal` execution equals sampling `d ← gen κ` and
uniform `k : ZMod (F.order d)` and running `realFnHandler`. -/
theorem eval_exec_oprfReal_eq_realFn (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (oprfReal F gen outBits) A C Z κ z).eval =
      (gen κ).eval.bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
          (ProbOracleComp.runWith (realFnHandler F outBits κ C d k)
            (absorbAdversary C A Z κ z) {}).map Prod.fst := by
  rw [exec_eq_exec_dummy, exec_dummyAdversary, SSP.eval_run_eq_runWith]
  change (((do
    let d ← gen κ; let k ← ProbComp.uniform (ZMod (F.order d))
    return ({ desc := d, key := k.val } : OPRFProtoState F)) >>= fun p =>
      (pure ({ secParam := κ } : RandomOracleState (OPRFROQuery F) OPRFROValue)) >>= fun ro =>
        pure (p, ro)).eval).bind
    (fun s : OPRFProtoState F × RandomOracleState (OPRFROQuery F) OPRFROValue =>
      (ProbOracleComp.runWith (oprfRealHandler F gen outBits κ C)
        (absorbAdversary C A Z κ z) s).map Prod.fst) = _
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.bind_bind, PMF.pure_bind]
  congr 1; funext d; congr 1; funext k
  have hstep : ∀ q st, RealInv F κ d k st →
      (oprfRealHandler F gen outBits κ C q st).map (fun (a, s') => (a, toRealFn F d s')) =
        realFnHandler F outBits κ C d k q (toRealFn F d st) := by
    intro q ⟨p, ro⟩ hst
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
    · exact real_step_inl F gen outBits κ C d k i x p ro hst
    · rw [real_handle_eq, PMF.pure_map]; rfl
    · exact real_step_net F gen outBits κ C d k netQ p ro hst
    · rw [real_handle_eq]
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte, PMF.map_comp, realFnHandler, toRealFn]
        rw [← evalRO_map_ofList F outBits κ roQ ro hst.2.2.1, PMF.map_comp]; rfl
      · simp only [hi, ↓reduceIte, PMF.pure_map, realFnHandler]
    · rw [real_handle_eq, PMF.map_comp, realFnHandler]
      dsimp only [toRealFn]
      rw [← evalRO_map_ofList F outBits κ roQ ro hst.2.2.1, PMF.map_comp]; rfl
  have hinit : toRealFn F d ({ desc := d, key := k.val }, { secParam := κ }) = {} := rfl
  rw [← hinit]
  exact ProbOracleComp.runWith_map_fst_of_invariant (oprfRealHandler F gen outBits κ C)
    (realFnHandler F outBits κ C d k) (toRealFn F d) (RealInv F κ d k)
    (fun q st hst _ st' hy => real_keep F gen outBits κ C d k q st hst (_, st') hy)
    hstep (absorbAdversary C A Z κ z) _ ⟨rfl, rfl, rfl, fun _ h => by cases h⟩

end Cslib.Crypto.Protocols.UC.OPRF
