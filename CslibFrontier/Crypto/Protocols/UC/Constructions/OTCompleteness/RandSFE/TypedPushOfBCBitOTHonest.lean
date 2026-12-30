/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushOfBCBitOT
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Honest Completion and Multi-Query Fuel Sharpness for `RandSFE/OfBCBitOT`

Complements `TypedPushOfBCBitOT.lean` with concrete honest-party pending-state and full-delivery
environments and exact multi-query fuel-threshold witnesses for `fsfeRandCircuitFamily` and
`randSFEProtocolOfBCBitOT` inside `UC.TypedPush.ucTypedPushSystem`.

General 1-query 4-vs-5 scheduler sharpness (`pushProbeEnv`,
`eval_run_typedPush_pushProbeEnv_four`, `eval_run_typedPush_pushProbeEnv_five`) is reused directly
from `CslibFrontier/Crypto/Protocols/UC/TypedPush/Concrete.lean` (registered separately as
`uc-typedpush-pullbridge-fuel-sharpness`). The witnesses proved here are construction-specific:

* `randSFEOfBCBitOT_honest_party_fuel_sharp`: exact `(4 * n)`-vs-`(4 * n + 1)` multi-query
  party-port threshold on `honestRandSFEEnv` for every `n : ℕ` (including `n = 0`).
* `randSFEOfBCBitOT_deliver_fuel_sharp`: exact `(8 * n)`-vs-`(8 * n + 1)` full-delivery threshold
  on `fsfeRandDeliverEnv` exercising tape sampling, `SFEBackdoor.deliver`, and
  `length_randCircuitEval` for every `n : ℕ` (including `n = 0`).

## Main definitions

In `Cslib.Crypto.Protocols.UC`:

* `honestRandSFEEnv`: honest `n`-party pending-state environment submitting inputs and checking that
  undelivered, unaborted polls return `none`.
* `fsfeRandDeliverEnv`: honest `n`-party delivery environment submitting inputs, issuing
  `SFEBackdoor.deliver i` via `dummyAdversary`, and checking that every delivered reply has length
  `wOut κ`.

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `eval_exec_fsfeRandCircuitFamily_typedPush_honest_pending`,
  `eval_exec_randSFEOfBCBitOT_typedPush_honest_pending_ge`,
  `randSFEOfBCBitOT_honest_party_fuel_sharp`: honest pending completion and party-port fuel
  sharpness.
* `eval_exec_fsfeRandCircuitFamily_typedPush_deliver_complete`,
  `randSFEOfBCBitOT_deliver_fuel_sharp`: full-delivery completion and fuel sharpness.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability
open scoped NNReal

/-- Honest `n`-party pending-state environment: submits `x i` for each party `i : Fin n`, polls
each party without adversary delivery or abort, and returns `true` iff every reply is `none` (no
premature output or abort). Makes `2 * n` party queries and `0` adversary queries. -/
@[expose] def honestRandSFEEnv {n : ℕ} {AdvQ AdvR : Type} (x : Fin n → List Bool) :
    Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR :=
  fun _ _ => do
    (List.finRange n).foldlM (fun _ i => queryParty i (.input (x i)) *> pure ()) ()
    (List.finRange n).foldlM (fun acc i => (acc && ·.isNone) <$> queryParty i .query) true

/-- Honest `n`-party delivery environment against `dummyAdversary`: submits `x i` for each party,
delivers every party's output via `SFEBackdoor.deliver i`, polls each party, and returns `true` iff
every reply is `some (.output o)` with `o.length = wOut κ`. Makes `3 * n` external queries (`2 * n`
party, `n` adversary). -/
@[expose] def fsfeRandDeliverEnv {n : ℕ} (wOut : ℕ → ℕ) (x : Fin n → List Bool) :
    Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (SFEBackdoor n))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) :=
  fun κ _ => do
    (List.finRange n).foldlM (fun _ i => queryParty i (.input (x i)) *> pure ()) ()
    (List.finRange n).foldlM (fun _ i => queryAdv (Sum.inr (.deliver i)) *> pure ()) ()
    (List.finRange n).foldlM (fun acc i => do
      let r ← queryParty i .query
      pure (acc && match r with
        | some (.output o) => decide (o.length = wOut κ)
        | _ => false)) true

private def envProg {n : ℕ} {In Out AdvQ AdvR : Type}
    (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (d : EnvDelivery (ucEnvSig n In Out AdvQ AdvR))
    (sE : Option (UCEnvCont n In Out AdvQ AdvR)) :
    ProbOracleComp (execSpec n In Out AdvQ AdvR) Bool :=
  match d, sE with
  | .start _, _ => Z κ z
  | .deliver ⟨.partyReply, r⟩, some ⟨.inl _, k⟩ => k r
  | .deliver ⟨.advReply, r⟩, some ⟨.inr _, k⟩ => k r
  | _, _ => pure false

private theorem eval_env_step {n : ℕ} {In Out AdvQ AdvR : Type}
    {Z : Environment n In Out AdvQ AdvR} {κ : ℕ} {z : List Bool}
    (d : EnvDelivery (ucEnvSig n In Out AdvQ AdvR))
    (sE : Option (UCEnvCont n In Out AdvQ AdvR))
    (p : ProbOracleComp (execSpec n In Out AdvQ AdvR) Bool)
    (out : EnvOutcome (ucEnvSig n In Out AdvQ AdvR))
    (sE' : Option (UCEnvCont n In Out AdvQ AdvR))
    (hp : envProg Z κ z d sE = p) (hd : ∀ z', d = .start z' → z' = z)
    (hne : p ≠ pure false)
    (hadv : ucEnvAction <$> advance p = pure (out, sE')) :
    (ucEnvComp Z κ).handle d sE = pure (out, sE') := by
  rcases d with z' | ⟨port, m⟩ | _
  · have hz := hd z' rfl
    subst hz
    change ucEnvAction <$> advance (Z κ z') = _
    rwa [show Z κ z' = p from hp]
  · cases port <;> rcases sE with _ | ⟨_ | _, cont⟩ <;> dsimp only [envProg, ucEnvComp] at hp ⊢
    all_goals first | (rw [hp]; exact hadv) | exact absurd hp.symm hne
  · dsimp only [envProg] at hp
    exact absurd hp.symm hne

private theorem eval_runFrom_party_round {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {π : Protocol n In Out NetQ NetR} {A : ExecAdversary n In Out NetQ NetR AdvQ AdvR}
    {C : Finset (Fin n)} {Z : Environment n In Out AdvQ AdvR} {κ : ℕ} {z : List Bool}
    (f : ℕ) (ts : SchedulerState (ucEnvSig n In Out AdvQ AdvR)
      (ucNodeSig n In Out NetQ NetR AdvQ AdvR))
    (d : EnvDelivery (ucEnvSig n In Out AdvQ AdvR))
    (sE : Option (UCEnvCont n In Out AdvQ AdvR))
    (sA : UCAdvState n In Out NetQ NetR AdvR (A κ C).State) (sP : (π κ C).State)
    (pq : Fin n × In) (k : Option Out → ProbOracleComp (execSpec n In Out AdvQ AdvR) Bool)
    (hp : ts.output = none) (ht : ts.token = .env d) (hh : ts.halted = ∅)
    (hpr : envProg Z κ z d sE = (queryParty (AdvQ := AdvQ) (AdvR := AdvR) pq.1 pq.2 >>= k))
    (hd : ∀ z', d = .start z' → z' = z) :
    let S := ucTypedPushSystem π A C Z κ
    let st := SystemState.mk (S := S) sE fun i => PushRole.casesOn i sA sP
    PMF.map (fun x => x.1.output) (TypedPush.runFrom S (f + 2) ts st).eval =
      (Machine.closeEval (((corruptRouter C (π κ C)).handle (.inl pq)).run sP)).bind fun y =>
        PMF.map (fun x => x.1.output)
          (TypedPush.runFrom S f
            { token := .env (.deliver ⟨.partyReply, y.1⟩), halted := ∅
              trace := ts.trace ++ [none, some .proto]
              wireLog := ts.wireLog ++ [TraceEntry.fromEnv PushEnvOut.partyQuery pq,
                TraceEntry.fromNode .proto PushProtoOut.partyReply y.1]
              output := ts.output }
            (SystemState.mk (S := S) (some ⟨.inl pq, k⟩) fun i => PushRole.casesOn i sA y.2)).eval
    := by
  intro S st
  have hE := eval_env_step d sE _ (.emit .partyQuery pq) (some ⟨.inl pq, k⟩) hpr hd
    (by intro h; dsimp only [queryParty, ProbOracleComp.query] at h; cases h) rfl
  have ho1 : (SchedulerState.stepEnv S.wiring ts (.emit .partyQuery pq)).output = none := hp
  have ht1 : (SchedulerState.stepEnv S.wiring ts (.emit .partyQuery pq)).token =
      .node .proto ⟨PushProtoIn.partyQuery, pq⟩ := rfl
  rw [runFrom_succ_env_of_pure S (f + 1) hp ht (show S.env.handle d st.env = _ from hE),
    runFrom_succ_node S f (i := .proto) (input := ⟨PushProtoIn.partyQuery, pq⟩)
      ho1 ht1 (by simp [SchedulerState.stepEnv, hh])]
  have hproto : ((S.comp .proto).handle ⟨PushProtoIn.partyQuery, pq⟩ sP).eval =
      (Machine.closeEval (((corruptRouter C (π κ C)).handle (.inl pq)).run sP)).map
        fun y => (.emit .partyReply y.1, y.2) := by
    dsimp only [S, ucTypedPushSystem, execSystem, ucProtoComp]
    rw [bind_pure_comp, ProbComp.eval_map]
    rfl
  rw [ProbComp.eval_bind, hproto]
  refine (PMF.map_bind _ _ _).trans ((PMF.bind_map _ _ _).trans ?_)
  refine congrArg (PMF.bind _) (funext fun y => ?_)
  have hst :
      ({ env := some ⟨.inl pq, k⟩, node := st.node } : SystemState S).updateNode .proto y.2 =
      SystemState.mk (S := S) (some ⟨.inl pq, k⟩) (fun i => PushRole.casesOn i sA y.2) :=
    congrArg (SystemState.mk (S := S) _) (funext fun | .adv => rfl | .proto => rfl)
  change PMF.map (fun x => x.1.output) (TypedPush.runFrom S f
    { token := .env (.deliver ⟨.partyReply, y.1⟩), halted := ts.halted
      trace := ts.trace ++ [none] ++ [some PushRole.proto]
      wireLog := ts.wireLog ++ [TraceEntry.fromEnv PushEnvOut.partyQuery pq] ++
        [TraceEntry.fromNode PushRole.proto PushProtoOut.partyReply y.1]
      output := ts.output }
    (({ env := some ⟨.inl pq, k⟩, node := st.node } : SystemState S).updateNode
      .proto y.2)).eval = _
  simp only [hh, List.append_assoc, List.cons_append, List.nil_append, hst]

private theorem eval_runFrom_inputs {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (x : Fin n → List Bool) (κ : ℕ) (hx : ∀ i, (x i).length = wIn κ) (z : List Bool)
    (L : List (Fin n)) (k)
    (sA : UCAdvState n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvR (A κ ∅).State)
    (sF : RandSFEFamilyState n) (f : ℕ) (out : PMF (Option Bool))
    (ts : SchedulerState _ _) (d : EnvDelivery _) (sE : Option _)
    (hp : ts.output = none) (ht : ts.token = .env d) (hh : ts.halted = ∅)
    (hd : ∀ z', d = .start z' → z' = z)
    (hprog : envProg Z κ z d sE =
      (L.foldlM (fun _ i => queryParty i (.input (x i)) *> pure ()) () >>= k))
    (hsec : sF.base.secParam = κ) (hab : sF.base.sfe.aborted = false)
    (hdel : ∀ j, sF.base.sfe.delivered j = false)
    (hrest : ∀ sF' d' sE' ts', ts'.output = none → ts'.token = .env d' → ts'.halted = ∅ →
      (∀ i ∈ L, (sF'.base.sfe.inputs i).isSome = true) →
      (∀ i, i ∉ L → sF'.base.sfe.inputs i = sF.base.sfe.inputs i) →
      sF'.base.secParam = κ → sF'.base.sfe.aborted = false →
      (∀ j, sF'.base.sfe.delivered j = false) →
      envProg Z κ z d' sE' = k () → (∀ z', d' = .start z' → z' = z) →
      PMF.map (fun y => y.1.output) (TypedPush.runFrom
        (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A ∅ Z κ)
        f ts' (SystemState.mk (S := ucTypedPushSystem _ A ∅ Z κ) sE'
          fun i => PushRole.casesOn i sA sF')).eval = out) :
    PMF.map (fun y => y.1.output) (TypedPush.runFrom
      (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A ∅ Z κ)
      (f + 2 * L.length) ts
      (SystemState.mk (S := ucTypedPushSystem _ A ∅ Z κ) sE
        fun i => PushRole.casesOn i sA sF)).eval = out := by
  induction L generalizing sF d sE ts with
  | nil =>
    exact hrest sF d sE ts hp ht hh (by simp) (fun _ _ => rfl) hsec hab hdel
      (by simpa using hprog) hd
  | cons i is ih =>
    rw [List.foldlM_cons] at hprog
    simp only [seqRight_eq, seq_eq_bind_map, map_eq_bind_pure_comp, Function.comp_def,
      bind_assoc, pure_bind, Function.const_apply, id_eq] at hprog
    rw [show f + 2 * (i :: is).length = (f + 2 * is.length) + 2 by simp [List.length_cons]; omega,
      eval_runFrom_party_round (π := (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol)
        (f + 2 * is.length) ts d sE sA sF (i, .input (x i)) _ hp ht hh hprog hd,
      corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty i)]
    let b := sF.base.submit wIn i (x i)
    obtain ⟨hi, hoth, hsb, habb, hdelb⟩ : (b.sfe.inputs i).isSome = true ∧
        (∀ j, j ≠ i → b.sfe.inputs j = sF.base.sfe.inputs j) ∧
        b.secParam = κ ∧ b.sfe.aborted = false ∧ ∀ j, b.sfe.delivered j = false := by
      dsimp only [b, SFEFamilyState.submit, SFEFamilyState.inputWith]
      rw [hsec, hx i]
      simp only [↓reduceIte, SFEState.input]
      split_ifs with hn
      · exact ⟨by simp [Function.update_self], fun j hj => by simp [Function.update_of_ne hj],
          trivial, hab, hdel⟩
      · exact ⟨Option.isSome_iff_ne_none.mpr (by simpa [Option.isNone_iff_eq_none] using hn),
          fun _ _ => rfl, trivial, hab, hdel⟩
    have hstep (r : List Bool) := ih { base := b, tape := r }
      { token := .env (.deliver ⟨.partyReply, none⟩), halted := ∅
        trace := ts.trace ++ [none, some .proto]
        wireLog := ts.wireLog ++ [TraceEntry.fromEnv PushEnvOut.partyQuery (i, .input (x i)),
          TraceEntry.fromNode .proto PushProtoOut.partyReply none]
        output := ts.output }
      (.deliver ⟨.partyReply, none⟩)
      (some ⟨.inl (i, .input (x i)), fun _ => is.foldlM
        (fun _ j => queryParty j (.input (x j)) *> pure ()) () >>= k⟩)
      hp rfl rfl (fun _ h => by cases h) rfl hsb habb hdelb
      (fun sF' d' sE' ts' hp' ht' hh' hmem hnot hsec' hab' hdel' hpr' hd' =>
        hrest sF' d' sE' ts' hp' ht' hh'
          (fun j hj => (List.mem_cons.mp hj).elim (fun he => by
            subst he
            exact (em (j ∈ is)).elim (hmem j) fun hji => (hnot j hji) ▸ hi) (hmem j))
          (fun j hj => (hnot j fun h => hj (List.mem_cons_of_mem i h)).trans
            (hoth j fun h => hj (h ▸ List.mem_cons_self)))
          hsec' hab' hdel' hpr' hd')
    dsimp only [IdealFunctionality.toProtocol, fsfeRandCircuitFamily, RandSFEFamilyState.input,
      RandSFEFamilyState.inputWith, StateT.run, Machine.closeEval]
    split_ifs
    · erw [Machine.closeProgram_sample, ProbComp.eval_map, PMF.bind_map]
      rw [← PMF.bind_const (BitString.uniformBits sF.tape.length).eval out]
      exact congrArg (PMF.bind _) (funext hstep)
    · erw [Machine.closeProgram_sample, ProbComp.eval_pure, PMF.pure_bind]
      exact hstep sF.tape

private theorem eval_runFrom_queries {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (L : List (Fin n)) (check : Option (SFEOutput (List Bool)) → Bool)
    (sA : UCAdvState n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvR (A κ ∅).State)
    (sF : RandSFEFamilyState n) (acc : Bool) (f : ℕ) (hf : f = 0 ∨ f = 1)
    (ts : SchedulerState _ _) (d : EnvDelivery _) (sE : Option _)
    (hp : ts.output = none) (ht : ts.token = .env d) (hh : ts.halted = ∅)
    (hd : ∀ z', d = .start z' → z' = z)
    (hprog : envProg Z κ z d sE =
      L.foldlM (fun a i => (a && check ·) <$> queryParty i .query) acc)
    (hcheck : ∀ i ∈ L, check (sF.base.sfe.partyOutput
      (randCircuitEval n (wIn κ) (wRand κ) (wOut κ) (C κ) sF.tape) i) = true)
    (hsec : sF.base.secParam = κ) (hacc : acc = true) :
    PMF.map (fun y => y.1.output) (TypedPush.runFrom
      (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A ∅ Z κ)
      (f + 2 * L.length) ts
      (SystemState.mk (S := ucTypedPushSystem _ A ∅ Z κ) sE
        fun i => PushRole.casesOn i sA sF)).eval =
      if f = 0 then PMF.pure none else PMF.pure (some true) := by
  induction L generalizing d sE ts with
  | nil =>
    rw [List.foldlM_nil] at hprog
    subst hacc
    rcases hf with rfl | rfl
    · simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, runFrom_zero, ProbComp.eval_pure,
        PMF.pure_map, hp, ↓reduceIte]
    · simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, ↓reduceIte, one_ne_zero]
      have hE := eval_env_step d sE (pure true) (.decide true) none hprog hd (by simp) rfl
      rw [runFrom_succ_env_of_pure _ 0 hp ht hE, runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
      rfl
  | cons i is ih =>
    rw [List.foldlM_cons, map_eq_bind_pure_comp, bind_assoc] at hprog
    rw [show f + 2 * (i :: is).length = (f + 2 * is.length) + 2 by
          simp only [List.length_cons]
          omega,
      eval_runFrom_party_round (π := (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol)
        (f + 2 * is.length) ts d sE sA sF (i, .query) _ hp ht hh hprog hd]
    let out := sF.base.sfe.partyOutput
      (randCircuitEval n (wIn κ) (wRand κ) (wOut κ) (C κ) sF.tape) i
    have hpr : Machine.closeEval
        ((corruptRouter ∅ ((fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol κ ∅)).handle
          (.inl (i, .query)) |>.run sF) = PMF.pure (out, sF) := by
      rw [corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty i)]
      dsimp only [IdealFunctionality.toProtocol, fsfeRandCircuitFamily, RandSFEFamilyState.input,
        RandSFEFamilyState.inputWith, StateT.run, Machine.closeEval, out]
      rw [hsec]
      erw [Machine.closeProgram_sample, ProbComp.eval_pure]
      rfl
    rw [hpr]
    erw [PMF.pure_bind]
    exact ih _ (.deliver ⟨.partyReply, out⟩) _ hp rfl rfl
      (fun _ h => by cases h)
      (by simp only [envProg, pure_bind, hacc, Bool.true_and, Function.comp_apply,
            show check out = true from hcheck i List.mem_cons_self])
      (fun j hj => hcheck j (List.mem_cons_of_mem i hj))

private theorem eval_runFrom_delivers {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {κ : ℕ} {z : List Bool} {Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) _ _}
    (L : List (Fin n)) {k} (sF : RandSFEFamilyState n) {f : ℕ} {out : PMF (Option Bool)}
    (ts : SchedulerState _ _) {d : EnvDelivery _} {sE : Option _} (hp : ts.output = none)
    (ht : ts.token = .env d) (hh : ts.halted = ∅) (hd : ∀ z', d = .start z' → z' = z)
    (hall : sF.base.sfe.allSubmitted = true) (hab : sF.base.sfe.aborted = false)
    (hprog : envProg Z κ z d sE =
      (L.foldlM (fun _ i => queryAdv (.inr (.deliver i)) *> pure ()) () >>= k))
    (hrest : ∀ d' sE' ts', ts'.output = none → ts'.token = .env d' → ts'.halted = ∅ →
      envProg Z κ z d' sE' = k () → (∀ z', d' = .start z' → z' = z) →
      PMF.map (fun y => y.1.output) (TypedPush.runFrom
        (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
          (dummyAdversary n _ _) ∅ Z κ) f ts' ⟨sE', fun i => PushRole.casesOn i (.idle PUnit.unit)
          { sF with base := { sF.base with sfe := { sF.base.sfe with
            delivered := fun j => sF.base.sfe.delivered j || decide (j ∈ L) } } }⟩).eval = out) :
    PMF.map (fun y => y.1.output) (TypedPush.runFrom
      (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (dummyAdversary n _ _) ∅ Z κ) (f + 4 * L.length) ts
      ⟨sE, fun i => PushRole.casesOn i (.idle PUnit.unit) sF⟩).eval = out := by
  let S := ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
    (dummyAdversary n _ _) ∅ Z κ
  induction L generalizing sF d sE ts with
  | nil => simpa [show (fun j => sF.base.sfe.delivered j || decide (j ∈ ([] : List (Fin n)))) =
      sF.base.sfe.delivered from funext fun _ => by simp] using
      hrest d sE ts hp ht hh (by simpa using hprog) hd
  | cons i is ih =>
    rw [List.foldlM_cons] at hprog
    simp only [seqRight_eq, seq_eq_bind_map, map_eq_bind_pure_comp, Function.comp_def,
      bind_assoc, pure_bind, Function.const_apply, id_eq] at hprog
    let sF1 : RandSFEFamilyState n := { sF with base := { sF.base with sfe :=
      { sF.base.sfe with delivered := Function.update sF.base.sfe.delivered i true } } }
    let wA : (S.comp .adv).State := UCAdvState.waiting fun u => pure (u, PUnit.unit)
    let ts1 := SchedulerState.stepEnv S.wiring ts (.emit .advQuery (.inr (.deliver i)))
    let ts2 := SchedulerState.stepNode S.wiring .adv ts1 (.emit .netQuery (.inr (.deliver i)))
    let ts3 := SchedulerState.stepNode S.wiring .proto ts2 (.emit .netReply (.inr .ack))
    let st0 : SystemState S := ⟨some ⟨.inr (.inr (.deliver i)), fun _ =>
      is.foldlM (fun _ j => queryAdv (.inr (.deliver j)) *> pure ()) () >>= k⟩,
      fun j => PushRole.casesOn j (.idle PUnit.unit) sF⟩
    have hproto : ((S.comp .proto).handle ⟨PushProtoIn.netQuery, .inr (.deliver i)⟩
        ((st0.updateNode .adv wA).node .proto)).eval =
        PMF.pure (.emit .netReply (.inr .ack), sF1) := by
      dsimp only [S, st0, ucTypedPushSystem, execSystem, ucProtoComp, SystemState.updateNode,
        Function.update]
      simp only [reduceCtorEq, ↓reduceDIte, bind_pure_comp, ProbComp.eval_map]
      rw [corruptRouter_handle_inr_inr]
      dsimp only [IdealFunctionality.toProtocol, fsfeRandCircuitFamily, sF1,
        RandSFEFamilyState.backdoor, SFEFamilyState.backdoor, SFEState.backdoor, StateT.run,
        Functor.map, StateT.map]
      simp only [hall, hab, Bool.true_and, Bool.not_false, ↓reduceIte]
      erw [Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_map]
    rw [show f + 4 * (i :: is).length = (f + 4 * is.length) + 4 by rw [List.length_cons]; omega,
      runFrom_succ_env_of_pure S _ hp ht (show S.env.handle d (SystemState.env ⟨sE, _⟩) = _ from
        eval_env_step d sE _ (.emit .advQuery (.inr (.deliver i))) st0.env hprog hd
          (by intro h; cases h) rfl),
      runFrom_succ_node_of_pure S _ (ts := ts1) (i := .adv) hp rfl (by simp [ts1, hh]) rfl,
      runFrom_succ_node S _ (ts := ts2) (i := .proto) hp rfl (by simp [ts2, ts1, hh]),
      ProbComp.eval_bind]
    erw [hproto, PMF.pure_bind, runFrom_succ_node_of_pure S _ (ts := ts3) (i := .adv) hp rfl
      (by simp [ts3, ts2, ts1, hh]) rfl]
    refine Eq.trans (congrArg (fun st => PMF.map (fun y => y.1.output)
      (TypedPush.runFrom S _ _ st).eval) ?_)
      (ih sF1 (SchedulerState.stepNode S.wiring .adv ts3 (.emit .advReply (.inr .ack)))
        (d := .deliver ⟨.advReply, .inr .ack⟩) (sE := st0.env) hp rfl (by simp [ts3, ts2, ts1, hh])
        (fun _ h => by cases h) hall hab rfl fun d' sE' ts'' hp'' ht'' hh'' hpr' hd' =>
          by simpa only [sF1, show (fun j => sF1.base.sfe.delivered j || decide (j ∈ is)) =
            (fun j => sF.base.sfe.delivered j || decide (j ∈ i :: is)) from
            funext fun j => by by_cases hj : j = i <;> simp [sF1, hj]] using
            hrest d' sE' ts'' hp'' ht'' hh'' hpr' hd')
    exact congrArg (SystemState.mk (S := S) st0.env)
      (funext fun | PushRole.adv => rfl | PushRole.proto => rfl)

private theorem eval_run_fsfeRand_init {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR)
    (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (fuel : ℕ) (out : Option Bool)
    (hgo : ∀ sA, PMF.map (fun y => y.1.output) (TypedPush.runFrom
      (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol A ∅ Z κ) fuel
      (SchedulerState.initial z)
      (SystemState.mk (S := ucTypedPushSystem _ A ∅ Z κ) none
        fun i => PushRole.casesOn i (.idle sA)
          { base := { secParam := κ }, tape := List.replicate (wRand κ) false })).eval =
        PMF.pure out) :
    (TypedPush.run (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
      A ∅ Z κ) z fuel).eval = PMF.pure out := by
  rw [TypedPush.eval_run]
  refine PMF.bind_eq_pure_of_forall_mem_support fun st hst => ?_
  rw [eval_init_ucTypedPushSystem] at hst
  supp_cases hst with ⟨sA, -, sP, hsP, rfl⟩
  dsimp only [fsfeRandCircuitFamily, IdealFunctionality.toProtocol] at hsP
  rw [ProbComp.eval_pure, PMF.support_pure] at hsP
  subst hsP
  exact hgo sA

private theorem eval_run_honestRandSFE_aux {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR)
    (x : Fin n → List Bool) (κ : ℕ) (hx : ∀ i, (x i).length = wIn κ)
    (z : List Bool) (f : ℕ) (hf : f = 0 ∨ f = 1) :
    (TypedPush.run (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        A ∅ (honestRandSFEEnv x) κ) z (f + 4 * n)).eval =
      PMF.pure (if f = 0 then none else some true) := by
  refine eval_run_fsfeRand_init wIn wRand wOut C A (honestRandSFEEnv x) κ z _ _ fun sA => ?_
  rw [show f + 4 * n = (f + 2 * (List.finRange n).length) + 2 * (List.finRange n).length by
    simp only [List.length_finRange]
    omega]
  refine (eval_runFrom_inputs wIn wRand wOut C A (honestRandSFEEnv x) x κ hx z (List.finRange n)
    _ (.idle sA) _ (f + 2 * (List.finRange n).length) _ (SchedulerState.initial z) (.start z)
    none rfl rfl rfl (fun _ h => by cases h; rfl) rfl rfl rfl (fun _ => rfl)
    fun sF' d' sE' ts' hp' ht' hh' _ _ hsec hab' hdel' hpr' hd' =>
      eval_runFrom_queries wIn wRand wOut C A (honestRandSFEEnv x) κ z (List.finRange n)
        Option.isNone (.idle sA) sF' true f hf ts' d' sE' hp' ht' hh' hd' hpr'
        (fun i _ => by simp [SFEState.partyOutput, hdel' i, hab']) hsec rfl).trans ?_
  rcases hf with rfl | rfl <;> rfl

private theorem eval_run_fsfeRandDeliver_aux {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (x : Fin n → List Bool) (κ : ℕ) (hx : ∀ i, (x i).length = wIn κ) (z : List Bool) (f : ℕ)
    (hf : f = 0 ∨ f = 1) :
    (TypedPush.run (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (dummyAdversary n _ _) ∅ (fsfeRandDeliverEnv wOut x) κ) z (f + 8 * n)).eval =
      PMF.pure (if f = 0 then none else some true) :=
  eval_run_fsfeRand_init wIn wRand wOut C (dummyAdversary n _ _) (fsfeRandDeliverEnv wOut x) κ z
    _ _ fun sA => by
      rw [show f + 8 * n = ((f + 2 * (List.finRange n).length) + 4 * (List.finRange n).length) +
        2 * (List.finRange n).length by rw [List.length_finRange]; omega]
      exact (eval_runFrom_inputs wIn wRand wOut C (dummyAdversary n _ _) (fsfeRandDeliverEnv wOut x)
        x κ hx z (List.finRange n) _ (.idle sA) _ _ _ (SchedulerState.initial z) (.start z) none
        rfl rfl rfl (fun _ h => by cases h; rfl) rfl rfl rfl (fun _ => rfl)
        fun sF' d' sE' ts' hp' ht' hh' hmem _ hsec hab' _ hpr' hd' =>
          eval_runFrom_delivers wIn wRand wOut C (List.finRange n) sF' ts' hp' ht' hh' hd'
            ((SFEState.allSubmitted_eq_true _).mpr fun i => hmem i (List.mem_finRange i)) hab' hpr'
            fun d'' sE'' ts'' hp'' ht'' hh'' hpr'' hd'' =>
              eval_runFrom_queries wIn wRand wOut C (dummyAdversary n _ _)
                (fsfeRandDeliverEnv wOut x) κ z (List.finRange n)
                (fun | some (.output o) => decide (o.length = wOut κ) | _ => false) (.idle sA) _
                true f hf ts'' d'' sE'' hp'' ht'' hh'' hd'' hpr''
                (fun i _ => by simp [SFEState.partyOutput, List.mem_finRange, SFEState.eval?, hmem,
                  length_randCircuitEval]) hsec rfl).trans (by rcases hf with rfl | rfl <;> rfl)

private theorem eval_exec_pure_true_of_run {Node : Type} [DecidableEq Node] [FinEnum Node]
    {eSig : PortSig} {nSig : Node → PortSig} {S : TypedSystem eSig nSig}
    {z : List Bool} {f₀ fuel : ℕ} (hf : f₀ ≤ fuel)
    (hbase : (TypedPush.run S z f₀).eval = PMF.pure (some true)) :
    (TypedPush.exec S z fuel).eval = PMF.pure true := by
  have h1 : (TypedPush.run S z fuel).eval (some true) = 1 :=
    le_antisymm (PMF.coe_le_one _ _)
      ((by simp [hbase] : (1 : ENNReal) = (TypedPush.run S z f₀).eval (some true)).trans_le
        (eval_run_some_mono S z hf true))
  have hpure : (TypedPush.run S z fuel).eval = PMF.pure (some true) :=
    PMF.ext fun b => by
      have hsum : (TypedPush.run S z fuel).eval none +
          ((TypedPush.run S z fuel).eval (some true) +
            (TypedPush.run S z fuel).eval (some false)) = 1 := by
        simpa [tsum_fintype] using (PMF.hasSum_coe_one (TypedPush.run S z fuel).eval).tsum_eq
      rw [h1, add_left_comm, ← add_assoc] at hsum
      have hz : (TypedPush.run S z fuel).eval none +
          (TypedPush.run S z fuel).eval (some false) = 0 :=
        (ENNReal.add_right_inj ENNReal.one_ne_top).mp
          (by simpa [add_comm, add_left_comm, add_assoc] using hsum)
      rcases add_eq_zero.mp hz with ⟨hn, hf0⟩
      cases b with
      | none => simp [hn]
      | some v => cases v <;> simp [h1, hf0]
  rw [TypedPush.eval_exec, hpure, PMF.pure_map]
  rfl

/-- Honest pending-state completion of `fsfeRandCircuitFamily` inside `ucTypedPushSystem` at
`Cset = ∅`: `honestRandSFEEnv` succeeds with probability `1` at `fuel = 4 * n + 1` (equal to
`ucPullBridgeFuel (2 * n) 0`) for every adversary `A` and valid inputs `x`. -/
theorem eval_exec_fsfeRandCircuitFamily_typedPush_honest_pending {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR)
    (x : Fin n → List Bool) (κ : ℕ) (hx : ∀ i, (x i).length = wIn κ)
    (z : List Bool) {fuel : ℕ} (hf : ucPullBridgeFuel (2 * n) 0 ≤ fuel) :
    (TypedPush.exec (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        A ∅ (honestRandSFEEnv x) κ) z fuel).eval = PMF.pure true :=
  eval_exec_pure_true_of_run
    (show 1 + 4 * n ≤ fuel by dsimp only [ucPullBridgeFuel] at hf; omega)
    (by simpa using eval_run_honestRandSFE_aux wIn wRand wOut C A x κ hx z 1 (.inr rfl))

/-- Exact `(4 * n)`-vs-`(4 * n + 1)` multi-query party-port fuel sharpness of
`fsfeRandCircuitFamily` on `honestRandSFEEnv` (`Cset = ∅`, every `n : ℕ` including `n = 0`). -/
theorem randSFEOfBCBitOT_honest_party_fuel_sharp {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) AdvQ AdvR)
    (x : Fin n → List Bool) (κ : ℕ) (hx : ∀ i, (x i).length = wIn κ) (z : List Bool) :
    typedPushTimeoutGame (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        A ∅ (honestRandSFEEnv x) κ) z (4 * n) true = 1 ∧
      typedPushTimeoutGame (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        A ∅ (honestRandSFEEnv x) κ) z (4 * n + 1) true = 0 ∧
      Game.advantage
        (typedPushGame (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
          A ∅ (honestRandSFEEnv x) κ) z (4 * n))
        (typedPushGame (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
          A ∅ (honestRandSFEEnv x) κ) z (4 * n + 1)) = 1 := by
  have h0 := eval_run_honestRandSFE_aux wIn wRand wOut C A x κ hx z 0 (.inl rfl)
  have h1 := eval_run_honestRandSFE_aux wIn wRand wOut C A x κ hx z 1 (.inr rfl)
  simp only [Nat.zero_add, ↓reduceIte] at h0
  simp only [one_ne_zero, ↓reduceIte, show 1 + 4 * n = 4 * n + 1 by omega] at h1
  exact ⟨by simp [eval_typedPushTimeoutGame_true, h0], by simp [eval_typedPushTimeoutGame_true, h1],
    by simp [typedPushGame, TypedPush.eval_exec, h0, h1, Game.advantage, Game.succProbability]⟩

/-- Full-delivery completion of `fsfeRandCircuitFamily` inside `ucTypedPushSystem` against
`dummyAdversary` at `Cset = ∅`: `fsfeRandDeliverEnv` observes every output word of exact width
`wOut κ` with probability `1` once `8 * n + 1 ≤ fuel`. -/
theorem eval_exec_fsfeRandCircuitFamily_typedPush_deliver_complete {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (x : Fin n → List Bool) (κ : ℕ) (hx : ∀ i, (x i).length = wIn κ)
    (z : List Bool) {fuel : ℕ} (hf : 8 * n + 1 ≤ fuel) :
    (TypedPush.exec (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (dummyAdversary n _ _) ∅ (fsfeRandDeliverEnv wOut x) κ) z fuel).eval = PMF.pure true :=
  eval_exec_pure_true_of_run (show 1 + 8 * n ≤ fuel by omega)
    (by simpa using eval_run_fsfeRandDeliver_aux wIn wRand wOut C x κ hx z 1 (.inr rfl))

/-- Exact `(8 * n)`-vs-`(8 * n + 1)` full-delivery fuel sharpness of `fsfeRandCircuitFamily` on
`fsfeRandDeliverEnv` (`Cset = ∅`, every `n : ℕ` including `n = 0`), exercising tape sampling,
`SFEBackdoor.deliver`, and `length_randCircuitEval`. -/
theorem randSFEOfBCBitOT_deliver_fuel_sharp {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (x : Fin n → List Bool) (κ : ℕ) (hx : ∀ i, (x i).length = wIn κ) (z : List Bool) :
    typedPushTimeoutGame (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (dummyAdversary n _ _) ∅ (fsfeRandDeliverEnv wOut x) κ) z (8 * n) true = 1 ∧
      typedPushTimeoutGame (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
        (dummyAdversary n _ _) ∅ (fsfeRandDeliverEnv wOut x) κ) z (8 * n + 1) true = 0 ∧
      Game.advantage
        (typedPushGame (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
          (dummyAdversary n _ _) ∅ (fsfeRandDeliverEnv wOut x) κ) z (8 * n))
        (typedPushGame (ucTypedPushSystem (fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol
          (dummyAdversary n _ _) ∅ (fsfeRandDeliverEnv wOut x) κ) z (8 * n + 1)) = 1 := by
  have h0 := eval_run_fsfeRandDeliver_aux wIn wRand wOut C x κ hx z 0 (.inl rfl)
  have h1 := eval_run_fsfeRandDeliver_aux wIn wRand wOut C x κ hx z 1 (.inr rfl)
  simp only [Nat.zero_add, ↓reduceIte] at h0
  simp only [one_ne_zero, ↓reduceIte, show 1 + 8 * n = 8 * n + 1 by omega] at h1
  exact ⟨by simp [eval_typedPushTimeoutGame_true, h0], by simp [eval_typedPushTimeoutGame_true, h1],
    by simp [typedPushGame, TypedPush.eval_exec, h0, h1, Game.advantage, Game.succProbability]⟩

private theorem one_sub_le_of_adv_pure_true {p : PMF Bool} {err : ℝ≥0}
    (hadv : Game.advantage p (PMF.pure true) ≤ err) :
    (1 : ℝ) - (err : ℝ) ≤ (p true).toReal := by
  have hle : Game.succProbability p ≤ Game.succProbability (PMF.pure true) := by
    change (p true).toNNReal ≤ ((PMF.pure true) true).toNNReal
    rw [PMF.pure_apply_self]
    exact ENNReal.toNNReal_mono ENNReal.one_ne_top (PMF.coe_le_one p true)
  rw [Game.advantage_comm, Game.advantage_eq_tsub_of_le hle] at hadv
  have hcoe : ((Game.succProbability (PMF.pure true) - Game.succProbability p : ℝ≥0) : ℝ) ≤
      (err : ℝ) := NNReal.coe_le_coe.mpr hadv
  rw [NNReal.coe_sub hle] at hcoe
  have h1 : (Game.succProbability (PMF.pure true) : ℝ) = 1 := by
    simp [Game.succProbability]
  have h2 : (Game.succProbability p : ℝ) = (p true).toReal := rfl
  rw [h1, h2] at hcoe
  linarith only [hcoe]

/-- Real-world honest pending-state lower bound for `randSFEProtocolOfBCBitOT` at `Cset = ∅`:
`honestRandSFEEnv` accepts with probability at least `1 - pairCount n * mulExtCap * 2⁻¹ ^ κ`
(and exactly `1` when `n ≤ 1`). -/
theorem eval_exec_randSFEOfBCBitOT_typedPush_honest_pending_ge {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (x : Fin n → List Bool) (κ : ℕ) (hx : ∀ i, (x i).length = wIn κ)
    (z : List Bool) {fuelR : ℕ} (hfuelR : ucPullBridgeFuel (2 * n) 1 ≤ fuelR) :
    (1 : ℝ) - ((pairCount n : ℝ≥0) *
        ((mulExtCap (authGMWPairCap (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit n wIn wRand wOut C))) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) : ℝ≥0) ≤
      ((TypedPush.exec (ucTypedPushSystem (randSFEProtocolOfBCBitOT n wIn wRand wOut C)
        (dummyAdversary n _ _) ∅ (honestRandSFEEnv x) κ) z fuelR).eval true).toReal := by
  let AQ := RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfBCBitOTNetQ n)
  let AR := RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBCBitOTNetR n)
  let Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AQ AR := honestRandSFEEnv x
  have hZb : ProbOracleComp.IsQueryBounded (Z κ z) (2 * n) := by
    have hfold {α : Type} (L : List (Fin n)) (init : α)
        (step : α → Fin n → ProbOracleComp (execSpec n (SFEInput (List Bool))
          (SFEOutput (List Bool)) AQ AR) α)
        (hstep : ∀ a i, ProbOracleComp.IsQueryBounded (step a i) 1) :
        ProbOracleComp.IsQueryBounded (L.foldlM step init) L.length := by
      induction L generalizing init with
      | nil => exact OracleComp.IsCostBounded.pure init 0
      | cons i is ih =>
        simp only [List.foldlM_cons, List.length_cons]
        exact ((hstep init i).bind fun a => ih a).mono (by omega)
    dsimp only [Z, honestRandSFEEnv]
    refine ((hfold (List.finRange n) () _ fun _ i =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        OracleComp.IsCostBounded.pure () 0).bind fun _ =>
      hfold (List.finRange n) true _ fun acc i =>
        (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (ProbOracleComp.IsQueryBounded.query _)).mono ?_
    simp only [List.length_finRange]
    omega
  have hadv := advantage_randSFEOfBCBitOT_typedPush_le_of_empty n wIn wRand wOut C
    (dummyAdversary n _ _) (honestRandSFEEnv x) κ z hZb (Machine.isExtQueryBounded_id _)
    hfuelR le_rfl
  have hid := eval_exec_fsfeRandCircuitFamily_typedPush_honest_pending wIn wRand wOut C
    (compSim (randSFESimOfBCBitOT n wIn wRand wOut C) (dummyAdversary n _ _)) x κ hx z
    (fuel := ucPullBridgeFuel (2 * n) (1 * randSFESimOfBCBitOTExtBudget n))
    (Nat.add_le_add_right (Nat.mul_le_mul_left (2 * (2 * n))
      (Nat.add_le_add_right (Nat.zero_le _) 1)) 1)
  rw [hid] at hadv
  exact one_sub_le_of_adv_pure_true hadv

/-! ### Closed non-vacuous sanity check -/

private example :
    Game.advantage
      (typedPushGame (ucTypedPushSystem
        (fsfeRandCircuitFamily 2 (fun _ => 1) (fun _ => 1) (fun _ => 1)
          (fun _ => Circuit.wiring Boolean.signature (fun _ => ⟨0, by decide⟩))).toProtocol
        (dummyAdversary 2 (RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
          (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2)))
        ∅ (honestRandSFEEnv (fun _ => [false])) 0) [] (4 * 2))
      (typedPushGame (ucTypedPushSystem
        (fsfeRandCircuitFamily 2 (fun _ => 1) (fun _ => 1) (fun _ => 1)
          (fun _ => Circuit.wiring Boolean.signature (fun _ => ⟨0, by decide⟩))).toProtocol
        (dummyAdversary 2 (RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
          (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2)))
        ∅ (honestRandSFEEnv (fun _ => [false])) 0) [] (4 * 2 + 1)) = 1 :=
  let ⟨_, _, h⟩ := randSFEOfBCBitOT_honest_party_fuel_sharp (n := 2) (fun _ => 1) (fun _ => 1)
    (fun _ => 1) (fun _ => Circuit.wiring Boolean.signature (fun _ => ⟨0, by decide⟩))
    (dummyAdversary 2 _ _) (fun _ => [false]) 0 (fun _ => rfl) []
  h

private example :
    Game.advantage
      (typedPushGame (ucTypedPushSystem
        (fsfeRandCircuitFamily 2 (fun _ => 1) (fun _ => 1) (fun _ => 1)
          (fun _ => Circuit.wiring Boolean.signature (fun _ => ⟨0, by decide⟩))).toProtocol
        (dummyAdversary 2 (RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
          (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2)))
        ∅ (fsfeRandDeliverEnv (fun _ => 1) (fun _ => [false])) 0) [] (8 * 2))
      (typedPushGame (ucTypedPushSystem
        (fsfeRandCircuitFamily 2 (fun _ => 1) (fun _ => 1) (fun _ => 1)
          (fun _ => Circuit.wiring Boolean.signature (fun _ => ⟨0, by decide⟩))).toProtocol
        (dummyAdversary 2 (RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
          (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2)))
        ∅ (fsfeRandDeliverEnv (fun _ => 1) (fun _ => [false])) 0) [] (8 * 2 + 1)) = 1 :=
  let ⟨_, _, h⟩ := randSFEOfBCBitOT_deliver_fuel_sharp (n := 2) (fun _ => 1) (fun _ => 1)
    (fun _ => 1) (fun _ => Circuit.wiring Boolean.signature (fun _ => ⟨0, by decide⟩))
    (fun _ => [false]) 0 (fun _ => rfl) []
  h

end Cslib.Crypto.Protocols.UC
