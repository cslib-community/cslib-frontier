/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Defs
public import CslibFrontier.Crypto.Protocols.SSP.ParFinLazy
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Corrupted
import CslibFrontier.Probability.PMF.Bind

/-!
# Handler reductions and exact corrupted-session simulation for multi-session DHKE

This module establishes:

1. Reusable `SSP.parFinLazy` discard-query invariance
   (`eval_runFrom_parFinLazy_discard_query`) for read-only lazily initialized unit-session
   machines `M₀ : Machine OracleSpec.empty (fun _ : Unit => α)`.
2. Closed one-step handler equations for `dhMultiRealMachine` and `dhMultiIdealMachine`.
3. Exact `0`-error simulation whenever at least one party is corrupted (`C.Nonempty`):
   `Cslib.Crypto.Protocols.UC.eval_exec_dhMulti_eq_of_nonempty`, showing that for every
   nonempty static corruption set `C : Finset (Fin 2)` (`{0}`, `{1}`, or `{0, 1}`), every
   adversary `A`, every environment `Z`, and every `(κ, aux)`, `dhMultiReal` and
   `(fkeGroupMulti F gen SID).toProtocol` with `compSim (dhMultiSim F SID) A` have identical
   output distributions.

## Main definitions

* `Cslib.Crypto.Protocols.UC.dhMultiRealMachine`,
  `Cslib.Crypto.Protocols.UC.dhMultiIdealMachine`: closed real and ideal multi-session execution
  machines for the dummy adversary.
* `Cslib.Crypto.Protocols.UC.dhMultiRealKeyStep`,
  `Cslib.Crypto.Protocols.UC.dhMultiIdealDuplexStep`: deterministic one-step transitions once the
  target session's reduced `DhExps` is resolved.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_runFrom_parFinLazy_discard_query`: inserting a discarded query
  `(sid, ())` to a read-only lazy `parFinLazy` resource preserves output distributions.
* `Cslib.Crypto.Protocols.UC.eval_exec_dhMulti_eq_of_nonempty`: exact `PMF` equality between real
  and ideal multi-session executions whenever `C.Nonempty`.

## References

* R. Canetti, H. Krawczyk, *Universally Composable Notions of Key Exchange and Secure Channels*,
  2002.
* [R. Canetti, *Universally Composable Security*][Canetti2020].
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Discarded-query invariance for read-only lazy `parFinLazy` resources -/

private theorem closeEval_parFinLazy_handler_coin {SID α : Type} [DecidableEq SID]
    (M₀ : Machine OracleSpec.empty (fun _ : Unit => α)) (k : ℕ)
    (s : (sid : SID) → Option M₀.State) :
    Machine.closeEval
        (((SSP.parFinLazy fun _ : SID => M₀).handler (.inl k)).run s) =
      (ProbComp.unifFin k).eval.bind fun a => PMF.pure (a, s) := by
  change Machine.closeEval
    ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run s) = _
  rw [StateT.run_lift, Machine.closeEval_bind, Machine.closeEval_sample]
  rfl

private theorem closeEval_parFinLazy_handle_unit_some {SID α : Type} [DecidableEq SID]
    {M₀ : Machine OracleSpec.empty (fun _ : Unit => α)}
    (read : M₀.State → α)
    (hdet : ∀ st : M₀.State, M₀.handle () st = pure (read st, st))
    (sid : SID) (s : (sid : SID) → Option M₀.State) (st : M₀.State) (hs : s sid = some st) :
    Machine.closeEval (((SSP.parFinLazy fun _ : SID => M₀).handle (sid, ())).run s) =
      PMF.pure (read st, Function.update s sid (some st)) := by
  dsimp only [SSP.parFinLazy, StateT.run]
  rw [hs]
  simp [hdet st]

private theorem closeEval_parFinLazy_handle_unit_none {SID α : Type} [DecidableEq SID]
    {M₀ : Machine OracleSpec.empty (fun _ : Unit => α)}
    (read : M₀.State → α)
    (hdet : ∀ st : M₀.State, M₀.handle () st = pure (read st, st))
    (sid : SID) (s : (sid : SID) → Option M₀.State) (hs : s sid = none) :
    Machine.closeEval (((SSP.parFinLazy fun _ : SID => M₀).handle (sid, ())).run s) =
      M₀.init.eval.map fun st => (read st, Function.update s sid (some st)) := by
  dsimp only [SSP.parFinLazy, StateT.run]
  rw [hs]
  simp [hdet]

private theorem parFinLazy_discard_query_coin {SID α β : Type} [DecidableEq SID]
    {M₀ : Machine OracleSpec.empty (fun _ : Unit => α)}
    (read : M₀.State → α)
    (hdet : ∀ st : M₀.State, M₀.handle () st = pure (read st, st))
    (sid : SID) (s : (sid : SID) → Option M₀.State) (hs : s sid = none) (m : ℕ)
    (k : Fin (m + 1) → ProbOracleComp (SSP.dynSessionSpec SID (fun _ => α)) β)
    (ih : ∀ c (s' : (sid : SID) → Option M₀.State),
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
        (ProbOracleComp.query (sid, ()) >>= fun _ => k c) s')).map Prod.fst =
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom (k c) s')).map Prod.fst) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
      (ProbOracleComp.query (sid, ()) >>= fun _ =>
        (OracleComp.query (Sum.inl m) >>= k)) s)).map Prod.fst =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
      (OracleComp.query (Sum.inl m) >>= k) s)).map Prod.fst := by
  have hq := closeEval_parFinLazy_handle_unit_none read hdet sid s hs
  have hstep : ∀ s1 : (sid : SID) → Option M₀.State,
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
        (OracleComp.query (Sum.inl m) >>= k) s1)).map Prod.fst =
      (ProbComp.unifFin m).eval.bind fun c =>
        (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom (k c) s1)).map Prod.fst :=
    fun s1 => by
      erw [Machine.runFrom_bind, Machine.runFrom_call, Machine.closeEval_bind,
        closeEval_parFinLazy_handler_coin, PMF.map_bind, PMF.bind_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
      erw [PMF.pure_bind]
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, PMF.map_bind, hq,
    PMF.bind_map]
  calc
    M₀.init.eval.bind ((fun a => PMF.map Prod.fst
        (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
          (OracleComp.query (Sum.inl m) >>= k) a.2))) ∘
        fun st => (read st, Function.update s sid (some st))) =
      M₀.init.eval.bind fun st => (ProbComp.unifFin m).eval.bind fun c =>
        PMF.map Prod.fst (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
          (k c) (Function.update s sid (some st)))) :=
      congrArg M₀.init.eval.bind (funext fun st => hstep (Function.update s sid (some st)))
    _ = (ProbComp.unifFin m).eval.bind fun c => M₀.init.eval.bind fun st =>
        PMF.map Prod.fst (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
          (k c) (Function.update s sid (some st)))) := PMF.bind_comm _ _ _
    _ = (ProbComp.unifFin m).eval.bind fun c =>
        PMF.map Prod.fst (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
          (k c) s)) := by
      refine Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
      have ihc := ih c s
      erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, PMF.map_bind, hq,
        PMF.bind_map] at ihc
      exact ihc
    _ = _ := (hstep s).symm

private theorem parFinLazy_discard_query_unit_same {SID α β : Type} [DecidableEq SID]
    {M₀ : Machine OracleSpec.empty (fun _ : Unit => α)}
    (read : M₀.State → α)
    (hdet : ∀ st : M₀.State, M₀.handle () st = pure (read st, st))
    (sid : SID) (s : (sid : SID) → Option M₀.State) (hs : s sid = none)
    (k : α → ProbOracleComp (SSP.dynSessionSpec SID (fun _ => α)) β) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
      (ProbOracleComp.query (sid, ()) >>= fun _ =>
        (OracleComp.query (Sum.inr (sid, ())) >>= k)) s)).map Prod.fst =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
      (OracleComp.query (Sum.inr (sid, ())) >>= k) s)).map Prod.fst := by
  have hq := closeEval_parFinLazy_handle_unit_none read hdet sid s hs
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_bind,
    ← ProbOracleComp.query, Machine.runFrom_query, Machine.closeEval_bind,
    Machine.closeEval_bind, PMF.map_bind]
  simp_rw [hq]
  erw [PMF.bind_map, PMF.bind_map, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun st _ => ?_
  change (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
    (ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ => α)) (sid, ()) >>= k)
      (Function.update s sid (some st)))).map Prod.fst =
    PMF.map Prod.fst (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
      (k (read st)) (Function.update s sid (some st))))
  have hs' : Function.update s sid (some st) sid = some st := Function.update_self _ _ _
  have hstep : Machine.closeEval (((SSP.parFinLazy fun _ : SID => M₀).handle (sid, ())).run
      (Function.update s sid (some st))) =
      PMF.pure (read st, Function.update s sid (some st)) := by
    rw [closeEval_parFinLazy_handle_unit_some read hdet sid _ st hs', Function.update_idem]
  erw [Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeEval_bind, hstep, PMF.pure_bind]

private theorem parFinLazy_handle_update_comm {SID α : Type} [DecidableEq SID]
    {M₀ : Machine OracleSpec.empty (fun _ : Unit => α)}
    (read : M₀.State → α)
    (hdet : ∀ st : M₀.State, M₀.handle () st = pure (read st, st))
    {sid sid' : SID} (hne : sid' ≠ sid) (s : (sid : SID) → Option M₀.State) (st : M₀.State) :
    Machine.closeEval (((SSP.parFinLazy fun _ : SID => M₀).handle (sid', ())).run
      (Function.update s sid (some st))) =
    (Machine.closeEval (((SSP.parFinLazy fun _ : SID => M₀).handle (sid', ())).run s)).map
      fun y => (y.1, Function.update y.2 sid (some st)) := by
  cases hs' : s sid' with
  | some st' =>
    rw [closeEval_parFinLazy_handle_unit_some read hdet sid' _ st'
        ((Function.update_of_ne hne _ _).trans hs'),
      closeEval_parFinLazy_handle_unit_some read hdet sid' s st' hs']
    erw [PMF.pure_map, Function.update_comm hne.symm]
  | none =>
    rw [closeEval_parFinLazy_handle_unit_none read hdet sid' _
        ((Function.update_of_ne hne _ _).trans hs'),
      closeEval_parFinLazy_handle_unit_none read hdet sid' s hs']
    erw [PMF.map_comp]
    refine congrArg (fun f => PMF.map f M₀.init.eval) (funext fun st' => ?_)
    exact Prod.ext rfl (Function.update_comm hne.symm (some st) (some st') s)

private theorem parFinLazy_discard_query_unit_ne {SID α β : Type} [DecidableEq SID]
    {M₀ : Machine OracleSpec.empty (fun _ : Unit => α)}
    (read : M₀.State → α)
    (hdet : ∀ st : M₀.State, M₀.handle () st = pure (read st, st))
    (sid sid' : SID) (hne : sid' ≠ sid) (s : (sid : SID) → Option M₀.State) (hs : s sid = none)
    (k : α → ProbOracleComp (SSP.dynSessionSpec SID (fun _ => α)) β)
    (ih : ∀ r (s' : (sid : SID) → Option M₀.State),
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
        (ProbOracleComp.query (sid, ()) >>= fun _ => k r) s')).map Prod.fst =
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom (k r) s')).map Prod.fst) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
      (ProbOracleComp.query (sid, ()) >>= fun _ =>
        (OracleComp.query (Sum.inr (sid', ())) >>= k)) s)).map Prod.fst =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
      (OracleComp.query (Sum.inr (sid', ())) >>= k) s)).map Prod.fst := by
  have hq := closeEval_parFinLazy_handle_unit_none read hdet sid s hs
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_bind,
    ← ProbOracleComp.query, Machine.runFrom_query, Machine.closeEval_bind, Machine.closeEval_bind,
    PMF.map_bind, hq, PMF.bind_map, PMF.map_bind]
  have hstep : ∀ a : M₀.State,
      ((fun s1 => PMF.map Prod.fst (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
        (ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ => α)) (sid', ()) >>= k)
          s1.2))) ∘ fun st => (read st, Function.update s sid (some st))) a =
      (Machine.closeEval (((SSP.parFinLazy fun _ : SID => M₀).handle (sid', ())).run s)).bind
        fun y => (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
          (k y.1) (Function.update y.2 sid (some a)))).map Prod.fst := fun a => by
    change (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
      (ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ => α)) (sid', ()) >>= k)
        (Function.update s sid (some a)))).map Prod.fst = _
    erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, PMF.map_bind,
      parFinLazy_handle_update_comm read hdet hne s a, PMF.bind_map]
    rfl
  refine ((congrArg M₀.init.eval.bind (funext hstep)).trans (PMF.bind_comm _ _ _)).trans ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun y hy => ?_
  have hsy : y.2 sid = none := by
    cases hs' : s sid' with
    | some st' =>
      rw [closeEval_parFinLazy_handle_unit_some read hdet sid' s st' hs'] at hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      exact (Function.update_of_ne hne.symm _ _).trans hs
    | none =>
      rw [closeEval_parFinLazy_handle_unit_none read hdet sid' s hs'] at hy
      rcases (PMF.mem_support_map_iff _ _ _).mp hy with ⟨st', -, hst'⟩
      subst hst'
      exact (Function.update_of_ne hne.symm _ _).trans hs
  have ihy := ih y.1 y.2
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, PMF.map_bind,
    closeEval_parFinLazy_handle_unit_none read hdet sid y.2 hsy, PMF.bind_map] at ihy
  exact ihy

/-- Inserting a discarded query `(sid, ())` to a homogeneous read-only `SSP.parFinLazy`
machine preserves the marginal output distribution for any continuation `cont`. -/
theorem eval_runFrom_parFinLazy_discard_query {SID α β : Type} [DecidableEq SID]
    {M₀ : Machine OracleSpec.empty (fun _ : Unit => α)}
    (read : M₀.State → α)
    (hdet : ∀ st : M₀.State, M₀.handle () st = pure (read st, st))
    (sid : SID) (cont : ProbOracleComp (SSP.dynSessionSpec SID (fun _ => α)) β)
    (s : (sid : SID) → Option M₀.State) :
    (Machine.closeEval
      ((SSP.parFinLazy (fun _ : SID => M₀)).runFrom
        (ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ => α)) (sid, ()) >>=
          fun _ => cont) s)).map Prod.fst =
    (Machine.closeEval
      ((SSP.parFinLazy (fun _ : SID => M₀)).runFrom cont s)).map Prod.fst := by
  induction cont using OracleComp.induction generalizing s with
  | pure b =>
    erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure,
      Machine.closeEval_bind, Machine.closeEval_pure, PMF.map_bind, PMF.pure_map]
    simp_rw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    cases hs : s sid with
    | some st =>
      rw [closeEval_parFinLazy_handle_unit_some read hdet sid s st hs]
      erw [PMF.pure_bind]
    | none =>
      rw [closeEval_parFinLazy_handle_unit_none read hdet sid s hs]
      erw [PMF.bind_map, PMF.bind_const]
      rfl
  | query_bind q k ih =>
    cases hs : s sid with
    | some st =>
      have hupd : Function.update s sid (some st) = s := by
        funext x
        by_cases hx : x = sid
        · subst hx; exact (Function.update_self _ _ _).trans hs.symm
        · exact Function.update_of_ne hx _ _
      have hq : Machine.closeEval
          (((SSP.parFinLazy fun _ : SID => M₀).handle (sid, ())).run s) =
          PMF.pure (read st, s) := by
        rw [closeEval_parFinLazy_handle_unit_some read hdet sid s st hs, hupd]
      erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, PMF.map_bind, hq,
        PMF.pure_bind]
    | none =>
      rcases q with m | ⟨sid', ⟨⟩⟩
      · exact parFinLazy_discard_query_coin read hdet sid s hs m k ih
      · by_cases heq : sid' = sid
        · subst heq; exact parFinLazy_discard_query_unit_same read hdet sid' s hs k
        · exact parFinLazy_discard_query_unit_ne read hdet sid sid' heq s hs k ih

/-! ### Shared closed execution machines and deterministic transitions -/

/-- Closed real execution machine seen by the environment with the dummy adversary. -/
noncomputable abbrev dhMultiRealMachine (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (SID : Type) [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2)) :
    Machine OracleSpec.empty (execSpec 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) :=
  corruptRouter C (dhMultiReal F gen SID κ C)

/-- Closed ideal execution machine seen by the environment with `dhMultiSim`. -/
noncomputable abbrev dhMultiIdealMachine (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (SID : Type) [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2)) :
    Machine OracleSpec.empty (execSpec 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) :=
  execMachine (fkeGroupMulti F gen SID).toProtocol (dhMultiSim F SID) κ C

/-- Deterministic per-session real transition for `KeGroupInput.key` once `e : DhExps` is fixed. -/
@[expose] def dhMultiRealKeyStep (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (i : Fin 2) (e : DhExps) (sess : DhSessionState) (d : DuplexState) :
    Option (F.Desc ⊕ List Bool) × (DhSessionState × DuplexState) :=
  let ei := e.get i
  let d₁ :=
    if !sess.started i then d.set i ((d.get i).submit (fun _ => true) (shareWord F desc ei))
    else d
  let sess₁ := ({ sess with exps := some e }).setStarted i
  let sessOut := if !sess.started i then sess₁ else { sess with exps := some e }
  (Sum.inr <$> (d₁.get (1 - i)).read.bind (deriveKey F desc ei), (sessOut, d₁))

/-- Deterministic per-session ideal transition on a duplex-channel query once `e : DhExps` is
fixed. -/
@[expose] def dhMultiIdealDuplexStep (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (C : Finset (Fin 2)) (a : RoutedNetQ 2 AuthInput DuplexBackdoor) (e : DhExps)
    (sim : DhSimState) (desc : F.Desc) (ke : KeState) :
    RoutedNetR (List Bool) (Option (List Bool)) × (DhSimState × KeState) :=
  let st : KeGroupStatus F := { desc := desc, req0 := ke.req0, req1 := ke.req1 }
  let auth₁ := dhSyncAuth F C st e { sim.auth with secParam := κ }
  let step := DuplexState.routed (fun _ _ => true) C a auth₁
  let qs := dhFlushBackdoor F C desc e step.2
  let ke' := qs.foldl (fun kst b =>
    (KeState.backdoor (fun _ w => F.isElem (desc, w)) b kst).2) ke
  (step.1, ({ exps := some e, auth := step.2 }, ke'))

/-! ### Lazy exponent oracle decomposition and corrupted exact simulation -/

@[reducible] private noncomputable def dhExpsUnitMachine (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (d : F.Desc) : Machine OracleSpec.empty (fun _ : Unit => DhExps) where
  State := DhExps
  init := dhResolveExps F κ d none
  handle := fun () e => pure (e, e)

private theorem closeEval_parFinLazy_dhExpsUnit_some (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc) (sid : SID)
    (s0 : (SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).State) (e : DhExps)
    (hs : s0 sid = some e) :
    Machine.closeEval (((SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).handle
      (sid, ())).run s0) = PMF.pure (e, Function.update s0 sid (some e)) :=
  closeEval_parFinLazy_handle_unit_some id (fun _ => rfl) sid s0 e hs

private theorem closeEval_parFinLazy_dhExpsUnit_none (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc) (sid : SID)
    (s0 : (SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).State) (hs : s0 sid = none) :
    Machine.closeEval (((SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).handle
      (sid, ())).run s0) =
      (dhResolveExps F κ d none).eval.map fun e => (e, Function.update s0 sid (some e)) :=
  closeEval_parFinLazy_handle_unit_none id (fun _ => rfl) sid s0 hs

private theorem eval_dhResolveExps_eq_map_fst (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc) (sid : SID)
    (s0 : (SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).State)
    (hs0 : ∀ sid e, s0 sid = some e → e.exp0 < F.order d ∧ e.exp1 < F.order d) :
    (dhResolveExps F κ d (s0 sid)).eval =
      (Machine.closeEval (((SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).handle
        (sid, ())).run s0)).map Prod.fst := by
  cases hs : s0 sid with
  | some e =>
    have hlt := hs0 sid e hs
    rw [dhResolveExps_some_eq hlt.1 hlt.2, ProbComp.eval_pure,
      closeEval_parFinLazy_dhExpsUnit_some F κ d sid s0 e hs]
    erw [PMF.pure_map]
  | none =>
    rw [closeEval_parFinLazy_dhExpsUnit_none F κ d sid s0 hs]
    erw [PMF.map_comp, PMF.map_id]

private theorem dhExpsUnit_support_spec (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (d : F.Desc) (sid : SID)
    (s0 : (SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).State)
    (hs0 : ∀ sid e, s0 sid = some e → e.exp0 < F.order d ∧ e.exp1 < F.order d)
    {y : DhExps × (SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).State}
    (hy : y ∈ (Machine.closeEval (((SSP.parFinLazy fun _ : SID =>
      dhExpsUnitMachine F κ d).handle (sid, ())).run s0)).support) :
    (y.1.exp0 < F.order d ∧ y.1.exp1 < F.order d) ∧
      (s0 sid = none ∨ s0 sid = some y.1) ∧ y.2 = Function.update s0 sid (some y.1) := by
  cases hs : s0 sid with
  | some e =>
    rw [closeEval_parFinLazy_dhExpsUnit_some F κ d sid s0 e hs] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact ⟨hs0 sid e hs, .inr rfl, rfl⟩
  | none =>
    rw [closeEval_parFinLazy_dhExpsUnit_none F κ d sid s0 hs] at hy
    rcases (PMF.mem_support_map_iff _ _ _).mp hy with ⟨e, he, hyEq⟩
    subst hyEq
    exact ⟨mem_support_dhResolveExps he, .inl rfl, rfl⟩

/-- Running a coin-flip query through `M.runFrom` samples `ProbComp.unifFin m` first. -/
theorem runFrom_coin_eq {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    {β : Type} (M : Machine spec₁ spec₂) (m : ℕ) (k : Fin (m + 1) → ProbOracleComp spec₂ β)
    (s : M.State) :
    M.runFrom (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) k) s =
      ProbOracleComp.sample (ProbComp.unifFin m) >>= fun c => M.runFrom (k c) s := by
  erw [Machine.runFrom_bind]
  change M.runFrom (ProbOracleComp.sample (ProbComp.unifFin m)) s >>= _ = _
  rw [Machine.runFrom_sample, map_eq_pure_bind, bind_assoc]
  simp [ProbOracleComp.sample, ProbComp.unifFin]

/-- Running an oracle query followed by `k` through `M.runFrom` runs `M.handle q` and continues. -/
theorem runFrom_query_bind {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} {β : Type} (M : Machine spec₁ spec₂)
    {q : ι₂} (k : spec₂ q → ProbOracleComp spec₂ β) (s : M.State) :
    M.runFrom (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) k) s =
      (M.handle q).run s >>= fun r => M.runFrom (k r.1) r.2 := by
  erw [Machine.runFrom_bind, Machine.runFrom_query]

private theorem map_closeEval_parFinLazy_comp_pure {SID ιE α β : Type} [DecidableEq SID]
    {E : ιE → Type} {M₀ : Machine OracleSpec.empty (fun _ : Unit => α)}
    (M₁ : Machine (SSP.dynSessionSpec SID (fun _ : Unit => α)) E) (b : β)
    (s0 : (SSP.parFinLazy fun _ : SID => M₀).State) (s1 : M₁.State) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
      (M₁.runFrom (pure b) s1) s0)).map (fun ((b, _), _) => b) = PMF.pure b := by
  erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

private theorem map_closeEval_machine_pure {ιE β : Type} {E : ιE → Type}
    (M₂ : Machine OracleSpec.empty E) (b : β) (s2 : M₂.State) :
    (Machine.closeEval (M₂.runFrom (pure b) s2)).map Prod.fst = PMF.pure b := by
  erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

private theorem map_closeEval_parFinLazy_comp_coin {SID ιE α β : Type} [DecidableEq SID]
    {E : ιE → Type} {M₀ : Machine OracleSpec.empty (fun _ : Unit => α)}
    (M₁ : Machine (SSP.dynSessionSpec SID (fun _ : Unit => α)) E)
    (m : ℕ) (k : Fin (m + 1) → ProbOracleComp E β)
    (s0 : (SSP.parFinLazy fun _ : SID => M₀).State) (s1 : M₁.State) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
      (M₁.runFrom (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) k) s1) s0)).map
        (fun ((b, _), _) => b) =
      (ProbComp.unifFin m).eval.bind fun c =>
        (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
          (M₁.runFrom (k c) s1) s0)).map (fun ((b, _), _) => b) := by
  rw [runFrom_coin_eq M₁, Machine.runFrom_bind, Machine.runFrom_sample,
    Machine.closeEval_bind, PMF.map_bind, Machine.closeEval_map, Machine.closeEval_sample,
    PMF.bind_map]
  rfl

private theorem map_closeEval_machine_coin {ιE β : Type} {E : ιE → Type}
    (M₂ : Machine OracleSpec.empty E) (m : ℕ) (k : Fin (m + 1) → ProbOracleComp E β)
    (s2 : M₂.State) :
    (Machine.closeEval (M₂.runFrom (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) k)
      s2)).map Prod.fst =
      (ProbComp.unifFin m).eval.bind fun c =>
        (Machine.closeEval (M₂.runFrom (k c) s2)).map Prod.fst := by
  rw [runFrom_coin_eq M₂, Machine.closeEval_bind, Machine.closeEval_sample, PMF.map_bind]

private theorem eval_runFrom_parFinLazy_comp_induction {SID ιE α β S₂ : Type} [DecidableEq SID]
    {E : ιE → Type} {M₀ : Machine OracleSpec.empty (fun _ : Unit => α)}
    (M₁ : Machine (SSP.dynSessionSpec SID (fun _ : Unit => α)) E)
    (evalR : (SSP.parFinLazy fun _ : SID => M₀).State → S₂ → ProbOracleComp E β → PMF β)
    (Inv : (SSP.parFinLazy fun _ : SID => M₀).State → M₁.State → S₂ → Prop)
    (hpure : ∀ (s0 : (SSP.parFinLazy fun _ : SID => M₀).State) (s2 : S₂) (b : β),
      evalR s0 s2 (pure b) = PMF.pure b)
    (hcoin : ∀ (s0 : (SSP.parFinLazy fun _ : SID => M₀).State) (s2 : S₂) (m : ℕ)
      (k : Fin (m + 1) → ProbOracleComp E β),
      evalR s0 s2 (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) k) =
        (ProbComp.unifFin m).eval.bind fun c => evalR s0 s2 (k c))
    (hquery : ∀ (s0 : (SSP.parFinLazy fun _ : SID => M₀).State) (s1 : M₁.State) (s2 : S₂)
      (q : ιE) (k : E q → ProbOracleComp E β), Inv s0 s1 s2 →
      (∀ a s0' s1' s2', Inv s0' s1' s2' →
        (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
          (M₁.runFrom (k a) s1') s0')).map (fun ((b, _), _) => b) = evalR s0' s2' (k a)) →
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
        ((M₁.handle q).run s1 >>= fun r => M₁.runFrom (k r.1) r.2) s0)).map
          (fun ((b, _), _) => b) =
        evalR s0 s2 (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) k))
    (cont : ProbOracleComp E β) (s0 : (SSP.parFinLazy fun _ : SID => M₀).State)
    (s1 : M₁.State) (s2 : S₂) (hinv : Inv s0 s1 s2) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
      (M₁.runFrom cont s1) s0)).map (fun ((b, _), _) => b) = evalR s0 s2 cont := by
  induction cont using OracleComp.induction generalizing s0 s1 s2 with
  | pure b => rw [map_closeEval_parFinLazy_comp_pure M₁, hpure]
  | query_bind q k ih =>
    rcases q with m | q
    · rw [map_closeEval_parFinLazy_comp_coin M₁, hcoin]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ih c s0 s1 s2 hinv
    · rw [runFrom_query_bind M₁]
      exact hquery s0 s1 s2 q k hinv ih

private theorem eval_runFrom_parFinLazy_comp_inv_core {SID ιE α β : Type} [DecidableEq SID]
    {E : ιE → Type} {M₀ : Machine OracleSpec.empty (fun _ : Unit => α)}
    (M₁ M₂ : Machine (SSP.dynSessionSpec SID (fun _ : Unit => α)) E)
    (Inv : (SSP.parFinLazy fun _ : SID => M₀).State → M₁.State → M₂.State → Prop)
    (hstep : ∀ s0 s1 s2, Inv s0 s1 s2 → ∀ q : ιE,
      (∃ r s1' s2', (M₁.handle q).run s1 = pure (r, s1') ∧
        (M₂.handle q).run s2 = pure (r, s2') ∧ Inv s0 s1' s2') ∨
      (∃ (sid : SID) (f1 : α → E q × M₁.State) (f2 : α → E q × M₂.State),
        (M₁.handle q).run s1 =
          ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => α)) (sid, ()) >>=
            (fun a => pure (f1 a)) ∧
        (M₂.handle q).run s2 =
          ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => α)) (sid, ()) >>=
            (fun a => pure (f2 a)) ∧
        ∀ y ∈ (Machine.closeEval
            (((SSP.parFinLazy fun _ : SID => M₀).handle (sid, ())).run s0)).support,
          (f1 y.1).1 = (f2 y.1).1 ∧ Inv y.2 (f1 y.1).2 (f2 y.1).2) ∨
      (∃ (read : M₀.State → α), (∀ st : M₀.State, M₀.handle () st = pure (read st, st)) ∧
        ∃ (sid : SID) (r : E q) (s1' : M₁.State) (s2' : M₂.State),
          (M₁.handle q).run s1 =
            ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => α))
              (sid, ()) >>= (fun _ => pure (r, s1')) ∧
          (M₂.handle q).run s2 = pure (r, s2') ∧ Inv s0 s1' s2'))
    (cont : ProbOracleComp E β) (s0 : (SSP.parFinLazy fun _ : SID => M₀).State)
    (s1 : M₁.State) (s2 : M₂.State) (hinv : Inv s0 s1 s2) :
    (Machine.closeEval
      ((SSP.parFinLazy fun _ : SID => M₀).runFrom (M₁.runFrom cont s1) s0)).map
        (fun ((b, _), _) => b) =
    (Machine.closeEval
      ((SSP.parFinLazy fun _ : SID => M₀).runFrom (M₂.runFrom cont s2) s0)).map
        (fun ((b, _), _) => b) := by
  refine eval_runFrom_parFinLazy_comp_induction M₁
    (fun s0 s2 c => (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
      (M₂.runFrom c s2) s0)).map (fun ((b, _), _) => b))
    Inv (fun s0 s2 b => map_closeEval_parFinLazy_comp_pure M₂ b s0 s2)
    (fun s0 s2 m k => map_closeEval_parFinLazy_comp_coin M₂ m k s0 s2) ?_ cont s0 s1 s2 hinv
  intro s0 s1 s2 q k hinv ih
  rw [runFrom_query_bind M₂]
  rcases hstep s0 s1 s2 hinv q with ⟨r, s1', s2', h1, h2, hinv'⟩ |
      ⟨sid, f1, f2, h1, h2, hinv'⟩ | ⟨read, hdet, sid, r, s1', s2', h1, h2, hinv'⟩
  · rw [h1, h2, pure_bind, pure_bind]; exact ih r s0 s1' s2' hinv'
  · rw [h1, h2, bind_assoc, bind_assoc]; simp_rw [pure_bind]
    erw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query,
      Machine.closeEval_bind, Machine.closeEval_bind, PMF.map_bind, PMF.map_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun y hy => ?_
    obtain ⟨hr, hinv''⟩ := hinv' y hy
    rw [hr]; exact ih (f2 y.1).1 y.2 (f1 y.1).2 (f2 y.1).2 hinv''
  · rw [h1, h2, bind_assoc, pure_bind, pure_bind]
    calc
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
          (ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => α))
            (sid, ()) >>= fun _ => M₁.runFrom (k r) s1') s0)).map
          (fun ((b, _), _) => b) =
        ((Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
          (ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => α))
            (sid, ()) >>= fun _ => M₁.runFrom (k r) s1') s0)).map Prod.fst).map
            Prod.fst := (PMF.map_comp _ _ _).symm
      _ = ((Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom
          (M₁.runFrom (k r) s1') s0)).map Prod.fst).map Prod.fst :=
        congrArg (PMF.map Prod.fst) (eval_runFrom_parFinLazy_discard_query read hdet sid _ s0)
      _ = _ := by rw [PMF.map_comp]; exact ih r s0 s1' s2' hinv'

private theorem eval_runFrom_parFinLazy_comp_discard_eq {SID ιE α β : Type} [DecidableEq SID]
    {E : ιE → Type} {M₀ : Machine OracleSpec.empty (fun _ : Unit => α)}
    (read : M₀.State → α)
    (hdet : ∀ st : M₀.State, M₀.handle () st = pure (read st, st))
    (M₁ M₂ : Machine (SSP.dynSessionSpec SID (fun _ : Unit => α)) E)
    (R : M₁.State → M₂.State → Prop)
    (hsim : ∀ (q : ιE) (s1 : M₁.State) (s2 : M₂.State), R s1 s2 →
      (∃ r s1' s2', (M₁.handle q).run s1 = pure (r, s1') ∧
        (M₂.handle q).run s2 = pure (r, s2') ∧ R s1' s2') ∨
      (∃ (sid : SID) (f1 : α → E q × M₁.State) (f2 : α → E q × M₂.State),
        (M₁.handle q).run s1 =
          ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => α)) (sid, ()) >>=
            (fun a => pure (f1 a)) ∧
        (M₂.handle q).run s2 =
          ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => α)) (sid, ()) >>=
            (fun a => pure (f2 a)) ∧
        ∀ a, (f1 a).1 = (f2 a).1 ∧ R (f1 a).2 (f2 a).2) ∨
      (∃ (sid : SID) (r : E q) (s1' : M₁.State) (s2' : M₂.State),
        (M₁.handle q).run s1 =
          ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => α)) (sid, ()) >>=
            (fun _ => pure (r, s1')) ∧
        (M₂.handle q).run s2 = pure (r, s2') ∧ R s1' s2'))
    (cont : ProbOracleComp E β) (s1 : M₁.State) (s2 : M₂.State) (hR : R s1 s2)
    (s0 : (SSP.parFinLazy fun _ : SID => M₀).State) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom (M₁.runFrom cont s1) s0)).map
        (fun ((b, _), _) => b) =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => M₀).runFrom (M₂.runFrom cont s2) s0)).map
        (fun ((b, _), _) => b) :=
  eval_runFrom_parFinLazy_comp_inv_core M₁ M₂ (fun _ => R)
    (fun _ s1 s2 h q => by
      rcases hsim q s1 s2 h with h1 | ⟨sid, f1, f2, ha, hb, hc⟩ | h3
      · exact .inl h1
      · exact .inr (.inl ⟨sid, f1, f2, ha, hb, fun y _ => hc y.1⟩)
      · exact .inr (.inr ⟨read, hdet, h3⟩))
    cont s0 s1 s2 hR

private theorem eval_runFrom_parFinLazy_comp_det_inv {SID ιE α β : Type} [DecidableEq SID]
    {E : ιE → Type} {M₀ : Machine OracleSpec.empty (fun _ : Unit => α)}
    (M₁ M₂ : Machine (SSP.dynSessionSpec SID (fun _ : Unit => α)) E)
    (Inv : (SSP.parFinLazy fun _ : SID => M₀).State → M₁.State → M₂.State → Prop)
    (hstep : ∀ s0 s1 s2, Inv s0 s1 s2 → ∀ q : ιE,
      (∃ r s1' s2', (M₁.handle q).run s1 = pure (r, s1') ∧
        (M₂.handle q).run s2 = pure (r, s2') ∧ Inv s0 s1' s2') ∨
      (∃ (sid : SID) (f1 : α → E q × M₁.State) (f2 : α → E q × M₂.State),
        (M₁.handle q).run s1 =
          ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => α)) (sid, ()) >>=
            (fun a => pure (f1 a)) ∧
        (M₂.handle q).run s2 =
          ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => α)) (sid, ()) >>=
            (fun a => pure (f2 a)) ∧
        ∀ y ∈ (Machine.closeEval
            (((SSP.parFinLazy fun _ : SID => M₀).handle (sid, ())).run s0)).support,
          (f1 y.1).1 = (f2 y.1).1 ∧ Inv y.2 (f1 y.1).2 (f2 y.1).2))
    (cont : ProbOracleComp E β) (s0 : (SSP.parFinLazy fun _ : SID => M₀).State)
    (s1 : M₁.State) (s2 : M₂.State) (hinv : Inv s0 s1 s2) :
    (Machine.closeEval
      ((SSP.parFinLazy fun _ : SID => M₀).runFrom (M₁.runFrom cont s1) s0)).map
        (fun ((b, _), _) => b) =
    (Machine.closeEval
      ((SSP.parFinLazy fun _ : SID => M₀).runFrom (M₂.runFrom cont s2) s0)).map
        (fun ((b, _), _) => b) :=
  eval_runFrom_parFinLazy_comp_inv_core M₁ M₂ Inv
    (fun s0 s1 s2 h q => by
      rcases hstep s0 s1 s2 h q with h1 | h2
      · exact .inl h1
      · exact .inr (.inl h2))
    cont s0 s1 s2 hinv

@[reducible] private def dhMultiRealDuplexOut (κ : ℕ) (C : Finset (Fin 2)) {SID : Type}
    [DecidableEq SID]
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (auths : SID → Option DuplexState) :
    RoutedNetR (List Bool) (Option (List Bool)) × (SID → Option DuplexState) :=
  match a with
  | .inl (i, ⟨s, x⟩) =>
      if i ∈ C then
        let step := DuplexState.routed (fun _ _ => true) C (.inl (i, x))
          ((auths s).getD { secParam := κ })
        (step.1, Function.update auths s (some step.2))
      else (.inl none, auths)
  | .inr ⟨s, b⟩ =>
      let step := DuplexState.routed (fun _ _ => true) C (.inr b)
        ((auths s).getD { secParam := κ })
      (step.1, Function.update auths s (some step.2))

private noncomputable def dhMultiRealLazyOracle (F : DecodablePrimeOrderGroupFamily)
    (SID : Type) [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (discardOnNet : Bool) :
    Machine (SSP.dynSessionSpec SID (fun _ : Unit => DhExps))
      (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiRealQ SID) (DhMultiRealR F)) where
  State := List (SID × DhSessionState) × (SID → Option DuplexState)
  init := pure ([], fun _ => none)
  handle
    | .inl (i, req) => fun (sessMap, auths) =>
        if i ∈ C then pure (none, (sessMap, auths))
        else match req.input with
          | .params => pure (some (.inl d), (sessMap, auths))
          | .key => do
            let e ← ProbOracleComp.query
              (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhExps)) (req.ssid, ())
            let sess := (assocGet sessMap req.ssid).getD {}
            let st := (auths req.ssid).getD { secParam := κ }
            let (out, (sess', st')) := dhMultiRealKeyStep F d i e sess st
            pure (out, (assocSet sessMap req.ssid sess', Function.update auths req.ssid (some st')))
    | .inr (.inl _) => fun s => pure (.inl none, s)
    | .inr (.inr (.inl ())) => fun s => pure (.inr (.inl (some d)), s)
    | .inr (.inr (.inr a)) => fun (sessMap, auths) => do
        let sid := routedNetSID a
        let stepOut := dhMultiRealDuplexOut κ C a auths
        if discardOnNet then
          let _ ← ProbOracleComp.query
            (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhExps)) (sid, ())
          pure (.inr (.inr stepOut.1), (sessMap, stepOut.2))
        else
          pure (.inr (.inr stepOut.1), (sessMap, stepOut.2))

private noncomputable def dhMultiIdealLazyOracle (F : DecodablePrimeOrderGroupFamily)
    (SID : Type) [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (discardOnKey : Bool) :
    Machine (SSP.dynSessionSpec SID (fun _ : Unit => DhExps))
      (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiRealQ SID) (DhMultiRealR F)) where
  State := List (SID × DhSimState) × List (SID × KeState)
  init := pure ([], [])
  handle
    | .inl (i, req) => fun (simMap, keMap) =>
        if i ∈ C then pure (none, (simMap, keMap))
        else match req.input with
          | .params => pure (some (.inl d), (simMap, keMap))
          | .key =>
            let ke0 := (assocGet keMap req.ssid).getD
              { secParam := κ, external := decide (C ≠ ∅), key := none }
            let (out, ke1) := KeState.input i ke0
            if discardOnKey then do
              let _ ← ProbOracleComp.query
                (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhExps)) (req.ssid, ())
              pure (Sum.inr <$> out, (simMap, assocSet keMap req.ssid ke1))
            else
              pure (Sum.inr <$> out, (simMap, assocSet keMap req.ssid ke1))
    | .inr (.inl _) => fun s => pure (.inl none, s)
    | .inr (.inr (.inl ())) => fun s => pure (.inr (.inl (some d)), s)
    | .inr (.inr (.inr a)) => fun (simMap, keMap) => do
        let sid := routedNetSID a
        let e ← ProbOracleComp.query
          (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhExps)) (sid, ())
        let sim0 := (assocGet simMap sid).getD { auth := { secParam := κ } }
        let ke0 := (assocGet keMap sid).getD
          { secParam := κ, external := decide (C ≠ ∅), key := none }
        let (r, (sim1, ke1)) := dhMultiIdealDuplexStep F κ C (routedNetToSingle a) e sim0 d ke0
        pure (.inr (.inr r), (assocSet simMap sid sim1, assocSet keMap sid ke1))

/-! ### Exact one-step handlers for `dhMultiRealMachine` and `dhMultiIdealMachine` -/

private theorem closeEval_multiSessionProtocol_fauthDuplex_inl (κ : ℕ) (C : Finset (Fin 2))
    {SID : Type} [DecidableEq SID] (i : Fin 2) (sid : SID) (x : AuthInput)
    (auths :
      (IdealFunctionality.multiSessionProtocol SID (fauthDuplex fun _ _ => true) κ C).State) :
    Machine.closeEval
      (((IdealFunctionality.multiSessionProtocol SID (fauthDuplex fun _ _ => true) κ C).handle
        (.inl (i, ⟨sid, x⟩))).run auths) =
    let step := DuplexState.input (fun _ _ => true) i x ((auths sid).getD { secParam := κ })
    PMF.pure (step.1, Function.update auths sid (some step.2)) := by
  dsimp only [IdealFunctionality.multiSessionProtocol, lazySessionStep, fauthDuplex, StateT.run]
  cases h : auths sid <;>
    simp only [DuplexState.input, Machine.closeEval_sample] <;>
    rfl

private theorem closeEval_corruptRouter_multiSessionProtocol_inr (κ : ℕ) (C : Finset (Fin 2))
    {SID : Type} [DecidableEq SID]
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (auths :
      (IdealFunctionality.multiSessionProtocol SID (fauthDuplex fun _ _ => true) κ C).State) :
    Machine.closeEval
      (((corruptRouter C (IdealFunctionality.multiSessionProtocol SID
        (fauthDuplex fun _ _ => true) κ C)).handle (.inr a)).run auths) =
    match a with
    | .inl (i, ⟨s, x⟩) =>
        if i ∈ C then
          let step := DuplexState.routed (fun _ _ => true) C (.inl (i, x))
            ((auths s).getD { secParam := κ })
          PMF.pure (step.1, Function.update auths s (some step.2))
        else PMF.pure (.inl none, auths)
    | .inr ⟨s, b⟩ =>
        let step := DuplexState.routed (fun _ _ => true) C (.inr b)
          ((auths s).getD { secParam := κ })
        PMF.pure (step.1, Function.update auths s (some step.2)) := by
  rcases a with ⟨i, ⟨s, x⟩⟩ | ⟨s, b⟩
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
      dsimp only [IdealFunctionality.multiSessionProtocol, lazySessionStep, fauthDuplex,
        DuplexState.routed, routedPure, routeNet, StateT.run, StateT.map, Functor.map]
      cases h : auths s <;>
        simp only [hi, ↓reduceIte, DuplexState.input] <;>
        rfl
    · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
      simp only [hi, ↓reduceIte]
      rfl
  · rw [corruptRouter_handle_inr_inr]
    dsimp only [IdealFunctionality.multiSessionProtocol, lazySessionStep, fauthDuplex,
      DuplexState.routed, routedPure, routeNet, StateT.run, StateT.map, Functor.map]
    cases h : auths s <;>
      simp only [DuplexState.backdoor] <;>
      rfl

private theorem dhMultiRealMachine_handle_inl_of_mem (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∈ C) (req : SubSessionInput SID KeGroupInput)
    (s : (dhMultiRealMachine F gen SID κ C).State) :
    ((dhMultiRealMachine F gen SID κ C).handle (.inl (i, req))).run s = pure (none, s) := by
  rw [corruptRouter_handle_inl_of_mem C _ hi]; rfl

/-- Real-machine party handler for `.params` at an uncorrupted party. -/
theorem dhMultiRealMachine_handle_inl_params (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∉ C) (sid : SID)
    (s : (dhMultiRealMachine F gen SID κ C).State) :
    ((dhMultiRealMachine F gen SID κ C).handle (.inl (i, ⟨sid, .params⟩))).run s =
      pure (some (.inl s.1.desc), s) := by
  rw [corruptRouter_handle_inl_of_notMem C _ hi]
  rcases s with ⟨sm, auths⟩
  dsimp only [dhMultiReal, compose, dhMultiProtocol, hybridWrap, Machine.comp,
    StateT.run, StateT.map]
  simp only [hi, ↓reduceIte]
  erw [liftParty_pure, Machine.runFrom_pure]
  rfl

/-- Real-machine party handler for `.key` at an uncorrupted party. -/
theorem dhMultiRealMachine_handle_inl_key (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∉ C) (sid : SID) (sm : DhMultiState F SID)
    (auths :
      (IdealFunctionality.multiSessionProtocol SID (fauthDuplex fun _ _ => true) κ C).State) :
    Machine.closeEval
      (((dhMultiRealMachine F gen SID κ C).handle (.inl (i, ⟨sid, .key⟩))).run (sm, auths)) =
    (dhResolveExps F sm.secParam sm.desc ((assocGet sm.sessions sid).getD {}).exps).eval.map
      fun e =>
        let (reply, sess', auth') := dhMultiRealKeyStep F sm.desc i e
          ((assocGet sm.sessions sid).getD {}) ((auths sid).getD { secParam := κ })
        (reply, ({ sm with sessions := assocSet sm.sessions sid sess' },
          Function.update auths sid (some auth'))) := by
  erw [corruptRouter_handle_inl_of_notMem C _ hi]
  dsimp only [dhMultiReal, compose, hybridWrap, dhMultiProtocol, Machine.comp, StateT.run]
  simp only [hi, ↓reduceIte, dhMultiKeyStep, liftParty_bind, liftParty_sample]
  erw [Machine.closeEval_map, Machine.runFrom_bind, Machine.runFrom_sample,
    Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map,
    PMF.map_bind, ← PMF.bind_pure_comp]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun e _ => ?_
  dsimp only [Function.comp_apply]
  by_cases hst : ((assocGet sm.sessions sid).getD {}).started i
  · simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte, dhMultiRealKeyStep]
    erw [Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inl_of_notMem C _ hi,
      Machine.closeEval_bind, closeEval_multiSessionProtocol_fauthDuplex_inl, PMF.pure_bind,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    simp only [Equiv.prodAssoc, DuplexState.input]
    rfl
  · simp only [hst, Bool.not_false, ↓reduceIte, liftParty_bind, liftParty_query,
      dhMultiRealKeyStep]
    erw [Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inl_of_notMem C _ hi,
      Machine.closeEval_bind, closeEval_multiSessionProtocol_fauthDuplex_inl, PMF.pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inl_of_notMem C _ hi,
      Machine.closeEval_bind, closeEval_multiSessionProtocol_fauthDuplex_inl, PMF.pure_bind,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    dsimp only
    erw [Equiv.prodAssoc_apply, Function.update_self, Option.getD_some, Function.update_idem]
    simp only [DuplexState.input]
    rfl

/-- Real-machine corrupt-party network-channel input handler. -/
theorem dhMultiRealMachine_handle_inr_inl (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (req : SubSessionInput SID KeGroupInput)
    (sm : DhMultiState F SID)
    (auths :
      (IdealFunctionality.multiSessionProtocol SID (fauthDuplex fun _ _ => true) κ C).State) :
    ((dhMultiRealMachine F gen SID κ C).handle (.inr (.inl (i, req)))).run (sm, auths) =
      pure (.inl none, (sm, auths)) := by
  by_cases hi : i ∈ C
  · erw [corruptRouter_handle_inr_inl_of_mem C _ hi]
    dsimp only [dhMultiReal, compose, dhMultiProtocol, hybridWrap, Machine.comp,
      StateT.run, StateT.map, Functor.map, Equiv.prodAssoc]
    simp only [hi, ↓reduceIte]
    erw [liftParty_pure, Machine.runFrom_pure]
    rfl
  · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]; rfl

/-- Real-machine environment query for group parameters. -/
theorem dhMultiRealMachine_handle_inr_inr_inl (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2))
    (s : (dhMultiRealMachine F gen SID κ C).State) :
    ((dhMultiRealMachine F gen SID κ C).handle (.inr (.inr (.inl ())))).run s =
      pure (.inr (.inl (some s.1.desc)), s) := by
  erw [corruptRouter_handle_inr_inr]
  rcases s with ⟨sm, auths⟩
  dsimp only [dhMultiReal, compose, dhMultiProtocol, hybridWrap, Machine.comp,
    StateT.run, StateT.map, Functor.map, Equiv.prodAssoc]
  erw [liftParty_pure, Machine.runFrom_pure]
  rfl

/-- Real-machine routed duplex-channel handler. -/
theorem dhMultiRealMachine_handle_inr_inr_inr (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2))
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (sm : DhMultiState F SID)
    (auths :
      (IdealFunctionality.multiSessionProtocol SID (fauthDuplex fun _ _ => true) κ C).State) :
    Machine.closeEval
      (((dhMultiRealMachine F gen SID κ C).handle (.inr (.inr (.inr a)))).run (sm, auths)) =
    match a with
    | .inl (i, ⟨s, x⟩) =>
        if i ∈ C then
          let step := DuplexState.routed (fun _ _ => true) C (.inl (i, x))
            ((auths s).getD { secParam := κ })
          PMF.pure (.inr (.inr step.1), (sm, Function.update auths s (some step.2)))
        else PMF.pure (.inr (.inr (.inl none)), (sm, auths))
    | .inr ⟨s, b⟩ =>
        let step := DuplexState.routed (fun _ _ => true) C (.inr b)
          ((auths s).getD { secParam := κ })
        PMF.pure (.inr (.inr step.1), (sm, Function.update auths s (some step.2))) := by
  erw [corruptRouter_handle_inr_inr]
  dsimp only [dhMultiReal, compose, dhMultiProtocol, hybridWrap, Machine.comp,
    StateT.run, StateT.map, StateT.lift, Functor.map, Equiv.prodAssoc, queryAdv]
  erw [Machine.closeEval_bind, Machine.closeEval_map, Machine.runFrom_bind, Machine.runFrom_map,
    Machine.runFrom_query]
  simp only [Machine.runFrom_pure, Machine.closeEval_bind, Machine.closeEval_map]
  simp_rw [Machine.closeEval_pure]
  erw [closeEval_corruptRouter_multiSessionProtocol_inr]
  rcases a with ⟨i, ⟨s, x⟩⟩ | ⟨s, b⟩
  · by_cases hi : i ∈ C <;>
      simp only [hi, ↓reduceIte, PMF.pure_map, PMF.pure_bind] <;>
      rfl
  · simp only [PMF.pure_map, PMF.pure_bind]; rfl

private theorem dhMultiIdealMachine_handle_inl_of_mem (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∈ C) (req : SubSessionInput SID KeGroupInput)
    (s : (dhMultiIdealMachine F gen SID κ C).State) :
    ((dhMultiIdealMachine F gen SID κ C).handle (.inl (i, req))).run s = pure (none, s) := by
  rw [execMachine_handle_inl_of_mem _ _ _ _ hi]; rfl

/-- Ideal-machine party handler for `.params` at an uncorrupted party. -/
theorem dhMultiIdealMachine_handle_inl_params (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∉ C) (sid : SID) (sim : List (SID × DhSimState))
    (ke : KeGroupMultiState F SID) :
    Machine.closeEval
      (((dhMultiIdealMachine F gen SID κ C).handle (.inl (i, ⟨sid, .params⟩))).run (sim, ke)) =
    PMF.pure (some (.inl ke.desc), (sim, ke)) := by
  erw [execMachine_handle_inl_of_notMem _ _ _ _ hi, Machine.closeEval_map]
  change (Machine.closeEval (ProbOracleComp.sample (KeGroupMultiState.input i ⟨sid, .params⟩
    ke))).map _ = _
  rw [Machine.closeEval_sample]
  dsimp only [KeGroupMultiState.input]
  erw [ProbComp.eval_pure, PMF.pure_map]
  rfl

private theorem dhMultiIdealMachine_handle_inl_key_external (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∉ C) (sid : SID) (sim : List (SID × DhSimState))
    (ke : KeGroupMultiState F SID) (hext : ke.external = true) :
    Machine.closeEval
      (((dhMultiIdealMachine F gen SID κ C).handle (.inl (i, ⟨sid, .key⟩))).run (sim, ke)) =
    let ke0 := (assocGet ke.sessions sid).getD ke.emptySession
    let (out, ke1) := KeState.input i ke0
    PMF.pure (Sum.inr <$> out, (sim, { ke with sessions := assocSet ke.sessions sid ke1 })) := by
  erw [execMachine_handle_inl_of_notMem _ _ _ _ hi, Machine.closeEval_map]
  change (Machine.closeEval (ProbOracleComp.sample (KeGroupMultiState.input i ⟨sid, .key⟩
    ke))).map _ = _
  rw [Machine.closeEval_sample]
  simp only [KeGroupMultiState.input, KeGroupMultiState.resolveKey, hext]
  erw [ProbComp.eval_pure, PMF.pure_map]

/-- Ideal-machine corrupt-party network-channel input handler. -/
theorem dhMultiIdealMachine_handle_inr_inl (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (req : SubSessionInput SID KeGroupInput)
    (s : (dhMultiIdealMachine F gen SID κ C).State) :
    ((dhMultiIdealMachine F gen SID κ C).handle (.inr (.inl (i, req)))).run s =
      pure (.inl none, s) := by
  rcases s with ⟨sim, ke⟩
  dsimp only [dhMultiIdealMachine, execMachine, dhMultiSim, liftAdversary,
    Machine.comp, Machine.liftRight, StateT.run, liftNet, Machine.liftRightProgram]
  erw [Machine.runFrom_pure]
  rfl

/-- Closed evaluation of a corrupted ideal functionality backdoor query. -/
private theorem closeEval_corruptRouter_ideal_inr {n : ℕ} (C : Finset (Fin n))
    {In Out BackQ BackR : Type} (F : IdealFunctionality n In Out BackQ BackR)
    (κ : ℕ) (q : BackQ) (s : F.State) :
    Machine.closeEval (((corruptRouter C (F.toProtocol κ C)).handle (.inr (.inr q))).run s) =
      ((F.onBackdoor q).run s).eval.map fun y => (.inr y.1, y.2) := by
  erw [corruptRouter_handle_inr_inr]
  dsimp only [IdealFunctionality.toProtocol, StateT.map, StateT.run, Functor.map]
  erw [Machine.closeEval_bind, Machine.closeEval_sample]
  exact congrArg (PMF.bind ((F.onBackdoor q).run s).eval) (funext fun a => by
    erw [Machine.closeEval_pure]; rfl)

/-- Ideal-machine environment query for group parameters. -/
theorem dhMultiIdealMachine_handle_inr_inr_inl (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2))
    (sim : List (SID × DhSimState)) (ke : KeGroupMultiState F SID) :
    Machine.closeEval
      (((dhMultiIdealMachine F gen SID κ C).handle (.inr (.inr (.inl ())))).run (sim, ke)) =
    PMF.pure ((Sum.inr (.inl (some ke.desc)) : DhMultiRealR F), (sim, ke)) := by
  erw [execMachine_handle_inr, Machine.closeEval_map, closeEval_runFrom_liftNet]
  dsimp only [liftAdversary, Machine.liftRight, dhMultiSim, StateT.run]
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  have hq : Machine.closeEval
      (((corruptRouter C ((fkeGroupMulti F gen SID).toProtocol κ C)).handle
        (.inr (.inr (.inl ())))).run ke) =
      PMF.pure (.inr { desc := ke.desc, req0 := false, req1 := false }, ke) := by
    erw [closeEval_corruptRouter_ideal_inr C (fkeGroupMulti F gen SID) κ (.inl ()) ke]
    simp only [fkeGroupMulti, KeGroupMultiState.backdoor, StateT.run, ProbComp.eval_pure,
      PMF.pure_map]
    rfl
  erw [hq, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
  rfl

/-- Closed execution of `dhMultiCallBackdoors` on a subsession's ideal key-exchange state. -/
theorem runWith_dhMultiCallBackdoors (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2))
    (sid : SID) (qs : List KeBackdoor) (ke : KeGroupMultiState F SID) (ke0 : KeState)
    (hcur : (assocGet ke.sessions sid).getD ke.emptySession = ke0) :
    ProbOracleComp.runWith
      (fun q t => Machine.closeEval
        (((corruptRouter C ((fkeGroupMulti F gen SID).toProtocol κ C)).handle (.inr q)).run t))
      (dhMultiCallBackdoors F sid qs) ke =
    let sess' := if qs = [] then ke.sessions
      else assocSet ke.sessions sid (qs.foldl (fun kst b =>
        (KeState.backdoor (fun _ w => F.isElem (ke.desc, w)) b kst).2) ke0)
    PMF.pure ((), { ke with sessions := sess' }) := by
  induction qs generalizing ke ke0 with
  | nil =>
    simp only [dhMultiCallBackdoors, List.foldlM_nil]
    erw [ProbOracleComp.runWith_pure]
    rfl
  | cons q qs ih =>
    dsimp only [dhMultiCallBackdoors, List.foldlM_cons]
    erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
    let step := KeState.backdoor (fun _ w => F.isElem (ke.desc, w)) q ke0
    let sess1 := assocSet ke.sessions sid step.2
    have hq : Machine.closeEval
        (((corruptRouter C ((fkeGroupMulti F gen SID).toProtocol κ C)).handle
          (.inr (.inr (.inr ⟨sid, q⟩)))).run ke) =
        PMF.pure (.inr { desc := ke.desc, req0 := step.1.1, req1 := step.1.2 },
          { ke with sessions := sess1 }) := by
      erw [closeEval_corruptRouter_ideal_inr C (fkeGroupMulti F gen SID) κ (.inr ⟨sid, q⟩) ke]
      simp [fkeGroupMulti, KeGroupMultiState.backdoor, hcur, step, sess1, StateT.run,
        ProbComp.eval_pure, PMF.pure_map]
      rfl
    erw [hq, PMF.pure_map, PMF.pure_bind]
    dsimp only [Prod.map, id]
    let ke' : KeGroupMultiState F SID := { ke with sessions := sess1 }
    have hcur' : (assocGet ke'.sessions sid).getD ke'.emptySession = step.2 := by
      simp [ke', sess1, KeGroupMultiState.emptySession]
    erw [ih ke' step.2 hcur']
    cases qs with
    | nil => rfl
    | cons q2 qs2 => simp [step, ke', sess1, assocSet_assocSet_self]

/-- Closed one-step status query against `fkeGroupMulti` under `corruptRouter C`. -/
private theorem closeEval_corruptRouter_ideal_status (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2))
    (sid : SID) (ke : KeGroupMultiState F SID) :
    let sessInit := assocSet ke.sessions sid ((assocGet ke.sessions sid).getD ke.emptySession)
    Machine.closeEval
        (((corruptRouter C ((fkeGroupMulti F gen SID).toProtocol κ C)).handle
          (.inr (.inr (.inr ⟨sid, .status⟩)))).run ke) =
      PMF.pure (.inr { desc := ke.desc
                       req0 := ((assocGet ke.sessions sid).getD ke.emptySession).req0
                       req1 := ((assocGet ke.sessions sid).getD ke.emptySession).req1 },
        { ke with sessions := sessInit }) := by
  erw [closeEval_corruptRouter_ideal_inr C (fkeGroupMulti F gen SID) κ (.inr ⟨sid, .status⟩) ke]
  simp [fkeGroupMulti, KeGroupMultiState.backdoor, KeState.backdoor, StateT.run, ProbComp.eval_pure,
    PMF.pure_map]
  rfl

/-- Common closed one-step reduction preamble for `dhMultiIdealMachine` duplex queries. -/
theorem closeEval_dhMultiIdealMachine_inr_inr_inr_preamble (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2))
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (sim : List (SID × DhSimState)) (ke : KeGroupMultiState F SID) :
    let sid := routedNetSID a
    let sess := (assocGet sim sid).getD { auth := { secParam := κ } }
    let ke0 := (assocGet ke.sessions sid).getD ke.emptySession
    let sessInit := assocSet ke.sessions sid ke0
    let ke' : KeGroupMultiState F SID := { ke with sessions := sessInit }
    Machine.closeEval
        (((dhMultiIdealMachine F gen SID κ C).handle (.inr (.inr (.inr a)))).run (sim, ke)) =
      PMF.map
        (fun ((r, sA), sP) => (r, (sA, sP)))
        (ProbOracleComp.runWith
          (fun q t => Machine.closeEval
            (((corruptRouter C ((fkeGroupMulti F gen SID).toProtocol κ C)).handle
              (.inr q)).run t))
          (if C ≠ ∅ ∨ ke0.req0 ∨ ke0.req1 then do
            let e ← ProbOracleComp.sample (dhResolveExps F κ ke.desc sess.exps)
            let auth₁ := dhSyncAuth F C { desc := ke.desc, req0 := ke0.req0, req1 := ke0.req1 }
              e { sess.auth with secParam := κ }
            let step := DuplexState.routed (fun _ _ => true) C (routedNetToSingle a) auth₁
            dhMultiCallBackdoors F sid (dhFlushBackdoor F C ke.desc e step.2)
            pure (Sum.inr (Sum.inr step.1), assocSet sim sid { exps := some e, auth := step.2 })
          else
            let step := DuplexState.routed (fun _ _ => true) C (routedNetToSingle a)
              { sess.auth with secParam := κ }
            pure (Sum.inr (Sum.inr step.1),
              assocSet sim sid { sess with auth := step.2 }))
          ke') := by
  erw [execMachine_handle_inr, Machine.closeEval_map, closeEval_runFrom_liftNet]
  dsimp only [liftAdversary, Machine.liftRight, dhMultiSim, StateT.run]
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    closeEval_corruptRouter_ideal_status F gen κ C (routedNetSID a) ke, PMF.pure_bind]

private theorem dhMultiIdealMachine_handle_inr_inr_inr (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2))
    (hC : C.Nonempty)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (sim : List (SID × DhSimState)) (ke : KeGroupMultiState F SID) (hsec : ke.secParam = κ) :
    Machine.closeEval
      (((dhMultiIdealMachine F gen SID κ C).handle (.inr (.inr (.inr a)))).run (sim, ke)) =
    let sid := routedNetSID a
    let sess := (assocGet sim sid).getD { auth := { secParam := κ } }
    let ke0 := (assocGet ke.sessions sid).getD ke.emptySession
    (dhResolveExps F κ ke.desc sess.exps).eval.map fun e =>
      let res := dhMultiIdealDuplexStep F κ C (routedNetToSingle a) e sess ke.desc ke0
      ((Sum.inr (.inr res.1) : DhMultiRealR F),
        (assocSet sim sid res.2.1, { ke with sessions := assocSet ke.sessions sid res.2.2 })) := by
  have hne : C ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr hC
  let sessInit := assocSet ke.sessions (routedNetSID a)
    ((assocGet ke.sessions (routedNetSID a)).getD ke.emptySession)
  let ke' : KeGroupMultiState F SID := { ke with sessions := sessInit }
  rw [closeEval_dhMultiIdealMachine_inr_inr_inr_preamble]
  simp only [hne, ne_eq, not_false_eq_true, true_or, ↓reduceIte]
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.map_bind, PMF.bind_bind,
    ← PMF.bind_pure_comp]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun e _ => ?_
  dsimp only [dhMultiIdealDuplexStep, Function.comp_apply]
  erw [PMF.pure_bind]
  dsimp only
  have hcur : (assocGet ke'.sessions (routedNetSID a)).getD ke'.emptySession =
      (assocGet ke.sessions (routedNetSID a)).getD ke.emptySession := by
    simp [ke', sessInit, KeGroupMultiState.emptySession]
  erw [ProbOracleComp.runWith_bind, runWith_dhMultiCallBackdoors F gen κ C (routedNetSID a) _ ke' _
    hcur, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
  simp only [ke', sessInit]
  split_ifs with hqs
  · rw [hqs]; simp [KeGroupMultiState.emptySession, hsec]; rfl
  · simp [assocSet_assocSet_self, KeGroupMultiState.emptySession, hsec]; rfl

/-! ### Steps A–E: exact corrupted-session equivalence -/

/-- Stepwise simulation linking `(parFinLazy fun _ => M₀) ∘ M₁` to closed oracle `M₂` under a
probabilistic/deterministic-or-lazy-query invariant `Inv`. -/
theorem eval_runFrom_eq_parFinLazy_comp_prob_inv {SID ιE α β : Type} [DecidableEq SID]
    {E : ιE → Type} {M₀ : Machine OracleSpec.empty (fun _ : Unit => α)}
    (M₁ : Machine (SSP.dynSessionSpec SID (fun _ : Unit => α)) E)
    (M₂ : Machine OracleSpec.empty E)
    (Inv : (SSP.parFinLazy fun _ : SID => M₀).State → M₁.State → M₂.State → Prop)
    (hstep : ∀ s0 s1 s2, Inv s0 s1 s2 → ∀ q : ιE,
      (∃ r s1' s2', (M₁.handle q).run s1 = pure (r, s1') ∧
        Machine.closeEval ((M₂.handle q).run s2) = PMF.pure (r, s2') ∧ Inv s0 s1' s2') ∨
      (∃ (p : ProbComp (E q × M₁.State)) (g : M₁.State → M₂.State),
        (M₁.handle q).run s1 = ProbOracleComp.sample p ∧
        Machine.closeEval ((M₂.handle q).run s2) = p.eval.map (fun y => (y.1, g y.2)) ∧
        ∀ y ∈ p.eval.support, Inv s0 y.2 (g y.2)) ∨
      (∃ (sid : SID) (f1 : α → E q × M₁.State) (f2 : α → M₂.State),
        (M₁.handle q).run s1 =
          ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => α)) (sid, ()) >>=
            (fun a => pure (f1 a)) ∧
        Machine.closeEval ((M₂.handle q).run s2) =
          (Machine.closeEval (((SSP.parFinLazy fun _ : SID => M₀).handle (sid, ())).run s0)).map
            (fun y => ((f1 y.1).1, f2 y.1)) ∧
        ∀ y ∈ (Machine.closeEval
            (((SSP.parFinLazy fun _ : SID => M₀).handle (sid, ())).run s0)).support,
          Inv y.2 (f1 y.1).2 (f2 y.1)))
    (cont : ProbOracleComp E β) (s0 : (SSP.parFinLazy fun _ : SID => M₀).State)
    (s1 : M₁.State) (s2 : M₂.State) (hinv : Inv s0 s1 s2) :
    (Machine.closeEval
      ((SSP.parFinLazy fun _ : SID => M₀).runFrom (M₁.runFrom cont s1) s0)).map
        (fun ((b, _), _) => b) =
    (Machine.closeEval (M₂.runFrom cont s2)).map Prod.fst := by
  refine eval_runFrom_parFinLazy_comp_induction M₁
    (fun _ s2 c => (Machine.closeEval (M₂.runFrom c s2)).map Prod.fst)
    Inv (fun _ s2 b => map_closeEval_machine_pure M₂ b s2)
    (fun _ s2 m k => map_closeEval_machine_coin M₂ m k s2) ?_ cont s0 s1 s2 hinv
  intro s0 s1 s2 q k hinv ih
  rw [runFrom_query_bind M₂]
  rcases hstep s0 s1 s2 hinv q with ⟨r, s1', s2', h1, h2, hinv'⟩ | ⟨p, g, h1, h2, hinv'⟩ |
      ⟨sid, f1, f2, h1, h2, hinv'⟩
  · rw [h1, pure_bind, Machine.closeEval_bind, h2, PMF.map_bind, PMF.pure_bind]
    exact ih r s0 s1' s2' hinv'
  · rw [h1]
    erw [Machine.runFrom_bind, Machine.runFrom_sample, Machine.closeEval_bind,
      Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample, h2, PMF.map_bind,
      PMF.map_bind, PMF.bind_map, PMF.bind_map]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun y hy =>
      ih y.1 s0 y.2 (g y.2) (hinv' y hy)
  · rw [h1, bind_assoc]; simp_rw [pure_bind]
    erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
      Machine.closeEval_bind, h2, PMF.map_bind, PMF.map_bind, PMF.bind_map]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun y hy =>
      ih (f1 y.1).1 y.2 (f1 y.1).2 (f2 y.1) (hinv' y hy)

private theorem eval_runFrom_eq_parFinLazy_comp_inv {SID ιE α β : Type} [DecidableEq SID]
    {E : ιE → Type} {M₀ : Machine OracleSpec.empty (fun _ : Unit => α)}
    (M₁ : Machine (SSP.dynSessionSpec SID (fun _ : Unit => α)) E)
    (M₂ : Machine OracleSpec.empty E)
    (Inv : (SSP.parFinLazy fun _ : SID => M₀).State → M₁.State → M₂.State → Prop)
    (hstep : ∀ s0 s1 s2, Inv s0 s1 s2 → ∀ q : ιE,
      (∃ r s1' s2', (M₁.handle q).run s1 = pure (r, s1') ∧
        Machine.closeEval ((M₂.handle q).run s2) = PMF.pure (r, s2') ∧ Inv s0 s1' s2') ∨
      (∃ (sid : SID) (f1 : α → E q × M₁.State) (f2 : α → M₂.State),
        (M₁.handle q).run s1 =
          ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => α)) (sid, ()) >>=
            (fun a => pure (f1 a)) ∧
        Machine.closeEval ((M₂.handle q).run s2) =
          (Machine.closeEval (((SSP.parFinLazy fun _ : SID => M₀).handle (sid, ())).run s0)).map
            (fun y => ((f1 y.1).1, f2 y.1)) ∧
        ∀ y ∈ (Machine.closeEval
            (((SSP.parFinLazy fun _ : SID => M₀).handle (sid, ())).run s0)).support,
          Inv y.2 (f1 y.1).2 (f2 y.1)))
    (cont : ProbOracleComp E β) (s0 : (SSP.parFinLazy fun _ : SID => M₀).State)
    (s1 : M₁.State) (s2 : M₂.State) (hinv : Inv s0 s1 s2) :
    (Machine.closeEval
      ((SSP.parFinLazy fun _ : SID => M₀).runFrom (M₁.runFrom cont s1) s0)).map
        (fun ((b, _), _) => b) =
    (Machine.closeEval (M₂.runFrom cont s2)).map Prod.fst :=
  eval_runFrom_eq_parFinLazy_comp_prob_inv M₁ M₂ Inv
    (fun s0 s1 s2 h q => by
      rcases hstep s0 s1 s2 h q with h1 | h2
      · exact .inl h1
      · exact .inr (.inr h2))
    cont s0 s1 s2 hinv

private structure RealLazyInv (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] (κ : ℕ) (d : F.Desc)
    (s0 : (SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).State)
    (s1 : List (SID × DhSessionState) × (SID → Option DuplexState))
    (s2 : DhMultiState F SID × (SID → Option DuplexState)) : Prop where
  secEq : s2.1.secParam = κ
  descEq : s2.1.desc = d
  authsEq : s1.2 = s2.2
  sessEq : ∀ sid, (assocGet s1.1 sid).getD {} = (assocGet s2.1.sessions sid).getD {}
  expsEq : ∀ sid, ((assocGet s2.1.sessions sid).getD {}).exps = s0 sid
  s0Lt : ∀ sid e, s0 sid = some e → e.exp0 < F.order d ∧ e.exp1 < F.order d

private theorem realLazyInv_key_step (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2))
    (d : F.Desc) (i : Fin 2) (hi : i ∉ C) (sid : SID)
    (s0 : (SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).State)
    (sessMap : List (SID × DhSessionState)) (sm : DhMultiState F SID)
    (auths :
      (IdealFunctionality.multiSessionProtocol SID (fauthDuplex fun _ _ => true) κ C).State)
    (hinv : RealLazyInv F κ d s0 (sessMap, auths) (sm, auths)) :
    let f1 := fun e : DhExps =>
      let sess := (assocGet sessMap sid).getD {}
      let st := (auths sid).getD { secParam := κ }
      let (out, (sess', st')) := dhMultiRealKeyStep F d i e sess st
      (out, (assocSet sessMap sid sess', Function.update auths sid (some st')))
    let f2 := fun e : DhExps =>
      let res := dhMultiRealKeyStep F sm.desc i e ((assocGet sm.sessions sid).getD {})
        ((auths sid).getD { secParam := κ })
      ({ sm with sessions := assocSet sm.sessions sid res.2.1 },
        Function.update auths sid (some res.2.2))
    Machine.closeEval (((dhMultiRealMachine F gen SID κ C).handle (.inl (i, ⟨sid, .key⟩))).run
      (sm, auths)) =
      (Machine.closeEval (((SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).handle
        (sid, ())).run s0)).map (fun y => ((f1 y.1).1, f2 y.1)) ∧
    ∀ y ∈ (Machine.closeEval (((SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).handle
        (sid, ())).run s0)).support, RealLazyInv F κ d y.2 (f1 y.1).2 (f2 y.1) := by
  have hres : dhResolveExps F sm.secParam sm.desc ((assocGet sm.sessions sid).getD {}).exps =
      dhResolveExps F κ d (s0 sid) := by
    rw [hinv.secEq, hinv.descEq, hinv.expsEq sid]
  have heval := eval_dhResolveExps_eq_map_fst F κ d sid s0 hinv.s0Lt
  refine ⟨?_, ?_⟩
  · erw [dhMultiRealMachine_handle_inl_key F gen κ C hi sid sm auths]
    rw [hres, heval, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun y => ?_)
    dsimp only [Function.comp_apply, Prod.fst]
    rw [hinv.descEq, hinv.sessEq sid]
    rfl
  · intro y hy
    obtain ⟨hylt, -, hy2⟩ := dhExpsUnit_support_spec F κ d sid s0 hinv.s0Lt hy
    refine ⟨hinv.secEq, hinv.descEq, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [hinv.descEq, hinv.sessEq sid]
    · intro sid'
      by_cases hs' : sid' = sid
      · subst hs'
        dsimp only
        simp only [assocGet_assocSet_self, Option.getD_some]
        rw [hinv.descEq, hinv.sessEq sid']
      · dsimp only
        simp [hs', hinv.sessEq sid']
    · intro sid'
      dsimp only
      rw [hy2]
      by_cases hs' : sid' = sid
      · subst hs'
        simp only [assocGet_assocSet_self, Option.getD_some, dhMultiRealKeyStep]
        erw [Function.update_self]
        split_ifs <;> fin_cases i <;> rfl
      · erw [Function.update_of_ne hs']
        simp [hs', hinv.expsEq sid']
    · intro sid' e' he'
      rw [hy2] at he'
      by_cases hs' : sid' = sid
      · subst hs'
        erw [Function.update_self] at he'
        cases he'
        exact hylt
      · erw [Function.update_of_ne hs'] at he'
        exact hinv.s0Lt sid' e' he'

private theorem eval_run_dhMultiRealMachine_eq_parFinLazy (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2))
    (d : F.Desc) (cont : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput)
      (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)) Bool) :
    (Machine.closeEval ((dhMultiRealMachine F gen SID κ C).runFrom cont
      ({ secParam := κ, desc := d }, fun _ => none))).map Prod.fst =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).runFrom
      ((dhMultiRealLazyOracle F SID κ C d false).runFrom cont ([], fun _ => none))
      (fun _ => none))).map (fun x => x.1.1) := by
  symm
  refine eval_runFrom_eq_parFinLazy_comp_inv
    (dhMultiRealLazyOracle F SID κ C d false) (dhMultiRealMachine F gen SID κ C)
    (RealLazyInv F κ d) ?_ cont (fun _ => none) ([], fun _ => none)
    ({ secParam := κ, desc := d }, fun _ => none)
    ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ h => by cases h⟩
  intro s0 ⟨sessMap, auths₁⟩ ⟨sm, auths₂⟩ hinv q
  have hauth : auths₁ = auths₂ := hinv.authsEq
  subst hauth
  rcases q with ⟨i, ⟨sid, inp⟩⟩ | ⟨i, req⟩ | ⟨⟨⟩ | a⟩
  · by_cases hi : i ∈ C
    · exact .inl ⟨none, (sessMap, auths₁), (sm, auths₁),
        by simp [dhMultiRealLazyOracle, StateT.run, hi],
        by erw [dhMultiRealMachine_handle_inl_of_mem _ _ _ _ hi, Machine.closeEval_pure],
        hinv⟩
    · cases inp with
      | params =>
        exact .inl ⟨some (.inl d), (sessMap, auths₁), (sm, auths₁),
          by simp [dhMultiRealLazyOracle, StateT.run, hi],
          by erw [dhMultiRealMachine_handle_inl_params _ _ _ _ hi, Machine.closeEval_pure]
             dsimp only; rw [hinv.descEq],
          hinv⟩
      | key =>
        have hk := realLazyInv_key_step F gen κ C d i hi sid s0 sessMap sm auths₁ hinv
        refine .inr ⟨sid,
          fun e =>
            let sess := (assocGet sessMap sid).getD {}
            let st := (auths₁ sid).getD { secParam := κ }
            let (out, (sess', st')) := dhMultiRealKeyStep F d i e sess st
            (out, (assocSet sessMap sid sess', Function.update auths₁ sid (some st'))),
          fun e =>
            let res := dhMultiRealKeyStep F sm.desc i e ((assocGet sm.sessions sid).getD {})
              ((auths₁ sid).getD { secParam := κ })
            ({ sm with sessions := assocSet sm.sessions sid res.2.1 },
              Function.update auths₁ sid (some res.2.2)),
          by simp [dhMultiRealLazyOracle, StateT.run, hi], hk.1, hk.2⟩
  · exact .inl ⟨.inl none, (sessMap, auths₁), (sm, auths₁), rfl,
      by erw [dhMultiRealMachine_handle_inr_inl, Machine.closeEval_pure]; rfl, hinv⟩
  · exact .inl ⟨.inr (.inl (some d)), (sessMap, auths₁), (sm, auths₁), rfl,
      by erw [dhMultiRealMachine_handle_inr_inr_inl, Machine.closeEval_pure]
         dsimp only; rw [hinv.descEq],
      hinv⟩
  · refine .inl ⟨.inr (.inr (dhMultiRealDuplexOut κ C a auths₁).1),
      (sessMap, (dhMultiRealDuplexOut κ C a auths₁).2),
      (sm, (dhMultiRealDuplexOut κ C a auths₁).2), rfl, ?_, ?_⟩
    · erw [dhMultiRealMachine_handle_inr_inr_inr]
      rcases a with ⟨i, ⟨s, x⟩⟩ | ⟨s, b⟩
      · by_cases hi : i ∈ C
        · simp [dhMultiRealDuplexOut, hi]; rfl
        · simp [dhMultiRealDuplexOut, hi]
      · rfl
    · exact ⟨hinv.secEq, hinv.descEq, rfl, hinv.sessEq, hinv.expsEq, hinv.s0Lt⟩

private structure IdealLazyInv (F : DecodablePrimeOrderGroupFamily) {SID : Type}
    [DecidableEq SID] (κ : ℕ) (d : F.Desc)
    (s0 : (SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).State)
    (s1 : List (SID × DhSimState) × List (SID × KeState))
    (s2 : List (SID × DhSimState) × KeGroupMultiState F SID) : Prop where
  secEq : s2.2.secParam = κ
  extTrue : s2.2.external = true
  descEq : s2.2.desc = d
  simEq : s1.1 = s2.1
  keEq : ∀ sid,
    (assocGet s1.2 sid).getD { secParam := κ, external := true, key := none } =
      (assocGet s2.2.sessions sid).getD s2.2.emptySession
  expsEq : ∀ sid, ((assocGet s2.1 sid).getD { auth := { secParam := κ } }).exps = s0 sid
  s0Lt : ∀ sid e, s0 sid = some e → e.exp0 < F.order d ∧ e.exp1 < F.order d

private theorem idealLazyInv_duplex_step (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2))
    (hC : C.Nonempty)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (d : F.Desc) (s0 : (SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).State)
    (simMap : List (SID × DhSimState)) (keMap : List (SID × KeState))
    (sim : List (SID × DhSimState)) (ke : KeGroupMultiState F SID)
    (hinv : IdealLazyInv F κ d s0 (simMap, keMap) (sim, ke)) :
    let sid := routedNetSID a
    let f1 := fun e : DhExps =>
      let sim0 := (assocGet simMap sid).getD { auth := { secParam := κ } }
      let ke0 := (assocGet keMap sid).getD { secParam := κ, external := true, key := none }
      let (r, (sim1, ke1)) := dhMultiIdealDuplexStep F κ C (routedNetToSingle a) e sim0 d ke0
      ((Sum.inr (.inr r) : DhMultiRealR F), (assocSet simMap sid sim1, assocSet keMap sid ke1))
    let f2 := fun e : DhExps =>
      let sess := (assocGet sim sid).getD { auth := { secParam := κ } }
      let ke0 := (assocGet ke.sessions sid).getD ke.emptySession
      let res := dhMultiIdealDuplexStep F κ C (routedNetToSingle a) e sess ke.desc ke0
      (assocSet sim sid res.2.1, { ke with sessions := assocSet ke.sessions sid res.2.2 })
    Machine.closeEval (((dhMultiIdealMachine F gen SID κ C).handle (.inr (.inr (.inr a)))).run
      (sim, ke)) =
      (Machine.closeEval (((SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).handle
        (sid, ())).run s0)).map (fun y => ((f1 y.1).1, f2 y.1)) ∧
    ∀ y ∈ (Machine.closeEval (((SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).handle
        (sid, ())).run s0)).support, IdealLazyInv F κ d y.2 (f1 y.1).2 (f2 y.1) := by
  let sid := routedNetSID a
  have hres : dhResolveExps F κ ke.desc
      ((assocGet sim (routedNetSID a)).getD { auth := { secParam := κ } }).exps =
      dhResolveExps F κ d (s0 (routedNetSID a)) := by
    rw [hinv.descEq, hinv.expsEq (routedNetSID a)]
  have heval := eval_dhResolveExps_eq_map_fst F κ d (routedNetSID a) s0 hinv.s0Lt
  have hsim : simMap = sim := hinv.simEq
  refine ⟨?_, ?_⟩
  · erw [dhMultiIdealMachine_handle_inr_inr_inr F gen κ C hC a sim ke hinv.secEq]
    dsimp only
    rw [hres, heval, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun y => ?_)
    dsimp only [Function.comp_apply, Prod.fst]
    rw [hsim, hinv.descEq, hinv.keEq (routedNetSID a)]
    rfl
  · intro y hy
    obtain ⟨hylt, -, hy2⟩ := dhExpsUnit_support_spec F κ d (routedNetSID a) s0 hinv.s0Lt hy
    refine ⟨hinv.secEq, hinv.extTrue, hinv.descEq, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [hsim, hinv.descEq, hinv.keEq (routedNetSID a)]
    · intro sid'
      dsimp only
      by_cases hs' : sid' = routedNetSID a
      · subst hs'
        rw [assocGet_assocSet_self, assocGet_assocSet_self, Option.getD_some, Option.getD_some,
          hsim, hinv.descEq, hinv.keEq (routedNetSID a)]
      · rw [assocGet_assocSet_ne _ hs', assocGet_assocSet_ne _ hs']
        exact hinv.keEq sid'
    · intro sid'
      dsimp only
      rw [hy2]
      by_cases hs' : sid' = routedNetSID a
      · subst hs'
        simp only [assocGet_assocSet_self, Option.getD_some, dhMultiIdealDuplexStep]
        erw [Function.update_self]
      · rw [assocGet_assocSet_ne _ hs']
        erw [Function.update_of_ne hs']
        exact hinv.expsEq sid'
    · intro sid' e' he'
      rw [hy2] at he'
      by_cases hs' : sid' = routedNetSID a
      · subst hs'
        erw [Function.update_self] at he'
        cases he'
        exact hylt
      · erw [Function.update_of_ne hs'] at he'
        exact hinv.s0Lt sid' e' he'

private theorem eval_run_dhMultiIdealMachine_eq_parFinLazy_key
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (hext : decide (C ≠ ∅) = true)
    (s0 : (SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).State)
    (simMap : List (SID × DhSimState)) (keMap : List (SID × KeState))
    (ke : KeGroupMultiState F SID)
    (hinv : IdealLazyInv F κ d s0 (simMap, keMap) (simMap, ke))
    (i : Fin 2) (hi : i ∉ C) (sid : SID) :
    ∃ r s1' s2',
      ((dhMultiIdealLazyOracle F SID κ C d false).handle (.inl (i, ⟨sid, .key⟩))).run
        (simMap, keMap) = pure (r, s1') ∧
      Machine.closeEval (((dhMultiIdealMachine F gen SID κ C).handle
        (.inl (i, ⟨sid, .key⟩))).run (simMap, ke)) = pure (r, s2') ∧
      IdealLazyInv F κ d s0 s1' s2' := by
  let ke0 := (assocGet keMap sid).getD
    { secParam := κ, external := decide (C ≠ ∅), key := none }
  let keNext : KeGroupMultiState F SID :=
    { secParam := ke.secParam, external := ke.external, desc := ke.desc
      sessions := assocSet ke.sessions sid
        (KeState.input i ((assocGet ke.sessions sid).getD ke.emptySession)).2 }
  refine ⟨Sum.inr <$> (KeState.input i ke0).1,
    (simMap, assocSet keMap sid (KeState.input i ke0).2), (simMap, keNext), ?_, ?_, ?_⟩
  · simp [dhMultiIdealLazyOracle, StateT.run, hi, ke0]
  · erw [dhMultiIdealMachine_handle_inl_key_external _ _ _ _ hi _ _ _ hinv.extTrue]
    dsimp only [keNext, ke0]
    rw [← hinv.keEq sid, ← hext]
    rfl
  · refine ⟨hinv.secEq, hinv.extTrue, hinv.descEq, rfl, fun sid' => ?_,
      hinv.expsEq, hinv.s0Lt⟩
    by_cases hs' : sid' = sid
    · dsimp only [keNext]
      rw [hs', assocGet_assocSet_self, assocGet_assocSet_self, Option.getD_some,
        Option.getD_some, ← hinv.keEq sid, ← hext]
    · dsimp only [keNext]
      rw [assocGet_assocSet_ne _ hs', assocGet_assocSet_ne _ hs']
      exact hinv.keEq sid'

private theorem eval_run_dhMultiIdealMachine_eq_parFinLazy_step
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2)) (hC : C.Nonempty) (d : F.Desc)
    (hext : decide (C ≠ ∅) = true)
    (s0 : (SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).State)
    (s1 : List (SID × DhSimState) × List (SID × KeState))
    (s2 : List (SID × DhSimState) × KeGroupMultiState F SID)
    (hinv : IdealLazyInv F κ d s0 s1 s2)
    (q : (Fin 2 × SubSessionInput SID KeGroupInput) ⊕ DhMultiRealQ SID) :
    (∃ r s1' s2',
      ((dhMultiIdealLazyOracle F SID κ C d false).handle q).run s1 = pure (r, s1') ∧
      Machine.closeEval (((dhMultiIdealMachine F gen SID κ C).handle q).run s2) =
        pure (r, s2') ∧
      IdealLazyInv F κ d s0 s1' s2') ∨
    (∃ (sid : SID)
        (f1 : DhExps →
          execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) (DhMultiRealQ SID)
            (DhMultiRealR F) q × (List (SID × DhSimState) × List (SID × KeState)))
        (f2 : DhExps → List (SID × DhSimState) × KeGroupMultiState F SID),
      ((dhMultiIdealLazyOracle F SID κ C d false).handle q).run s1 =
        ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhExps)) (sid, ())
          >>= (fun a => pure (f1 a)) ∧
      Machine.closeEval (((dhMultiIdealMachine F gen SID κ C).handle q).run s2) =
        (Machine.closeEval (((SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).handle
          (sid, ())).run s0)).map (fun y => ((f1 y.1).1, f2 y.1)) ∧
      ∀ y ∈ (Machine.closeEval (((SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).handle
          (sid, ())).run s0)).support,
        IdealLazyInv F κ d y.2 (f1 y.1).2 (f2 y.1)) := by
  rcases s1 with ⟨simMap, keMap⟩
  rcases s2 with ⟨sim, ke⟩
  change KeGroupMultiState F SID at ke
  have hsim : simMap = sim := hinv.simEq
  subst hsim
  rcases q with ⟨i, ⟨sid, inp⟩⟩ | ⟨i, req⟩ | ⟨⟨⟩ | a⟩
  · by_cases hi : i ∈ C
    · exact .inl ⟨none, (simMap, keMap), (simMap, ke),
        by simp [dhMultiIdealLazyOracle, StateT.run, hi],
        by
          erw [dhMultiIdealMachine_handle_inl_of_mem _ _ _ _ hi, Machine.closeEval_pure]
          rfl,
        hinv⟩
    · cases inp with
      | params =>
        exact .inl ⟨some (.inl d), (simMap, keMap), (simMap, ke),
          by simp [dhMultiIdealLazyOracle, StateT.run, hi],
          by erw [dhMultiIdealMachine_handle_inl_params _ _ _ _ hi, hinv.descEq]; rfl, hinv⟩
      | key =>
        exact .inl (eval_run_dhMultiIdealMachine_eq_parFinLazy_key F gen κ C d hext s0
          simMap keMap ke hinv i hi sid)
  · exact .inl ⟨.inl none, (simMap, keMap), (simMap, ke), rfl,
      by erw [dhMultiIdealMachine_handle_inr_inl, Machine.closeEval_pure]; rfl, hinv⟩
  · exact .inl ⟨.inr (.inl (some d)), (simMap, keMap), (simMap, ke), rfl,
      by erw [dhMultiIdealMachine_handle_inr_inr_inl, hinv.descEq]; rfl, hinv⟩
  · have hdup := idealLazyInv_duplex_step F gen κ C hC a d s0 simMap keMap simMap ke hinv
    refine .inr ⟨routedNetSID a,
      fun e =>
        let sim0 := (assocGet simMap (routedNetSID a)).getD { auth := { secParam := κ } }
        let ke0 := (assocGet keMap (routedNetSID a)).getD
          { secParam := κ, external := true, key := none }
        let (r, (sim1, ke1)) := dhMultiIdealDuplexStep F κ C (routedNetToSingle a) e sim0 d ke0
        ((Sum.inr (.inr r) : DhMultiRealR F),
          (assocSet simMap (routedNetSID a) sim1, assocSet keMap (routedNetSID a) ke1)),
      fun e =>
        let sess := (assocGet simMap (routedNetSID a)).getD { auth := { secParam := κ } }
        let ke0 := (assocGet ke.sessions (routedNetSID a)).getD ke.emptySession
        let res := dhMultiIdealDuplexStep F κ C (routedNetToSingle a) e sess ke.desc ke0
        (assocSet simMap (routedNetSID a) res.2.1,
          { ke with sessions := assocSet ke.sessions (routedNetSID a) res.2.2 }),
      by dsimp only [dhMultiIdealLazyOracle, StateT.run]; simp only [hext], hdup.1, hdup.2⟩

private theorem eval_run_dhMultiIdealMachine_eq_parFinLazy (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2))
    (hC : C.Nonempty) (d : F.Desc) (cont : ProbOracleComp
      (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) (DhMultiRealQ SID)
        (DhMultiRealR F)) Bool) :
    (Machine.closeEval ((dhMultiIdealMachine F gen SID κ C).runFrom cont
      ([], { secParam := κ, external := decide (C ≠ ∅), desc := d }))).map Prod.fst =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).runFrom
      ((dhMultiIdealLazyOracle F SID κ C d false).runFrom cont ([], []))
      (fun _ => none))).map (fun x => x.1.1) := by
  have hext : decide (C ≠ ∅) = true := decide_eq_true (Finset.ne_empty_iff_nonempty.mpr hC)
  symm
  exact eval_runFrom_eq_parFinLazy_comp_inv
    (dhMultiIdealLazyOracle F SID κ C d false) (dhMultiIdealMachine F gen SID κ C)
    (IdealLazyInv F κ d)
    (fun s0 s1 s2 hinv q =>
      eval_run_dhMultiIdealMachine_eq_parFinLazy_step F gen κ C hC d hext s0 s1 s2 hinv q)
    cont (fun _ => none) ([], [])
    ([], { secParam := κ, external := decide (C ≠ ∅), desc := d })
    ⟨rfl, hext, rfl, rfl, fun _ => by dsimp [KeGroupMultiState.emptySession, assocGet]; rw [hext],
      fun _ => rfl, fun _ _ h => by cases h⟩

private structure PerSessionCorrInv (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (C : Finset (Fin 2)) (d : F.Desc) (eo : Option DhExps)
    (sess : DhSessionState) (dpx : DuplexState) (sim : DhSimState) (ke : KeState) : Prop where
  expsLt : ∀ e, eo = some e → e.exp0 < F.order d ∧ e.exp1 < F.order d
  emptyOfNone : eo = none →
    sess.started0 = false ∧ sess.started1 = false ∧ ke.req0 = false ∧ ke.req1 = false ∧
      dpx.slot0.msg = none ∧ dpx.slot1.msg = none ∧
      sim.auth.slot0.msg = none ∧ sim.auth.slot1.msg = none
  authSec : dpx.secParam = κ ∧ sim.auth.secParam = κ
  keSec : ke.secParam = κ
  keExt : ke.external = true
  reqEq : ke.req0 = sess.started0 ∧ ke.req1 = sess.started1
  slotAgree : ∀ j : Fin 2, j ∈ C → (dpx.get j).msg = (sim.auth.get j).msg
  slotRelEq : ∀ j : Fin 2, (dpx.get j).released = (sim.auth.get j).released
  relImp : ∀ j : Fin 2, (dpx.get j).released = true → (dpx.get j).msg.isSome = true
  honestSlot : ∀ j : Fin 2, j ∉ C →
    (dpx.get j).msg = (if sess.started j then
      match eo with | some e => some (shareWord F d (e.get j)) | none => none
      else none) ∧
    ((sim.auth.get j).msg = none ∨ (sim.auth.get j).msg = (dpx.get j).msg)
  keOut : ∀ j : Fin 2, j ∉ C →
    ke.out j = match eo with
      | none => false
      | some e => ((dpx.get (1 - j)).read.bind (deriveKey F d (e.get j))).isSome
  keKey : ∀ j : Fin 2, j ∉ C →
    ke.key = match eo with
      | none => none
      | some e => (dpx.get (1 - j)).read.bind (deriveKey F d (e.get j))

private theorem perSessionCorrInv_init (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (C : Finset (Fin 2)) (d : F.Desc) :
    PerSessionCorrInv F κ C d none {} { secParam := κ } { auth := { secParam := κ } }
      { secParam := κ, external := true, key := none } where
  expsLt _ h := by cases h
  emptyOfNone _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  authSec := ⟨rfl, rfl⟩
  keSec := rfl
  keExt := rfl
  reqEq := ⟨rfl, rfl⟩
  slotAgree j _ := by fin_cases j <;> rfl
  slotRelEq j := by fin_cases j <;> rfl
  relImp j h := by fin_cases j <;> simp [DuplexState.get] at h
  honestSlot j _ := by fin_cases j <;> simp [DuplexState.get, DhSessionState.started]
  keOut j _ := by fin_cases j <;> rfl
  keKey j _ := rfl

private theorem perSessionCorrInv_key_out_eq (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (C : Finset (Fin 2)) (d : F.Desc) {i : Fin 2} (hi : i ∉ C)
    {eo : Option DhExps} {sess : DhSessionState} {dpx : DuplexState}
    {sim : DhSimState} {ke : KeState} (e : DhExps)
    (hinv : PerSessionCorrInv F κ C d eo sess dpx sim ke)
    (heo : eo = none ∨ eo = some e) :
    (dhMultiRealKeyStep F d i e sess dpx).1 = Sum.inr <$> (KeState.input i ke).1 := by
  have hne : (1 - i : Fin 2) ≠ i := fin2_peer_ne i
  have hslot_d1 :
      ((if !sess.started i then
          dpx.set i ((dpx.get i).submit (fun _ => true) (shareWord F d (e.get i)))
        else dpx).get (1 - i)) = dpx.get (1 - i) := by
    split_ifs <;> simp [DuplexState.get_set_of_ne _ hne]
  have hout : (KeState.input i ke).1 = if ke.out i then ke.key else none := by
    fin_cases i <;> simp [KeState.input, KeState.setReq, KeState.out]
  dsimp only [dhMultiRealKeyStep]
  rw [hslot_d1, hout]
  rcases heo with rfl | rfl
  · have hnone : (dpx.get (1 - i)).msg = none := by
      have hemp := hinv.emptyOfNone rfl
      fin_cases i <;> simp [DuplexState.get, hemp]
    have hk : ke.key = none := hinv.keKey i hi
    simp [AuthSlot.read, hnone, hk]
  · rw [hinv.keOut i hi, hinv.keKey i hi]
    cases hread : (dpx.get (1 - i)).read.bind (deriveKey F d (e.get i)) <;> simp [hread]

private theorem perSessionCorrInv_key_honestSlot (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) {i : Fin 2}
    {eo : Option DhExps} {sess : DhSessionState} {dpx : DuplexState}
    {sim : DhSimState} {ke : KeState} (e : DhExps)
    (hinv : PerSessionCorrInv F κ C d eo sess dpx sim ke)
    (hslot_i : (dpx.get i).msg =
      if sess.started i then some (shareWord F d (e.get i)) else none)
    (uniq : ∀ j : Fin 2, j ∉ C → j = i) :
    let res₁ := dhMultiRealKeyStep F d i e sess dpx
    ∀ j : Fin 2, j ∉ C →
      (res₁.2.2.get j).msg = (if res₁.2.1.started j then
        some (shareWord F d (e.get j)) else none) ∧
      ((sim.auth.get j).msg = none ∨ (sim.auth.get j).msg = (res₁.2.2.get j).msg) := by
  dsimp only
  intro j hj
  rcases uniq j hj with rfl
  refine ⟨?_, ?_⟩
  · dsimp only [dhMultiRealKeyStep]
    by_cases hs : sess.started j
    · have hs' : ({ sess with exps := some e } : DhSessionState).started j = true := by
        fin_cases j <;> exact hs
      simpa [hs, hs'] using hslot_i
    · have hs' : (({ sess with exps := some e } : DhSessionState).setStarted j).started j =
          true := by
        fin_cases j <;> simp [DhSessionState.started, DhSessionState.setStarted]
      have hnone : (dpx.get j).msg = none := by simpa [hs] using hslot_i
      simp [hs, hs', AuthSlot.submit, hnone]
  · dsimp only [dhMultiRealKeyStep]
    by_cases hs : sess.started j
    · simpa [hs] using (hinv.honestSlot j hj).2
    · left
      rcases (hinv.honestSlot j hj).2 with hn | heq
      · exact hn
      · rw [heq]
        simpa [hs] using hslot_i

private theorem dhMultiRealKeyStep_get_peer (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (j : Fin 2) (e : DhExps) (sess : DhSessionState) (dpx : DuplexState) :
    (dhMultiRealKeyStep F d j e sess dpx).2.2.get (1 - j) = dpx.get (1 - j) := by
  have hne : (1 - j : Fin 2) ≠ j := fin2_peer_ne j
  dsimp only [dhMultiRealKeyStep]
  split_ifs <;> simp [DuplexState.get_set_of_ne _ hne]

private theorem perSessionCorrInv_key_keOutKey (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) {i : Fin 2}
    {eo : Option DhExps} {sess : DhSessionState} {dpx : DuplexState}
    {sim : DhSimState} {ke : KeState} (e : DhExps)
    (hinv : PerSessionCorrInv F κ C d eo sess dpx sim ke)
    (heo : eo = none ∨ eo = some e) (uniq : ∀ j : Fin 2, j ∉ C → j = i) :
    let res₁ := dhMultiRealKeyStep F d i e sess dpx
    let res₂ := KeState.input i ke
    (∀ j : Fin 2, j ∉ C → res₂.2.out j =
      ((res₁.2.2.get (1 - j)).read.bind (deriveKey F d (e.get j))).isSome) ∧
    (∀ j : Fin 2, j ∉ C → res₂.2.key =
      (res₁.2.2.get (1 - j)).read.bind (deriveKey F d (e.get j))) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rcases uniq j hj with rfl
    rw [dhMultiRealKeyStep_get_peer]
    rcases heo with rfl | rfl
    · have hemp := hinv.emptyOfNone rfl
      fin_cases j <;>
        simp [KeState.input, KeState.setReq, KeState.out, AuthSlot.read, DuplexState.get, hemp] <;>
        simpa [KeState.out] using hinv.keOut _ hj
    · fin_cases j <;>
        simp [KeState.input, KeState.setReq, KeState.out] <;>
        simpa [KeState.out] using hinv.keOut _ hj
  · rcases uniq j hj with rfl
    rw [dhMultiRealKeyStep_get_peer]
    have hk := hinv.keKey j hj
    rcases heo with rfl | rfl
    · have hemp := hinv.emptyOfNone rfl
      fin_cases j <;>
        simp [AuthSlot.read, DuplexState.get, hemp, KeState.input, KeState.setReq, hk]
    · fin_cases j <;> simp [KeState.input, KeState.setReq, hk]

private theorem perSessionCorrInv_key_step (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (C : Finset (Fin 2)) (hC : C.Nonempty) (d : F.Desc) {i : Fin 2} (hi : i ∉ C)
    {eo : Option DhExps} {sess : DhSessionState} {dpx : DuplexState}
    {sim : DhSimState} {ke : KeState} (e : DhExps)
    (he : e.exp0 < F.order d ∧ e.exp1 < F.order d)
    (hinv : PerSessionCorrInv F κ C d eo sess dpx sim ke)
    (heo : eo = none ∨ eo = some e) :
    let res₁ := dhMultiRealKeyStep F d i e sess dpx
    let res₂ := KeState.input i ke
    res₁.1 = Sum.inr <$> res₂.1 ∧
      PerSessionCorrInv F κ C d (some e) res₁.2.1 res₁.2.2 sim res₂.2 := by
  refine ⟨perSessionCorrInv_key_out_eq F κ C d hi e hinv heo, ?_⟩
  have hslot_i : (dpx.get i).msg =
      if sess.started i then some (shareWord F d (e.get i)) else none := by
    have hs := (hinv.honestSlot i hi).1
    rcases heo with rfl | rfl
    · have hemp := hinv.emptyOfNone rfl
      have hsi : sess.started i = false := by fin_cases i <;> simp_all [DhSessionState.started]
      simpa [hsi] using hs
    · exact hs
  have uniq : ∀ j : Fin 2, j ∉ C → j = i := fun j hj => by
    have hpeer := fin2_peer_mem hC hi
    fin_cases i <;> fin_cases j <;> simp_all
  have hke := perSessionCorrInv_key_keOutKey F κ C d e hinv heo uniq
  refine {
    expsLt := fun _ he' => by cases he'; exact he
    emptyOfNone := fun h => by cases h
    authSec := ⟨by dsimp only [dhMultiRealKeyStep]; split_ifs <;> simp [hinv.authSec.1],
      hinv.authSec.2⟩
    keSec := by fin_cases i <;> simp [KeState.input, KeState.setReq, hinv.keSec]
    keExt := by fin_cases i <;> simp [KeState.input, KeState.setReq, hinv.keExt]
    reqEq := by
      rcases hinv.reqEq with ⟨hr0, hr1⟩
      fin_cases i <;> cases hs0 : sess.started0 <;> cases hs1 : sess.started1 <;>
        simp [dhMultiRealKeyStep, DhSessionState.started, DhSessionState.setStarted,
          KeState.input, KeState.setReq, hs0, hs1, hr0, hr1]
    slotAgree := fun j hj => by
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      dsimp only [dhMultiRealKeyStep]
      split_ifs <;> simp [DuplexState.get_set_of_ne _ hne, hinv.slotAgree j hj]
    slotRelEq := fun j => by
      dsimp only [dhMultiRealKeyStep]
      split_ifs <;> by_cases hj : j = i
      · subst hj
        by_cases hmsg : (dpx.get j).msg = none <;>
          simp [AuthSlot.submit, hmsg, hinv.slotRelEq j]
      · simp [DuplexState.get_set_of_ne _ hj, hinv.slotRelEq j]
      · exact hinv.slotRelEq j
      · exact hinv.slotRelEq j
    relImp := fun j hr => by
      dsimp only [dhMultiRealKeyStep] at hr ⊢
      split_ifs at hr ⊢
      · by_cases hji : j = i
        · subst hji
          rw [DuplexState.get_set_self] at hr ⊢
          cases hmsg : (dpx.get j).msg <;> simp [AuthSlot.submit, hmsg] at hr ⊢
        · rw [DuplexState.get_set_of_ne _ hji] at hr ⊢
          exact hinv.relImp j hr
      · exact hinv.relImp j hr
    honestSlot := perSessionCorrInv_key_honestSlot F κ C d e hinv hslot_i uniq
    keOut := hke.1
    keKey := hke.2 }

private theorem perSessionCorrInv_flush_step1 (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d : F.Desc) (e : DhExps) {ke : KeState} (hsec : ke.secParam = κ) (hext : ke.external = true)
    (j : Fin 2) (krel : Bool) (kmsg : Option (List Bool))
    (hk0 : ke.key = none ∨
      ke.key = (if krel then kmsg else none).bind (deriveKey F d (e.get j)))
    (ho0 : ke.out j = true →
      ((if krel then kmsg else none).bind (deriveKey F d (e.get j))).isSome = true) :
    let ek := (if krel then kmsg else none).bind (deriveKey F d (e.get j))
    let ks := match ek with | some k => [KeBackdoor.setKey k, .deliver j] | none => []
    let ke' := ks.foldl
      (fun kst b => (KeState.backdoor (fun _ w => F.isElem (d, w)) b kst).2) ke
    ke'.secParam = κ ∧ ke'.external = true ∧ ke'.req0 = ke.req0 ∧ ke'.req1 = ke.req1 ∧
      ke'.out j = ek.isSome ∧ ke'.key = ek := by
  cases hek : (if krel then kmsg else none).bind (deriveKey F d (e.get j)) with
  | none =>
    have ho' : ke.out j = false := by
      cases hko : ke.out j
      · rfl
      · have := ho0 hko
        simp [hek] at this
    have hk' : ke.key = none := by rcases hk0 with h | h <;> simp_all
    simp [hsec, hext, ho', hk']
  | some k =>
    have hk_elem : F.isElem (d, k) = true := by
      cases krel
      · cases hek
      · cases kmsg
        · cases hek
        · exact isElem_of_deriveKey_eq_some F d (e.get j) hek
    rcases hk0 with hk0 | hk0
    · fin_cases j <;>
        simp [hk_elem, hk0, KeState.backdoor, KeState.out, KeState.setOut, hsec, hext]
    · have hke_some : ke.key = some k := hk0.trans hek
      fin_cases j <;>
        simp [hk_elem, hke_some, KeState.backdoor, KeState.out, KeState.setOut, hsec, hext]

private theorem perSessionCorrInv_flush_step (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (C : Finset (Fin 2)) (hC : C.Nonempty) (d : F.Desc) (e : DhExps)
    {dpx' : DuplexState} {ke : KeState} (hsec : ke.secParam = κ) (hext : ke.external = true)
    (hout : ∀ j : Fin 2, j ∉ C →
      ke.out j = true → ((dpx'.get (1 - j)).read.bind (deriveKey F d (e.get j))).isSome = true)
    (hkey : ∀ j : Fin 2, j ∉ C → ke.key = none ∨
      ke.key = (dpx'.get (1 - j)).read.bind (deriveKey F d (e.get j))) :
    let ke' := (dhFlushBackdoor F C d e dpx').foldl
      (fun kst b => (KeState.backdoor (fun _ w => F.isElem (d, w)) b kst).2) ke
    ke'.secParam = κ ∧ ke'.external = true ∧
      ke'.req0 = ke.req0 ∧ ke'.req1 = ke.req1 ∧
      (∀ j : Fin 2, j ∉ C →
        ke'.out j = ((dpx'.get (1 - j)).read.bind (deriveKey F d (e.get j))).isSome) ∧
      (∀ j : Fin 2, j ∉ C →
        ke'.key = (dpx'.get (1 - j)).read.bind (deriveKey F d (e.get j))) := by
  have finish : ∀ (j : Fin 2) (_ : j ∉ C) (_ : 1 - j ∈ C),
      dhFlushBackdoor F C d e dpx' =
        (match (if (dpx'.get (1 - j)).released then (dpx'.get (1 - j)).msg else none).bind
            (deriveKey F d (e.get j)) with
        | some k => [.setKey k, .deliver j] | none => []) →
      let ke' := (dhFlushBackdoor F C d e dpx').foldl
        (fun kst b => (KeState.backdoor (fun _ w => F.isElem (d, w)) b kst).2) ke
      ke'.secParam = κ ∧ ke'.external = true ∧ ke'.req0 = ke.req0 ∧ ke'.req1 = ke.req1 ∧
        (∀ j' : Fin 2, j' ∉ C →
          ke'.out j' = ((dpx'.get (1 - j')).read.bind (deriveKey F d (e.get j'))).isSome) ∧
        (∀ j' : Fin 2, j' ∉ C →
          ke'.key = (dpx'.get (1 - j')).read.bind (deriveKey F d (e.get j'))) := by
    intro j hj hpeer hfl
    have h := perSessionCorrInv_flush_step1 F κ d e hsec hext j
      (dpx'.get (1 - j)).released (dpx'.get (1 - j)).msg
      (by simpa [AuthSlot.read] using hkey j hj)
      (by simpa [AuthSlot.read] using hout j hj)
    dsimp only
    rw [hfl]
    rcases h with ⟨hsec', hext', hr0, hr1, ho', hk'⟩
    refine ⟨hsec', hext', hr0, hr1, fun j' hj' => ?_, fun j' hj' => ?_⟩
    · have hjj : j' = j := by fin_cases j <;> fin_cases j' <;> simp_all
      subst hjj
      simpa [AuthSlot.read] using ho'
    · have hjj : j' = j := by fin_cases j <;> fin_cases j' <;> simp_all
      subst hjj
      simpa [AuthSlot.read] using hk'
  by_cases hc0 : (0 : Fin 2) ∈ C <;> by_cases hc1 : (1 : Fin 2) ∈ C
  · simp [dhFlushBackdoor, hc0, hc1, hsec, hext]
  · refine finish 1 hc1 hc0 ?_
    cases hr : dpx'.slot0.released <;>
      simp [dhFlushBackdoor, hc0, hc1, hr, DuplexState.get, DhExps.get]
    rfl
  · refine finish 0 hc0 hc1 ?_
    cases hr : dpx'.slot1.released <;>
      simp [dhFlushBackdoor, hc0, hc1, hr, DuplexState.get, DhExps.get]
    rfl
  · exfalso
    rcases hC with ⟨c, hc⟩
    fin_cases c <;> simp_all

private theorem perSessionCorrInv_duplex_sync (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (C : Finset (Fin 2)) (d : F.Desc) {eo : Option DhExps} {sess : DhSessionState}
    {dpx : DuplexState} {sim : DhSimState} {ke : KeState} (e : DhExps)
    (hinv : PerSessionCorrInv F κ C d eo sess dpx sim ke) (heo : eo = none ∨ eo = some e)
    (j : Fin 2) :
    ((dhSyncAuth F C { desc := d, req0 := ke.req0, req1 := ke.req1 } e
      { sim.auth with secParam := κ }).get j).msg = (dpx.get j).msg ∧
    ((dhSyncAuth F C { desc := d, req0 := ke.req0, req1 := ke.req1 } e
      { sim.auth with secParam := κ }).get j).released = (dpx.get j).released := by
  have hget := dhSyncAuth_get F C { desc := d, req0 := ke.req0, req1 := ke.req1 } e
    { sim.auth with secParam := κ } j
  by_cases hj : j ∈ C
  · have h1 := hinv.slotAgree j hj
    have h2 := hinv.slotRelEq j
    fin_cases j <;> simp_all [DuplexState.get, KeGroupStatus.req]
  · have hsj := (hinv.honestSlot j hj).1
    have hsim := (hinv.honestSlot j hj).2
    have hrel := hinv.slotRelEq j
    rcases heo with rfl | rfl
    · have hemp := hinv.emptyOfNone rfl
      have hst : sess.started j = false := by fin_cases j <;> simp_all [DhSessionState.started]
      rcases hsim with hnone | heq <;>
        fin_cases j <;>
        simp_all [DuplexState.get, KeGroupStatus.req, DhSessionState.started, hinv.reqEq]
    · rcases hsim with hnone | heq
      · fin_cases j <;>
          cases hs0 : sess.started0 <;> cases hs1 : sess.started1 <;>
          simp_all [DuplexState.get, KeGroupStatus.req, DhSessionState.started,
            AuthSlot.submit, hinv.reqEq]
      · fin_cases j <;>
          cases hs0 : sess.started0 <;> cases hs1 : sess.started1 <;>
          simp_all [DuplexState.get, KeGroupStatus.req, DhSessionState.started,
            AuthSlot.submit, hinv.reqEq]

private theorem perSessionCorrInv_duplex_syncEq (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (C : Finset (Fin 2)) (d : F.Desc) {eo : Option DhExps} {sess : DhSessionState}
    {dpx : DuplexState} {sim : DhSimState} {ke : KeState} (e : DhExps)
    (hinv : PerSessionCorrInv F κ C d eo sess dpx sim ke) (heo : eo = none ∨ eo = some e) :
    dhSyncAuth F C { desc := d, req0 := ke.req0, req1 := ke.req1 } e
      { sim.auth with secParam := κ } = dpx := by
  have hsync := perSessionCorrInv_duplex_sync F κ C d e hinv heo
  have h0 := hsync 0
  have h1 := hsync 1
  simp only [DuplexState.get, ↓reduceIte] at h0
  have h1neq : ((1 : Fin 2) = 0) = False := by decide
  simp only [DuplexState.get, h1neq, ↓reduceIte] at h1
  rcases dpx with ⟨sec, ⟨m0, r0⟩, ⟨m1, r1⟩⟩
  rcases hsy : dhSyncAuth F C { desc := d, req0 := ke.req0, req1 := ke.req1 } e
      { sim.auth with secParam := κ } with ⟨sec', ⟨m0', r0'⟩, ⟨m1', r1'⟩⟩
  have hsec : sec' = κ := by
    have hsp : (dhSyncAuth F C { desc := d, req0 := ke.req0, req1 := ke.req1 } e
        { sim.auth with secParam := κ }).secParam = κ := by
      simp only [dhSyncAuth, DuplexState.set]
      split_ifs <;> rfl
    rw [hsy] at hsp
    exact hsp
  have hsec0 : sec = κ := hinv.authSec.1
  simp only [hsy] at h0 h1
  subst hsec
  subst hsec0
  cases h0.1
  cases h0.2
  cases h1.1
  cases h1.2
  rfl

private theorem perSessionCorrInv_duplex_flush_pre (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (C : Finset (Fin 2)) (d : F.Desc) (a : RoutedNetQ 2 AuthInput DuplexBackdoor)
    {eo : Option DhExps} {sess : DhSessionState} {dpx : DuplexState}
    {sim : DhSimState} {ke : KeState} (e : DhExps)
    (hinv : PerSessionCorrInv F κ C d eo sess dpx sim ke) (heo : eo = none ∨ eo = some e) :
    let dpx' := (DuplexState.routed (fun _ _ => true) C a dpx).2
    (∀ j : Fin 2, j ∉ C → ke.out j = true →
      ((dpx'.get (1 - j)).read.bind (deriveKey F d (e.get j))).isSome = true) ∧
    (∀ j : Fin 2, j ∉ C → ke.key = none ∨
      ke.key = (dpx'.get (1 - j)).read.bind (deriveKey F d (e.get j))) := by
  let dpx' := (DuplexState.routed (fun _ _ => true) C a dpx).2
  obtain ⟨_, _, hmonoM, hmonoR, _⟩ := duplexRouted_props C a dpx hinv.relImp
  refine ⟨fun j hj hko => ?_, fun j hj => ?_⟩
  · rcases heo with rfl | rfl
    · have hemp := hinv.emptyOfNone rfl
      have hnone : (dpx.get (1 - j)).msg = none := by
        fin_cases j <;> simp [DuplexState.get, hemp]
      have ho0 : ke.out j = false := hinv.keOut j hj
      simp [ho0] at hko
    · have ho := hinv.keOut j hj
      rw [hko] at ho
      cases hread0 : (dpx.get (1 - j)).read.bind (deriveKey F d (e.get j)) with
      | none => simp [hread0] at ho
      | some w =>
        cases hrel : (dpx.get (1 - j)).released <;> cases hm0 : (dpx.get (1 - j)).msg <;>
          simp [AuthSlot.read, hrel, hm0] at hread0
        rw [AuthSlot.read, hmonoR (1 - j) hrel, hmonoM (1 - j) _ hm0]
        simp [hread0]
  · rcases heo with rfl | rfl
    · exact .inl (hinv.keKey j hj)
    · cases hrel : (dpx.get (1 - j)).released with
      | false => exact .inl (by rw [hinv.keKey j hj, AuthSlot.read]; simp [hrel])
      | true =>
        cases hm0 : (dpx.get (1 - j)).msg with
        | none => exact .inl (by rw [hinv.keKey j hj, AuthSlot.read]; simp [hrel, hm0])
        | some w =>
          right
          rw [hinv.keKey j hj, AuthSlot.read, AuthSlot.read,
            hmonoR (1 - j) hrel, hmonoM (1 - j) w hm0]
          simp [hrel, hm0]

private theorem perSessionCorrInv_duplex_step (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (C : Finset (Fin 2)) (hC : C.Nonempty) (d : F.Desc)
    (a : RoutedNetQ 2 AuthInput DuplexBackdoor)
    {eo : Option DhExps} {sess : DhSessionState} {dpx : DuplexState}
    {sim : DhSimState} {ke : KeState} (e : DhExps)
    (he : e.exp0 < F.order d ∧ e.exp1 < F.order d)
    (hinv : PerSessionCorrInv F κ C d eo sess dpx sim ke)
    (heo : eo = none ∨ eo = some e) :
    let step₁ := DuplexState.routed (fun _ _ => true) C a dpx
    let res₂ := dhMultiIdealDuplexStep F κ C a e sim d ke
    step₁.1 = res₂.1 ∧
      PerSessionCorrInv F κ C d (some e) sess step₁.2 res₂.2.1 res₂.2.2 := by
  obtain ⟨hrel', hhon, _, _, hsec⟩ := duplexRouted_props C a dpx hinv.relImp
  have hsyncEq := perSessionCorrInv_duplex_syncEq F κ C d e hinv heo
  have hpre := perSessionCorrInv_duplex_flush_pre F κ C d a e hinv heo
  have hfl := perSessionCorrInv_flush_step F κ C hC d e hinv.keSec hinv.keExt hpre.1 hpre.2
  dsimp only [dhMultiIdealDuplexStep]
  rw [hsyncEq]
  refine ⟨rfl, {
    expsLt := fun _ he' => by cases he'; exact he
    emptyOfNone := fun h => by cases h
    authSec := ⟨hsec.trans hinv.authSec.1, hsec.trans hinv.authSec.1⟩
    keSec := hfl.1
    keExt := hfl.2.1
    reqEq := ⟨hfl.2.2.1.trans hinv.reqEq.1, hfl.2.2.2.1.trans hinv.reqEq.2⟩
    slotAgree := fun _ _ => rfl
    slotRelEq := fun _ => rfl
    relImp := hrel'
    honestSlot := fun j hj => by
      refine ⟨?_, .inr rfl⟩
      rw [hhon j hj, (hinv.honestSlot j hj).1]
      rcases heo with rfl | rfl
      · have hemp := hinv.emptyOfNone rfl
        have hst : sess.started j = false := by fin_cases j <;> simp_all [DhSessionState.started]
        simp [hst]
      · rfl
    keOut := hfl.2.2.2.2.1
    keKey := hfl.2.2.2.2.2 }⟩

private def CorrLazyInv (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (C : Finset (Fin 2))
    (d : F.Desc) {SID : Type} [DecidableEq SID]
    (s0 : (SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).State)
    (s1 : List (SID × DhSessionState) × (SID → Option DuplexState))
    (s2 : List (SID × DhSimState) × List (SID × KeState)) : Prop :=
  (∀ sid e, s0 sid = some e → e.exp0 < F.order d ∧ e.exp1 < F.order d) ∧
  ∀ sid, PerSessionCorrInv F κ C d (s0 sid)
    ((assocGet s1.1 sid).getD {})
    ((s1.2 sid).getD { secParam := κ })
    ((assocGet s2.1 sid).getD { auth := { secParam := κ } })
    ((assocGet s2.2 sid).getD { secParam := κ, external := true, key := none })

private theorem corrLazyInv_parFinLazy_support (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (C : Finset (Fin 2)) (d : F.Desc) {SID : Type} [DecidableEq SID]
    {s0 : (SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).State}
    {s1 : List (SID × DhSessionState) × (SID → Option DuplexState)}
    {s2 : List (SID × DhSimState) × List (SID × KeState)}
    (hinv : CorrLazyInv F κ C d s0 s1 s2) {sid : SID}
    {y : DhExps × (SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).State}
    (hy : y ∈ (Machine.closeEval (((SSP.parFinLazy fun _ : SID =>
      dhExpsUnitMachine F κ d).handle (sid, ())).run s0)).support) :
    (y.1.exp0 < F.order d ∧ y.1.exp1 < F.order d) ∧
    (s0 sid = none ∨ s0 sid = some y.1) ∧ y.2 = Function.update s0 sid (some y.1) :=
  dhExpsUnit_support_spec F κ d sid s0 hinv.1 hy

private theorem corrLazyInv_duplex_step (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (C : Finset (Fin 2)) (hC : C.Nonempty) (d : F.Desc) {SID : Type} [DecidableEq SID]
    (s0 : (SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).State)
    (s1 : List (SID × DhSessionState) × (SID → Option DuplexState))
    (s2 : List (SID × DhSimState) × List (SID × KeState))
    (hinv : CorrLazyInv F κ C d s0 s1 s2)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    {y : DhExps × (SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).State}
    (hy : y ∈ (Machine.closeEval (((SSP.parFinLazy fun _ : SID =>
      dhExpsUnitMachine F κ d).handle (routedNetSID a, ())).run s0)).support) :
    let sid := routedNetSID a
    let stepOut := dhMultiRealDuplexOut κ C a s1.2
    let sim0 := (assocGet s2.1 sid).getD { auth := { secParam := κ } }
    let ke0 := (assocGet s2.2 sid).getD { secParam := κ, external := true, key := none }
    let (r, (sim1, ke1)) := dhMultiIdealDuplexStep F κ C (routedNetToSingle a) y.1 sim0 d ke0
    (Sum.inr (.inr stepOut.1) : DhMultiRealR F) = Sum.inr (.inr r) ∧ CorrLazyInv F κ C d y.2
      (s1.1, stepOut.2) (assocSet s2.1 sid sim1, assocSet s2.2 sid ke1) := by
  obtain ⟨hylt, heo, hy2⟩ := corrLazyInv_parFinLazy_support F κ C d hinv hy
  have hdup := perSessionCorrInv_duplex_step F κ C hC d (routedNetToSingle a) y.1 hylt
    (hinv.2 (routedNetSID a)) heo
  have hout : (dhMultiRealDuplexOut κ C a s1.2).1 =
      (dhMultiIdealDuplexStep F κ C (routedNetToSingle a) y.1
        ((assocGet s2.1 (routedNetSID a)).getD { auth := { secParam := κ } }) d
        ((assocGet s2.2 (routedNetSID a)).getD
          { secParam := κ, external := true, key := none })).1 := by
    rcases a with ⟨i, ⟨s, x⟩⟩ | ⟨s, b⟩
    · dsimp only [dhMultiRealDuplexOut, routedNetSID, routedNetToSingle] at hdup ⊢
      by_cases hi : i ∈ C
      · simpa [hi] using hdup.1
      · have hr1 : (DuplexState.routed (fun _ _ => true) C (.inl (i, x))
            ((s1.2 s).getD { secParam := κ })).1 = .inl none := by
          simp [DuplexState.routed, routedPure, routeNet, hi]
        simpa [hi, ← hdup.1] using hr1.symm
    · exact hdup.1
  dsimp only [dhMultiIdealDuplexStep] at hout hdup
  refine ⟨congrArg (Sum.inr ∘ Sum.inr) hout,
    fun sid' e' he' => ?_, fun sid' => ?_⟩
  · rw [hy2] at he'
    by_cases hs' : sid' = routedNetSID a
    · subst hs'
      erw [Function.update_self] at he'
      cases he'
      exact hylt
    · erw [Function.update_of_ne hs'] at he'
      exact hinv.1 sid' e' he'
  · rw [hy2]
    rcases a with ⟨i, ⟨s, x⟩⟩ | ⟨s, b⟩
    · dsimp only [dhMultiRealDuplexOut, routedNetSID, routedNetToSingle] at hdup ⊢
      by_cases hs' : sid' = s
      · subst hs'
        erw [Function.update_self]
        by_cases hi : i ∈ C <;>
          simpa [hi, DuplexState.routed, routedPure, routeNet] using hdup.2
      · erw [Function.update_of_ne hs']
        by_cases hi : i ∈ C <;> simpa [hs', hi] using hinv.2 sid'
    · dsimp only [dhMultiRealDuplexOut, routedNetSID, routedNetToSingle] at hdup ⊢
      by_cases hs' : sid' = s
      · subst hs'
        erw [Function.update_self]
        simpa using hdup.2
      · erw [Function.update_of_ne hs']
        simpa [hs'] using hinv.2 sid'

private theorem corrLazyInv_key_step (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (C : Finset (Fin 2)) (hC : C.Nonempty) (d : F.Desc) {SID : Type} [DecidableEq SID]
    (s0 : (SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).State)
    (s1 : List (SID × DhSessionState) × (SID → Option DuplexState))
    (s2 : List (SID × DhSimState) × List (SID × KeState))
    (hinv : CorrLazyInv F κ C d s0 s1 s2) (i : Fin 2) (hi : i ∉ C) (sid : SID)
    {y : DhExps × (SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).State}
    (hy : y ∈ (Machine.closeEval (((SSP.parFinLazy fun _ : SID =>
      dhExpsUnitMachine F κ d).handle (sid, ())).run s0)).support) :
    let f1 := fun e : DhExps =>
      let sess := (assocGet s1.1 sid).getD {}
      let st := (s1.2 sid).getD { secParam := κ }
      let (out, sess', st') := dhMultiRealKeyStep F d i e sess st
      (out, (assocSet s1.1 sid sess', Function.update s1.2 sid (some st')))
    let f2 := fun _ : DhExps =>
      let ke0 := (assocGet s2.2 sid).getD { secParam := κ, external := true, key := none }
      let (out, ke1) := KeState.input i ke0
      (Sum.inr <$> out, (s2.1, assocSet s2.2 sid ke1))
    (f1 y.1).1 = (f2 y.1).1 ∧ CorrLazyInv F κ C d y.2 (f1 y.1).2 (f2 y.1).2 := by
  obtain ⟨hylt, heo, hy2⟩ := corrLazyInv_parFinLazy_support F κ C d hinv hy
  have hstep := perSessionCorrInv_key_step F κ C hC d hi y.1 hylt (hinv.2 sid) heo
  refine ⟨hstep.1, fun sid' e' he' => ?_, fun sid' => ?_⟩
  · rw [hy2] at he'
    by_cases hs' : sid' = sid
    · subst hs'
      erw [Function.update_self] at he'
      cases he'
      exact hylt
    · erw [Function.update_of_ne hs'] at he'
      exact hinv.1 sid' e' he'
  · rw [hy2]
    by_cases hs' : sid' = sid
    · subst hs'
      erw [Function.update_self]
      simpa using hstep.2
    · erw [Function.update_of_ne hs']
      simpa [hs'] using hinv.2 sid'

private theorem corrLazyInv_step (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (C : Finset (Fin 2)) (hC : C.Nonempty) (d : F.Desc) {SID : Type} [DecidableEq SID]
    (s0 : (SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).State)
    (s1 : List (SID × DhSessionState) × (SID → Option DuplexState))
    (s2 : List (SID × DhSimState) × List (SID × KeState))
    (hinv : CorrLazyInv F κ C d s0 s1 s2)
    (q : (Fin 2 × SubSessionInput SID KeGroupInput) ⊕ DhMultiRealQ SID) :
    (∃ r s1' s2',
      ((dhMultiRealLazyOracle F SID κ C d true).handle q).run s1 = pure (r, s1') ∧
      ((dhMultiIdealLazyOracle F SID κ C d true).handle q).run s2 = pure (r, s2') ∧
      CorrLazyInv F κ C d s0 s1' s2') ∨
    (∃ (sid : SID)
        (f1 : DhExps →
          execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) (DhMultiRealQ SID)
            (DhMultiRealR F) q × (List (SID × DhSessionState) × (SID → Option DuplexState)))
        (f2 : DhExps →
          execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) (DhMultiRealQ SID)
            (DhMultiRealR F) q × (List (SID × DhSimState) × List (SID × KeState))),
      ((dhMultiRealLazyOracle F SID κ C d true).handle q).run s1 =
        ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhExps))
          (sid, ()) >>= (fun a => pure (f1 a)) ∧
      ((dhMultiIdealLazyOracle F SID κ C d true).handle q).run s2 =
        ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhExps))
          (sid, ()) >>= (fun a => pure (f2 a)) ∧
      ∀ y ∈ (Machine.closeEval (((SSP.parFinLazy fun _ : SID =>
          dhExpsUnitMachine F κ d).handle (sid, ())).run s0)).support,
        (f1 y.1).1 = (f2 y.1).1 ∧ CorrLazyInv F κ C d y.2 (f1 y.1).2 (f2 y.1).2) := by
  rcases q with ⟨i, ⟨sid, inp⟩⟩ | ⟨i, req⟩ | ⟨⟨⟩ | a⟩
  · by_cases hi : i ∈ C
    · exact .inl ⟨none, s1, s2,
        by simp only [dhMultiRealLazyOracle, hi, ↓reduceIte, StateT.run, pure],
        by simp only [dhMultiIdealLazyOracle, hi, ↓reduceIte, StateT.run, pure],
        hinv⟩
    · cases inp with
      | params =>
        exact .inl ⟨some (.inl d), s1, s2,
          by simp only [dhMultiRealLazyOracle, hi, ↓reduceIte, StateT.run, pure],
          by simp only [dhMultiIdealLazyOracle, hi, ↓reduceIte, StateT.run, pure],
          hinv⟩
      | key =>
        have hext : decide (C ≠ ∅) = true := decide_eq_true (Finset.ne_empty_iff_nonempty.mpr hC)
        exact .inr ⟨sid,
          fun e =>
            let sess := (assocGet s1.1 sid).getD {}
            let st := (s1.2 sid).getD { secParam := κ }
            let (out, sess', st') := dhMultiRealKeyStep F d i e sess st
            (out, (assocSet s1.1 sid sess', Function.update s1.2 sid (some st'))),
          fun _ =>
            let ke0 := (assocGet s2.2 sid).getD { secParam := κ, external := true, key := none }
            let (out, ke1) := KeState.input i ke0
            (Sum.inr <$> out, (s2.1, assocSet s2.2 sid ke1)),
          by
            simp only [dhMultiRealLazyOracle, StateT.run, hi]
            rfl,
          by
            simp only [dhMultiIdealLazyOracle, StateT.run, hi, hext, map_eq_pure_bind]
            rfl,
          fun y hy => corrLazyInv_key_step F κ C hC d s0 s1 s2 hinv i hi sid hy⟩
  · exact .inl ⟨.inl none, s1, s2, rfl, rfl, hinv⟩
  · exact .inl ⟨.inr (.inl (some d)), s1, s2, rfl, rfl, hinv⟩
  · have hext : decide (C ≠ ∅) = true := decide_eq_true (Finset.ne_empty_iff_nonempty.mpr hC)
    refine .inr ⟨routedNetSID a,
      fun e => (Sum.inr (.inr (dhMultiRealDuplexOut κ C a s1.2).1),
        (s1.1, (dhMultiRealDuplexOut κ C a s1.2).2)),
      fun e =>
        let (r, sim1, ke1) := dhMultiIdealDuplexStep F κ C (routedNetToSingle a) e
          ((assocGet s2.1 (routedNetSID a)).getD { auth := { secParam := κ } }) d
          ((assocGet s2.2 (routedNetSID a)).getD { secParam := κ, external := true, key := none })
        (Sum.inr (.inr r),
          (assocSet s2.1 (routedNetSID a) sim1, assocSet s2.2 (routedNetSID a) ke1)),
      by
        dsimp only [dhMultiRealLazyOracle, StateT.run]
        simp only [↓reduceIte],
      by
        dsimp only [dhMultiIdealLazyOracle, StateT.run]
        simp only [hext],
      fun y hy => corrLazyInv_duplex_step F κ C hC d s0 s1 s2 hinv a hy⟩

private theorem eval_runFrom_dhMultiRealLazy_discard_eq (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (cont : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F)) Bool) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).runFrom
      ((dhMultiRealLazyOracle F SID κ C d true).runFrom cont ([], fun _ => none))
      (fun _ => none))).map (fun x => x.1.1) =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).runFrom
      ((dhMultiRealLazyOracle F SID κ C d false).runFrom cont ([], fun _ => none))
      (fun _ => none))).map (fun x => x.1.1) := by
  refine eval_runFrom_parFinLazy_comp_discard_eq (M₀ := dhExpsUnitMachine F κ d) id
    (fun _ => rfl) (dhMultiRealLazyOracle F SID κ C d true)
    (dhMultiRealLazyOracle F SID κ C d false) Eq
    (fun q s1 s2 h => by
      subst h
      rcases s1 with ⟨sessMap, auths⟩
      rcases q with ⟨i, ⟨sid, inp⟩⟩ | ⟨i, req⟩ | ⟨⟨⟩ | a⟩
      · by_cases hi : i ∈ C
        · exact .inl ⟨none, (sessMap, auths), (sessMap, auths),
            by simp [dhMultiRealLazyOracle, StateT.run, hi],
            by simp [dhMultiRealLazyOracle, StateT.run, hi], rfl⟩
        · cases inp with
          | params => exact .inl ⟨some (.inl d), (sessMap, auths), (sessMap, auths),
              by simp [dhMultiRealLazyOracle, StateT.run, hi],
              by simp [dhMultiRealLazyOracle, StateT.run, hi], rfl⟩
          | key => exact .inr (.inl ⟨sid, _, _,
              by simp [dhMultiRealLazyOracle, StateT.run, hi]; rfl,
              by simp [dhMultiRealLazyOracle, StateT.run, hi], fun _ => ⟨rfl, rfl⟩⟩)
      · exact .inl ⟨.inl none, (sessMap, auths), (sessMap, auths), rfl, rfl, rfl⟩
      · exact .inl ⟨.inr (.inl (some d)), (sessMap, auths), (sessMap, auths), rfl, rfl, rfl⟩
      · refine .inr (.inr ⟨routedNetSID a,
          .inr (.inr (dhMultiRealDuplexOut κ C a auths).1),
          (sessMap, (dhMultiRealDuplexOut κ C a auths).2),
          (sessMap, (dhMultiRealDuplexOut κ C a auths).2), ?_, ?_, rfl⟩)
        · dsimp only [dhMultiRealLazyOracle, StateT.run]
          simp only [↓reduceIte]
        · dsimp only [dhMultiRealLazyOracle, StateT.run]
          simp only [Bool.false_eq_true, ↓reduceIte])
    cont ([], fun _ => none) ([], fun _ => none) rfl (fun _ => none)

private theorem eval_runFrom_dhMultiIdealLazy_discard_eq (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc)
    (cont : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F)) Bool) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).runFrom
      ((dhMultiIdealLazyOracle F SID κ C d true).runFrom cont ([], []))
      (fun _ => none))).map (fun x => x.1.1) =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhExpsUnitMachine F κ d).runFrom
      ((dhMultiIdealLazyOracle F SID κ C d false).runFrom cont ([], []))
      (fun _ => none))).map (fun x => x.1.1) := by
  refine eval_runFrom_parFinLazy_comp_discard_eq (M₀ := dhExpsUnitMachine F κ d) id
    (fun _ => rfl) (dhMultiIdealLazyOracle F SID κ C d true)
    (dhMultiIdealLazyOracle F SID κ C d false) Eq
    (fun q s1 s2 h => by
      subst h
      rcases s1 with ⟨simMap, keMap⟩
      rcases q with ⟨i, ⟨sid, inp⟩⟩ | ⟨i, req⟩ | ⟨⟨⟩ | a⟩
      · by_cases hi : i ∈ C
        · exact .inl ⟨none, (simMap, keMap), (simMap, keMap),
            by simp [dhMultiIdealLazyOracle, StateT.run, hi],
            by simp [dhMultiIdealLazyOracle, StateT.run, hi], rfl⟩
        · cases inp with
          | params => exact .inl ⟨some (.inl d), (simMap, keMap), (simMap, keMap),
              by simp [dhMultiIdealLazyOracle, StateT.run, hi],
              by simp [dhMultiIdealLazyOracle, StateT.run, hi], rfl⟩
          | key => exact .inr (.inr ⟨sid, _, _, _,
              by dsimp only [dhMultiIdealLazyOracle, StateT.run]
                 simp only [hi, ↓reduceIte]; rfl,
              by dsimp only [dhMultiIdealLazyOracle, StateT.run]
                 simp only [hi, ↓reduceIte, Bool.false_eq_true], rfl⟩)
      · exact .inl ⟨.inl none, (simMap, keMap), (simMap, keMap), rfl, rfl, rfl⟩
      · exact .inl ⟨.inr (.inl (some d)), (simMap, keMap), (simMap, keMap), rfl, rfl, rfl⟩
      · let f := fun e : DhExps =>
          let sid := routedNetSID a
          let sim0 := (assocGet simMap sid).getD { auth := { secParam := κ } }
          let ke0 := (assocGet keMap sid).getD
            { secParam := κ, external := decide (C ≠ ∅), key := none }
          let (r, (sim1, ke1)) := dhMultiIdealDuplexStep F κ C (routedNetToSingle a) e sim0 d ke0
          ((Sum.inr (.inr r) : DhMultiRealR F), (assocSet simMap sid sim1, assocSet keMap sid ke1))
        exact .inr (.inl ⟨routedNetSID a, f, f, by rfl, by rfl, fun _ => ⟨rfl, rfl⟩⟩))
    cont ([], []) ([], []) rfl (fun _ => none)

/-- Exact `0`-error simulation for `dhMultiReal` whenever `C.Nonempty`. -/
theorem eval_exec_dhMulti_eq_of_nonempty (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] (C : Finset (Fin 2))
    (hC : C.Nonempty) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (dhMultiReal F gen SID) A C Z κ z).eval =
      (exec (fkeGroupMulti F gen SID).toProtocol (compSim (dhMultiSim F SID) A) C Z κ z).eval := by
  rw [exec_eq_exec_dummy, exec_compSim, exec_dummyAdversary]
  dsimp only [exec]
  let Z' := absorbAdversary C A Z κ z
  have hreal_init : (dhMultiRealMachine F gen SID κ C).init =
      gen κ >>= fun d => pure ({ secParam := κ, desc := d }, fun _ => none) := by
    dsimp only [dhMultiRealMachine, corruptRouter, dhMultiReal, compose, dhMultiProtocol,
      hybridWrap, Machine.comp, IdealFunctionality.multiSessionProtocol]
    simp only [bind_assoc, pure_bind]
  have hideal_init : (dhMultiIdealMachine F gen SID κ C).init =
      gen κ >>= fun d => pure ([], { secParam := κ, external := decide (C ≠ ∅), desc := d }) := by
    dsimp only [dhMultiIdealMachine, execMachine, liftAdversary, Machine.liftRight, dhMultiSim,
      fkeGroupMulti, IdealFunctionality.toProtocol, Machine.comp, corruptRouter]
    simp only [bind_assoc, pure_bind]
  have heval_run : ∀ (M : Machine OracleSpec.empty (execSpec 2 (SubSessionInput SID KeGroupInput)
        (F.Desc ⊕ List Bool) (DhMultiRealQ SID) (DhMultiRealR F)))
      (p : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiRealQ SID) (DhMultiRealR F)) Bool),
      (M.run p).eval = M.init.eval.bind fun s =>
        (Machine.closeEval (M.runFrom p s)).map Prod.fst := fun M p => by
    simp only [Machine.run, Machine.link, Machine.closeProgram_bind, Machine.closeProgram_sample,
      Machine.closeProgram_map, ProbComp.eval_bind, ProbComp.eval_map]
    rfl
  rw [heval_run (dhMultiRealMachine F gen SID κ C) Z',
    heval_run (dhMultiIdealMachine F gen SID κ C) Z', hreal_init, hideal_init]
  erw [ProbComp.eval_bind, ProbComp.eval_bind, PMF.bind_bind, PMF.bind_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun d _ => ?_
  erw [ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_pure, PMF.pure_bind]
  have stepA := eval_run_dhMultiRealMachine_eq_parFinLazy F gen κ C d Z'
  have stepB := eval_runFrom_dhMultiRealLazy_discard_eq F κ C d Z'
  have stepC := eval_runFrom_parFinLazy_comp_det_inv (M₀ := dhExpsUnitMachine F κ d)
    (dhMultiRealLazyOracle F SID κ C d true) (dhMultiIdealLazyOracle F SID κ C d true)
    (CorrLazyInv F κ C d) (corrLazyInv_step F κ C hC d) Z' (fun _ => none) ([], fun _ => none)
    ([], []) ⟨(fun _ _ h => by cases h), fun _ => perSessionCorrInv_init F κ C d⟩
  have stepD := eval_runFrom_dhMultiIdealLazy_discard_eq F κ C d Z'
  have stepE := eval_run_dhMultiIdealMachine_eq_parFinLazy F gen κ C hC d Z'
  exact stepA.trans (stepB.symm.trans (stepC.trans (stepD.trans stepE.symm)))

end Cslib.Crypto.Protocols.UC
