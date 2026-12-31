/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.PAKE
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Ideal-Side Pre-Guess View and `noGuess1` Coupling for `fpake`

This module provides the password-independent pre-guess view, the `fpakeRouterStep`/`fpakeNetStep`
step unfolding, and the `C = {1}` bad-event coupling against `noGuess1Step` used by
`CslibFrontier/Crypto/Protocols/UC/Impossibility/PAKE/IdealBounds.lean` and
`CslibFrontier/Crypto/Protocols/UC/Impossibility/PAKE/Coupling.lean`.

All definitions and theorems are original library infrastructure (`sources := []`) in the
statistical, unbounded-local-computation, static-corruption, pull-based UC port model.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKE.fpakePreGuessStep`,
  `Cslib.Crypto.Protocols.UC.PAKE.runUntilTestPwd`,
  `Cslib.Crypto.Protocols.UC.PAKE.pakeGuessEnv`.
* `Cslib.Crypto.Protocols.UC.PAKE.fpakeRouterStep`,
  `Cslib.Crypto.Protocols.UC.PAKE.fpakeNetStep`,
  `Cslib.Crypto.Protocols.UC.PAKE.noGuess1Step`,
  `Cslib.Crypto.Protocols.UC.PAKE.mkState0`,
  `Cslib.Crypto.Protocols.UC.PAKE.hydrateKey0`,
  `Cslib.Crypto.Protocols.UC.PAKE.hydrate0`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKE.isQueryBounded_runUntilTestPwd`,
  `Cslib.Crypto.Protocols.UC.PAKE.isExtQueryBounded_sample`.
* `Cslib.Crypto.Protocols.UC.PAKE.execMachine_fpake_runFrom_map`,
  `Cslib.Crypto.Protocols.UC.PAKE.liftNet_sample_bind`,
  `Cslib.Crypto.Protocols.UC.PAKE.runWith_fpake_inr`,
  `Cslib.Crypto.Protocols.UC.PAKE.closeEval_fpake_newSession`.
* `Cslib.Crypto.Protocols.UC.PAKE.noGuess1_status_mono`,
  `Cslib.Crypto.Protocols.UC.PAKE.noGuess1_bind_hit`,
  `Cslib.Crypto.Protocols.UC.PAKE.fpake_vs_noGuess1_prog`,
  `Cslib.Crypto.Protocols.UC.PAKE.noGuess1_hit_eq_runUntilTestPwd`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework.
-/

namespace Cslib.Crypto.Protocols.UC.PAKE

open Probability Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.ForMathlib.List (upsertAssoc)
open scoped ENNReal NNReal

variable {Key : Type}

/-- Pure view of `corruptRouter {1} (fpake.toProtocol k {1})` from a fresh honest `(0, sid)` with
completion flag `comp`. Returns `Sum.inl g` on the first unclosed `testPwd sid 0 g`. -/
@[expose] public def fpakePreGuessStep (sid : PAKESessionId)
    (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (comp : Bool) :
    List Bool ⊕ (RoutedNetR (PAKEOutput Key) PAKEBackR × Bool) :=
  let v : PAKEPartyView := { status := .fresh, completed := comp }
  match q with
  | .inl _ => .inr (.inl none, comp)
  | .inr .listSessions => .inr (.inr (.sessionList [({ party := 0, sid := sid }, v)]), comp)
  | .inr (.readSession sid' p) =>
    .inr (.inr (.sessionView (if p = 0 ∧ sid' = sid then some v else none)), comp)
  | .inr (.testPwd sid' p g) =>
    if p = 0 ∧ sid' = sid ∧ comp = false then .inl g else .inr (.inr (.testResult false), comp)
  | .inr (.newKey sid' p _) =>
    if p = 0 ∧ sid' = sid then
      .inr (.inr (.keyDelivered (some { status := .fresh, completed := true })), true)
    else .inr (.inr (.keyDelivered none), comp)

/-- Run a network program against `fpakePreGuessStep sid`, halting with `Sum.inl g` on the first
unclosed `testPwd sid 0 g`. -/
public def runUntilTestPwd {α : Type} (sid : PAKESessionId)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) α) (comp : Bool) :
    ProbComp (List Bool ⊕ (α × Bool)) :=
  match prog with
  | .pure a => pure (.inr (a, comp))
  | .liftBind q cont =>
    match q with
    | .inl n => ProbComp.unifFin n >>= fun r => runUntilTestPwd sid (cont r) comp
    | .inr rq =>
      match fpakePreGuessStep sid rq comp with
      | .inl g => pure (.inl g)
      | .inr (r, comp') => runUntilTestPwd sid (cont r) comp'

private theorem runUntilTestPwd_pure {α : Type} (sid : PAKESessionId) (a : α) (comp : Bool) :
    runUntilTestPwd (Key := Key) sid (pure a) comp = pure (.inr (a, comp)) := rfl

private theorem runUntilTestPwd_sample_bind {α : Type} (sid : PAKESessionId) (n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) α) (comp : Bool) :
    runUntilTestPwd sid (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) comp =
      ProbComp.unifFin n >>= fun r => runUntilTestPwd sid (cont r) comp := by
  rw [ProbOracleComp.sample_unifFin]
  change runUntilTestPwd sid (PFunctor.FreeM.liftBind (Sum.inl n) cont) comp = _
  rw [runUntilTestPwd.eq_def]

private theorem runUntilTestPwd_query_bind {α : Type} (sid : PAKESessionId)
    (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
    (cont : netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR) q →
      ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
        (RoutedNetR (PAKEOutput Key) PAKEBackR)) α) (comp : Bool) :
    runUntilTestPwd sid (ProbOracleComp.query q >>= cont) comp =
      match fpakePreGuessStep sid q comp with
      | .inl g => pure (.inl g)
      | .inr (r, comp') => runUntilTestPwd sid (cont r) comp' := by
  change runUntilTestPwd sid (PFunctor.FreeM.liftBind (Sum.inr q) cont) comp = _
  rw [runUntilTestPwd.eq_def]

/-- `runUntilTestPwd` never increases total query count. -/
public theorem isQueryBounded_runUntilTestPwd {α : Type} (sid : PAKESessionId)
    {prog : ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) α}
    {t : ℕ} (ht : OracleComp.IsQueryBounded prog t) (comp : Bool) :
    (runUntilTestPwd sid prog comp).IsQueryBounded t := by
  induction prog using ProbOracleComp.induction generalizing t comp with
  | pure _ => exact .pure _ t
  | sample_bind n cont ih =>
    rw [runUntilTestPwd_sample_bind]
    rw [ProbOracleComp.sample_unifFin] at ht
    obtain ⟨hn, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp ht
    change 1 ≤ t at hn
    rw [show t = 1 + (t - 1) by omega]
    exact (OracleComp.IsCostBounded.query n).bind fun r =>
      ih r (t := t - 1) ((LawfulMonad.pure_bind r cont) ▸ hcont r) comp
  | query_bind q cont ih =>
    rw [runUntilTestPwd_query_bind]
    obtain ⟨hn, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp ht
    change 1 ≤ t at hn
    cases fpakePreGuessStep sid q comp with
    | inl _ => exact .pure _ t
    | inr rc =>
      exact (ih rc.1 (t := t - 1) ((LawfulMonad.pure_bind rc.1 cont) ▸ hcont rc.1) rc.2).mono
        (Nat.sub_le t 1)

/-- Private sampling consumes zero external queries. -/
public theorem isExtQueryBounded_sample {ι : Type} {I : ι → Type} {α : Type}
    (program : ProbComp α) :
    ProbOracleComp.IsQueryBounded (ProbOracleComp.sample (spec := I) program) 0 := by
  induction program using OracleComp.induction with
  | pure _ => exact .pure _ _
  | query_bind n cont ih =>
    rw [show ProbOracleComp.sample (spec := I) (PFunctor.FreeM.bind (OracleComp.query n) cont) =
        PFunctor.FreeM.liftBind (Sum.inl n) (fun r => ProbOracleComp.sample (cont r)) from by
      change ProbOracleComp.sample (ProbComp.unifFin n >>= cont) = _
      rw [ProbOracleComp.sample_bind, ProbOracleComp.sample_unifFin]
      rfl]
    exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.le_refl 0, ih⟩

/-- Generic single-guess secrecy environment (`C = {0}`). -/
@[expose] public def pakeGuessEnv {AdvQ AdvR : Type} (samplePwd : ℕ → ProbComp (List Bool))
    (sid : PAKESessionId)
    (prog : ℕ → List Bool →
      ProbOracleComp (execSpec 2 PAKEInput (PAKEOutput Key) AdvQ AdvR) (Option (List Bool))) :
    Environment 2 PAKEInput (PAKEOutput Key) AdvQ AdvR := fun κ z => do
  let pw ← ProbOracleComp.sample (samplePwd κ)
  let _ ← queryParty 1 (.newSession sid pw)
  return decide ((← prog κ z) = some pw)

/-- Routed single-step transition kernel of `(fpake sampleKey).toProtocol` under
`corruptRouter`. -/
@[expose] public noncomputable def fpakeRouterStep (sampleKey : ℕ → ProbComp Key)
    (C : Finset (Fin 2))
    (q : (Fin 2 × PAKEInput) ⊕ RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (s : PAKEState Key) :
    PMF (protocolSpec 2 PAKEInput (PAKEOutput Key) (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR) q × PAKEState Key) :=
  match q with
  | .inl (i, x) => if i ∈ C then PMF.pure (none, s) else PMF.pure (fpakeOnInput i x s)
  | .inr (.inl (i, x)) =>
    if i ∈ C then PMF.pure (.inl (fpakeOnInput i x s).1, (fpakeOnInput i x s).2)
    else PMF.pure (.inl none, s)
  | .inr (.inr bq) => (fpakeOnBackdoor sampleKey bq s).eval.map fun y => (.inr y.1, y.2)

/-- Network-port slice of `fpakeRouterStep`. -/
@[expose] public noncomputable def fpakeNetStep (sampleKey : ℕ → ProbComp Key)
    (C : Finset (Fin 2)) (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (s : PAKEState Key) :
    PMF (RoutedNetR (PAKEOutput Key) PAKEBackR × PAKEState Key) :=
  fpakeRouterStep sampleKey C (.inr q) s

/-- Unfold `execMachine (fpake sampleKey).toProtocol A k C` into `ProbOracleComp.runWith` over
`fpakeRouterStep`. -/
public theorem execMachine_fpake_runFrom_map {AdvQ AdvR α β : Type}
    (sampleKey : ℕ → ProbComp Key) (A : ExecAdversary 2 PAKEInput (PAKEOutput Key)
      (PAKEBackQ Key) PAKEBackR AdvQ AdvR) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 PAKEInput (PAKEOutput Key) AdvQ AdvR) α)
    (sA : (liftAdversary (A κ C)).State) (sF : PAKEState Key)
    (f : α × ((liftAdversary (A κ C)).State × PAKEState Key) → β) :
    (Machine.closeEval ((execMachine (fpake sampleKey).toProtocol A κ C).runFrom
      prog (sA, sF))).map f =
      (ProbOracleComp.runWith (fpakeRouterStep sampleKey C)
        ((liftAdversary (A κ C)).runFrom prog sA) sF).map
          fun ((a, sA'), sF') => f (a, (sA', sF')) := by
  let P := (fpake sampleKey).toProtocol κ C
  have hstep : (fun q (s : (corruptRouter C P).State) =>
      Machine.closeEval (((corruptRouter C P).handle q).run s)) = fpakeRouterStep sampleKey C := by
    funext q s
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
    · by_cases hi : i ∈ C
      · simp only [fpakeRouterStep, ite_eq_left hi, corruptRouter_handle_inl_of_mem C P hi]
        exact Machine.closeEval_pure _
      · simp only [fpakeRouterStep, ite_eq_right hi, corruptRouter_handle_inl_of_notMem C P hi]
        exact (Machine.closeEval_sample _).trans (ProbComp.eval_pure _)
    · by_cases hi : i ∈ C
      · simp only [fpakeRouterStep, ite_eq_left hi]
        exact (closeEval_corruptRouter_inr_inl_mem C P hi x s).trans (by
          dsimp only [P, IdealFunctionality.toProtocol, fpake, StateT.run]
          rw [Machine.closeEval_sample, ProbComp.eval_pure]
          simp only [PMF.map, PMF.pure_bind]
          rfl)
      · simp only [fpakeRouterStep, ite_eq_right hi]
        exact closeEval_corruptRouter_inr_inl_notMem C P hi x s
    · exact (closeEval_corruptRouter_inr_inr C P bq s).trans (by
        dsimp only [P, IdealFunctionality.toProtocol, fpake, StateT.run]
        rw [Machine.closeEval_sample]
        rfl)
  let sF' : (corruptRouter C P).State := sF
  let f' : α × ((liftAdversary (A κ C)).State × (corruptRouter C P).State) → β := f
  refine (congrArg (fun p => (Machine.closeEval p).map f')
      (Machine.runFrom_comp (liftAdversary (A κ C)) (corruptRouter C P) prog sA sF')).trans ?_
  rw [Machine.closeEval_map, Machine.closeEval_runFrom, PMF.map_comp]
  rw [show ProbOracleComp.runWith
      (fun q (s : (corruptRouter C P).State) =>
        Machine.closeEval (((corruptRouter C P).handle q).run s))
      ((liftAdversary (A κ C)).runFrom prog sA) sF' =
    ProbOracleComp.runWith (fpakeRouterStep sampleKey C)
      ((liftAdversary (A κ C)).runFrom prog sA) sF' from
    congrFun (congrFun (congrArg ProbOracleComp.runWith hstep) _) _]
  rfl

/-- `liftNet` commutes past `ProbOracleComp.sample`. -/
public theorem liftNet_sample_bind {α β : Type} (p : ProbComp α)
    (k : α → ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) β) :
    liftNet (n := 2) (In := PAKEInput) (Out := PAKEOutput Key)
      (ProbOracleComp.sample p >>= k) =
      ProbOracleComp.sample p >>= fun a => liftNet (k a) := by
  dsimp only [liftNet, Machine.liftRightProgram]
  rw [OracleComp.interpret_bind]
  congr 1
  induction p using OracleComp.induction with
  | pure _ => rfl
  | query_bind n _ ih =>
    simp only [ProbOracleComp.sample]
    exact congrArg _ (funext ih)

/-- Running `liftNet prog` against `fpakeRouterStep` equals running `prog` against
`fpakeNetStep`. -/
public theorem runWith_fpake_inr {α : Type} (sampleKey : ℕ → ProbComp Key) (C : Finset (Fin 2))
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) α) (s : PAKEState Key) :
    ProbOracleComp.runWith (fpakeRouterStep sampleKey C) (liftNet prog) s =
      ProbOracleComp.runWith (fpakeNetStep sampleKey C) prog s := by
  induction prog using ProbOracleComp.induction generalizing s with
  | pure _ => rfl
  | sample_bind _ _ ih =>
    rw [liftNet_sample_bind, ProbOracleComp.runWith_sample_bind,
      ProbOracleComp.runWith_sample_bind]
    exact congrArg (PMF.bind _) (funext fun r => ih r s)
  | query_bind _ _ ih =>
    simp only [liftNet, Machine.liftRightProgram, ProbOracleComp.query, OracleComp.interpret_bind,
      ProbOracleComp.runWith_bind]
    exact congrArg (PMF.bind _) (funext fun y => ih y.1 y.2)

/-- Single-step unfolding of honest `newSession` on `fpake` under `execMachine`. -/
public theorem closeEval_fpake_newSession {AdvQ AdvR : Type}
    (sampleKey : ℕ → ProbComp Key) (sid : PAKESessionId) (p : Fin 2)
    (S : Adversary 2 AdvQ AdvR (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR))
    (κ : ℕ) (pw : List Bool) (c0 c1 : Bool) (C : Finset (Fin 2)) (hp : p ∉ C)
    (hcor : (if p = 0 then c0 else c1) = false)
    (sA : (liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) (S κ C)).State) :
    Machine.closeEval
      (((execMachine (fpake sampleKey).toProtocol S κ C).handle
        (Sum.inl (p, PAKEInput.newSession sid pw))).run
        (sA, ({ secParam := κ, corrupt0 := c0, corrupt1 := c1 } : PAKEState Key))) =
      PMF.pure ((none : execSpec 2 PAKEInput (PAKEOutput Key) AdvQ AdvR
          (Sum.inl (p, PAKEInput.newSession sid pw))),
        (sA, ({ secParam := κ, corrupt0 := c0, corrupt1 := c1,
                sessions := [({ party := p, sid := sid },
                  { password := pw, status := .fresh, key := none })] } : PAKEState Key))) := by
  let M := liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) (S κ C)
  let P := corruptRouter C ((fpake sampleKey).toProtocol κ C)
  let sF0 : P.State := { secParam := κ, corrupt0 := c0, corrupt1 := c1 }
  let sF1 : P.State :=
    { secParam := κ, corrupt0 := c0, corrupt1 := c1,
      sessions := [({ party := p, sid := sid },
        { password := pw, status := .fresh, key := none })] }
  let q0 : Sum (Fin 2 × PAKEInput) AdvQ := Sum.inl (p, PAKEInput.newSession sid pw)
  let r0 : execSpec 2 PAKEInput (PAKEOutput Key) AdvQ AdvR q0 := none
  have h2 : Machine.closeEval (P.runFrom ((M.handle q0).run sA) sF0) =
      PMF.pure ((r0, sA), sF1) := by
    have hP : (P.handle (Sum.inl (p, PAKEInput.newSession sid pw))).run sF0 =
        ProbOracleComp.sample (pure (r0, sF1)) := by
      simp [P, corruptRouter_handle_inl_of_notMem _ _ hp, IdealFunctionality.toProtocol, fpake,
        fpakeOnInput, PAKEState.isCorrupt, PAKEState.getRecord, PAKEState.setRecord, StateT.run,
        upsertAssoc, sF0, sF1, r0, hcor]
      rfl
    have hM : (M.handle q0).run sA =
        (ProbOracleComp.query (Sum.inl (p, PAKEInput.newSession sid pw)) :
          ProbOracleComp (protocolSpec 2 PAKEInput (PAKEOutput Key)
            (RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (RoutedNetR (PAKEOutput Key) PAKEBackR)) _)
          >>= fun r => pure (r, sA) :=
      liftAdversary_handle_inl (S κ C) (p, PAKEInput.newSession sid pw) sA
    rw [hM, Machine.runFrom_bind P, Machine.runFrom_query P, hP, Machine.closeEval_bind]
    simp [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_bind]
  exact (Machine.closeEval_comp_handle M P q0 sA sF0).trans (by
    rw [h2]
    change PMF.bind (PMF.pure ((r0, sA), sF1)) (PMF.pure ∘ Equiv.prodAssoc _ _ _) = _
    rw [PMF.pure_bind]
    rfl)

/-- Abstract `C = {1}` step returning `false` on every `testPwd` and latching `hit := true` if the
first unclosed `testPwd sid 0 g` matches `pw`. -/
@[expose] public def noGuess1Step (sid : PAKESessionId) (pw : List Bool)
    (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (st : PAKEStatus × Bool × Bool) :
    RoutedNetR (PAKEOutput Key) PAKEBackR × (PAKEStatus × Bool × Bool) :=
  let (status, comp, hit) := st
  let v : PAKEPartyView := { status := status, completed := comp }
  match q with
  | .inl _ => (.inl none, st)
  | .inr .listSessions => (.inr (.sessionList [({ party := 0, sid := sid }, v)]), st)
  | .inr (.readSession sid' p) =>
    (.inr (.sessionView (if p = 0 ∧ sid' = sid then some v else none)), st)
  | .inr (.testPwd sid' p g) =>
    if p = 0 ∧ sid' = sid ∧ status = .fresh ∧ comp = false then
      (.inr (.testResult false), (.interrupted, false, hit || decide (g = pw)))
    else (.inr (.testResult false), st)
  | .inr (.newKey sid' p _) =>
    if p = 0 ∧ sid' = sid then
      (.inr (.keyDelivered (some { status := status, completed := true })), (status, true, hit))
    else (.inr (.keyDelivered none), st)

/-- Single-session `C = {1}` state holding only `(0, sid)`. -/
@[expose] public def mkState0 (κ : ℕ) (sid : PAKESessionId) (pw : List Bool)
    (status : PAKEStatus) (k? : Option Key) : PAKEState Key :=
  { secParam := κ, corrupt0 := false, corrupt1 := true,
    sessions := [({ party := 0, sid := sid }, { password := pw, status := status, key := k? })] }

/-- Fresh optional key distribution indexed by completion flag `comp`. -/
@[expose] public noncomputable def hydrateKey0 (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (comp : Bool) : PMF (Option Key) :=
  if comp then (sampleKey κ).eval.map some else PMF.pure none

/-- Hydrated single-session `C = {1}` state distribution. -/
@[expose] public noncomputable def hydrate0 (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId) (pw : List Bool) (st : PAKEStatus × Bool) : PMF (PAKEState Key) :=
  (hydrateKey0 sampleKey κ st.2).map (mkState0 κ sid pw st.1)

private theorem noGuess1Step_mono (sid : PAKESessionId) (pw : List Bool)
    (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (status : PAKEStatus) (comp hit : Bool) :
    (hit = true → (noGuess1Step sid pw q (status, comp, hit)).2.2.2 = true) ∧
    (status = .interrupted → (noGuess1Step sid pw q (status, comp, hit)).2.1 = .interrupted ∧
      (noGuess1Step sid pw q (status, comp, hit)).2.2.2 = hit) := by
  rcases q with _ | (_ | _ | ⟨sid', p, g⟩ | ⟨sid', p, _⟩)
  · exact ⟨id, fun h => ⟨h, rfl⟩⟩
  · exact ⟨id, fun h => ⟨h, rfl⟩⟩
  · exact ⟨id, fun h => ⟨h, rfl⟩⟩
  · dsimp only [noGuess1Step]
    by_cases h : p = 0 ∧ sid' = sid ∧ status = .fresh ∧ comp = false
    · rw [ite_eq_left h]
      exact ⟨fun hh => by simp [hh], fun hs => by simp [hs] at h⟩
    · rw [ite_eq_right h]
      exact ⟨id, fun hs => ⟨hs, rfl⟩⟩
  · dsimp only [noGuess1Step]
    split_ifs <;> exact ⟨id, fun h => ⟨h, rfl⟩⟩

/-- Monotonicity of `hit = true` and `status = .interrupted` under `noGuess1Step`. -/
public theorem noGuess1_status_mono {α : Type} (sid : PAKESessionId) (pw : List Bool)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) α) (status : PAKEStatus) (comp hit : Bool) :
    ∀ x ∈ (ProbOracleComp.runWith (fun q st => PMF.pure (noGuess1Step sid pw q st))
      prog (status, comp, hit)).support,
      let (_, status', _, hit') := x
      (hit = true → hit' = true) ∧
      (status = .interrupted → status' = .interrupted ∧ hit' = hit) := by
  induction prog using ProbOracleComp.induction generalizing status comp hit with
  | pure _ =>
    intro x hx
    simp only [ProbOracleComp.runWith_pure] at hx
    supp_cases hx
    exact ⟨id, fun h => ⟨h, rfl⟩⟩
  | sample_bind _ _ ih =>
    intro x hx
    simp only [ProbOracleComp.runWith_sample_bind] at hx
    supp_cases hx with ⟨r, hr⟩
    exact ih r status comp hit x hr
  | query_bind q _ ih =>
    intro x hx
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.pure_bind] at hx
    have hstep := noGuess1Step_mono sid pw q status comp hit
    rcases hst : (noGuess1Step sid pw q (status, comp, hit)).2 with ⟨s', c', h'⟩
    rw [hst] at hstep hx
    have hr := ih _ s' c' h' x hx
    exact ⟨fun hh => hr.1 (hstep.1 hh), fun hs => ⟨(hr.2 (hstep.2 hs).1).1,
      (hr.2 (hstep.2 hs).1).2.trans (hstep.2 hs).2⟩⟩

/-- Once `hit = true`, any continuation returning `PMF.pure true` on `hit = true` stays `true`. -/
public theorem noGuess1_bind_hit {α : Type} (sid : PAKESessionId) (pw : List Bool)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) α) (s : PAKEStatus) (c : Bool)
    (fNo : α → PAKEStatus × Bool × Bool → PMF Bool)
    (hhit : ∀ a s' c', fNo a (s', c', true) = PMF.pure true) :
    (ProbOracleComp.runWith (fun q x => PMF.pure (noGuess1Step sid pw q x))
      prog (s, c, true)).bind (fun (a, x) => fNo a x) = PMF.pure true := by
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun ⟨a, s', c', h'⟩ hx => ?_).trans
    (PMF.bind_const _ _)
  have hh := (noGuess1_status_mono sid pw prog s c true (a, s', c', h') hx).1 rfl
  subst hh
  exact hhit a s' c'

private theorem ne_key0 {p : Fin 2} {sid sid' : PAKESessionId} (h : ¬ (p = 0 ∧ sid' = sid)) :
    ({ party := p, sid := sid' } : PAKESessionKey) ≠ { party := 0, sid := sid } :=
  fun heq => h ⟨congrArg PAKESessionKey.party heq, congrArg PAKESessionKey.sid heq⟩

private theorem fpakeNetStep1_step_eq (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId) (pw : List Bool) (s0 : PAKEStatus) (c0 : Bool) (hs0 : s0 ≠ .compromised)
    (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
    (hnt : ∀ sid' p g, q = .inr (.testPwd sid' p g) →
      ¬ (p = 0 ∧ sid' = sid ∧ s0 = .fresh ∧ c0 = false)) :
    (hydrate0 sampleKey κ sid pw (s0, c0)).bind (fun s => fpakeNetStep sampleKey {1} q s) =
      (hydrate0 sampleKey κ sid pw (s0, (noGuess1Step sid pw q (s0, c0, false)).2.2.1)).map
        fun s' => ((noGuess1Step sid pw q (s0, c0, false)).1, s') := by
  rcases q with ⟨i, x⟩ | bq
  · fin_cases i <;> simp [hydrate0, noGuess1Step, fpakeNetStep, fpakeRouterStep, fpakeOnInput,
      mkState0, PAKEState.isCorrupt, PMF.map, PMF.bind_bind, PMF.pure_bind]
  · cases bq with
    | listSessions =>
      cases c0 <;> simp [hydrate0, hydrateKey0, fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor,
        noGuess1Step, mkState0, PAKEState.sessionViews, PAKEPartyRecord.toView,
        PMF.map, PMF.pure_bind]
    | readSession sid' p =>
      by_cases h : p = 0 ∧ sid' = sid
      · rcases h with ⟨rfl, rfl⟩
        cases c0 <;> simp [hydrate0, hydrateKey0, fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor,
          noGuess1Step, mkState0, PAKEState.getView, PAKEState.getRecord, PAKEPartyRecord.toView,
          PMF.map, PMF.pure_bind]
      · cases c0 <;> simp [hydrate0, hydrateKey0, fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor,
          noGuess1Step, mkState0, PAKEState.getView, PAKEState.getRecord, List.lookup,
          beq_false_of_ne (ne_key0 h), h, PMF.map, PMF.pure_bind]
    | testPwd sid' p g =>
      have hnt' : c0 = false → ¬ (p = 0 ∧ sid' = sid ∧ s0 = .fresh) := fun hc => by
        subst hc
        simpa only [and_true] using hnt sid' p g rfl
      cases c0 <;> by_cases h0 : p = 0 ∧ sid' = sid <;>
        (try rcases h0 with ⟨rfl, rfl⟩)
      · have hs : s0 ≠ .fresh := fun hf => hnt' rfl ⟨rfl, rfl, hf⟩
        simp [hydrate0, hydrateKey0, noGuess1Step, fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor,
          mkState0, PAKEState.getRecord, hs, PMF.map, PMF.pure_bind]
      · have h0' : ¬ (p = 0 ∧ sid' = sid ∧ s0 = .fresh) := fun h => h0 ⟨h.1, h.2.1⟩
        simp [hydrate0, hydrateKey0, noGuess1Step, fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor,
          mkState0, PAKEState.getRecord, List.lookup, beq_false_of_ne (ne_key0 h0), h0',
          PMF.map, PMF.pure_bind]
      · simp [hydrate0, hydrateKey0, noGuess1Step, fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor,
          mkState0, PAKEState.getRecord, PMF.map, PMF.pure_bind]
      · simp [hydrate0, hydrateKey0, noGuess1Step, fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor,
          mkState0, PAKEState.getRecord, List.lookup, beq_false_of_ne (ne_key0 h0),
          PMF.map, PMF.pure_bind]
    | newKey sid' p chosen? =>
      by_cases h0 : p = 0 ∧ sid' = sid
      · rcases h0 with ⟨rfl, rfl⟩
        cases c0 <;> cases s0 <;> try exact absurd rfl hs0
        all_goals simp [hydrate0, hydrateKey0, noGuess1Step, fpakeNetStep, fpakeRouterStep,
          fpakeOnBackdoor, mkState0, PAKEState.getRecord, PAKEState.setRecord, upsertAssoc,
          PAKEState.freshPartnerKey, PAKEState.isCorrupt, PAKEPartyRecord.toView,
          PMF.map, PMF.bind_bind, PMF.pure_bind]
      · simp [hydrate0, noGuess1Step, h0, fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor,
          mkState0, PAKEState.getRecord, List.lookup, beq_false_of_ne (ne_key0 h0),
          PMF.map, PMF.pure_bind]

private theorem noGuess1Step_nonTrig_state (sid : PAKESessionId) (pw : List Bool)
    (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (s0 : PAKEStatus) (c0 : Bool)
    (hnt : ∀ g, ¬ (q = .inr (.testPwd sid 0 g) ∧ s0 = .fresh ∧ c0 = false)) :
    (noGuess1Step sid pw q (s0, c0, false)).2.1 = s0 ∧
      (noGuess1Step sid pw q (s0, c0, false)).2.2.2 = false := by
  rcases q with _ | (_ | _ | ⟨sid', p, g⟩ | ⟨sid', p, _⟩)
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · dsimp only [noGuess1Step]
    by_cases h : p = 0 ∧ sid' = sid ∧ s0 = .fresh ∧ c0 = false
    · rcases h with ⟨rfl, rfl, hs, hc⟩
      exact absurd ⟨rfl, hs, hc⟩ (hnt g)
    · rw [ite_eq_right h]
      exact ⟨rfl, rfl⟩
  · dsimp only [noGuess1Step]
    split_ifs <;> exact ⟨rfl, rfl⟩

/-- Bad-event coupling comparing real `fpake` (`C = {1}`) against `noGuess1Step`. -/
public theorem fpake_vs_noGuess1_prog {α : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId) (pw : List Bool) {εKey : ℝ≥0}
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) α)
    (st : PAKEStatus × Bool) (hst : st.1 ≠ .compromised)
    (fReal : α → PAKEStatus × Bool → Option Key → PMF Bool)
    (fNo : α → PAKEStatus × Bool × Bool → PMF Bool)
    (hbase : ∀ a s' c', s' ≠ .compromised →
      ((hydrateKey0 sampleKey κ c').bind fun k? => fReal a (s', c') k?) true ≤
        fNo a (s', c', false) true + εKey)
    (hhit : ∀ a s' c', fNo a (s', c', true) = PMF.pure true) :
    ((hydrate0 sampleKey κ sid pw st).bind fun s =>
      (ProbOracleComp.runWith (fpakeNetStep sampleKey {1}) prog s).bind fun x =>
        match x.2.getRecord 0 sid with
        | some rec => fReal x.1 (rec.status, rec.key.isSome) rec.key
        | none => PMF.pure false) true ≤
    ((ProbOracleComp.runWith (fun q x => PMF.pure (noGuess1Step sid pw q x))
      prog (st.1, st.2, false)).bind fun x => fNo x.1 x.2) true + εKey := by
  induction prog using ProbOracleComp.induction generalizing st with
  | pure a =>
    rcases st with ⟨s0, c0⟩
    simp only [hydrate0, ProbOracleComp.runWith_pure, PMF.bind_map, PMF.pure_bind]
    cases c0 with
    | false => simpa [hydrateKey0, mkState0, PAKEState.getRecord] using hbase a s0 false hst
    | true =>
      simpa [hydrateKey0, mkState0, PAKEState.getRecord, PMF.bind_map] using hbase a s0 true hst
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.bind_bind]
    rw [PMF.bind_comm (hydrate0 sampleKey κ sid pw st) (ProbComp.unifFin n).eval,
      PMF.bind_apply, PMF.bind_apply, ← (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul] :
        (∑' r : Fin (n + 1), (ProbComp.unifFin n).eval r * (εKey : ℝ≥0∞)) = εKey), ← tsum_add]
    exact tsum_le_tsum fun r => (mul_le_mul_right (ih r st hst) _).trans_eq (mul_add _ _ _)
  | query_bind q _ ih =>
    rcases st with ⟨s0, c0⟩
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.pure_bind,
      ← PMF.bind_bind]
    by_cases htrig : ∃ g, q = .inr (.testPwd sid 0 g) ∧ s0 = .fresh ∧ c0 = false
    · rcases htrig with ⟨g, rfl, rfl, rfl⟩
      by_cases hg : g = pw
      · rw [show noGuess1Step sid pw (.inr (.testPwd sid 0 g)) (.fresh, false, false) =
            (.inr (.testResult false), (.interrupted, false, true)) by simp [noGuess1Step, hg],
          noGuess1_bind_hit sid pw _ .interrupted false fNo hhit, PMF.pure_apply_self]
        exact (PMF.coe_le_one _ _).trans le_self_add
      · have hs : fpakeNetStep sampleKey {1} (.inr (.testPwd sid 0 g))
            (mkState0 κ sid pw .fresh none) =
            PMF.pure (.inr (.testResult false), mkState0 κ sid pw .interrupted none) := by
          simp [fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, mkState0, PAKEState.getRecord,
            PAKEState.setRecord, upsertAssoc, beq_false_of_ne hg]
        simpa only [hydrate0, hydrateKey0, Bool.false_eq_true, ↓reduceIte, PMF.pure_map,
          PMF.pure_bind, hs, noGuess1Step, and_self, hg, decide_false, Bool.false_or] using
          ih (.inr (.testResult false)) (.interrupted, false) PAKEStatus.noConfusion
    · rcases hnx : noGuess1Step sid pw q (s0, c0, false) with ⟨r, s', c', h'⟩
      have hsh := noGuess1Step_nonTrig_state sid pw q s0 c0 fun g ⟨hq, hs, hc⟩ =>
        htrig ⟨g, hq, hs, hc⟩
      rw [hnx] at hsh
      rw [fpakeNetStep1_step_eq sampleKey κ sid pw s0 c0 hst q
          (fun _ _ g hq ⟨hp, hs, hs0, hc0⟩ => by subst hp hs hq; exact htrig ⟨g, rfl, hs0, hc0⟩),
        PMF.bind_map, hnx]
      dsimp only [Function.comp_def] at hsh ⊢
      rw [hsh.1, hsh.2, PMF.bind_bind]
      exact ih r (s0, c') hst

/-- Exact correspondence between `noGuess1Step` hit probability and `runUntilTestPwd`. -/
public theorem noGuess1_hit_eq_runUntilTestPwd {α : Type} (sid : PAKESessionId) (pw : List Bool)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) α) (comp : Bool)
    (fNo : α → PAKEStatus × Bool × Bool → PMF Bool)
    (hhit : ∀ a s' c', fNo a (s', c', true) = PMF.pure true)
    (hint : ∀ a c', fNo a (.interrupted, c', false) = PMF.pure false) :
    (ProbOracleComp.runWith (fun q x => PMF.pure (noGuess1Step sid pw q x))
      prog (.fresh, comp, false)).bind (fun (a, x) => fNo a x) =
    (runUntilTestPwd sid prog comp).eval.bind fun
      | .inl g => PMF.pure (decide (g = pw))
      | .inr (a, comp') => fNo a (.fresh, comp', false) := by
  induction prog using ProbOracleComp.induction generalizing comp with
  | pure _ =>
    rw [runUntilTestPwd_pure, ProbOracleComp.runWith_pure, PMF.pure_bind,
      ProbComp.eval_pure, PMF.pure_bind]
  | sample_bind _ _ ih =>
    rw [runUntilTestPwd_sample_bind, ProbOracleComp.runWith_sample_bind, ProbComp.eval_bind,
      PMF.bind_bind, PMF.bind_bind]
    exact congrArg (PMF.bind _) (funext fun r => ih r comp)
  | query_bind q _ ih =>
    rw [runUntilTestPwd_query_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      PMF.pure_bind]
    rcases q with _ | bq
    · exact ih (.inl none) comp
    · cases bq with
      | listSessions | readSession _ _ => exact ih _ comp
      | newKey _ _ _ => dsimp only [noGuess1Step, fpakePreGuessStep]; split_ifs <;> exact ih _ _
      | testPwd sid' p g =>
        rw [show noGuess1Step sid pw (.inr (.testPwd sid' p g)) (.fresh, comp, false) =
            (if p = 0 ∧ sid' = sid ∧ PAKEStatus.fresh = .fresh ∧ comp = false then
              (.inr (.testResult false), (.interrupted, false, false || decide (g = pw)))
            else (.inr (.testResult false), (.fresh, comp, false))) from rfl,
          show fpakePreGuessStep sid (.inr (.testPwd sid' p g)) comp =
            (if p = 0 ∧ sid' = sid ∧ comp = false then .inl g
            else .inr (.inr (.testResult false), comp)) from rfl]
        by_cases htrig : p = 0 ∧ sid' = sid ∧ comp = false
        · rcases htrig with ⟨rfl, rfl, rfl⟩
          simp only [and_self, ↓reduceIte, Bool.false_or, ProbComp.eval_pure, PMF.pure_bind]
          by_cases hg : g = pw
          · rw [hg, decide_eq_true rfl]
            exact noGuess1_bind_hit sid' pw _ .interrupted false fNo hhit
          · simp only [hg, decide_false]
            refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
              fun ⟨a, s', c', h'⟩ hx => ?_).trans (PMF.bind_const _ _)
            rcases (noGuess1_status_mono sid' pw _ .interrupted false false
              (a, s', c', h') hx).2 rfl with ⟨hs, hh⟩
            subst hs
            subst hh
            exact hint a c'
        · have h1 : ¬ (p = 0 ∧ sid' = sid ∧ PAKEStatus.fresh = .fresh ∧ comp = false) :=
            fun ⟨hp, hs, _, hc⟩ => htrig ⟨hp, hs, hc⟩
          rw [ite_eq_right h1, ite_eq_right htrig]
          exact ih (.inr (.testResult false)) comp

end Cslib.Crypto.Protocols.UC.PAKE
