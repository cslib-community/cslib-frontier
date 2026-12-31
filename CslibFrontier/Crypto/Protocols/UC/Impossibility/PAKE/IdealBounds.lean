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

/-!
# Ideal-Side Pre-Guess Coupling and Single-Guess Secrecy for `fpake`

This module provides the pure ideal-functionality engine underlying
`CslibFrontier/Crypto/Protocols/UC/Impossibility/PAKE.lean`:

1. Password-independent pre-guess view `fpakePreGuessStep` and aborting interpreter
   `runUntilTestPwd` for `C = {1}`, plus its query budget `isQueryBounded_runUntilTestPwd`.
2. Bad-event coupling `fpake_vs_noGuess1_prog` and exact extraction identity
   `noGuess1_hit_eq_runUntilTestPwd` against `noGuess1Step` for `C = {1}`.
3. Sharp `2 * epsPwd` single-online-guess secrecy bound `fpake_single_guess_secrecy_corrupt0` for
   `C = {0}` against arbitrary (even unbounded) simulators `S0`, proved via a bad-event reduction
   to `dummy0Step` and fresh-key hydration equivalence `EqModPwKey1`.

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

* `Cslib.Crypto.Protocols.UC.PAKE.isQueryBounded_runUntilTestPwd`.
* `Cslib.Crypto.Protocols.UC.PAKE.execMachine_fpake_runFrom_map`,
  `Cslib.Crypto.Protocols.UC.PAKE.runWith_fpake_inr`.
* `Cslib.Crypto.Protocols.UC.PAKE.noGuess1_status_mono`,
  `Cslib.Crypto.Protocols.UC.PAKE.noGuess1_bind_hit`,
  `Cslib.Crypto.Protocols.UC.PAKE.fpake_vs_noGuess1_prog`,
  `Cslib.Crypto.Protocols.UC.PAKE.noGuess1_hit_eq_runUntilTestPwd`.
* `Cslib.Crypto.Protocols.UC.PAKE.fpake_single_guess_secrecy_corrupt0`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKE

open Probability Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.ForMathlib.List (upsertAssoc lookup_upsertAssoc)
open scoped ENNReal NNReal

section PreGuessAndCoupling
variable {Key : Type}

/-- Pure view of `corruptRouter {1} (fpake.toProtocol k {1})` from a fresh honest `(0, sid)` with
completion flag `comp`. Returns `Sum.inl g` on the first unclosed `testPwd sid 0 g`. -/
@[expose] def fpakePreGuessStep (sid : PAKESessionId)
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
def runUntilTestPwd {α : Type} (sid : PAKESessionId)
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
theorem isQueryBounded_runUntilTestPwd {α : Type} (sid : PAKESessionId)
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
      ih r (t := t - 1) (by
        have h := hcont r
        exact (LawfulMonad.pure_bind r cont) ▸ h) comp
  | query_bind q cont ih =>
    rw [runUntilTestPwd_query_bind]
    obtain ⟨hn, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp ht
    change 1 ≤ t at hn
    cases fpakePreGuessStep sid q comp with
    | inl _ => exact .pure _ t
    | inr rc =>
      exact (ih rc.1 (t := t - 1) (by
        have h := hcont rc.1
        exact (LawfulMonad.pure_bind rc.1 cont) ▸ h) rc.2).mono (Nat.sub_le t 1)

/-- Generic single-guess secrecy environment (`C = {0}`). -/
@[expose] def pakeGuessEnv {AdvQ AdvR : Type} (samplePwd : ℕ → ProbComp (List Bool))
    (sid : PAKESessionId)
    (prog : ℕ → List Bool →
      ProbOracleComp (execSpec 2 PAKEInput (PAKEOutput Key) AdvQ AdvR) (Option (List Bool))) :
    Environment 2 PAKEInput (PAKEOutput Key) AdvQ AdvR := fun κ z => do
  let pw ← ProbOracleComp.sample (samplePwd κ)
  let _ ← queryParty 1 (.newSession sid pw)
  return decide ((← prog κ z) = some pw)

/-- Routed single-step transition kernel of `(fpake sampleKey).toProtocol` under
`corruptRouter`. -/
@[expose] noncomputable def fpakeRouterStep (sampleKey : ℕ → ProbComp Key) (C : Finset (Fin 2))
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
@[expose] noncomputable def fpakeNetStep (sampleKey : ℕ → ProbComp Key) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (s : PAKEState Key) :
    PMF (RoutedNetR (PAKEOutput Key) PAKEBackR × PAKEState Key) :=
  fpakeRouterStep sampleKey C (.inr q) s

/-- Unfold `execMachine (fpake sampleKey).toProtocol A k C` into `ProbOracleComp.runWith` over
`fpakeRouterStep`. -/
theorem execMachine_fpake_runFrom_map {AdvQ AdvR α β : Type}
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
        exact (Machine.closeEval_sample _).trans (by
          change ProbComp.eval (pure (fpakeOnInput i x s)) = PMF.pure _
          exact ProbComp.eval_pure _)
    · by_cases hi : i ∈ C
      · simp only [fpakeRouterStep, ite_eq_left hi]
        exact (closeEval_corruptRouter_inr_inl_mem C P hi x s).trans (by
          dsimp only [P, IdealFunctionality.toProtocol, fpake, StateT.run]
          rw [Machine.closeEval_sample, ProbComp.eval_pure]
          simp only [PMF.map, PMF.pure_bind]; rfl)
      · simp only [fpakeRouterStep, ite_eq_right hi]
        exact closeEval_corruptRouter_inr_inl_notMem C P hi x s
    · exact (closeEval_corruptRouter_inr_inr C P bq s).trans (by
        dsimp only [P, IdealFunctionality.toProtocol, fpake, StateT.run]
        rw [Machine.closeEval_sample]; rfl)
  let sF' : (corruptRouter C P).State := sF
  let f' : α × ((liftAdversary (A κ C)).State × (corruptRouter C P).State) → β := f
  have h1 : (Machine.closeEval ((execMachine (fpake sampleKey).toProtocol A κ C).runFrom
      prog (sA, sF))).map f =
    (Machine.closeEval ((Equiv.prodAssoc α (liftAdversary (A κ C)).State
      (corruptRouter C P).State : _ → _) <$>
      (corruptRouter C P).runFrom ((liftAdversary (A κ C)).runFrom prog sA) sF')).map f' :=
    congrArg (fun p => (Machine.closeEval p).map f')
      (Machine.runFrom_comp (liftAdversary (A κ C)) (corruptRouter C P) prog sA sF')
  refine h1.trans ?_
  rw [Machine.closeEval_map, Machine.closeEval_runFrom]
  rw [show ProbOracleComp.runWith
      (fun q (s : (corruptRouter C P).State) =>
        Machine.closeEval (((corruptRouter C P).handle q).run s))
      ((liftAdversary (A κ C)).runFrom prog sA) sF' =
    ProbOracleComp.runWith (fpakeRouterStep sampleKey C)
      ((liftAdversary (A κ C)).runFrom prog sA) sF' from by
    exact congrFun (congrFun (congrArg (ProbOracleComp.runWith) hstep) _) _]
  change ((ProbOracleComp.runWith (fpakeRouterStep sampleKey C)
      ((liftAdversary (A κ C)).runFrom prog sA) sF').bind
      (PMF.pure ∘ Equiv.prodAssoc α (liftAdversary (A κ C)).State (corruptRouter C P).State)).bind
      (PMF.pure ∘ f') = _
  rw [PMF.bind_bind]
  exact congrArg (PMF.bind _) (funext fun x => PMF.pure_bind _ _)

private theorem liftNet_sample_bind {α β : Type} (p : ProbComp α)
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
theorem runWith_fpake_inr {α : Type} (sampleKey : ℕ → ProbComp Key) (C : Finset (Fin 2))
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
  | query_bind q _ ih =>
    simp only [liftNet, Machine.liftRightProgram, ProbOracleComp.query, OracleComp.interpret_bind,
      ProbOracleComp.runWith_bind]
    exact congrArg (PMF.bind _) (funext fun y => ih y.1 y.2)

/-- Abstract `C = {1}` step returning `false` on every `testPwd` and latching `hit := true` if the
first unclosed `testPwd sid 0 g` matches `pw`. -/
@[expose] def noGuess1Step (sid : PAKESessionId) (pw : List Bool)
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
@[expose] def mkState0 (κ : ℕ) (sid : PAKESessionId) (pw : List Bool)
    (status : PAKEStatus) (k? : Option Key) : PAKEState Key :=
  { secParam := κ, corrupt0 := false, corrupt1 := true,
    sessions := [({ party := 0, sid := sid }, { password := pw, status := status, key := k? })] }

/-- Fresh optional key distribution indexed by completion flag `comp`. -/
@[expose] noncomputable def hydrateKey0 (sampleKey : ℕ → ProbComp Key) (κ : ℕ) (comp : Bool) :
    PMF (Option Key) :=
  if comp then (sampleKey κ).eval.map some else PMF.pure none

/-- Hydrated single-session `C = {1}` state distribution. -/
@[expose] noncomputable def hydrate0 (sampleKey : ℕ → ProbComp Key) (κ : ℕ) (sid : PAKESessionId)
    (pw : List Bool) (st : PAKEStatus × Bool) : PMF (PAKEState Key) :=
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
    · rw [ite_eq_left h]; exact ⟨fun hh => by simp [hh], fun hs => by simp [hs] at h⟩
    · rw [ite_eq_right h]; exact ⟨id, fun hs => ⟨hs, rfl⟩⟩
  · dsimp only [noGuess1Step]; split_ifs <;> exact ⟨id, fun h => ⟨h, rfl⟩⟩

/-- Monotonicity of `hit = true` and `status = .interrupted` under `noGuess1Step`. -/
theorem noGuess1_status_mono {α : Type} (sid : PAKESessionId) (pw : List Bool)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) α) (status : PAKEStatus) (comp hit : Bool) :
    ∀ x ∈ (ProbOracleComp.runWith (fun q st => PMF.pure (noGuess1Step sid pw q st))
      prog (status, comp, hit)).support,
      let (_, status', _, hit') := x
      (hit = true → hit' = true) ∧
      (status = .interrupted → status' = .interrupted ∧ hit' = hit) := by
  induction prog using ProbOracleComp.induction generalizing status comp hit with
  | pure _ =>
    intro x hx; simp only [ProbOracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hx; subst hx; exact ⟨id, fun h => ⟨h, rfl⟩⟩
  | sample_bind _ _ ih =>
    intro x hx; simp only [ProbOracleComp.runWith_sample_bind, PMF.support_bind,
      Set.mem_iUnion] at hx; rcases hx with ⟨r, _, hr⟩; exact ih r status comp hit x hr
  | query_bind q _ ih =>
    intro x hx; simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      PMF.pure_bind] at hx
    have hstep := noGuess1Step_mono sid pw q status comp hit
    rcases hst : (noGuess1Step sid pw q (status, comp, hit)).2 with ⟨s', c', h'⟩
    rw [hst] at hstep hx
    have hr := ih _ s' c' h' x hx
    exact ⟨fun hh => hr.1 (hstep.1 hh), fun hs => ⟨(hr.2 (hstep.2 hs).1).1,
      (hr.2 (hstep.2 hs).1).2.trans (hstep.2 hs).2⟩⟩

/-- Once `hit = true`, any continuation returning `PMF.pure true` on `hit = true` stays `true`. -/
theorem noGuess1_bind_hit {α : Type} (sid : PAKESessionId) (pw : List Bool)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) α) (s : PAKEStatus) (c : Bool)
    (fNo : α → PAKEStatus × Bool × Bool → PMF Bool)
    (hhit : ∀ a s' c', fNo a (s', c', true) = PMF.pure true) :
    (ProbOracleComp.runWith (fun q x => PMF.pure (noGuess1Step sid pw q x))
      prog (s, c, true)).bind (fun (a, x) => fNo a x) = PMF.pure true := by
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun ⟨a, s', c', h'⟩ hx => ?_).trans
    (PMF.bind_const _ _)
  have hh := (noGuess1_status_mono sid pw prog s c true (a, s', c', h') hx).1 rfl
  subst hh; exact hhit a s' c'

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
  · have hstep : ∀ k?, fpakeNetStep sampleKey {1} (.inl (i, x)) (mkState0 κ sid pw s0 k?) =
        PMF.pure (.inl none, mkState0 κ sid pw s0 k?) := fun _ => by
      fin_cases i <;> simp [fpakeNetStep, fpakeRouterStep, fpakeOnInput, mkState0,
        PAKEState.isCorrupt]
    simp only [hydrate0, noGuess1Step, PMF.bind_map]
    simp only [PMF.map, PMF.bind_bind]
    exact congrArg (PMF.bind _) (funext fun k? => by simp [hstep, PMF.pure_bind])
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
      have hstep : ∀ k?, k?.isSome = c0 → fpakeNetStep sampleKey {1} (.inr (.testPwd sid' p g))
          (mkState0 κ sid pw s0 k?) =
          PMF.pure (.inr (.testResult false), mkState0 κ sid pw s0 k?) := fun k? hk => by
        by_cases h0 : p = 0 ∧ sid' = sid
        · rcases h0 with ⟨rfl, rfl⟩
          have hc : (s0 == .fresh && k?.isNone) = false := by cases s0 <;> cases k? <;> simp_all
          simp [fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, mkState0, PAKEState.getRecord, hc,
            PMF.map, PMF.pure_bind]
        · simp [fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, mkState0, PAKEState.getRecord,
            List.lookup, beq_false_of_ne (ne_key0 h0), PMF.map, PMF.pure_bind]
      cases c0 with
      | false =>
        have hcond_nt : ¬ (p = 0 ∧ sid' = sid ∧ s0 = .fresh) := by
          simpa only [and_true] using hnt sid' p g rfl
        simp [hydrate0, hydrateKey0, noGuess1Step, hcond_nt, hstep, PMF.map, PMF.pure_bind]
      | true =>
        simp [hydrate0, hydrateKey0, noGuess1Step, hstep, PMF.map, PMF.pure_bind]
    | newKey sid' p chosen? =>
      by_cases h0 : p = 0 ∧ sid' = sid
      · rcases h0 with ⟨rfl, rfl⟩
        cases c0 with
        | false =>
          cases s0 with
          | compromised => exact absurd rfl hs0
          | interrupted | fresh =>
            simp [hydrate0, hydrateKey0, noGuess1Step, fpakeNetStep, fpakeRouterStep,
              fpakeOnBackdoor, mkState0, PAKEState.getRecord, PAKEState.setRecord, upsertAssoc,
              PAKEState.freshPartnerKey, PAKEState.isCorrupt, PAKEPartyRecord.toView,
              PMF.map, PMF.bind_bind, PMF.pure_bind]
        | true =>
          simp [hydrate0, hydrateKey0, noGuess1Step, fpakeNetStep, fpakeRouterStep,
            fpakeOnBackdoor, mkState0, PAKEState.getRecord, PAKEPartyRecord.toView,
            PMF.map, PMF.pure_bind]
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
    · rcases h with ⟨rfl, rfl, hs, hc⟩; exact absurd ⟨rfl, hs, hc⟩ (hnt g)
    · rw [ite_eq_right h]; exact ⟨rfl, rfl⟩
  · dsimp only [noGuess1Step]; split_ifs <;> exact ⟨rfl, rfl⟩

/-- Bad-event coupling comparing real `fpake` (`C = {1}`) against `noGuess1Step`. -/
theorem fpake_vs_noGuess1_prog {α : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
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
    cases c0
    · simpa [hydrateKey0, mkState0, PAKEState.getRecord] using hbase a s0 false hst
    · simpa [hydrateKey0, mkState0, PAKEState.getRecord, PMF.bind_map] using hbase a s0 true hst
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind]
    have hl : ((hydrate0 sampleKey κ sid pw st).bind fun s =>
        ((ProbComp.unifFin n).eval.bind fun r =>
          ProbOracleComp.runWith (fpakeNetStep sampleKey {1}) (cont r) s).bind
          fun x => match x.2.getRecord 0 sid with
            | some rec => fReal x.1 (rec.status, rec.key.isSome) rec.key
            | none => PMF.pure false) =
      (ProbComp.unifFin n).eval.bind fun r => (hydrate0 sampleKey κ sid pw st).bind fun s =>
        (ProbOracleComp.runWith (fpakeNetStep sampleKey {1}) (cont r) s).bind
          fun x => match x.2.getRecord 0 sid with
            | some rec => fReal x.1 (rec.status, rec.key.isSome) rec.key
            | none => PMF.pure false := by
      simp_rw [PMF.bind_bind]; exact PMF.bind_comm _ _ _
    rw [hl, PMF.bind_bind, PMF.bind_apply, PMF.bind_apply,
      show (εKey : ℝ≥0∞) = ∑' r : Fin (n + 1), (ProbComp.unifFin n).eval r * εKey by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul], ← tsum_add]
    exact tsum_le_tsum fun r => by
      rw [← mul_add]; exact mul_le_mul_right (ih r st hst) _
  | query_bind q _ ih =>
    rcases st with ⟨s0, c0⟩
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.pure_bind,
      ← PMF.bind_bind]
    by_cases htrig : ∃ g, q = .inr (.testPwd sid 0 g) ∧ s0 = .fresh ∧ c0 = false
    · rcases htrig with ⟨g, rfl, rfl, rfl⟩
      by_cases hg : g = pw
      · rw [show noGuess1Step sid pw (.inr (.testPwd sid 0 g)) (.fresh, false, false) =
            (.inr (.testResult false), (.interrupted, false, true)) by
          simp [noGuess1Step, hg]]
        rw [noGuess1_bind_hit sid pw _ .interrupted false fNo hhit, PMF.pure_apply_self]
        exact (PMF.coe_le_one _ _).trans le_self_add
      · have hs : fpakeNetStep sampleKey {1} (.inr (.testPwd sid 0 g))
            (mkState0 κ sid pw .fresh none) =
            PMF.pure (.inr (.testResult false), mkState0 κ sid pw .interrupted none) := by
          simp [fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, mkState0, PAKEState.getRecord,
            PAKEState.setRecord, upsertAssoc, beq_false_of_ne hg]
        simpa only [hydrate0, hydrateKey0, Bool.false_eq_true, ↓reduceIte, PMF.pure_map,
          PMF.pure_bind, hs, noGuess1Step, and_self, hg, decide_false, Bool.false_or] using
          ih (.inr (.testResult false)) (.interrupted, false) PAKEStatus.noConfusion
    · have hnt : ∀ sid' p g, q = .inr (.testPwd sid' p g) →
          ¬ (p = 0 ∧ sid' = sid ∧ s0 = .fresh ∧ c0 = false) := by
        rintro sid' p g rfl ⟨rfl, rfl, hs, hc⟩; exact htrig ⟨g, rfl, hs, hc⟩
      rcases hnx : noGuess1Step sid pw q (s0, c0, false) with ⟨r, s', c', h'⟩
      have hsh := noGuess1Step_nonTrig_state sid pw q s0 c0 fun g ⟨hq, hs, hc⟩ =>
        htrig ⟨g, hq, hs, hc⟩
      rw [hnx] at hsh
      rw [fpakeNetStep1_step_eq sampleKey κ sid pw s0 c0 hst q hnt, PMF.bind_map, hnx]
      dsimp only [Function.comp_def] at hsh ⊢
      obtain ⟨hs_eq, hh_eq⟩ := hsh
      rw [hs_eq, hh_eq, PMF.bind_bind]
      exact ih r (s0, c') hst

/-- Exact correspondence between `noGuess1Step` hit probability and `runUntilTestPwd`. -/
theorem noGuess1_hit_eq_runUntilTestPwd {α : Type} (sid : PAKESessionId) (pw : List Bool)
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
    rw [runUntilTestPwd_pure, ProbOracleComp.runWith_pure, PMF.pure_bind]
    rw [show (pure _ : ProbComp _).eval = PMF.pure _ from ProbComp.eval_pure _, PMF.pure_bind]
  | sample_bind _ _ ih =>
    rw [runUntilTestPwd_sample_bind, ProbOracleComp.runWith_sample_bind, ProbComp.eval_bind,
      PMF.bind_bind, PMF.bind_bind]
    exact congrArg (PMF.bind _) (funext fun r => ih r comp)
  | query_bind q cont ih =>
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
        · rcases htrig with ⟨hp, hs, hc⟩; subst hp hs hc
          simp only [and_self, ↓reduceIte, Bool.false_or, ProbComp.eval_pure, PMF.pure_bind]
          by_cases hg : g = pw
          · rw [hg, show decide (pw = pw) = true from decide_eq_true rfl]
            exact noGuess1_bind_hit sid' pw _ .interrupted false fNo hhit
          · simp only [hg, decide_false]
            refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
              fun ⟨a, s', c', h'⟩ hx => ?_).trans (PMF.bind_const _ _)
            rcases (noGuess1_status_mono sid' pw _ .interrupted false false
              (a, s', c', h') hx).2 rfl with ⟨hs, hh⟩
            subst hs; subst hh; exact hint a c'
        · have h1 : ¬ (p = 0 ∧ sid' = sid ∧ PAKEStatus.fresh = .fresh ∧ comp = false) :=
            fun ⟨hp, hs, _, hc⟩ => htrig ⟨hp, hs, hc⟩
          rw [ite_eq_right h1, ite_eq_right htrig]
          exact ih (.inr (.testResult false)) comp

end PreGuessAndCoupling

section SingleGuessCorrupt0
variable {Key : Type}

private theorem upsertAssoc_self_eq {K V : Type} [DecidableEq K] (k : K) (v₁ v₂ : V)
    (xs : List (K × V)) : upsertAssoc k v₂ (upsertAssoc k v₁ xs) = upsertAssoc k v₂ xs := by
  induction xs with
  | nil => simp [upsertAssoc]
  | cons hd tl ih => rcases hd with ⟨a, b⟩; by_cases h : a = k <;> simp [upsertAssoc, h, ih]

private theorem upsertAssoc_eq_self {K V : Type} [BEq K] [LawfulBEq K] [DecidableEq K]
    {k : K} {v : V} {xs : List (K × V)} (h : xs.lookup k = some v) : upsertAssoc k v xs = xs := by
  induction xs with
  | nil => simp at h
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    by_cases ha : a = k
    · subst ha
      rw [List.lookup_cons_eq_ite, ite_eq_left rfl, Option.some.injEq] at h
      simp [upsertAssoc, h]
    · rw [List.lookup_cons_eq_ite, ite_eq_right (Ne.symm ha)] at h
      simp [upsertAssoc, ha, ih h]

private theorem upsertAssoc_comm_of_some {K V : Type} [BEq K] [LawfulBEq K] [DecidableEq K]
    (xs : List (K × V)) {k₁ k₂ : K} (v₁ v₂ : V) (hne : k₁ ≠ k₂)
    (hm : (xs.lookup k₁).isSome = true) :
    upsertAssoc k₁ v₁ (upsertAssoc k₂ v₂ xs) = upsertAssoc k₂ v₂ (upsertAssoc k₁ v₁ xs) := by
  induction xs with
  | nil => simp at hm
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    by_cases h1 : a = k₁
    · subst h1; simp [upsertAssoc, hne]
    · by_cases h2 : a = k₂
      · subst h2; simp [upsertAssoc, hne.symm]
      · rw [List.lookup_cons_eq_ite, ite_eq_right (Ne.symm h1)] at hm
        simp [upsertAssoc, h1, h2, ih hm]

private theorem setRecord_comm_of_some (s : PAKEState Key) (sid sid' : PAKESessionId)
    (p : Fin 2) (v₁ v₂ : PAKEPartyRecord Key) (hne : ¬ (p = 1 ∧ sid' = sid))
    (hm : (s.getRecord 1 sid).isSome = true) :
    (s.setRecord 1 sid v₁).setRecord p sid' v₂ = (s.setRecord p sid' v₂).setRecord 1 sid v₁ := by
  have hk : ({ party := 1, sid := sid } : PAKESessionKey) ≠ { party := p, sid := sid' } :=
    fun heq => hne ⟨(congrArg PAKESessionKey.party heq).symm,
      (congrArg PAKESessionKey.sid heq).symm⟩
  cases s; simp only [PAKEState.setRecord]
  exact congrArg _ (upsertAssoc_comm_of_some _ v₁ v₂ hk hm).symm

private theorem mem_support_newKey (sampleKey : ℕ → ProbComp Key) (sid : PAKESessionId)
    (p : Fin 2) (chosen? : Option Key) (s : PAKEState Key) {y : PAKEBackR × PAKEState Key}
    (hy : y ∈ (fpakeOnBackdoor sampleKey (.newKey sid p chosen?) s).eval.support) :
    y.2 = s ∨ ∃ (rec : PAKEPartyRecord Key) (k : Key),
      s.getRecord p sid = some rec ∧ rec.key = none ∧
      y.2 = s.setRecord p sid { rec with key := some k } := by
  dsimp only [fpakeOnBackdoor] at hy
  cases hr : s.getRecord p sid with
  | none =>
    simp only [hr, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hy
    exact Or.inl (congrArg Prod.snd hy)
  | some rec =>
    simp only [hr] at hy
    cases hk : rec.key with
    | some k0 =>
      simp only [hk, Option.isSome_some, ↓reduceIte, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hy
      exact Or.inl (congrArg Prod.snd hy)
    | none =>
      simp only [hk, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hy
      cases hs : rec.status with
      | compromised =>
        cases chosen? with
        | some k =>
          have hy' : y ∈ (PMF.pure
              (PAKEBackR.keyDelivered (some ({ rec with key := some k }).toView),
                s.setRecord p sid { rec with key := some k })).support := by
            simpa [hs, ProbComp.eval_pure] using hy
          simp only [PMF.support_pure, Set.mem_singleton_iff] at hy'
          exact Or.inr ⟨rec, k, rfl, hk, congrArg Prod.snd hy'⟩
        | none =>
          have hy' : y ∈ ((sampleKey s.secParam).eval.bind fun k =>
              PMF.pure (PAKEBackR.keyDelivered (some ({ rec with key := some k }).toView),
                s.setRecord p sid { rec with key := some k })).support := by
            simpa [hs, ProbComp.eval_bind, ProbComp.eval_pure, eq_comm] using hy
          simp only [PMF.support_bind, Set.mem_iUnion, PMF.support_pure,
            Set.mem_singleton_iff] at hy'
          rcases hy' with ⟨k, _, rfl⟩; exact Or.inr ⟨rec, k, rfl, hk, rfl⟩
      | interrupted =>
        have hy' : y ∈ ((sampleKey s.secParam).eval.bind fun k =>
            PMF.pure (PAKEBackR.keyDelivered (some ({ rec with key := some k }).toView),
              s.setRecord p sid { rec with key := some k })).support := by
          simpa [hs, ProbComp.eval_bind, ProbComp.eval_pure, eq_comm] using hy
        simp only [PMF.support_bind, Set.mem_iUnion, PMF.support_pure,
          Set.mem_singleton_iff] at hy'
        rcases hy' with ⟨k, _, rfl⟩; exact Or.inr ⟨rec, k, rfl, hk, rfl⟩
      | fresh =>
        cases hfk : s.freshPartnerKey p sid rec.password with
        | some k =>
          have hy' : y ∈ (PMF.pure
              (PAKEBackR.keyDelivered (some ({ rec with key := some k }).toView),
                s.setRecord p sid { rec with key := some k })).support := by
            simpa [hs, hfk, ProbComp.eval_pure] using hy
          simp only [PMF.support_pure, Set.mem_singleton_iff] at hy'
          exact Or.inr ⟨rec, k, rfl, hk, congrArg Prod.snd hy'⟩
        | none =>
          have hy' : y ∈ ((sampleKey s.secParam).eval.bind fun k =>
              PMF.pure (PAKEBackR.keyDelivered (some ({ rec with key := some k }).toView),
                s.setRecord p sid { rec with key := some k })).support := by
            simpa [hs, hfk, ProbComp.eval_bind, ProbComp.eval_pure, eq_comm] using hy
          simp only [PMF.support_bind, Set.mem_iUnion, PMF.support_pure,
            Set.mem_singleton_iff] at hy'
          rcases hy' with ⟨k, _, rfl⟩; exact Or.inr ⟨rec, k, rfl, hk, rfl⟩

private theorem sessionViews_set1_eq (sid : PAKESessionId) (s : PAKEState Key)
    {r₁ r₂ : PAKEPartyRecord Key} (hr₁ : s.getRecord 1 sid = some r₁)
    (hs : r₁.status = r₂.status) (hk : r₁.key.isSome = r₂.key.isSome) :
    (s.setRecord 1 sid r₂).sessionViews = s.sessionViews := by
  rw [PAKEState.sessionViews_setRecord]
  exact upsertAssoc_eq_self (by
    rw [← PAKEState.getView_eq_lookup, PAKEState.getView, hr₁]
    exact congrArg some (by simp [PAKEPartyRecord.toView, hs, hk]))

private def chosenKeyFor (st : PAKEStatus) (c? : Option Key) : Option Key :=
  match st with | .compromised => c? | _ => none

private def hasKey0 (sid : PAKESessionId) (s : PAKEState Key) : Bool :=
  match s.getRecord 0 sid with | some r => r.key.isSome | none => false

private def EqModPwKey1 (sid : PAKESessionId) (s₁ s₂ : PAKEState Key) : Prop :=
  s₁.secParam = s₂.secParam ∧ s₁.corrupt0 = s₂.corrupt0 ∧ s₁.corrupt1 = s₂.corrupt1 ∧
  s₁.sessionViews = s₂.sessionViews ∧
  (∀ p sid', ¬ (p = 1 ∧ sid' = sid) → s₁.getRecord p sid' = s₂.getRecord p sid') ∧
  (s₁.getRecord 1 sid).map (fun r => (r.status, r.key.isSome)) =
    (s₂.getRecord 1 sid).map (fun r => (r.status, r.key.isSome))

private theorem eqMod_setRecord (sid : PAKESessionId) {s₁ s₂ : PAKEState Key}
    (h : EqModPwKey1 sid s₁ s₂) (p : Fin 2) (sid' : PAKESessionId) (r : PAKEPartyRecord Key)
    (hne : ¬ (p = 1 ∧ sid' = sid)) :
    EqModPwKey1 sid (s₁.setRecord p sid' r) (s₂.setRecord p sid' r) := by
  refine ⟨h.1, h.2.1, h.2.2.1, by simp [h.2.2.2.1], fun p' s' h' => ?_, ?_⟩
  · simp only [PAKEState.getRecord_setRecord]; split_ifs <;> first | rfl | exact h.2.2.2.2.1 _ _ h'
  · have hne' : ¬ ((1 : Fin 2) = p ∧ sid = sid') := fun ⟨a, b⟩ => hne ⟨a.symm, b.symm⟩
    simp only [PAKEState.getRecord_setRecord, ite_eq_right hne']
    exact h.2.2.2.2.2

private theorem eqMod_set1 (sid : PAKESessionId) {s₁ s₂ : PAKEState Key}
    (h : EqModPwKey1 sid s₁ s₂) {r₁ r₂ : PAKEPartyRecord Key}
    (hs : r₁.status = r₂.status) (hk : r₁.key.isSome = r₂.key.isSome) :
    EqModPwKey1 sid (s₁.setRecord 1 sid r₁) (s₂.setRecord 1 sid r₂) :=
  ⟨h.1, h.2.1, h.2.2.1, by simp [h.2.2.2.1, PAKEPartyRecord.toView, hs, hk],
    fun p' s' h' => by simp [PAKEState.getRecord_setRecord, h', h.2.2.2.2.1 _ _ h'],
    by simp [PAKEState.getRecord_setRecord, hs, hk]⟩

private theorem eqMod_hasKey0 (sid : PAKESessionId) {s₁ s₂ : PAKEState Key}
    (h : EqModPwKey1 sid s₁ s₂) : hasKey0 sid s₁ = hasKey0 sid s₂ := by
  simp only [hasKey0, h.2.2.2.2.1 0 sid (by simp)]

private theorem eqMod_get1 {sid : PAKESessionId} {s₁ s₂ : PAKEState Key}
    (h : EqModPwKey1 sid s₁ s₂) {r₁ r₂ : PAKEPartyRecord Key}
    (hr₁ : s₁.getRecord 1 sid = some r₁) (hr₂ : s₂.getRecord 1 sid = some r₂) :
    r₁.status = r₂.status ∧ r₁.key.isSome = r₂.key.isSome := by
  have he := h.2.2.2.2.2; rw [hr₁, hr₂] at he
  simpa only [Option.map_some, Option.some.injEq, Prod.mk.injEq] using he

private noncomputable def hydrate1 (sampleKey : ℕ → ProbComp Key) (κ : ℕ) (sid : PAKESessionId)
    (s : PAKEState Key) : PMF (PAKEState Key) :=
  match s.getRecord 1 sid with
  | some r => if r.key.isSome && r.status == .fresh && !hasKey0 sid s then
      (sampleKey κ).eval.map fun k => s.setRecord 1 sid { r with key := some k }
    else PMF.pure s
  | none => PMF.pure s

private theorem eqMod_hydrate1_support (sampleKey : ℕ → ProbComp Key) (κ : ℕ) (sid : PAKESessionId)
    {s t : PAKEState Key} (ht : t ∈ (hydrate1 sampleKey κ sid s).support) :
    EqModPwKey1 sid t s ∧ t.secParam = s.secParam ∧ t.corrupt0 = s.corrupt0 ∧
      t.corrupt1 = s.corrupt1 := by
  dsimp only [hydrate1] at ht
  cases hr : s.getRecord 1 sid with
  | none =>
    simp only [hr, PMF.support_pure, Set.mem_singleton_iff] at ht; subst ht
    exact ⟨⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, rfl⟩, rfl, rfl, rfl⟩
  | some r =>
    simp only [hr] at ht; split_ifs at ht with hc
    · simp only [PMF.support_map, Set.mem_image] at ht; rcases ht with ⟨k, _, rfl⟩
      have hk : r.key.isSome = true := by simp only [Bool.and_eq_true] at hc; exact hc.1.1
      exact ⟨⟨rfl, rfl, rfl, sessionViews_set1_eq sid s hr rfl (by simp [hk]),
        fun p' s' h' => by simp [PAKEState.getRecord_setRecord, h'],
        by simp [PAKEState.getRecord_setRecord, hr, hk]⟩, rfl, rfl, rfl⟩
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at ht; subst ht
      exact ⟨⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, rfl⟩, rfl, rfl, rfl⟩

private theorem hydrate1_set1_fresh (sampleKey : ℕ → ProbComp Key) (κ : ℕ) (sid : PAKESessionId)
    (s : PAKEState Key) (r : PAKEPartyRecord Key) (hs : r.status = .fresh)
    (hh0 : hasKey0 sid s = false) (k : Key) :
    hydrate1 sampleKey κ sid (s.setRecord 1 sid { r with key := some k }) =
      (sampleKey κ).eval.map fun k' => s.setRecord 1 sid { r with key := some k' } := by
  have hh0' : hasKey0 sid
      (s.setRecord 1 sid { password := r.password, key := some k }) = false := by
    simpa [hasKey0, PAKEState.getRecord_setRecord] using hh0
  simp only [hydrate1, PAKEState.getRecord_setRecord, and_self, ↓reduceIte,
    Option.isSome_some, hs, beq_self_eq_true, Bool.and_self]
  rw [hh0']
  simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
  exact congrArg (fun f => (sampleKey κ).eval.map f) (funext fun k' => by
    cases s; exact congrArg (PAKEState.mk _ _ _) (upsertAssoc_self_eq _ _ _ _))

private noncomputable def dummy0Step (sampleKey : ℕ → ProbComp Key) (sid : PAKESessionId)
    (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (st : PAKEState Key × Option (List Bool)) :
    PMF (RoutedNetR (PAKEOutput Key) PAKEBackR × (PAKEState Key × Option (List Bool))) :=
  match q with
  | .inr (.testPwd sid' 1 g) =>
    if sid' = sid then
      match st.1.getRecord 1 sid with
      | some r =>
        if r.status == .fresh && r.key.isNone then
          PMF.pure (.inr (.testResult false),
            (st.1.setRecord 1 sid { r with status := .interrupted }, st.2 <|> some g))
        else PMF.pure (.inr (.testResult false), st)
      | none => PMF.pure (.inr (.testResult false), st)
    else (fpakeNetStep sampleKey {0} q st.1).map fun (r, s') => (r, (s', st.2))
  | _ => (fpakeNetStep sampleKey {0} q st.1).map fun (r, s') => (r, (s', st.2))

private theorem dummy0Step_eq_map_of_ne (sampleKey : ℕ → ProbComp Key) (sid : PAKESessionId)
    (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (hn : ∀ g, q ≠ .inr (.testPwd sid 1 g))
    (st : PAKEState Key × Option (List Bool)) :
    dummy0Step sampleKey sid q st =
      (fpakeNetStep sampleKey {0} q st.1).map fun (r, s') => (r, (s', st.2)) := by
  rcases q with _ | (_ | _ | ⟨sid', p, g⟩ | _) <;> try rfl
  fin_cases p
  · rfl
  · simp [dummy0Step, show sid' ≠ sid from fun hs => hn g (by subst hs; rfl)]

private theorem dummy0Step_meta (sampleKey : ℕ → ProbComp Key) (sid : PAKESessionId)
    (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (st : PAKEState Key × Option (List Bool))
    {y : RoutedNetR (PAKEOutput Key) PAKEBackR × (PAKEState Key × Option (List Bool))}
    (hy : y ∈ (dummy0Step sampleKey sid q st).support) :
    y.2.1.secParam = st.1.secParam ∧ y.2.1.corrupt0 = st.1.corrupt0 ∧
      y.2.1.corrupt1 = st.1.corrupt1 := by
  by_cases ht : ∃ g, q = .inr (.testPwd sid 1 g)
  · rcases ht with ⟨g, rfl⟩
    simp only [dummy0Step, ↓reduceIte] at hy
    cases hr : st.1.getRecord 1 sid with
    | none =>
      simp only [hr, PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨rfl, rfl, rfl⟩
    | some _ =>
      simp only [hr] at hy; split_ifs at hy <;>
        simp only [PMF.support_pure, Set.mem_singleton_iff] at hy <;> subst hy <;>
        exact ⟨rfl, rfl, rfl⟩
  · rw [dummy0Step_eq_map_of_ne sampleKey sid q (fun g h => ht ⟨g, h⟩), PMF.support_map,
      Set.mem_image] at hy
    rcases hy with ⟨z, hz, rfl⟩
    rcases q with ⟨i, x⟩ | bq
    · by_cases hi : i ∈ ({0} : Finset (Fin 2))
      · simp only [fpakeNetStep, fpakeRouterStep, ite_eq_left hi, PMF.support_pure,
          Set.mem_singleton_iff] at hz; subst hz; exact fpakeOnInput_preserves_meta i x st.1
      · simp only [fpakeNetStep, fpakeRouterStep, ite_eq_right hi, PMF.support_pure,
          Set.mem_singleton_iff] at hz; subst hz; exact ⟨rfl, rfl, rfl⟩
    · simp only [fpakeNetStep, fpakeRouterStep, PMF.support_map, Set.mem_image] at hz
      rcases hz with ⟨w, hw, rfl⟩; exact fpakeOnBackdoor_preserves_meta hw

private theorem dummy0_fg_mono {α : Type} (sampleKey : ℕ → ProbComp Key) (sid : PAKESessionId)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) α) (s : PAKEState Key) (g : List Bool) :
    ∀ x ∈ (ProbOracleComp.runWith (dummy0Step sampleKey sid) prog (s, some g)).support,
      x.2.2 = some g := by
  induction prog using ProbOracleComp.induction generalizing s with
  | pure _ => intro x hx; simp only [ProbOracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hx; subst hx; rfl
  | sample_bind _ _ ih => intro x hx; simp only [ProbOracleComp.runWith_sample_bind,
      PMF.support_bind, Set.mem_iUnion] at hx; rcases hx with ⟨r, _, hr⟩; exact ih r s x hr
  | query_bind q _ ih =>
    intro x hx; simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      PMF.support_bind, Set.mem_iUnion] at hx
    rcases hx with ⟨⟨r, s', fg'⟩, hst, hx'⟩
    have hfg : fg' = some g := by
      by_cases ht : ∃ g', q = .inr (.testPwd sid 1 g')
      · rcases ht with ⟨g', rfl⟩
        simp only [dummy0Step, ↓reduceIte] at hst
        cases hr : s.getRecord 1 sid with
        | none => simp only [hr, PMF.support_pure, Set.mem_singleton_iff] at hst
                  exact congrArg (fun z => z.2.2) hst
        | some _ => simp only [hr] at hst; split_ifs at hst <;>
                      simp only [PMF.support_pure, Set.mem_singleton_iff] at hst <;>
                      exact congrArg (fun z => z.2.2) hst
      · rw [dummy0Step_eq_map_of_ne sampleKey sid q (fun g' h => ht ⟨g', h⟩), PMF.support_map,
          Set.mem_image] at hst
        rcases hst with ⟨_, _, heq⟩; exact (congrArg (fun z => z.2.2) heq).symm
    subst hfg; exact ih r s' x hx'

private theorem dummy0Step_newKey0_active (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId) (chosen? : Option Key) (s : PAKEState Key)
    (r0 r1 : PAKEPartyRecord Key) (hr0 : s.getRecord 0 sid = some r0) (hk0 : r0.key = none)
    (hr1 : s.getRecord 1 sid = some r1) (hk1 : r1.key.isSome = true) (hs1 : r1.status = .fresh)
    (hsec : s.secParam = κ) (hc0 : s.corrupt0 = true) (hc1 : s.corrupt1 = false)
    (fg : Option (List Bool))
    (k_cont : RoutedNetR (PAKEOutput Key) PAKEBackR → PAKEState Key → Option (List Bool) →
      PMF (Option (List Bool) × Option (List Bool)))
    (hdone : ∀ a b r, EqModPwKey1 sid a b → hasKey0 sid a = true →
      a.secParam = κ → a.corrupt0 = true → a.corrupt1 = false →
      k_cont r a fg = k_cont r b fg) :
    ((hydrate1 sampleKey κ sid s).bind fun t =>
      (dummy0Step sampleKey sid (.inr (.newKey sid 0 chosen?)) (t, fg)).bind fun x =>
        k_cont x.1 x.2.1 x.2.2) =
    match (match r0.status with | .compromised => chosen? | _ => none) with
    | some k => k_cont (.inr (.keyDelivered (some { r0 with key := some k }.toView)))
        (s.setRecord 0 sid { r0 with key := some k }) fg
    | none => (sampleKey κ).eval.bind fun k =>
        k_cont (.inr (.keyDelivered (some { r0 with key := some k }.toView)))
          (s.setRecord 0 sid { r0 with key := some k }) fg := by
  have hh0 : hasKey0 sid s = false := by simp [hasKey0, hr0, hk0]
  have hd : ∀ k1 k, k_cont (.inr (.keyDelivered (some { r0 with key := some k }.toView)))
      ((s.setRecord 1 sid { r1 with key := some k1 }).setRecord 0 sid
        { r0 with key := some k }) fg =
      k_cont (.inr (.keyDelivered (some { r0 with key := some k }.toView)))
        (s.setRecord 0 sid { r0 with key := some k }) fg := fun k1 k =>
    hdone _ _ _ (eqMod_setRecord sid
      (s₁ := s.setRecord 1 sid { r1 with key := some k1 }) (s₂ := s)
      ⟨rfl, rfl, rfl, (sessionViews_set1_eq sid s hr1 rfl (by simp [hk1])),
        fun p' s' h' => by simp [PAKEState.getRecord_setRecord, h'],
        by simp [PAKEState.getRecord_setRecord, hr1, hk1]⟩ 0 sid _ (by simp))
      (by simp [hasKey0, PAKEState.getRecord_setRecord]) hsec hc0 hc1
  simp only [hydrate1, hr1, hk1, hs1, beq_self_eq_true, Bool.and_self, hh0, Bool.not_false,
    ↓reduceIte, PMF.bind_map]
  have hstep : ∀ k1, (dummy0Step sampleKey sid (.inr (.newKey sid 0 chosen?))
      (s.setRecord 1 sid { password := r1.password, key := some k1 }, fg)).bind
      (fun x => k_cont x.1 x.2.1 x.2.2) =
      match (match r0.status with | .compromised => chosen? | _ => none) with
      | some k => k_cont (.inr (.keyDelivered (some { r0 with key := some k }.toView)))
          (s.setRecord 0 sid { r0 with key := some k }) fg
      | none => if r0.status = .fresh ∧ r1.password = r0.password then
          k_cont (.inr (.keyDelivered (some { r0 with key := some k1 }.toView)))
            (s.setRecord 0 sid { r0 with key := some k1 }) fg
        else (sampleKey κ).eval.bind fun k =>
          k_cont (.inr (.keyDelivered (some { r0 with key := some k }.toView)))
            (s.setRecord 0 sid { r0 with key := some k }) fg := fun k1 => by
    simp only [hs1] at hd
    simp only [dummy0Step, fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor,
      PAKEState.getRecord_setRecord, show (0 : Fin 2) ≠ 1 by decide, false_and, ↓reduceIte,
      hr0, hk0, Option.isSome_none, PAKEState.secParam_setRecord, hsec,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    cases hs0 : r0.status with
    | compromised =>
      simp only [hs0, PAKEPartyRecord.toView, Bool.false_eq_true, ↓reduceIte] at hd ⊢
      cases chosen? with
      | some k =>
        simp only [ProbComp.eval_pure, PMF.pure_bind, Option.isSome_some]
        exact hd k1 k
      | none =>
        simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
        exact congrArg (PMF.bind _) (funext fun k => by simpa [PMF.pure_bind] using hd k1 k)
    | interrupted =>
      simp only [hs0, PAKEPartyRecord.toView, Bool.false_eq_true, ↓reduceIte] at hd ⊢
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      exact congrArg (PMF.bind _) (funext fun k => by simpa [PMF.pure_bind] using hd k1 k)
    | fresh =>
      have hc1' : s.isCorrupt 1 = false := by simp [PAKEState.isCorrupt, hc1]
      simp only [hs0, PAKEPartyRecord.toView, Bool.false_eq_true, ↓reduceIte] at hd ⊢
      simp only [PAKEState.freshPartnerKey, PAKEState.isCorrupt_setRecord, partner_zero, hc1',
        PAKEState.getRecord_setRecord, and_self, ↓reduceIte, beq_self_eq_true,
        Bool.true_and, Bool.false_eq_true]
      by_cases hpw : r1.password = r0.password
      · simpa [hpw, PMF.pure_bind] using hd k1 k1
      · simp only [hpw, beq_false_of_ne hpw, Bool.false_eq_true, ↓reduceIte, and_false,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
        exact congrArg (PMF.bind _) (funext fun k => hd k1 k)
  refine (congrArg (PMF.bind _) (funext hstep)).trans ?_
  cases hs0 : r0.status with
  | compromised =>
    cases chosen? with
    | some k => exact PMF.bind_const _ _
    | none => simp
  | interrupted => simp
  | fresh => split_ifs <;> first | rfl | exact PMF.bind_const _ _

private theorem dummy0Step_newKey0_side (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId) (chosen? : Option Key) (s : PAKEState Key)
    (hsec : s.secParam = κ) (hc0 : s.corrupt0 = true) (hc1 : s.corrupt1 = false)
    (fg : Option (List Bool))
    (k_cont : RoutedNetR (PAKEOutput Key) PAKEBackR → PAKEState Key → Option (List Bool) →
      PMF (Option (List Bool) × Option (List Bool)))
    (hdone : ∀ a b r, EqModPwKey1 sid a b → hasKey0 sid a = true →
      a.secParam = κ → a.corrupt0 = true → a.corrupt1 = false →
      k_cont r a fg = k_cont r b fg) :
    ((hydrate1 sampleKey κ sid s).bind fun t =>
      (dummy0Step sampleKey sid (.inr (.newKey sid 0 chosen?)) (t, fg)).bind fun x =>
        k_cont x.1 x.2.1 x.2.2) =
    match s.getRecord 0 sid with
    | none => (hydrate1 sampleKey κ sid s).bind fun t => k_cont (.inr (.keyDelivered none)) t fg
    | some r0 =>
      if r0.key.isSome then (hydrate1 sampleKey κ sid s).bind fun t =>
          k_cont (.inr (.keyDelivered (some r0.toView))) t fg
      else match (match r0.status with | .compromised => chosen? | _ => none) with
        | some k => k_cont (.inr (.keyDelivered (some { r0 with key := some k }.toView)))
            (s.setRecord 0 sid { r0 with key := some k }) fg
        | none => (sampleKey κ).eval.bind fun k =>
            k_cont (.inr (.keyDelivered (some { r0 with key := some k }.toView)))
              (s.setRecord 0 sid { r0 with key := some k }) fg := by
  cases hr0 : s.getRecord 0 sid with
  | none =>
    refine PMF.bind_congr_on_support _ _ _ fun t ht => ?_
    have ht0 : t.getRecord 0 sid = none := by
      rw [(eqMod_hydrate1_support sampleKey κ sid ht).1.2.2.2.2.1 0 sid (by simp), hr0]
    simp [dummy0Step, fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, ht0,
      PMF.map, PMF.pure_bind, Function.comp_apply]
  | some r0 =>
    cases hk0 : r0.key with
    | some k0 =>
      have hh0 : hasKey0 sid s = true := by simp [hasKey0, hr0, hk0]
      have hhyd : hydrate1 sampleKey κ sid s = PMF.pure s := by
        cases h1 : s.getRecord 1 sid <;> simp [hydrate1, h1, hh0]
      rw [hhyd, PMF.pure_bind, PMF.pure_bind]
      simp [dummy0Step, fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, hr0, hk0,
        PAKEPartyRecord.toView, ProbComp.eval_pure, PMF.map, PMF.pure_bind, Function.comp_def]
    | none =>
      have hh0 : hasKey0 sid s = false := by simp [hasKey0, hr0, hk0]
      simp only [hk0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      cases hr1 : s.getRecord 1 sid with
      | none =>
        simp only [hydrate1, hr1, PMF.pure_bind, dummy0Step, fpakeNetStep, fpakeRouterStep,
          fpakeOnBackdoor, hr0, hk0, Option.isSome_none,
          PAKEState.freshPartnerKey, partner_zero, hsec, PMF.bind_map]
        cases r0.status with
        | compromised => cases chosen? <;> simp [ProbComp.eval_pure,
            PMF.pure_bind, PMF.map, PMF.bind_bind, Function.comp_apply]
        | interrupted | fresh => simp [PMF.pure_bind, PMF.map, PMF.bind_bind, Function.comp_apply]
      | some r1 =>
        by_cases hact : r1.key.isSome = true ∧ r1.status = .fresh
        · exact dummy0Step_newKey0_active sampleKey κ sid chosen? s r0 r1 hr0 hk0 hr1
            hact.1 hact.2 hsec hc0 hc1 fg k_cont hdone
        · have hf : (r1.key.isSome && r1.status == .fresh && !hasKey0 sid s) = false := by
            simp only [hh0, Bool.not_false, Bool.and_true, Bool.and_eq_false_iff,
              beq_eq_false_iff_ne]
            by_cases h1 : r1.key.isSome = true
            · exact Or.inr fun hs => hact ⟨h1, hs⟩
            · exact Or.inl (Bool.eq_false_iff.mpr h1)
          have hfp : s.freshPartnerKey 0 sid r0.password = none := by
            dsimp only [PAKEState.freshPartnerKey]; rw [partner_zero, hr1]
            cases hk1 : r1.key.isSome <;> cases hs1 : r1.status <;>
              simp_all [Option.isSome_iff_ne_none]
          simp only [hydrate1, hr1, hf, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind,
            dummy0Step, fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, hr0, hk0,
            Option.isSome_none, hsec, PMF.bind_map]
          cases r0.status with
          | compromised => cases chosen? <;> simp [ProbComp.eval_pure,
              PMF.pure_bind, PMF.map, PMF.bind_bind, Function.comp_apply]
          | interrupted => simp [PMF.pure_bind, PMF.map, PMF.bind_bind, Function.comp_apply]
          | fresh => simp [hfp, PMF.pure_bind, PMF.map, PMF.bind_bind, Function.comp_apply]

private theorem dummy0Step_newKey0_eqMod (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId) (chosen? : Option Key) {s₁ s₂ : PAKEState Key}
    (h : EqModPwKey1 sid s₁ s₂) (hsec : s₁.secParam = κ) (hc1 : s₁.corrupt1 = false)
    (fg : Option (List Bool))
    (k_cont : RoutedNetR (PAKEOutput Key) PAKEBackR → PAKEState Key → Option (List Bool) →
      PMF (Option (List Bool) × Option (List Bool)))
    (hcont : ∀ r a b, EqModPwKey1 sid a b →
      a.secParam = κ → a.corrupt0 = true → a.corrupt1 = false →
      ((hydrate1 sampleKey κ sid a).bind fun t => k_cont r t fg) =
      ((hydrate1 sampleKey κ sid b).bind fun t => k_cont r t fg))
    (hc0 : s₁.corrupt0 = true) :
    ((hydrate1 sampleKey κ sid s₁).bind fun t =>
      (dummy0Step sampleKey sid (.inr (.newKey sid 0 chosen?)) (t, fg)).bind fun (r, y) =>
        k_cont r y.1 y.2) =
    ((hydrate1 sampleKey κ sid s₂).bind fun t =>
      (dummy0Step sampleKey sid (.inr (.newKey sid 0 chosen?)) (t, fg)).bind fun (r, y) =>
        k_cont r y.1 y.2) := by
  have hdone : ∀ a b r, EqModPwKey1 sid a b → hasKey0 sid a = true →
      a.secParam = κ → a.corrupt0 = true → a.corrupt1 = false →
      k_cont r a fg = k_cont r b fg := fun a b r hab hh ha hb hc => by
    have hh2 : hasKey0 sid b = true := (eqMod_hasKey0 sid hab).symm.trans hh
    cases hga : a.getRecord 1 sid <;> cases hgb : b.getRecord 1 sid <;>
      simpa [hydrate1, hh, hh2, hga, hgb] using hcont r a b hab ha hb hc
  rw [dummy0Step_newKey0_side sampleKey κ sid chosen? s₁ hsec hc0 hc1 fg k_cont hdone,
      dummy0Step_newKey0_side sampleKey κ sid chosen? s₂ (h.1.symm.trans hsec)
        (h.2.1.symm.trans hc0) (h.2.2.1.symm.trans hc1) fg k_cont hdone]
  rw [h.2.2.2.2.1 0 sid (by simp)]
  cases s₂.getRecord 0 sid with
  | none => exact hcont _ s₁ s₂ h hsec hc0 hc1
  | some r0 =>
    dsimp only
    split_ifs
    · exact hcont _ s₁ s₂ h hsec hc0 hc1
    · cases (match r0.status with | .compromised => chosen? | _ => none) with
      | some k =>
        exact hdone _ _ _ (eqMod_setRecord sid h 0 sid _ (by simp))
          (by simp [hasKey0, PAKEState.getRecord_setRecord]) hsec hc0 hc1
      | none =>
        exact congrArg (PMF.bind _) (funext fun k =>
          hdone _ _ _ (eqMod_setRecord sid h 0 sid _ (by simp))
            (by simp [hasKey0, PAKEState.getRecord_setRecord]) hsec hc0 hc1)

private theorem dummy0Step_newKey1_none_eqMod (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId) (chosen? : Option Key) {s₁ s₂ : PAKEState Key}
    (h : EqModPwKey1 sid s₁ s₂) (hsec : s₁.secParam = κ) (hc0 : s₁.corrupt0 = true)
    (hc1 : s₁.corrupt1 = false) (fg : Option (List Bool))
    {r₁ r₂ : PAKEPartyRecord Key}
    (hr1 : s₁.getRecord 1 sid = some r₁) (hr2 : s₂.getRecord 1 sid = some r₂)
    (hs : r₁.status = r₂.status) (hk1f : r₁.key = none) (hk2f : r₂.key = none)
    (k_cont : RoutedNetR (PAKEOutput Key) PAKEBackR → PAKEState Key → Option (List Bool) →
      PMF (Option (List Bool) × Option (List Bool)))
    (hcont : ∀ r a b, EqModPwKey1 sid a b →
      a.secParam = κ → a.corrupt0 = true → a.corrupt1 = false →
      ((hydrate1 sampleKey κ sid a).bind fun t => k_cont r t fg) =
      ((hydrate1 sampleKey κ sid b).bind fun t => k_cont r t fg)) :
    ((hydrate1 sampleKey κ sid s₁).bind fun t =>
      (dummy0Step sampleKey sid (.inr (.newKey sid 1 chosen?)) (t, fg)).bind fun (r, y) =>
        k_cont r y.1 y.2) =
    ((hydrate1 sampleKey κ sid s₂).bind fun t =>
      (dummy0Step sampleKey sid (.inr (.newKey sid 1 chosen?)) (t, fg)).bind fun (r, y) =>
        k_cont r y.1 y.2) := by
  have hsec2 : s₂.secParam = κ := h.1.symm.trans hsec
  simp only [hydrate1, hr1, hr2, hk1f, hk2f, Option.isSome_none, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, dummy0Step, fpakeNetStep, fpakeRouterStep,
    fpakeOnBackdoor, hsec, hsec2, PMF.bind_map]
  by_cases hh0 : hasKey0 sid s₁ = true
  · have hh02 : hasKey0 sid s₂ = true := (eqMod_hasKey0 sid h).symm.trans hh0
    have heq_k : ∀ k₁ k₂,
        k_cont (.inr (.keyDelivered (some { r₁ with key := some k₁ }.toView)))
          (s₁.setRecord 1 sid { r₁ with key := some k₁ }) fg =
        k_cont (.inr (.keyDelivered (some { r₂ with key := some k₂ }.toView)))
          (s₂.setRecord 1 sid { r₂ with key := some k₂ }) fg := fun k₁ k₂ => by
      have hc := hcont (.inr (.keyDelivered (some { r₁ with key := some k₁ }.toView)))
        (s₁.setRecord 1 sid { r₁ with key := some k₁ })
        (s₂.setRecord 1 sid { r₂ with key := some k₂ })
        (eqMod_set1 sid h hs rfl) hsec hc0 hc1
      have h1' : hasKey0 sid (s₁.setRecord 1 sid { r₁ with key := some k₁ }) = true := by
        simpa [hasKey0, PAKEState.getRecord_setRecord] using hh0
      have h2' : hasKey0 sid (s₂.setRecord 1 sid { r₂ with key := some k₂ }) = true := by
        simpa [hasKey0, PAKEState.getRecord_setRecord] using hh02
      simp only [hydrate1, PAKEState.getRecord_setRecord, and_self, ↓reduceIte, h1', h2',
        Bool.not_true, Bool.and_false, Bool.false_eq_true, PMF.pure_bind] at hc
      simpa [PAKEPartyRecord.toView, hs] using hc
    cases hs1 : r₁.status with
    | compromised =>
      have hs2 : r₂.status = .compromised := hs.symm.trans hs1
      simp only [hs1, hs2] at heq_k ⊢
      cases chosen? with
      | some k =>
        simpa [ProbComp.eval_pure, PMF.map, PMF.pure_bind, Function.comp_def] using heq_k k k
      | none =>
        simpa [ProbComp.eval_pure, ProbComp.eval_bind, PMF.map, PMF.bind_bind, PMF.pure_bind,
          Function.comp_def] using
            congrArg (PMF.bind (sampleKey κ).eval) (funext fun k => heq_k k k)
    | interrupted =>
      have hs2 : r₂.status = .interrupted := hs.symm.trans hs1
      simp only [hs1, hs2] at heq_k ⊢
      simpa [ProbComp.eval_pure, ProbComp.eval_bind, PMF.map, PMF.bind_bind,
        PMF.pure_bind, Function.comp_def] using
          congrArg (PMF.bind (sampleKey κ).eval) (funext fun k => heq_k k k)
    | fresh =>
      have hs2 : r₂.status = .fresh := hs.symm.trans hs1
      simp only [hs1, hs2] at heq_k ⊢
      cases s₁.freshPartnerKey 1 sid r₁.password <;> cases s₂.freshPartnerKey 1 sid r₂.password
      · simpa [ProbComp.eval_pure, ProbComp.eval_bind, PMF.map, PMF.bind_bind, PMF.pure_bind,
          Function.comp_def] using
            congrArg (PMF.bind (sampleKey κ).eval) (funext fun k => heq_k k k)
      · simpa [ProbComp.eval_pure, ProbComp.eval_bind, PMF.map, PMF.bind_bind, PMF.pure_bind,
          Function.comp_def] using (congrArg (PMF.bind (sampleKey κ).eval)
            (funext fun k => heq_k k _)).trans (PMF.bind_const _ _)
      · simpa [ProbComp.eval_pure, ProbComp.eval_bind, PMF.map, PMF.bind_bind, PMF.pure_bind,
          Function.comp_def] using (PMF.bind_const _ _).symm.trans
            (congrArg (PMF.bind (sampleKey κ).eval) (funext fun k => heq_k _ k))
      · simpa [ProbComp.eval_pure, PMF.map, PMF.pure_bind, Function.comp_def] using heq_k _ _
  · have hh0f : hasKey0 sid s₁ = false := Bool.eq_false_iff.mpr hh0
    have hh02f : hasKey0 sid s₂ = false := (eqMod_hasKey0 sid h).symm.trans hh0f
    have hfp : ∀ (s : PAKEState Key) (r : PAKEPartyRecord Key),
        hasKey0 sid s = false → s.freshPartnerKey 1 sid r.password = none := fun s r hf => by
      dsimp only [PAKEState.freshPartnerKey, hasKey0] at hf ⊢; simp only [partner_one]
      by_cases hcor : s.isCorrupt 0 = true
      · simp only [hcor, ↓reduceIte]
      · simp only [hcor, Bool.false_eq_true, ↓reduceIte]
        cases h0 : s.getRecord 0 sid with
        | none => rfl
        | some r0 =>
          cases hk0 : r0.key with
          | none => simp [hk0]
          | some k0 =>
            simp only [h0, hk0, Option.isSome_some] at hf; exact absurd hf (by decide)
    cases hs1 : r₁.status with
    | fresh =>
      have hs2 : r₂.status = .fresh := hs.symm.trans hs1
      simp only [hs2, hfp s₁ r₁ hh0f, hfp s₂ r₂ hh02f, PMF.bind_bind, PMF.pure_bind,
        ProbComp.eval_pure, ProbComp.eval_bind, Function.comp_def]
      rcases (sampleKey κ).eval.support_nonempty with ⟨k0, _⟩
      have hc := hcont (.inr (.keyDelivered (some { status := .fresh, completed := true })))
        (s₁.setRecord 1 sid { r₁ with key := some k0 })
        (s₂.setRecord 1 sid { r₂ with key := some k0 })
        (eqMod_set1 sid h hs rfl) hsec hc0 hc1
      rw [hydrate1_set1_fresh sampleKey κ sid s₁ r₁ hs1 hh0f k0,
          hydrate1_set1_fresh sampleKey κ sid s₂ r₂ hs2 hh02f k0,
          PMF.bind_map, PMF.bind_map] at hc
      simpa [PAKEPartyRecord.toView, hs1, hs2, Function.comp_def] using hc
    | compromised =>
      have hs2 : r₂.status = .compromised := hs.symm.trans hs1
      have heq_k : ∀ k,
          k_cont (.inr (.keyDelivered (some { r₁ with key := some k }.toView)))
            (s₁.setRecord 1 sid { r₁ with key := some k }) fg =
          k_cont (.inr (.keyDelivered (some { r₂ with key := some k }.toView)))
            (s₂.setRecord 1 sid { r₂ with key := some k }) fg := fun k => by
        have hc := hcont (.inr (.keyDelivered (some { r₁ with key := some k }.toView)))
          (s₁.setRecord 1 sid { r₁ with key := some k })
          (s₂.setRecord 1 sid { r₂ with key := some k })
          (eqMod_set1 sid h hs rfl) hsec hc0 hc1
        simp only [hydrate1, PAKEState.getRecord_setRecord, and_self, ↓reduceIte, hs1, hs2] at hc
        simpa [PAKEPartyRecord.toView, hs1, hs2] using hc
      cases chosen? with
      | some k =>
        simpa [hs1, hs2, ProbComp.eval_pure, PMF.map, PMF.pure_bind, Function.comp_def] using
          heq_k k
      | none =>
        simpa [hs1, hs2, ProbComp.eval_pure, ProbComp.eval_bind, PMF.map, PMF.bind_bind,
          PMF.pure_bind, Function.comp_def] using
            congrArg (PMF.bind (sampleKey κ).eval) (funext heq_k)
    | interrupted =>
      have hs2 : r₂.status = .interrupted := hs.symm.trans hs1
      have heq_k : ∀ k,
          k_cont (.inr (.keyDelivered (some { r₁ with key := some k }.toView)))
            (s₁.setRecord 1 sid { r₁ with key := some k }) fg =
          k_cont (.inr (.keyDelivered (some { r₂ with key := some k }.toView)))
            (s₂.setRecord 1 sid { r₂ with key := some k }) fg := fun k => by
        have hc := hcont (.inr (.keyDelivered (some { r₁ with key := some k }.toView)))
          (s₁.setRecord 1 sid { r₁ with key := some k })
          (s₂.setRecord 1 sid { r₂ with key := some k })
          (eqMod_set1 sid h hs rfl) hsec hc0 hc1
        simp only [hydrate1, PAKEState.getRecord_setRecord, and_self, ↓reduceIte, hs1, hs2] at hc
        simpa [PAKEPartyRecord.toView, hs1, hs2] using hc
      simpa [hs1, hs2, ProbComp.eval_pure, ProbComp.eval_bind, PMF.map, PMF.bind_bind,
        PMF.pure_bind, Function.comp_def] using
          congrArg (PMF.bind (sampleKey κ).eval) (funext heq_k)

private theorem dummy0Step_newKey1_eqMod (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId) (chosen? : Option Key) {s₁ s₂ : PAKEState Key}
    (h : EqModPwKey1 sid s₁ s₂) (hsec : s₁.secParam = κ) (hc0 : s₁.corrupt0 = true)
    (hc1 : s₁.corrupt1 = false) (fg : Option (List Bool))
    (k_cont : RoutedNetR (PAKEOutput Key) PAKEBackR → PAKEState Key → Option (List Bool) →
      PMF (Option (List Bool) × Option (List Bool)))
    (hcont : ∀ r a b, EqModPwKey1 sid a b →
      a.secParam = κ → a.corrupt0 = true → a.corrupt1 = false →
      ((hydrate1 sampleKey κ sid a).bind fun t => k_cont r t fg) =
      ((hydrate1 sampleKey κ sid b).bind fun t => k_cont r t fg)) :
    ((hydrate1 sampleKey κ sid s₁).bind fun t =>
      (dummy0Step sampleKey sid (.inr (.newKey sid 1 chosen?)) (t, fg)).bind fun (r, y) =>
        k_cont r y.1 y.2) =
    ((hydrate1 sampleKey κ sid s₂).bind fun t =>
      (dummy0Step sampleKey sid (.inr (.newKey sid 1 chosen?)) (t, fg)).bind fun (r, y) =>
        k_cont r y.1 y.2) := by
  cases hr1 : s₁.getRecord 1 sid <;> cases hr2 : s₂.getRecord 1 sid
  · have hc := hcont (.inr (.keyDelivered none)) s₁ s₂ h hsec hc0 hc1
    simpa [hydrate1, hr1, hr2, dummy0Step, fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor,
      ProbComp.eval_pure, PMF.map, PMF.pure_bind, Function.comp_def] using hc
  · have := h.2.2.2.2.2; simp [hr1, hr2] at this
  · have := h.2.2.2.2.2; simp [hr1, hr2] at this
  · rename_i r₁ r₂
    rcases eqMod_get1 h hr1 hr2 with ⟨hs, hk⟩
    by_cases hk1 : r₁.key.isSome = true
    · have hk2 : r₂.key.isSome = true := hk.symm.trans hk1
      have hstep : ∀ (s : PAKEState Key) (r : PAKEPartyRecord Key),
          s.getRecord 1 sid = some r → r.key.isSome = true →
          ∀ t ∈ (hydrate1 sampleKey κ sid s).support,
            (dummy0Step sampleKey sid (.inr (.newKey sid 1 chosen?)) (t, fg)).bind
              (fun (r', y) => k_cont r' y.1 y.2) =
            k_cont (.inr (.keyDelivered (some r.toView))) t fg := fun s r hr hkr t ht => by
        have ht1 := (eqMod_hydrate1_support sampleKey κ sid ht).1
        have hview : (t.getRecord 1 sid).map (fun x => (x.status, x.key.isSome)) =
            some (r.status, true) := by rw [ht1.2.2.2.2.2, hr]; simp [hkr]
        cases htr : t.getRecord 1 sid with
        | none => simp [htr] at hview
        | some rt =>
          simp only [htr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hview
          simp [dummy0Step, fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, htr, hview.2,
            PAKEPartyRecord.toView, hview.1, hkr]
      rw [PMF.bind_congr_on_support _ _ _ (hstep s₁ r₁ hr1 hk1),
          PMF.bind_congr_on_support _ _ _ (hstep s₂ r₂ hr2 hk2),
          show r₁.toView = r₂.toView by simp [PAKEPartyRecord.toView, hs, hk]]
      exact hcont _ s₁ s₂ h hsec hc0 hc1
    · have hk1f : r₁.key = none := by cases hk1' : r₁.key <;> simp_all
      have hk2f : r₂.key = none := by cases hk2' : r₂.key <;> simp_all
      exact dummy0Step_newKey1_none_eqMod sampleKey κ sid chosen? h hsec hc0 hc1 fg
        hr1 hr2 hs hk1f hk2f k_cont hcont

private theorem dummy0Step_set1_comm (sampleKey : ℕ → ProbComp Key) (sid : PAKESessionId)
    (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
    (hn0 : ∀ c, q ≠ .inr (.newKey sid 0 c)) (hn1 : ∀ c, q ≠ .inr (.newKey sid 1 c))
    (s : PAKEState Key) (r1 : PAKEPartyRecord Key) (hr1 : s.getRecord 1 sid = some r1)
    (hk1 : r1.key.isSome = true) (fg : Option (List Bool)) (k : Key) :
    dummy0Step sampleKey sid q (s.setRecord 1 sid { r1 with key := some k }, fg) =
    (dummy0Step sampleKey sid q (s, fg)).map fun (r, (s', fg')) =>
      (r, (s'.setRecord 1 sid { r1 with key := some k }, fg')) := by
  have hm : (s.getRecord 1 sid).isSome = true := by simp [hr1]
  have h1s : (s.setRecord 1 sid { r1 with key := some k }).sessionViews = s.sessionViews :=
    sessionViews_set1_eq sid s hr1 rfl (by simp [hk1])
  rcases q with ⟨i, x⟩ | bq
  · fin_cases i
    · have h0mem : (⟨0, by decide⟩ : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
      simp only [dummy0Step, fpakeNetStep, fpakeRouterStep, h0mem, ↓reduceIte,
        fpakeOnInput, PAKEState.isCorrupt_setRecord, PMF.map, PMF.pure_bind, Function.comp_apply]
      by_cases hc : s.isCorrupt 0 = true
      · simp only [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hc, ↓reduceIte]
      · simp only [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hc, Bool.false_eq_true, ↓reduceIte]
        cases x with
        | poll _ =>
          simp only [PAKEState.getRecord_setRecord, show (0 : Fin 2) ≠ 1 by decide, false_and,
            ↓reduceIte]
          cases s.getRecord 0 _ <;> rfl
        | newSession sid' pw =>
          simp only [PAKEState.getRecord_setRecord, show (0 : Fin 2) ≠ 1 by decide, false_and,
            ↓reduceIte]
          cases s.getRecord 0 sid' with
          | some _ => rfl
          | none =>
            exact congrArg (fun t => PMF.pure (Sum.inl none, t, fg))
              (setRecord_comm_of_some s sid sid' 0 _ _ (by simp) hm)
    · have h1nmem : (⟨1, by decide⟩ : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
      simp only [dummy0Step, fpakeNetStep, fpakeRouterStep, h1nmem, ↓reduceIte, PMF.map,
        PMF.pure_bind, Function.comp_apply]
  · cases bq with
    | listSessions => simp [dummy0Step, fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, h1s,
        ProbComp.eval_pure, PMF.map, PMF.pure_bind, Function.comp_apply]
    | readSession sid' p => simp [dummy0Step, fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor,
        PAKEState.getView_eq_lookup, h1s, ProbComp.eval_pure, PMF.map, PMF.pure_bind,
        Function.comp_apply]
    | testPwd sid' p g =>
      by_cases hp1 : p = 1 ∧ sid' = sid
      · rcases hp1 with ⟨rfl, rfl⟩
        simp [dummy0Step, PAKEState.getRecord_setRecord, hr1,
          Option.isSome_iff_ne_none.mp hk1, PMF.map, PMF.pure_bind, Function.comp_apply]
      · have hd := dummy0Step_eq_map_of_ne sampleKey sid (.inr (.testPwd sid' p g))
          (fun g' he => by cases he; exact hp1 ⟨rfl, rfl⟩)
        simp only [hd, fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor,
          PAKEState.getRecord_setRecord, hp1, ↓reduceIte, ProbComp.eval_pure, PMF.map,
          PMF.pure_bind, Function.comp_apply]
        cases s.getRecord p sid' with
        | none => rfl
        | some rp =>
          dsimp only
          by_cases ht : (rp.status == .fresh && rp.key.isNone) = true
          · simp only [ht, ↓reduceIte, setRecord_comm_of_some s sid sid' p _ _ hp1 hm]
          · simp only [ht, Bool.false_eq_true, ↓reduceIte]
    | newKey sid' p c =>
      have hns : sid' ≠ sid := fun hs => by
        subst hs; fin_cases p <;> [exact hn0 c rfl; exact hn1 c rfl]
      have hp1 : ¬ (p = 1 ∧ sid' = sid) := fun h => hns h.2
      have hp1' : ¬ (partner p = 1 ∧ sid' = sid) := fun h => hns h.2
      simp only [dummy0Step, fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor,
        PAKEState.getRecord_setRecord, hp1, ↓reduceIte, PAKEState.secParam_setRecord,
        show ∀ pw, (s.setRecord 1 sid { r1 with key := some k }).freshPartnerKey p sid' pw =
            s.freshPartnerKey p sid' pw from fun _ => by
          simp [PAKEState.freshPartnerKey, PAKEState.getRecord_setRecord, hp1']]
      cases s.getRecord p sid' with
      | none => simp [ProbComp.eval_pure, PMF.map, PMF.pure_bind, Function.comp_def]
      | some rp =>
        dsimp only
        split_ifs
        · simp [ProbComp.eval_pure, PMF.map, PMF.pure_bind, Function.comp_def]
        · have hcom : ∀ k', (s.setRecord 1 sid { r1 with key := some k }).setRecord p sid'
              { rp with key := some k' } = (s.setRecord p sid' { rp with key := some k' }).setRecord
              1 sid { r1 with key := some k } := fun _ =>
            setRecord_comm_of_some s sid sid' p _ _ hp1 hm
          cases hsrp : rp.status with
          | compromised =>
            simp only [hsrp] at hcom
            cases c with
            | some k' =>
              simp [ProbComp.eval_pure, PMF.map, PMF.pure_bind, Function.comp_def, hcom]
            | none =>
              simp [PMF.map, PMF.bind_bind,
                PMF.pure_bind, Function.comp_def, hcom, PAKEPartyRecord.toView]
          | interrupted =>
            simp only [hsrp] at hcom
            simp [PMF.map, PMF.bind_bind,
              PMF.pure_bind, Function.comp_def, hcom, PAKEPartyRecord.toView]
          | fresh =>
            simp only [hsrp] at hcom
            cases s.freshPartnerKey p sid' rp.password with
            | some k' =>
              simp [ProbComp.eval_pure, PMF.map, PMF.pure_bind, Function.comp_def, hcom,
                PAKEPartyRecord.toView]
            | none =>
              simp [PMF.map, PMF.bind_bind,
                PMF.pure_bind, Function.comp_def, hcom, PAKEPartyRecord.toView]

private theorem dummy0Step_preserves_rec1_other (sampleKey : ℕ → ProbComp Key) (sid : PAKESessionId)
    (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
    (hn0 : ∀ c, q ≠ .inr (.newKey sid 0 c)) (hn1 : ∀ c, q ≠ .inr (.newKey sid 1 c))
    (s : PAKEState Key) {fg : Option (List Bool)}
    {y : RoutedNetR (PAKEOutput Key) PAKEBackR × (PAKEState Key × Option (List Bool))}
    (hy : y ∈ (dummy0Step sampleKey sid q (s, fg)).support) :
    (y.2.1.getRecord 1 sid = s.getRecord 1 sid ∨
      ∃ r1, s.getRecord 1 sid = some r1 ∧ r1.status = .fresh ∧ r1.key = none ∧
        y.2.1.getRecord 1 sid = some { r1 with status := .interrupted }) ∧
    hasKey0 sid y.2.1 = hasKey0 sid s := by
  by_cases ht : ∃ g, q = .inr (.testPwd sid 1 g)
  · rcases ht with ⟨g, rfl⟩
    simp only [dummy0Step, ↓reduceIte] at hy
    cases hr : s.getRecord 1 sid with
    | none =>
      simp only [hr, PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy
      exact ⟨Or.inl hr, rfl⟩
    | some r1 =>
      simp only [hr] at hy; split_ifs at hy with hc
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
        exact ⟨Or.inr ⟨r1, rfl, hc.1, hc.2, by simp [PAKEState.getRecord_setRecord]⟩, by
          simp [hasKey0, PAKEState.getRecord_setRecord, show (0 : Fin 2) ≠ 1 by decide]⟩
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy
        exact ⟨Or.inl hr, rfl⟩
  · rw [dummy0Step_eq_map_of_ne sampleKey sid q (fun g h => ht ⟨g, h⟩), PMF.support_map,
      Set.mem_image] at hy
    rcases hy with ⟨z, hz, rfl⟩
    rcases q with ⟨i, x⟩ | bq
    · by_cases hi : i ∈ ({0} : Finset (Fin 2))
      · simp only [fpakeNetStep, fpakeRouterStep, ite_eq_left hi, PMF.support_pure,
          Set.mem_singleton_iff] at hz; subst hz; dsimp only [fpakeOnInput]
        split_ifs
        · exact ⟨Or.inl rfl, rfl⟩
        · cases x with
          | poll _ => dsimp only; cases s.getRecord i _ <;> exact ⟨Or.inl rfl, rfl⟩
          | newSession sid' pw =>
            dsimp only
            cases hr0 : s.getRecord i sid' with
            | some _ => exact ⟨Or.inl rfl, rfl⟩
            | none =>
              have hi0 : i = 0 := Finset.mem_singleton.mp hi; subst hi0
              refine ⟨Or.inl (by simp [PAKEState.getRecord_setRecord,
                show (1 : Fin 2) ≠ 0 by decide]), ?_⟩
              simp only [hasKey0, PAKEState.getRecord_setRecord]
              split_ifs with he
              · rcases he with ⟨_, rfl⟩; simp [hr0]
              · rfl
      · simp only [fpakeNetStep, fpakeRouterStep, ite_eq_right hi, PMF.support_pure,
          Set.mem_singleton_iff] at hz; subst hz; exact ⟨Or.inl rfl, rfl⟩
    · simp only [fpakeNetStep, fpakeRouterStep, PMF.support_map, Set.mem_image] at hz
      rcases hz with ⟨w, hw, rfl⟩
      cases bq with
      | listSessions | readSession _ _ =>
        simp only [fpakeOnBackdoor, ProbComp.eval_pure, PMF.support_pure,
          Set.mem_singleton_iff] at hw; subst hw; exact ⟨Or.inl rfl, rfl⟩
      | testPwd sid' p g =>
        have hp1 : ¬ (p = 1 ∧ sid' = sid) := fun ⟨hp, hs⟩ => by subst hp hs; exact ht ⟨g, rfl⟩
        simp only [fpakeOnBackdoor, ProbComp.eval_pure] at hw
        cases hr : s.getRecord p sid' with
        | none => simp only [hr, PMF.support_pure, Set.mem_singleton_iff] at hw; subst hw
                  exact ⟨Or.inl rfl, rfl⟩
        | some rp =>
          simp only [hr] at hw; split_ifs at hw <;>
            simp only [PMF.support_pure, Set.mem_singleton_iff] at hw <;> subst hw
          · refine ⟨Or.inl (by simp [PAKEState.getRecord_setRecord,
              show ¬ ((1 : Fin 2) = p ∧ sid = sid') from fun ⟨a, b⟩ => hp1 ⟨a.symm, b.symm⟩]), ?_⟩
            simp only [hasKey0, PAKEState.getRecord_setRecord]
            split_ifs with he
            · rcases he with ⟨rfl, rfl⟩; simp [hr]
            · rfl
          · refine ⟨Or.inl (by simp [PAKEState.getRecord_setRecord,
              show ¬ ((1 : Fin 2) = p ∧ sid = sid') from fun ⟨a, b⟩ => hp1 ⟨a.symm, b.symm⟩]), ?_⟩
            simp only [hasKey0, PAKEState.getRecord_setRecord]
            split_ifs with he
            · rcases he with ⟨rfl, rfl⟩; simp [hr]
            · rfl
          · exact ⟨Or.inl rfl, rfl⟩
      | newKey sid' p c =>
        have hns : sid' ≠ sid := fun hs => by
          subst hs; fin_cases p <;> [exact hn0 c rfl; exact hn1 c rfl]
        rcases mem_support_newKey sampleKey sid' p c s hw with hEq | ⟨_, _, _, _, hEq⟩
        · rw [hEq]; exact ⟨Or.inl rfl, rfl⟩
        · rw [hEq]
          exact ⟨Or.inl (by simp [PAKEState.getRecord_setRecord, hns.symm]),
            by simp [hasKey0, PAKEState.getRecord_setRecord, hns.symm]⟩

private theorem dummy0Step_hydrate1_comm (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId) (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
    (hn0 : ∀ c, q ≠ .inr (.newKey sid 0 c)) (hn1 : ∀ c, q ≠ .inr (.newKey sid 1 c))
    (s : PAKEState Key) (fg : Option (List Bool))
    (k_cont : RoutedNetR (PAKEOutput Key) PAKEBackR → PAKEState Key → Option (List Bool) →
      PMF (Option (List Bool) × Option (List Bool))) :
    ((hydrate1 sampleKey κ sid s).bind fun t =>
      (dummy0Step sampleKey sid q (t, fg)).bind fun x => k_cont x.1 x.2.1 x.2.2) =
    (dummy0Step sampleKey sid q (s, fg)).bind fun x =>
      (hydrate1 sampleKey κ sid x.2.1).bind fun t' => k_cont x.1 t' x.2.2 := by
  cases hr1 : s.getRecord 1 sid with
  | none =>
    simp only [hydrate1, hr1, PMF.pure_bind]
    refine PMF.bind_congr_on_support _ _ _ fun (r, s', fg') hy => ?_
    rcases (dummy0Step_preserves_rec1_other sampleKey sid q hn0 hn1 s hy).1 with h1 | ⟨_, h⟩
    · simp [h1.trans hr1]
    · simp [hr1] at h
  | some r1 =>
    by_cases hact : r1.key.isSome = true ∧ r1.status = .fresh ∧ hasKey0 sid s = false
    · rcases hact with ⟨hk1, hs1, hh0⟩
      simp only [hydrate1, hr1, hk1, hs1, beq_self_eq_true, Bool.and_self, hh0, Bool.not_false,
        ↓reduceIte, PMF.bind_map]
      have hcomm_k : ∀ k, (dummy0Step sampleKey sid q
          (s.setRecord 1 sid { password := r1.password, key := some k }, fg)).bind
            (fun x => k_cont x.1 x.2.1 x.2.2) =
          (dummy0Step sampleKey sid q (s, fg)).bind fun x =>
            k_cont x.1 (x.2.1.setRecord 1 sid { password := r1.password, key := some k }) x.2.2 :=
        fun k => by
          have hc := dummy0Step_set1_comm sampleKey sid q hn0 hn1 s r1 hr1 hk1 fg k
          simp only [hs1] at hc
          rw [hc, PMF.bind_map]; rfl
      refine (congrArg (PMF.bind _) (funext hcomm_k)).trans ?_
      rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun (r, s', fg') hy => ?_
      have hp := dummy0Step_preserves_rec1_other sampleKey sid q hn0 hn1 s hy
      have hr1' : s'.getRecord 1 sid = some r1 := by
        rcases hp.1 with h1 | ⟨r', hr', _, hkn, _⟩
        · exact h1.trans hr1
        · cases hr'.symm.trans hr1; simp [hkn] at hk1
      simp only [hr1', hk1, hs1, beq_self_eq_true, Bool.and_self, hp.2.trans hh0,
        Bool.not_false, ↓reduceIte, PMF.bind_map, Function.comp_def]
    · have hf : (r1.key.isSome && r1.status == .fresh && !hasKey0 sid s) = false := by
        by_cases a : r1.key.isSome = true
        · by_cases b : r1.status = .fresh
          · have c : hasKey0 sid s = true := by
              by_contra hnc; exact hact ⟨a, b, Bool.eq_false_iff.mpr hnc⟩
            simp [a, b, c]
          · simp [a, b]
        · simp [Bool.eq_false_iff.mpr a]
      simp only [hydrate1, hr1, hf, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
      refine PMF.bind_congr_on_support _ _ _ fun (r, s', fg') hy => ?_
      have hp := dummy0Step_preserves_rec1_other sampleKey sid q hn0 hn1 s hy
      rcases hp.1 with h1 | ⟨_, _, _, _, h2⟩
      · simp [h1.trans hr1, hp.2, hf]
      · simp [h2]

private theorem dummy0Step_other_eqMod (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId) (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
    (hn0 : ∀ c, q ≠ .inr (.newKey sid 0 c)) (hn1 : ∀ c, q ≠ .inr (.newKey sid 1 c))
    {s₁ s₂ : PAKEState Key} (h : EqModPwKey1 sid s₁ s₂) (hsec : s₁.secParam = κ)
    (hc0 : s₁.corrupt0 = true) (hc1 : s₁.corrupt1 = false) (fg : Option (List Bool))
    (k_cont : RoutedNetR (PAKEOutput Key) PAKEBackR → PAKEState Key → Option (List Bool) →
      PMF (Option (List Bool) × Option (List Bool)))
    (hcont : ∀ r fg' a b, EqModPwKey1 sid a b →
      a.secParam = κ → a.corrupt0 = true → a.corrupt1 = false →
      ((hydrate1 sampleKey κ sid a).bind fun t => k_cont r t fg') =
      ((hydrate1 sampleKey κ sid b).bind fun t => k_cont r t fg')) :
    ((hydrate1 sampleKey κ sid s₁).bind fun t =>
      (dummy0Step sampleKey sid q (t, fg)).bind fun (r, y) => k_cont r y.1 y.2) =
    ((hydrate1 sampleKey κ sid s₂).bind fun t =>
      (dummy0Step sampleKey sid q (t, fg)).bind fun (r, y) => k_cont r y.1 y.2) := by
  rw [dummy0Step_hydrate1_comm sampleKey κ sid q hn0 hn1 s₁ fg k_cont,
      dummy0Step_hydrate1_comm sampleKey κ sid q hn0 hn1 s₂ fg k_cont]
  have h1 : ∀ {p : Fin 2} {sid' : PAKESessionId}, ¬ (p = 1 ∧ sid' = sid) →
      s₁.getRecord p sid' = s₂.getRecord p sid' := fun hne => h.2.2.2.2.1 _ _ hne
  have hcorr : ∀ p, s₁.isCorrupt p = s₂.isCorrupt p := fun _ => by
    simp [PAKEState.isCorrupt, h.2.1, h.2.2.1]
  rcases q with ⟨i, x⟩ | bq
  · fin_cases i
    · have hc10 : s₁.isCorrupt 0 = true := by simp [PAKEState.isCorrupt, hc0]
      have hc20 : s₂.isCorrupt 0 = true := (hcorr 0).symm.trans hc10
      have h0mem : (⟨0, by decide⟩ : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
      simp only [dummy0Step, fpakeNetStep, fpakeRouterStep, h0mem, ↓reduceIte,
        fpakeOnInput, PMF.map, PMF.pure_bind, Function.comp_apply]
      rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hc10, hc20]
      exact hcont _ _ _ _ h hsec hc0 hc1
    · have h1nmem : (⟨1, by decide⟩ : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
      simp only [dummy0Step, fpakeNetStep, fpakeRouterStep, h1nmem, ↓reduceIte, PMF.map,
        PMF.pure_bind, Function.comp_apply]
      exact hcont _ _ _ _ h hsec hc0 hc1
  · cases bq with
    | listSessions =>
      simp only [dummy0Step, fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor,
        h.2.2.2.1, ProbComp.eval_pure, PMF.map, PMF.pure_bind, Function.comp_apply]
      exact hcont _ _ _ _ h hsec hc0 hc1
    | readSession sid' p =>
      simp only [dummy0Step, fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor,
        PAKEState.getView_eq_lookup, h.2.2.2.1, ProbComp.eval_pure, PMF.map, PMF.pure_bind,
        Function.comp_apply]
      exact hcont _ _ _ _ h hsec hc0 hc1
    | testPwd sid' p g =>
      by_cases hp1 : p = 1 ∧ sid' = sid
      · rcases hp1 with ⟨hp, hs⟩; subst hp hs
        cases hr1 : s₁.getRecord 1 sid' <;> cases hr2 : s₂.getRecord 1 sid'
        · simp only [dummy0Step, hr1, hr2, ↓reduceIte, PMF.pure_bind]
          exact hcont _ _ _ _ h hsec hc0 hc1
        · have := h.2.2.2.2.2; simp [hr1, hr2] at this
        · have := h.2.2.2.2.2; simp [hr1, hr2] at this
        · rename_i r₁ r₂
          rcases eqMod_get1 h hr1 hr2 with ⟨hs, hk⟩
          have hn : r₁.key.isNone = r₂.key.isNone := by
            cases a : r₁.key <;> cases b : r₂.key <;> simp_all
          simp only [dummy0Step, ↓reduceIte, hr1, hr2, hs, hn]
          split_ifs
          · simpa only [PMF.pure_bind] using
              hcont _ _ _ _ (eqMod_set1 sid' h (r₁ := { r₁ with status := .interrupted })
                (r₂ := { r₂ with status := .interrupted }) rfl hk) hsec hc0 hc1
          · simpa only [PMF.pure_bind] using hcont _ _ _ _ h hsec hc0 hc1
      · have hd := dummy0Step_eq_map_of_ne sampleKey sid (.inr (.testPwd sid' p g))
          (fun g' he => by cases he; exact hp1 ⟨rfl, rfl⟩)
        simp only [hd, fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, h1 hp1, ProbComp.eval_pure,
          PMF.map, PMF.pure_bind, Function.comp_def]
        cases s₂.getRecord p sid' with
        | none => exact hcont _ _ _ _ h hsec hc0 hc1
        | some rp =>
          dsimp only
          by_cases ht : (rp.status == .fresh && rp.key.isNone) = true
          · simp only [ht, ↓reduceIte]
            exact hcont _ _ _ _ (eqMod_setRecord sid h _ _ _ hp1) hsec hc0 hc1
          · simp only [ht, Bool.false_eq_true, ↓reduceIte]
            exact hcont _ _ _ _ h hsec hc0 hc1
    | newKey sid' p c =>
      have hns : sid' ≠ sid := fun hs => by
        subst hs; fin_cases p <;> [exact hn0 c rfl; exact hn1 c rfl]
      have hp1 : ¬ (p = 1 ∧ sid' = sid) := fun h => hns h.2
      have hp1' : ¬ (partner p = 1 ∧ sid' = sid) := fun h => hns h.2
      have hfp : ∀ pw, s₁.freshPartnerKey p sid' pw = s₂.freshPartnerKey p sid' pw := fun _ => by
        simp [PAKEState.freshPartnerKey, hcorr, h1 hp1']
      simp only [dummy0Step, fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, h1 hp1, h.1,
        PMF.map, PMF.bind_bind, Function.comp_def]
      cases hr : s₂.getRecord p sid' with
      | none =>
        simp only [ProbComp.eval_pure, PMF.pure_bind]
        exact hcont _ _ _ _ h hsec hc0 hc1
      | some rp =>
        dsimp only
        split_ifs
        · simp only [ProbComp.eval_pure, PMF.pure_bind]
          exact hcont _ _ _ _ h hsec hc0 hc1
        · rw [hfp rp.password]
          cases rp.status with
          | compromised =>
            cases c with
            | none =>
              simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
              exact congrArg (PMF.bind _) (funext fun _ =>
                hcont _ _ _ _ (eqMod_setRecord sid h _ _ _ hp1) hsec hc0 hc1)
            | some _ =>
              simp only [PAKEPartyRecord.toView_mk, Option.isSome_some, ProbComp.eval_pure,
                PMF.pure_bind]
              exact hcont _ _ _ _ (eqMod_setRecord sid h _ _ _ hp1) hsec hc0 hc1
          | interrupted =>
            simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
            exact congrArg (PMF.bind _) (funext fun _ =>
              hcont _ _ _ _ (eqMod_setRecord sid h _ _ _ hp1) hsec hc0 hc1)
          | fresh =>
            cases s₂.freshPartnerKey p sid' rp.password with
            | some _ =>
              simp only [ProbComp.eval_pure, PMF.pure_bind]
              exact hcont _ _ _ _ (eqMod_setRecord sid h _ _ _ hp1) hsec hc0 hc1
            | none =>
              simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
              exact congrArg (PMF.bind _) (funext fun _ =>
                hcont _ _ _ _ (eqMod_setRecord sid h _ _ _ hp1) hsec hc0 hc1)

private theorem runWith_dummy0_eqMod {α : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (sid : PAKESessionId)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) α)
    (k_cont : α → PAKEState Key → Option (List Bool) →
      PMF (Option (List Bool) × Option (List Bool)))
    (hk_cont : ∀ a fg s₁ s₂, EqModPwKey1 sid s₁ s₂ →
      ((hydrate1 sampleKey κ sid s₁).bind fun t => k_cont a t fg) =
      ((hydrate1 sampleKey κ sid s₂).bind fun t => k_cont a t fg))
    {s₁ s₂ : PAKEState Key} (h : EqModPwKey1 sid s₁ s₂)
    (hsec : s₁.secParam = κ) (hc0 : s₁.corrupt0 = true) (hc1 : s₁.corrupt1 = false)
    (fg : Option (List Bool)) :
    ((hydrate1 sampleKey κ sid s₁).bind fun t =>
      (ProbOracleComp.runWith (dummy0Step sampleKey sid) prog (t, fg)).bind fun (a, y) =>
        k_cont a y.1 y.2) =
    ((hydrate1 sampleKey κ sid s₂).bind fun t =>
      (ProbOracleComp.runWith (dummy0Step sampleKey sid) prog (t, fg)).bind fun (a, y) =>
        k_cont a y.1 y.2) := by
  induction prog using ProbOracleComp.induction generalizing s₁ s₂ fg with
  | pure a => simpa only [ProbOracleComp.runWith_pure, PMF.pure_bind] using hk_cont a fg s₁ s₂ h
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind]
    have hsw : ∀ s, ((hydrate1 sampleKey κ sid s).bind fun t =>
        ((ProbComp.unifFin n).eval.bind fun r =>
          ProbOracleComp.runWith (dummy0Step sampleKey sid) (cont r) (t, fg)).bind fun (a, y) =>
            k_cont a y.1 y.2) =
      (ProbComp.unifFin n).eval.bind fun r => (hydrate1 sampleKey κ sid s).bind fun t =>
        (ProbOracleComp.runWith (dummy0Step sampleKey sid) (cont r) (t, fg)).bind fun (a, y) =>
          k_cont a y.1 y.2 := fun _ => by simp_rw [PMF.bind_bind]; exact PMF.bind_comm _ _ _
    rw [hsw s₁, hsw s₂]
    exact congrArg (PMF.bind _) (funext fun r => ih r h hsec hc0 hc1 fg)
  | query_bind q _ ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind]
    by_cases hnk0 : ∃ c, q = .inr (.newKey sid 0 c)
    · rcases hnk0 with ⟨c, rfl⟩
      exact dummy0Step_newKey0_eqMod sampleKey κ sid c h hsec hc1 fg
        (fun r a fg' => (ProbOracleComp.runWith (dummy0Step sampleKey sid) _ (a, fg')).bind
          fun (a', y') => k_cont a' y'.1 y'.2)
        (fun r a b hab ha hb hc => ih r hab ha hb hc fg) hc0
    by_cases hnk1 : ∃ c, q = .inr (.newKey sid 1 c)
    · rcases hnk1 with ⟨c, rfl⟩
      exact dummy0Step_newKey1_eqMod sampleKey κ sid c h hsec hc0 hc1 fg
        (fun r a fg' => (ProbOracleComp.runWith (dummy0Step sampleKey sid) _ (a, fg')).bind
          fun (a', y') => k_cont a' y'.1 y'.2)
        (fun r a b hab ha hb hc => ih r hab ha hb hc fg)
    · exact dummy0Step_other_eqMod sampleKey κ sid q (fun c hc => hnk0 ⟨c, hc⟩)
        (fun c hc => hnk1 ⟨c, hc⟩) h hsec hc0 hc1 fg
        (fun r a fg' => (ProbOracleComp.runWith (dummy0Step sampleKey sid) _ (a, fg')).bind
          fun (a', y') => k_cont a' y'.1 y'.2)
        (fun r fg' a b hab ha hb hc => ih r hab ha hb hc fg')

private theorem fpakeNet0_step_preserves (sampleKey : ℕ → ProbComp Key) (sid : PAKESessionId)
    (pw : List Bool) (q : RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (s : PAKEState Key)
    (hpw : ∀ r, s.getRecord 1 sid = some r → r.password = pw)
    (htp : ∀ g, q ≠ .inr (.testPwd sid 1 g))
    {y : RoutedNetR (PAKEOutput Key) PAKEBackR × PAKEState Key}
    (hy : y ∈ (fpakeNetStep sampleKey {0} q s).support) :
    (∀ r, s.getRecord 1 sid = some r → r.status = .interrupted →
      ∃ r', y.2.getRecord 1 sid = some r' ∧ r'.status = .interrupted) ∧
    (∀ r, y.2.getRecord 1 sid = some r → r.password = pw) := by
  rcases q with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ ({0} : Finset (Fin 2))
    · simp only [fpakeNetStep, fpakeRouterStep, ite_eq_left hi, PMF.support_pure,
        Set.mem_singleton_iff] at hy; subst hy; dsimp only [fpakeOnInput]
      split_ifs
      · exact ⟨fun r hr hs => ⟨r, hr, hs⟩, hpw⟩
      · cases x with
        | poll _ => dsimp only; cases s.getRecord i _ <;> exact ⟨fun r hr hs => ⟨r, hr, hs⟩, hpw⟩
        | newSession sid' pw' =>
          dsimp only
          cases s.getRecord i sid' with
          | some _ => exact ⟨fun r hr hs => ⟨r, hr, hs⟩, hpw⟩
          | none =>
            have hi0 : i = 0 := Finset.mem_singleton.mp hi; subst hi0
            refine ⟨fun r hr hs => ⟨r, ?_, hs⟩, fun r hr => hpw r ?_⟩
            · simpa [PAKEState.getRecord_setRecord, show (1 : Fin 2) ≠ 0 by decide] using hr
            · simpa [PAKEState.getRecord_setRecord, show (1 : Fin 2) ≠ 0 by decide] using hr
    · simp only [fpakeNetStep, fpakeRouterStep, ite_eq_right hi, PMF.support_pure,
        Set.mem_singleton_iff] at hy; subst hy; exact ⟨fun r hr hs => ⟨r, hr, hs⟩, hpw⟩
  · simp only [fpakeNetStep, fpakeRouterStep, PMF.support_map, Set.mem_image] at hy
    rcases hy with ⟨w, hw, rfl⟩
    cases bq with
    | listSessions | readSession _ _ =>
      simp only [fpakeOnBackdoor, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hw; subst hw; exact ⟨fun r hr hs => ⟨r, hr, hs⟩, hpw⟩
    | testPwd sid' p g =>
      have hp1 : ¬ (p = 1 ∧ sid' = sid) := fun ⟨hp, hs⟩ => by subst hp hs; exact htp g rfl
      simp only [fpakeOnBackdoor, ProbComp.eval_pure] at hw
      cases h0 : s.getRecord p sid' with
      | none => simp only [h0, PMF.support_pure, Set.mem_singleton_iff] at hw; subst hw
                exact ⟨fun r hr hs => ⟨r, hr, hs⟩, hpw⟩
      | some rp =>
        simp only [h0] at hw; split_ifs at hw <;>
          simp only [PMF.support_pure, Set.mem_singleton_iff] at hw <;> subst hw
        · refine ⟨fun r hr hs => ⟨r, by simpa [PAKEState.getRecord_setRecord,
            show ¬ ((1 : Fin 2) = p ∧ sid = sid') from fun ⟨a, b⟩ => hp1 ⟨a.symm, b.symm⟩] using hr,
            hs⟩, fun r hr => hpw r (by simpa [PAKEState.getRecord_setRecord,
              show ¬ ((1 : Fin 2) = p ∧ sid = sid') from fun ⟨a, b⟩ => hp1 ⟨a.symm, b.symm⟩]
              using hr)⟩
        · refine ⟨fun r hr hs => ⟨r, by simpa [PAKEState.getRecord_setRecord,
            show ¬ ((1 : Fin 2) = p ∧ sid = sid') from fun ⟨a, b⟩ => hp1 ⟨a.symm, b.symm⟩] using hr,
            hs⟩, fun r hr => hpw r (by simpa [PAKEState.getRecord_setRecord,
              show ¬ ((1 : Fin 2) = p ∧ sid = sid') from fun ⟨a, b⟩ => hp1 ⟨a.symm, b.symm⟩]
              using hr)⟩
        · exact ⟨fun r hr hs => ⟨r, hr, hs⟩, hpw⟩
    | newKey sid' p c =>
      rcases mem_support_newKey sampleKey sid' p c s hw with hEq | ⟨rp, k, hrp, _, hEq⟩
      · rw [hEq]; exact ⟨fun r hr hs => ⟨r, hr, hs⟩, hpw⟩
      · rw [hEq]
        refine ⟨fun r hr hs => ?_, fun r hr => ?_⟩
        · by_cases he : (1 : Fin 2) = p ∧ sid = sid'
          · rcases he with ⟨hp, hsid⟩; subst hp hsid; cases hr.symm.trans hrp
            exact ⟨{ rp with key := some k }, by simp [PAKEState.getRecord_setRecord], hs⟩
          · exact ⟨r, by simpa [PAKEState.getRecord_setRecord, he] using hr, hs⟩
        · simp only [PAKEState.getRecord_setRecord] at hr; split_ifs at hr
          · cases hr; exact hpw rp (by simp_all)
          · exact hpw r hr

private theorem fpakeNet0_le_dummy0 {α : Type} (sampleKey : ℕ → ProbComp Key)
    (sid : PAKESessionId) (pw : List Bool)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) α)
    (s : PAKEState Key) (fg : Option (List Bool)) (hfg : fg ≠ some pw)
    (hinv : fg.isSome = true → ∃ r, s.getRecord 1 sid = some r ∧ r.status = .interrupted)
    (hpw : ∀ r, s.getRecord 1 sid = some r → r.password = pw)
    (fR : α × PAKEState Key → PMF Bool) (fD : α × PAKEState Key × Option (List Bool) → PMF Bool)
    (hbase : ∀ a s' fg', fg' ≠ some pw →
      (fg'.isSome = true → ∃ r, s'.getRecord 1 sid = some r ∧ r.status = .interrupted) →
      (∀ r, s'.getRecord 1 sid = some r → r.password = pw) →
      fR (a, s') true ≤ fD (a, s', fg') true)
    (hbad : ∀ a s', fD (a, s', some pw) true = 1) :
    ((ProbOracleComp.runWith (fpakeNetStep sampleKey {0}) prog s).bind fR) true ≤
    ((ProbOracleComp.runWith (dummy0Step sampleKey sid) prog (s, fg)).bind fD) true := by
  have hbad_run : ∀ (p2 : ProbOracleComp _ α) (s2 : PAKEState Key),
      ((ProbOracleComp.runWith (dummy0Step sampleKey sid) p2 (s2, some pw)).bind fD) true = 1 :=
    fun p2 s2 => le_antisymm (PMF.coe_le_one _ _) (by
      rw [PMF.bind_apply, ← PMF.tsum_coe
        (ProbOracleComp.runWith (dummy0Step sampleKey sid) p2 (s2, some pw))]
      refine tsum_le_tsum fun x => ?_
      by_cases hx : x ∈ (ProbOracleComp.runWith (dummy0Step sampleKey sid) p2 (s2, some pw)).support
      · have hg := dummy0_fg_mono sampleKey sid p2 s2 pw x hx
        rcases x with ⟨a, s', fg'⟩; dsimp only at hg; subst hg; simp [hbad a s']
      · rw [PMF.mem_support_iff, not_not] at hx; simp [hx])
  induction prog using ProbOracleComp.induction generalizing s fg with
  | pure a => simpa [ProbOracleComp.runWith_pure] using hbase a s fg hfg hinv hpw
  | sample_bind _ _ ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.bind_bind, PMF.bind_apply]
    exact tsum_le_tsum fun r => mul_le_mul_right (ih r s fg hfg hinv hpw) _
  | query_bind q _ ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind]
    by_cases htp : ∃ g, q = .inr (.testPwd sid 1 g)
    · rcases htp with ⟨g, rfl⟩
      cases hr1 : s.getRecord 1 sid with
      | none =>
        simpa [dummy0Step, fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, hr1] using
          ih (.inr (.testResult false)) s fg hfg hinv hpw
      | some r1 =>
        have hpw1 : r1.password = pw := hpw r1 hr1
        by_cases htr : r1.status = .fresh ∧ r1.key = none
        · rcases htr with ⟨hs1, hk1⟩
          cases fg with
          | some g0 =>
            rcases hinv rfl with ⟨r', hr', hs'⟩
            cases hr'.symm.trans hr1; exact absurd (hs1.symm.trans hs') PAKEStatus.noConfusion
          | none =>
            by_cases hg : g = pw
            · subst hg
              simp only [dummy0Step, ↓reduceIte, hr1, hs1, hk1, beq_self_eq_true,
                Option.isNone_none, Bool.and_self, PMF.pure_bind]
              have hor : (none <|> some g : Option (List Bool)) = some g := rfl
              rw [hor, hbad_run]; exact PMF.coe_le_one _ _
            · simp only [fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, dummy0Step, ↓reduceIte,
                hr1, hs1, hk1, hpw1, beq_self_eq_true, Option.isNone_none, Bool.and_self,
                beq_false_of_ne hg, ProbComp.eval_pure, PMF.map, PMF.pure_bind,
                Function.comp_def, Bool.false_eq_true]
              have hor : (none <|> some g : Option (List Bool)) = some g := rfl
              rw [hor]
              exact ih (.inr (.testResult false))
                (s.setRecord 1 sid { password := pw, status := .interrupted }) (some g)
                (fun he => hg (Option.some.inj he))
                (fun _ => ⟨{ password := pw, status := .interrupted },
                  by simp [PAKEState.getRecord_setRecord], rfl⟩)
                (fun r hr => by
                  simp only [PAKEState.getRecord_setRecord, and_self, ↓reduceIte,
                    Option.some.injEq] at hr
                  exact hr ▸ rfl)
        · have hf : (r1.status == .fresh && r1.key.isNone) = false := by
            cases h1 : r1.status <;> cases h2 : r1.key <;>
              first | rfl | exact absurd ⟨h1, h2⟩ htr
          simpa [fpakeNetStep, fpakeRouterStep, fpakeOnBackdoor, dummy0Step, hr1, hf] using
            ih (.inr (.testResult false)) s fg hfg hinv hpw
    · rw [dummy0Step_eq_map_of_ne sampleKey sid q (fun g h => htp ⟨g, h⟩),
        PMF.bind_map, PMF.bind_apply, PMF.bind_apply]
      refine tsum_le_tsum fun y => ?_
      by_cases hy : y ∈ (fpakeNetStep sampleKey {0} q s).support
      · have hpres := fpakeNet0_step_preserves sampleKey sid pw q s hpw
          (fun g h => htp ⟨g, h⟩) hy
        exact mul_le_mul_right (ih y.1 y.2 fg hfg
          (fun hs => let ⟨r, hr, hi⟩ := hinv hs; hpres.1 r hr hi) hpres.2) _
      · rw [PMF.mem_support_iff, not_not] at hy; simp [hy]

private def toNetProg {α : Type} :
    (p : ProbOracleComp (protocolSpec 2 PAKEInput (PAKEOutput Key)
      (RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (RoutedNetR (PAKEOutput Key) PAKEBackR)) α) →
    ProbOracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True)) p →
    ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) α
  | .pure a, _ => pure a
  | .liftBind (.inl n) cont, hp =>
    ProbOracleComp.sample (ProbComp.unifFin n) >>= fun r =>
      toNetProg (cont r) ((OracleComp.QueriesSatisfy.liftBind_iff.mp hp).2 r)
  | .liftBind (.inr (.inl _)) _, hp =>
    (OracleComp.QueriesSatisfy.liftBind_iff.mp hp).1.elim
  | .liftBind (.inr (.inr q)) cont, hp =>
    ProbOracleComp.query q >>= fun r =>
      toNetProg (cont r) ((OracleComp.QueriesSatisfy.liftBind_iff.mp hp).2 r)

private theorem liftNet_toNetProg {α : Type}
    (p : ProbOracleComp (protocolSpec 2 PAKEInput (PAKEOutput Key)
      (RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (RoutedNetR (PAKEOutput Key) PAKEBackR)) α)
    (hp : ProbOracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True)) p) :
    liftNet (toNetProg p hp) = p := by
  induction p using ProbOracleComp.induction with
  | pure _ => rfl
  | sample_bind n cont ih =>
    have hp' : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True)
        (Sum.elim (fun _ => False) (fun _ => True)))
        (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) := by
      exact hp
    rw [ProbOracleComp.sample_unifFin] at hp'
    have hc : ∀ r, ProbOracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True))
        (cont r) := fun r => by
      have h := (OracleComp.QueriesSatisfy.liftBind_iff.mp hp').2 r
      exact (LawfulMonad.pure_bind r cont) ▸ h
    change liftNet (ProbOracleComp.sample (ProbComp.unifFin n) >>= fun r =>
      toNetProg (cont r) (hc r)) = _
    rw [liftNet_sample_bind]
    exact congrArg _ (funext fun r => ih r (hc r))
  | query_bind q cont ih =>
    rcases q with _ | rq
    · exact (OracleComp.QueriesSatisfy.liftBind_iff.mp hp).1.elim
    · have hc : ∀ r, ProbOracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True))
          (cont r) := fun r => (OracleComp.QueriesSatisfy.liftBind_iff.mp hp).2 r
      change liftNet (ProbOracleComp.query rq >>= fun r => toNetProg (cont r) (hc r)) = _
      simp only [liftNet, Machine.liftRightProgram, OracleComp.interpret_bind]
      exact congrArg _ (funext fun r => ih r (hc r))

private theorem queriesSatisfy_liftRightProgram {α : Type}
    (p : ProbOracleComp (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR)) α) :
    ProbOracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True))
      (Machine.liftRightProgram (partySpec 2 PAKEInput (PAKEOutput Key)) p) := by
  induction p using ProbOracleComp.induction with
  | pure _ => exact OracleComp.QueriesSatisfy.pure _
  | sample_bind _ _ ih =>
    rw [show Machine.liftRightProgram (partySpec 2 PAKEInput (PAKEOutput Key))
        (ProbOracleComp.sample _ >>= _) = ProbOracleComp.sample _ >>= fun r =>
          Machine.liftRightProgram (partySpec 2 PAKEInput (PAKEOutput Key)) _ from
      liftNet_sample_bind _ _]
    exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _) ih
  | query_bind _ _ ih =>
    simp only [Machine.liftRightProgram, OracleComp.interpret_bind]
    exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query trivial) ih

private theorem queriesSatisfy_liftAdversary_runFrom {AdvQ AdvR α : Type}
    (M : Machine (netSpec (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
        (RoutedNetR (PAKEOutput Key) PAKEBackR)) (netSpec AdvQ AdvR))
    (prog : ProbOracleComp (execSpec 2 PAKEInput (PAKEOutput Key) AdvQ AdvR) α)
    (sM : M.State)
    (hno : ProbOracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True)) prog) :
    ProbOracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True))
      ((liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) M).runFrom prog sM) := by
  induction prog using ProbOracleComp.induction generalizing sM with
  | pure _ => exact OracleComp.QueriesSatisfy.pure _
  | sample_bind n cont ih =>
    have hno' : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True)
        (Sum.elim (fun _ => False) (fun _ => True)))
        (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) := by
      exact hno
    rw [ProbOracleComp.sample_unifFin] at hno'
    have hc : ∀ r, ProbOracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True))
        (cont r) := fun r => by
      have h := (OracleComp.QueriesSatisfy.liftBind_iff.mp hno').2 r
      exact (LawfulMonad.pure_bind r cont) ▸ h
    let sM' : (liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) M).State := sM
    rw [Machine.runFrom_bind (liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) M)
        (ProbOracleComp.sample (ProbComp.unifFin n)) cont sM', Machine.runFrom_sample,
      map_eq_bind_pure_comp]
    exact OracleComp.QueriesSatisfy.bind
      (OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _)
        fun _ => OracleComp.QueriesSatisfy.pure _)
      fun r => ih r.1 r.2 (hc r.1)
  | query_bind q cont ih =>
    obtain ⟨hq, hc⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hno
    rcases q with p | a
    · exact hq.elim
    · refine OracleComp.QueriesSatisfy.bind ?_ fun x => ih x.1 x.2 (hc x.1)
      have hl := liftAdversary_handle_inr (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) M a sM
      change ProbOracleComp.QueriesSatisfy _
        (((liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) M).handle
          (.inr a)).run sM)
      rw [hl]
      exact queriesSatisfy_liftRightProgram _

private theorem tsum_two_guesses_le {samplePwd : PMF (List Bool)}
    {ν : PMF (Option (List Bool) × Option (List Bool))} {εPwd : ℝ≥0∞}
    (hPwd : ∀ pw, samplePwd pw ≤ εPwd) :
    (∑' pw, samplePwd pw * (ν.map fun (g?, fg?) => decide (g? = some pw || fg? = some pw)) true) ≤
      2 * εPwd := by
  have hpt : ∀ a? : Option (List Bool),
      (∑' pw, samplePwd pw * if a? = some pw then (1 : ℝ≥0∞) else 0) ≤ εPwd := fun
    | none => by simp
    | some w => by rw [tsum_eq_single w (fun x hx => by simp [Ne.symm hx])]; simp [hPwd w]
  calc (∑' pw, samplePwd pw * (ν.map fun (g?, fg?) => decide (g? = some pw || fg? = some pw)) true)
      ≤ ∑' pw, samplePwd pw * ∑' p, ν p *
          ((if p.1 = some pw then (1 : ℝ≥0∞) else 0) +
            (if p.2 = some pw then (1 : ℝ≥0∞) else 0)) :=
        tsum_le_tsum fun pw => mul_le_mul_right (by
          rw [PMF.map_apply]; exact tsum_le_tsum fun ⟨g?, fg?⟩ => by
            by_cases h1 : g? = some pw <;> by_cases h2 : fg? = some pw
            · simp only [h1, h2, ↓reduceIte, decide_true, Bool.true_or, one_add_one_eq_two]
              exact (mul_one _).symm.le.trans (mul_le_mul_right (one_le_two : (1 : ℝ≥0∞) ≤ 2) _)
            · simp only [h1, h2, ↓reduceIte, decide_true, Bool.true_or, add_zero, mul_one, le_rfl]
            · simp only [h1, h2, ↓reduceIte, decide_true, Bool.or_true, zero_add, mul_one, le_rfl]
            · simp only [h1, h2, decide_false, Bool.false_or,
                decide_eq_false (by decide : ¬ false = true), ↓reduceIte, add_zero, mul_zero]
              simp) _
    _ = ∑' p, ν p * ((∑' pw, samplePwd pw * if p.1 = some pw then (1 : ℝ≥0∞) else 0) +
          (∑' pw, samplePwd pw * if p.2 = some pw then (1 : ℝ≥0∞) else 0)) := by
        simp_rw [← ENNReal.tsum_mul_left]; rw [tsum_comm]
        refine tsum_congr fun p => ?_
        simp_rw [mul_add, ← mul_assoc, mul_comm (samplePwd _) (ν p), mul_assoc]
        rw [tsum_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    _ ≤ ∑' p, ν p * (εPwd + εPwd) :=
        tsum_le_tsum fun p => mul_le_mul_right (add_le_add (hpt p.1) (hpt p.2)) _
    _ = 2 * εPwd := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, two_mul]

private theorem closeEval_fpake_newSession_corrupt0 {AdvQ AdvR : Type}
    (sampleKey : ℕ → ProbComp Key) (sid : PAKESessionId)
    (S₀ : Adversary 2 AdvQ AdvR (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR))
    (κ : ℕ) (pw : List Bool)
    (sA : (liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) (S₀ κ {0})).State) :
    Machine.closeEval
      (((execMachine (fpake sampleKey).toProtocol S₀ κ {0}).handle
        (Sum.inl (1, PAKEInput.newSession sid pw))).run
        (sA, ({ secParam := κ, corrupt0 := true, corrupt1 := false } : PAKEState Key))) =
      PMF.pure ((none : execSpec 2 PAKEInput (PAKEOutput Key) AdvQ AdvR
          (Sum.inl (1, PAKEInput.newSession sid pw))),
        (sA, ({ secParam := κ, corrupt0 := true, corrupt1 := false,
                sessions := [({ party := 1, sid := sid },
                  { password := pw, status := .fresh, key := none })] } : PAKEState Key))) := by
  let M := liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) (S₀ κ {0})
  let P := corruptRouter {0} ((fpake sampleKey).toProtocol κ {0})
  let sF0 : P.State := { secParam := κ, corrupt0 := true, corrupt1 := false }
  let sF1 : P.State :=
    { secParam := κ, corrupt0 := true, corrupt1 := false,
      sessions := [({ party := 1, sid := sid },
        { password := pw, status := .fresh, key := none })] }
  let q0 : Sum (Fin 2 × PAKEInput) AdvQ := Sum.inl (1, PAKEInput.newSession sid pw)
  let r0 : execSpec 2 PAKEInput (PAKEOutput Key) AdvQ AdvR q0 := none
  have h1 := Machine.closeEval_comp_handle M P q0 sA sF0
  have h2 : Machine.closeEval (P.runFrom ((M.handle q0).run sA) sF0) =
      PMF.pure ((r0, sA), sF1) := by
    have hM : (M.handle q0).run sA =
        (ProbOracleComp.query (Sum.inl (1, PAKEInput.newSession sid pw)) :
          ProbOracleComp (protocolSpec 2 PAKEInput (PAKEOutput Key)
            (RoutedNetQ 2 PAKEInput (PAKEBackQ Key)) (RoutedNetR (PAKEOutput Key) PAKEBackR)) _)
          >>= fun r => pure (r, sA) :=
      liftAdversary_handle_inl (S₀ κ {0}) (1, PAKEInput.newSession sid pw) sA
    have hP : (P.handle (Sum.inl (1, PAKEInput.newSession sid pw))).run sF0 =
        ProbOracleComp.sample (pure (r0, sF1)) := by
      simp [P, corruptRouter_handle_inl_of_notMem _ _
        (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2))),
        IdealFunctionality.toProtocol, fpake, fpakeOnInput, PAKEState.isCorrupt,
        PAKEState.getRecord, PAKEState.setRecord, StateT.run, upsertAssoc, sF0, sF1, r0]
      rfl
    rw [hM, Machine.runFrom_bind P, Machine.runFrom_query P, hP, Machine.closeEval_bind]
    simp [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_bind]
  exact h1.trans (by
    rw [h2]
    change PMF.bind (PMF.pure ((r0, sA), sF1)) (PMF.pure ∘ Equiv.prodAssoc _ _ _) = _
    rw [PMF.pure_bind]; rfl)

/-- **Sharp `2 * epsPwd` single-online-guess secrecy of `fpake` at `C = {0}`:** for any
`sampleKey`, any `samplePwd` with max point mass `<= epsPwd`, any (even unbounded) simulator `S0`,
and any continuation `prog` making no honest party-`1` queries after `newSession sid pw`, guessing
`pw` succeeds with probability at most `2 * epsPwd`. -/
theorem fpake_single_guess_secrecy_corrupt0 {AdvQ AdvR : Type}
    (sampleKey : ℕ → ProbComp Key) (samplePwd : ℕ → ProbComp (List Bool))
    (sid : PAKESessionId)
    (S₀ : Adversary 2 AdvQ AdvR (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Key) PAKEBackR))
    (prog : ℕ → List Bool →
      ProbOracleComp (execSpec 2 PAKEInput (PAKEOutput Key) AdvQ AdvR) (Option (List Bool)))
    (κ : ℕ) (z : List Bool)
    (hno : ProbOracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True)) (prog κ z))
    {εPwd : ℝ≥0} (hPwd : ∀ pw, (samplePwd κ).eval pw ≤ εPwd) :
    Game.succProbability (exec (fpake sampleKey).toProtocol S₀ {0}
      (pakeGuessEnv samplePwd sid prog) κ z).eval ≤ 2 * εPwd := by
  refine ENNReal.coe_le_coe.mp ?_
  simp only [ENNReal.coe_mul, ENNReal.coe_ofNat, Game.coe_succProbability_ennreal]
  let M := S₀ κ {0}
  let s0 (pw : List Bool) : PAKEState Key :=
    { secParam := κ, corrupt0 := true, corrupt1 := false,
      sessions := [({ party := 1, sid := sid },
        { password := pw, status := .fresh, key := none })] }
  have hexec : (exec (fpake sampleKey).toProtocol S₀ {0}
        (pakeGuessEnv samplePwd sid prog) κ z).eval =
      (M.init).eval.bind fun sM => (samplePwd κ).eval.bind fun pw =>
        (ProbOracleComp.runWith (fpakeNetStep sampleKey {0})
          (toNetProg ((liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) M).runFrom
            (prog κ z) sM)
            (queriesSatisfy_liftAdversary_runFrom M (prog κ z) sM hno)) (s0 pw)).map
          fun x => decide (x.1.1 = some pw) := by
    have h1 := execMachine_fpake_runFrom_map (α := Option (List Bool)) (β := Bool)
      sampleKey S₀ κ {0}
    dsimp only [exec]
    rw [Machine.eval_run_eq_bind_closeEval]
    let sF0 : (corruptRouter {0} ((fpake sampleKey).toProtocol κ {0})).State :=
      { secParam := κ, corrupt0 := true, corrupt1 := false }
    have hinit : ((execMachine (fpake sampleKey).toProtocol S₀ κ {0}).init).eval =
        M.init.eval.bind fun sM => PMF.pure (sM, sF0) := by
      change (do
        let sP ← (pure sF0 : ProbComp _)
        let sA ← M.init
        pure (sA, sP)).eval = M.init.eval.bind fun sM => PMF.pure (sM, sF0)
      rw [pure_bind, ProbComp.eval_bind]
      simp only [ProbComp.eval_pure]
    rw [hinit]
    refine (PMF.bind_bind M.init.eval (fun sM => PMF.pure (sM, sF0)) _).trans ?_
    refine congrArg (PMF.bind _) (funext fun sM => ?_)
    let E := execMachine (fpake sampleKey).toProtocol S₀ κ {0}
    let sA : (liftAdversary (n := 2) (In := PAKEInput) (Out := PAKEOutput Key) M).State := sM
    let s0E : E.State := (sA, sF0)
    change (PMF.pure s0E).bind (fun s => PMF.map Prod.fst
        (Machine.closeEval (E.runFrom (pakeGuessEnv samplePwd sid prog κ z) s))) = _
    rw [PMF.pure_bind, pakeGuessEnv, Machine.runFrom_bind E, Machine.runFrom_sample E,
      Machine.closeEval_bind, Machine.closeEval_map, Machine.closeEval_sample,
      PMF.map_bind, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun pw => ?_)
    let s1E : E.State := (sA, s0 pw)
    have hnew : Machine.closeEval ((E.handle (.inl (1, .newSession sid pw))).run s0E) =
        PMF.pure (none, s1E) :=
      closeEval_fpake_newSession_corrupt0 sampleKey sid S₀ κ pw sA
    dsimp only [Function.comp_def]
    refine (congrArg (PMF.map Prod.fst) (Machine.closeEval_runFrom_query_pure E
      (.inl (1, .newSession sid pw)) s0E none s1E
      (fun _ => prog κ z >>= fun a => pure (decide (a = some pw))) hnew)).trans ?_
    have hmap : (prog κ z >>= fun a => pure (decide (a = some pw))) =
        (fun a => decide (a = some pw)) <$> prog κ z :=
      bind_pure_comp (fun a => decide (a = some pw)) (prog κ z)
    rw [hmap, Machine.runFrom_map, Machine.closeEval_map, PMF.map_comp]
    have hstep := h1 (prog κ z) sA (s0 pw) (fun x => decide (x.1 = some pw))
    have hnl := liftNet_toNetProg ((liftAdversary M).runFrom (prog κ z) sA)
      (queriesSatisfy_liftAdversary_runFrom M (prog κ z) sM hno)
    have hrw := congrArg (fun p =>
      PMF.map (fun x => decide (x.1.1 = some pw))
        (ProbOracleComp.runWith (fpakeRouterStep sampleKey {0}) p (s0 pw))) hnl.symm
    exact hstep.trans (hrw.trans (by rw [runWith_fpake_inr]))
  rw [hexec, PMF.bind_apply]
  refine (tsum_le_tsum fun sM => mul_le_mul_right ?_ _).trans
    (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  let np := toNetProg ((liftAdversary M).runFrom (prog κ z) sM)
    (queriesSatisfy_liftAdversary_runFrom M (prog κ z) sM hno)
  let ν : PMF (Option (List Bool) × Option (List Bool)) :=
    (ProbOracleComp.runWith (dummy0Step sampleKey sid) np (s0 [], none)).map
      fun x => (x.1.1, x.2.2)
  have hle_pw : ∀ pw, ((ProbOracleComp.runWith (fpakeNetStep sampleKey {0}) np (s0 pw)).map
        fun x => decide (x.1.1 = some pw)) true ≤
      (ν.map fun (g?, fg?) => decide (g? = some pw || fg? = some pw)) true := fun pw => by
    have h1 := fpakeNet0_le_dummy0 sampleKey sid pw np (s0 pw) none (by simp) (by simp)
      (fun r hr => by
        simp only [s0, PAKEState.getRecord, List.lookup, beq_self_eq_true, Option.some.injEq] at hr
        exact hr ▸ rfl)
      (fun x => PMF.pure (decide (x.1.1 = some pw)))
      (fun x => PMF.pure (decide (x.1.1 = some pw || x.2.2 = some pw)))
      (fun a _ _ _ _ _ => by by_cases hp : a.1 = some pw <;> simp [hp])
      (fun _ _ => by simp)
    have hm := runWith_dummy0_eqMod sampleKey κ sid np
      (fun a _ fg' => PMF.pure (a.1, fg'))
      (fun _ _ _ _ _ => by simp [PMF.bind_const])
      (s₁ := s0 pw) (s₂ := s0 [])
      ⟨rfl, rfl, rfl, by simp [s0, PAKEState.sessionViews, PAKEPartyRecord.toView],
        fun p' s' hne => by
          have hk : ({ party := p', sid := s' } : PAKESessionKey) ≠ { party := 1, sid := sid } :=
            fun he => hne ⟨congrArg PAKESessionKey.party he, congrArg PAKESessionKey.sid he⟩
          simp only [s0, PAKEState.getRecord, List.lookup]
          rw [beq_false_of_ne hk],
        by simp [s0, PAKEState.getRecord]⟩
      rfl rfl rfl none
    simp only [hydrate1, s0, PAKEState.getRecord, List.lookup, beq_self_eq_true,
      Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind] at hm
    have heq_ν : (ProbOracleComp.runWith (dummy0Step sampleKey sid) np (s0 pw, none)).bind
        (fun x => PMF.pure (decide (x.1.1 = some pw || x.2.2 = some pw))) =
        ν.map fun (g?, fg?) => decide (g? = some pw || fg? = some pw) := by
      dsimp only [ν, s0, PMF.map, Function.comp_def]
      rw [← hm, PMF.bind_bind]
      simp [PMF.pure_bind]
    rw [heq_ν] at h1
    exact h1
  rw [PMF.bind_apply]
  exact (tsum_le_tsum fun pw => mul_le_mul_right (hle_pw pw) _).trans (tsum_two_guesses_le hPwd)

end SingleGuessCorrupt0

end Cslib.Crypto.Protocols.UC.PAKE
