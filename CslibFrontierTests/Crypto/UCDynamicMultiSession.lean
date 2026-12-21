/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann, Jonathan Katz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann, Jonathan Katz
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSession
import CslibFrontier.Crypto.Protocols.UC.HetMultiSessionConcrete
import CslibFrontier.Tactic.Negligible

/-!
# UC dynamic and heterogeneous multi-session tests
-/

set_option linter.privateModule false

/-!
## Tests for Dynamic-SID Multi-Session UC Composition

Concrete witnesses over an infinite session identifier type `SID = ℕ` exercising
`Cslib.Crypto.Protocols.SSP.ParFinLazy` and `Cslib.Crypto.Protocols.UC.DynamicMultiSession`:
* **Lazy first-touch isolation, membership & budget bound**: querying arbitrarily large `sid : ℕ`
  (`42`, `999`) leaves untouched sessions `none`; `SSP.mem_touchedSessions` witnesses positive
  membership (`42`, `999`) and non-membership (`7`) on a supported transcript;
  `SSP.touchedSessions_transcript_card_le`, `SSP.mem_support_parFinLazy_init_touched_card_le`, and
  `SSP.isQueryBounded_link_allocMachine` bound touched/initialized sessions and reindexed query
  counts; and `SSP.eval_run_parFinLazy_eq_parFin_alloc` matches eager `SSP.parFin`.
* **Dynamic-SID UC composition**: `dynChooseOuter : DynHybridProtocol ℕ 2 (ℕ × Bool) Bool ...`
  adaptively picks session identifiers `2 * baseSid` and `2 * baseSid + 1 + c.val` at runtime
  (unreachable by any fixed `Fin m` family over `ℕ`), satisfying `advantage_composeDyn_le_sum`
  with external `dynSessionHopEnv_polyBounded` certificates, `EmulatesDummyWithin.composeDyn`,
  `EmulatesWithin.composeDyn`, `Emulates.composeDyn`, and `Realizes.composeDyn`, paired with a
  non-vacuity separation witness at `κ = 0`, `baseSid = 500`, `C = ∅` and `C = {0}`.
-/
namespace CslibFrontierTests.Crypto.UCDynamicMultiSession

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open OracleComp (IsCostBounded)
open scoped NNReal

/-! ### Self-contained relay protocol and dynamic-SID outer hybrid -/

private structure LatchState : Type where
  last : Option Bool := none
  deriving DecidableEq

private def latchStep (b : Bool) (s : LatchState) : Option Bool × LatchState :=
  if b then (some true, { last := some true }) else (s.last, s)

private def idealLatch : IdealFunctionality 2 Bool Bool Unit Unit where
  State := LatchState
  init := fun _ _ => pure { last := none }
  onInput := fun _ b s => pure (latchStep b s)
  onBackdoor := fun () s => pure ((), s)

private def faultyLatch : Protocol 2 Bool Bool Unit Unit := fun κ _ =>
  { State := LatchState
    init := pure { last := none }
    handle
      | .inl (_, b) => fun s =>
          ProbOracleComp.sample (ProbComp.unifFin (2 ^ (κ + 1) - 1)) >>= fun r =>
            pure (latchStep (if r.val = 0 then !b else b) s)
      | .inr () => fun s => pure ((), s) }

/-- Outer hybrid protocol indexed by `SID = ℕ`: on input `(p, (baseSid, b))`, samples a private
coin `c` and adaptively queries dynamic sessions `2 * baseSid` and `2 * baseSid + 1 + c.val`. -/
private def dynChooseOuter : DynHybridProtocol ℕ 2 (ℕ × Bool) Bool Unit Unit Bool Bool :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl (p, (baseSid, b)) => fun s => do
            let c ← ProbOracleComp.sample (ProbComp.unifFin 1)
            let x₀ ← ProbOracleComp.query
              (⟨2 * baseSid, p, b⟩ : DynSessionCall ℕ 2 Bool)
            let x₁ ← ProbOracleComp.query
              (⟨2 * baseSid + 1 + c.val, p, b⟩ : DynSessionCall ℕ 2 Bool)
            pure (some (x₀.getD false && x₁.getD false), s)
        | .inr () => fun s => pure ((), s) }

private def zDyn (p : Fin 2) (baseSid : ℕ) : Environment 2 (ℕ × Bool) Bool
    (RoutedNetQ 2 (ℕ × Bool) (DynNetQ ℕ Unit (RoutedNetQ 2 Bool Unit)))
    (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit)) := fun _ _ =>
  ProbOracleComp.query (Sum.inl (p, (baseSid, true))) >>= fun res => pure (!(res.getD false))

private theorem idealLatch_polyBounded : idealLatch.toProtocol.PolyBounded 1 := fun _ _ =>
  ⟨(IsCostBounded.pure _ 0).mono (by simp),
    fun q _ => by cases q <;> exact (IsCostBounded.pure _ 0).mono (by simp)⟩

private theorem faultyLatch_polyBounded : faultyLatch.PolyBounded 1 := fun κ _ =>
  ⟨(IsCostBounded.pure _ 0).mono (by simp), fun q _ => by cases q with
    | inl _ =>
      exact ((Machine.isQueryBounded_sample (IsCostBounded.query (2 ^ (κ + 1) - 1))).bind
        fun _ => IsCostBounded.pure _ 0).mono (by simp)
    | inr _ => exact (IsCostBounded.pure _ 0).mono (by simp)⟩

private theorem dynChooseOuter_polyBounded : dynChooseOuter.PolyBounded 3 := fun _ _ =>
  ⟨(IsCostBounded.pure _ 0).mono (by simp), fun q _ => by cases q with
    | inl pb =>
      exact ((Machine.isQueryBounded_sample (IsCostBounded.query 1)).bind fun c =>
        (IsCostBounded.query (Sum.inr (⟨2 * pb.2.1, pb.1, pb.2.2⟩ : DynSessionCall ℕ 2 Bool))).bind
          fun _ =>
        (IsCostBounded.query
          (Sum.inr (⟨2 * pb.2.1 + 1 + c.val, pb.1, pb.2.2⟩ : DynSessionCall ℕ 2 Bool))).bind
          fun _ => IsCostBounded.pure _ 0).mono (by simp)
    | inr _ => exact (IsCostBounded.pure _ 0).mono (by simp)⟩

private theorem zDyn_polyBounded (p : Fin 2) (baseSid : ℕ) : (zDyn p baseSid).PolyBounded 1 :=
  fun _ _ =>
    ((IsCostBounded.query (Sum.inr (Sum.inl (p, (baseSid, true))))).bind fun _ =>
      IsCostBounded.pure _ 0).mono (by simp)

/-! ### Lazy first-touch isolation, touched-session cardinality, and reindexing witness -/

private def dynTouchProg :
    ProbOracleComp
      (SSP.dynSessionSpec ℕ (protocolSpec 2 Bool Bool (RoutedNetQ 2 Bool Unit)
        (RoutedNetR Bool Unit)))
      (Option Bool × Option Bool) := do
  let _ ← ProbOracleComp.query (42, Sum.inl ((0 : Fin 2), true))
  let r₁ ← ProbOracleComp.query (999, Sum.inl ((0 : Fin 2), false))
  let r₀ ← ProbOracleComp.query (42, Sum.inl ((0 : Fin 2), false))
  pure (r₁, r₀)

private theorem dynTouchProg_bounded : OracleComp.IsQueryBounded dynTouchProg 3 :=
  ((IsCostBounded.query (Sum.inr (42, Sum.inl ((0 : Fin 2), true)))).bind fun _ =>
    (IsCostBounded.query (Sum.inr (999, Sum.inl ((0 : Fin 2), false)))).bind fun _ =>
      (IsCostBounded.query (Sum.inr (42, Sum.inl ((0 : Fin 2), false)))).bind fun _ =>
        IsCostBounded.pure _ 0).mono (by simp)

/-- Lazy isolation over `SID = ℕ`: writing `true` in session `42` leaves session `999` at `none`. -/
example :
    ((dynSessionRouter (SID := ℕ) (∅ : Finset (Fin 2)) (idealLatch.toProtocol 0 ∅)).run
      dynTouchProg).eval = PMF.pure (none, some true) := by
  simp only [Machine.run, Machine.link, dynTouchProg, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.runFrom_pure]
  dsimp only [dynSessionRouter, SSP.parFinLazy, corruptRouter, idealLatch,
    IdealFunctionality.toProtocol, latchStep, StateT.run]
  simp only [Finset.notMem_empty, ↓reduceIte, Bool.false_eq_true, ProbOracleComp.sample_pure,
    pure_bind, Function.update_self,
    Function.update_of_ne (by decide : (42 : ℕ) ≠ 999),
    Function.update_of_ne (by decide : (999 : ℕ) ≠ 42),
    Machine.closeProgram_pure, ProbComp.eval_pure, map_pure]

/-- Any supported execution of `dynTouchProg` against `dynSessionRouter` initializes at most
`3` sessions in `ℕ`, preserves query bound `3` under `SSP.allocMachine`, and matches eager
`SSP.parFin (Fin 4)`. -/
theorem dynTouchProg_touched_and_bridge :
    (∀ res s', (res, s') ∈ (Machine.closeEval
      ((dynSessionRouter (SID := ℕ) ∅ (idealLatch.toProtocol 0 ∅)).runFrom
        dynTouchProg (fun _ => none))).support →
      ∃ S : Finset ℕ, S.card ≤ 3 ∧ ∀ sid, (s' sid).isSome → sid ∈ S) ∧
    OracleComp.IsQueryBounded ((SSP.allocMachine ℕ 3 _).link dynTouchProg) 3 ∧
    ((dynSessionRouter (SID := ℕ) ∅ (idealLatch.toProtocol 0 ∅)).run dynTouchProg).eval =
      ((SSP.parFin fun _ : Fin 4 => corruptRouter ∅ (idealLatch.toProtocol 0 ∅)).run
        ((SSP.allocMachine ℕ 3 _).link dynTouchProg)).eval :=
  ⟨fun _ _ hmem => SSP.mem_support_parFinLazy_init_touched_card_le _
      (dynTouchProg_bounded.of_le fun q => by cases q <;> simp) hmem,
   SSP.isQueryBounded_link_allocMachine 3 _ dynTouchProg_bounded,
   SSP.eval_run_parFinLazy_eq_parFin_alloc _ 3 dynTouchProg_bounded⟩

/-- Transcript-level bound witness: any supported transcript of `dynTouchProg` against an
arbitrary stateful oracle touches a `Finset ℕ` of cardinality at most `3`. -/
theorem dynTouchProg_transcript_card_le {State : Type}
    (oracle : (q : ℕ ⊕ (ℕ × ((Fin 2 × Bool) ⊕ RoutedNetQ 2 Bool Unit))) →
      StateT State PMF _)
    {s s' : State} {res : Option Bool × Option Bool}
    {t : OracleComp.Transcript (probOracleSpec (SSP.dynSessionSpec ℕ
      (protocolSpec 2 Bool Bool (RoutedNetQ 2 Bool Unit) (RoutedNetR Bool Unit))))}
    (hmem : (res, s', t) ∈
      ((OracleComp.interpret (OracleComp.withTranscript oracle)
        dynTouchProg).run (s, [])).support) :
    (SSP.touchedSessions t).card ≤ 3 :=
  SSP.touchedSessions_transcript_card_le
    (dynTouchProg_bounded.of_le fun q => by cases q <;> simp) oracle hmem

/-- Positive and negative membership witness for `SSP.touchedSessions` via
`SSP.mem_touchedSessions`: on a concrete supported transcript of `dynTouchProg`, sessions `42` and
`999` belong to `SSP.touchedSessions t`, session `7` does not, and
`(SSP.touchedSessions t).card ≤ 3`. -/
theorem dynTouchProg_touchedSessions_mem_witness :
    let oracle :
        (q : ℕ ⊕ (ℕ × ((Fin 2 × Bool) ⊕ RoutedNetQ 2 Bool Unit))) →
          StateT Unit PMF
            (probOracleSpec (SSP.dynSessionSpec ℕ
              (protocolSpec 2 Bool Bool (RoutedNetQ 2 Bool Unit) (RoutedNetR Bool Unit))) q)
      | .inl k, () => (ProbComp.unifFin k).eval.map (·, ())
      | .inr (_, .inl _), () => PMF.pure (none, ())
      | .inr (_, .inr (.inl _)), () => PMF.pure (.inl none, ())
      | .inr (_, .inr (.inr _)), () => PMF.pure (.inr (), ())
    ∃ res t,
      (res, (), t) ∈
        ((OracleComp.interpret (OracleComp.withTranscript oracle)
          dynTouchProg).run ((), [])).support ∧
      42 ∈ SSP.touchedSessions t ∧
      999 ∈ SSP.touchedSessions t ∧
      7 ∉ SSP.touchedSessions t ∧
      (SSP.touchedSessions t).card ≤ 3 := by
  intro oracle
  let t : OracleComp.Transcript (probOracleSpec (SSP.dynSessionSpec ℕ
      (protocolSpec 2 Bool Bool (RoutedNetQ 2 Bool Unit) (RoutedNetR Bool Unit)))) :=
    [⟨Sum.inr (42, Sum.inl ((0 : Fin 2), false)), none⟩,
     ⟨Sum.inr (999, Sum.inl ((0 : Fin 2), false)), none⟩,
     ⟨Sum.inr (42, Sum.inl ((0 : Fin 2), true)), none⟩]
  have hmem : ((none, none), (), t) ∈
      ((OracleComp.interpret (OracleComp.withTranscript oracle)
        dynTouchProg).run ((), [])).support := by
    simp only [dynTouchProg, ProbOracleComp.query, OracleComp.interpret_bind,
      OracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure]
    simp only [StateT.run, OracleComp.withTranscript, oracle, PMF.pure_map, t]
    erw [pure_bind, pure_bind, pure_bind, PMF.support_pure]
    rfl
  refine ⟨(none, none), t, hmem, ?_, ?_, ?_,
    SSP.touchedSessions_transcript_card_le
      (dynTouchProg_bounded.of_le fun q => by cases q <;> simp) oracle hmem⟩
  · rw [SSP.mem_touchedSessions]
    exact ⟨Sum.inl ((0 : Fin 2), false), none, by simp [t]⟩
  · rw [SSP.mem_touchedSessions]
    exact ⟨Sum.inl ((0 : Fin 2), false), none, by simp [t]⟩
  · rw [SSP.mem_touchedSessions]
    rintro ⟨q, r, hq⟩
    simp [t] at hq

-- `SSP.touchedSessions` reduces transparently across `module` boundaries (plain `import`):
example : SSP.touchedSessions (SID := ℕ) (E := fun _ : Unit => Unit) [] = ∅ := rfl

example :
    SSP.touchedSessions (SID := ℕ) (E := fun _ : Unit => Unit)
      [⟨Sum.inl 2, ⟨0, by decide⟩⟩, ⟨Sum.inr (42, ()), ()⟩] = {42} := by
  decide

/-- Coin-only `0`-external-query witness: `ProbOracleComp.sample (ProbComp.unifFin 2)` fails
`OracleComp.IsQueryBounded _ 0` (it flips a coin), yet satisfies both
`SSP.touchedSessions_transcript_card_le` and `SSP.mem_support_parFinLazy_init_touched_card_le`
at `b = 0`. -/
theorem coinOnlyProg_zero_touched_witness :
    let prog : ProbOracleComp (SSP.dynSessionSpec ℕ (fun _ : Unit => Unit)) (Fin 3) :=
      ProbOracleComp.sample (ProbComp.unifFin 2)
    let oracle :
        (q : ℕ ⊕ (ℕ × Unit)) →
          StateT Unit PMF (probOracleSpec (SSP.dynSessionSpec ℕ (fun _ : Unit => Unit)) q)
      | .inl k, () => (ProbComp.unifFin k).eval.map (·, ())
      | .inr _, () => PMF.pure ((), ())
    (¬ OracleComp.IsQueryBounded prog 0) ∧
    (∀ res t,
      (res, (), t) ∈
        ((OracleComp.interpret (OracleComp.withTranscript oracle) prog).run ((), [])).support →
      (SSP.touchedSessions t).card ≤ 0) ∧
    (∀ (M : ℕ → Machine OracleSpec.empty (fun _ : Unit => Unit)) res s',
      (res, s') ∈ (Machine.closeEval ((SSP.parFinLazy M).runFrom prog (fun _ => none))).support →
      ∃ S : Finset ℕ, S.card ≤ 0 ∧ ∀ sid, (s' sid).isSome → sid ∈ S) := by
  intro prog oracle
  have hcost : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) prog 0 := by
    change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
      (ProbOracleComp.sample (ProbComp.unifFin 2)) 0
    rw [ProbOracleComp.sample_unifFin]
    exact IsCostBounded.query (Sum.inl 2)
  refine ⟨?_, fun _ _ hmem => SSP.touchedSessions_transcript_card_le hcost oracle hmem,
    fun M _ _ hmem => SSP.mem_support_parFinLazy_init_touched_card_le M hcost hmem⟩
  intro hqb
  have hmem :
      ((⟨0, by decide⟩ : Fin 3), (), [⟨Sum.inl 2, (⟨0, by decide⟩ : Fin 3)⟩]) ∈
        ((OracleComp.interpret (OracleComp.withTranscript oracle) prog).run ((), [])).support := by
    change ((⟨0, by decide⟩ : Fin 3), (), [⟨Sum.inl 2, (⟨0, by decide⟩ : Fin 3)⟩]) ∈
      ((OracleComp.interpret (OracleComp.withTranscript oracle)
        (OracleComp.query (Sum.inl 2))).run ((), [])).support
    simp only [OracleComp.interpret_query, StateT.run, OracleComp.withTranscript, oracle,
      PMF.map_comp, Function.comp_def, PMF.mem_support_map_iff]
    exact ⟨⟨0, by decide⟩, by simp [ProbComp.eval_unifFin], rfl⟩
  have hlen := hqb.length_transcript_le oracle hmem
  simp at hlen

/-! ### Single-session realization and dynamic-SID UC composition witness -/

private abbrev faultyR (C : Finset (Fin 2)) (κ : ℕ) := corruptRouter C (faultyLatch κ C)
private abbrev idealR (C : Finset (Fin 2)) (κ : ℕ) := corruptRouter C (idealLatch.toProtocol κ C)

private theorem advantage_corruptRouter_faulty_ideal_le (C : Finset (Fin 2)) (κ q : ℕ)
    (prog : ProbOracleComp (protocolSpec 2 Bool Bool (RoutedNetQ 2 Bool Unit)
      (RoutedNetR Bool Unit)) Bool) (hq : OracleComp.IsQueryBounded prog q) (s : LatchState) :
    Game.advantage (Prod.fst <$> Machine.closeProgram ((faultyR C κ).runFrom prog s)).eval
        (Prod.fst <$> Machine.closeProgram ((idealR C κ).runFrom prog s)).eval ≤
      (q : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ (κ + 1)) := by
  induction hq generalizing s with
  | pure a _ =>
    simp only [faultyR, idealR, corruptRouter, faultyLatch, idealLatch,
      IdealFunctionality.toProtocol, Machine.runFrom_pure, Machine.closeProgram_pure,
      Game.advantage_self]
    exact zero_le
  | liftBind e cont n _ ih =>
    change Game.advantage (Prod.fst <$> Machine.closeProgram ((faultyR C κ).runFrom
      (OracleComp.query e >>= cont) s)).eval (Prod.fst <$> Machine.closeProgram
      ((idealR C κ).runFrom (OracleComp.query e >>= cont) s)).eval ≤ _
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      show (faultyR C κ).runFrom (OracleComp.query e >>= cont) s = (faultyR C κ).runFrom
        (OracleComp.query e) s >>= fun x => (faultyR C κ).runFrom (cont x.1) x.2 by
        dsimp only [faultyR, corruptRouter, faultyLatch]; rw [Machine.runFrom_bind],
      show (idealR C κ).runFrom (OracleComp.query e >>= cont) s = (idealR C κ).runFrom
        (OracleComp.query e) s >>= fun x => (idealR C κ).runFrom (cont x.1) x.2 by
        dsimp only [idealR, corruptRouter, idealLatch, IdealFunctionality.toProtocol]
        rw [Machine.runFrom_bind]]
    have hstep : ∀ {α : Type} (out : Option Bool → α) (pb : Fin 2 × Bool) (k : α × LatchState →
        ProbOracleComp _ Bool), (∀ x, Game.advantage (Prod.fst <$> Machine.closeProgram
          ((faultyR C κ).runFrom (k x) x.2)).eval (Prod.fst <$> Machine.closeProgram
          ((idealR C κ).runFrom (k x) x.2)).eval ≤ (n : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ (κ + 1))) →
        Game.advantage (Prod.fst <$> Machine.closeProgram (ProbOracleComp.sample (ProbComp.unifFin
          (2 ^ (κ + 1) - 1)) >>= fun r => let x := (out (latchStep (if r.val = 0 then !pb.2
            else pb.2) s).1, (latchStep (if r.val = 0 then !pb.2 else pb.2) s).2)
          (faultyR C κ).runFrom (k x) x.2)).eval (Prod.fst <$> Machine.closeProgram
          ((idealR C κ).runFrom (k (out (latchStep pb.2 s).1, (latchStep pb.2 s).2))
          (latchStep pb.2 s).2)).eval ≤
          (n : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ (κ + 1)) + (1 : ℝ≥0) / 2 ^ (κ + 1) := by
      intro α out pb k hk
      let mid : Game := (Prod.fst <$> Machine.closeProgram ((faultyR C κ).runFrom
        (k (out (latchStep pb.2 s).1, (latchStep pb.2 s).2)) (latchStep pb.2 s).2)).eval
      refine (Game.advantage_triangle _ mid _).trans ?_
      rw [add_comm ((n : ℝ≥0) * _)]
      refine add_le_add ?_ (hk (out (latchStep pb.2 s).1, (latchStep pb.2 s).2))
      simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_map,
        map_bind, ProbComp.eval_bind, ProbComp.eval_unifFin]
      refine (Game.advantage_bind_uniformOfFintype_of_ne_le 0 _ mid fun r hr => ?_).trans_eq ?_
      · have hne : r.val ≠ 0 := by simpa using Fin.val_ne_of_ne hr
        dsimp only [mid]
        simp only [hne, ↓reduceIte, ProbComp.eval_map]
      · simp [Fintype.card_fin, Nat.sub_add_cancel (Nat.one_le_pow (κ + 1) 2 (by decide)),
          one_div]
    cases e with
    | inl k =>
      rw [show ((faultyR C κ).runFrom (OracleComp.query (.inl k)) s >>= fun x =>
          (faultyR C κ).runFrom (cont x.1) x.2) = ProbOracleComp.sample (ProbComp.unifFin k) >>=
          fun a => (faultyR C κ).runFrom (cont a) s by
          dsimp only [faultyR, corruptRouter, faultyLatch]
          rw [Machine.runFrom_call]
          simp [Machine.handler, StateT.run_lift, bind_pure_comp, bind_map_left],
        show ((idealR C κ).runFrom (OracleComp.query (.inl k)) s >>= fun x =>
          (idealR C κ).runFrom (cont x.1) x.2) = ProbOracleComp.sample (ProbComp.unifFin k) >>=
          fun a => (idealR C κ).runFrom (cont a) s by
          dsimp only [idealR, corruptRouter, idealLatch, IdealFunctionality.toProtocol]
          rw [Machine.runFrom_call]
          simp [Machine.handler, StateT.run_lift, bind_pure_comp, bind_map_left]]
      simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_map,
        map_bind, ProbComp.eval_bind]
      refine Game.advantage_bind_le_nnreal _ _ _ fun a => ?_
      simpa [ProbComp.eval_map] using
        (ih a s).trans (le_add_of_nonneg_right (by positivity : (0 : ℝ≥0) ≤ 1 / 2 ^ (κ + 1)))
    | inr eq =>
      change Game.advantage (Prod.fst <$> Machine.closeProgram ((faultyR C κ).runFrom
        (ProbOracleComp.query eq) s >>= fun x => (faultyR C κ).runFrom (cont x.1) x.2)).eval
        (Prod.fst <$> Machine.closeProgram ((idealR C κ).runFrom (ProbOracleComp.query eq) s >>=
        fun x => (idealR C κ).runFrom (cont x.1) x.2)).eval ≤ _
      rcases eq with pb | (pb | u)
      · by_cases hC : pb.1 ∈ C
        · simp only [faultyR, idealR, corruptRouter, faultyLatch, idealLatch,
            IdealFunctionality.toProtocol, Machine.runFrom_query, hC, ↓reduceIte, StateT.run]
          exact (ih none s).trans (le_add_of_nonneg_right (by positivity))
        · simp only [faultyR, idealR, corruptRouter, faultyLatch, idealLatch,
            IdealFunctionality.toProtocol, Machine.runFrom_query, hC, ↓reduceIte, StateT.run,
            bind_pure_comp, bind_map_left, ProbOracleComp.sample_pure, pure_bind]
          exact hstep id pb (fun x => cont x.1) fun x => ih x.1 x.2
      · by_cases hC : pb.1 ∈ C
        · simp only [faultyR, idealR, corruptRouter, routeNet, faultyLatch, idealLatch,
            IdealFunctionality.toProtocol, Machine.runFrom_query, hC, ↓reduceIte, StateT.run,
            bind_pure_comp, ProbOracleComp.sample_pure]
          exact hstep Sum.inl pb (fun x => cont x.1) fun x => ih x.1 x.2
        · simp only [faultyR, idealR, corruptRouter, routeNet, faultyLatch, idealLatch,
            IdealFunctionality.toProtocol, Machine.runFrom_query, hC, ↓reduceIte, StateT.run]
          exact (ih (.inl none) s).trans (le_add_of_nonneg_right (by positivity))
      · simp only [faultyR, idealR, corruptRouter, routeNet, faultyLatch, idealLatch,
          IdealFunctionality.toProtocol, Machine.runFrom_query, StateT.run,
          ProbOracleComp.sample_pure]
        exact (ih (.inr ()) s).trans (le_add_of_nonneg_right (by positivity))

private theorem faultyLatch_emulatesDummyWithin :
    EmulatesDummyWithin faultyLatch idealLatch.toProtocol 1
      (fun pZ κ => ((pZ.eval κ : ℕ) : ℝ≥0) / 2 ^ (κ + 1)) := by
  refine ⟨dummyAdversary 2 _ _, dummyAdversary_polyBounded 2 _ _, fun C Z pZ hZ κ z => ?_⟩
  simp only [advantage, exec_dummyAdversary, Machine.run, Machine.link, corruptRouter, faultyLatch,
    idealLatch, IdealFunctionality.toProtocol, ProbOracleComp.sample_pure, pure_bind,
    Machine.closeProgram_map]
  exact (advantage_corruptRouter_faulty_ideal_le C κ (pZ.eval κ) (Z κ z) (hZ κ z)
    { last := none }).trans (le_of_eq (by simp [div_eq_mul_inv]))

private theorem faultyLatch_realizes : Realizes faultyLatch idealLatch := by
  refine faultyLatch_emulatesDummyWithin.emulatesWithin.emulates fun pA pZ => ?_
  have hneg : Negligible fun κ => (((absorbPoly pZ pA).eval κ : ℕ) : ℝ≥0) * ((2⁻¹ : ℝ≥0) ^ κ) := by
    negligible
  intro k
  simpa [div_eq_mul_inv, pow_succ, mul_inv, mul_left_comm, mul_comm, mul_assoc] using
    (hneg k).const_mul (2⁻¹ : ℝ≥0)

/-- Asymptotic dynamic-SID UC composition over `SID = ℕ`. -/
theorem composeDyn_dynChooseOuter_realizes :
    Emulates (composeDyn dynChooseOuter faultyLatch)
      (composeDyn dynChooseOuter idealLatch.toProtocol) :=
  Realizes.composeDyn dynChooseOuter_polyBounded faultyLatch_polyBounded idealLatch_polyBounded
    faultyLatch_realizes

/-- Concrete dynamic-SID composition via `EmulatesDummyWithin.composeDyn`. -/
theorem composeDyn_dynChooseOuter_emulatesDummyWithin :
    EmulatesDummyWithin (composeDyn dynChooseOuter faultyLatch)
      (composeDyn dynChooseOuter idealLatch.toProtocol) (2 * 1 + 1)
      (fun pZ κ => ((absorbPoly pZ 3).eval κ + 1) •
        ((((dynSessionHopPoly pZ 3 1 1 1).eval κ : ℕ) : ℝ≥0) / 2 ^ (κ + 1))) :=
  EmulatesDummyWithin.composeDyn dynChooseOuter_polyBounded faultyLatch_polyBounded
    idealLatch_polyBounded faultyLatch_emulatesDummyWithin

/-- External caller witness for `advantage_composeDyn_le_sum` paired with
`dynSessionHopEnv_polyBounded`: every single-hop reduction environment in the RHS is certified
`PolyBounded` by `dynSessionHopPoly` from outside `DynamicMultiSession`. -/
theorem composeDyn_hopEnv_caller_witness (C : Finset (Fin 2)) (p : Fin 2) (baseSid κ : ℕ)
    (z : List Bool) :
    let b := (absorbPoly (1 : Polynomial ℕ) 3).eval κ
    advantage (composeDyn dynChooseOuter faultyLatch)
        (composeDyn dynChooseOuter idealLatch.toProtocol)
        (dummyAdversary 2 _ _) (dynHybridSim (SID := ℕ) (dummyAdversary 2 _ _))
        C (zDyn p baseSid) κ z ≤
      ∑ j : Fin (b + 1),
        advantage faultyLatch idealLatch.toProtocol
          (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) C
          (dynSessionHopEnv C dynChooseOuter faultyLatch idealLatch.toProtocol
            (dummyAdversary 2 _ _) (zDyn p baseSid) κ z b j) κ z ∧
    ∀ j : Fin (b + 1),
      (dynSessionHopEnv C dynChooseOuter faultyLatch idealLatch.toProtocol
        (dummyAdversary 2 _ _) (zDyn p baseSid) κ z b j).PolyBounded
        (dynSessionHopPoly 1 3 1 1 1) :=
  ⟨advantage_composeDyn_le_sum dynChooseOuter faultyLatch idealLatch.toProtocol
      (dummyAdversary 2 _ _) C (zDyn p baseSid) κ z
      (absorbDynHybrid_polyBounded C dynChooseOuter_polyBounded (zDyn_polyBounded p baseSid) κ z),
   fun j => dynSessionHopEnv_polyBounded C dynChooseOuter_polyBounded faultyLatch_polyBounded
      idealLatch_polyBounded (dummyAdversary_polyBounded 2 _ _) (zDyn_polyBounded p baseSid) κ z j⟩

/-- Non-vacuity witness at `κ = 0`, `baseSid = 500`, `C = ∅` and `C = {0}`:
dynamically chosen sessions `1000` and `1001 + c.val` yield distinguishing advantage `3 / 4 > 0`. -/
theorem composeDyn_nonvacuity (C : Finset (Fin 2)) (p : Fin 2) (hp : p ∉ C) (baseSid : ℕ) :
    let adv := advantage (composeDyn dynChooseOuter faultyLatch)
      (composeDyn dynChooseOuter idealLatch.toProtocol)
      (dummyAdversary 2 _ _) (dynHybridSim (SID := ℕ) (dummyAdversary 2 _ _))
      C (zDyn p baseSid) 0 []
    adv = 3 / 4 ∧ (1 / 2 : ℝ≥0) < adv := by
  have hne : ∀ c : Fin 2, 2 * baseSid + 1 + c.val ≠ 2 * baseSid := fun c => by omega
  have habs : absorbDynHybrid C dynChooseOuter (zDyn p baseSid) 0 [] =
      ProbOracleComp.sample (ProbComp.unifFin 1) >>= fun c =>
        ProbOracleComp.query (2 * baseSid, Sum.inl (p, true)) >>= fun x₀ =>
          ProbOracleComp.query (2 * baseSid + 1 + c.val, Sum.inl (p, true)) >>= fun x₁ =>
            pure (!(x₀.getD false && x₁.getD false)) := by
    dsimp only [absorbDynHybrid, zDyn, dynChooseOuter, Machine.link, routeCorrupt, dynHybridWrap]
    rw [ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query]
    dsimp only [StateT.run]
    simp only [hp, ↓reduceIte, Machine.runFrom_pure, map_bind, map_pure]
    rw [liftDynParty]
    erw [OracleComp.interpret_bind, ProbOracleComp.interpret_sample]
    rw [bind_assoc]
    refine congrArg (Bind.bind (ProbOracleComp.sample (ProbComp.unifFin 1))) (funext fun c => ?_)
    erw [OracleComp.interpret_bind, OracleComp.interpret_query]
    change (ProbOracleComp.query (2 * baseSid, Sum.inl (p, true)) >>= _) = _
    refine congrArg (Bind.bind (ProbOracleComp.query (2 * baseSid, Sum.inl (p, true))))
      (funext fun x₀ => ?_)
    change (ProbOracleComp.query (2 * baseSid + 1 + c.val, Sum.inl (p, true)) >>= _) = _
    refine congrArg
      (Bind.bind (ProbOracleComp.query (2 * baseSid + 1 + c.val, Sum.inl (p, true))))
      (funext fun x₁ => ?_)
    simp only [Option.getD_some]
  have hexec_ideal :
      (exec (composeDyn dynChooseOuter idealLatch.toProtocol)
        (dynHybridSim (SID := ℕ) (dummyAdversary 2 _ _)) C (zDyn p baseSid) 0 []).eval =
        PMF.pure false := by
    have habs_bd := absorbDynHybrid_polyBounded C dynChooseOuter_polyBounded
      (zDyn_polyBounded p baseSid) 0 []
    rw [eval_exec_composeDyn_dynHybridSim_eq_parFin _ _ _ _ _ _ _ habs_bd,
      ← SSP.eval_run_parFinLazy_eq_parFin_alloc _ _ habs_bd, habs]
    dsimp only [Machine.run, Machine.link, SSP.parFinLazy, execMachine, dummyAdversary,
      liftAdversary]
    rw [Machine.liftRight_id]
    simp only [Machine.comp, Machine.id, corruptRouter, idealLatch,
      IdealFunctionality.toProtocol, latchStep,
      Machine.runFrom_bind, Machine.runFrom_sample, Machine.runFrom_query,
      Machine.runFrom_map, ProbOracleComp.sample_pure, pure_bind, StateT.run, StateT.run_lift,
      bind_pure_comp, hp, ↓reduceIte, map_bind, map_pure, Equiv.prodAssoc_apply,
      Machine.closeProgram_bind, Machine.closeProgram_map, Machine.closeProgram_sample,
      Machine.closeProgram_pure, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      ProbComp.eval_unifFin, PMF.bind_map, PMF.pure_bind, Function.comp_def]
    refine Eq.trans (congrArg (Probability.PMF.uniformOfFintype (Fin 2)).bind (funext fun c => by
      simp only [Function.update_of_ne (hne c), Machine.closeProgram_pure, ProbComp.eval_pure,
        PMF.pure_map, Prod.map_apply, Option.getD_some, Bool.and_self, Bool.not_true]))
      (PMF.bind_const _ _)
  have hexec_real :
      (exec (composeDyn dynChooseOuter faultyLatch)
        (dummyAdversary 2 _ _) C (zDyn p baseSid) 0 []).eval =
        (Probability.PMF.uniformOfFintype (Fin 2)).bind fun _ =>
        (Probability.PMF.uniformOfFintype (Fin 2)).bind fun r₀ =>
        (Probability.PMF.uniformOfFintype (Fin 2)).bind fun r₁ =>
          PMF.pure (!(decide (r₀.val ≠ 0) && decide (r₁.val ≠ 0))) := by
    rw [exec_composeDyn_dummy, habs]
    simp only [Machine.run, Machine.link, dynSessionRouter, SSP.parFinLazy, corruptRouter,
      faultyLatch, latchStep,
      Machine.runFrom_bind, Machine.runFrom_sample, Machine.runFrom_query, Machine.runFrom_pure,
      ProbOracleComp.sample_pure, pure_bind, StateT.run, hp, ↓reduceIte,
      map_bind, map_pure, Machine.closeProgram_bind, Machine.closeProgram_map,
      Machine.closeProgram_sample, Machine.closeProgram_pure, ProbComp.eval_bind,
      ProbComp.eval_map, ProbComp.eval_pure, ProbComp.eval_unifFin, PMF.bind_map,
      PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine congrArg (Probability.PMF.uniformOfFintype (Fin 2)).bind (funext fun c => ?_)
    refine congrArg (Probability.PMF.uniformOfFintype (Fin 2)).bind (funext fun r₀ => ?_)
    simp only [Function.update_of_ne (hne c), Machine.closeProgram_bind,
      Machine.closeProgram_sample, Machine.closeProgram_pure, ProbComp.eval_bind,
      ProbComp.eval_pure, ProbComp.eval_unifFin, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (Probability.PMF.uniformOfFintype (Fin 2)).bind (funext fun r₁ => ?_)
    cases r₀ using Fin.cases with
    | zero =>
      cases r₁ using Fin.cases with
      | zero => rfl
      | succ j₁ => fin_cases j₁; rfl
    | succ j₀ =>
      fin_cases j₀
      cases r₁ using Fin.cases with
      | zero => rfl
      | succ j₁ => fin_cases j₁; rfl
  have hid : (exec (composeDyn dynChooseOuter idealLatch.toProtocol)
      (dynHybridSim (SID := ℕ) (dummyAdversary 2 _ _)) C (zDyn p baseSid) 0 []).eval true = 0 := by
    rw [hexec_ideal]
    simp [PMF.pure_apply]
  have hreal : (exec (composeDyn dynChooseOuter faultyLatch)
      (dummyAdversary 2 _ _) C (zDyn p baseSid) 0 []).eval true = 3 / 4 := by
    rw [hexec_real]
    simp only [PMF.bind_apply, PMF.bind_const, Probability.PMF.uniformOfFintype_apply,
      Fintype.card_fin, Nat.cast_ofNat, tsum_fintype]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, ne_eq, not_true_eq_false, decide_false,
      one_ne_zero, not_false_eq_true, decide_true, Bool.false_and, Bool.not_false, Bool.true_and,
      Bool.not_true, PMF.pure_apply, ↓reduceIte, Bool.true_eq_false, mul_one, mul_zero, add_zero]
    rw [ENNReal.inv_two_add_inv_two, mul_one]
    simpa [ENNReal.coe_div] using congrArg ((↑) : ℝ≥0 → ENNReal)
      (by norm_num : (2⁻¹ + 2⁻¹ * 2⁻¹ : ℝ≥0) = 3 / 4)
  have hadv : advantage (composeDyn dynChooseOuter faultyLatch)
      (composeDyn dynChooseOuter idealLatch.toProtocol)
      (dummyAdversary 2 _ _) (dynHybridSim (SID := ℕ) (dummyAdversary 2 _ _))
      C (zDyn p baseSid) 0 [] = 3 / 4 := by
    simp only [advantage, Game.advantage, Game.succProbability, hid, hreal, ENNReal.toNNReal_div,
      ENNReal.toNNReal_ofNat]
    norm_num
  exact ⟨hadv, by rw [hadv]; norm_num⟩

example : advantage (composeDyn dynChooseOuter faultyLatch)
    (composeDyn dynChooseOuter idealLatch.toProtocol)
    (dummyAdversary 2 _ _) (dynHybridSim (SID := ℕ) (dummyAdversary 2 _ _))
    ∅ (zDyn 0 500) 0 [] = 3 / 4 :=
  (composeDyn_nonvacuity ∅ 0 (by simp) 500).1

example : advantage (composeDyn dynChooseOuter faultyLatch)
    (composeDyn dynChooseOuter idealLatch.toProtocol)
    (dummyAdversary 2 _ _) (dynHybridSim (SID := ℕ) (dummyAdversary 2 _ _))
    {0} (zDyn 1 500) 0 [] = 3 / 4 :=
  (composeDyn_nonvacuity {0} 1 (by simp) 500).1

end CslibFrontierTests.Crypto.UCDynamicMultiSession

/-! ## Heterogeneous multi-session UC composition tests -/

section

namespace CslibFrontierTests.Crypto.UCHetMultiSession

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open OracleComp (IsCostBounded)

/-- Select `α` for session `0` and `β` for session `1`. -/
abbrev boolOrNat (α β : Type) : Fin 2 → Type
  | ⟨0, _⟩ => α
  | ⟨1, _⟩ => β

/-- Party input types differ across sessions: session `0` takes `Bool`, session `1` takes `ℕ`. -/
abbrev HetSubIn : Fin 2 → Type := boolOrNat Bool ℕ

/-- Party output types differ across sessions: session `0` returns `Bool`,
session `1` returns `ℕ`. -/
abbrev HetSubOut : Fin 2 → Type := boolOrNat Bool ℕ

/-- Network backdoor query types (`Unit` on both sessions). -/
abbrev HetBackQ : Fin 2 → Type := fun _ => Unit

/-- Network backdoor reply types differ across sessions (`Option Bool` vs `Option ℕ`). -/
abbrev HetBackR : Fin 2 → Type := boolOrNat (Option Bool) (Option ℕ)

/-- Latch state for a typed relay functionality. -/
structure TypedLatchState (α : Type) : Type where
  /-- Current latched value, if any. -/
  val : Option α := none
  deriving DecidableEq

/-- Two-party typed latch functionality: `some x` writes `x`, `none` reads the stored value. -/
def latchFunc {α : Type} : IdealFunctionality 2 (Option α) α Unit (Option α) where
  State := TypedLatchState α
  init _ _ := pure { val := none }
  onInput _
    | some x => fun _ => pure (some x, { val := some x })
    | none => fun s => pure (s.val, s)
  onBackdoor _ s := pure (s.val, s)

/-- Heterogeneous ideal subroutine family: session `0` latches `Bool`, session `1` latches `ℕ`. -/
def hetFuncs :
    (j : Fin 2) → IdealFunctionality 2 (Option (HetSubIn j)) (HetSubOut j) (HetBackQ j)
      (HetBackR j)
  | ⟨0, _⟩ => latchFunc (α := Bool)
  | ⟨1, _⟩ => latchFunc (α := ℕ)

/-- Combine two optional values into an optional pair. -/
abbrev pairOpt {α β : Type} : Option α → Option β → Option (α × β)
  | some a, some b => some (a, b)
  | _, _ => none

/-- Heterogeneous hybrid protocol (`m = 2, n = 2`) querying both `Option Bool` (session `0`) and
`Option ℕ` (session `1`) subroutines and returning their pair. -/
def hetPairOuter :
    HetMultiHybridProtocol 2 2 (Option (Bool × ℕ)) (Bool × ℕ) Unit Unit
      (fun j => Option (HetSubIn j)) HetSubOut :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl (p, some (b, k)) => fun s => do
            let b' ← ProbOracleComp.query
              (⟨0, p, (some b : Option (HetSubIn 0))⟩ :
                HetSubSessionCall 2 2 (fun j => Option (HetSubIn j)))
            let k' ← ProbOracleComp.query
              (⟨1, p, (some k : Option (HetSubIn 1))⟩ :
                HetSubSessionCall 2 2 (fun j => Option (HetSubIn j)))
            pure (pairOpt b' k', s)
        | .inl (p, none) => fun s => do
            let b' ← ProbOracleComp.query
              (⟨0, p, (none : Option (HetSubIn 0))⟩ :
                HetSubSessionCall 2 2 (fun j => Option (HetSubIn j)))
            let k' ← ProbOracleComp.query
              (⟨1, p, (none : Option (HetSubIn 1))⟩ :
                HetSubSessionCall 2 2 (fun j => Option (HetSubIn j)))
            pure (pairOpt b' k', s)
        | .inr () => fun s => pure ((), s) }

theorem hetFuncs_polyBounded : ∀ j, (hetFuncs j).toProtocol.PolyBounded 1
  | ⟨0, _⟩ => fun _ _ =>
    ⟨(IsCostBounded.pure _ 0).mono (by simp), fun q _ => by
      rcases q with ⟨_, _ | _⟩ | _ <;> exact (IsCostBounded.pure _ 0).mono (by simp)⟩
  | ⟨1, _⟩ => fun _ _ =>
    ⟨(IsCostBounded.pure _ 0).mono (by simp), fun q _ => by
      rcases q with ⟨_, _ | _⟩ | _ <;> exact (IsCostBounded.pure _ 0).mono (by simp)⟩

theorem hetPairOuter_polyBounded : hetPairOuter.PolyBounded (Polynomial.C 2) := fun _ _ =>
  ⟨(IsCostBounded.pure _ 0).mono (by simp), fun q _ => by
    rcases q with ⟨p, x⟩ | _
    · rcases x with _ | ⟨b, k⟩
      · exact ((IsCostBounded.query (Sum.inr (⟨0, p, (none : Option (HetSubIn 0))⟩ :
            HetSubSessionCall 2 2 (fun j => Option (HetSubIn j)))))
          |>.bind fun _ =>
            (IsCostBounded.query (Sum.inr (⟨1, p, (none : Option (HetSubIn 1))⟩ :
              HetSubSessionCall 2 2 (fun j => Option (HetSubIn j)))))
          |>.bind fun _ => IsCostBounded.pure _ 0).mono (by simp)
      · exact ((IsCostBounded.query (Sum.inr (⟨0, p, (some b : Option (HetSubIn 0))⟩ :
            HetSubSessionCall 2 2 (fun j => Option (HetSubIn j)))))
          |>.bind fun _ =>
            (IsCostBounded.query (Sum.inr (⟨1, p, (some k : Option (HetSubIn 1))⟩ :
              HetSubSessionCall 2 2 (fun j => Option (HetSubIn j)))))
          |>.bind fun _ => IsCostBounded.pure _ 0).mono (by simp)
    · exact (IsCostBounded.pure _ 0).mono (by simp)⟩

private abbrev hetTestSpec :=
  hetSessionSpec 2 (fun j => Option (HetSubIn j)) HetSubOut
    (fun j => RoutedNetQ 2 (Option (HetSubIn j)) (HetBackQ j))
    (fun j => RoutedNetR (HetSubOut j) (HetBackR j))

/-- State-isolation test across heterogeneous sessions: writing `true` to session `0` leaves
session `1` at `none`, and writing `42` to session `1` leaves session `0` at `some true`. -/
example :
    ((hetSessionRouter (∅ : Finset (Fin 2)) (fun j => (hetFuncs j).toProtocol 0 ∅)).run do
      let _ ← ProbOracleComp.query (spec := hetTestSpec) ⟨(0 : Fin 2), Sum.inl (0, some true)⟩
      let r₁ ← ProbOracleComp.query (spec := hetTestSpec) ⟨(1 : Fin 2), Sum.inl (0, none)⟩
      let _ ← ProbOracleComp.query (spec := hetTestSpec) ⟨(1 : Fin 2), Sum.inl (1, some 42)⟩
      let r₀ ← ProbOracleComp.query (spec := hetTestSpec) ⟨(0 : Fin 2), Sum.inl (1, none)⟩
      let b₁ ← ProbOracleComp.query (spec := hetTestSpec) ⟨(1 : Fin 2), Sum.inr (Sum.inr ())⟩
      pure (r₁, r₀, b₁)).eval =
        PMF.pure (none, some true, Sum.inr (some 42)) := by
  have hback :
      StateT.run
        ((Sum.inr : Option ℕ → RoutedNetR ℕ (Option ℕ)) <$>
          (fun s => pure (s.val, s) :
            StateT (TypedLatchState ℕ) (ProbOracleComp OracleSpec.empty) (Option ℕ)))
        ({ val := some 42 } : TypedLatchState ℕ) =
        pure ((Sum.inr (some 42) : RoutedNetR ℕ (Option ℕ)),
          ({ val := some 42 } : TypedLatchState ℕ)) := by
    rw [StateT.run_map]
    simp [StateT.run]
  dsimp only [StateT.run] at hback
  simp only [Machine.run, Machine.link, hetSessionRouter, corruptRouter, hetFuncs, latchFunc,
    IdealFunctionality.toProtocol, SSP.parFinDep, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeProgram_map, Machine.closeProgram_bind, OracleComp.pi_succ, OracleComp.pi_zero,
    pure_bind, ProbComp.eval_map, ProbComp.eval_bind]
  simp [StateT.run, ProbOracleComp.sample_pure, Machine.runFrom_pure, Machine.closeProgram_pure,
    ProbComp.eval_pure, Fin.cons_zero, Function.update_self, hback]

/-- End-to-end execution of `composeHetFamily hetPairOuter (fun j => (hetFuncs j).toProtocol)`:
writing `(true, 17)` via party `0` and reading via party `1` yields `some (true, 17)`. -/
example :
    (exec (composeHetFamily hetPairOuter fun j => (hetFuncs j).toProtocol)
      (dummyAdversary 2 _ _) ∅
      (fun _ _ => do
        let r₀ ← ProbOracleComp.query (Sum.inl (0, some (true, 17)))
        let r₁ ← ProbOracleComp.query (Sum.inl (1, none))
        pure (r₀ == some (true, 17) && r₁ == some (true, 17))) 0 []).eval =
        PMF.pure true := by
  have habs :
      absorbHetMultiHybrid (NQ := fun j => HetBackQ j) (NR := fun j => HetBackR j) ∅ hetPairOuter
        (fun _ _ => do
          let r₀ ← ProbOracleComp.query (Sum.inl (0, some (true, 17)))
          let r₁ ← ProbOracleComp.query (Sum.inl (1, none))
          pure (r₀ == some (true, 17) && r₁ == some (true, 17))) 0 [] =
        (do
          let b₀ ← ProbOracleComp.query (spec := hetTestSpec) ⟨(0 : Fin 2), Sum.inl (0, some true)⟩
          let k₀ ← ProbOracleComp.query (spec := hetTestSpec) ⟨(1 : Fin 2), Sum.inl (0, some 17)⟩
          let b₁ ← ProbOracleComp.query (spec := hetTestSpec) ⟨(0 : Fin 2), Sum.inl (1, none)⟩
          let k₁ ← ProbOracleComp.query (spec := hetTestSpec) ⟨(1 : Fin 2), Sum.inl (1, none)⟩
          let r₀ := pairOpt b₀ k₀
          let r₁ := pairOpt b₁ k₁
          pure (r₀ == some (true, 17) && r₁ == some (true, 17))) := by
    dsimp only [absorbHetMultiHybrid, pkgAbsorbHetMultiHybrid, Machine.link, routeCorrupt, routeNet,
      pkgMultiHybridWrap, hetPairOuter, liftHetMultiParty]
    rw [ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query]
    dsimp only [StateT.run]; simp only [Finset.notMem_empty, ↓reduceIte, map_bind]
    erw [OracleComp.interpret_bind, OracleComp.interpret_query]; dsimp only [OracleComp.sumHandler]
    erw [bind_assoc]
  rw [exec_composeHetFamily_dummy, habs]
  simp only [Machine.run, Machine.link, hetSessionRouter, corruptRouter, hetFuncs, latchFunc,
    IdealFunctionality.toProtocol, SSP.parFinDep, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.closeProgram_map, Machine.closeProgram_bind, OracleComp.pi_succ, OracleComp.pi_zero,
    pure_bind, ProbComp.eval_map, ProbComp.eval_bind]
  simp [StateT.run, ProbOracleComp.sample_pure, Machine.runFrom_pure, Machine.closeProgram_pure,
    ProbComp.eval_pure]

/-- Typed latch protocol storing `enc x` internally so its backdoor leaks `enc x` rather than `x`,
requiring a simulator to re-encode ideal backdoor answers. -/
def encodedLatch {α : Type} (enc dec : α → α) : Protocol 2 (Option α) α Unit (Option α) :=
  fun _ _ =>
    { State := { val : Option α // ∀ y ∈ val, ∃ x, y = enc x }
      init := pure ⟨none, fun _ h => nomatch h⟩
      handle
        | .inl (_, some x) => fun _ =>
            pure (some x, ⟨some (enc x), fun _y hy => ⟨x, (Option.some.inj hy).symm⟩⟩)
        | .inl (_, none) => fun s => pure (s.val.map dec, s)
        | .inr () => fun s => pure (s.val, s) }

/-- Simulator translating `latchFunc` backdoor replies via `Option.map enc` while forwarding
corrupted party inputs unchanged. -/
def encodedLatchSim {α : Type} (enc : α → α) :
    Adversary 2 (RoutedNetQ 2 (Option α) Unit) (RoutedNetR α (Option α))
      (RoutedNetQ 2 (Option α) Unit) (RoutedNetR α (Option α)) :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl p => StateT.lift (ProbOracleComp.query (.inl p))
        | .inr () => StateT.lift (do
            let r ← ProbOracleComp.query (spec := netSpec (RoutedNetQ 2 (Option α) Unit)
              (RoutedNetR α (Option α))) (.inr ())
            match r with
            | .inl o => pure (.inl o)
            | .inr v => pure (.inr (v.map enc))) }

private theorem encodedLatch_polyBounded {α : Type} (enc dec : α → α) :
    (encodedLatch enc dec).PolyBounded 1 := fun _ _ =>
  ⟨(IsCostBounded.pure _ 0).mono (by simp), fun q _ => by
    rcases q with ⟨_, _ | _⟩ | _ <;> exact (IsCostBounded.pure _ 0).mono (by simp)⟩

private theorem encodedLatchSim_polyBounded {α : Type} (enc : α → α) :
    (encodedLatchSim enc).PolyBounded 1 := fun _ _ =>
  ⟨(IsCostBounded.pure _ 0).mono (by simp), fun q _ => by
    dsimp only [encodedLatchSim]
    rcases q with p | _
    · change OracleComp.IsQueryBounded
        ((StateT.lift (ProbOracleComp.query (spec := netSpec (RoutedNetQ 2 (Option α) Unit)
          (RoutedNetR α (Option α))) (.inl p))).run ()) _
      rw [StateT.run_lift]
      exact ((IsCostBounded.query _).bind fun _ => IsCostBounded.pure _ 0).mono (by simp)
    · change OracleComp.IsQueryBounded
        ((StateT.lift (σ := Unit) _).run ()) _
      rw [StateT.run_lift, bind_assoc]
      exact ((IsCostBounded.query _).bind fun r => match r with
        | .inl _ => (IsCostBounded.pure _ 0).bind fun _ => IsCostBounded.pure _ 0
        | .inr _ => (IsCostBounded.pure _ 0).bind fun _ => IsCostBounded.pure _ 0).mono
        (by simp)⟩

private theorem encodedLatch_realizes {α : Type} (enc dec : α → α)
    (hdec : ∀ x, dec (enc x) = x) :
    Realizes (encodedLatch enc dec) (latchFunc (α := α)) := by
  have hD : EmulatesDummyWithin (encodedLatch enc dec) (latchFunc (α := α)).toProtocol 1
      (fun _ _ => 0) := by
    refine ⟨encodedLatchSim enc, encodedLatchSim_polyBounded enc, fun C Z pZ _ κ z => ?_⟩
    have h :
        (((Machine.id _).comp (corruptRouter C (encodedLatch enc dec κ C))).run (Z κ z)).eval =
          ((execMachine (latchFunc (α := α)).toProtocol (encodedLatchSim enc) κ C).run
            (Z κ z)).eval := by
      refine SSP.eval_run_eq_of_represent
        ((Machine.id _).comp (corruptRouter C (encodedLatch enc dec κ C)))
        (execMachine (latchFunc (α := α)).toProtocol (encodedLatchSim enc) κ C)
        (fun s => ((), { val := s.2.val.map dec }))
        (by simp [Machine.comp, Machine.id, corruptRouter, encodedLatch, execMachine,
          encodedLatchSim, liftAdversary, Machine.liftRight, latchFunc,
          IdealFunctionality.toProtocol])
        (fun q s => ?_) (Z κ z)
      rcases s with ⟨⟨⟩, ⟨v, hv⟩⟩
      have hv_rt : (v.map dec).map enc = v := by
        cases v with
        | none => rfl
        | some y =>
          obtain ⟨x, rfl⟩ := hv y rfl
          simp [hdec]
      rcases q with ⟨p, x⟩ | ⟨i, x⟩ | ⟨⟩
      · by_cases hp : p ∈ C
        · simp [Machine.comp, Machine.id, execMachine, liftAdversary, Machine.liftRight, execSpec,
            protocolSpec, corruptRouter, hp, encodedLatchSim, StateT.run_lift, Machine.runFrom_map,
            Machine.runFrom_query]
          simp [StateT.run]
          rfl
        · rcases x with _ | a <;>
            · simp [Machine.comp, Machine.id, execMachine, liftAdversary, Machine.liftRight,
                execSpec, protocolSpec, corruptRouter, hp, encodedLatchSim, encodedLatch,
                latchFunc, IdealFunctionality.toProtocol, StateT.run_lift, Machine.runFrom_map,
                Machine.runFrom_query]
              simp [StateT.run, hdec]
              rfl
      · by_cases hi : i ∈ C
        · rcases x with _ | a <;>
            · simp [Machine.comp, Machine.id, execMachine, liftAdversary, Machine.liftRight,
                execSpec, protocolSpec, corruptRouter, routeNet, hi, encodedLatchSim,
                encodedLatch, latchFunc, IdealFunctionality.toProtocol, StateT.run_lift,
                Machine.runFrom_map, Machine.runFrom_query]
              simp only [StateT.run]
              simp [Machine.runFrom_map, Machine.runFrom_query, hi]
              simp [StateT.run, hdec]
              rfl
        · simp [Machine.comp, Machine.id, execMachine, liftAdversary, Machine.liftRight, execSpec,
            protocolSpec, corruptRouter, routeNet, hi, encodedLatchSim,
            encodedLatch, latchFunc, IdealFunctionality.toProtocol, StateT.run_lift,
            Machine.runFrom_map, Machine.runFrom_query]
          simp only [StateT.run]
          simp [Machine.runFrom_map, Machine.runFrom_query, hi]
          rfl
      · simp [Machine.comp, Machine.id, execMachine, liftAdversary, Machine.liftRight, execSpec,
          protocolSpec, corruptRouter, routeNet, encodedLatchSim, encodedLatch,
          latchFunc, IdealFunctionality.toProtocol, StateT.run_lift, Machine.runFrom_map,
          Machine.runFrom_query]
        simp only [StateT.run]
        simp [Machine.runFrom_map, Machine.runFrom_query]
        simp [StateT.run, hv_rt]
        rfl
    simp only [advantage, exec, execMachine, dummyAdversary, liftAdversary, Machine.liftRight_id,
      h, Game.advantage_self, le_refl]
  exact hD.emulatesWithin.emulates fun _ _ => negligible_zero

/-- Heterogeneous real subroutine family: session `0` stores negated `Bool` values (`!b`) and
session `1` stores shifted `ℕ` values (`k + 1`), distinguished from `hetFuncs` under the dummy
adversary with advantage `1` via session `1`'s backdoor yet realizing `hetFuncs` via
`encodedLatchSim`. -/
def encodedHetFuncs :
    (j : Fin 2) → Protocol 2 (Option (HetSubIn j)) (HetSubOut j) (HetBackQ j) (HetBackR j)
  | ⟨0, _⟩ => encodedLatch (!·) (!·)
  | ⟨1, _⟩ => encodedLatch (· + 1) (· - 1)

theorem encodedHetFuncs_polyBounded : ∀ j, (encodedHetFuncs j).PolyBounded 1
  | ⟨0, _⟩ => encodedLatch_polyBounded (!·) (!·)
  | ⟨1, _⟩ => encodedLatch_polyBounded (· + 1) (· - 1)

theorem encodedHetFuncs_realizes : ∀ j, Realizes (encodedHetFuncs j) (hetFuncs j)
  | ⟨0, _⟩ => encodedLatch_realizes (!·) (!·) Bool.not_not
  | ⟨1, _⟩ => encodedLatch_realizes (· + 1) (· - 1) Nat.succ_sub_one

/-- Non-degenerate heterogeneous `Realizes.composeHetFamily`: replacing both `hetFuncs`
sessions with `encodedHetFuncs` (different types and non-dummy simulators per session) preserves
emulation. -/
theorem composeHetFamily_encodedHetFuncs_emulates :
    Emulates (composeHetFamily hetPairOuter encodedHetFuncs)
      (composeHetFamily hetPairOuter fun j => (hetFuncs j).toProtocol) :=
  Realizes.composeHetFamily hetPairOuter_polyBounded encodedHetFuncs_polyBounded
    hetFuncs_polyBounded encodedHetFuncs_realizes

private def checkSess1Back18 :
    Unit ⊕ (j : Fin 2) × RoutedNetR (HetSubOut j) (HetBackR j) → Bool
  | .inr ⟨j, r⟩ => match j, r with
    | ⟨1, _⟩, .inr (some v) => v == 18
    | _, _ => false
  | _ => false

/-- The dummy adversary distinguishes `composeHetFamily hetPairOuter encodedHetFuncs` from
`composeHetFamily hetPairOuter (fun j => (hetFuncs j).toProtocol)` with advantage `1`, confirming
that `encodedHetFuncs` is genuinely non-identical to `hetFuncs`. -/
example :
    advantage (composeHetFamily hetPairOuter encodedHetFuncs)
      (composeHetFamily hetPairOuter fun j => (hetFuncs j).toProtocol)
      (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) ∅
      (fun _ _ => do
        let _ ← ProbOracleComp.query (Sum.inl (0, some (true, 17)))
        let r ← ProbOracleComp.query (Sum.inr (Sum.inr (HetMultiNetQ.sub 1 (.inr ()))))
        pure (match r with
          | .inr rnet => checkSess1Back18 rnet
          | _ => false)) 0 [] = 1 := by
  have habs :
      absorbHetMultiHybrid ∅ hetPairOuter
        (fun _ _ => do
          let _ ← ProbOracleComp.query (Sum.inl (0, some (true, 17)))
          let r ← ProbOracleComp.query (Sum.inr (Sum.inr (HetMultiNetQ.sub 1 (.inr ()))))
          pure (match r with
            | .inr rnet => checkSess1Back18 rnet
            | _ => false)) 0 [] =
        (do
          let _ ← ProbOracleComp.query (spec := SSP.depSessionSpec
            fun j => protocolSpec 2 (Option (HetSubIn j)) (HetSubOut j)
              (RoutedNetQ 2 (Option (HetSubIn j)) (HetBackQ j))
              (RoutedNetR (HetSubOut j) (HetBackR j))) ⟨0, .inl (0, some true)⟩
          let _ ← ProbOracleComp.query ⟨1, .inl (0, some 17)⟩
          let r ← ProbOracleComp.query ⟨1, .inr (.inr ())⟩
          pure (checkSess1Back18 (.inr ⟨1, r⟩)) : ProbOracleComp
            (SSP.depSessionSpec fun j => protocolSpec 2 (Option (HetSubIn j)) (HetSubOut j)
              (RoutedNetQ 2 (Option (HetSubIn j)) (HetBackQ j))
              (RoutedNetR (HetSubOut j) (HetBackR j))) Bool) := by
    have hinterp :
        liftHetMultiParty
            (NQ := fun i => RoutedNetQ 2 (Option (HetSubIn i)) (HetBackQ i))
            (NR := fun i => RoutedNetR (HetSubOut i) (HetBackR i))
            ((hetPairOuter 0 ∅).handle (.inl (0, some (true, 17))) ()) =
          (do
            let b' ← ProbOracleComp.query ⟨0, .inl (0, some true)⟩
            let k' ← ProbOracleComp.query ⟨1, .inl (0, some 17)⟩
            pure (pairOpt b' k', (() : (hetPairOuter 0 ∅).State))) := by
      dsimp only [hetPairOuter, liftHetMultiParty]
      erw [OracleComp.interpret_bind, OracleComp.interpret_query]
      dsimp only [OracleComp.sumHandler]
      refine congrArg (_ >>= ·) (funext fun b' => ?_)
      erw [OracleComp.interpret_bind, OracleComp.interpret_query]
      dsimp only [OracleComp.sumHandler]
      refine congrArg (_ >>= ·) (funext fun k' => ?_)
      erw [OracleComp.interpret_pure]
    dsimp only [absorbHetMultiHybrid, pkgAbsorbHetMultiHybrid, Machine.link, routeCorrupt, routeNet,
      pkgMultiHybridWrap, hetPairOuter]
    rw [ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query]
    simp only [StateT.run, Finset.notMem_empty, ↓reduceIte, map_bind]
    erw [hinterp]
    simp only [bind_pure_comp]
    rfl
  have hreal :
      (exec (composeHetFamily hetPairOuter encodedHetFuncs) (dummyAdversary 2 _ _) ∅
        (fun _ _ => do
          let _ ← ProbOracleComp.query (Sum.inl (0, some (true, 17)))
          let r ← ProbOracleComp.query (Sum.inr (Sum.inr (HetMultiNetQ.sub 1 (.inr ()))))
          pure (match r with
            | .inr rnet => checkSess1Back18 rnet
            | _ => false)) 0 []).eval = PMF.pure true := by
    rw [exec_composeHetFamily_dummy, habs]
    simp only [Machine.run, Machine.link, hetSessionRouter, corruptRouter, routeNet, SSP.parFinDep,
      encodedHetFuncs, StateT.run_map, Machine.runFrom_bind, Machine.runFrom_query,
      Machine.closeProgram_map, Machine.closeProgram_bind, OracleComp.pi_succ, OracleComp.pi_zero,
      ProbComp.eval_map, ProbComp.eval_bind]
    simp [StateT.run, encodedLatch, Machine.runFrom_pure, Machine.closeProgram_pure,
      ProbComp.eval_pure, checkSess1Back18]
    rfl
  have hid :
      (exec (composeHetFamily hetPairOuter fun j => (hetFuncs j).toProtocol)
        (dummyAdversary 2 _ _) ∅
        (fun _ _ => do
          let _ ← ProbOracleComp.query (Sum.inl (0, some (true, 17)))
          let r ← ProbOracleComp.query (Sum.inr (Sum.inr (HetMultiNetQ.sub 1 (.inr ()))))
          pure (match r with
            | .inr rnet => checkSess1Back18 rnet
            | _ => false)) 0 []).eval = PMF.pure false := by
    rw [exec_composeHetFamily_dummy, habs]
    simp only [Machine.run, Machine.link, hetSessionRouter, corruptRouter, routeNet, SSP.parFinDep,
      hetFuncs, latchFunc, IdealFunctionality.toProtocol, StateT.run_map, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.closeProgram_map, Machine.closeProgram_bind,
      OracleComp.pi_succ, OracleComp.pi_zero, pure_bind, ProbComp.eval_map, ProbComp.eval_bind]
    simp [StateT.run, ProbOracleComp.sample_pure, Machine.runFrom_pure, Machine.closeProgram_pure,
      ProbComp.eval_pure, checkSess1Back18]
    rfl
  rw [advantage, hreal, hid, Game.advantage_pure_false]
  simp [Game.succProbability]

/-! ### Composed upper bounds and OR-hybrid sharpness witnesses -/

open scoped NNReal in
private theorem bernoulliRat_eval_true_toNNReal {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (r : ℝ≥0) (hr : (r : ℝ) = p) : ((ProbComp.bernoulliRat p).eval true).toNNReal = r := by
  apply NNReal.eq
  rw [hr]
  exact ProbComp.toReal_eval_bernoulliRat_true_of_mem_Icc hp0 hp1

open scoped NNReal in
/-- `composeFamily_coinOutput_emulatesDummyWithin` composes nontrivial per-session rational coins
`1 / 10` and `3 / 10` into the `EmulatesDummyWithin` upper bound `1 / 10 + 3 / 10`. -/
example :
    EmulatesDummyWithin
      (composeFamily (orMultiHybrid 2) fun j : Fin 2 =>
        coinOutputProto (In := Unit) (NQ := Unit)
          (ProbComp.bernoulliRat (if j = 0 then 1 / 10 else 3 / 10)))
      (composeFamily (orMultiHybrid 2) fun _ => falseInitProto (In := Unit) (NQ := Unit))
      (Polynomial.C 2 + 1)
      (fun _ _ => (1 / 10 : ℝ≥0) + 3 / 10) := by
  have h1_10 := bernoulliRat_eval_true_toNNReal
    (by norm_num : (0 : ℚ) ≤ 1 / 10) (by norm_num) (1 / 10) (by norm_num)
  have h3_10 := bernoulliRat_eval_true_toNNReal
    (by norm_num : (0 : ℚ) ≤ 3 / 10) (by norm_num) (3 / 10) (by norm_num)
  have h := composeFamily_coinOutput_emulatesDummyWithin
    (fun j : Fin 2 => ProbComp.bernoulliRat (if j = 0 then 1 / 10 else 3 / 10))
    (fun _ => ProbComp.isQueryBounded_bernoulliRat _)
  simp only [Fin.sum_univ_two, Fin.isValue, ite_true, Fin.reduceEq, ite_false, h1_10, h3_10] at h
  exact h

open scoped NNReal in
private theorem advantage_c1_orMulti_eq
    (S : ExecAdversary 1 Unit Bool
      (MultiNetQ 3 Unit (RoutedNetQ 1 Unit Unit))
      (Unit ⊕ RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit (MultiNetQ 3 Unit (RoutedNetQ 1 Unit Unit)))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))) :
    let c1 : Fin 3 → ProbComp Bool := ![
      ProbComp.bernoulliRat (1 / 5), ProbComp.bernoulliRat (2 / 5), ProbComp.bernoulliRat 0]
    Game.advantage
        (ucDummyGame (composeFamily (orMultiHybrid 3) fun j => coinOutputProto (NQ := Unit) (c1 j))
          ⟨∅, askOnceEnv, []⟩ 0)
        (ucGame (composeFamily (orMultiHybrid 3) fun _ => falseInitProto) S
          ⟨∅, askOnceEnv, []⟩ 0) = 13 / 25 := by
  intro c1
  have h1_5 := bernoulliRat_eval_true_toNNReal
    (by norm_num : (0 : ℚ) ≤ 1 / 5) (by norm_num) (1 / 5) (by norm_num)
  have h2_5 := bernoulliRat_eval_true_toNNReal
    (by norm_num : (0 : ℚ) ≤ 2 / 5) (by norm_num) (2 / 5) (by norm_num)
  have h0 := bernoulliRat_eval_true_toNNReal
    (by norm_num : (0 : ℚ) ≤ 0) (by norm_num) 0 (by norm_num)
  have hs1 : (1 : ℝ≥0) - 1 / 5 = 4 / 5 := by
    apply NNReal.eq
    rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
    norm_num
  have hs2 : (1 : ℝ≥0) - 2 / 5 = 3 / 5 := by
    apply NNReal.eq
    rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
    norm_num
  rw [advantage_composeFamily_coinOutput_eq c1 S 0]
  simp only [c1, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [h1_5, h2_5, h0, hs1, hs2, tsub_zero]
  apply NNReal.eq
  rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
  norm_num

open scoped NNReal in
/-- `m = 3` OR sharpness (`![1 / 5, 2 / 5, 0]`), Bonferroni bracketing (`![1 / 5, 2 / 5, 1 / 5]`),
and zero-overlap exactness (`![0, 2 / 5, 0]`). -/
example
    (S : ExecAdversary 1 Unit Bool
      (MultiNetQ 3 Unit (RoutedNetQ 1 Unit Unit))
      (Unit ⊕ RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit (MultiNetQ 3 Unit (RoutedNetQ 1 Unit Unit)))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))) :
    let c1 : Fin 3 → ProbComp Bool := ![
      ProbComp.bernoulliRat (1 / 5), ProbComp.bernoulliRat (2 / 5), ProbComp.bernoulliRat 0]
    let c2 : Fin 3 → ProbComp Bool := ![
      ProbComp.bernoulliRat (1 / 5), ProbComp.bernoulliRat (2 / 5), ProbComp.bernoulliRat (1 / 5)]
    let c3 : Fin 3 → ProbComp Bool := ![
      ProbComp.bernoulliRat 0, ProbComp.bernoulliRat (2 / 5), ProbComp.bernoulliRat 0]
    Game.advantage
        (ucDummyGame (composeFamily (orMultiHybrid 3) fun j => coinOutputProto (NQ := Unit) (c1 j))
          ⟨∅, askOnceEnv, []⟩ 0)
        (ucGame (composeFamily (orMultiHybrid 3) fun _ => falseInitProto) S
          ⟨∅, askOnceEnv, []⟩ 0) = 13 / 25 ∧
      (3 / 5 : ℝ) ≤
        (Game.advantage
          (ucDummyGame (composeFamily (orMultiHybrid 3) fun j =>
              coinOutputProto (NQ := Unit) (c2 j))
            ⟨∅, askOnceEnv, []⟩ 0)
          (ucGame (composeFamily (orMultiHybrid 3) fun _ => falseInitProto) S
            ⟨∅, askOnceEnv, []⟩ 0) : ℝ) ∧
      (Game.advantage
          (ucDummyGame (composeFamily (orMultiHybrid 3) fun j =>
              coinOutputProto (NQ := Unit) (c2 j))
            ⟨∅, askOnceEnv, []⟩ 0)
          (ucGame (composeFamily (orMultiHybrid 3) fun _ => falseInitProto) S
            ⟨∅, askOnceEnv, []⟩ 0) : ℝ) ≤ 4 / 5 ∧
      Game.advantage
        (ucDummyGame (composeFamily (orMultiHybrid 3) fun j => coinOutputProto (NQ := Unit) (c3 j))
          ⟨∅, askOnceEnv, []⟩ 0)
        (ucGame (composeFamily (orMultiHybrid 3) fun _ => falseInitProto) S
          ⟨∅, askOnceEnv, []⟩ 0) = 2 / 5 := by
  let c2 : Fin 3 → ProbComp Bool := ![
    ProbComp.bernoulliRat (1 / 5), ProbComp.bernoulliRat (2 / 5), ProbComp.bernoulliRat (1 / 5)]
  let c3 : Fin 3 → ProbComp Bool := ![
    ProbComp.bernoulliRat 0, ProbComp.bernoulliRat (2 / 5), ProbComp.bernoulliRat 0]
  have h1_5 := bernoulliRat_eval_true_toNNReal
    (by norm_num : (0 : ℚ) ≤ 1 / 5) (by norm_num) (1 / 5) (by norm_num)
  have h2_5 := bernoulliRat_eval_true_toNNReal
    (by norm_num : (0 : ℚ) ≤ 2 / 5) (by norm_num) (2 / 5) (by norm_num)
  have h0 := bernoulliRat_eval_true_toNNReal
    (by norm_num : (0 : ℚ) ≤ 0) (by norm_num) 0 (by norm_num)
  have hs2 : (1 : ℝ≥0) - 2 / 5 = 3 / 5 := by
    apply NNReal.eq
    rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
    norm_num
  refine ⟨advantage_c1_orMulti_eq S, ?_, ?_, ?_⟩
  · have hb := (bonferroni_le_advantage_coinOutput c2 S 0).1
    have hioi : ∀ i : Fin 3,
        ∑ j ∈ Finset.Ioi i,
          (((c2 i).eval true).toNNReal : ℝ) * (((c2 j).eval true).toNNReal : ℝ) =
        ∑ j : Fin 3, if i < j then
          (((c2 i).eval true).toNNReal : ℝ) * (((c2 j).eval true).toNNReal : ℝ) else 0 :=
      fun i => by rw [← Finset.sum_filter]; congr 1; ext j; simp
    simp_rw [hioi] at hb
    simp only [c2, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at hb
    rw [h1_5, h2_5] at hb
    norm_num [Fin.lt_def] at hb
    exact hb
  · have hb := (bonferroni_le_advantage_coinOutput c2 S 0).2
    simp only [c2, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hb
    rw [h1_5, h2_5] at hb
    norm_num at hb
    exact hb
  · rw [advantage_composeFamily_coinOutput_eq c3 S 0]
    simp only [c3, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [h2_5, h0, hs2, tsub_zero]
    apply NNReal.eq
    rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
    norm_num

open scoped NNReal in
/-- Direct `Game.IndistinguishableWithin.not_of_lt`, `EmulatesDummyWithin`, and `EmulatesWithin`
refutations (`13 / 25 > 1 / 2`) plus heterogeneous sum-factor sharpness (`c = 1 / 2 < 1` on
`![1, 2, 0]`) via `not_composeFamily_sum_factor_lt`. -/
example
    (S : ExecAdversary 1 Unit Bool
      (MultiNetQ 3 Unit (RoutedNetQ 1 Unit Unit))
      (Unit ⊕ RoutedNetR Bool Unit)
      (RoutedNetQ 1 Unit (MultiNetQ 3 Unit (RoutedNetQ 1 Unit Unit)))
      (RoutedNetR Bool (Unit ⊕ RoutedNetR Bool Unit))) :
    let c1 : Fin 3 → ProbComp Bool := ![
      ProbComp.bernoulliRat (1 / 5), ProbComp.bernoulliRat (2 / 5), ProbComp.bernoulliRat 0]
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (composeFamily (orMultiHybrid 3) fun j => coinOutputProto (NQ := Unit) (c1 j)))
        (ucGame (composeFamily (orMultiHybrid 3) fun _ => falseInitProto) S)
        ucWithinCalls (fun _ _ => 1 / 2) ∧
      ¬ EmulatesDummyWithin
        (composeFamily (orMultiHybrid 3) fun j =>
          coinOutputProto (In := Unit) (NQ := Unit) (c1 j))
        (composeFamily (orMultiHybrid 3) fun _ => falseInitProto (In := Unit) (NQ := Unit))
        1 (fun _ _ => 1 / 2) ∧
      ¬ EmulatesWithin
        (composeFamily (orMultiHybrid 3) fun j =>
          coinOutputProto (In := Unit) (NQ := Unit) (c1 j))
        (composeFamily (orMultiHybrid 3) fun _ => falseInitProto (In := Unit) (NQ := Unit))
        1 (fun _ _ _ => 1 / 2) ∧
      ∃ N : ℕ, 0 < N ∧ (∀ j : Fin 3, (![1, 2, 0] : Fin 3 → ℚ) j / N ≤ 1) ∧
        let coin : Fin 3 → ProbComp Bool :=
          fun j => ProbComp.bernoulliRat ((![1, 2, 0] : Fin 3 → ℚ) j / N)
        let ε : Fin 3 → ℝ≥0 := fun j => ((coin j).eval true).toNNReal
        EmulatesDummyWithin
          (composeFamily (orMultiHybrid 3) fun j =>
            coinOutputProto (In := Unit) (NQ := Unit) (coin j))
          (composeFamily (orMultiHybrid 3) fun _ => falseInitProto (In := Unit) (NQ := Unit))
          (Polynomial.C 3 + 1) (fun _ _ => ∑ j : Fin 3, ε j) ∧
        ∀ S', ¬ Game.IndistinguishableWithin
          (ucDummyGame (composeFamily (orMultiHybrid 3) fun j =>
            coinOutputProto (In := Unit) (NQ := Unit) (coin j)))
          (ucGame (composeFamily (orMultiHybrid 3) fun _ =>
              falseInitProto (In := Unit) (NQ := Unit)) S')
          ucWithinCalls (fun _ _ => (1 / 2 : ℝ≥0) * ∑ j : Fin 3, ε j) := by
  have hlt1 : (1 / 2 : ℝ≥0) < 13 / 25 := by
    rw [← NNReal.coe_lt_coe]
    norm_num
  have hsharp := not_composeFamily_sum_factor_lt (m := 3) ![1, 2, 0]
    (fun j => by fin_cases j <;> norm_num) ⟨(0 : Fin 3), by norm_num⟩
    (c := 1 / 2) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Game.IndistinguishableWithin.not_of_lt 0 1 ⟨∅, askOnceEnv, []⟩
      (askOnceEnv_withinCalls 0) ?_
    rw [advantage_c1_orMulti_eq S]
    exact hlt1
  · rintro ⟨S', _, hadv⟩
    have hle :
        Game.advantage
          (ucDummyGame (composeFamily (orMultiHybrid 3) fun j =>
              coinOutputProto (In := Unit) (NQ := Unit)
                ((![ProbComp.bernoulliRat (1 / 5), ProbComp.bernoulliRat (2 / 5),
                  ProbComp.bernoulliRat 0] : Fin 3 → ProbComp Bool) j))
            ⟨∅, askOnceEnv, []⟩ 0)
          (ucGame (composeFamily (orMultiHybrid 3) fun _ =>
              falseInitProto (In := Unit) (NQ := Unit)) S'
            ⟨∅, askOnceEnv, []⟩ 0) ≤ 1 / 2 :=
      hadv ∅ askOnceEnv 1 (fun κ _ => (askOnceEnv_withinCalls κ).mono (by simp)) 0 []
    rw [advantage_c1_orMulti_eq S'] at hle
    exact not_le_of_gt hlt1 hle
  · intro h
    obtain ⟨S', _, _, _, hadv⟩ := h _ _ (dummyAdversary 1 _ _) 1 (dummyAdversary_polyBounded 1 _ _)
    have hle :
        Game.advantage
          (ucDummyGame (composeFamily (orMultiHybrid 3) fun j =>
              coinOutputProto (In := Unit) (NQ := Unit)
                ((![ProbComp.bernoulliRat (1 / 5), ProbComp.bernoulliRat (2 / 5),
                  ProbComp.bernoulliRat 0] : Fin 3 → ProbComp Bool) j))
            ⟨∅, askOnceEnv, []⟩ 0)
          (ucGame (composeFamily (orMultiHybrid 3) fun _ =>
              falseInitProto (In := Unit) (NQ := Unit)) S'
            ⟨∅, askOnceEnv, []⟩ 0) ≤ 1 / 2 :=
      hadv ∅ askOnceEnv 1 (fun κ _ => (askOnceEnv_withinCalls κ).mono (by simp)) 0 []
    rw [advantage_c1_orMulti_eq S'] at hle
    exact not_le_of_gt hlt1 hle
  · obtain ⟨N, hN, hw_le, _, hE, hnot⟩ := hsharp
    exact ⟨N, hN, hw_le, hE, hnot⟩

end CslibFrontierTests.Crypto.UCHetMultiSession

end
