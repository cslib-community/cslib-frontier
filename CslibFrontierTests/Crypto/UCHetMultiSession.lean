/-
Copyright (c) 2026 Jonathan Katz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Katz
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.HetMultiSession

/-! # Heterogeneous multi-session UC composition tests -/

public section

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

end CslibFrontierTests.Crypto.UCHetMultiSession
