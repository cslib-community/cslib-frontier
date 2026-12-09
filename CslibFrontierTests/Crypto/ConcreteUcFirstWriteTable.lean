/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Functionality.FirstWriteTableConcrete
import CslibFrontier.Crypto.Protocols.UC.ComposeStep

/-!
# Concrete UC First-Write-Wins Table Tests

Standalone client checks for
`CslibFrontier/Crypto/Protocols/UC/Functionality/FirstWriteTableConcrete.lean`:

1. **Multi-step `insertTableIfAbsent` & `insertTableAll` checks:**
   - Chains `lookup_insertTableIfAbsent_comm_of_ne`, `lookup_insertTableIfAbsent_ne`,
     `length_insertTableIfAbsent_le`, `lookup_insertTableAll_of_some`, and
     `length_insertTableAll_le` on a multi-entry colliding write log, verifying preserved bindings
     and strict deduplication (`length = 2 ≤ 5`).
2. **Non-vacuous `fwt` / `fwtBind` executions, witnessed query-budget growth & fault clauses:**
   - Honest write-read-collide trace on `FwtBindState.step`, BOTH isolated fault clauses
     (write-time overwrite and read-time contradiction on a tampered table), and
     `FwtState.maskedStep` key masking.
   - Witnessed concrete supported executions of the `2`-query attack `fwtOverwriteDistinguishAttack`
     against `fwt 2 false` (`table.length = 1 ≤ 2`) and `fwt 2 true` (`table.length = 2 ≤ 2`,
     tightness) via `fwt_table_length_le_of_isQueryBounded`.
   - Concrete `fwtBind`, `fwtBindGame_eq_pure_false`, and `fwtBind_succWithin` (`ULift.{1} ℕ`)
     yielding `0` fault probability on the same `2`-query `fwtOverwriteBindAttack` that breaks
     mutable overwrite (`fwtBind 2 true`) with probability `1` and refutes every `ε < 1` via
     `Game.SuccWithin.not_of_lt`.
3. **Key-isolation non-interference & unmasked `1`-query separation:**
   - Concrete `fwtPreloaded` check, `fwtKeyIsoGame_eq` (`PMF.pure false` on both sides), and
     `fwtKeyIso_indistinguishableWithin` (`ULift.{1} ℕ`) yielding `0` advantage for
     `fwtReadKeyAttack` when `masked = true`.
   - Exact `= 1` advantage and refutation of every `ε < 1` when `masked = false` via
     `Game.IndistinguishableWithin.not_of_lt` (`Game.WithinQueries` and arbitrary `Within`).
4. **Sharp `q ≤ 1` vs `q = 2` first-write-wins vs mutable-overwrite threshold:**
   - Concrete `1`-query writer evaluating to `PMF.pure true` under BOTH `fwt 2 false` and
     `fwt 2 true` via `fwtModeGame_oneQuery_eq`, plus `fwtMode_oneQuery_indistinguishableWithin`
     (`ULift.{1} ℕ`, advantage `0`).
   - Exact `= 1` advantage and refutation of every `ε < 1` at `q = 2` (`Game.WithinQueries` and
     arbitrary `Within`) via `fwtOverwriteDistinguishAttack` and
     `Game.IndistinguishableWithin.not_of_lt`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcFirstWriteTable

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal

/-! ### Helper for concrete backdoor evaluation in tests -/

private theorem test_closeEval_dummy_backdoor
    (F : IdealFunctionality 2 FwtQuery FwtReply FwtQuery FwtReply)
    (onBack : FwtQuery → F.State → FwtReply × F.State)
    (hBack : ∀ q s, F.onBackdoor q s = pure (onBack q s))
    (q : FwtQuery) (s : F.State) {α : Type}
    (cont : RoutedNetR FwtReply FwtReply →
      ProbOracleComp (execSpec 2 FwtQuery FwtReply (RoutedNetQ 2 FwtQuery FwtQuery)
        (RoutedNetR FwtReply FwtReply)) α) :
    Machine.closeEval ((execMachine F.toProtocol (dummyAdversary 2 _ _) 0
        ({0} : Finset (Fin 2))).runFrom (queryAdv (.inr q) >>= cont) (PUnit.unit, s)) =
      Machine.closeEval ((execMachine F.toProtocol (dummyAdversary 2 _ _) 0
        ({0} : Finset (Fin 2))).runFrom
          (cont (.inr (onBack q s).1)) (PUnit.unit, (onBack q s).2)) := by
  erw [Machine.runFrom_bind, Machine.closeEval_bind, Machine.runFrom_call]
  have hstep : Machine.closeEval
      (((execMachine F.toProtocol (dummyAdversary 2 _ _) 0 ({0} : Finset (Fin 2))).handle
        (.inr (.inr q))).run (PUnit.unit, s)) =
      PMF.pure (.inr (onBack q s).1, (PUnit.unit, (onBack q s).2)) := by
    erw [execMachine_handle_inr, Machine.closeEval_map,
      runFrom_liftNet_bind_of_pure _ _ (by
        erw [Machine.runFrom_query, corruptRouter_handle_inr_inr, StateT.run_map]
        simp only [IdealFunctionality.toProtocol, StateT.run]
        erw [hBack q s, ProbOracleComp.sample_pure, map_pure]
        rfl)]
    simp only [liftNet]
    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    rfl
  erw [hstep, PMF.pure_bind]
  rfl

/-! ### 1. Multi-step `insertTableIfAbsent` / `insertTableAll` checks -/

example :
    let t₁ := insertTableIfAbsent [] [false] [true]
    let t₂ := insertTableIfAbsent t₁ [true] [false]
    let t₂' := insertTableIfAbsent (insertTableIfAbsent [] [true] [false]) [false] [true]
    let entries := [([false], [false]), ([true], [true]), ([false], [])]
    let tFinal := insertTableAll t₂ entries
    t₂.lookup [false] = t₂'.lookup [false] ∧
    t₂.lookup [false] = some [true] ∧
    tFinal.lookup [false] = some [true] ∧
    t₂.length ≤ 2 ∧
    tFinal.length ≤ t₂.length + entries.length ∧
    tFinal.length = 2 := by
  dsimp only
  have hne : ([false] : List Bool) ≠ [true] := by decide
  have hcomm := lookup_insertTableIfAbsent_comm_of_ne [] hne [true] [false] [false]
  have hlu : (insertTableIfAbsent (insertTableIfAbsent [] [false] [true]) [true] [false]).lookup
      [false] = some [true] := by
    rw [lookup_insertTableIfAbsent_ne _ hne]
    rfl
  have hlen0 : ([] : List (List Bool × List Bool)).length = 0 := rfl
  have hlen1 := length_insertTableIfAbsent_le [] [false] [true]
  have hlen2 := length_insertTableIfAbsent_le (insertTableIfAbsent [] [false] [true]) [true] [false]
  refine ⟨hcomm, hlu, lookup_insertTableAll_of_some hlu _, by omega,
    length_insertTableAll_le _ _, by decide⟩

/-! ### 2. Non-vacuous `fwt` / `fwtBind` executions, witnessed growth & fault clauses -/

example :
    -- Honest write accepted, read returns `some [true]`, colliding write rejected, `bad = false`.
    (let p₁ := FwtBindState.step false (.write [false] [true]) {}
     let p₂ := FwtBindState.step false (.read [false]) p₁.2
     let p₃ := FwtBindState.step false (.write [false] [false]) p₂.2
     let p₄ := FwtBindState.step false (.read [false]) p₃.2
     p₁.1 = .wrote true ∧ p₂.1 = .value (some [true]) ∧
       p₃.1 = .wrote false ∧ p₄.1 = .value (some [true]) ∧ p₄.2.bad = false) ∧
    -- Boundary clause 1: mutable `write` overwrite flips `bad` from `false` to `true`.
    (let p₁ := FwtBindState.step true (.write [false] [true]) {}
     let p₂ := FwtBindState.step true (.write [false] [false]) p₁.2
     p₁.2.bad = false ∧ p₂.1 = .wrote true ∧ p₂.2.bad = true) ∧
    -- Boundary clause 2: `read` on tampered state flips `bad` from `false` to `true`.
    (let sTampered : FwtBindState :=
       { table := [([false], [false])], snapshot := [([false], [true])], bad := false }
     let p := FwtBindState.step false (.read [false]) sTampered
     p.1 = .value (some [false]) ∧ p.2.bad = true) ∧
    -- Key-isolation step masks `read kStar`, preserves `read k ≠ kStar`, rejects colliding write.
    (let s₀ : FwtState := { table := [([false], [true]), ([true], [false])] }
     (FwtState.maskedStep [false] (.read [false]) s₀).1 = .value none ∧
     (FwtState.maskedStep [false] (.read [true]) s₀).1 = .value (some [false]) ∧
     (FwtState.maskedStep [false] (.write [false] [false]) s₀).1 = .wrote false) := by
  simp [FwtBindState.step, FwtState.maskedStep, FwtState.step, insertTableIfAbsent, List.lookup]

-- Witnessed concrete executions for `fwt_table_length_le_of_isQueryBounded`:
-- `overwrite = false` ends with `table.length = 1 ≤ 2`, while `overwrite = true` hits `2 ≤ 2`.
example :
    ∃ sFalse sTrue : FwtState,
      (false, (PUnit.unit, sFalse)) ∈ (Machine.closeEval
        ((execMachine (fwt 2 false).toProtocol (dummyAdversary 2 _ _) 0
          ({0} : Finset (Fin 2))).runFrom
          (fwtOverwriteDistinguishAttack 2 [false] [true] [false] 0 [])
          (PUnit.unit, ({} : FwtState)))).support ∧
      sFalse.table.length = 1 ∧ sFalse.table.length ≤ 2 ∧
      (true, (PUnit.unit, sTrue)) ∈ (Machine.closeEval
        ((execMachine (fwt 2 true).toProtocol (dummyAdversary 2 _ _) 0
          ({0} : Finset (Fin 2))).runFrom
          (fwtOverwriteDistinguishAttack 2 [false] [true] [false] 0 [])
          (PUnit.unit, ({} : FwtState)))).support ∧
      sTrue.table.length = 2 ∧ sTrue.table.length ≤ 2 := by
  have heval : ∀ b : Bool,
      Machine.closeEval
        ((execMachine (fwt 2 b).toProtocol (dummyAdversary 2 _ _) 0
          ({0} : Finset (Fin 2))).runFrom
          (fwtOverwriteDistinguishAttack 2 [false] [true] [false] 0 [])
          (PUnit.unit, ({} : FwtState))) =
        PMF.pure (b, (PUnit.unit,
          (FwtState.step b (.write [false] [false])
            (FwtState.step b (.write [false] [true]) {}).2).2)) := by
    intro b
    dsimp only [fwtOverwriteDistinguishAttack]
    erw [test_closeEval_dummy_backdoor (fwt 2 b) (FwtState.step b) (fun _ _ => rfl)
      (.write [false] [true]) {}]
    erw [test_closeEval_dummy_backdoor (fwt 2 b) (FwtState.step b) (fun _ _ => rfl)
      (.write [false] [false])]
    erw [Machine.runFrom_pure, Machine.closeEval_pure]
    cases b
    · simp [FwtState.step, insertTableIfAbsent]
      rfl
    · simp [FwtState.step]
      rfl
  have hmemF : (false, (PUnit.unit, { table := [([false], [true])] })) ∈ (Machine.closeEval
      ((execMachine (fwt 2 false).toProtocol (dummyAdversary 2 _ _) 0
        ({0} : Finset (Fin 2))).runFrom
        (fwtOverwriteDistinguishAttack 2 [false] [true] [false] 0 [])
        (PUnit.unit, ({} : FwtState)))).support := by
    erw [heval false, PMF.mem_support_iff, PMF.pure_apply, ite_eq_left rfl]
    exact one_ne_zero
  have hmemT : (true, (PUnit.unit, { table := [([false], [false]), ([false], [true])] })) ∈
      (Machine.closeEval
        ((execMachine (fwt 2 true).toProtocol (dummyAdversary 2 _ _) 0
          ({0} : Finset (Fin 2))).runFrom
          (fwtOverwriteDistinguishAttack 2 [false] [true] [false] 0 [])
          (PUnit.unit, ({} : FwtState)))).support := by
    erw [heval true, PMF.mem_support_iff, PMF.pure_apply, ite_eq_left rfl]
    exact one_ne_zero
  have hq := fwtOverwriteDistinguishAttack_isQueryBounded 2 [false] [true] [false] 0 []
  have hleF := fwt_table_length_le_of_isQueryBounded 2 false 0 ({0} : Finset (Fin 2)) {} hq hmemF
  have hleT := fwt_table_length_le_of_isQueryBounded 2 true 0 ({0} : Finset (Fin 2)) {} hq hmemT
  exact ⟨_, _, hmemF, rfl, hleF, hmemT, rfl, hleT⟩

-- Positive `fwtBind` / `fwtBindGame_eq_pure_false` / `fwtBind_succWithin` (`0` fault prob)
-- contrasted with mutable `fwtBind 2 true` (`= 1`) on the exact same `2`-query attack.
example :
    let cfg : FwtExecInstance 2 (RoutedNetQ 2 FwtQuery FwtQuery)
        (RoutedNetR FwtReply FwtReply) :=
      ⟨dummyAdversary 2 _ _, fwtOverwriteBindAttack 2 [false] [true] [false], []⟩
    (fwtBind 2 false).onBackdoor (.write [false] [true]) {} =
      pure (FwtBindState.step false (.write [false] [true]) {}) ∧
    fwtBindGame 2 false ({0} : Finset (Fin 2)) cfg 0 = PMF.pure false ∧
    Game.succProbability (fwtBindGame 2 false ({0} : Finset (Fin 2)) cfg 0) = 0 ∧
    Game.succProbability (fwtBindGame 2 true ({0} : Finset (Fin 2)) cfg 0) = 1 := by
  let cfg : FwtExecInstance 2 (RoutedNetQ 2 FwtQuery FwtQuery)
      (RoutedNetR FwtReply FwtReply) :=
    ⟨dummyAdversary 2 _ _, fwtOverwriteBindAttack 2 [false] [true] [false], []⟩
  have hsucc : Game.SuccWithin (fwtBindGame 2 false ({0} : Finset (Fin 2)))
      (fun κ (q : ULift.{1} ℕ)
        (c : FwtExecInstance 2 (RoutedNetQ 2 FwtQuery FwtQuery)
          (RoutedNetR FwtReply FwtReply)) =>
        (c.env κ c.aux).IsQueryBounded q.down)
      (fun _ _ => 0) :=
    fwtBind_succWithin 2 ({0} : Finset (Fin 2)) _
  have hle : Game.succProbability (fwtBindGame 2 false ({0} : Finset (Fin 2)) cfg 0) ≤ 0 :=
    hsucc 0 ⟨2⟩ cfg (fwtOverwriteBindAttack_isQueryBounded 2 [false] [true] [false] 0 [])
  refine ⟨rfl, fwtBindGame_eq_pure_false 2 ({0} : Finset (Fin 2)) cfg 0,
    nonpos_iff_eq_zero.mp hle,
    succProbability_fwtOverwriteBindAttack_eq_one 2 ({0} : Finset (Fin 2)) (by decide) [] 0⟩

example {ε : ℝ≥0} (hε : ε < 1) :
    ¬ Game.SuccWithin (fwtBindGame 2 true ({0} : Finset (Fin 2)))
      (fun κ (q : ULift.{1} ℕ)
        (cfg : FwtExecInstance 2 (RoutedNetQ 2 FwtQuery FwtQuery)
          (RoutedNetR FwtReply FwtReply)) =>
        (cfg.env κ cfg.aux).IsQueryBounded q.down)
      (fun _ _ => ε) :=
  Game.SuccWithin.not_of_lt 0 ⟨2⟩
    ⟨dummyAdversary 2 _ _, fwtOverwriteBindAttack 2 [false] [true] [false], []⟩
    (fwtOverwriteBindAttack_isQueryBounded 2 [false] [true] [false] 0 [])
    (lt_of_lt_of_eq hε
      (succProbability_fwtOverwriteBindAttack_eq_one 2 ({0} : Finset (Fin 2))
        (by decide) [] 0).symm)

/-! ### 3. Key-isolation non-interference & unmasked `1`-query separation -/

-- Positive `fwtPreloaded` / `fwtKeyIsoGame_eq` / `fwtKeyIso_indistinguishableWithin` (`0` adv
-- and `PMF.pure false` evaluation on both sides) for `fwtReadKeyAttack` when `masked = true`.
example :
    (fwtPreloaded 2 true [false] [true]).onBackdoor (.read [false])
        { table := [([false], [true])] } =
      pure (.value none, { table := [([false], [true])] }) ∧
    fwtKeyIsoGame true [false] [true] [false] false ({0} : Finset (Fin 2))
        (dummyAdversary 2 _ _) [] (fwtReadKeyAttack 2 [false] [false]) 0 = PMF.pure false ∧
    fwtKeyIsoGame true [false] [true] [false] true ({0} : Finset (Fin 2))
        (dummyAdversary 2 _ _) [] (fwtReadKeyAttack 2 [false] [false]) 0 = PMF.pure false ∧
    Game.advantage
      (fwtKeyIsoGame true [false] [true] [false] false ({0} : Finset (Fin 2))
        (dummyAdversary 2 _ _) [] (fwtReadKeyAttack 2 [false] [false]) 0)
      (fwtKeyIsoGame true [false] [true] [false] true ({0} : Finset (Fin 2))
        (dummyAdversary 2 _ _) [] (fwtReadKeyAttack 2 [false] [false]) 0) = 0 := by
  have heval0 : fwtKeyIsoGame true [false] [true] [false] false ({0} : Finset (Fin 2))
      (dummyAdversary 2 _ _) [] (fwtReadKeyAttack 2 [false] [false]) 0 = PMF.pure false := by
    dsimp only [fwtKeyIsoGame, exec]
    rw [Machine.eval_run_eq_bind_closeEval]
    dsimp only [execMachine, Machine.comp, corruptRouter, fwtPreloaded,
      IdealFunctionality.toProtocol, liftAdversary, Machine.liftRight, dummyAdversary, Machine.id]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    dsimp only [fwtReadKeyAttack]
    erw [test_closeEval_dummy_backdoor (fwtPreloaded 2 true [false] [true])
      (FwtState.maskedStep [false]) (fun _ _ => rfl) (.read [false])
      { table := [([false], [true])] }]
    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    simp [FwtState.maskedStep]
  have heq := fwtKeyIsoGame_eq [false] [true] [false] ({0} : Finset (Fin 2))
    (dummyAdversary 2 _ _) [] (fwtReadKeyAttack 2 [false] [false]) 0
  have hind : Game.IndistinguishableWithin
      (fwtKeyIsoGame true [false] [true] [false] false ({0} : Finset (Fin 2))
        (dummyAdversary 2 _ _) [])
      (fwtKeyIsoGame true [false] [true] [false] true ({0} : Finset (Fin 2))
        (dummyAdversary 2 _ _) [])
      (fun κ (q : ULift.{1} ℕ) Z => (Z κ []).IsQueryBounded q.down)
      (fun _ _ => 0) :=
    fwtKeyIso_indistinguishableWithin [false] [true] [false] ({0} : Finset (Fin 2))
      (dummyAdversary 2 _ _) [] _
  have hadv := hind 0 ⟨1⟩ (fwtReadKeyAttack 2 [false] [false])
    (fwtReadKeyAttack_isQueryBounded 2 [false] [false] 0 [])
  refine ⟨by simp [fwtPreloaded, FwtState.maskedStep], heval0, heq.symm.trans heval0,
    nonpos_iff_eq_zero.mp hadv⟩

example {ε : ℝ≥0} (hε : ε < 1) :
    ¬ Game.IndistinguishableWithin
      (fwtKeyIsoGame false [false] [true] [false] false ({0} : Finset (Fin 2))
        (dummyAdversary 2 _ _) [])
      (fwtKeyIsoGame false [false] [true] [false] true ({0} : Finset (Fin 2))
        (dummyAdversary 2 _ _) [])
      Game.WithinQueries (fun _ _ => ε) :=
  Game.IndistinguishableWithin.not_of_lt 0 1 (fwtReadKeyAttack 2 [false] [false])
    (fwtReadKeyAttack_isQueryBounded 2 [false] [false] 0 [])
    (lt_of_lt_of_eq hε
      (advantage_fwtReadKeyAttack_eq_one 2 ({0} : Finset (Fin 2)) (by decide) [] 0).symm)

example {Resource : Type*} {ε : ℝ≥0} (hε : ε < 1)
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp (execSpec 2 FwtQuery FwtReply
        (RoutedNetQ 2 FwtQuery FwtQuery) (RoutedNetR FwtReply FwtReply)) Bool) → Prop)
    (r : Resource) (hw : Within 0 r (fwtReadKeyAttack 2 [false] [false])) :
    ¬ Game.IndistinguishableWithin
      (fwtKeyIsoGame false [false] [true] [false] false ({0} : Finset (Fin 2))
        (dummyAdversary 2 _ _) [])
      (fwtKeyIsoGame false [false] [true] [false] true ({0} : Finset (Fin 2))
        (dummyAdversary 2 _ _) [])
      Within (fun _ _ => ε) :=
  Game.IndistinguishableWithin.not_of_lt 0 r (fwtReadKeyAttack 2 [false] [false]) hw
    (lt_of_lt_of_eq hε
      (advantage_fwtReadKeyAttack_eq_one 2 ({0} : Finset (Fin 2)) (by decide) [] 0).symm)

/-! ### 4. Sharp `q ≤ 1` vs `q = 2` first-write-wins vs mutable-overwrite threshold -/

-- Concrete `1`-query environment evaluates to `PMF.pure true` against BOTH `fwt 2 false` and
-- `fwt 2 true` via `fwtModeGame_oneQuery_eq`, with `0` advantage via
-- `fwtMode_oneQuery_indistinguishableWithin`.
example :
    let oneWriteEnv : Environment 2 FwtQuery FwtReply (RoutedNetQ 2 FwtQuery FwtQuery)
        (RoutedNetR FwtReply FwtReply) := fun _ _ => do
      let r ← queryAdv (.inr (.write [false] [true]))
      pure (decide (r = .inr (.wrote true)))
    fwtModeGame 2 false ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [] oneWriteEnv 0 =
      PMF.pure true ∧
    fwtModeGame 2 true ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [] oneWriteEnv 0 =
      PMF.pure true ∧
    Game.advantage
      (fwtModeGame 2 false ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [] oneWriteEnv 0)
      (fwtModeGame 2 true ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [] oneWriteEnv 0) = 0 := by
  let oneWriteEnv : Environment 2 FwtQuery FwtReply (RoutedNetQ 2 FwtQuery FwtQuery)
      (RoutedNetR FwtReply FwtReply) := fun _ _ => do
    let r ← queryAdv (.inr (.write [false] [true]))
    pure (decide (r = .inr (.wrote true)))
  have hq : (oneWriteEnv 0 []).IsQueryBounded 1 :=
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
  have hevalF : fwtModeGame 2 false ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [] oneWriteEnv 0 =
      PMF.pure true := by
    dsimp only [fwtModeGame, exec]
    rw [Machine.eval_run_eq_bind_closeEval]
    dsimp only [execMachine, Machine.comp, corruptRouter, fwt, IdealFunctionality.toProtocol,
      liftAdversary, Machine.liftRight, dummyAdversary, Machine.id, oneWriteEnv]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    erw [test_closeEval_dummy_backdoor (fwt 2 false) (FwtState.step false) (fun _ _ => rfl)
      (.write [false] [true]) {}]
    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    simp [FwtState.step]
  have heq := fwtModeGame_oneQuery_eq 2 ({0} : Finset (Fin 2)) [] oneWriteEnv 0 hq
  have hind : Game.IndistinguishableWithin
      (fwtModeGame 2 false ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [])
      (fwtModeGame 2 true ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [])
      (fun κ (q : ULift.{1} ℕ) Z => q.down ≤ 1 ∧ (Z κ []).IsQueryBounded q.down)
      (fun _ _ => 0) :=
    fwtMode_oneQuery_indistinguishableWithin 2 ({0} : Finset (Fin 2)) [] _
      fun _ _ _ h => h.2.mono h.1
  have hadv := hind 0 ⟨1⟩ oneWriteEnv ⟨le_rfl, hq⟩
  refine ⟨hevalF, heq.symm.trans hevalF, nonpos_iff_eq_zero.mp hadv⟩

example {ε : ℝ≥0} (hε : ε < 1) :
    ¬ Game.IndistinguishableWithin
      (fwtModeGame 2 false ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [])
      (fwtModeGame 2 true ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [])
      Game.WithinQueries (fun _ _ => ε) :=
  Game.IndistinguishableWithin.not_of_lt 0 2
    (fwtOverwriteDistinguishAttack 2 [false] [true] [false])
    (fwtOverwriteDistinguishAttack_isQueryBounded 2 [false] [true] [false] 0 [])
    (lt_of_lt_of_eq hε
      (advantage_fwtOverwriteDistinguishAttack_eq_one 2 ({0} : Finset (Fin 2))
        [false] [true] [false] [] 0).symm)

example {Resource : Type*} {ε : ℝ≥0} (hε : ε < 1)
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp (execSpec 2 FwtQuery FwtReply
        (RoutedNetQ 2 FwtQuery FwtQuery) (RoutedNetR FwtReply FwtReply)) Bool) → Prop)
    (r : Resource) (hw : Within 0 r (fwtOverwriteDistinguishAttack 2 [false] [true] [true])) :
    ¬ Game.IndistinguishableWithin
      (fwtModeGame 2 false ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [])
      (fwtModeGame 2 true ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [])
      Within (fun _ _ => ε) :=
  Game.IndistinguishableWithin.not_of_lt 0 r
    (fwtOverwriteDistinguishAttack 2 [false] [true] [true]) hw
    (lt_of_lt_of_eq hε
      (advantage_fwtOverwriteDistinguishAttack_eq_one 2 ({0} : Finset (Fin 2))
        [false] [true] [true] [] 0).symm)

end CslibFrontierTests.Crypto.ConcreteUcFirstWriteTable
