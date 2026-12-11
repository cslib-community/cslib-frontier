/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Functionality.FirstWriteTableConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Concrete UC First-Write-Wins Table Tests

Standalone client checks for
`CslibFrontier/Crypto/Protocols/UC/Functionality/FirstWriteTableConcrete.lean`:

1. **Multi-step `insertTableIfAbsent` & `insertTableAll` checks:**
   - Chains `lookup_insertTableIfAbsent_comm_of_ne`, `lookup_insertTableIfAbsent_ne`,
     `length_insertTableIfAbsent_le`, `lookup_insertTableAll_of_some`, and
     `length_insertTableAll_le` on a multi-entry colliding write log, verifying preserved bindings
     and strict deduplication (`length = 2 ≤ 5`).
2. **Non-vacuous `fwt` / `fwtBind` executions, party/corrupt routing, & fault clauses:**
   - Honest write-read-collide trace on `FwtBindState.step`, BOTH isolated fault clauses
     (write-time overwrite and read-time contradiction on a tampered table), and
     `FwtState.maskedStep` key masking.
   - Witnessed concrete supported executions of `fwtOverwriteDistinguishAttack` against
     `corruptRouter` (`fwt 2 false` reaches `table.length = 1 ≤ 2`; `fwt 2 true` hits `2 ≤ 2`,
     tightness) and mixed party/corrupt/backdoor queries via
     `fwt_table_length_le_of_isQueryBounded`.
   - Concrete `fwtBind`, `fwtBindGame_eq_pure_false`, and `fwtBind_succWithin` yielding `0` fault
     probability against both a party+routed-network trace and the `2`-query attack
     `fwtOverwriteBindAttack` that breaks mutable overwrite (`fwtBind 2 true`) with probability `1`
     and refutes every `ε < 1` under `Game.WithinQueries` via `Game.SuccWithin.not_of_lt`.
3. **Key-isolation non-interference & unmasked `1`-query separation:**
   - Concrete `fwtPreloaded` check, `fwtKeyIsoGame_eq` (`PMF.pure false` on both sides), and
     `fwtKeyIso_indistinguishableWithin` yielding `0` advantage for `fwtReadKeyAttack` when
     `masked = true`.
   - Exact `= 1` advantage and refutation of every `ε < 1` when `masked = false` via
     `Game.IndistinguishableWithin.not_of_lt` (`Game.WithinQueries` and arbitrary `Within`).
4. **Sharp `q ≤ 1` vs `q = 2` first-write-wins vs mutable-overwrite threshold:**
   - Concrete `1`-query writer evaluating to `PMF.pure true` under BOTH `fwt 2 false` and
     `fwt 2 true` via `fwtModeGame_oneQuery_eq`, plus `fwtMode_oneQuery_indistinguishableWithin`
     (advantage `0`).
   - Exact `= 1` advantage and refutation of every `ε < 1` at `q = 2` (`Game.WithinQueries` and
     arbitrary `Within`) via `fwtOverwriteDistinguishAttack` and
     `Game.IndistinguishableWithin.not_of_lt`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteUcFirstWriteTable

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal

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
  have hlen1 := length_insertTableIfAbsent_le [] [false] [true]
  have hlen2 := length_insertTableIfAbsent_le (insertTableIfAbsent [] [false] [true]) [true] [false]
  refine ⟨hcomm, hlu, lookup_insertTableAll_of_some hlu _,
    by simp only [List.length_nil] at hlen1; omega,
    length_insertTableAll_le _ _, by decide⟩

/-! ### 2. Non-vacuous `fwt` / `fwtBind` executions, routing & fault clauses -/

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

-- Witnessed concrete supported executions for `fwt_table_length_le_of_isQueryBounded`:
-- `overwrite = false` ends with `table.length = 1 ≤ 2`, while `overwrite = true` hits `2 ≤ 2`.
example :
    ∃ sFalse sTrue : FwtState,
      (false, sFalse) ∈ (Machine.closeEval
        ((corruptRouter ({0} : Finset (Fin 2)) ((fwt 2 false).toProtocol 0 {0})).runFrom
          (fwtOverwriteDistinguishAttack 2 [false] [true] [false] 0 []) {})).support ∧
      sFalse.table.length = 1 ∧ sFalse.table.length ≤ 2 ∧
      (true, sTrue) ∈ (Machine.closeEval
        ((corruptRouter ({0} : Finset (Fin 2)) ((fwt 2 true).toProtocol 0 {0})).runFrom
          (fwtOverwriteDistinguishAttack 2 [false] [true] [false] 0 []) {})).support ∧
      sTrue.table.length = 2 ∧ sTrue.table.length ≤ 2 := by
  have heval : ∀ b : Bool,
      Machine.closeEval
        ((corruptRouter ({0} : Finset (Fin 2)) ((fwt 2 b).toProtocol 0 {0})).runFrom
          (fwtOverwriteDistinguishAttack 2 [false] [true] [false] 0 []) {}) =
        PMF.pure (b,
          (FwtState.step b (.write [false] [false])
            (FwtState.step b (.write [false] [true]) {}).2).2) := by
    intro b
    uc_norm [fwtOverwriteDistinguishAttack, queryAdv, corruptRouter, routeNet,
      IdealFunctionality.toProtocol, fwt, StateT.run, FwtState.step, insertTableIfAbsent]
    cases b <;> simp
  have hmemF : (false, { table := [([false], [true])] }) ∈ (Machine.closeEval
      ((corruptRouter ({0} : Finset (Fin 2)) ((fwt 2 false).toProtocol 0 {0})).runFrom
        (fwtOverwriteDistinguishAttack 2 [false] [true] [false] 0 []) {})).support := by
    rw [heval false]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  have hmemT : (true, { table := [([false], [false]), ([false], [true])] }) ∈ (Machine.closeEval
      ((corruptRouter ({0} : Finset (Fin 2)) ((fwt 2 true).toProtocol 0 {0})).runFrom
        (fwtOverwriteDistinguishAttack 2 [false] [true] [false] 0 []) {})).support := by
    rw [heval true]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  have hq := fwtOverwriteDistinguishAttack_isQueryBounded 2 [false] [true] [false] 0 []
  have hleF := fwt_table_length_le_of_isQueryBounded 2 false 0 ({0} : Finset (Fin 2)) {} hq hmemF
  have hleT := fwt_table_length_le_of_isQueryBounded 2 true 0 ({0} : Finset (Fin 2)) {} hq hmemT
  exact ⟨_, _, hmemF, rfl, hleF, hmemT, rfl, hleT⟩

-- Honest party queries, adversary-ignored honest queries, and corrupted-party routed queries on
-- `fwt 2 false` and `fwtBind 2 false` under `C = {0}`.
example :
    let mixedEnv : Environment 2 FwtQuery FwtReply (RoutedNetQ 2 FwtQuery FwtQuery)
        (RoutedNetR FwtReply FwtReply) := fun _ _ => do
      let rHonest ← queryParty 1 (.write [false] [true])
      let rIgnored ← queryAdv (.inl (1, .write [false] [false]))
      let rCorrupt ← queryAdv (.inl (0, .write [false] [false]))
      let rRead ← queryParty 1 (.read [false])
      pure (decide (rHonest = some (.wrote true) ∧ rIgnored = .inl none ∧
        rCorrupt = .inl (some (.wrote false)) ∧ rRead = some (.value (some [true]))))
    (exec (fwt 2 false).toProtocol (dummyAdversary 2 _ _) ({0} : Finset (Fin 2))
      mixedEnv 0 []).eval = PMF.pure true ∧
    fwtBindGame 2 false ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [] mixedEnv 0 =
      PMF.pure false := by
  let mixedEnv : Environment 2 FwtQuery FwtReply (RoutedNetQ 2 FwtQuery FwtQuery)
      (RoutedNetR FwtReply FwtReply) := fun _ _ => do
    let rHonest ← queryParty 1 (.write [false] [true])
    let rIgnored ← queryAdv (.inl (1, .write [false] [false]))
    let rCorrupt ← queryAdv (.inl (0, .write [false] [false]))
    let rRead ← queryParty 1 (.read [false])
    pure (decide (rHonest = some (.wrote true) ∧ rIgnored = .inl none ∧
      rCorrupt = .inl (some (.wrote false)) ∧ rRead = some (.value (some [true]))))
  have hexec : (exec (fwt 2 false).toProtocol (dummyAdversary 2 _ _) ({0} : Finset (Fin 2))
      mixedEnv 0 []).eval = PMF.pure true := by
    have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
    have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
    have hst_pure : ∀ {σ : Type} {m : Type → Type} [Monad m] {α : Type} (x : α) (s : σ),
        (pure x : StateT σ m α) s = pure (x, s) := fun _ _ => rfl
    have hst_map : ∀ {σ : Type} {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
        (f : α → β) (x : StateT σ m α) (s : σ),
        (f <$> x) s = (fun p => (f p.1, p.2)) <$> StateT.run x s :=
      fun f x s => StateT.run_map f x s
    rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
    uc_norm [mixedEnv, queryParty, queryAdv, corruptRouter, routeNet,
      IdealFunctionality.toProtocol, fwt, StateT.run, FwtState.step, insertTableIfAbsent,
      h0, h1, ite_true, ite_false, hst_pure, hst_map]
    simp
  exact ⟨hexec, fwtBindGame_eq_pure_false 2 ({0} : Finset (Fin 2))
    (dummyAdversary 2 _ _) [] mixedEnv 0⟩

-- Positive `fwtBind` / `fwtBindGame_eq_pure_false` / `fwtBind_succWithin` (`0` fault prob)
-- contrasted with mutable `fwtBind 2 true` (`= 1`) on the exact same `2`-query attack.
example :
    ProbComp.eval ((fwtBind 2 false).onBackdoor (.write [false] [true]) {}) =
      PMF.pure (.wrote true,
        { table := [([false], [true])], snapshot := [([false], [true])], bad := false }) ∧
    fwtBindGame 2 false ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) []
      (fwtOverwriteBindAttack 2 [false] [true] [false]) 0 = PMF.pure false ∧
    Game.succProbability (fwtBindGame 2 false ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) []
      (fwtOverwriteBindAttack 2 [false] [true] [false]) 0) = 0 ∧
    Game.succProbability (fwtBindGame 2 true ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) []
      (fwtOverwriteBindAttack 2 [false] [true] [false]) 0) = 1 := by
  have hback : ProbComp.eval ((fwtBind 2 false).onBackdoor (.write [false] [true]) {}) =
      PMF.pure (.wrote true,
        { table := [([false], [true])], snapshot := [([false], [true])], bad := false }) := by
    uc_norm [fwtBind, FwtBindState.step, insertTableIfAbsent]
  have hsucc : Game.SuccWithin
      (fwtBindGame 2 false ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [])
      Game.WithinQueries (fun _ _ => 0) :=
    fwtBind_succWithin 2 ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [] _
  have hle : Game.succProbability (fwtBindGame 2 false ({0} : Finset (Fin 2))
      (dummyAdversary 2 _ _) [] (fwtOverwriteBindAttack 2 [false] [true] [false]) 0) ≤ 0 :=
    hsucc 0 2 (fwtOverwriteBindAttack 2 [false] [true] [false])
      (fwtOverwriteBindAttack_isQueryBounded 2 [false] [true] [false] 0 [])
  refine ⟨hback, fwtBindGame_eq_pure_false 2 ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) []
    (fwtOverwriteBindAttack 2 [false] [true] [false]) 0, nonpos_iff_eq_zero.mp hle,
    succProbability_fwtOverwriteBindAttack_eq_one 2 ({0} : Finset (Fin 2)) (by decide) [] 0⟩

example {ε : ℝ≥0} (hε : ε < 1) :
    ¬ Game.SuccWithin (fwtBindGame 2 true ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [])
      Game.WithinQueries (fun _ _ => ε) :=
  Game.SuccWithin.not_of_lt 0 2 (fwtOverwriteBindAttack 2 [false] [true] [false])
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
    rw [fwtKeyIsoGame, exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
    uc_norm [fwtReadKeyAttack, queryAdv, corruptRouter, routeNet, IdealFunctionality.toProtocol,
      fwtPreloaded, StateT.run, FwtState.maskedStep]
    simp
  have heq := fwtKeyIsoGame_eq [false] [true] [false] ({0} : Finset (Fin 2))
    (dummyAdversary 2 _ _) [] (fwtReadKeyAttack 2 [false] [false]) 0
  have hind : Game.IndistinguishableWithin
      (fwtKeyIsoGame true [false] [true] [false] false ({0} : Finset (Fin 2))
        (dummyAdversary 2 _ _) [])
      (fwtKeyIsoGame true [false] [true] [false] true ({0} : Finset (Fin 2))
        (dummyAdversary 2 _ _) [])
      Game.WithinQueries (fun _ _ => 0) :=
    fwtKeyIso_indistinguishableWithin [false] [true] [false] ({0} : Finset (Fin 2))
      (dummyAdversary 2 _ _) [] _
  have hadv := hind 0 1 (fwtReadKeyAttack 2 [false] [false])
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
      Environment 2 FwtQuery FwtReply (RoutedNetQ 2 FwtQuery FwtQuery)
        (RoutedNetR FwtReply FwtReply) → Prop)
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
    rw [fwtModeGame, exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
    uc_norm [oneWriteEnv, queryAdv, corruptRouter, routeNet, IdealFunctionality.toProtocol, fwt,
      StateT.run, FwtState.step]
    simp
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
      Environment 2 FwtQuery FwtReply (RoutedNetQ 2 FwtQuery FwtQuery)
        (RoutedNetR FwtReply FwtReply) → Prop)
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
