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

Pruned `module` client checks for
`CslibFrontier/Crypto/Protocols/UC/Functionality/FirstWriteTableConcrete.lean`:
commutativity/length bounds, fault/masking clauses, `corruptRouter` table-length tightness
(`1 ≤ 2` vs `2 ≤ 2`) and mixed routing, `fwtBind` `< 1` break, masked/unmasked key isolation,
and sharp `q ≤ 1` vs `q = 2` mode separation.
-/

namespace CslibFrontierTests.Crypto.ConcreteUcFirstWriteTable

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal

-- 1. `insertTableIfAbsent` commutativity and length bound
example :
    let t₁ := insertTableIfAbsent (insertTableIfAbsent [] [false] [true]) [true] [false]
    let t₂ := insertTableIfAbsent (insertTableIfAbsent [] [true] [false]) [false] [true]
    t₁.lookup [false] = t₂.lookup [false] ∧
    (insertTableIfAbsent t₁ [false] []).lookup [true] = some [false] ∧
    t₁.length ≤ 2 := by
  have hne : ([false] : List Bool) ≠ [true] := by decide
  refine ⟨lookup_insertTableIfAbsent_comm_of_ne [] hne [true] [false] [false], ?_, ?_⟩
  · rw [lookup_insertTableIfAbsent_ne _ hne.symm, lookup_insertTableIfAbsent]
    decide
  · exact Nat.le_trans (length_insertTableIfAbsent_le _ _ _)
      (Nat.succ_le_succ (length_insertTableIfAbsent_le _ _ _))

-- 2. Fault clauses, masking, `corruptRouter` tightness, and mixed routing
example :
    (let p₁ := FwtBindState.step true (.write [false] [true]) {}
     let p₂ := FwtBindState.step true (.write [false] [false]) p₁.2
     p₁.2.bad = false ∧ p₂.1 = .wrote true ∧ p₂.2.bad = true) ∧
    (let sTampered : FwtBindState :=
       { table := [([false], [false])], snapshot := [([false], [true])], bad := false }
     let p := FwtBindState.step false (.read [false]) sTampered
     p.1 = .value (some [false]) ∧ p.2.bad = true) ∧
    (let s₀ : FwtState := { table := [([false], [true]), ([true], [false])] }
     (FwtState.maskedStep [false] (.read [false]) s₀).1 = .value none ∧
     (FwtState.maskedStep [false] (.read [true]) s₀).1 = .value (some [false]) ∧
     (FwtState.maskedStep [false] (.write [false] [false]) s₀).1 = .wrote false) := by
  simp [FwtBindState.step, FwtState.maskedStep, FwtState.step, insertTableIfAbsent, List.lookup]

example :
    let runFwt (b : Bool) :=
      Machine.closeEval
        ((corruptRouter ({0} : Finset (Fin 2)) ((fwt 2 b).toProtocol 0 {0})).runFrom
          (fwtOverwriteDistinguishAttack 2 [false] [true] [false] 0 []) {})
    ∃ sFalse sTrue : FwtState,
      (false, sFalse) ∈ (runFwt false).support ∧ sFalse.table.length = 1 ∧
      sFalse.table.length ≤ 2 ∧
      (true, sTrue) ∈ (runFwt true).support ∧ sTrue.table.length = 2 ∧
      sTrue.table.length ≤ 2 := by
  intro runFwt
  have heval (b : Bool) : runFwt b = PMF.pure (b,
      (FwtState.step b (.write [false] [false])
        (FwtState.step b (.write [false] [true]) {}).2).2) := by
    uc_norm [runFwt, fwtOverwriteDistinguishAttack, queryAdv, corruptRouter, routeNet,
      IdealFunctionality.toProtocol, fwt, StateT.run, FwtState.step, insertTableIfAbsent]
    cases b <;> simp
  have hmemF : (false, { table := [([false], [true])] }) ∈ (runFwt false).support :=
    (heval false ▸ (PMF.mem_support_pure_iff _ _).mpr rfl)
  have hmemT : (true, { table := [([false], [false]), ([false], [true])] }) ∈
      (runFwt true).support :=
    (heval true ▸ (PMF.mem_support_pure_iff _ _).mpr rfl)
  have hq := fwtOverwriteDistinguishAttack_isQueryBounded 2 [false] [true] [false] 0 []
  exact ⟨_, _, hmemF, rfl,
    fwt_table_length_le_of_isQueryBounded 2 false 0 ({0} : Finset (Fin 2)) {} hq hmemF,
    hmemT, rfl,
    fwt_table_length_le_of_isQueryBounded 2 true 0 ({0} : Finset (Fin 2)) {} hq hmemT⟩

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
  intro mixedEnv
  refine ⟨?_, fwtBindGame_eq_pure_false 2 ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [] _ 0⟩
  have hp {σ α : Type} {m : Type → Type} [Monad m] (x : α) (s : σ) :
      (pure x : StateT σ m α) s = pure (x, s) := rfl
  have hm {σ α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (f : α → β)
      (x : StateT σ m α) (s : σ) :
      (f <$> x) s = (fun p => (f p.1, p.2)) <$> StateT.run x s := StateT.run_map f x s
  rw [exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
  uc_norm [mixedEnv, queryParty, queryAdv, corruptRouter, routeNet, IdealFunctionality.toProtocol,
    fwt, StateT.run, FwtState.step, insertTableIfAbsent,
    (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2))),
    (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2))), ite_true, ite_false, hp, hm]
  simp

-- 3. Binding immutability vs. mutable overwrite break
example {ε : ℝ≥0} (hε : ε < 1) :
    Game.SuccWithin (fwtBindGame 2 false ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [])
      Game.WithinQueries (fun _ _ => 0) ∧
    ¬ Game.SuccWithin (fwtBindGame 2 true ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [])
      Game.WithinQueries (fun _ _ => ε) :=
  ⟨fwtBind_succWithin 2 ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [] _,
   Game.SuccWithin.not_of_lt 0 2 (fwtOverwriteBindAttack 2 [false] [true] [false])
     (fwtOverwriteBindAttack_isQueryBounded 2 [false] [true] [false] 0 [])
     (lt_of_lt_of_eq hε
       (succProbability_fwtOverwriteBindAttack_eq_one 2 ({0} : Finset (Fin 2))
         (by decide) [] 0).symm)⟩

-- 4. Key isolation (`masked = true`) vs. unmasked `1`-query break (`masked = false`)
example {Resource : Type*} {ε : ℝ≥0} (hε : ε < 1)
    (Within : ℕ → Resource →
      Environment 2 FwtQuery FwtReply (RoutedNetQ 2 FwtQuery FwtQuery)
        (RoutedNetR FwtReply FwtReply) → Prop)
    (r : Resource) (hw : Within 0 r (fwtReadKeyAttack 2 [false] [false])) :
    fwtKeyIsoGame true [false] [true] [false] false ({0} : Finset (Fin 2))
      (dummyAdversary 2 _ _) [] (fwtReadKeyAttack 2 [false] [false]) 0 = PMF.pure false ∧
    fwtKeyIsoGame true [false] [true] [false] true ({0} : Finset (Fin 2))
      (dummyAdversary 2 _ _) [] (fwtReadKeyAttack 2 [false] [false]) 0 = PMF.pure false ∧
    Game.IndistinguishableWithin
      (fwtKeyIsoGame true [false] [true] [false] false ({0} : Finset (Fin 2))
        (dummyAdversary 2 _ _) [])
      (fwtKeyIsoGame true [false] [true] [false] true ({0} : Finset (Fin 2))
        (dummyAdversary 2 _ _) [])
      Within (fun _ _ => 0) ∧
    ¬ Game.IndistinguishableWithin
      (fwtKeyIsoGame false [false] [true] [false] false ({0} : Finset (Fin 2))
        (dummyAdversary 2 _ _) [])
      (fwtKeyIsoGame false [false] [true] [false] true ({0} : Finset (Fin 2))
        (dummyAdversary 2 _ _) [])
      Game.WithinQueries (fun _ _ => ε) ∧
    ¬ Game.IndistinguishableWithin
      (fwtKeyIsoGame false [false] [true] [false] false ({0} : Finset (Fin 2))
        (dummyAdversary 2 _ _) [])
      (fwtKeyIsoGame false [false] [true] [false] true ({0} : Finset (Fin 2))
        (dummyAdversary 2 _ _) [])
      Within (fun _ _ => ε) := by
  have heval0 : fwtKeyIsoGame true [false] [true] [false] false ({0} : Finset (Fin 2))
      (dummyAdversary 2 _ _) [] (fwtReadKeyAttack 2 [false] [false]) 0 = PMF.pure false := by
    rw [fwtKeyIsoGame, exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
    uc_norm [fwtReadKeyAttack, queryAdv, corruptRouter, routeNet, IdealFunctionality.toProtocol,
      fwtPreloaded, StateT.run, FwtState.maskedStep]
    simp
  have hadv := lt_of_lt_of_eq hε
    (@advantage_fwtReadKeyAttack_eq_one 2 ({0} : Finset (Fin 2)) [false] [true] [false]
      (by decide) [] 0).symm
  exact ⟨heval0, (fwtKeyIsoGame_eq [false] [true] [false] ({0} : Finset (Fin 2))
      (dummyAdversary 2 _ _) [] (fwtReadKeyAttack 2 [false] [false]) 0).symm.trans heval0,
    fwtKeyIso_indistinguishableWithin [false] [true] [false] _ _ [] Within,
    Game.IndistinguishableWithin.not_of_lt 0 1 (fwtReadKeyAttack 2 [false] [false])
      (fwtReadKeyAttack_isQueryBounded 2 [false] [false] 0 []) hadv,
    Game.IndistinguishableWithin.not_of_lt 0 r (fwtReadKeyAttack 2 [false] [false]) hw hadv⟩

-- 5. Sharp `q ≤ 1` vs. `q = 2` mode threshold
example {Resource : Type*} {ε : ℝ≥0} (hε : ε < 1)
    (Within : ℕ → Resource →
      Environment 2 FwtQuery FwtReply (RoutedNetQ 2 FwtQuery FwtQuery)
        (RoutedNetR FwtReply FwtReply) → Prop)
    (r : Resource) (hw : Within 0 r (fwtOverwriteDistinguishAttack 2 [false] [true] [true])) :
    let oneWriteEnv : Environment 2 FwtQuery FwtReply (RoutedNetQ 2 FwtQuery FwtQuery)
        (RoutedNetR FwtReply FwtReply) := fun _ _ => do
      let r ← queryAdv (.inr (.write [false] [true]))
      pure (decide (r = .inr (.wrote true)))
    fwtModeGame 2 false ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [] oneWriteEnv 0 =
      PMF.pure true ∧
    fwtModeGame 2 true ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [] oneWriteEnv 0 =
      PMF.pure true ∧
    Game.IndistinguishableWithin
      (fwtModeGame 2 false ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [])
      (fwtModeGame 2 true ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [])
      (fun κ (q : ULift.{1} ℕ) Z => q.down ≤ 1 ∧ (Z κ []).IsQueryBounded q.down)
      (fun _ _ => 0) ∧
    ¬ Game.IndistinguishableWithin
      (fwtModeGame 2 false ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [])
      (fwtModeGame 2 true ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [])
      Within (fun _ _ => ε) := by
  intro oneWriteEnv
  have hq : (oneWriteEnv 0 []).IsQueryBounded 1 :=
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
  have hevalF : fwtModeGame 2 false ({0} : Finset (Fin 2)) (dummyAdversary 2 _ _) [] oneWriteEnv 0 =
      PMF.pure true := by
    rw [fwtModeGame, exec_dummyAdversary, Machine.eval_run_of_init_pure _ _ rfl]
    uc_norm [oneWriteEnv, queryAdv, corruptRouter, routeNet, IdealFunctionality.toProtocol, fwt,
      StateT.run, FwtState.step]
    simp
  exact ⟨hevalF, (fwtModeGame_oneQuery_eq 2 ({0} : Finset (Fin 2)) [] oneWriteEnv 0 hq).symm.trans
    hevalF, fwtMode_oneQuery_indistinguishableWithin 2 ({0} : Finset (Fin 2)) [] _
      fun _ _ _ h => h.2.mono h.1,
    Game.IndistinguishableWithin.not_of_lt 0 r
      (fwtOverwriteDistinguishAttack 2 [false] [true] [true]) hw
      (lt_of_lt_of_eq hε
        (advantage_fwtOverwriteDistinguishAttack_eq_one 2 ({0} : Finset (Fin 2))
          [false] [true] [true] [] 0).symm)⟩

end CslibFrontierTests.Crypto.ConcreteUcFirstWriteTable
