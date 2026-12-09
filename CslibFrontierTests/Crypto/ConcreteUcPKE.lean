/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Functionality.PKEConcrete
import CslibFrontier.Crypto.Protocols.UC.ComposeStep

/-!
# Concrete UC Functionality Tests for `fpke`

Private non-vacuity and boundary tests for
`CslibFrontier/Crypto/Protocols/UC/Functionality/PKEConcrete.lean`.
All declarations are `private` so nothing is exported.
-/

set_option linter.privateModule false

namespace Cslib.Crypto.Protocols.UC.Tests.ConcreteUcPKE

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped NNReal

private def bitLenValid (κ : ℕ) (m : List Bool) : Bool := decide (m.length = κ)

private def zeroMask (_ : ℕ) (m : List Bool) : List Bool := List.replicate m.length false

private theorem closeEval_query_pure {ι α : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) {q : ι} {s : M.State} {v : E q × M.State}
    (h : (M.handle q).run s = pure v) (cont : E q → ProbOracleComp E α) :
    Machine.closeEval (M.runFrom (ProbOracleComp.query q >>= cont) s) =
      Machine.closeEval (M.runFrom (cont v.1) v.2) :=
  Machine.closeEval_runFrom_query_pure M q s v.1 v.2 cont (congrArg Machine.closeEval h)

private def fpkeBackStep (dummy : ℕ → List Bool → List Bool) (q : PKEBackQ) (s : PKEState) :
    PKEBackR × PKEState :=
  match q with
  | .readPending0 =>
    match s.pending0 with
    | none => (.pending0 none, s)
    | some .keyGen => (.pending0 (some .keyGen), s)
    | some (.decrypt c) =>
      if !s.decryptorCorrupt && (s.table.lookup c).isSome then
        (.pending0 (some .decryptRecorded), s)
      else (.pending0 (some (.decrypt c)), s)
  | .readPending1 =>
    match s.pending1 with
    | none => (.pending1 none, s)
    | some (pk', m) =>
      if !s.decryptorCorrupt && s.pk == some pk' then
        (.pending1 (some (pk', dummy s.secParam m)), s)
      else (.pending1 (some (pk', m)), s)
  | .deliverKeyGen pk =>
    if s.pk.isNone && s.pending0 == some .keyGen then
      (.ack, { s with pk := some pk, pending0 := none, ready0 := some (.publicKey pk) })
    else (.ack, s)
  | .deliverEncrypt c =>
    match s.pending1 with
    | none => (.ack, s)
    | some (pk', m) =>
      let tbl' := if !s.decryptorCorrupt && s.pk == some pk'
                  then insertTableIfAbsent s.table c m else s.table
      (.ack, { s with pending1 := none, ready1 := some (.ciphertext c), table := tbl' })
  | .deliverDecrypt m? =>
    match s.pending0 with
    | some (.decrypt c) =>
      let r0' := if !s.decryptorCorrupt && (s.table.lookup c).isSome
                 then PKEReady0.decryptTable c else PKEReady0.plaintext m?
      (.ack, { s with pending0 := none, ready0 := some r0' })
    | _ => (.ack, s)

private theorem fpke_onBackdoor_pure (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) (q : PKEBackQ) (s : PKEState) :
    ((fpke validMsg dummy).onBackdoor q).run s = pure (fpkeBackStep dummy q s) := by
  cases q with
  | readPending0 =>
    dsimp only [fpke, fpkeBackStep, StateT.run]
    rcases s.pending0 with _ | (_ | _) <;> [rfl; rfl; (dsimp only; split_ifs <;> rfl)]
  | readPending1 =>
    dsimp only [fpke, fpkeBackStep, StateT.run]
    rcases s.pending1 with _ | ⟨_, _⟩ <;> [rfl; (dsimp only; split_ifs <;> rfl)]
  | deliverKeyGen _ => dsimp only [fpke, fpkeBackStep, StateT.run]; split_ifs <;> rfl
  | deliverEncrypt _ =>
    dsimp only [fpke, fpkeBackStep, StateT.run]; rcases s.pending1 with _ | ⟨_, _⟩ <;> rfl
  | deliverDecrypt _ =>
    dsimp only [fpke, fpkeBackStep, StateT.run]; rcases s.pending0 with _ | (_ | _) <;> rfl

/-! ### Plaintext hiding with corrupt encryptor (`C = {1}`) and `0 ∉ C` tightness (`C = {0}`) -/

private theorem challengeInput_mask_poll :
    ({ secParam := 2, decryptorCorrupt := false, pk := some [], pending0 := none,
       ready0 := some (.decryptTable [true]), pending1 := none, ready1 := none,
       table := [([true], [false, true])] } : PKEState).challengeInput
      bitLenValid zeroMask false 0 .poll =
      (some (.plaintext (some [false, false])),
        { secParam := 2, decryptorCorrupt := false, pk := some [], pending0 := none,
          ready0 := some (.decryptTable [true]), pending1 := none, ready1 := none,
          table := [([true], [false, true])] }) := rfl

private theorem challenge_corrupt_encryptor_eq
    (Z : Environment 2 PKEChallengeInput PKEOutput (RoutedNetQ 2 PKEChallengeInput PKEBackQ)
      (RoutedNetR PKEOutput PKEBackR)) (κ : ℕ) (z : List Bool) :
    exec (fpkeChallenge bitLenValid zeroMask false).toProtocol (dummyAdversary 2 _ _)
      {(1 : Fin 2)} Z κ z =
      exec (fpkeChallenge bitLenValid zeroMask true).toProtocol (dummyAdversary 2 _ _)
        {(1 : Fin 2)} Z κ z :=
  exec_fpkeChallenge_eq bitLenValid zeroMask (dummyAdversary 2 _ _) (by decide) Z κ z

private theorem challenge_corrupt_encryptor_indistinguishable (z : List Bool) :
    Game.IndistinguishableWithin
      (fun Z κ => (exec (fpkeChallenge bitLenValid zeroMask false).toProtocol
        (dummyAdversary 2 _ _) {(1 : Fin 2)} Z κ z).eval)
      (fun Z κ => (exec (fpkeChallenge bitLenValid zeroMask true).toProtocol
        (dummyAdversary 2 _ _) {(1 : Fin 2)} Z κ z).eval)
      Game.WithinQueries (fun _ _ => 0) :=
  fpkeChallenge_indistinguishableWithin bitLenValid zeroMask (dummyAdversary 2 _ _) (by decide)
    Game.WithinQueries z

private def corruptDecAttack :
    Environment 2 PKEChallengeInput PKEOutput (RoutedNetQ 2 PKEChallengeInput PKEBackQ)
      (RoutedNetR PKEOutput PKEBackR) :=
  fun κ _ => do
    let _ ← queryAdv (.inl (0, .keyGen))
    let _ ← queryAdv (.inr (.deliverKeyGen []))
    let _ ← queryParty 1 (.encryptPair [] (List.replicate κ false) (List.replicate κ true))
    let r ← queryAdv (.inr .readPending1)
    pure <| decide (r = .inr (.pending1 (some ([], List.replicate κ false))))

private theorem corruptDecAttack_isQueryBounded (κ : ℕ) (z : List Bool) :
    (corruptDecAttack κ z).IsQueryBounded 4 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem eval_exec_corruptDecAttack_fpkeChallenge (b : Bool) :
    (exec (fpkeChallenge bitLenValid zeroMask b).toProtocol (dummyAdversary 2 _ _)
      {(0 : Fin 2)} corruptDecAttack 1 []).eval = PMF.pure (!b) := by
  let F := fpkeChallenge bitLenValid zeroMask b
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  dsimp only [IdealFunctionality.toProtocol, F, fpkeChallenge]
  erw [ProbComp.eval_pure, PMF.pure_bind,
    closeEval_query_pure _
      (F.corruptRouter_handle_inr_run_pure 1 {0} (fun _ _ _ => rfl)
        (fun q s => fpke_onBackdoor_pure bitLenValid zeroMask q s) _ _),
    closeEval_query_pure _
      (F.corruptRouter_handle_inr_run_pure 1 {0} (fun _ _ _ => rfl)
        (fun q s => fpke_onBackdoor_pure bitLenValid zeroMask q s) _ _),
    closeEval_query_pure _
      (F.corruptRouter_handle_inl_run_pure 1 {0} (fun _ _ _ => rfl) _ _ _),
    closeEval_query_pure _
      (F.corruptRouter_handle_inr_run_pure 1 {0} (fun _ _ _ => rfl)
        (fun q s => fpke_onBackdoor_pure bitLenValid zeroMask q s) _ _),
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  cases b <;> simp [F, fpkeChallenge, PKEState.challengeInput, fpkeBackStep,
    routedPure_inl, routedPure_inr, bitLenValid, zeroMask]

private theorem not_fpkeChallenge_corrupt_decryptor_indistinguishable :
    ¬ Game.IndistinguishableWithin
        (fun Z κ => (exec (fpkeChallenge bitLenValid zeroMask false).toProtocol
          (dummyAdversary 2 _ _) {(0 : Fin 2)} Z κ []).eval)
        (fun Z κ => (exec (fpkeChallenge bitLenValid zeroMask true).toProtocol
          (dummyAdversary 2 _ _) {(0 : Fin 2)} Z κ []).eval)
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hadv :
      advantage (fpkeChallenge bitLenValid zeroMask false).toProtocol
        (fpkeChallenge bitLenValid zeroMask true).toProtocol
        (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) {(0 : Fin 2)} corruptDecAttack 1 [] = 1 := by
    rw [advantage, eval_exec_corruptDecAttack_fpkeChallenge false,
      eval_exec_corruptDecAttack_fpkeChallenge true]
    simp [Game.advantage, Game.succProbability]
  exact Game.IndistinguishableWithin.not_of_lt 1 4 corruptDecAttack
    (corruptDecAttack_isQueryBounded 1 []) (lt_of_lt_of_eq (by norm_num) hadv.symm)

/-! ### Sharpness of `fpkeLeakyChallenge` / `pkeConfAttack` and `κ = 0` boundary -/

private theorem pkeConfAttack_kappa_zero_advantage :
    advantage (fpkeLeakyChallenge bitLenValid zeroMask false).toProtocol
      (fpkeLeakyChallenge bitLenValid zeroMask true).toProtocol
      (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) ∅ pkeConfAttack 0 [] = 0 := by
  rw [advantage,
    eval_exec_pkeConfAttack_fpkeLeaky (validMsg := bitLenValid) (dummy := zeroMask) rfl rfl rfl,
    eval_exec_pkeConfAttack_fpkeLeaky (validMsg := bitLenValid) (dummy := zeroMask) rfl rfl rfl]
  simp [Game.advantage, Game.succProbability]

private theorem pkeConfAttack_kappa_one_advantage :
    advantage (fpkeLeakyChallenge bitLenValid zeroMask false).toProtocol
      (fpkeLeakyChallenge bitLenValid zeroMask true).toProtocol
      (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) ∅ pkeConfAttack 1 [] = 1 :=
  advantage_pkeConfAttack_fpkeLeaky (validMsg := bitLenValid) (dummy := zeroMask) (by decide)
    (by decide) (by decide) rfl []

private theorem not_fpkeLeaky_withinQueries_indistinguishable :
    ¬ Game.IndistinguishableWithin
        (fun Z κ => (exec (fpkeLeakyChallenge bitLenValid zeroMask false).toProtocol
          (dummyAdversary 2 _ _) ∅ Z κ []).eval)
        (fun Z κ => (exec (fpkeLeakyChallenge bitLenValid zeroMask true).toProtocol
          (dummyAdversary 2 _ _) ∅ Z κ []).eval)
        Game.WithinQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  Game.IndistinguishableWithin.not_of_lt 1 4 pkeConfAttack (pkeConfAttack_isQueryBounded 1 [])
    (lt_of_lt_of_eq (by norm_num) pkeConfAttack_kappa_one_advantage.symm)

/-! ### Table immutability (`C = {1}`), `fpke_decCorrect_succWithin`, and non-vacuity witness -/

private theorem table_lookup_preserved_corrupt_encryptor :
    let A := dummyAdversary 2 (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR)
    let sA : (liftAdversary (A 1 {(1 : Fin 2)})).State := by
      dsimp [liftAdversary, Machine.liftRight, dummyAdversary, Machine.id]; exact PUnit.unit
    let st₀ : (execMachine (fpke bitLenValid zeroMask).toProtocol A 1 {(1 : Fin 2)}).State :=
      (sA, (⟨1, false, some [], none, none, none, none, [([false], [true])]⟩ : PKEState))
    ∀ a st₁,
      (a, st₁) ∈ (Machine.closeEval
        ((execMachine (fpke bitLenValid zeroMask).toProtocol A 1 {(1 : Fin 2)}).runFrom
          (queryParty 0 (.decrypt [false])) st₀)).support →
      st₁.2.table.lookup [false] = some [true] := by
  intro A sA st₀ a st₁ hsup
  exact execMachine_fpke_mem_support_table_lookup bitLenValid zeroMask A 1 {(1 : Fin 2)}
    [false] [true] (queryParty 0 (.decrypt [false])) st₀ rfl hsup

private def fpkeUncheckedDecrypt (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) :
    IdealFunctionality 2 PKEInput PKEOutput PKEBackQ PKEBackR where
  State := PKEState
  init := (fpke validMsg dummy).init
  onInput := (fpke validMsg dummy).onInput
  onBackdoor q s :=
    match q with
    | .deliverDecrypt m? =>
      match s.pending0 with
      | some (.decrypt _) =>
        pure (.ack, { s with pending0 := none, ready0 := some (.plaintext m?) })
      | _ => pure (.ack, s)
    | _ => (fpke validMsg dummy).onBackdoor q s

private theorem unchecked_inl_step (i : Fin 2) (x : PKEInput) (s s' : PKEState)
    (r : Option PKEOutput)
    (hstep : ((fpkeUncheckedDecrypt bitLenValid zeroMask).onInput i x).run s = pure (r, s'))
    (t t' : (corruptRouter ∅ ((fpkeUncheckedDecrypt bitLenValid zeroMask).toProtocol 1 ∅)).State)
    (ht : t = s) (ht' : t' = s') :
    ((corruptRouter ∅ ((fpkeUncheckedDecrypt bitLenValid zeroMask).toProtocol 1 ∅)).handle
      (.inl (i, x))).run t = pure (r, t') := by
  subst ht ht'
  rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty _)]
  change ProbOracleComp.sample
    (((fpkeUncheckedDecrypt bitLenValid zeroMask).onInput i x).run t) = pure (r, t')
  erw [hstep, ProbOracleComp.sample_pure]
  rfl

private theorem unchecked_inr_step (q : PKEBackQ) (s s' : PKEState) (r : PKEBackR)
    (hstep : ((fpkeUncheckedDecrypt bitLenValid zeroMask).onBackdoor q).run s = pure (r, s'))
    (t t' : (corruptRouter ∅ ((fpkeUncheckedDecrypt bitLenValid zeroMask).toProtocol 1 ∅)).State)
    (ht : t = s) (ht' : t' = s') :
    ((corruptRouter ∅ ((fpkeUncheckedDecrypt bitLenValid zeroMask).toProtocol 1 ∅)).handle
      (.inr (.inr q))).run t = pure (.inr r, t') := by
  subst ht ht'
  rw [corruptRouter_handle_inr_inr]
  erw [StateT.run_map]
  change Functor.map (Prod.map Sum.inr id) (ProbOracleComp.sample
    (((fpkeUncheckedDecrypt bitLenValid zeroMask).onBackdoor q).run t)) = pure (.inr r, t')
  erw [hstep, ProbOracleComp.sample_pure, map_pure]
  rfl

private def uncheckedDecAdv :
    PKECorrectAdv (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR) where
  deliverKeyGen _ _ := do let _ ← ProbOracleComp.query (.inr (.deliverKeyGen [])); pure ()
  chooseMsg κ _ _ := pure (List.replicate κ false)
  deliverEncrypt _ _ := do let _ ← ProbOracleComp.query (.inr (.deliverEncrypt [false])); pure ()
  deliverDecrypt _ _ _ := do
    let _ ← ProbOracleComp.query (.inr (.deliverDecrypt (some [true]))); pure ()

private theorem honest_decCorrect_succWithin :
    Game.SuccWithin
        (pkeDecCorrectGame (fpke bitLenValid zeroMask).toProtocol bitLenValid
          (dummyAdversary 2 _ _) ∅ [])
        (fun _ (_ : ULift.{1} ℕ) _ => True) (fun _ _ => 0) ∧
      (pkeDecCorrectGame (fpke bitLenValid zeroMask).toProtocol bitLenValid
        (dummyAdversary 2 _ _) ∅ [] uncheckedDecAdv 1).succProbability = 0 := by
  have hsucc := fpke_decCorrect_succWithin bitLenValid zeroMask
    (dummyAdversary 2 (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR))
    ∅ [] (fun _ (_ : ULift.{1} ℕ) _ => True)
  refine ⟨hsucc, le_antisymm (hsucc 1 (ULift.up 0) uncheckedDecAdv trivial) zero_le⟩

private theorem eval_pkeDecCorrectGame_unchecked :
    pkeDecCorrectGame (fpkeUncheckedDecrypt bitLenValid zeroMask).toProtocol bitLenValid
      (dummyAdversary 2 _ _) ∅ [] uncheckedDecAdv 1 = PMF.pure true := by
  let M := corruptRouter ∅ ((fpkeUncheckedDecrypt bitLenValid zeroMask).toProtocol 1 ∅)
  let s0 : PKEState := { secParam := 1, decryptorCorrupt := false }
  let s1 : PKEState := { s0 with pending0 := some .keyGen }
  let s2 : PKEState := { s0 with pk := some [], ready0 := some (.publicKey []) }
  let s3 : PKEState := { s2 with pending1 := some ([], [false]) }
  let s4 : PKEState :=
    { s2 with ready1 := some (.ciphertext [false]), table := [([false], [false])] }
  let s5 : PKEState := { s4 with pending0 := some (.decrypt [false]) }
  let s6 : PKEState := { s4 with ready0 := some (.plaintext (some [true])) }
  let t0 : M.State := s0; let t1 : M.State := s1; let t2 : M.State := s2
  let t3 : M.State := s3; let t4 : M.State := s4; let t5 : M.State := s5; let t6 : M.State := s6
  rw [pkeDecCorrectGame]
  simp only [execMachine, dummyAdversary, Machine.run_comp, Machine.liftRight_id, Machine.link_id]
  rw [Machine.eval_run_eq_bind_closeEval]
  have hinit : M.init.eval = PMF.pure t0 := by
    simp [M, corruptRouter, IdealFunctionality.toProtocol, fpkeUncheckedDecrypt, fpke, t0, s0]
  rw [hinit, PMF.pure_bind]
  dsimp only [pkeDecCorrectProgram, uncheckedDecAdv, queryParty, liftNet, Machine.liftRightProgram]
  erw [closeEval_query_pure M (unchecked_inl_step 0 .keyGen s0 s1 none rfl t0 t1 rfl rfl)]
  rw [OracleComp.interpret_bind]
  erw [OracleComp.interpret_query]
  dsimp only [OracleComp.sumHandler]
  rw [bind_assoc]
  erw [closeEval_query_pure M
    (unchecked_inr_step (.deliverKeyGen []) s1 s2 .ack rfl t1 t2 rfl rfl)]
  rw [OracleComp.interpret_pure, pure_bind]
  erw [closeEval_query_pure M
    (unchecked_inl_step 0 .poll s2 s2 (some (.publicKey [])) rfl t2 t2 rfl rfl)]
  dsimp only
  rw [OracleComp.interpret_pure, pure_bind, show List.replicate 1 false = [false] from rfl,
    show (!bitLenValid 1 [false]) = false from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  erw [closeEval_query_pure M
    (unchecked_inl_step 1 (.encrypt [] [false]) s2 s3 none rfl t2 t3 rfl rfl)]
  rw [OracleComp.interpret_bind]
  erw [OracleComp.interpret_query]
  dsimp only [OracleComp.sumHandler]
  rw [bind_assoc]
  erw [closeEval_query_pure M
    (unchecked_inr_step (.deliverEncrypt [false]) s3 s4 .ack rfl t3 t4 rfl rfl)]
  rw [OracleComp.interpret_pure, pure_bind]
  erw [closeEval_query_pure M
    (unchecked_inl_step 1 .poll s4 s4 (some (.ciphertext [false])) rfl t4 t4 rfl rfl)]
  dsimp only
  erw [closeEval_query_pure M
    (unchecked_inl_step 0 (.decrypt [false]) s4 s5 none rfl t4 t5 rfl rfl)]
  rw [OracleComp.interpret_bind]
  erw [OracleComp.interpret_query]
  dsimp only [OracleComp.sumHandler]
  rw [bind_assoc]
  erw [closeEval_query_pure M
    (unchecked_inr_step (.deliverDecrypt (some [true])) s5 s6 .ack rfl t5 t6 rfl rfl)]
  rw [OracleComp.interpret_pure, pure_bind]
  erw [closeEval_query_pure M
    (unchecked_inl_step 0 .poll s6 s6 (some (.plaintext (some [true]))) rfl t6 t6 rfl rfl)]
  rw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  rfl

private theorem not_unchecked_decCorrect_succWithin :
    ¬ Game.SuccWithin
        (pkeDecCorrectGame (fpkeUncheckedDecrypt bitLenValid zeroMask).toProtocol bitLenValid
          (dummyAdversary 2 _ _) ∅ [])
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hprob :
      (pkeDecCorrectGame (fpkeUncheckedDecrypt bitLenValid zeroMask).toProtocol bitLenValid
        (dummyAdversary 2 _ _) ∅ [] uncheckedDecAdv 1).succProbability = 1 := by
    rw [eval_pkeDecCorrectGame_unchecked]
    simp [Game.succProbability]
  exact Game.SuccWithin.not_of_lt 1 () uncheckedDecAdv trivial
    (lt_of_lt_of_eq (by norm_num) hprob.symm)

end Cslib.Crypto.Protocols.UC.Tests.ConcreteUcPKE
