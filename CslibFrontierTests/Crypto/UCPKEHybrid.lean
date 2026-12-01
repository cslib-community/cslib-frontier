/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Hybrid
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Tactic.PolyTime

/-!
# Tests for UCPKE Hybrid Execution, Profile Admission, and Collision Semantics

This regression suite imports `UCPKE.Hybrid` via ordinary imports and exercises:

1. **Private deterministic fixture (`idPKE`)**: used as a correctness and profile-admission witness
   (not an IND-CCA2 witness).
2. **Hybrid execution, profile admission, and first-write-wins collision**: separates real
   `pkeProtocol idPKE` and `hybridMachine idPKE 0` from `hybridMachine idPKE 1`, verifies
   non-vacuous admission of `probeEnv` at `C = ∅` via real/ideal endpoint `Computational.ReplyCap`s
   (`PKEReplyFit`, without unfolding `hybridMachine`), and checks first-write-wins ciphertext
   collision on `hybridMachine idPKE 2`.
   `(1 : ℕ).bits ≠ (2 : ℕ).bits` with identical `dummy` and `validPair = true` (plus rejection of
-/

namespace CslibFrontierTests.Crypto.UCPKEHybrid

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Private correctness and profile-admission fixture -/

private def idPKE : WordPKEScheme where
  keyGen _ := pure ([true], [true])
  encrypt _ _ m := pure m
  decrypt _ _ c := some c
  validMsg _ _ := true
  dummy _ _ := []

/-! ### 2. Multi-step hybrid check, profile admission, and collision regression -/

private abbrev ProbeEnv :=
  Environment 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)

private def probeEnv : ProbeEnv := fun _ _ => do
  let _ ← queryParty 0 .keyGen
  let _ ← queryAdv (.inr .deliver0)
  let _ ← queryParty 0 .poll
  let _ ← queryParty 1 (.encrypt [true] [true, false])
  let _ ← queryAdv (.inr .deliver1)
  let ctOut ← queryParty 1 .poll
  pure (decide (ctOut = some (.ciphertext [true, false])))

/-- Concrete execution separates real `pkeProtocol idPKE` and `hybridMachine idPKE 0` (returning
`true`) from `hybridMachine idPKE 1` (which encrypts the dummy `[]`, returning `false`). -/
example (κ : ℕ) (z : List Bool) :
    (exec (pkeProtocol idPKE) (dummyAdversary 2 _ _) ∅ probeEnv κ z).eval = PMF.pure true ∧
    ((corruptRouter ∅ (hybridMachine idPKE 0 κ ∅)).run (probeEnv κ z)).eval = PMF.pure true ∧
    ((corruptRouter ∅ (hybridMachine idPKE 1 κ ∅)).run (probeEnv κ z)).eval = PMF.pure false := by
  have hr : (exec (pkeProtocol idPKE) (dummyAdversary 2 _ _) ∅ probeEnv κ z).eval =
      PMF.pure true := by
    rw [exec_dummyAdversary]
    have hprog : (corruptRouter ∅ (pkeProtocol idPKE κ ∅)).run (probeEnv κ z) = pure true := rfl
    rw [hprog, ProbComp.eval_pure]
  have h0 : ((corruptRouter ∅ (hybridMachine idPKE 0 κ ∅)).run (probeEnv κ z)).eval =
      PMF.pure true := by
    have hprog : (corruptRouter ∅ (hybridMachine idPKE 0 κ ∅)).run (probeEnv κ z) = pure true := rfl
    rw [hprog, ProbComp.eval_pure]
  have h1 : ((corruptRouter ∅ (hybridMachine idPKE 1 κ ∅)).run (probeEnv κ z)).eval =
      PMF.pure false := by
    have hprog : (corruptRouter ∅ (hybridMachine idPKE 1 κ ∅)).run (probeEnv κ z) =
        pure false := rfl
    rw [hprog, ProbComp.eval_pure]
  exact ⟨hr, h0, h1⟩

private theorem probeEnv_isPPT : probeEnv.IsPPT pkePartyPort pkeRealNetPort := by
  have hb : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  let step (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) (e : EnvParam) :=
    ProbOracleComp.lowerWith pkeExecWire e.replyBound
      (ProbOracleComp.query (spec := execSpec 2 PKEInput PKEOutput _ _) q)
  have hStep (q) : IsOraclePPTOn (Operation := pkeExecWire.Channel) encEnvParam
      (pkeExecWire.reply q) (step q) :=
    pkeExecWire.isOraclePPTOn_lowerWith_query (query := fun _ : EnvParam => q)
      (limit := EnvParam.replyBound) (.const _) (.const _) hb
  have seq {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
      {f : EnvParam → WordOracleComp pkeExecWire.Channel α}
      {g : EnvParam → WordOracleComp pkeExecWire.Channel β}
      (hf : IsOraclePPTOn encEnvParam eA f) (hg : IsOraclePPTOn encEnvParam eB g) :
      IsOraclePPTOn encEnvParam eB (fun e => f e >>= fun _ => g e) :=
    hf.bind_with (hg.preprocess (ComputableInPolyTime.fst encEnvParam eA))
  have hPoll := (hStep (.inl (1, .poll))).map
    (show ComputableInPolyTime (fun r => decide (r = some (PKEOutput.ciphertext [true, false])))
        pkePartyPort.reply encBool from
      ComputableInPolyTime.id'.decide_eq' (.const (some (PKEOutput.ciphertext [true, false]))))
  have hAll := seq (hStep (.inl (0, .keyGen))) (seq (hStep (.inr (.inr .deliver0)))
    (seq (hStep (.inl (0, .poll))) (seq (hStep (.inl (1, .encrypt [true] [true, false])))
      (seq (hStep (.inr (.inr .deliver1))) hPoll))))
  refine hAll.congr fun e _ oracle s => congrArg (fun p => ProbOracleComp.runWith oracle p s) ?_
  simp only [step, probeEnv, queryParty, queryAdv, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query,
    map_eq_bind_pure_comp]
  rfl

private theorem repliesFitOn_pure
    {M : Machine OracleSpec.empty (execSpec 2 PKEInput PKEOutput
      (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit))}
    {State : Type} {b cap : ℕ}
    {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)}
    {sO : State} (q) (s : M.State) {r} (s' : M.State) {k : _ → ProbOracleComp _ Bool}
    (hEq : (M.handle q).run s = pure (r, s'))
    (hLen : (pkeExecWire.reply q r).length ≤ cap)
    (hk : RepliesFitOn M WordInterface.empty pkeExecWire b cap oracle (k r) s' sO) :
    RepliesFitOn M WordInterface.empty pkeExecWire b cap oracle
      (ProbOracleComp.query q >>= k) s sO :=
  .query
    (fun x hx => by
      rw [runWith_lowerWith_empty, hEq, Machine.closeEval_pure, PMF.pure_map] at hx
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hx)).1
      exact hLen)
    (fun x hx => by
      rw [runWith_lowerWith_empty, hEq, Machine.closeEval_pure, PMF.pure_map] at hx
      obtain ⟨h1, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hx)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      exact hk)

private theorem probeEnv_replyFit :
    PKEReplyFit idPKE ∅ (absorbAdversary ∅ (dummyAdversary 2 _ _) probeEnv) := by
  refine ⟨⟨fun _ => 10, .const 10, fun e State oracle sO s0 hs0 => ?_⟩,
    ⟨fun _ => 10, .const 10, fun e State oracle sO s0 hs0 => ?_⟩⟩
  · have hs0' : (s0 : RealPKEState) = ⟨none, none, none, none, none⟩ :=
      (PMF.mem_support_pure_iff _ _).mp hs0
    cases hs0'
    simp only [absorbAdversary, dummyAdversary, Machine.liftRight_id, Machine.link_id,
      probeEnv, queryParty, queryAdv]
    let s1 : RealPKEState := ⟨none, some (.keyGen ([true], [true])), none, none, none⟩
    let s2 : RealPKEState := ⟨some ([true], [true]), none, some .keyReady, none, none⟩
    let s3 : RealPKEState := { s2 with pending1 := some [true, false] }
    let s4 : RealPKEState := { s2 with ready1 := some (.ciphertext [true, false]) }
    exact repliesFitOn_pure _ _ s1 rfl (by decide)
      (repliesFitOn_pure _ _ s2 rfl (by decide)
        (repliesFitOn_pure _ _ s2 rfl (by decide)
          (repliesFitOn_pure _ _ s3 rfl (by decide)
            (repliesFitOn_pure _ _ s4 rfl (by decide)
              (repliesFitOn_pure _ _ s4 rfl (by decide) (.pure _ _ _))))))
  · let f0 : PKEState := { secParam := e.secParam, decryptorCorrupt := false }
    have hs0' : (s0 : Option (List Bool × List Bool) × PKEState) = (none, f0) := by
      have hinit : (execMachine (fpke idPKE.validMsg idPKE.dummy).toProtocol
          (pkeSim idPKE) e.secParam ∅).init.eval = PMF.pure (none, f0) := by
        simp [execMachine, Machine.comp, Machine.liftRight, corruptRouter,
          IdealFunctionality.toProtocol, fpke, liftAdversary, pkeSim, f0]
      exact (PMF.mem_support_pure_iff _ _).mp (hinit ▸ hs0)
    cases hs0'
    simp only [absorbAdversary, dummyAdversary, Machine.liftRight_id, Machine.link_id,
      probeEnv, queryParty, queryAdv]
    let s1 : Option (List Bool × List Bool) × PKEState :=
      (none, { f0 with pending0 := some .keyGen })
    let f2 : PKEState := { f0 with pk := some [true], ready0 := some (.publicKey [true]) }
    let s2 : Option (List Bool × List Bool) × PKEState := (some ([true], [true]), f2)
    let s3 : Option (List Bool × List Bool) × PKEState :=
      (some ([true], [true]), { f2 with pending1 := some ([true], [true, false]) })
    let s4 : Option (List Bool × List Bool) × PKEState :=
      (some ([true], [true]),
        { f2 with ready1 := some (.ciphertext []), table := [([], [true, false])] })
    exact repliesFitOn_pure _ _ (r := none) s1 rfl (by decide)
      (repliesFitOn_pure _ _ (r := Sum.inr ()) s2 rfl (by decide)
        (repliesFitOn_pure _ _ (r := some (.publicKey [true])) s2 rfl (by decide)
          (repliesFitOn_pure _ _ (r := none) s3 rfl (by decide)
            (repliesFitOn_pure _ _ (r := Sum.inr ()) s4 rfl (by decide)
              (repliesFitOn_pure _ _ (r := some (.ciphertext [])) s4 rfl (by decide)
                (.pure _ _ _))))))

/-- Non-vacuous admission of `dummyAdversary` and `probeEnv` at `C = ∅`. -/
example :
    (pkeSourceProfile idPKE pkeRealNetPort).Eligible pkeRealNetPort (dummyAdversary 2 _ _) ∧
    (pkeSourceProfile idPKE pkeRealNetPort).Tests pkePartyPort pkeRealNetPort
      (dummyAdversary 2 _ _) ∅ probeEnv := by
  refine ⟨⟨Adversary.isPPT_dummyAdversary 2 pkeRealNetPort, trivial⟩, probeEnv_isPPT,
    fun _ => ⟨?_, probeEnv_replyFit⟩⟩
  apply Computational.ReplyCap.of_global
  exact (Machine.isReplyBounded_id (WordInterface.net pkeRealNetPort)).liftRight

private def collisionEnv : ProbeEnv := fun _ _ => do
  let _ ← queryParty 0 .keyGen
  let _ ← queryAdv (.inr .deliver0)
  let _ ← queryParty 1 (.encrypt [true] [true])
  let _ ← queryAdv (.inr .deliver1)
  let _ ← queryParty 1 (.encrypt [true] [false, true])
  let _ ← queryAdv (.inr .deliver1)
  let _ ← queryParty 0 (.decrypt [])
  let _ ← queryAdv (.inr .deliver0)
  let decOut ← queryParty 0 .poll
  pure (decide (decOut = some (.plaintext (some [true]))))

/-- First-write-wins ciphertext collision on `hybridMachine idPKE 2`: both `[true]` and
`[false, true]` map to colliding dummy ciphertext `[]`, and decrypting `[]` returns the first
plaintext `some [true]`. -/
example (κ : ℕ) (z : List Bool) :
    ((corruptRouter ∅ (hybridMachine idPKE 2 κ ∅)).run (collisionEnv κ z)).eval =
      PMF.pure true := by
  let M := corruptRouter ∅ (hybridMachine idPKE 2 κ ∅)
  let o := fun q (t : M.State) => Machine.closeEval ((M.handle q).run t)
  have step : ∀ (q) (s : M.State) {r} (s' : M.State) {k : _ → ProbOracleComp _ Bool},
      (M.handle q).run s = pure (r, s') →
      ProbOracleComp.runWith o (ProbOracleComp.query q >>= k) s =
        ProbOracleComp.runWith o (k r) s' := by
    intro q s r s' k hq
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    dsimp only [o]
    rw [hq, Machine.closeEval_pure, PMF.pure_bind]
  change (M.run (collisionEnv κ z)).eval = PMF.pure true
  rw [Protocols.SSP.eval_run_eq_runWith]
  let s0 : M.State := ({} : HybridPKEState)
  change (PMF.pure s0).bind (fun s =>
    (ProbOracleComp.runWith o (collisionEnv κ z) s).map Prod.fst) = PMF.pure true
  rw [PMF.pure_bind]
  let s1 : M.State := ({ pending0 := some .keyGen } : HybridPKEState)
  let s2h : HybridPKEState := { keys := some ([true], [true]), ready0 := some (.publicKey [true]) }
  let s2 : M.State := s2h
  let s3 : M.State := ({ s2h with pending1 := some ([true], [true]) } : HybridPKEState)
  let s4h : HybridPKEState := { s2h with
    ready1 := some (.ciphertext []), table := [([], [true])], encCount := 1 }
  let s4 : M.State := s4h
  let s5 : M.State := ({ s4h with pending1 := some ([true], [false, true]) } : HybridPKEState)
  let s6h : HybridPKEState := { s4h with encCount := 2 }
  let s6 : M.State := s6h
  let s7 : M.State := ({ s6h with pending0 := some (.decrypt []) } : HybridPKEState)
  let s8 : M.State := ({ s6h with ready0 := some (.decryptTable []) } : HybridPKEState)
  have hrun : ProbOracleComp.runWith o (collisionEnv κ z) s0 = PMF.pure (true, s8) := by
    dsimp only [collisionEnv, queryParty, queryAdv]
    rw [step _ _ s1 rfl, step _ _ s2 rfl, step _ _ s3 rfl, step _ _ s4 rfl, step _ _ s5 rfl,
      step _ _ s6 rfl, step _ _ s7 rfl, step _ _ s8 rfl,
      step _ _ s8 (r := some (.plaintext (some [true]))) rfl]
    exact ProbOracleComp.runWith_pure o true s8
  rw [hrun, PMF.pure_map]


end CslibFrontierTests.Crypto.UCPKEHybrid
