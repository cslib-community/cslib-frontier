/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.CommitmentSeparation

/-!
# Tests for the Global Random Oracle (`gRO`) and Global-Setup Commitment Impossibility

Behavioral checks for `GlobalRO.lean` and `CommitmentSeparation.lean`:
1. Concrete `gRO` semantics: cache hit returns the stored digest deterministically (`PMF.pure`),
   a fresh 2-bit cache miss assigns exact probability `1 / 4` to `[true, false]`, and querying the
   same key twice returns equal digests with probability `1`.
2. Boundary witness at `outLen = 0`: `zeroOutSim` achieves exact `0` advantage at `C = {1}` against
   `gCorruptReceiverEnv (roCommitGlobal saltLen) b` under `gRO (fun _ => 0)` (demonstrating that
   corrupted-receiver hiding alone cannot refute `outLen = 0`, whereas the two-sided
   Canetti–Fischlin theorem `not_gRealizes_roCommitGlobal` refutes `GRealizes` with no length
   hypothesis).
-/

namespace CslibFrontierTests.Crypto.UCGlobalRO

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open scoped NNReal ENNReal

/-! ### 1. Concrete `gRO` hit, miss, and consistency behavior -/

private theorem gRO_cache_hit_concrete :
    Machine.closeEval
        (((gRO (fun _ => 2) 0).handle [true]).run [([true], [false, true])]) =
      PMF.pure ([false, true], [([true], [false, true])]) := by
  rw [closeEval_gRO_handle, memoize_of_some _ _ _ _ (by rfl)]
  rfl

private theorem gRO_cache_miss_concrete :
    (Machine.closeEval (((gRO (fun _ => 2) 0).handle [true]).run []))
        ([true, false], [([true], [true, false])]) = (1 / 4 : ℝ≥0∞) := by
  rw [closeEval_gRO_handle, memoize_of_none _ _ _ (by rfl)]
  change ((BitString.uniformList 2).map fun v => (v, [([true], v)]))
      ([true, false], [([true], [true, false])]) = (1 / 4 : ℝ≥0∞)
  rw [PMF.map_apply, tsum_eq_single [true, false]]
  · simp only [↓reduceIte, BitString.uniformList_succ, BitString.uniformList_zero, PMF.bind_apply,
      PMF.map_apply, PMF.pure_apply, tsum_bool, Probability.PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat, List.cons.injEq, Bool.true_eq_false, false_and, true_and,
      tsum_zero, mul_zero, zero_add]
    rw [tsum_eq_single [false]]
    · simp only [↓reduceIte, List.cons.injEq, Bool.false_eq_true, false_and, true_and, tsum_zero,
        mul_zero, add_zero]
      rw [tsum_eq_single []]
      · simp only [↓reduceIte, mul_one]
        rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        norm_num
      · intro a ha; simp [ha]
    · intro a ha; simp [Ne.symm ha]
  · intro v hv
    have hne : ([true, false], [([true], [true, false])]) ≠ (v, [([true], v)]) :=
      fun h => hv (congrArg Prod.fst h).symm
    simp [hne]

private theorem gRO_two_query_consistent (outLen : ℕ → ℕ) (κ : ℕ) (q : List Bool) :
    ((gRO outLen κ).run do
      let v₁ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q
      let v₂ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q
      return decide (v₁ = v₂)).eval = PMF.pure true := by
  have hrun : (gRO outLen κ).run (do
      let v₁ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q
      let v₂ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q
      return decide (v₁ = v₂)) =
      Prod.fst <$> Machine.closeProgram ((gRO outLen κ).runFrom (do
        let v₁ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q
        let v₂ ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) q
        pure (decide (v₁ = v₂))) []) := by
    change Machine.closeProgram
      (ProbOracleComp.sample (pure ([] : List (List Bool × List Bool))) >>=
        fun s => Prod.fst <$> (gRO outLen κ).runFrom _ s) = _
    rw [ProbOracleComp.sample_pure, pure_bind, Machine.closeProgram_map]
  rw [hrun, gRO_runFrom_query_bind_query outLen κ q [] (fun v₁ v₂ => pure (decide (v₁ = v₂)))]
  simpa only [decide_true] using eval_gRO_runFrom_query_const outLen κ q [] true

private theorem pmf_eq_pure_true_of_succProbability_eq_one {μ : PMF Bool}
    (h1 : Game.succProbability μ = 1) : μ = PMF.pure true := by
  have htrue : μ true = 1 := by
    have hcoe := congrArg ((↑) : ℝ≥0 → ℝ≥0∞) h1
    simpa only [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
      ENNReal.coe_one] using hcoe
  ext x
  cases x
  · have hsum := PMF.tsum_coe μ
    rw [tsum_bool, htrue, add_comm] at hsum
    have hfalse : μ false = 0 := by
      by_contra hne
      exact (ENNReal.lt_add_right ENNReal.one_ne_top hne).ne hsum.symm
    simp [hfalse, PMF.pure_apply]
  · simp [htrue, PMF.pure_apply]

/-! ### 2. Boundary witness at `outLen = 0`: `C = {1}` is simulatable, full `GRealizes` fails -/

/-- Trivial `C = {1}` simulator for `roCommitGlobal` when `outLen = 0`: outputs `[]` as commit
digest, then reads `b` from `fcom`'s backdoor on `readOpen` and opens with `(b, [])`. -/
private def zeroOutSim :
    GlobalCommitmentSim (netSpec (List Bool) (List Bool)) (List Bool) (Bool × List Bool) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inr .readCommit => pure (.inr (.commitMsg (some [])))
      | .inr .readOpen => StateT.lift do
          let r ← ProbOracleComp.query
            (spec := netSpec (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
              (RoutedNetR CommitmentOutput (Option CommitmentOutput)) ⊕ₒ
              netSpec (List Bool) (List Bool))
            (.inl (.inr .query))
          match r with
          | .inr (some (.opened b)) => return .inr (.openMsg (some (b, [])))
          | _ => return .inr (.openMsg none)
      | .inr _ => pure (.inr .ack)
      | .inl _ => pure (.inl none) }

/-- At `outLen = 0`, `zeroOutSim` achieves exact `0` advantage at `C = {1}` against
`gCorruptReceiverEnv (roCommitGlobal saltLen) b`, showing why `C = {1}` alone cannot refute
`outLen = 0`. -/
private theorem gAdvantage_zeroOutSim_corruptReceiver_eq_zero (saltLen : ℕ → ℕ)
    (b : Bool) (κ : ℕ) (z : List Bool) :
    gAdvantage (gRO (fun _ => 0)) (roCommitGlobal saltLen).toGlobalProtocol fcom.toGlobalProtocol
        (gDummyAdversary 2 _ _ _) zeroOutSim {1}
        (gCorruptReceiverEnv (roCommitGlobal saltLen) b) κ z = 0 := by
  have hreal : (GlobalExec (gRO (fun _ => 0)) (roCommitGlobal saltLen).toGlobalProtocol
      (gDummyAdversary 2 _ _ _) {1}
      (gCorruptReceiverEnv (roCommitGlobal saltLen) b) κ z).eval = PMF.pure true := by
    rw [eval_gExec_real_gCorruptReceiverEnv]
    exact pmf_eq_pure_true_of_succProbability_eq_one
      (roCommitGlobal_perfectlyComplete saltLen (fun _ => 0) κ b)
  have hsim : gSimulatedTranscriptGame (roCommitGlobal saltLen) zeroOutSim b κ =
      (do let h' ← ProbOracleComp.query (spec := netSpec (List Bool) (List Bool)) (b :: [])
          return decide ((if h' = [] then some b else none) = some b)) := by
    let st₀ : (zeroOutSim κ {1}).State := ()
    have hcm : gSimCommit zeroOutSim κ =
        pure ((.inr (.commitMsg (some [])), st₀), false) := rfl
    have hop : gSimOpen zeroOutSim b κ st₀ false = pure (.inr (.openMsg (some (b, [])))) := rfl
    rw [gSimulatedTranscriptGame, hcm, pure_bind]
    dsimp only
    rw [hop, pure_bind]
    simp only [roCommitGlobal, bind_assoc, pure_bind]
  have hideal : (GlobalExec (gRO (fun _ => 0)) fcom.toGlobalProtocol zeroOutSim {1}
      (gCorruptReceiverEnv (roCommitGlobal saltLen) b) κ z).eval = PMF.pure true := by
    rw [gExec_fcom_gCorruptReceiverEnv_eq, hsim]
    simp only [Machine.run, Machine.link, gRO, ProbOracleComp.sample_pure, pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure, StateT.run,
      memoize_of_none _ _ [] rfl, ProbOracleComp.sample_bind, Machine.closeProgram_bind,
      Machine.closeProgram_sample, Machine.closeProgram_map, Machine.closeProgram_pure,
      bind_assoc, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleWord, BitString.uniformList_zero,
      PMF.pure_map, PMF.pure_bind, ↓reduceIte, decide_true]
  rw [gAdvantage, hreal, hideal, Game.advantage_self]

end CslibFrontierTests.Crypto.UCGlobalRO
