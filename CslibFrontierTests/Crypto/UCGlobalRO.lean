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
2. Honest completeness of `roCommitGlobal`: running `gHonestCommitEnv b` at `C = ∅` against
   `(roCommitGlobal saltLen).toGlobalProtocol` under `gRO outLen` evaluates to `PMF.pure true`,
   exercising both `commit` and `verify` against the live shared oracle.
3. Boundary witness at `outLen = 0`: `zeroOutSim` achieves exact `0` advantage at `C = {1}` against
   `gCorruptReceiverEnv (roCommitGlobal saltLen) b` under `gRO (fun _ => 0)` (demonstrating that
   corrupted-receiver hiding alone cannot separate `outLen = 0`), while
   `not_gRealizes_roCommitGlobal saltLen (fun _ => 0)` unconditionally refutes `GRealizes` via the
   two-sided Canetti–Fischlin argument.
4. Concrete quantitative witness: `not_gRealizesWithin_roCommitGlobal` rules out constant error
   `1 / 5`.
5. Arbitrary global-setup witness (`coinSetup`): `coinCommitScheme` masks `b` with `coinSetup`, is
   perfectly complete under `coinSetup`, and is refuted by
   `not_gRealizes_fcom_of_perfectlyComplete`.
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
  rw [eval_gRO_run_eq_gROFn]
  simp only [Machine.run, Machine.link, gROFn, ProbOracleComp.sample_pure, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, Machine.closeProgram_bind,
    Machine.closeProgram_map, map_bind, ProbComp.eval_bind]
  dsimp only [StateT.run]
  simp only [Machine.closeProgram_map, Machine.closeProgram_sample, ProbComp.eval_map,
    PMF.bind_map, Function.comp_def, Function.update_self, Machine.closeProgram_pure,
    ProbComp.eval_pure, PMF.pure_bind, decide_true, Machine.runFrom_pure, map_pure,
    PMF.bind_const]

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

/-! ### 2. Honest completeness of `roCommitGlobal` under live `gRO` -/

private theorem roCommitGlobal_honest_accepts (saltLen outLen : ℕ → ℕ)
    (b : Bool) (κ : ℕ) (z : List Bool) :
    (GlobalExec (gRO outLen) (roCommitGlobal saltLen).toGlobalProtocol
        (gDummyAdversary 2 _ _ _) ∅ (gHonestCommitEnv b) κ z).eval = PMF.pure true := by
  rw [eval_gExec_gHonestCommitEnv]
  exact pmf_eq_pure_true_of_succProbability_eq_one
    (roCommitGlobal_perfectlyComplete saltLen outLen κ b)

/-! ### 3. Boundary witness at `outLen = 0`: `C = {1}` is simulatable, full `GRealizes` fails -/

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
`gCorruptReceiverEnv (roCommitGlobal saltLen) b`, showing why `C = {1}` alone cannot separate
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
    rw [gExec_fcom_gCorruptReceiverEnv_eq, hsim, eval_gRO_run_eq_gROFn]
    simp only [Machine.run, Machine.link, gROFn, ProbOracleComp.sample_pure, pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query, Machine.closeProgram_bind,
      Machine.closeProgram_map, map_bind, ProbComp.eval_bind]
    dsimp only [StateT.run]
    simp only [Machine.closeProgram_map, Machine.closeProgram_sample, ProbComp.eval_map,
      eval_sampleWord, BitString.uniformList_zero, PMF.pure_map, PMF.pure_bind, ↓reduceIte,
      decide_true, Machine.runFrom_pure, Machine.closeProgram_pure, map_pure, ProbComp.eval_pure]
  rw [gAdvantage, hreal, hideal, Game.advantage_self]

/-- Yet at `outLen = 0`, `not_gRealizes_roCommitGlobal` still refutes `GRealizes` unconditionally
via the two-sided Canetti–Fischlin equivocation argument. -/
private theorem not_gRealizes_roCommitGlobal_zero_outLen (saltLen : ℕ → ℕ) :
    ¬ GRealizes (gRO (fun _ => 0)) (roCommitGlobal saltLen).toGlobalProtocol fcom :=
  not_gRealizes_roCommitGlobal saltLen (fun _ => 0)

/-! ### 4. Concrete quantitative witness -/

private theorem not_gRealizesWithin_roCommitGlobal_one_fifth (saltLen outLen : ℕ → ℕ)
    (g : Polynomial ℕ) (κ : ℕ) :
    ¬ GRealizesWithin (gRO outLen) (roCommitGlobal saltLen).toGlobalProtocol fcom g
        (fun _ _ _ => (1 / 5 : ℝ≥0)) :=
  not_gRealizesWithin_roCommitGlobal saltLen outLen g (fun _ _ _ => (1 / 5 : ℝ≥0)) κ
    fun _ _ => by norm_num

/-! ### 5. Non-`gRO` global setup witness (`coinSetup`) -/

/-- A one-bit commitment scheme using the shared `coinSetup` global bit: commits to `b` via
`xor b c` and verifies by re-reading `coinSetup`. -/
private def coinCommitScheme : GlobalCommitmentScheme (netSpec Unit Bool) Bool Unit where
  commit _ b := do
    let c ← ProbOracleComp.query (spec := netSpec Unit Bool) ()
    return (xor b c, ())
  verify _ h _ := do
    let c ← ProbOracleComp.query (spec := netSpec Unit Bool) ()
    return some (xor h c)

private theorem coinCommitScheme_perfectlyComplete :
    coinCommitScheme.PerfectlyComplete coinSetup := fun κ b => by
  have hgame : coinCommitScheme.acceptGame coinSetup κ b = PMF.pure true := by
    simp only [GlobalCommitmentScheme.acceptGame, coinCommitScheme, coinSetup, Machine.run,
      Machine.link, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure,
      Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_pure,
      map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      PMF.bind_map, Function.comp_def]
    refine (bind_congr (g := fun _ => PMF.pure true) fun r => ?_).trans (PMF.bind_const _ _)
    dsimp only [StateT.run]
    simp only [Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_bind]
    cases b <;> cases decide (r.val = 1) <;> rfl
  rw [GlobalCommitmentScheme.acceptProb, hgame]
  simp [Game.succProbability, PMF.pure_apply]

private theorem not_gRealizes_coinCommitScheme :
    ¬ GRealizes coinSetup coinCommitScheme.toGlobalProtocol fcom :=
  not_gRealizes_fcom_of_perfectlyComplete coinSetup (pV := 1)
    (fun _ _ _ => by
      rw [Polynomial.eval_one]
      exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by omega))
    coinCommitScheme_perfectlyComplete

end CslibFrontierTests.Crypto.UCGlobalRO
