/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Computational.MAC.MultiKey
import CslibFrontier.Crypto.Computational.MAC.VerificationQueries
import CslibFrontier.Crypto.Game.Forgery.MultiKey
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime.Init

set_option linter.privateModule false

/-!
# Tests for MAC security with verification queries

Exercises the finite (`Cslib.Crypto.vqForgeExperiment`) and computational
(`Cslib.Crypto.MACScheme.sufCmaVqGame`, `Cslib.Crypto.MACScheme.SUFCMAVq`) Attack Game 6.2,
Theorem 6.1, and Exercise 6.2 APIs through ordinary public imports (no `import all`):
* **`Q_v = 0` boundary** in both `vqForgeExperiment` and `sufCmaVqGame`.
* **Replayed signed pair `(m, t) ∈ log`** answering `[true]` without latching `won = true`.
* **Randomized multi-tag MAC witness (`not_sufCmaVq_twoTagMAC`)** showing `twoTagMAC` breaks
  `SUFCMAVq` (while also losing `eufCmaVqGame` on fresh unqueried 1-bit tags) and exercising
  `vqToSufForger` at `Q_v = 1`.
* **Malformed wrong-length queries** rejected locally with `0` PRF queries.
* **Key-indexed freshness and multi-key word reductions** (`replayAtKey`, 3-slot dyadic padding,
  weighted setup cost bound, `wordReplayAtKey`, `oneKeyWordSetup`, and `chooseWordCount`).
-/

namespace CslibFrontierTests.Crypto.MACVerificationQueries

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- Always-accepting test MAC scheme (`verify _ _ _ = true`). -/
private noncomputable def alwaysAcceptMAC : MACScheme where
  keyGen _ := pure []
  sign _ msg := pure msg
  verify _ _ _ := true
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign := by
    intro _ _ _ _ _ _ _
    rfl

/-- Randomized test MAC whose `sign` samples a uniform 1-bit tag and whose `verify` accepts every
1-bit tag. -/
private noncomputable def twoTagMAC : MACScheme where
  keyGen _ := pure []
  sign _ _ := BitString.sampleList 1
  verify _ _ tag := tag.length == 1
  keyGen_ppt := by ppt
  sign_ppt := by ppt
  verify_polyTime := by polytime
  verify_sign := by
    intro _ _ _ _ _ tag htag
    rw [BitString.eval_sampleList] at htag
    simp [BitString.length_of_mem_support_uniformList htag]

/-! ### Boundary 1: `Q_v = 0` gives winning probability `0` -/

private def finiteSignOnlyAdversary : Unit → ProbOracleComp (forgeVqSpec Bool Bool) Unit :=
  fun () => do
    let _ ← ProbOracleComp.query (spec := forgeVqSpec Bool Bool) (Sum.inl false)
    return ()

example :
    Experiment.succProbability
      (vqForgeExperiment (pure ((), ())) (Signer.ofSign fun () m => pure m)
        (fun () () _ _ => true) finiteSignOnlyAdversary) = 0 := by
  refine succProbability_vqForgeExperiment_zero _ _ _ fun () => ?_
  exact (IsVerificationQueryBounded.query_sign false).bind fun _ => .pure () 0

private def wordSignOnlyForger : VqForger :=
  fun n _ => do
    let _ ← List.take n <$> ProbOracleComp.query (false, List.replicate n false)
    return ()

example (n : ℕ) :
    Game.succProbability
      (ProbComp.eval (alwaysAcceptMAC.sufCmaVqGame wordSignOnlyForger n)) = 0 := by
  refine alwaysAcceptMAC.succProbability_sufCmaVqGame_zero ?_
  exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (IsWordVerificationQueryBounded.query_sign (List.replicate n false))).bind
    fun _ => .pure () 0

/-! ### Boundary 2: Replaying `(m, t) ∈ log` replies `[true]` without winning -/

private def replayBranchForger : VqForger :=
  fun n _ => do
    let msg := List.replicate n false
    let tag ← List.take n <$> ProbOracleComp.query (false, msg)
    let reply ← List.take 1 <$> ProbOracleComp.query (true, encProd encBits encBits (msg, tag))
    if reply == [true] then
      return ()
    else
      let _ ← List.take 1 <$> ProbOracleComp.query (true, encProd encBits encBits (msg, [true]))
      return ()

example (n : ℕ) :
    ProbComp.eval (alwaysAcceptMAC.sufCmaVqGame replayBranchForger n) = PMF.pure false := by
  simp only [MACScheme.sufCmaVqGame, alwaysAcceptMAC, replayBranchForger,
    OracleComp.interpret_bind, OracleComp.interpret_map,
    ProbOracleComp.interpret_query, StateT.run_bind, StateT.run_map,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, PMF.pure_bind, PMF.bind_map,
    Function.comp_def]
  dsimp only [MACScheme.sufCmaVqOracle, StateT.run]
  simp [List.take_of_length_le, encProd_apply, encBits_apply]
  dsimp only [pure, StateT.pure]
  simp [ProbComp.eval_pure]

/-! ### Boundary 3: Randomized multi-tag MAC and Theorem 6.1 reduction -/

private def flipSignedTagVqForger : VqForger :=
  fun n _ => do
    let msg := List.replicate n false
    let tag ← List.take 1 <$> ProbOracleComp.query (false, msg)
    let _ ← List.take 0 <$>
      ProbOracleComp.query (true, encProd encBits encBits (msg, [!tag.headD false]))
    return ()

private theorem isOraclePPT_flipSignedTagVqForger :
    IsOraclePPT (encFinEnum Unit) flipSignedTagVqForger := by
  have hsign : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool =>
        List.take 1 <$> ProbOracleComp.query (false, List.replicate p.1 false)) :=
    IsOraclePPTOn.query_take false (by polytime) (by polytime)
  have hvq : IsOraclePPTOn (encProd (encProd encUnary encBits) encBits) (encFinEnum Unit)
      (fun pair : (ℕ × List Bool) × List Bool => do
        let _ ← List.take 0 <$> ProbOracleComp.query
          (true, encProd encBits encBits (List.replicate pair.1.1 false, [!pair.2.headD false]))
        pure ()) := by
    ppt
  unfold flipSignedTagVqForger
  exact (hsign.bind_with hvq).isOraclePPT

private theorem eval_sufCmaVqGame_twoTagMAC_flipSignedTagVqForger (n : ℕ) :
    ProbComp.eval (twoTagMAC.sufCmaVqGame flipSignedTagVqForger n) = PMF.pure true := by
  simp only [MACScheme.sufCmaVqGame, twoTagMAC, flipSignedTagVqForger,
    OracleComp.interpret_bind, OracleComp.interpret_pure, OracleComp.interpret_map,
    ProbOracleComp.interpret_query, StateT.run_bind, StateT.run_pure, StateT.run_map,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, PMF.pure_bind, PMF.bind_map,
    Function.comp_def]
  dsimp only [MACScheme.sufCmaVqOracle, StateT.run]
  simp only [List.length_replicate, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, encProd_apply,
    encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append, Bool.false_or]
  have hcongr :
      PMF.bind (ProbComp.eval (BitString.sampleList 1))
        (fun tag : List Bool =>
          PMF.pure
            ((true && ([!(tag.take 1).headD false].length == 1)) &&
              !([(List.replicate n false, tag)].contains
                (List.replicate n false, [!(tag.take 1).headD false])))) =
      PMF.bind (ProbComp.eval (BitString.sampleList 1)) (fun _ => PMF.pure true) := by
    refine PMF.bind_congr_on_support _ _ _ fun tag htag => ?_
    rw [BitString.eval_sampleList] at htag
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp
      (BitString.length_of_mem_support_uniformList htag)
    cases b <;> simp
  rw [hcongr, PMF.bind_const]

/-- The same accepted verification earns no win with message freshness, whereas a fresh-message
verification credits a valid tag and rejects an invalid tag. -/
example (n : ℕ) :
    let check (tag : List Bool) : VqForger := fun _ _ => do
      let _ ← ProbOracleComp.query (true, encProd encBits encBits ([false], tag))
      return ()
    (twoTagMAC.eufCmaVqGame flipSignedTagVqForger n).eval = PMF.pure false ∧
      (twoTagMAC.eufCmaVqGame (check [true]) 1).eval = PMF.pure true ∧
      (twoTagMAC.eufCmaVqGame (check []) 1).eval = PMF.pure false := by
  refine ⟨?_, ?_⟩
  · simp only [MACScheme.eufCmaVqGame, vqForgeExperimentWithFreshness,
      ProbOracleComp.eval_runState, VqForger.toTyped, flipSignedTagVqForger, twoTagMAC, pmf_norm]
    simp [OracleComp.interpret_bind, OracleComp.interpret_map,
      ProbOracleComp.interpret_query, vqOracleWithFreshness, Signer.restrict, Signer.ofSign,
      freshMessage, encProd_apply, encBits_apply, runWith_norm, pmf_norm]
  · simp only [MACScheme.eufCmaVqGame, vqForgeExperimentWithFreshness,
      ProbOracleComp.eval_runState, VqForger.toTyped, twoTagMAC, pmf_norm]
    simp [ProbOracleComp.interpret_query,
      vqOracleWithFreshness, freshMessage, encProd_apply, encBits_apply, runWith_norm, pmf_norm]

theorem not_sufCmaVq_twoTagMAC : ¬ twoTagMAC.SUFCMAVq := by
  intro hsec
  have hneg := hsec.negligible flipSignedTagVqForger isOraclePPT_flipSignedTagVqForger
  simp only [eval_sufCmaVqGame_twoTagMAC_flipSignedTagVqForger, Game.succProbability,
    PMF.pure_apply, ite_true, ENNReal.toNNReal_one] at hneg
  exact not_negligible_const one_ne_zero hneg

private def freshOneBitVqForger : VqForger :=
  fun n _ => do
    let _ ← List.take 0 <$> ProbOracleComp.query
      (true, encProd encBits encBits (List.replicate n false, [true]))
    return ()

private theorem isOraclePPT_freshOneBitVqForger :
    IsOraclePPT (encFinEnum Unit) freshOneBitVqForger := by
  have hvq : IsOraclePPTOn (encProd encUnary encBits) (encFinEnum Unit)
      (fun p : ℕ × List Bool => do
        let _ ← List.take 0 <$> ProbOracleComp.query
          (true, encProd encBits encBits (List.replicate p.1 false, [true]))
        pure ()) := by
    ppt
  unfold freshOneBitVqForger
  exact hvq.isOraclePPT

/-- Because `twoTagMAC.verify` ignores message and key, `twoTagMAC` also fails fresh-message
`eufCmaVqGame` security with advantage `1`. -/
example :
    ¬ Game.Indistinguishable (fun adversary n => (twoTagMAC.eufCmaVqGame adversary n).eval)
        (fun _ _ => PMF.pure false) (IsOraclePPT (encFinEnum Unit)) := by
  intro hsec
  have hneg := hsec freshOneBitVqForger isOraclePPT_freshOneBitVqForger
  have heval (n : ℕ) : (twoTagMAC.eufCmaVqGame freshOneBitVqForger n).eval = PMF.pure true := by
    simp only [MACScheme.eufCmaVqGame, vqForgeExperimentWithFreshness,
      ProbOracleComp.eval_runState, VqForger.toTyped, freshOneBitVqForger, twoTagMAC, pmf_norm]
    simp [ProbOracleComp.interpret_query, vqOracleWithFreshness, freshMessage, encProd_apply,
      encBits_apply, runWith_norm, pmf_norm]
  have hadv (n : ℕ) :
      Game.advantage (twoTagMAC.eufCmaVqGame freshOneBitVqForger n).eval (PMF.pure false) = 1 := by
    simp [heval n, Game.advantage_pure_false, Game.succProbability, PMF.pure_apply]
  simp only [hadv] at hneg
  exact not_negligible_const one_ne_zero hneg

private theorem isWordVerificationQueryBounded_flipSignedTagVqForger (n : ℕ) :
    IsWordVerificationQueryBounded (flipSignedTagVqForger n []) 1 := by
  unfold flipSignedTagVqForger
  refine (((OracleComp.isCostBounded_map_iff (List.take 1) _ _).mpr
      (IsWordVerificationQueryBounded.query_sign (List.replicate n false))).bind
    fun (tag : List Bool) =>
      (((OracleComp.isCostBounded_map_iff (List.take 0) _ _).mpr
        (IsWordVerificationQueryBounded.query_verify
          (encProd encBits encBits (List.replicate n false, [!tag.headD false])))).bind
        fun _ => .pure () 0)).mono (by omega)

-- At `Q_v = 1` (`width = 0`), `twoTagMAC.vqToSufForger` wins `sufCmaGame` with probability `1`.
example (n : ℕ) :
    Game.succProbability
      (ProbComp.eval
        (twoTagMAC.sufCmaGame
          (twoTagMAC.vqToSufForger (fun _ => 1) (fun _ => 0) (fun _ => 1)
            flipSignedTagVqForger) n)) = 1 := by
  have hle := twoTagMAC.succProbability_sufCmaVqGame_le_mul (tagBound := fun _ => 1)
    (fun _ => 0) (fun _ => 1) (adversary := flipSignedTagVqForger) (n := n)
    (fun _ _ _ _ tag htag => by
      simp only [twoTagMAC, BitString.eval_sampleList] at htag
      exact (BitString.length_of_mem_support_uniformList htag).le)
    (Or.inr ⟨1, rfl⟩)
    (isWordVerificationQueryBounded_flipSignedTagVqForger n)
  rw [eval_sufCmaVqGame_twoTagMAC_flipSignedTagVqForger] at hle
  simp only [Game.succProbability, PMF.pure_apply, ite_true, ENNReal.toNNReal_one,
    Nat.cast_one, one_mul] at hle
  have hle_one :
      ((ProbComp.eval
        (twoTagMAC.sufCmaGame
          (twoTagMAC.vqToSufForger (fun _ => 1) (fun _ => 0) (fun _ => 1)
            flipSignedTagVqForger) n)) true).toNNReal ≤ 1 := by
    simpa using ENNReal.toNNReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ true)
  exact le_antisymm hle_one hle

/-! ### Boundary 4: Malformed wrong-length signing and verification queries -/

private def wrongMsgLenVqForger : VqForger :=
  fun _ _ => do
    let _ ← List.take 1 <$> ProbOracleComp.query (true, encProd encBits encBits ([], []))
    return ()

example (n : ℕ) :
    ProbComp.eval (alwaysAcceptMAC.sufCmaVqGame wrongMsgLenVqForger (n + 1)) = PMF.pure false := by
  simp only [MACScheme.sufCmaVqGame, alwaysAcceptMAC, wrongMsgLenVqForger,
    OracleComp.interpret_bind, OracleComp.interpret_pure, OracleComp.interpret_map,
    ProbOracleComp.interpret_query, StateT.run_bind, StateT.run_pure, StateT.run_map,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, PMF.pure_bind, PMF.bind_map,
    Function.comp_def]
  dsimp only [MACScheme.sufCmaVqOracle, StateT.run]
  simp [encProd_apply, encBits_apply, show undelimit [false] = [] from rfl]

private def wrongTagLenVqForger : VqForger :=
  fun _ _ => do
    let _ ← List.take 1 <$>
      ProbOracleComp.query (true, encProd encBits encBits ([false, true], [false]))
    return ()

example : (vqMacToPrfDistinguisher wrongTagLenVqForger 2 []).IsQueryBounded 0 := by
  refine isQueryBounded_vqMacToPrfDistinguisher_of_wellFormed ?_
  unfold wrongTagLenVqForger
  exact (((OracleComp.isCostBounded_map_iff (List.take 1) _ _).mpr
    (ProbOracleComp.isCostBounded_query _
      (true, encProd encBits encBits ([false, true], [false])))).bind
    fun _ => .pure () 0).mono (by decide)

/-! ### Key-indexed freshness and multi-key word reductions -/

private def replayAtKey {count : ℕ} (i : Fin (count + 1)) :
    ProbOracleComp (forgeVqSpec (Fin (count + 1) × Unit) Bool) Unit := do
  let tag ← ProbOracleComp.query (Sum.inl (0, ()))
  let _ ← ProbOracleComp.query (Sum.inr ((i, ()), tag))
  return ()

example (i : Fin 2) :
    (multiKeyVqForgeExperiment (pure ()) (fun _ _ : Unit => pure true)
      (fun _ _ tag => tag) (replayAtKey i)).eval = PMF.pure (decide (i ≠ 0)) := by
  simp only [multiKeyVqForgeExperiment, vqForgeExperimentWithFreshness, ProbComp.eval_bind,
    ProbComp.eval_map, PMF.bind_map, ProbOracleComp.eval_runState]
  simp [OracleComp.replicateFin_eq_pi, replayAtKey, vqOracleWithFreshness, Signer.ofSign, freshPair,
    runWith_norm, pmf_norm]

example :
    let A : ProbOracleComp (forgeVqSpec (Fin 3 × Unit) Bool) Unit :=
      (fun _ => ()) <$> ProbOracleComp.query (.inr ((2, ()), true))
    (vqForgeExperiment (((), ·) <$> (pure () : ProbComp Unit))
      (Signer.ofSign fun _ _ => pure true) (fun () _ _ tag => tag)
      (fun () => multiKeyVqToSingleDyadicForger (pure ()) (fun _ _ => pure true)
        (fun _ _ tag => tag) A)).eval true = (4 : ℝ≥0∞)⁻¹ := by
  intro A
  have hgame : (multiKeyVqForgeExperiment (pure ()) (fun _ _ : Unit => pure true)
      (fun _ _ tag => tag) A).eval = PMF.pure true := by
    simp only [A, multiKeyVqForgeExperiment, vqForgeExperimentWithFreshness, pmf_norm,
      ProbOracleComp.eval_runState]
    simp [OracleComp.replicateFin_eq_pi, vqOracleWithFreshness, freshPair, runWith_norm, pmf_norm]
  rw [← one_div, ENNReal.eq_div_iff (by norm_num) (by norm_num)]
  simpa only [hgame, PMF.pure_apply_self, show Probability.dyadicSize 2 = 4 by decide,
    Nat.cast_ofNat, mul_comm] using (multiKeyVqForgeExperiment_eq_mul_singleDyadic (pure ())
      (fun _ _ : Unit => pure true) (fun _ _ tag => tag) A).symm

private theorem replayAtKey_weightedBudget {count : ℕ} (slot : Fin (count + 1)) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (fun _ => 3)))
      (replayAtKey slot) 5 := by
  let cost : (Fin (count + 1) × Unit) ⊕ ((Fin (count + 1) × Unit) × Bool) → ℕ :=
    Sum.elim (fun _ => 2) (fun _ => 3)
  change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (replayAtKey slot) 5
  unfold replayAtKey
  exact (ProbOracleComp.isCostBounded_query (spec := forgeVqSpec (Fin (count + 1) × Unit) Bool)
    cost (.inl (0, ()))).bind fun tag =>
      (ProbOracleComp.isCostBounded_query cost (.inr ((slot, ()), tag))).bind fun _ => .pure () 0

private def chooseReplay (coin : Fin 2) : MultiKeyVqSetup Unit Bool :=
  if coin = 0 then ⟨0, replayAtKey 0⟩ else ⟨1, replayAtKey 1⟩

example :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (fun _ => 3)))
      (multiKeyVqToSingleForgerWithSetup (pure ()) (fun _ _ : Unit => pure true)
        (fun _ _ tag => tag) (chooseReplay <$> ProbComp.unifFin 1)) 5 := by
  apply isCostBounded_multiKeyVqToSingleForgerWithSetup
  intro choice hchoice
  rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hchoice
  obtain ⟨coin, -, rfl⟩ := hchoice
  by_cases h : coin = 0
  · rw [show chooseReplay coin = ⟨0, replayAtKey 0⟩ by simp [chooseReplay, h]]
    exact replayAtKey_weightedBudget (0 : Fin 1)
  · rw [show chooseReplay coin = ⟨1, replayAtKey 1⟩ by simp [chooseReplay, h]]
    exact replayAtKey_weightedBudget (1 : Fin 2)

example :
    (multiKeyVqForgeExperimentWithSetup (pure ()) (fun _ _ : Unit => pure true)
      (fun _ _ tag => tag) (chooseReplay <$> ProbComp.unifFin 1)).eval true = (2 : ℝ≥0∞)⁻¹ := by
  have h0 : (multiKeyVqForgeExperiment (pure ()) (fun _ _ : Unit => pure true)
      (fun _ _ tag => tag) (replayAtKey (0 : Fin 1))).eval true = 0 := by
    simp only [multiKeyVqForgeExperiment, vqForgeExperimentWithFreshness, pmf_norm,
      ProbOracleComp.eval_runState]
    simp [OracleComp.replicateFin_eq_pi, replayAtKey, vqOracleWithFreshness, Signer.ofSign,
      freshPair, runWith_norm, pmf_norm]
  have h1 : (multiKeyVqForgeExperiment (pure ()) (fun _ _ : Unit => pure true)
      (fun _ _ tag => tag) (replayAtKey (1 : Fin 2))).eval true = 1 := by
    simp only [multiKeyVqForgeExperiment, vqForgeExperimentWithFreshness, pmf_norm,
      ProbOracleComp.eval_runState]
    simp [OracleComp.replicateFin_eq_pi, replayAtKey, vqOracleWithFreshness, Signer.ofSign,
      freshPair, runWith_norm, pmf_norm]
  simp only [multiKeyVqForgeExperimentWithSetup, pmf_norm, PMF.bind_apply,
    tsum_fintype, Fin.sum_univ_two, chooseReplay]
  simp [h0, h1]

example :
    (vqForgeExperiment (((), ·) <$> (pure () : ProbComp Unit))
      (Signer.ofSign fun _ _ : Unit => pure true) (fun () _ _ tag => tag)
      (fun () => multiKeyVqToSingleForgerWithSetup (pure ()) (fun _ _ : Unit => pure true)
        (fun _ _ tag => tag)
        (pure ⟨0, do
          let _ ← ProbOracleComp.query (.inr (((0 : Fin 1), ()), true))
          return ()⟩))).eval =
      PMF.pure true := by
  have h1 : PMF.uniformOfFintype (Fin 1) = PMF.pure 0 := by
    ext x
    rw [Fin.eq_zero x]
    simp [PMF.uniformOfFintype_apply]
  simp only [multiKeyVqToSingleForgerWithSetup, multiKeyVqToSingleForger, firstWinSlotForger,
    vqForgeExperimentWithFreshness, pmf_norm, ProbOracleComp.eval_runState,
    ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_map,
    OracleComp.interpret_bind, OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure]
  simp [h1, StateT.run, OracleComp.replicateFin_eq_pi, vqOracleWithFreshness, freshPair,
    runWith_norm, pmf_norm]

example :
    (vqForgeExperiment (((), ·) <$> (pure () : ProbComp Unit))
      (Signer.ofSign fun _ _ : Unit => pure true) (fun () _ _ tag => tag)
      (fun () => multiKeyVqToSingleDyadicForger (pure ()) (fun _ _ : Unit => pure true)
        (fun _ _ tag => tag)
        (do let _ ← ProbOracleComp.query (.inr (((0 : Fin 1), ()), true)); return ()))).eval true =
      (2 : ℝ≥0∞)⁻¹ := by
  simp only [multiKeyVqToSingleDyadicForger, firstWinSlotForger, vqForgeExperimentWithFreshness,
    pmf_norm, ProbOracleComp.eval_runState, ProbOracleComp.runWith_sample_bind,
    ProbComp.eval_sampleDyadicIndex]
  have hds : Probability.dyadicSize 0 = 2 := by decide
  rw [PMF.bind_apply, tsum_fintype,
    Finset.sum_eq_single (⟨0, by omega⟩ : Fin (Probability.dyadicSize 0))]
  · simp only [PMF.uniformOfFintype_apply, hds, OracleComp.interpret_bind,
      OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure]
    simp [StateT.run, OracleComp.replicateFin_eq_pi, vqOracleWithFreshness,
      freshPair, runWith_norm, pmf_norm]
  · intro a _ ha
    have hge : ¬ (a.val < 0 + 1) := fun hlt => ha (Fin.ext (Nat.lt_one_iff.mp hlt))
    simp [hge, runWith_norm, pmf_norm]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

private def wordReplayAtKey (slot : Fin 2) : FunctionOracleComp Bool Unit := do
  let missing ← ProbOracleComp.query
    (true, encProd encUnary encBits (2, encProd encBits encBits ([], [])))
  let wrongLength ← ProbOracleComp.query
    (true, encProd encUnary encBits (0, encProd encBits encBits ([false], [])))
  let tag ← ProbOracleComp.query (false, encProd encUnary encBits (0, []))
  let replay ← ProbOracleComp.query
    (true, encProd encUnary encBits (0, encProd encBits encBits ([], tag)))
  if missing = [false] && wrongLength = [false] && replay = [true] then
    let _ ← ProbOracleComp.query
      (true, encProd encUnary encBits (slot.val, encProd encBits encBits ([], tag)))
    pure ()

example (slot : Fin 2) :
    (alwaysAcceptMAC.multiKeyVqWordGame 0 2 (wordReplayAtKey slot)).eval =
      PMF.pure (decide (slot ≠ 0)) := by
  rw [MACScheme.eval_multiKeyVqWordGame]
  simp only [multiKeyVqForgeExperiment, vqForgeExperimentWithFreshness, pmf_norm,
    ProbOracleComp.eval_runState,
    ProbOracleComp.runWith_simulate, wordReplayAtKey, alwaysAcceptMAC]
  fin_cases slot <;>
    simp [OracleComp.replicateFin_eq_pi, multiKeyVqQueryToTyped, vqOracleWithFreshness,
      Signer.ofSign, freshPair, runWith_norm, pmf_norm]

private def oneKeyWordSetup (_ : ℕ) (aux : List Bool) : ProbComp MultiKeyVqWordSetup :=
  pure ⟨0, encProd encUnary encBits (0, aux)⟩

private def verifySetupPayload : VqForger := fun _ aux =>
  (fun _ => ()) <$> (List.take 1 <$> ProbOracleComp.query (true, aux))

example :
    IsOraclePPT (encFinEnum Unit)
      (twoTagMAC.multiKeyVqWordReduction (fun _ => 1) oneKeyWordSetup verifySetupPayload) := by
  refine twoTagMAC.isOraclePPT_multiKeyVqWordReduction (by fun_prop) ?_ ?_
  · ppt [oneKeyWordSetup]
  · ppt [verifySetupPayload]

private theorem twoTagMAC_tagLength_le_one (sk msg tag : List Bool)
    (htag : tag ∈ (twoTagMAC.sign sk msg).eval.support) : tag.length ≤ 1 := by
  change tag ∈ (BitString.sampleList 1).eval.support at htag
  rw [BitString.eval_sampleList] at htag
  exact (BitString.length_of_mem_support_uniformList htag).le

example :
    (twoTagMAC.sufCmaVqGame (twoTagMAC.multiKeyVqWordReduction (fun _ => 1)
      (fun n _ => oneKeyWordSetup n (encProd encBits encBits ([], [true])))
      verifySetupPayload) 0).eval true = (2 : ℝ≥0∞)⁻¹ := by
  rw [twoTagMAC.eval_multiKeyVqWordReduction (fun _ => 1)
    (fun n => oneKeyWordSetup n (encProd encBits encBits ([], [true]))) verifySetupPayload 0
    (fun sk _ msg _ tag htag => twoTagMAC_tagLength_le_one sk msg tag htag)]
  simp only [oneKeyWordSetup, ProbComp.eval_pure, PMF.pure_bind]
  let typed := ProbOracleComp.simulate (multiKeyVqQueryToTyped (twoTagMAC.msgLen 0) 1)
    (verifySetupPayload 0 (encProd encUnary encBits (0, encProd encBits encBits ([], [true]))))
  have hreal : (multiKeyVqForgeExperiment (twoTagMAC.keyGen 0)
      twoTagMAC.sign twoTagMAC.verify typed).eval true = 1 := by
    simp only [typed, multiKeyVqForgeExperiment, vqForgeExperimentWithFreshness, pmf_norm,
      ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate, twoTagMAC, verifySetupPayload]
    simp [OracleComp.replicateFin_eq_pi, multiKeyVqQueryToTyped, vqOracleWithFreshness,
      freshPair, runWith_norm, pmf_norm]
  rw [← one_div, ENNReal.eq_div_iff (by norm_num) (by norm_num)]
  simpa only [hreal, show Probability.dyadicSize 0 = 2 by decide, Nat.cast_ofNat, mul_comm]
    using (multiKeyVqForgeExperiment_eq_mul_singleDyadic (twoTagMAC.keyGen 0)
      twoTagMAC.sign twoTagMAC.verify typed).symm

private def wordCountChoice (coin : Bool) : MultiKeyVqWordSetup :=
  ⟨if coin then 1 else 0, encProd encUnary encBits (1, encProd encBits encBits ([], [true]))⟩

private noncomputable def chooseWordCount (_ : ℕ) : ProbComp MultiKeyVqWordSetup :=
  wordCountChoice <$> ProbComp.uniform Bool

private theorem chooseWordCount_wordGame_win :
    (twoTagMAC.multiKeyVqWordGameWithSetup chooseWordCount verifySetupPayload 0).eval true =
      (2 : ℝ≥0∞)⁻¹ := by
  simp only [MACScheme.multiKeyVqWordGameWithSetup, chooseWordCount, pmf_norm,
    ProbComp.eval_uniform]
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [wordCountChoice, Bool.false_eq_true, ↓reduceIte]
  simp only [MACScheme.eval_multiKeyVqWordGame, multiKeyVqForgeExperiment,
    vqForgeExperimentWithFreshness,
    pmf_norm, ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate]
  simp [verifySetupPayload, twoTagMAC, OracleComp.replicateFin_eq_pi, multiKeyVqQueryToTyped,
    vqOracleWithFreshness, freshPair, runWith_norm, pmf_norm, PMF.uniformOfFintype_apply]

example :
    (twoTagMAC.sufCmaVqGame (twoTagMAC.multiKeyVqWordReduction (fun _ => 1)
      (fun n _ => chooseWordCount n) verifySetupPayload) 0).eval true = (4 : ℝ≥0∞)⁻¹ := by
  rw [twoTagMAC.eval_multiKeyVqWordReduction (fun _ => 1) chooseWordCount verifySetupPayload 0
    (fun sk _ msg _ tag htag => twoTagMAC_tagLength_le_one sk msg tag htag)]
  let finiteReduction (choice : MultiKeyVqWordSetup) : Experiment :=
    vqForgeExperiment (((), ·) <$> twoTagMAC.keyGen 0) (Signer.ofSign twoTagMAC.sign)
      (fun () => twoTagMAC.verify) (fun () =>
        multiKeyVqToSingleDyadicForger (twoTagMAC.keyGen 0) twoTagMAC.sign twoTagMAC.verify
          (ProbOracleComp.simulate
            (multiKeyVqQueryToTyped (twoTagMAC.msgLen 0) (choice.additionalKeys + 1))
            (verifySetupPayload 0 choice.aux)))
  change ((chooseWordCount 0).eval.bind (fun choice => (finiteReduction choice).eval)) true = _
  have hconditional (coin : Bool) :
      (finiteReduction (wordCountChoice coin)).eval true =
        (twoTagMAC.multiKeyVqWordGame 0 ((wordCountChoice coin).additionalKeys + 1)
          (verifySetupPayload 0 (wordCountChoice coin).aux)).eval true / 2 := by
    rw [ENNReal.eq_div_iff (by norm_num) (by norm_num),
      twoTagMAC.eval_multiKeyVqWordGame, multiKeyVqForgeExperiment_eq_mul_singleDyadic]
    have hsize : Probability.dyadicSize (wordCountChoice coin).additionalKeys = 2 := by
      cases coin <;> decide
    simp only [hsize, Nat.cast_ofNat, finiteReduction]
  simp only [chooseWordCount, ProbComp.eval_map, PMF.bind_map, PMF.bind_apply, Function.comp_apply]
  simp only [hconditional, div_eq_mul_inv, ← mul_assoc]
  rw [ENNReal.tsum_mul_right, ← PMF.bind_apply]
  have hreal := chooseWordCount_wordGame_win
  simp only [MACScheme.multiKeyVqWordGameWithSetup, chooseWordCount, ProbComp.eval_bind,
    ProbComp.eval_map, PMF.bind_map, Function.comp_def] at hreal
  rw [hreal]
  norm_num [← ENNReal.mul_inv]

end CslibFrontierTests.Crypto.MACVerificationQueries
