/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test suite)

import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Computational.MAC.MultiKey
import CslibFrontier.Crypto.Computational.MAC.VerificationQueries
-- The finite fixtures use `firstWinSlotForger` and
-- `eval_vqForgeExperiment_firstWinSlotForger`, and unfold `recordWinningSlots`,
-- `recordFirstWinningSlot`, `multiKeyVqFirstWinExperiment` and
-- `multiKeyVqForgeExperimentWithSetup`.
import all CslibFrontier.Crypto.Game.Forgery.MultiKey
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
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
Theorem 6.1, and Exercise 6.2 APIs through their public imports. The finite multi-key fixtures
also inspect the internal win recorder. The tests include these concrete boundary witnesses:

* **`Q_v = 0` boundary:** an adversary making signing queries and zero verification queries wins
  with probability `0` in both `vqForgeExperiment` and `sufCmaVqGame`, even when `verify` accepts
  every tag.
* **Replayed signed pair `(m, t) ∈ log`:** submitting a pair returned by an earlier signing query to
  the verification oracle returns `true` (`[true]`) without latching `won = true`; an adversary that
  branches on that `[true]` reply and would otherwise submit a fresh valid forgery still wins with
  probability `0`.
* **Randomized multi-tag MAC witness:** on a randomized MAC where every message has two valid 1-bit
  tags `[false]` and `[true]`, signing `0^n` and verifying the flipped tag bit wins `sufCmaVqGame`
  with probability `1`, and `vqToSufForger` at `Q_v = 1` wins `sufCmaGame` with probability `1`
  without access to `sk`.
* **Malformed wrong-length queries:** wrong-length signing queries return `[]` without logging,
  wrong-length verification messages return `[false]` without winning even when raw `verify` returns
  `true`, and wrong-length tags on `prfMAC` / `vqMacToPrfDistinguisher` are rejected locally with
  `0` PRF queries.
* **Key-indexed freshness:** a signing reply replayed under its original key is old, and the same
  accepted reply under a different key is fresh, even when the sampled key values coincide.
  The first-win observer skips the replay and retains the first winner when a later
  verification would otherwise win. Signing after that point returns the local default.
  The fixed-slot reduction rejects a fresh invalid tag and credits the cross-slot replay only
  when the challenger serves the winning slot.
  In the stopping reduction, a later fresh valid verification cannot win for the challenger.
  With three slots, the fair-coin guess leaves one of the four indices as padding.
  The word reduction also credits only the first winning slot.
  The sampled word setup retains its continuation and a padding draw earns no win.
* **Adversary-chosen key count:** a private coin selects a same-slot replay at one key
  or a winning cross-slot replay at two keys, giving win probability one half.
  The word game checks a verification at slot one after choosing either one or two keys,
  and the single-key reduction wins when that slot exists and is guessed.
* **PRF MAC instantiation:** `PseudorandomFunction.sufCmaVq_prfMAC`,
  `succProbability_sufCmaVqGame_prfMAC_le`, and `MACScheme.sufCmaVq_iff_sufCma`.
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

/-- Concrete `prfMAC` on the message-echo family `fun _ msg => msg`. -/
private noncomputable def echoMAC : MACScheme :=
  prfMAC (fun _ msg => msg) (ComputableInPolyTime.snd _ _)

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

/-- Finite adversary making one signing query and `0` verification queries. -/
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

/-- Word-level `VqForger` that signs `0^n` and makes `0` verification queries. -/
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

-- Direct state-step check on `vqOracle`: a logged pair answers `true` while keeping `won = false`.
example :
    vqOracle (Signer.ofSign fun () (m : Bool) => pure m) (fun () () m t => m == t) () ()
      (Sum.inr (true, true)) ⟨[(true, true)], false⟩ =
      pure (true, ⟨[(true, true)], false⟩) := by
  rfl

-- Direct state-step check on `sufCmaVqOracle`: a logged pair answers `[true]` while keeping
-- `won = false`.
example :
    echoMAC.sufCmaVqOracle 2 [true, false]
      (true, encProd encBits encBits ([false, true], [false, true]))
      ⟨[([false, true], [false, true])], false⟩ =
      pure ([true], ⟨[([false, true], [false, true])], false⟩) := by
  rfl

/-- Adversary against `alwaysAcceptMAC` that signs `0^n` to obtain `tag`, submits `(0^n, tag)` to
the verification oracle, and submits a fresh valid forgery `(0^n, [true])` ONLY if the replayed
verification query did not answer `[true]`. Evaluating to `PMF.pure false` simultaneously witnesses
that the replayed pair answered `[true]` and did not latch `won = true`. -/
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

theorem eval_sufCmaVqGame_alwaysAcceptMAC_replayBranchForger (n : ℕ) :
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

/-- `VqForger` that queries `0^n` on `twoTagMAC`, receives a 1-bit `tag`, and submits the opposite
1-bit tag `[!tag.headD false]` on `0^n` to the verification oracle. -/
private def flipSignedTagVqForger : VqForger :=
  fun n _ => do
    let msg := List.replicate n false
    let tag ← List.take 1 <$> ProbOracleComp.query (false, msg)
    let _ ← List.take 0 <$>
      ProbOracleComp.query (true, encProd encBits encBits (msg, [!tag.headD false]))
    return ()

theorem isOraclePPT_flipSignedTagVqForger :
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

theorem eval_sufCmaVqGame_twoTagMAC_flipSignedTagVqForger (n : ℕ) :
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

/-- The same accepted verification earns no win with message freshness. -/
theorem eval_eufCmaVqGame_twoTagMAC_flipSignedTagVqForger (n : ℕ) :
    (twoTagMAC.eufCmaVqGame flipSignedTagVqForger n).eval = PMF.pure false := by
  simp only [MACScheme.eufCmaVqGame, vqForgeExperimentWithFreshness,
    ProbOracleComp.eval_runState, VqForger.toTyped, flipSignedTagVqForger, twoTagMAC, pmf_norm]
  simp [OracleComp.interpret_bind, OracleComp.interpret_map,
    ProbOracleComp.interpret_query, vqOracleWithFreshness, Signer.restrict, Signer.ofSign,
    freshMessage, encProd_apply, encBits_apply, runWith_norm, pmf_norm]

/-- A fresh-message verification credits a valid tag and rejects an invalid tag. -/
theorem eval_eufCmaVqGame_twoTagMAC_freshMessage :
    let check (tag : List Bool) : VqForger := fun _ _ => do
      let _ ← ProbOracleComp.query (true, encProd encBits encBits ([false], tag))
      return ()
    (twoTagMAC.eufCmaVqGame (check [true]) 1).eval = PMF.pure true ∧
      (twoTagMAC.eufCmaVqGame (check []) 1).eval = PMF.pure false := by
  simp only [MACScheme.eufCmaVqGame, vqForgeExperimentWithFreshness,
    ProbOracleComp.eval_runState, VqForger.toTyped, twoTagMAC, pmf_norm]
  simp [ProbOracleComp.interpret_query,
    vqOracleWithFreshness, freshMessage, encProd_apply, encBits_apply, runWith_norm, pmf_norm]

/-- Both word games agree on the deterministic MAC for every verification-query adversary. -/
theorem eval_sufCmaVqGame_eq_eufCmaVqGame_echoMAC (A : VqForger) (n : ℕ) :
    (echoMAC.sufCmaVqGame A n).eval = (echoMAC.eufCmaVqGame A n).eval := by
  apply echoMAC.eval_sufCmaVqGame_eq_eufCmaVqGame_of_unique_tag A n
  intro sk _ msg _ tag tag' htag htag'
  simp only [echoMAC, prfMAC, prfMACOver, Bool.and_eq_true, beq_iff_eq] at htag htag'
  exact htag.2.symm.trans htag'.2

/-- The echo signer answers fit the security parameter, so the adapter preserves fresh-message
success for every ordinary forger in this fixture. -/
theorem eval_eufCmaVqGame_sufToVqForger_alwaysAcceptMAC (A : Forger) (n : ℕ) :
    (alwaysAcceptMAC.eufCmaVqGame (sufToVqForger id A) n).eval =
      (alwaysAcceptMAC.eufCmaGame A n).eval := by
  apply alwaysAcceptMAC.eval_eufCmaVqGame_sufToVqForger
  intro sk _ msg hmsg tag htag
  simp_all [alwaysAcceptMAC, pmf_norm]

theorem not_sufCmaVq_twoTagMAC : ¬ twoTagMAC.SUFCMAVq := by
  intro hsec
  have hneg := hsec.negligible flipSignedTagVqForger isOraclePPT_flipSignedTagVqForger
  simp only [eval_sufCmaVqGame_twoTagMAC_flipSignedTagVqForger, Game.succProbability,
    PMF.pure_apply, ite_true, ENNReal.toNNReal_one] at hneg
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

-- At `Q_v = 1` (`width = 0`), `twoTagMAC.vqToSufForger` wins `sufCmaGame` with probability `1`
-- without ever accessing `sk`, matching `succProbability_sufCmaVqGame_le_mul`.
theorem succProbability_sufCmaGame_vqToSufForger_twoTagMAC (n : ℕ) :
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

-- Wrong-length signing query returns `[]` and leaves `log` unchanged.
example :
    echoMAC.sufCmaVqOracle 2 [true, false] (false, [true]) ⟨[], false⟩ =
      pure ([], ⟨[], false⟩) := by
  rfl

-- Even against `alwaysAcceptMAC` (`verify _ _ _ = true`), a wrong-length verification message at
-- parameter `n + 1` returns `[false]` and leaves `won = false`.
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

-- Wrong-length tag (`tag.length ≠ n`) on `vqMacToPrfDistinguisher` is rejected locally with `0`
-- external PRF queries.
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

/-! ### Key-indexed freshness -/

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

private def replayThenTwoWins : ProbOracleComp (forgeVqSpec (Fin 2 × Unit) Bool) Unit := do
  replayAtKey 0
  let _ ← ProbOracleComp.query (Sum.inr ((1, ()), true))
  let _ ← ProbOracleComp.query (Sum.inr ((0, ()), false))
  return ()

example :
    (multiKeyVqFirstWinExperiment (pure ()) (fun _ _ : Unit => pure true)
      (fun _ _ _ => true) replayThenTwoWins).eval = PMF.pure (some 1) := by
  simp only [multiKeyVqFirstWinExperiment, ProbComp.eval_bind, ProbOracleComp.eval_runState]
  simp [OracleComp.replicateFin_eq_pi, replayThenTwoWins, replayAtKey, recordFirstWinningSlot,
    recordWinningSlots, vqOracleWithFreshness, Signer.ofSign, freshPair, runWith_norm, pmf_norm]

example (slot : Fin 2) :
    (vqForgeExperiment (((), ·) <$> (pure () : ProbComp Unit))
      (Signer.ofSign fun _ _ => pure true) (fun () _ _ _ => true) (fun () => do
        let localKeys ← ProbOracleComp.sample (OracleComp.replicateFin 1 (pure ()))
        firstWinSlotForger slot localKeys (fun _ _ => pure true) (fun _ _ _ => true)
          replayThenTwoWins)).eval = PMF.pure (decide (1 = slot)) := by
  rw [eval_vqForgeExperiment_firstWinSlotForger]
  simp only [multiKeyVqFirstWinExperiment, ProbComp.eval_bind, ProbOracleComp.eval_runState]
  simp [OracleComp.replicateFin_eq_pi, replayThenTwoWins, replayAtKey, recordFirstWinningSlot,
    recordWinningSlots, vqOracleWithFreshness, Signer.ofSign, freshPair, runWith_norm, pmf_norm]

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

example :
    (recordFirstWinningSlot (fun _ _ : Unit => pure true) (fun _ _ tag => tag)
      (fun _ => ()) (Sum.inl ((0 : Fin 2), ())) ⟨[], [1]⟩).eval =
      PMF.pure (false, ⟨[], [1]⟩) := by
  simp [recordFirstWinningSlot, ProbComp.eval_pure]

example (slot : Fin 2) :
    (vqForgeExperiment (((), ·) <$> (pure () : ProbComp Unit))
      (Signer.ofSign fun _ _ => pure true) (fun () _ _ tag => tag) (fun () => do
        let localKeys ← ProbOracleComp.sample (OracleComp.replicateFin 1 (pure ()))
        firstWinSlotForger slot localKeys (fun _ _ => pure true) (fun _ _ tag => tag)
          (do
            let _ ← ProbOracleComp.query (Sum.inr ((0, ()), false))
            replayAtKey 1))).eval = PMF.pure (decide (1 = slot)) := by
  rw [eval_vqForgeExperiment_firstWinSlotForger]
  simp only [multiKeyVqFirstWinExperiment, ProbComp.eval_bind, ProbOracleComp.eval_runState]
  simp [OracleComp.replicateFin_eq_pi, replayAtKey, recordFirstWinningSlot, recordWinningSlots,
    vqOracleWithFreshness, Signer.ofSign, freshPair, runWith_norm, pmf_norm]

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
    (multiKeyVqForgeExperimentWithSetup (pure ()) (fun _ _ : Unit => pure true)
      (fun _ _ tag => tag) (chooseReplay <$> ProbComp.unifFin 1)).eval true = (2 : ℝ≥0∞)⁻¹ := by
  simp only [multiKeyVqForgeExperimentWithSetup, pmf_norm, ProbComp.eval_unifFin]
  rw [PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
  simp only [chooseReplay, multiKeyVqForgeExperiment, vqForgeExperimentWithFreshness, pmf_norm,
    ProbOracleComp.eval_runState]
  simp [PMF.uniformOfFintype_apply, OracleComp.replicateFin_eq_pi, replayAtKey,
    vqOracleWithFreshness,
    Signer.ofSign, freshPair, runWith_norm, pmf_norm]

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

/-! ### Word-oracle multi-key replay and stopping -/

private def wordReplayAtKey (slot : Fin 2) : WordOracleComp Bool Unit := do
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

-- Slot one wins first. The later fresh verification at slot zero would also win if it
-- reached the challenger. The single-key game wins on exactly one of the two guesses.
example :
    let adversary : VqForger := fun _ _ => do
      wordReplayAtKey 1
      let _ ← ProbOracleComp.query
        (true, encProd encUnary encBits (0, encProd encBits encBits ([], [true])))
      pure ()
    (alwaysAcceptMAC.sufCmaVqGame
      (alwaysAcceptMAC.multiKeyVqWordReduction (fun _ => 0)
        (fun _ _ => pure ⟨1, []⟩) adversary) 0).eval true = (2 : ℝ≥0∞)⁻¹ := by
  intro adversary
  have hcap (sk : List Bool) (_ : sk ∈ (alwaysAcceptMAC.keyGen 0).eval.support)
      (msg : List Bool) (hmsg : msg.length = alwaysAcceptMAC.msgLen 0)
      (tag : List Bool) (htag : tag ∈ (alwaysAcceptMAC.sign sk msg).eval.support) :
      tag.length ≤ 0 := by
    simp only [alwaysAcceptMAC, ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
    simpa only [htag, hmsg] using (show alwaysAcceptMAC.msgLen 0 ≤ 0 from Nat.zero_le 0)
  rw [alwaysAcceptMAC.eval_multiKeyVqWordReduction (fun _ => 0)
    (fun _ => pure ⟨1, []⟩) adversary 0 hcap]
  simp only [ProbComp.eval_pure, PMF.pure_bind]
  let typed := ProbOracleComp.simulate (multiKeyVqQueryToTyped (alwaysAcceptMAC.msgLen 0) 2)
    (adversary 0 [])
  have hfirst : (multiKeyVqFirstWinExperiment (alwaysAcceptMAC.keyGen 0)
      alwaysAcceptMAC.sign alwaysAcceptMAC.verify typed).eval = PMF.pure (some 1) := by
    simp only [typed, multiKeyVqFirstWinExperiment, pmf_norm, ProbOracleComp.eval_runState,
      ProbOracleComp.runWith_simulate, alwaysAcceptMAC, adversary, wordReplayAtKey]
    simp [OracleComp.replicateFin_eq_pi, multiKeyVqQueryToTyped, recordFirstWinningSlot,
      recordWinningSlots, vqOracleWithFreshness, Signer.ofSign, freshPair, runWith_norm, pmf_norm]
  have hreal : (multiKeyVqForgeExperiment (alwaysAcceptMAC.keyGen 0)
      alwaysAcceptMAC.sign alwaysAcceptMAC.verify typed).eval true = 1 := by
    rw [← eval_multiKeyVqFirstWinExperiment_isSome, hfirst]
    simp [pmf_norm]
  rw [← one_div, ENNReal.eq_div_iff (by norm_num) (by norm_num)]
  simpa only [hreal, show Probability.dyadicSize 1 = 2 by decide, Nat.cast_ofNat, mul_comm]
    using (multiKeyVqForgeExperiment_eq_mul_singleDyadic (alwaysAcceptMAC.keyGen 0)
      alwaysAcceptMAC.sign alwaysAcceptMAC.verify typed).symm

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
    IsPPTOn encUnary encMultiKeyVqWordSetup chooseWordCount := by
  exact (isPPTOn_uniform_bool encUnary).map (ComputableInPolyTime.of_finite wordCountChoice)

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

/-! ### Asymptotic client instantiations -/

example {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family) :
    (prfMAC family hprf.polyTime).SUFCMAVq :=
  hprf.sufCmaVq_prfMAC

example {M : MACScheme} : M.SUFCMAVq ↔ M.SUFCMA :=
  M.sufCmaVq_iff_sufCma

end CslibFrontierTests.Crypto.MACVerificationQueries
