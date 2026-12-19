/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Models.Indifferentiability
import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Indifferentiability Single-Stage Composition and Separations

Concrete non-vacuity and separation witnesses for `Cslib.Crypto` indifferentiability composition:

* `witness_prefixFreeMD_singleStage_composition`: end-to-end single-stage composition for
  `stopBitEncode` prefix-free Merkle–Damgård (`n = 7`, `H = BitString 8`, `L = 2`, `qG = 1`,
  `qP = 1`), proving concrete real-world win probability `≤ 15 / 128 < 1` for every `(1, 1)`-query
  real adversary and instantiating a concrete `(1, 1)`-query real adversary.
* `witness_spongeRF_singleStage_composition` and `witness_spongeRP_singleStage_composition`:
  end-to-end single-stage composition for `pad10star` Sponge RF (`≤ 45 / 256 < 1`) and Sponge RP
  (`≤ 735 / 4096 < 1`) at `r = 4`, `c = 8`, `k = 1`, `qG = 1`, `qP = 1`, `Q = 6`, with concrete
  `(1, 1)`-query real adversaries.
* `witness_twoGame_advantage_composition`: concrete two-game distinguishing preservation witness via
  `singleStage_composition_advantage_le_nnreal` (`Game.advantage ≤ 23 / 128 < 1`).
* `witness_plainMD_secretPrefixMac_attack`: concrete negative attack witness on plain Merkle–Damgård
  (`mdIter`) showing real-world forgery probability `= 1`, ideal-world single-query probability
  `= 1 / 256` (universal `(1, 1)`-query ideal upper bound `1 / 128`), and real-vs-ideal advantage
  `= 255 / 256 ≥ 1 / 2`.
* `witness_multiStage_separation`: concrete quantitative refutation of naive multi-stage
  composition against indifferentiable `stopBitEncode` prefix-free Merkle–Damgård (`n = 7`,
  `H = BitString 8`, `L = 2`, `q₁ = 2`, `q₂ = 1`, `Q = 6`): real win `= 1`, ideal win `≤ 9 / 256`,
  single-stage indifferentiability error `≤ 9 / 64`, with `9 / 256 + 9 / 64 = 45 / 256 < 1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.IndifferentiabilityComposition

open Cslib Cslib.Crypto Cslib.Crypto.PRF Cslib.Crypto.Sponge Cslib.RandomPermutation
  Cslib.OracleComp Cslib.Probability
open scoped ENNReal NNReal

private theorem card_bitString (n : ℕ) : Fintype.card (BitString n) = 2 ^ n := by
  simp [BitString]

/-! ### Reusable concrete single-stage game with proved ideal-RO security -/

/-- Salted digest-prediction single-stage game: `init` samples a uniform secret salt `k ← $ᵗ K`,
`answer ()` returns the hash of a fixed public message `m₀`, and `finalize guess k` checks whether
`guess = H(encode k)`. -/
private noncomputable def saltedTargetGame {M H K : Type} [Fintype K] [Nonempty K] [DecidableEq H]
    (m₀ : M) (encode : K → M) :
    SingleStageGame M H Unit (fun _ => H) H where
  State := K
  init := ProbOracleComp.sample ($ᵗ K)
  answer _ := fun k => do
    let h₀ ← ProbOracleComp.query m₀
    pure (h₀, k)
  finalize guess k := do
    let expected ← ProbOracleComp.query (encode k)
    pure (decide (guess = expected))

/-- Always-reject reference single-stage game with the same public interface as `saltedTargetGame`
and zero hash queries. -/
private def alwaysRejectGame {M H : Type} (hDefault : H) :
    SingleStageGame M H Unit (fun _ => H) H where
  State := Unit
  init := pure ()
  answer _ := fun _ => pure (hDefault, ())
  finalize _ _ := pure false

private theorem alwaysRejectGame_ideal_eq_false {M H : Type} (hDefault : H)
    (F : IndiffOracle M H) (A' : SingleStageAdversary (fun _ : Unit => H) M H H) :
    singleStageIdealGame (alwaysRejectGame hDefault) F A' = PMF.pure false := by
  have hfin :
      ∀ (x : H × (Unit × F.State)),
        (match x with
        | (_, (_, fSt)) => (ProbOracleComp.runWith F.answer (pure false) fSt).map Prod.fst) =
          PMF.pure false := by
    rintro ⟨_, _, fSt⟩
    dsimp only
    rw [ProbOracleComp.runWith_eq_run_interpret]
    simp [interp_norm]
  calc
    singleStageIdealGame (alwaysRejectGame hDefault) F A'
        = F.init.bind fun _ => PMF.pure false := by
          rw [singleStageIdealGame_eq_runWith]
          dsimp only [alwaysRejectGame]
          congr 1
          funext f₀
          have h1 :
              (fun x : H × (Unit × F.State) =>
                match x with
                | (_, (_, fSt)) =>
                  (ProbOracleComp.runWith F.answer (pure false) fSt).map Prod.fst) =
              fun _ => PMF.pure false := funext hfin
          simp only [h1, PMF.bind_const]
    _ = PMF.pure false := PMF.bind_const _ _

private structure RunOutcome (M H : Type) where
  guess : H
  cache : RandomOracle.Cache (fun _ : M => H)
  tr : Transcript (fun _ : M => H)

private def toRunOutcome {M H : Type}
    (x : H × (RandomOracle.Cache (fun _ : M => H) × Transcript (fun _ : M => H))) :
    RunOutcome M H :=
  let (guess, (cache, tr)) := x
  ⟨guess, cache, tr⟩

private def flattenSaltedAdversary {M H : Type} (m₀ : M)
    (A' : SingleStageAdversary (fun _ : Unit => H) M H H) :
    ProbOracleComp (fun _ : M => H) H :=
  OracleComp.interpret
    (sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
      (sumHandler (fun _ => ProbOracleComp.query m₀) (fun q => ProbOracleComp.query q)))
    A'.run

private theorem flattenSaltedAdversary_queryBounded {M H : Type} (m₀ : M)
    (A' : SingleStageAdversary (fun _ : Unit => H) M H H) (qG qF : ℕ)
    (hA' : A'.QueryBounded qG qF) :
    (flattenSaltedAdversary m₀ A').IsQueryBounded (qG + qF) := by
  have hsum :
      IsCostBounded (Sum.elim (fun _ => 0) (fun _ : Unit ⊕ M => 1)) A'.run (qG + qF) := by
    have hadd := hA'.game_le.add hA'.aux_le
    simpa only [mul_one] using hadd.mul_of_le (c := 1) fun q => by
      rcases q with _ | (_ | _) <;> simp
  refine hsum.interpret fun q => ?_
  rcases q with n | (⟨⟩ | q)
  · exact ProbOracleComp.isCostBounded_sample (fun _ => 1) (ProbComp.unifFin n)
  · exact ProbOracleComp.isCostBounded_query (fun _ => 1) m₀
  · exact ProbOracleComp.isCostBounded_query (fun _ => 1) q

private theorem saltedTargetGame_ideal_eq {M H K : Type}
    [DecidableEq M] [Fintype H] [Nonempty H] [DecidableEq H] [Fintype K] [Nonempty K]
    (m₀ : M) (encode : K → M)
    (A' : SingleStageAdversary (fun _ : Unit => H) M H H) :
    let ans := RandomOracle.answer (fun _ : M => PMF.uniformOfFintype H)
    singleStageIdealGame (saltedTargetGame m₀ encode) (indiffLazyUniformRO M H) A' =
      ((ProbOracleComp.runWith (withTranscript ans) (flattenSaltedAdversary m₀ A')
        (fun _ => none, [])).map toRunOutcome).bind fun r =>
        (PMF.uniformOfFintype K).bind fun k =>
          (ans (encode k) r.cache).map fun (expected, _) => decide (r.guess = expected) := by
  intro ans
  rw [singleStageIdealGame_eq_runWith]
  dsimp only [indiffLazyUniformRO]
  rw [PMF.pure_bind]
  have hinit :
      ProbOracleComp.runWith ans (saltedTargetGame (H := H) m₀ encode).init
        (fun _ => none : RandomOracle.Cache (fun _ : M => H)) =
      PMF.map
        (α := K)
        (β := (saltedTargetGame (H := H) m₀ encode).State × RandomOracle.Cache (fun _ : M => H))
        (fun k => (k, fun _ => none)) (PMF.uniformOfFintype K) := by
    rw [ProbOracleComp.runWith_eq_run_interpret]
    dsimp only [saltedTargetGame]
    simp only [interp_norm, ProbComp.eval_uniform]
    rfl
  conv_lhs => rw [hinit, PMF.bind_map]
  have hflat (k : K) :
      ProbOracleComp.runWith
        (sumHandler
          (m := StateT ((saltedTargetGame (H := H) m₀ encode).State ×
            RandomOracle.Cache (fun _ : M => H)) PMF)
          (fun gq s =>
            (ProbOracleComp.runWith ans (((saltedTargetGame m₀ encode).answer gq).run s.1) s.2).map
              fun ((resp, g'), f') => (resp, (g', f')))
          (fun aq s => (ans aq s.2).map fun (resp, f') => (resp, (s.1, f'))))
        A'.run (k, fun _ => none) =
      (ProbOracleComp.runWith ans (flattenSaltedAdversary m₀ A') (fun _ => none)).map
        (β := H × ((saltedTargetGame (H := H) m₀ encode).State ×
          RandomOracle.Cache (fun _ : M => H)))
        fun (guess, c) => (guess, (k, c)) := by
    let liftK :
        RandomOracle.Cache (fun _ : M => H) →
          (saltedTargetGame (H := H) m₀ encode).State × RandomOracle.Cache (fun _ : M => H) :=
      fun c => (k, c)
    have hstep :
        ∀ (q : ℕ ⊕ (Unit ⊕ M)) (c : RandomOracle.Cache (fun _ : M => H)),
          ((OracleComp.interpret
            (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) ans)
            (sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
              (sumHandler (fun _ => ProbOracleComp.query m₀)
                (fun q => ProbOracleComp.query q)) q)).run c).map
            (fun (a, c') => (a, liftK c')) =
          sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
            (sumHandler
              (fun gq s =>
                (ProbOracleComp.runWith ans
                  (((saltedTargetGame m₀ encode).answer gq).run s.1) s.2).map
                  fun ((resp, g'), f') => (resp, (g', f')))
              (fun aq s => (ans aq s.2).map fun (resp, f') => (resp, (s.1, f'))))
            q (liftK c) := by
      intro q c
      rcases q with n | (⟨⟩ | m)
      · simp [liftK, ProbComp.unifFin, interp_norm, StateT.lift, PMF.map, ProbComp.unifOracle]
      · dsimp only [liftK, saltedTargetGame, OracleComp.sumHandler, StateT.run]
        simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, StateT.run_bind,
          StateT.run_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind,
          PMF.pure_map]
        dsimp only [StateT.run]
        simp only [PMF.map]
        rfl
      · simp [liftK, interp_norm, StateT.run]
    have hcomp := OracleComp.run_interpret_map_state
      (fun q => OracleComp.interpret
        (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) ans)
        (sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
          (sumHandler (fun _ => ProbOracleComp.query m₀)
            (fun q => ProbOracleComp.query q)) q))
      _ liftK hstep A'.run (fun _ => none)
    rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret,
      flattenSaltedAdversary, OracleComp.interpret_interpret]
    exact hcomp.symm
  have htr :
      ProbOracleComp.runWith ans (flattenSaltedAdversary m₀ A') (fun _ => none) =
      ((ProbOracleComp.runWith (withTranscript ans) (flattenSaltedAdversary m₀ A')
        (fun _ => none, [])).map toRunOutcome).map fun r => (r.guess, r.cache) := by
    rw [PMF.map_comp]
    exact (ProbOracleComp.run_interpret_withTranscript ans (flattenSaltedAdversary m₀ A')
      (fun _ => none) []).symm
  have hinner (k : K) :
      ((ProbOracleComp.runWith
        (sumHandler
          (m := StateT ((saltedTargetGame (H := H) m₀ encode).State ×
            RandomOracle.Cache (fun _ : M => H)) PMF)
          (fun gq s =>
            (ProbOracleComp.runWith ans (((saltedTargetGame m₀ encode).answer gq).run s.1) s.2).map
              fun ((resp, g'), f') => (resp, (g', f')))
          (fun aq s => (ans aq s.2).map fun (resp, f') => (resp, (s.1, f'))))
        A'.run (k, fun _ => none)).bind fun (out, (gSt, fSt)) =>
          (ProbOracleComp.runWith ans ((saltedTargetGame m₀ encode).finalize out gSt) fSt).map
            Prod.fst) =
      ((ProbOracleComp.runWith (withTranscript ans) (flattenSaltedAdversary m₀ A')
        (fun _ => none, [])).map toRunOutcome).bind fun r =>
          (ans (encode k) r.cache).map fun (expected, _) => decide (r.guess = expected) := by
    rw [hflat k, htr, PMF.bind_map, PMF.bind_map]
    congr 1
    funext r
    dsimp only [Function.comp_def, saltedTargetGame]
    rw [ProbOracleComp.runWith_eq_run_interpret]
    simp only [interp_norm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind,
      PMF.pure_map]
    rfl
  calc
    _ = (PMF.uniformOfFintype K).bind fun k =>
          ((ProbOracleComp.runWith (withTranscript ans) (flattenSaltedAdversary m₀ A')
            (fun _ => none, [])).map toRunOutcome).bind fun r =>
            (ans (encode k) r.cache).map fun (expected, _) => decide (r.guess = expected) := by
          congr 1
          funext k
          exact hinner k
    _ = _ := by rw [PMF.bind_comm]

private theorem succProbability_saltedTargetGame_ideal_le {M H K : Type}
    [DecidableEq M] [Fintype H] [Nonempty H] [DecidableEq H] [Fintype K] [Nonempty K]
    (m₀ : M) (encode : K → M) (hinj : Function.Injective encode)
    (qG qF : ℕ) (A' : SingleStageAdversary (fun _ : Unit => H) M H H)
    (hA' : A'.QueryBounded qG qF) :
    Pr[singleStageIdealGame (saltedTargetGame m₀ encode) (indiffLazyUniformRO M H) A'] ≤
      ((qG + qF : ℕ) : ℝ) / Fintype.card K + 1 / Fintype.card H := by
  classical
  have henn :
      singleStageIdealGame (saltedTargetGame m₀ encode) (indiffLazyUniformRO M H) A' true ≤
        ((qG + qF : ℕ) : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ + (Fintype.card H : ℝ≥0∞)⁻¹ := by
    rw [saltedTargetGame_ideal_eq]
    refine Probability.PMF.bind_apply_le_on_support _ fun r hr => ?_
    simp only [PMF.mem_support_map_iff] at hr
    obtain ⟨⟨guess, c, tr⟩, hmem, rfl⟩ := hr
    have hlen : tr.length ≤ qG + qF :=
      (flattenSaltedAdversary_queryBounded m₀ A' qG qF hA').length_transcript_le _ hmem
    let hit : Set K := {k | ∃ e ∈ tr, e.1 = encode k}
    rw [← PMF.toOuterMeasure_apply_singleton]
    refine (Probability.PMF.toOuterMeasure_bind_le_add (PMF.uniformOfFintype K) _ hit {true}
      (Fintype.card H : ℝ≥0∞)⁻¹ ?_).trans ?_
    · intro k _ hnot
      have hnot' : ∀ e ∈ tr, e.1 ≠ encode k := by
        intro e he hEq
        exact hnot ⟨e, he, hEq⟩
      have hnone : c (encode k) = none :=
        roAnswer_cache_none_of_not_mem_transcript _ (flattenSaltedAdversary m₀ A') (fun _ => none)
          c guess tr hmem (encode k) rfl hnot'
      dsimp only [toRunOutcome]
      rw [RandomOracle.answer_of_none _ _ _ hnone, PMF.map_comp, PMF.toOuterMeasure_map_apply]
      have hpre :
          ((fun y : H × RandomOracle.Cache (fun _ : M => H) => decide (guess = y.1)) ∘
            fun v : H => (v, Function.update c (encode k) (some v))) ⁻¹' ({true} : Set Bool) =
            {guess} := by
        ext v
        simp [eq_comm]
      change (PMF.uniformOfFintype H).toOuterMeasure
        (((fun y : H × RandomOracle.Cache (fun _ : M => H) => decide (guess = y.1)) ∘
          fun v : H => (v, Function.update c (encode k) (some v))) ⁻¹' ({true} : Set Bool)) ≤ _
      rw [hpre, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
    · refine add_le_add ?_ le_rfl
      let hitFin : Finset K := Finset.univ.filter fun k => ∃ e ∈ tr, e.1 = encode k
      let targets : List K := hitFin.toList
      have hsub : hit ⊆ {k | k ∈ targets} := by
        intro k hk
        simp only [targets, hitFin, Set.mem_ofPred_eq, Finset.mem_toList, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact hk
      have hcard_le : targets.length ≤ tr.length := by
        rw [Finset.length_toList]
        have hmap : hitFin.image encode ⊆ (tr.map Sigma.fst).toFinset := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
          rcases (Finset.mem_filter.mp hk).2 with ⟨e, he, hEq⟩
          rw [List.mem_toFinset, List.mem_map]
          exact ⟨e, he, hEq⟩
        calc
          hitFin.card = (hitFin.image encode).card :=
            (Finset.card_image_of_injective hitFin hinj).symm
          _ ≤ (tr.map Sigma.fst).toFinset.card := Finset.card_le_card hmap
          _ ≤ (tr.map Sigma.fst).length := List.toFinset_card_le _
          _ = tr.length := List.length_map _
      calc
        (PMF.uniformOfFintype K).toOuterMeasure hit
            ≤ (PMF.uniformOfFintype K).toOuterMeasure {k | k ∈ targets} :=
              MeasureTheory.measure_mono hsub
        _ ≤ (targets.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card K) :=
              Probability.PMF.toOuterMeasure_uniformOfFintype_mem_list_le targets
        _ ≤ ((qG + qF : ℕ) : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
              rw [one_div]
              gcongr
              exact hcard_le.trans hlen
  have hK : (Fintype.card K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hH : (Fintype.card H : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ennreal_to_real at henn
  rw [← div_eq_mul_inv, ← one_div] at henn
  exact henn

/-! ### Non-vacuity witness 1: Prefix-free Merkle–Damgård (`stopBitEncode`) -/

private def mdPublicMsg : {m : List (BitString 7) // m ≠ []} :=
  ⟨[0], by simp⟩

private def mdSaltEncode (k : BitString 7) : {m : List (BitString 7) // m ≠ []} :=
  ⟨[0, k], by simp⟩

private theorem mdSaltEncode_injective : Function.Injective mdSaltEncode := by
  intro k₁ k₂ h
  have hval := congrArg Subtype.val h
  simp only [mdSaltEncode, List.cons.injEq, true_and] at hval
  exact hval.1

private noncomputable def concreteMDGame :
    SingleStageGame {m : List (BitString 7) // m ≠ []} (BitString 8) Unit (fun _ => BitString 8)
      (BitString 8) :=
  saltedTargetGame mdPublicMsg mdSaltEncode

private theorem concreteMDGame_queryBounded : concreteMDGame.QueryBounded 0 1 1 where
  init_le := ProbOracleComp.isCostBounded_sample (fun _ => 1) ($ᵗ BitString 7)
  answer_le _ k := ((ProbOracleComp.isCostBounded_query (spec := fun _ => BitString 8)
    (fun _ => 1) mdPublicMsg).bind fun h₀ => .pure (h₀, k) 0).mono (by simp)
  finalize_le guess k := ((ProbOracleComp.isCostBounded_query (spec := fun _ => BitString 8)
    (fun _ => 1) (mdSaltEncode k)).bind fun expected =>
      .pure (decide (guess = expected)) 0).mono (by simp)

private theorem concreteMDGame_lenLe :
    concreteMDGame.HashQueriesSatisfy (fun m => m.val.length ≤ 2) where
  init_satisfies := ProbOracleComp.QueriesSatisfy.sample ($ᵗ BitString 7)
  answer_satisfies _ _ :=
    (ProbOracleComp.QueriesSatisfy.query (by decide)).bind fun _ => .pure _
  finalize_satisfies _ k :=
    (ProbOracleComp.QueriesSatisfy.query
      (p := fun m : {m : List (BitString 7) // m ≠ []} => m.val.length ≤ 2)
      (q := mdSaltEncode k) (Nat.le_refl 2)).bind fun _ => .pure _

private def concreteMDAdversary :
    SingleStageAdversary (fun _ : Unit => BitString 8) (BitString 8 × BitString 8) (BitString 8)
      (BitString 8) where
  run := do
    let h₀ ← singleStageQueryG (GSpec := fun _ : Unit => BitString 8)
      (AuxQuery := BitString 8 × BitString 8) (AuxResp := BitString 8) ()
    singleStageQueryAux (GSpec := fun _ : Unit => BitString 8)
      (AuxQuery := BitString 8 × BitString 8) (AuxResp := BitString 8) (h₀, 0)

private theorem concreteMDAdversary_queryBounded : concreteMDAdversary.QueryBounded 1 1 where
  game_le := by
    unfold concreteMDAdversary singleStageQueryG singleStageQueryAux
    exact ((ProbOracleComp.isCostBounded_query singleStageCountG (.inl ())).bind fun h₀ =>
      ProbOracleComp.isCostBounded_query singleStageCountG (.inr (h₀, 0))).mono (by simp)
  aux_le := by
    unfold concreteMDAdversary singleStageQueryG singleStageQueryAux
    exact ((ProbOracleComp.isCostBounded_query singleStageCountAux (.inl ())).bind fun h₀ =>
      ProbOracleComp.isCostBounded_query singleStageCountAux (.inr (h₀, 0))).mono (by simp)

/-- Concrete non-vacuity witness for `singleStage_prefixFreeMD_stopBitEncode_succProbability_le`:
for `concreteMDGame` over `{m : List (BitString 7) // m ≠ []}` with `H = BitString 8`, `L = 2`,
and `(1, 1)`-query real adversaries (instantiated at `concreteMDAdversary`), real-world success
probability is at most `5 / 256 + 25 / 256 = 15 / 128 < 1`. -/
theorem witness_prefixFreeMD_singleStage_composition :
    (∀ A : SingleStageAdversary (fun _ : Unit => BitString 8) (BitString 8 × BitString 8)
        (BitString 8) (BitString 8),
      A.QueryBounded 1 1 →
      Pr[singleStageRealGame concreteMDGame
          (prefixFreeMDConstruction (0 : BitString 8)
            (fun m : {m : List (BitString 7) // m ≠ []} => stopBitEncode m.val))
          (indiffEagerUniformFunc (BitString 8 × BitString 8) (BitString 8)) A] ≤ 15 / 128) ∧
    Pr[singleStageRealGame concreteMDGame
        (prefixFreeMDConstruction (0 : BitString 8)
          (fun m : {m : List (BitString 7) // m ≠ []} => stopBitEncode m.val))
        (indiffEagerUniformFunc (BitString 8 × BitString 8) (BitString 8))
        concreteMDAdversary] ≤ 15 / 128 ∧
    ((15 : ℝ) / 128 < 1) := by
  have hall :
      ∀ A : SingleStageAdversary (fun _ : Unit => BitString 8) (BitString 8 × BitString 8)
          (BitString 8) (BitString 8),
        A.QueryBounded 1 1 →
        Pr[singleStageRealGame concreteMDGame
            (prefixFreeMDConstruction (0 : BitString 8)
              (fun m : {m : List (BitString 7) // m ≠ []} => stopBitEncode m.val))
            (indiffEagerUniformFunc (BitString 8 × BitString 8) (BitString 8)) A] ≤ 15 / 128 := by
    intro A hA
    have hcomp := singleStage_prefixFreeMD_stopBitEncode_succProbability_le
      (n := 7) (H := BitString 8) (0 : BitString 8) concreteMDGame 0 1 1 2 1 1 (5 / 256)
      concreteMDGame_queryBounded concreteMDGame_lenLe
      (fun A' hA' => by
        have hid := succProbability_saltedTargetGame_ideal_le mdPublicMsg mdSaltEncode
          mdSaltEncode_injective 1 1 A' hA'
        rw [card_bitString, card_bitString] at hid
        norm_num at hid
        exact hid)
      A hA
    rw [card_bitString] at hcomp
    norm_num at hcomp
    linarith
  exact ⟨hall, hall concreteMDAdversary concreteMDAdversary_queryBounded, by norm_num⟩

/-! ### Non-vacuity witnesses 2–4: Sponge RF, Sponge RP, and two-game distinguishing -/

private def spongeSaltEncode (k : BitString 6) : List Bool :=
  true :: List.ofFn k

private theorem spongeSaltEncode_injective : Function.Injective spongeSaltEncode := by
  intro k₁ k₂ h
  have hlist : List.ofFn k₁ = List.ofFn k₂ := (List.cons.inj h).2
  exact List.ofFn_injective hlist

private theorem spongePad10Star_len_empty : (spongePad10Star 4 []).length = 1 := by
  decide

private theorem spongePad10Star_len_salt (k : BitString 6) :
    (spongePad10Star 4 (spongeSaltEncode k)).length = 2 := by
  unfold spongePad10Star
  have hdiv : (BitString.pad10star 4 (spongeSaltEncode k)).length / 4 = 2 := by
    rw [BitString.length_pad10star_div (by decide : 0 < 4)]
    simp [spongeSaltEncode]
  simpa [BitString.toBlocks, BitString.padBlocks] using hdiv

private noncomputable def concreteSpongeGame :
    SingleStageGame (List Bool) (Fin 2 → BitString 4) Unit (fun _ => Fin 2 → BitString 4)
      (Fin 2 → BitString 4) :=
  saltedTargetGame ([] : List Bool) spongeSaltEncode

private theorem concreteSpongeGame_costBounded :
    concreteSpongeGame.CostBounded (fun m => (spongePad10Star 4 m).length + 1) 0 2 3 where
  init_le := ProbOracleComp.isCostBounded_sample _ ($ᵗ BitString 6)
  answer_le _ k := ((ProbOracleComp.isCostBounded_query (spec := fun _ => Fin 2 → BitString 4)
    (fun m => (spongePad10Star 4 m).length + 1) ([] : List Bool)).bind fun h₀ =>
      .pure (h₀, k) 0).mono (by rw [spongePad10Star_len_empty])
  finalize_le guess k := ((ProbOracleComp.isCostBounded_query (spec := fun _ => Fin 2 → BitString 4)
    (fun m => (spongePad10Star 4 m).length + 1) (spongeSaltEncode k)).bind fun expected =>
      .pure (decide (guess = expected)) 0).mono (by
        have hlen := spongePad10Star_len_salt k
        omega)

private def concreteSpongeRFAdversary :
    SingleStageAdversary (fun _ : Unit => Fin 2 → BitString 4)
      (BitString 4 × BitString 8) (BitString 4 × BitString 8) (Fin 2 → BitString 4) where
  run := do
    let h₀ ← singleStageQueryG (GSpec := fun _ : Unit => Fin 2 → BitString 4)
      (AuxQuery := BitString 4 × BitString 8) (AuxResp := BitString 4 × BitString 8) ()
    let y ← singleStageQueryAux (GSpec := fun _ : Unit => Fin 2 → BitString 4)
      (AuxQuery := BitString 4 × BitString 8) (AuxResp := BitString 4 × BitString 8) (h₀ 0, 0)
    pure fun i => if i = 0 then y.1 else h₀ 1

private theorem concreteSpongeRFAdversary_queryBounded :
    concreteSpongeRFAdversary.QueryBounded 1 1 where
  game_le := by
    let spec := SingleStageSpec (fun _ : Unit => Fin 2 → BitString 4)
      (BitString 4 × BitString 8) (BitString 4 × BitString 8)
    unfold concreteSpongeRFAdversary singleStageQueryG singleStageQueryAux
    exact ((ProbOracleComp.isCostBounded_query (spec := spec) singleStageCountG (.inl ())).bind
      fun h₀ =>
        (ProbOracleComp.isCostBounded_query (spec := spec) singleStageCountG
          (.inr (h₀ 0, 0))).bind fun y =>
          .pure (fun i => if i = 0 then y.1 else h₀ 1) 0).mono (by simp)
  aux_le := by
    let spec := SingleStageSpec (fun _ : Unit => Fin 2 → BitString 4)
      (BitString 4 × BitString 8) (BitString 4 × BitString 8)
    unfold concreteSpongeRFAdversary singleStageQueryG singleStageQueryAux
    exact ((ProbOracleComp.isCostBounded_query (spec := spec) singleStageCountAux (.inl ())).bind
      fun h₀ =>
        (ProbOracleComp.isCostBounded_query (spec := spec) singleStageCountAux
          (.inr (h₀ 0, 0))).bind fun y =>
          .pure (fun i => if i = 0 then y.1 else h₀ 1) 0).mono (by simp)

private def concreteSpongeRPAdversary :
    SingleStageAdversary (fun _ : Unit => Fin 2 → BitString 4)
      (PermQuery (BitString 4 × BitString 8)) (BitString 4 × BitString 8)
      (Fin 2 → BitString 4) where
  run := do
    let h₀ ← singleStageQueryG (GSpec := fun _ : Unit => Fin 2 → BitString 4)
      (AuxQuery := PermQuery (BitString 4 × BitString 8))
      (AuxResp := BitString 4 × BitString 8) ()
    let y ← singleStageQueryAux (GSpec := fun _ : Unit => Fin 2 → BitString 4)
      (AuxQuery := PermQuery (BitString 4 × BitString 8))
      (AuxResp := BitString 4 × BitString 8) (.forward (h₀ 0, 0))
    pure fun i => if i = 0 then y.1 else h₀ 1

private theorem concreteSpongeRPAdversary_queryBounded :
    concreteSpongeRPAdversary.QueryBounded 1 1 where
  game_le := by
    let spec := SingleStageSpec (fun _ : Unit => Fin 2 → BitString 4)
      (PermQuery (BitString 4 × BitString 8)) (BitString 4 × BitString 8)
    unfold concreteSpongeRPAdversary singleStageQueryG singleStageQueryAux
    exact ((ProbOracleComp.isCostBounded_query (spec := spec) singleStageCountG (.inl ())).bind
      fun h₀ =>
        (ProbOracleComp.isCostBounded_query (spec := spec) singleStageCountG
          (.inr (.forward (h₀ 0, 0)))).bind fun y =>
          .pure (fun i => if i = 0 then y.1 else h₀ 1) 0).mono (by simp)
  aux_le := by
    let spec := SingleStageSpec (fun _ : Unit => Fin 2 → BitString 4)
      (PermQuery (BitString 4 × BitString 8)) (BitString 4 × BitString 8)
    unfold concreteSpongeRPAdversary singleStageQueryG singleStageQueryAux
    exact ((ProbOracleComp.isCostBounded_query (spec := spec) singleStageCountAux (.inl ())).bind
      fun h₀ =>
        (ProbOracleComp.isCostBounded_query (spec := spec) singleStageCountAux
          (.inr (.forward (h₀ 0, 0)))).bind fun y =>
          .pure (fun i => if i = 0 then y.1 else h₀ 1) 0).mono (by simp)

private theorem concreteSpongeGame_ideal_le
    (A' : SingleStageAdversary (fun _ : Unit => Fin 2 → BitString 4) (List Bool)
      (Fin 2 → BitString 4) (Fin 2 → BitString 4))
    (hA' : A'.QueryBounded 1 1) :
    Pr[singleStageIdealGame concreteSpongeGame
        (indiffLazyUniformRO (List Bool) (Fin 2 → BitString 4)) A'] ≤ 9 / 256 := by
  have hid := succProbability_saltedTargetGame_ideal_le ([] : List Bool) spongeSaltEncode
    spongeSaltEncode_injective 1 1 A' hA'
  have hcardOut : Fintype.card (Fin 2 → BitString 4) = 256 := by
    simp [BitString]
  rw [card_bitString, hcardOut] at hid
  norm_num at hid
  exact hid

/-- Concrete non-vacuity witness for `singleStage_spongeRF_pad10star_succProbability_le`:
for `concreteSpongeGame` with `r = 4`, `c = 8`, `k = 1`, `qG = 1`, `qP = 1`, `Q = 6`, real-world
success probability is at most `9 / 256 + 36 / 256 = 45 / 256 < 1`. -/
theorem witness_spongeRF_singleStage_composition :
    (∀ A : SingleStageAdversary (fun _ : Unit => Fin 2 → BitString 4)
        (BitString 4 × BitString 8) (BitString 4 × BitString 8) (Fin 2 → BitString 4),
      A.QueryBounded 1 1 →
      Pr[singleStageRealGame concreteSpongeGame (spongeRFConstruction (spongePad10Star 4) 1)
          (indiffEagerUniformFunc (BitString 4 × BitString 8) (BitString 4 × BitString 8)) A] ≤
        45 / 256) ∧
    Pr[singleStageRealGame concreteSpongeGame (spongeRFConstruction (spongePad10Star 4) 1)
        (indiffEagerUniformFunc (BitString 4 × BitString 8) (BitString 4 × BitString 8))
        concreteSpongeRFAdversary] ≤ 45 / 256 ∧
    ((45 : ℝ) / 256 < 1) := by
  have hall :
      ∀ A : SingleStageAdversary (fun _ : Unit => Fin 2 → BitString 4)
          (BitString 4 × BitString 8) (BitString 4 × BitString 8) (Fin 2 → BitString 4),
        A.QueryBounded 1 1 →
        Pr[singleStageRealGame concreteSpongeGame (spongeRFConstruction (spongePad10Star 4) 1)
            (indiffEagerUniformFunc (BitString 4 × BitString 8) (BitString 4 × BitString 8)) A] ≤
          45 / 256 := by
    intro A hA
    have hcomp := singleStage_spongeRF_pad10star_succProbability_le
      (r := 4) (c := 8) (by decide) 1 concreteSpongeGame 0 2 3 1 1 6 (9 / 256)
      concreteSpongeGame_costBounded (by decide) concreteSpongeGame_ideal_le A hA
    rw [card_bitString] at hcomp
    norm_num at hcomp
    linarith
  exact ⟨hall, hall concreteSpongeRFAdversary concreteSpongeRFAdversary_queryBounded, by norm_num⟩

/-- Concrete non-vacuity witness for `singleStage_spongeRP_pad10star_succProbability_le`:
for `concreteSpongeGame` with `r = 4`, `c = 8`, `k = 1`, `qG = 1`, `qP = 1`, `Q = 6`, real-world
success probability is at most `9 / 256 + 36 / 256 + 15 / 4096 = 735 / 4096 < 1`. -/
theorem witness_spongeRP_singleStage_composition :
    (∀ A : SingleStageAdversary (fun _ : Unit => Fin 2 → BitString 4)
        (PermQuery (BitString 4 × BitString 8)) (BitString 4 × BitString 8)
        (Fin 2 → BitString 4),
      A.QueryBounded 1 1 →
      Pr[singleStageRealGame concreteSpongeGame (spongeRPConstruction (spongePad10Star 4) 1)
          (indiffEagerUniformPerm (BitString 4 × BitString 8)) A] ≤ 735 / 4096) ∧
    Pr[singleStageRealGame concreteSpongeGame (spongeRPConstruction (spongePad10Star 4) 1)
        (indiffEagerUniformPerm (BitString 4 × BitString 8))
        concreteSpongeRPAdversary] ≤ 735 / 4096 ∧
    ((735 : ℝ) / 4096 < 1) := by
  have hall :
      ∀ A : SingleStageAdversary (fun _ : Unit => Fin 2 → BitString 4)
          (PermQuery (BitString 4 × BitString 8)) (BitString 4 × BitString 8)
          (Fin 2 → BitString 4),
        A.QueryBounded 1 1 →
        Pr[singleStageRealGame concreteSpongeGame (spongeRPConstruction (spongePad10Star 4) 1)
            (indiffEagerUniformPerm (BitString 4 × BitString 8)) A] ≤ 735 / 4096 := by
    intro A hA
    have hcomp := singleStage_spongeRP_pad10star_succProbability_le
      (r := 4) (c := 8) (by decide) 1 concreteSpongeGame 0 2 3 1 1 6 (9 / 256)
      concreteSpongeGame_costBounded (by decide) concreteSpongeGame_ideal_le A hA
    rw [card_bitString, card_bitString] at hcomp
    norm_num at hcomp
    linarith
  exact ⟨hall, hall concreteSpongeRPAdversary concreteSpongeRPAdversary_queryBounded, by norm_num⟩

/-- Concrete two-game distinguishing preservation witness via
`singleStage_composition_advantage_le_nnreal`: distinguishing `concreteSpongeGame` from
`alwaysRejectGame 0` under `spongeRFConstruction (spongePad10Star 4) 1` has `ℝ≥0` advantage at
most `23 / 128 < 1` for every `(1, 1)`-query real adversary. -/
theorem witness_twoGame_advantage_composition :
    (∀ A : SingleStageAdversary (fun _ : Unit => Fin 2 → BitString 4)
        (BitString 4 × BitString 8) (BitString 4 × BitString 8) (Fin 2 → BitString 4),
      A.QueryBounded 1 1 →
      Game.advantage
          (singleStageRealGame concreteSpongeGame (spongeRFConstruction (spongePad10Star 4) 1)
            (indiffEagerUniformFunc (BitString 4 × BitString 8) (BitString 4 × BitString 8)) A)
          (singleStageRealGame
            (alwaysRejectGame (M := List Bool) (0 : Fin 2 → BitString 4))
            (spongeRFConstruction (spongePad10Star 4) 1)
            (indiffEagerUniformFunc (BitString 4 × BitString 8) (BitString 4 × BitString 8)) A) ≤
        (23 : ℝ≥0) / 128) ∧
    ((23 : ℝ≥0) / 128 < 1) := by
  have hall :
      ∀ A : SingleStageAdversary (fun _ : Unit => Fin 2 → BitString 4)
          (BitString 4 × BitString 8) (BitString 4 × BitString 8) (Fin 2 → BitString 4),
        A.QueryBounded 1 1 →
        Game.advantage
            (singleStageRealGame concreteSpongeGame (spongeRFConstruction (spongePad10Star 4) 1)
              (indiffEagerUniformFunc (BitString 4 × BitString 8) (BitString 4 × BitString 8)) A)
            (singleStageRealGame
              (alwaysRejectGame (M := List Bool) (0 : Fin 2 → BitString 4))
              (spongeRFConstruction (spongePad10Star 4) 1)
              (indiffEagerUniformFunc (BitString 4 × BitString 8) (BitString 4 × BitString 8)) A) ≤
          (23 : ℝ≥0) / 128 := by
    intro A hA
    have hG2 :
        (alwaysRejectGame (M := List Bool) (0 : Fin 2 → BitString 4)).CostBounded
          (fun m => (spongePad10Star 4 m).length + 1) 0 0 0 :=
      { init_le := .pure () 0
        answer_le := fun _ _ => .pure ((0 : Fin 2 → BitString 4), ()) 0
        finalize_le := fun _ _ => .pure false 0 }
    have hcomp := singleStage_composition_advantage_le_nnreal
      concreteSpongeGame (alwaysRejectGame (M := List Bool) (0 : Fin 2 → BitString 4))
      (spongeRFConstruction (spongePad10Star 4) 1)
      (indiffEagerUniformFunc (BitString 4 × BitString 8) (BitString 4 × BitString 8))
      (indiffLazyUniformRO (List Bool) (Fin 2 → BitString 4))
      (simSpongeRF 1 (spongeUnpad10Star 4))
      (spongeRFCost (spongePad10Star 4) 1) 0 2 3 0 0 0 1 1 1 1 6 1
      ((9 : ℝ≥0) / 256) ((36 : ℝ≥0) / 256) ((1 : ℝ≥0) / 256)
      (simSpongeRF_queryBounded 1 (spongeUnpad10Star 4))
      concreteSpongeGame_costBounded hG2 (fun _ => le_rfl) (by decide) (by decide)
      (fun D hD => by
        rw [← NNReal.coe_le_coe]
        have h := spongeRF_pad10star_indifferentiable (r := 4) (c := 8) (by decide) 1 D 6 hD
        rw [card_bitString, indiffAdvantage] at h
        norm_num at h
        exact h.trans_eq (by norm_num))
      (fun D hD => by
        rw [← NNReal.coe_le_coe]
        have h := spongeRF_pad10star_indifferentiable (r := 4) (c := 8) (by decide) 1 D 1 hD
        rw [card_bitString, indiffAdvantage] at h
        norm_num at h
        exact h.trans_eq (by norm_num))
      (fun A' hA' => by
        rw [← NNReal.coe_le_coe, Game.coe_advantage, Game.coe_succProbability,
          Game.coe_succProbability, alwaysRejectGame_ideal_eq_false]
        have h0 : Pr[PMF.pure false] = 0 := by simp
        rw [h0, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
        have hid := concreteSpongeGame_ideal_le A' (by simpa only [mul_one] using hA')
        exact hid.trans_eq (by norm_num))
      A hA
    have heq : ((9 : ℝ≥0) / 256 + (36 : ℝ≥0) / 256 + (1 : ℝ≥0) / 256) = (23 : ℝ≥0) / 128 := by
      norm_num
    simpa only [heq] using hcomp
  exact ⟨hall, by norm_num⟩

/-! ### Negative attack witness on Plain Merkle–Damgård (`secretPrefixMacGame`) -/

/-- Concrete negative attack witness on plain Merkle–Damgård (`mdIter`): over `H = B = BitString 8`,
the `(1, 1)`-query length-extension adversary `secretPrefixMacLenExtAdversary 0 1` forges with
probability `1`, while `secretPrefixMacSingleQueryAdversary 0 1 0` succeeds with exact probability
`1 / 256` (every `(1, 1)`-query ideal adversary succeeds with probability at most `1 / 128`),
yielding real-vs-ideal advantage `255 / 256 ≥ 1 / 2`. -/
theorem witness_plainMD_secretPrefixMac_attack :
    (secretPrefixMacLenExtAdversary (H := BitString 8)
      (0 : BitString 8) (1 : BitString 8)).QueryBounded 1 1 ∧
    Pr[singleStageRealGame (secretPrefixMacGame (H := BitString 8) (B := BitString 8))
        (mdIter (0 : BitString 8))
        (indiffEagerUniformFunc (BitString 8 × BitString 8) (BitString 8))
        (secretPrefixMacLenExtAdversary (0 : BitString 8) (1 : BitString 8))] = 1 ∧
    (secretPrefixMacSingleQueryAdversary (H := BitString 8) (0 : BitString 8) (1 : BitString 8)
      (0 : BitString 8)).QueryBounded 1 0 ∧
    Pr[singleStageIdealGame (secretPrefixMacGame (H := BitString 8) (B := BitString 8))
        (indiffLazyUniformRO (List (BitString 8)) (BitString 8))
        (secretPrefixMacSingleQueryAdversary (0 : BitString 8) (1 : BitString 8)
          (0 : BitString 8))] = 1 / 256 ∧
    (∀ A' : SingleStageAdversary (fun _ : List (BitString 8) => BitString 8)
        (List (BitString 8)) (BitString 8) (MacForgery (BitString 8) (BitString 8)),
      A'.QueryBounded 1 1 →
      Pr[singleStageIdealGame (secretPrefixMacGame (H := BitString 8) (B := BitString 8))
          (indiffLazyUniformRO (List (BitString 8)) (BitString 8)) A'] ≤ 1 / 128) ∧
    (Game.advantage
      (singleStageRealGame (secretPrefixMacGame (H := BitString 8) (B := BitString 8))
        (mdIter (0 : BitString 8))
        (indiffEagerUniformFunc (BitString 8 × BitString 8) (BitString 8))
        (secretPrefixMacLenExtAdversary (0 : BitString 8) (1 : BitString 8)))
      (singleStageIdealGame (secretPrefixMacGame (H := BitString 8) (B := BitString 8))
        (indiffLazyUniformRO (List (BitString 8)) (BitString 8))
        (secretPrefixMacSingleQueryAdversary (0 : BitString 8) (1 : BitString 8)
          (0 : BitString 8))) : ℝ) = 255 / 256 ∧
    ((1 : ℝ) / 2 ≤ 255 / 256) := by
  have hreal := pr_secretPrefixMacGame_mdIter_eq_one
    (H := BitString 8) (B := BitString 8) 0 0 1
  have hidealSingle := pr_secretPrefixMacGame_ideal_singleQuery
    (H := BitString 8) (B := BitString 8) 0 1 0
  rw [card_bitString] at hidealSingle
  norm_num at hidealSingle
  have hidealAll :
      ∀ A' : SingleStageAdversary (fun _ : List (BitString 8) => BitString 8)
          (List (BitString 8)) (BitString 8) (MacForgery (BitString 8) (BitString 8)),
        A'.QueryBounded 1 1 →
        Pr[singleStageIdealGame (secretPrefixMacGame (H := BitString 8) (B := BitString 8))
            (indiffLazyUniformRO (List (BitString 8)) (BitString 8)) A'] ≤ 1 / 128 := by
    intro A' hA'
    have h := succProbability_secretPrefixMacGame_ideal_le A' 1 1 hA'
    rw [card_bitString] at h
    norm_num at h
    linarith
  have hadv :
      (Game.advantage
        (singleStageRealGame (secretPrefixMacGame (H := BitString 8) (B := BitString 8))
          (mdIter (0 : BitString 8))
          (indiffEagerUniformFunc (BitString 8 × BitString 8) (BitString 8))
          (secretPrefixMacLenExtAdversary (0 : BitString 8) (1 : BitString 8)))
        (singleStageIdealGame (secretPrefixMacGame (H := BitString 8) (B := BitString 8))
          (indiffLazyUniformRO (List (BitString 8)) (BitString 8))
          (secretPrefixMacSingleQueryAdversary (0 : BitString 8) (1 : BitString 8)
            (0 : BitString 8))) : ℝ) = 255 / 256 := by
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
      hreal, hidealSingle]
    norm_num
  exact ⟨secretPrefixMacLenExtAdversary_queryBounded 0 1, hreal,
    secretPrefixMacSingleQueryAdversary_queryBounded 0 1 0, hidealSingle, hidealAll, hadv,
    by norm_num⟩

/-! ### Concrete multi-stage failure witness (`multiStage_composition_separation`) -/

/-- Concrete multi-stage separation witness (`n = 7`, `H = BitString 8`, `L = 2`, `q₁ = 2`,
`q₂ = 1`, `qH = 1`, `maxLen = 3`, `qF = 3`, `Q = 6`):
* `prefixFreeMDConstruction 0 stopBitEncode` is indifferentiable with simulator
  `simPrefixFreeMD 0 stopBitDecode` (`QueryBounded 1`) and single-stage error `≤ 9 / 64`;
* the isolated `(2, 1)`-query two-stage adversary `twoStageCompressionMDAdversary 0 2` wins the
  real two-stage prefix-compression game with probability `1`;
* every isolated `(2, 1)`-query ideal two-stage adversary wins with probability at most `9 / 256`;
* `9 / 256 + 9 / 64 = 45 / 256 < 1`, proving single-stage indifferentiability does not compose
  naively across isolated stages. -/
theorem witness_multiStage_separation :
    ((simPrefixFreeMD (0 : BitString 8) (stopBitDecode (n := 7))).QueryBounded 1 ∧
      ∀ D : IndiffDistinguisher {m : List (BitString 7) // m ≠ []} (BitString 8)
        (BitString 8 × BitString 8) (BitString 8),
        D.CostBounded mdIndiffCountH 1 →
        ProbOracleComp.QueriesSatisfy (mdIndiffPayloadLenLe 3) D →
        D.CostBounded mdIndiffCountP 3 →
        indiffAdvantage
          (prefixFreeMDConstruction (0 : BitString 8)
            (fun m : {m : List (BitString 7) // m ≠ []} => stopBitEncode m.val))
          (indiffEagerUniformFunc (BitString 8 × BitString 8) (BitString 8))
          (indiffLazyUniformRO {m : List (BitString 7) // m ≠ []} (BitString 8))
          (simPrefixFreeMD (0 : BitString 8) stopBitDecode) D ≤ 9 / 64) ∧
    ((twoStageCompressionMDAdversary (n := 7) (0 : BitString 8) 2).QueryBounded 2 1 ∧
      Pr[twoStageCompressionRealGame
          (prefixFreeMDConstruction (0 : BitString 8)
            (fun m : {m : List (BitString 7) // m ≠ []} => stopBitEncode m.val))
          (indiffEagerUniformFunc (BitString 8 × BitString 8) (BitString 8)) 2
          (twoStageCompressionMDAdversary (0 : BitString 8) 2)] = 1) ∧
    (∀ A' : TwoStageAdversary {m : List (BitString 7) // m ≠ []} (BitString 8)
        (Fin 2 → BitString 7) (BitString 8) (BitString 7) (BitString 8),
      A'.QueryBounded 2 1 →
      Pr[twoStageCompressionIdealGame
          (indiffLazyUniformRO {m : List (BitString 7) // m ≠ []} (BitString 8)) 2 A'] ≤
        9 / 256) ∧
    ((9 : ℝ) / 256 + 9 / 64 < 1) := by
  obtain ⟨⟨hsim, hind⟩, hreal, hideal⟩ :=
    multiStage_composition_separation (n := 7) (H := BitString 8) (0 : BitString 8) 2 2 1 1 3 3
  refine ⟨⟨hsim, fun D hH hL hF => ?_⟩, hreal, fun A' hA' => ?_, by norm_num⟩
  · have h := hind D hH hL hF
    rw [card_bitString] at h
    norm_num at h
    exact h
  · have h := hideal A' hA'
    rw [card_bitString, card_bitString] at h
    norm_num at h
    exact h

end CslibFrontierTests.Crypto.IndifferentiabilityComposition
