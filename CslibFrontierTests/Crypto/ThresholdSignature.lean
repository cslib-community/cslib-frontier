/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Crypto.Protocols.Threshold.Signature
import CslibFrontier.Probability.PMF.Bind

/-!
# Tests for Threshold Signatures

Concrete executable witnesses, boundary checks, separations, and negative counterexamples for
`Cslib.Crypto.Protocols.Threshold.Signature`:

* `taggedThresholdScheme`: a `(2, 3)` scheme with uniform coin key generation verifying
  correctness, exact consistency, accurate blaming, robustness, executable culprit elimination,
  and an explicit `StaticEUFCMA` key-leakage break.
* `unverifiedCombineScheme`: refutes `ExactConsistent`, `Consistent`, and `Robust`.
* `emptyBlameScheme` and `blameHonestScheme`: refute `AccurateBlaming` and `Robust`.
* `twoOfTwoScheme`: demonstrates why `Robust` requires `threshold ≤ (Finset.univ \ corrupt).card`
  even when `corrupt.card < threshold`.
* `singleShareBreakScheme` and `queryOneForger`: separate unqueried-message `eufCmaExperiment`
  (`succProbability = 0`) from threshold-quota `thresholdEufCmaExperiment` (`succProbability = 1`)
  when `0 + 1 < 2`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ThresholdSignature

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.Threshold.Signature

/-! ### 1. Concrete `(2, 3)` probabilistic scheme: correctness, blaming, robustness, key-leakage -/

/-- A `(2, 3)` XOR-tag threshold signature scheme whose key generation flips a uniform coin
`b ← ProbComp.unifFin 1` and leaks `decide (b = 1)` in `vk` (`sk _ = vk`), while combining
checks shares against `xor vk m`, accurately blames invalid submitted parties, and combines once
at least `2` valid shares remain. -/
def taggedThresholdScheme : Scheme (Fin 3) Bool Bool Bool Bool Bool where
  threshold := 2
  keyGen := do
    let b ← ProbComp.unifFin 1
    let bit := decide (b = 1)
    return (bit, fun _ => bit)
  signShare sk m := pure (xor sk m)
  verify vk m sig := decide (sig = xor vk m)
  combine vk m shares :=
    let sub := submittedParties shares
    let bad := sub.filter fun i => shares i ≠ some (xor vk m)
    if bad.Nonempty then .blame bad
    else if 2 ≤ sub.card then .signature (xor vk m)
    else .blame ∅

theorem taggedThresholdScheme_wellFormed : taggedThresholdScheme.WellFormed := by
  simp only [Scheme.WellFormed, taggedThresholdScheme]
  decide

private theorem mem_support_taggedThresholdScheme_keyGen {vk : Bool} {sk : Fin 3 → Bool}
    (hkey : (vk, sk) ∈ (ProbComp.eval taggedThresholdScheme.keyGen).support) :
    sk = fun _ => vk := by
  simp only [taggedThresholdScheme, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hkey
  obtain ⟨_, _, rfl, hsk⟩ := hkey
  exact hsk

-- Executable `combine`: two valid shares combine to a verifying signature.
example :
    taggedThresholdScheme.combine true false
      (honestShares ({1, 2} : Finset (Fin 3)) (fun _ => xor true false)) =
      .signature (xor true false) := by
  decide

-- Executable `combine`: one corrupted share at party `0` alongside honest `{1, 2}` blames `{0}`.
example :
    taggedThresholdScheme.combine true false
      (mergeShares ({0} : Finset (Fin 3)) Finset.univ
        (fun _ => some false) (fun _ => xor true false)) =
      .blame {0} := by
  simp only [taggedThresholdScheme]
  decide

-- Executable `robustCombine`: strips corrupt party `{0}` in step 1 and outputs valid signature.
example :
    taggedThresholdScheme.robustCombine true false
      (mergeShares ({0} : Finset (Fin 3)) Finset.univ
        (fun _ => some false) (fun _ => xor true false)) =
      .signature (xor true false) := by
  decide

-- Executable withholding: corrupt party `0` omits its share (`none`), leaving honest `{1, 2}`.
example :
    taggedThresholdScheme.robustCombine true false
      (mergeShares ({0} : Finset (Fin 3)) Finset.univ
        (fun _ => none) (fun _ => xor true false)) =
      .signature (xor true false) := by
  decide

-- Executable boundary: a single share `< 2` is insufficient and blames `∅`.
example :
    taggedThresholdScheme.combine true false
      (honestShares ({1} : Finset (Fin 3)) (fun _ => xor true false)) =
      .blame ∅ := by
  decide

theorem taggedThresholdScheme_exactConsistent : taggedThresholdScheme.ExactConsistent := by
  intro vk sk m shares sig _ hcard hcomb
  dsimp only [taggedThresholdScheme] at hcomb
  split_ifs at hcomb with hbad hlen
  have hsig : sig = xor vk m := CombineResult.signature.inj hcomb.symm
  subst hsig
  simp [taggedThresholdScheme]

theorem taggedThresholdScheme_accurateBlaming : taggedThresholdScheme.AccurateBlaming := by
  intro vk sk corrupt m shares culprits hkey _ hcard hhon hblame
  have hsk : sk = fun _ => vk := mem_support_taggedThresholdScheme_keyGen hkey
  subst hsk
  dsimp only [taggedThresholdScheme] at hblame
  split_ifs at hblame with hbad hlen
  · have hculp : culprits =
        (submittedParties shares).filter (fun i => shares i ≠ some (xor vk m)) :=
      CombineResult.blame.inj hblame.symm
    subst hculp
    refine ⟨hbad, fun i hi => ?_⟩
    rw [Finset.mem_filter] at hi
    refine Finset.mem_inter.mpr ⟨hi.left, ?_⟩
    by_contra hnc
    obtain ⟨δ, hδ, hEq⟩ := hhon i (Finset.mem_sdiff.mpr ⟨hi.left, hnc⟩)
    simp only [taggedThresholdScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hδ
    subst hδ
    exact hi.right hEq
  · exfalso
    exact hlen hcard

theorem taggedThresholdScheme_robust : taggedThresholdScheme.Robust :=
  Scheme.robust_of_accurateBlaming_of_exactConsistent
    taggedThresholdScheme_accurateBlaming taggedThresholdScheme_exactConsistent

theorem taggedThresholdScheme_correct : taggedThresholdScheme.Correct :=
  Scheme.correct_of_accurateBlaming_of_exactConsistent
    (by decide) taggedThresholdScheme_accurateBlaming taggedThresholdScheme_exactConsistent

theorem taggedThresholdScheme_consistent :
    Scheme.Consistent (fun _ => taggedThresholdScheme) (fun _ => True) :=
  Scheme.ExactConsistent.consistent fun _ => taggedThresholdScheme_exactConsistent

/-- Zero-query forger exploiting `vk = sk _`: outputs `xor vk false` on message `false`. -/
def leakForger : StaticForger (Fin 3) Bool Bool Bool Bool Bool Unit where
  choose := pure (∅, ())
  forge _ vk _ := pure (false, xor vk false)

theorem eval_eufCmaExperiment_leakForger :
    ProbComp.eval (eufCmaExperiment taggedThresholdScheme leakForger) = PMF.pure true := by
  change ProbComp.eval (do
    let (corrupt, _) ← pure (∅, ())
    let (vk, sk) ← taggedThresholdScheme.keyGen
    let ((m, sig), log) ←
      (pure (false, xor vk false) :
        ProbOracleComp (fun _ : Fin 3 × Bool => Option Bool) _).runLogWith
        (signingSharePolicy taggedThresholdScheme corrupt sk)
    return decide (corrupt.card < taggedThresholdScheme.threshold) &&
      decide (freshUnqueriedMsg log m) &&
      taggedThresholdScheme.verify vk m sig) = PMF.pure true
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, ProbOracleComp.runLogWith,
    ProbOracleComp.runState_pure, StateT.run_pure]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun vksk _ => ?_).trans
    (by simp)
  rcases vksk with ⟨vk, sk⟩
  have hfresh : freshUnqueriedMsg ([] : List ((Fin 3 × Bool) × Option Bool)) false :=
    fun _ h => by cases h
  simp [taggedThresholdScheme, hfresh]

theorem not_staticEUFCMA_taggedThresholdScheme :
    ¬ StaticEUFCMA (fun _ => taggedThresholdScheme) (fun {_} _ => True) := by
  refine not_staticEUFCMA_of_succProbability_eq_const (fun _ => leakForger) trivial one_ne_zero
    fun _ => ?_
  rw [Experiment.succProbability, eval_eufCmaExperiment_leakForger]
  simp [Game.succProbability]

/-! ### 2. Consistency and honest-consistency witnesses -/

/-- Scheme whose combiner outputs `!m` on `≥ 2` shares while `verify` expects `m`, breaking
`ExactConsistent`, `Consistent`, and `Robust`. -/
def unverifiedCombineScheme : Scheme (Fin 2) Bool Bool Bool Bool Bool where
  threshold := 2
  keyGen := pure (true, fun _ => true)
  signShare _ m := pure m
  verify _ m sig := decide (sig = m)
  combine _ m _ := .signature (!m)

example :
    unverifiedCombineScheme.combine true true
        (honestShares Finset.univ (fun _ => true)) = .signature false ∧
      unverifiedCombineScheme.verify true true false = false := by
  decide

theorem not_exactConsistent_unverifiedCombineScheme :
    ¬ unverifiedCombineScheme.ExactConsistent := by
  intro hcon
  have hver := hcon true (fun _ => true) true (honestShares Finset.univ (fun _ => true)) false
    (by simp [unverifiedCombineScheme]) (by decide) (by decide)
  simp [unverifiedCombineScheme] at hver

theorem not_consistent_unverifiedCombineScheme :
    ¬ Scheme.Consistent (fun _ => unverifiedCombineScheme) (fun _ => True) :=
  not_consistent_of_unverified_combine
    (vk₀ := true) (sk₀ := fun _ => true) (m₀ := true)
    (shares₀ := honestShares Finset.univ (fun _ => true)) (sig₀ := false)
    (by simp [unverifiedCombineScheme]) (by decide) (by decide) (by decide)

theorem not_robust_unverifiedCombineScheme : ¬ unverifiedCombineScheme.Robust :=
  not_robust_of_unverified_combine
    (vk := true) (sk := fun _ => true) (corrupt := ∅) (m := true)
    (shares := honestShares Finset.univ (fun _ => true)) (sig := false)
    (by simp [unverifiedCombineScheme]) (by decide) (by decide)
    (fun i _ => ⟨true, by simp [unverifiedCombineScheme], by simp⟩)
    (by decide) (by decide)

/-- Honest consistency on `taggedThresholdScheme`: any deterministic honest-share adversary forces
`consistencyExperiment` to `PMF.pure false`. -/
example :
    ProbComp.eval (taggedThresholdScheme.consistencyExperiment
      fun vk _ => pure (true, honestShares ({0, 1} : Finset (Fin 3)) (fun _ => xor vk true))) =
      PMF.pure false := by
  refine eval_consistencyExperiment_of_honest taggedThresholdScheme_correct ?_
  intro vk sk m shares hkey hmsh _ i hi
  have hsk : sk = fun _ => vk := mem_support_taggedThresholdScheme_keyGen hkey
  subst hsk
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmsh
  rcases hmsh with ⟨rfl, rfl⟩
  rw [submittedParties_honestShares] at hi
  exact ⟨xor vk true, by simp [taggedThresholdScheme], honestShares_apply_mem hi⟩

/-! ### 3. Blaming and robustness counterexamples -/

/-- `(1, 2)` scheme whose combiner always returns `.blame ∅`. -/
def emptyBlameScheme : Scheme (Fin 2) Unit Unit Bool Bool Bool where
  threshold := 1
  keyGen := pure ((), fun _ => ())
  signShare _ m := pure m
  verify _ m sig := decide (sig = m)
  combine _ _ _ := .blame ∅

example :
    emptyBlameScheme.robustCombine () true
      (honestShares Finset.univ (fun _ => true)) = .blame ∅ := by
  decide

theorem not_accurateBlaming_emptyBlameScheme : ¬ emptyBlameScheme.AccurateBlaming :=
  not_accurateBlaming_of_emptyBlame
    (vk := ()) (sk := fun _ => ()) (corrupt := ∅) (m := true)
    (shares := honestShares Finset.univ (fun _ => true))
    (by simp [emptyBlameScheme]) (by decide) (by decide)
    (fun i _ => ⟨true, by simp [emptyBlameScheme], by simp⟩)
    (by decide)

theorem not_robust_emptyBlameScheme : ¬ emptyBlameScheme.Robust :=
  not_robust_of_emptyBlame
    (vk := ()) (sk := fun _ => ()) (corrupt := ∅) (m := true)
    (shares := honestShares Finset.univ (fun _ => true))
    (by simp [emptyBlameScheme]) (by decide) (by decide)
    (fun i _ => ⟨true, by simp [emptyBlameScheme], by simp⟩)
    (by decide)

/-- `(2, 3)` scheme whose combiner over-blames `{0, 1}` whenever party `0` submits `false`,
falsely accusing honest party `1` and leaving only party `2` (`< 2` shares). -/
def blameHonestScheme : Scheme (Fin 3) Unit Unit Unit Bool Unit where
  threshold := 2
  keyGen := pure ((), fun _ => ())
  signShare _ _ := pure true
  verify _ _ _ := true
  combine _ _ shares :=
    let sub := submittedParties shares
    if (0 : Fin 3) ∈ sub ∧ shares 0 = some false then .blame {0, 1}
    else if 2 ≤ sub.card then .signature ()
    else .blame ∅

-- Executable confirmation: `robustCombine` drops `{0, 1}` and stalls with `.blame ∅` on `{2}`.
example :
    blameHonestScheme.robustCombine () ()
      (mergeShares ({0} : Finset (Fin 3)) Finset.univ (fun _ => some false) (fun _ => true)) =
      .blame ∅ := by
  decide

theorem not_accurateBlaming_blameHonestScheme : ¬ blameHonestScheme.AccurateBlaming :=
  not_accurateBlaming_of_blame_not_corrupt
    (vk := ()) (sk := fun _ => ()) (corrupt := ({0} : Finset (Fin 3))) (m := ())
    (shares :=
      mergeShares ({0} : Finset (Fin 3)) Finset.univ (fun _ => some false) (fun _ => true))
    (culprits := {0, 1}) (j := 1)
    (by simp [blameHonestScheme]) (by decide) (by decide)
    (fun i hi => ⟨true, by simp [blameHonestScheme], by
      rw [Finset.mem_sdiff] at hi
      exact mergeShares_apply_honest (Finset.mem_univ i) hi.right⟩)
    (by decide) (by decide) (by decide)

theorem not_robust_blameHonestScheme : ¬ blameHonestScheme.Robust := by
  intro hrob
  obtain ⟨sig, hloop, _⟩ := hrob () (fun _ => ()) ({0} : Finset (Fin 3)) ()
    (mergeShares ({0} : Finset (Fin 3)) Finset.univ (fun _ => some false) (fun _ => true))
    (by simp [blameHonestScheme]) (by decide) (by decide)
    (fun i hi => ⟨true, by simp [blameHonestScheme], by
      rw [Finset.mem_sdiff] at hi
      exact mergeShares_apply_honest (Finset.mem_univ i) hi.right⟩)
  have hcalc : blameHonestScheme.robustCombine () ()
      (mergeShares ({0} : Finset (Fin 3)) Finset.univ (fun _ => some false) (fun _ => true)) =
      .blame ∅ := by
    decide
  rw [hcalc] at hloop
  cases hloop

/-! ### 4. Honest-majority hypothesis boundary in `Robust` (`(2, 2)` withholding) -/

/-- `(2, 2)` scheme requiring both shares: `corrupt = {1}` satisfies `corrupt.card < 2`, yet when
party `1` withholds (`none`), only `1 < 2` honest party remains so `robustCombine` returns
`.blame ∅`. This shows why `Robust` explicitly needs `threshold ≤ (Finset.univ \ corrupt).card`.
-/
def twoOfTwoScheme : Scheme (Fin 2) Unit Unit Bool Bool Bool where
  threshold := 2
  keyGen := pure ((), fun _ => ())
  signShare _ m := pure m
  verify _ m sig := decide (sig = m)
  combine _ m shares :=
    if (submittedParties shares).card < 2 then .blame ∅
    else
      let bad := (submittedParties shares).filter fun i => shares i ≠ some m
      if bad.Nonempty then .blame bad else .signature m

example :
    twoOfTwoScheme.robustCombine () true
      (mergeShares ({1} : Finset (Fin 2)) Finset.univ (fun _ => none) (fun _ => true)) =
      .blame ∅ := by
  decide

/-! ### 5. Separation between unqueried-message and threshold-quota unforgeability -/

/-- `(2, 2)` scheme where `verify` checks `sig = m` independently of `sk` (so a single honest share
query suffices to pass `eufCmaExperiment = 0` vs `thresholdEufCmaExperiment = 1`). -/
def singleShareBreakScheme : Scheme (Fin 2) Unit Unit Bool Bool Bool where
  threshold := 2
  keyGen := pure ((), fun _ => ())
  signShare _ m := pure m
  verify _ m sig := decide (sig = m)
  combine _ m shares :=
    if 2 ≤ (submittedParties shares).card then .signature m else .blame ∅

/-- Forger corrupting `∅` (`0` parties) and querying honest party `0` once on message `true`. -/
def queryOneForger : StaticForger (Fin 2) Unit Unit Bool Bool Bool Unit where
  choose := pure (∅, ())
  forge _ _ _ := do
    let _ ← ProbOracleComp.query ((0 : Fin 2), true)
    return (true, true)

theorem eufCma_singleShareBreak_eq_false :
    ProbComp.eval (eufCmaExperiment singleShareBreakScheme queryOneForger) = PMF.pure false := by
  change ProbComp.eval (do
    let (corrupt, _) ← pure (∅, ())
    let (vk, sk) ← singleShareBreakScheme.keyGen
    let ((m, sig), log) ←
      (queryOneForger.forge () vk (corruptKeys corrupt sk)).runLogWith
        (signingSharePolicy singleShareBreakScheme corrupt sk)
    return decide (corrupt.card < singleShareBreakScheme.threshold) &&
      decide (freshUnqueriedMsg log m) &&
      singleShareBreakScheme.verify vk m sig) = PMF.pure false
  simp only [queryOneForger, ProbOracleComp.runLogWith, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
    StateT.run_pure, ProbOracleComp.logOracle_run, signingSharePolicy,
    Finset.notMem_empty, not_false_eq_true, ↓reduceIte, singleShareBreakScheme,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, PMF.pure_bind]
  have hnotfresh : ¬ freshUnqueriedMsg [(((0 : Fin 2), true), some true)] true := by
    intro h
    exact h (((0 : Fin 2), true), some true) (by simp) rfl
  simp [hnotfresh]

theorem thresholdEufCma_singleShareBreak_eq_true :
    ProbComp.eval (thresholdEufCmaExperiment singleShareBreakScheme queryOneForger) =
      PMF.pure true := by
  change ProbComp.eval (do
    let (corrupt, _) ← pure (∅, ())
    let (vk, sk) ← singleShareBreakScheme.keyGen
    let ((m, sig), log) ←
      (queryOneForger.forge () vk (corruptKeys corrupt sk)).runLogWith
        (signingSharePolicy singleShareBreakScheme corrupt sk)
    return decide (corrupt.card < singleShareBreakScheme.threshold) &&
      decide (freshThresholdMsg singleShareBreakScheme corrupt log m) &&
      singleShareBreakScheme.verify vk m sig) = PMF.pure true
  simp only [queryOneForger, ProbOracleComp.runLogWith, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
    StateT.run_pure, ProbOracleComp.logOracle_run, signingSharePolicy,
    Finset.notMem_empty, not_false_eq_true, ↓reduceIte, singleShareBreakScheme,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, PMF.pure_bind]
  have hcard :
      (queriedHonestParties ∅ true [(((0 : Fin 2), true), some true)]).card ≤ 1 := by
    simp only [queriedHonestParties]
    decide
  simp [freshThresholdMsg, hcard]

theorem eufCma_lt_thresholdEufCma_queryOne :
    (eufCmaExperiment singleShareBreakScheme queryOneForger).succProbability <
      (thresholdEufCmaExperiment singleShareBreakScheme queryOneForger).succProbability := by
  rw [Experiment.succProbability, eufCma_singleShareBreak_eq_false]
  rw [Experiment.succProbability, thresholdEufCma_singleShareBreak_eq_true]
  simp [Game.succProbability]

end CslibFrontierTests.ThresholdSignature
