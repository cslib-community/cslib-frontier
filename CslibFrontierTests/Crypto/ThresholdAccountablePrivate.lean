/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.Threshold.AccountablePrivate -- shake: keep
import CslibFrontier.Crypto.Protocols.Threshold.AccountablePrivate.Word
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for Accountable and Private Threshold Signatures

Concrete computable threshold schemes (with separate `VK` and `PKC`), Attack Game 22.3 / 22.4 /
22.9 boundary checks, uniform randomized victim-guessing checks, and `assumptions.md` nonvacuity
witnesses for `CslibFrontier.Crypto.Protocols.Threshold.AccountablePrivate` ([BonehShoup2023],
Version 0.6, Section 22.2.5; coalition signing and game probabilities use `noncomputable`
`ProbComp.sampleEach` / `PMF` semantics):

1. **Concrete `(2, 3)` Shamir-like private threshold scheme over `ZMod 5` (`shamir23Scheme`):**
   - Separate `VK = ZMod 5` (master key `k`) and `PKC = Fin 3 → ZMod 5` (per-party share keys
     `k + a * shamirPoint i`), with `combine` checking shares against `pkc` and blaming bad shares.
   - Coalition-independent signing (`some (k * (m + 1))`) yields `ptsAdvantage = 0` against
     `regularOfCoalitionIndep` in Attack Game 22.4 while keeping `pkc` private inside `S₁`'s secret
     key (`shamir23Scheme_pts_private`).
   - Negative boundaries: unauthorized `{0}` returns `.blame ∅` (`none` in `ptsExperiment`), a
     corrupted share blames `{0}`, and authorized corrupt `{0, 1}` is rejected with `PMF.pure false`
     in `thresholdEufCmaExperiment`.
2. **Toy coalition-tagged `(2, 3)` ATS (`shamir23ATS`, explicitly framing-insecure for `t < n`):**
   - Test-only `toyTagCoalition` wrapper verifies/traces `(J, σ)` (`TraceCorrect`,
     `TraceSubsetCorrect`, `TraceSound`), achieves Attack Game 22.4 advantage `≥ 3 / 4` against
     *every* regular signature scheme `S₁`, and proves framing insecurity for `t < n`
     (`toyTagCoalition_framable`).
3. **`t = n = 3` fixed-parameter coexistence (`shamir33ATS`):**
   - Under `threshold = 3` on `Fin 3`, `TraceCorrect` and fixed-parameter coalition privacy
     (`ptsAdvantage = 0` against `regularOfCoalitionIndep`) coexist.
4. **Nonvacuity, `TraceSound` necessity, and forwarding / randomized-guessing witnesses:**
   - `not_victimFramingSecure_framableATS`: nonvacuity witness for
     `Protocols.Threshold.Signature.VictimFramingSecure` in
     `manual/programs-crypto-and-probability/assumptions.md`.
   - `noTraceATS_necessity_of_traceSound`: `thresholdEufCmaExperiment` succeeds with probability `1`
     while `victimFramingExperiment` has probability `0` when `trace = none`.
   - `sound_reduction_witness`: 1-query `VictimFramingAdversary` exercising `toStaticForger` query
     forwarding via `eval_multiVictimFraming_toStaticForger`.
   - `randomized_victim_reduction_witness`: concrete `StaticForger` exercising the uniform
     randomized victim-guessing reduction `toVictimFraming` on `framableATS` (`1 ≤ 3 * (2 / 3)`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ThresholdAccountablePrivate

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.Threshold
open Cslib.Crypto.Protocols.Threshold.Signature Cslib.Probability
open scoped ENNReal NNReal

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Test-only coalition-tagging ATS wrapper (explicitly **framing-insecure** whenever `t < n`,
since an authorized coalition can swap the untrusted tag `J` to frame another party). -/
def toyTagCoalition {Party VK PKC SK M Share Sig : Type} [Fintype Party] [DecidableEq Party]
    (S : Scheme Party VK PKC SK M Share Sig) :
    AccountableScheme Party VK PKC SK M Share (Finset Party × Sig) where
  threshold := S.threshold
  keyGen := S.keyGen
  signShare := S.signShare
  verify vk m p := decide (S.threshold ≤ p.fst.card) && S.verify vk m p.snd
  combine pkc m shares :=
    match S.combine pkc m shares with
    | .signature sig => .signature (submittedParties shares, sig)
    | .blame culprits => .blame culprits
  trace vk m p :=
    if S.threshold ≤ p.fst.card && S.verify vk m p.snd then some p.fst else none

private theorem toyTagCoalition_traceSound {Party VK PKC SK M Share Sig : Type}
    [Fintype Party] [DecidableEq Party] (S : Scheme Party VK PKC SK M Share Sig) :
    (toyTagCoalition S).TraceSound := by
  intro vk pkc sk _ m p hp
  simp only [toyTagCoalition, Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨p.fst, by simp [toyTagCoalition, hp.left, hp.right], hp.left⟩

private theorem toyTagCoalition_traceSubsetCorrect {Party VK PKC SK M Share Sig : Type}
    [Fintype Party] [DecidableEq Party] (S : Scheme Party VK PKC SK M Share Sig)
    (hcorr : S.Correct) : (toyTagCoalition S).TraceSubsetCorrect := by
  intro vk pkc sk hkeys J hJ m optTag hopt
  simp only [toyTagCoalition, Scheme.signCoalition, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, ProbComp.mem_support_sampleEach_iff] at hopt
  obtain ⟨shares, hshares, rfl⟩ := hopt
  let shareMap : Party → Option Share := fun i =>
    if hi : i ∈ J then some (shares ⟨i, hi⟩) else none
  obtain ⟨sig, hcomb, hver⟩ := hcorr vk pkc sk m J shareMap hkeys hJ
    (fun i hi => ⟨shares ⟨i, hi⟩, hshares ⟨i, hi⟩, by simp [shareMap, hi]⟩)
    (fun i hi => by simp [shareMap, hi])
  have hsub : submittedParties shareMap = J := by
    ext i
    by_cases hi : i ∈ J <;> simp [shareMap, hi]
  have hJt : S.threshold ≤ J.card := hJ
  refine ⟨(J, sig), J, ?_, ?_, ?_, hJ, Finset.Subset.rfl⟩
  · simp [shareMap, hcomb, hsub]
  · simp [toyTagCoalition, hJt, hver]
  · simp [toyTagCoalition, hJt, hver]

private theorem toyTagCoalition_traceCorrect {Party VK PKC SK M Share Sig : Type}
    [Fintype Party] [DecidableEq Party] (S : Scheme Party VK PKC SK M Share Sig)
    (hcorr : S.Correct) : (toyTagCoalition S).TraceCorrect := by
  intro vk pkc sk hkeys J hJ m optTag hopt
  obtain ⟨sig, J', h1, h2, h3, h4, h5⟩ :=
    toyTagCoalition_traceSubsetCorrect S hcorr vk pkc sk hkeys J hJ.ge m optTag hopt
  have hEq : J' = J := Finset.eq_of_subset_of_card_le h5 (hJ.symm ▸ h4)
  exact ⟨sig, h1, h2, hEq ▸ h3⟩

/-- Evaluation points `1, 2, 3 ∈ ZMod 5` for the 3-party Shamir toy threshold scheme. -/
def shamirPoint (i : Fin 3) : ZMod 5 :=
  (i.val : ZMod 5) + 1

/-- Two-point Lagrange combination at `0` for the first two submitted indices `i₀, i₁ : Fin 3`. -/
def lagrangeCombineTwo (shares : Fin 3 → Option (ZMod 5)) : Option (ZMod 5) :=
  match ([0, 1, 2] : List (Fin 3)).filter (fun i => (shares i).isSome) with
  | i₀ :: i₁ :: _ =>
    match shares i₀, shares i₁ with
    | some s₀, some s₁ =>
      some (shamirPoint i₁ * (shamirPoint i₁ - shamirPoint i₀)⁻¹ * s₀ +
        (-shamirPoint i₀) * (shamirPoint i₁ - shamirPoint i₀)⁻¹ * s₁)
    | _, _ => none
  | _ => none

/-- Computable `(2, 3)` Shamir-like threshold scheme over `ZMod 5` with separate master public key
`VK = ZMod 5` and per-party combiner key `PKC = Fin 3 → ZMod 5`: `combine` validates submitted
shares against `pkc` (blaming invalid submitters) and combines valid coalitions of size `≥ 2` to
the coalition-independent signature `k * (m + 1)`. -/
def shamir23Scheme : Scheme (Fin 3) (ZMod 5) (Fin 3 → ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5)
    where
  threshold := 2
  keyGen := do
    let kFin ← ProbComp.unifFin 4
    let aFin ← ProbComp.unifFin 4
    let k : ZMod 5 := (kFin.val : ZMod 5)
    let a : ZMod 5 := (aFin.val : ZMod 5)
    let shares : Fin 3 → ZMod 5 := fun i => k + a * shamirPoint i
    return (k, shares, shares)
  signShare sk m := pure (sk * (m + 1))
  verify vk m sig := decide (sig = vk * (m + 1))
  combine pkc m shares :=
    let sub := submittedParties shares
    let bad := sub.filter fun i => shares i ≠ some (pkc i * (m + 1))
    if bad.Nonempty then .blame bad
    else if 2 ≤ sub.card then
      match lagrangeCombineTwo shares with
      | some sig => .signature sig
      | none => .blame ∅
    else .blame ∅

private theorem lagrangeCombineTwo_eq_of_authorized (k a m : ZMod 5)
    (J : Finset (Fin 3)) (hJ : 2 ≤ J.card) :
    lagrangeCombineTwo (fun i => if i ∈ J then some ((k + a * shamirPoint i) * (m + 1)) else none) =
      some (k * (m + 1)) := by
  have h5 : (5 : ZMod 5) = 0 := ZMod.natCast_self 5
  have h2inv : (2 : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right (by decide)
  have hcases : J = {0, 1, 2} ∨ J = {0, 1} ∨ J = {0, 2} ∨ J = {1, 2} :=
    (by decide : ∀ U : Finset (Fin 3), 2 ≤ U.card →
      U = {0, 1, 2} ∨ U = {0, 1} ∨ U = {0, 2} ∨ U = {1, 2}) J hJ
  rcases hcases with rfl | rfl | rfl | rfl
  · simp [lagrangeCombineTwo, shamirPoint]; norm_num; ring
  · simp [lagrangeCombineTwo, shamirPoint]; norm_num; ring
  · simp only [lagrangeCombineTwo, Fin.isValue, Finset.mem_insert, Finset.mem_singleton,
      shamirPoint]
    norm_num
    rw [h2inv]; linear_combination (k * (m + 1)) * h5
  · simp [lagrangeCombineTwo, shamirPoint]; norm_num; ring

private theorem shamir23_keyGen_support {vk : ZMod 5} {pkc sk : Fin 3 → ZMod 5}
    (hkeys : (vk, pkc, sk) ∈ (ProbComp.eval shamir23Scheme.keyGen).support) :
    ∃ a : ZMod 5, pkc = (fun i => vk + a * shamirPoint i) ∧ sk = pkc := by
  simp only [shamir23Scheme, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hkeys
  obtain ⟨kFin, _, aFin, _, rfl, rfl, hsk⟩ := hkeys
  exact ⟨(aFin.val : ZMod 5), rfl, hsk⟩

private theorem shamir23_combine_honest (vk a m : ZMod 5) (J : Finset (Fin 3)) (hJ : 2 ≤ J.card) :
    let pkc : Fin 3 → ZMod 5 := fun i => vk + a * shamirPoint i
    let shares : Fin 3 → Option (ZMod 5) := fun i =>
      if i ∈ J then some (pkc i * (m + 1)) else none
    shamir23Scheme.combine pkc m shares = .signature (vk * (m + 1)) := by
  intro pkc shares
  have hsub : submittedParties shares = J := by
    ext i; by_cases hi : i ∈ J <;> simp [shares, hi]
  have hbad : (submittedParties shares).filter
      (fun i => shares i ≠ some (pkc i * (m + 1))) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i hi
    rw [hsub] at hi
    simp [shares, hi]
  have hlag := lagrangeCombineTwo_eq_of_authorized vk a m J hJ
  change (if ((submittedParties shares).filter
      (fun i => shares i ≠ some (pkc i * (m + 1)))).Nonempty then _
    else if 2 ≤ (submittedParties shares).card then
      match lagrangeCombineTwo shares with
      | some sig => CombineResult.signature sig
      | none => CombineResult.blame ∅
    else CombineResult.blame ∅) = CombineResult.signature (vk * (m + 1))
  rw [hbad, hsub]
  simp only [Finset.not_nonempty_empty, ↓reduceIte, hJ, shares, pkc, hlag]

/-- `shamir23Scheme` satisfies `Scheme.Correct` across all coalitions of size `≥ 2`. -/
theorem shamir23Scheme_correct : shamir23Scheme.Correct := by
  intro vk pkc sk m J shares hkeys hJ hhon hzero
  obtain ⟨a, rfl, rfl⟩ := shamir23_keyGen_support hkeys
  have hsh : shares = fun i =>
      if i ∈ J then some ((vk + a * shamirPoint i) * (m + 1)) else none := by
    funext i
    by_cases hi : i ∈ J
    · obtain ⟨δ, hδ, hEq⟩ := hhon i hi
      simp only [shamir23Scheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hδ
      simp [hi, hEq, hδ]
    · simp [hi, hzero i hi]
  rw [hsh]
  exact ⟨vk * (m + 1), shamir23_combine_honest vk a m J hJ, by simp [shamir23Scheme]⟩

private theorem shamir23_signCoalition_eq {vk : ZMod 5} {pkc sk : Fin 3 → ZMod 5}
    (hkeys : (vk, pkc, sk) ∈ (ProbComp.eval shamir23Scheme.keyGen).support)
    (J : Finset (Fin 3)) (hJ : 2 ≤ J.card) (m : ZMod 5) :
    ProbComp.eval (shamir23Scheme.signCoalition pkc sk J m) = PMF.pure (some (vk * (m + 1))) := by
  obtain ⟨a, rfl, rfl⟩ := shamir23_keyGen_support hkeys
  simp only [Scheme.signCoalition]
  have hss : (fun i : J => shamir23Scheme.signShare ((vk + a * shamirPoint i.val)) m) =
      fun i : J => pure ((vk + a * shamirPoint i.val) * (m + 1)) := rfl
  rw [hss, ProbComp.eval_bind, ProbComp.eval_sampleEach_pure, PMF.pure_bind, ProbComp.eval_pure]
  have hfn : (fun i : Fin 3 =>
      if hi : i ∈ J then some ((vk + a * shamirPoint i) * (m + 1)) else none) =
      fun i : Fin 3 => if i ∈ J then some ((vk + a * shamirPoint i) * (m + 1)) else none := by
    funext i; by_cases hi : i ∈ J <;> simp [hi]
  rw [hfn, shamir23_combine_honest vk a m J hJ]

/-- `shamir23Scheme` has coalition-independent signing distributions, so it achieves exact advantage
`0` against `shamir23Scheme.regularOfCoalitionIndep` in Attack Game 22.4 (keeping `pkc` hidden
inside `S₁`'s secret key). -/
theorem shamir23Scheme_pts_private (A : PTSAdversary (Fin 3) (ZMod 5) (ZMod 5) (ZMod 5)) :
    shamir23Scheme.ptsAdvantage shamir23Scheme.regularOfCoalitionIndep A = 0 := by
  apply shamir23Scheme.ptsAdvantage_regularOfCoalitionIndep_eq_zero shamir23Scheme_correct
  intro vk pkc sk hkeys J₀ J₁ h₀ h₁ m
  rw [shamir23_signCoalition_eq hkeys J₀ h₀ m, shamir23_signCoalition_eq hkeys J₁ h₁ m]

-- Concrete `combine` checks on `shamir23Scheme`: valid coalitions combine to `4`, `{0}` blames
-- `∅`, and a corrupted share at party `0` blames `{0}`.
example :
    let pkc : Fin 3 → ZMod 5 := fun i => 3 + 4 * shamirPoint i
    let sharesFor (J : Finset (Fin 3)) : Fin 3 → Option (ZMod 5) :=
      fun i => if i ∈ J then some (pkc i * (2 + 1)) else none
    let badShares : Fin 3 → Option (ZMod 5) :=
      fun i => if i = 0 then some 0 else some (pkc i * (2 + 1))
    shamir23Scheme.combine pkc 2 (sharesFor {0, 1}) = .signature 4 ∧
    shamir23Scheme.combine pkc 2 (sharesFor {0, 2}) = .signature 4 ∧
    shamir23Scheme.combine pkc 2 (sharesFor {1, 2}) = .signature 4 ∧
    shamir23Scheme.combine pkc 2 (sharesFor Finset.univ) = .signature 4 ∧
    shamir23Scheme.combine pkc 2 (sharesFor {0}) = .blame ∅ ∧
    shamir23Scheme.combine pkc 2 badShares = .blame {0} := by
  have h4 : (3 : ZMod 5) * (2 + 1) = 4 := by decide
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide⟩
  · simpa [h4] using shamir23_combine_honest 3 4 2 {0, 1} (by decide)
  · simpa [h4] using shamir23_combine_honest 3 4 2 {0, 2} (by decide)
  · simpa [h4] using shamir23_combine_honest 3 4 2 {1, 2} (by decide)
  · simpa [h4] using shamir23_combine_honest 3 4 2 Finset.univ (by decide)

/-- Negative boundary test: a `StaticForger` corrupting an authorized coalition `{0, 1}` is
rejected with `PMF.pure false` in `thresholdEufCmaExperiment`, and querying `ptsExperiment` with
unauthorized `{0}` returns `none` identically for `b = false` and `b = true`. -/
theorem boundaries_corrupt_and_unauthorized :
    let B : StaticForger (Fin 3) (ZMod 5) (Fin 3 → ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5)
        Unit :=
      { choose := pure ({0, 1}, ()), forge := fun _ _ _ _ => pure (0, 0) }
    let A : PTSAdversary (Fin 3) (ZMod 5) (ZMod 5) (ZMod 5) := fun _ => do
      let sigOpt ← ProbOracleComp.query
        (spec := fun _ : ZMod 5 × Finset (Fin 3) => Option (ZMod 5)) (2, {0})
      return sigOpt.isSome
    ProbComp.eval (thresholdEufCmaExperiment shamir23Scheme B) = PMF.pure false ∧
    shamir23Scheme.ptsAdvantage shamir23Scheme.regularOfCoalitionIndep A = 0 := by
  have hunauth : ¬ shamir23Scheme.threshold ≤ ({0} : Finset (Fin 3)).card := by decide
  refine ⟨?_, ?_⟩
  · simp only [thresholdEufCmaExperiment, unforgeableExperimentOn, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, ProbOracleComp.runLogWith, ProbOracleComp.runState_pure,
      StateT.run_pure]
    have hnotlt : ¬ (2 : ℕ) < shamir23Scheme.threshold := by decide
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun _ _ => by
      simp [hnotlt]).trans (by simp)
  · have hrun : ∀ b : Bool,
        ProbComp.eval (shamir23Scheme.ptsExperiment shamir23Scheme.regularOfCoalitionIndep
          (fun _ => do
            let sigOpt ← ProbOracleComp.query
              (spec := fun _ : ZMod 5 × Finset (Fin 3) => Option (ZMod 5)) (2, {0})
            return sigOpt.isSome) b) =
        PMF.pure false := by
      intro b
      cases b
      · simp only [Scheme.ptsExperiment, Bool.false_eq_true, ↓reduceIte, Fin.isValue,
          bind_pure_comp, ProbOracleComp.run_map, ProbOracleComp.run_query, hunauth, map_pure,
          Option.isSome_none, ProbComp.eval_map]
        exact PMF.map_const _ false
      · simp only [Scheme.ptsExperiment, ↓reduceIte, Fin.isValue, bind_pure_comp,
          ProbOracleComp.run_map, ProbOracleComp.run_query, hunauth, map_pure, Option.isSome_none,
          ProbComp.eval_map]
        exact PMF.map_const _ false
    simp only [Scheme.ptsAdvantage, Experiment.advantage, hrun false, hrun true,
      Game.advantage_self]

/-- Toy coalition-tagged `(2, 3)` ATS obtained by wrapping `shamir23Scheme` (framing-insecure). -/
def shamir23ATS :
    AccountableScheme (Fin 3) (ZMod 5) (Fin 3 → ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5)
      (Finset (Fin 3) × ZMod 5) :=
  toyTagCoalition shamir23Scheme

/-- `shamir23ATS` satisfies `TraceCorrect`, `TraceSubsetCorrect`, and `TraceSound`, and separates
ATS from fixed-parameter PTS with advantage `≥ 3 / 4` against every regular signature scheme `S₁`
on `{0, 1}` vs `{1, 2}`. -/
theorem shamir23ATS_trace_and_separation {SK₁ : Type}
    (S₁ : Cslib.Crypto.Signature.Scheme (ZMod 5) SK₁ (ZMod 5) (Finset (Fin 3) × ZMod 5)) :
    shamir23ATS.TraceCorrect ∧
    shamir23ATS.TraceSubsetCorrect ∧
    shamir23ATS.TraceSound ∧
    shamir23ATS.trace 3 2 ({0, 1}, 4) = some {0, 1} ∧
    shamir23ATS.trace 3 2 ({1, 2}, 4) = some {1, 2} ∧
    shamir23ATS.verify 3 2 (∅, 4) = false ∧
    shamir23ATS.trace 3 2 (∅, 4) = none ∧
    (3 / 4 : ℝ≥0) ≤ shamir23ATS.toScheme.ptsAdvantage S₁
      (shamir23ATS.traceSubsetAdversary {0, 1} {1, 2} 2) := by
  have hc := toyTagCoalition_traceCorrect shamir23Scheme shamir23Scheme_correct
  have hsub := toyTagCoalition_traceSubsetCorrect shamir23Scheme shamir23Scheme_correct
  have hs := toyTagCoalition_traceSound shamir23Scheme
  have hsep := shamir23ATS.ptsAdvantage_traceSubsetAdversary_ge hsub
    (J₀ := {0, 1}) (J₁ := {1, 2}) (by decide) (by decide) (by decide) 2 S₁
  refine ⟨hc, hsub, hs, ?_, ?_, ?_, ?_, hsep⟩ <;>
    · simp only [shamir23ATS, toyTagCoalition, shamir23Scheme]; decide

/-- Framing insecurity of `toyTagCoalition` when `t < n`: authorized `{1, 2}` uses `pkc` and its
keys to compute a valid signature on `m = 2`, swaps the tag to `{0, 1}`, and frames innocent party
`0` without querying `0`'s oracle (`succProbability = 1`). -/
theorem toyTagCoalition_framable :
    let A : VictimFramingAdversary (Fin 3) (ZMod 5) (Fin 3 → ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5)
        (Finset (Fin 3) × ZMod 5) Unit :=
      { choose := pure (0, ())
        forge := fun _ _ pkc keys => do
          let s₁ ← ProbOracleComp.sample (shamir23Scheme.signShare ((keys 1).getD 0) 2)
          let s₂ ← ProbOracleComp.sample (shamir23Scheme.signShare ((keys 2).getD 0) 2)
          let shares : Fin 3 → Option (ZMod 5) := fun i =>
            if i = 1 then some s₁ else if i = 2 then some s₂ else none
          let sig := match shamir23Scheme.combine pkc 2 shares with
            | .signature σ => σ
            | .blame _ => 0
          return (2, ({0, 1}, sig)) }
    (victimFramingExperiment shamir23ATS A).succProbability = 1 := by
  intro A
  have heq : ProbComp.eval (victimFramingExperiment shamir23ATS A) = PMF.pure true := by
    simp only [victimFramingExperiment, A, ProbOracleComp.runLog, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_sample, ProbOracleComp.runState_pure, StateT.run_bind,
      StateT.run_lift, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind]
    change (ProbComp.eval shamir23Scheme.keyGen).bind _ = PMF.pure true
    simp only [shamir23Scheme, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    rw [← PMF.bind_const (ProbComp.eval (ProbComp.unifFin 4)) (PMF.pure true)]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun kFin _ => ?_
    rw [← PMF.bind_const (ProbComp.eval (ProbComp.unifFin 4)) (PMF.pure true)]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun aFin _ => ?_
    have hsh : (fun i : Fin 3 =>
        if i = 1 then some ((corruptKeys (Finset.univ.erase 0)
            (fun j => (kFin.val : ZMod 5) + (aFin.val : ZMod 5) * shamirPoint j) 1).getD 0 *
            (2 + 1))
        else if i = 2 then some ((corruptKeys (Finset.univ.erase 0)
            (fun j => (kFin.val : ZMod 5) + (aFin.val : ZMod 5) * shamirPoint j) 2).getD 0 *
            (2 + 1))
        else none) =
        fun i : Fin 3 => if i ∈ ({1, 2} : Finset (Fin 3)) then
          some (((kFin.val : ZMod 5) + (aFin.val : ZMod 5) * shamirPoint i) * (2 + 1))
        else none := by
      funext i; fin_cases i <;> simp [corruptKeys]
    have hcomb := shamir23_combine_honest (kFin.val : ZMod 5) (aFin.val : ZMod 5) 2 {1, 2}
      (by decide)
    change PMF.pure (victimFramingWin shamir23ATS 0 (kFin.val : ZMod 5) 2
      ({0, 1}, match shamir23Scheme.combine _ 2 _ with
        | .signature σ => σ | .blame _ => 0) []) = PMF.pure true
    rw [hsh, hcomb]
    simp [victimFramingWin, shamir23ATS, toyTagCoalition, shamir23Scheme]
  simp [Experiment.succProbability, Game.succProbability, heq]

/-- Unanimous `(3, 3)` Shamir threshold scheme (`threshold = 3` on `Fin 3`). -/
def shamir33Scheme : Scheme (Fin 3) (ZMod 5) (Fin 3 → ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5) :=
  { shamir23Scheme with threshold := 3 }

private theorem shamir33Scheme_correct : shamir33Scheme.Correct := by
  intro vk pkc sk m J shares hkeys hJ hhon hzero
  have hJ2 : shamir23Scheme.threshold ≤ J.card := by
    change 3 ≤ J.card at hJ
    change 2 ≤ J.card
    omega
  exact shamir23Scheme_correct vk pkc sk m J shares hkeys hJ2 hhon hzero

/-- Toy coalition-tagged `(3, 3)` ATS where `Finset.univ` is the unique authorized coalition. -/
def shamir33ATS :
    AccountableScheme (Fin 3) (ZMod 5) (Fin 3 → ZMod 5) (ZMod 5) (ZMod 5) (ZMod 5)
      (Finset (Fin 3) × ZMod 5) :=
  toyTagCoalition shamir33Scheme

/-- At `t = n = 3`, `TraceCorrect` and fixed-parameter coalition privacy (`ptsAdvantage = 0`
against `regularOfCoalitionIndep`, plus `Scheme.FixedParamsPrivate.of_unanimous`) coexist. -/
theorem shamir33ATS_coexistence
    (A : PTSAdversary (Fin 3) (ZMod 5) (ZMod 5) (Finset (Fin 3) × ZMod 5)) :
    shamir33ATS.TraceCorrect ∧
      shamir33ATS.toScheme.ptsAdvantage
        shamir33ATS.toScheme.regularOfCoalitionIndep A = 0 := by
  have hc := toyTagCoalition_traceCorrect shamir33Scheme shamir33Scheme_correct
  refine ⟨hc, ?_⟩
  apply shamir33ATS.toScheme.ptsAdvantage_regularOfCoalitionIndep_eq_zero
  · intro vk pkc sk m J shares hkeys hJ hhon hzero
    obtain ⟨sig, hcomb, hver⟩ := shamir33Scheme_correct vk pkc sk m J shares hkeys hJ hhon hzero
    have hsub : submittedParties shares = J := by
      ext i
      rw [mem_submittedParties, Option.isSome_iff_ne_none]
      exact ⟨fun hne => by by_contra hi; exact hne (hzero i hi),
        fun hi => by obtain ⟨δ, _, hEq⟩ := hhon i hi; simp [hEq]⟩
    have hJt : shamir33Scheme.threshold ≤ J.card := hJ
    exact ⟨(J, sig), by simp [shamir33ATS, toyTagCoalition, hcomb, hsub],
      by simp [shamir33ATS, toyTagCoalition, hJt, hver]⟩
  · intro vk pkc sk _ J₀ J₁ h₀ h₁ m
    have h0' : J₀ = Finset.univ := Finset.eq_univ_of_card J₀
      (Nat.le_antisymm ((Finset.card_le_univ J₀).trans_eq (Fintype.card_fin 3)) h₀)
    have h1' : J₁ = Finset.univ := Finset.eq_univ_of_card J₁
      (Nat.le_antisymm ((Finset.card_le_univ J₁).trans_eq (Fintype.card_fin 3)) h₁)
    rw [h0', h1']

/-- Trivial framing boundary scheme: `verify` always accepts and `trace` always blames `{0, 1}`. -/
def framableATS : AccountableScheme (Fin 3) Unit Unit Unit (ZMod 5) Unit Unit where
  threshold := 2
  keyGen := pure ((), (), fun _ => ())
  signShare _ _ := pure ()
  verify _ _ _ := true
  combine _ _ _ := .signature ()
  trace _ _ _ := some {0, 1}

/-- Nonvacuity witness for `Protocols.Threshold.Signature.VictimFramingSecure` in
`manual/programs-crypto-and-probability/assumptions.md`: zero-query adversary targeting
`victim = 0 ∈ {0, 1}` succeeds with probability `1`. -/
theorem not_victimFramingSecure_framableATS :
    ¬ VictimFramingSecure (fun _ => framableATS) (fun {_} _ => True) := by
  intro hsec
  let B : ∀ (_κ : ℕ), VictimFramingAdversary (Fin 3) Unit Unit Unit (ZMod 5) Unit Unit Unit :=
    fun _ => { choose := pure (0, ()), forge := fun _ _ _ _ => pure (0, ()) }
  have hneg := (hsec (τ := fun _ => Unit)).negligible_succProbability B True.intro
  have hone : ∀ (κ : ℕ), Game.succProbability (ProbComp.eval
      (victimFramingExperiment framableATS (B κ))) = 1 := by
    intro κ
    have heq : ProbComp.eval (victimFramingExperiment framableATS (B κ)) = PMF.pure true := by
      simp [victimFramingExperiment, framableATS, B, ProbOracleComp.runLog,
        ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure, victimFramingWin]
    simp [Game.succProbability, heq]
  have hconst : (fun κ => Game.succProbability (ProbComp.eval
      (victimFramingExperiment framableATS (B κ)))) = fun _ => 1 := funext hone
  rw [hconst] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- Non-trace-sound boundary scheme: `verify` accepts every forgery (`thresholdEufCmaExperiment`
succeeds with probability `1`), yet `trace` always returns `none` so `victimFramingExperiment` has
probability `0` for every adversary—demonstrating why `TraceSound` is essential. -/
def noTraceATS : AccountableScheme (Fin 3) Unit Unit Unit (ZMod 5) Unit Unit where
  threshold := 2
  keyGen := pure ((), (), fun _ => ())
  signShare _ _ := pure ()
  verify _ _ _ := true
  combine _ _ _ := .signature ()
  trace _ _ _ := none

theorem noTraceATS_necessity_of_traceSound {τ : Type}
    (B : VictimFramingAdversary (Fin 3) Unit Unit Unit (ZMod 5) Unit Unit τ) :
    let A : StaticForger (Fin 3) Unit Unit Unit (ZMod 5) Unit Unit Unit :=
      { choose := pure ({0}, ()), forge := fun _ _ _ _ => pure (0, ()) }
    (thresholdEufCmaExperiment noTraceATS.toScheme A).succProbability = 1 ∧
    (victimFramingExperiment noTraceATS B).succProbability = 0 := by
  constructor
  · have hwin : ProbComp.eval (thresholdEufCmaExperiment noTraceATS.toScheme
        { choose := pure ({0}, ()), forge := fun _ _ _ _ => pure (0, ()) }) = PMF.pure true := by
      simp [thresholdEufCmaExperiment, unforgeableExperimentOn, noTraceATS,
        ProbOracleComp.runLogWith, ProbOracleComp.runState_pure, StateT.run_pure,
        ProbComp.eval_pure, freshThresholdMsg, queriedHonestParties]
    simp [Experiment.succProbability, Game.succProbability, hwin]
  · have heq : ProbComp.eval (victimFramingExperiment noTraceATS B) = PMF.pure false := by
      simp only [victimFramingExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
      refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun ⟨v, st⟩ _ => ?_).trans
        (by simp)
      refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun ⟨vk, pkc, sk⟩ _ =>
        ?_).trans (by simp)
      refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun ⟨⟨m, sig⟩, log⟩ _ =>
        by simp [victimFramingWin, noTraceATS]).trans (by simp)
    simp [Experiment.succProbability, Game.succProbability, heq]

/-- Single-query victim-framing adversary for `framableATS` witnessing `sound_reduction_witness`. -/
def queryFramingAdv : VictimFramingAdversary (Fin 3) Unit Unit Unit (ZMod 5) Unit Unit Unit where
  choose := pure (0, ())
  forge _ _ _ _ := do let _ ← ProbOracleComp.query 1; return (0, ())

/-- Multi-victim vs. single-victim 1-query forwarding witness: on `framableATS` (`trace` blaming
`{0, 1}`), `queryFramingAdv` querying message `1` for `victim = 0` and its `toStaticForger`
embedding both win Attack Game 22.3 with probability `1`. -/
theorem sound_reduction_witness :
    (victimFramingExperiment framableATS queryFramingAdv).succProbability = 1 ∧
    (multiVictimFramingExperiment framableATS queryFramingAdv.toStaticForger).succProbability =
      1 := by
  have hsingle : ProbComp.eval (victimFramingExperiment framableATS queryFramingAdv) =
      PMF.pure true := by
    simp only [victimFramingExperiment, framableATS, queryFramingAdv, ProbOracleComp.runLog,
      bind_pure_comp, ProbOracleComp.runState_map, ProbOracleComp.runState_query, StateT.run_map,
      map_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, victimFramingWin]
    simp [StateT.run]
  have hb : (victimFramingExperiment framableATS queryFramingAdv).succProbability = 1 := by
    simp [Experiment.succProbability, Game.succProbability, hsingle]
  refine ⟨hb, ?_⟩
  have hev := eval_multiVictimFraming_toStaticForger framableATS queryFramingAdv
  simpa [Experiment.succProbability, Game.succProbability, hev] using hb

/-- Concrete witness for the uniform randomized victim-guessing reduction `toVictimFraming`: on
`framableATS` (`trace` blaming `{0, 1}`), a `StaticForger` corrupting `{2}` wins both
`thresholdEufCmaExperiment` and `multiVictimFramingExperiment` with probability `1`, while the
uniform randomized victim-guessing reduction `toVictimFraming` wins `victimFramingExperiment` with
probability `2 / 3` (`1 ≤ 3 * (2 / 3)`). -/
theorem randomized_victim_reduction_witness :
    let A : StaticForger (Fin 3) Unit Unit Unit (ZMod 5) Unit Unit Unit :=
      { choose := pure ({2}, ()), forge := fun _ _ _ _ => pure (0, ()) }
    (thresholdEufCmaExperiment framableATS.toScheme A).succProbability = 1 ∧
    (multiVictimFramingExperiment framableATS A).succProbability = 1 ∧
    (victimFramingExperiment framableATS (toVictimFraming framableATS.toScheme A)).succProbability =
      2 / 3 := by
  intro A
  have hth : ProbComp.eval (thresholdEufCmaExperiment framableATS.toScheme A) = PMF.pure true := by
    simp [thresholdEufCmaExperiment, unforgeableExperimentOn, framableATS, A,
      ProbOracleComp.runLogWith, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
      freshThresholdMsg, queriedHonestParties]
  have hmul : ProbComp.eval (multiVictimFramingExperiment framableATS A) = PMF.pure true := by
    simp only [multiVictimFramingExperiment, framableATS, A, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, ProbOracleComp.runLogWith, ProbOracleComp.runState_pure,
      StateT.run_pure, multiVictimFramingWin]
    congr 1
  have hvf : (ProbComp.eval (victimFramingExperiment framableATS
      (toVictimFraming framableATS.toScheme A))) true = (2 : ℝ≥0∞) / 3 := by
    simp only [victimFramingExperiment, toVictimFraming, framableATS, A, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, ProbOracleComp.simulate_pure,
      ProbOracleComp.runLog, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_uniform,
      PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, victimFramingWin, Bool.true_and,
      Fin.sum_univ_three, Fintype.card_fin, Nat.cast_ofNat]
    have h0 : ((0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) := by decide
    have h1 : ((1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) := by decide
    have h2 : ¬ ((2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) := by decide
    simp only [h0, h1, h2, decide_true, decide_false, List.map_nil, List.not_mem_nil,
      not_false_eq_true, Bool.and_true, PMF.pure_apply, ↓reduceIte,
      Bool.true_eq_false, mul_one, mul_zero, add_zero]
    rw [← two_mul, div_eq_mul_inv]
  refine ⟨by simp [Experiment.succProbability, Game.succProbability, hth],
    by simp [Experiment.succProbability, Game.succProbability, hmul], ?_⟩
  simp only [Experiment.succProbability, Game.succProbability, hvf]
  rw [ENNReal.toNNReal_div, ENNReal.toNNReal_ofNat, ENNReal.toNNReal_ofNat]

section WordConcrete

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private def framableWordATS : WordAccountableScheme where
  numParties _ := 3
  threshold _ := 2
  keyGen _ := pure ([], [], [[], [], []])
  signShare _ _ _ := pure []
  verify _ _ _ _ := true
  combine _ _ _ _ := .signature []
  trace _ _ _ _ := some [0, 1]

private def framableWordStaticForger : WordStaticForger where
  choose n := pure ([], encUnary n)
  forge _ raw :=
    match decStaticForgeInput.decode raw with
    | some (st, vk, pkc, otherKeys) =>
      let req := encProd encUnary encBits (0, st)
      (fun reply => (true :: (vk ++ pkc ++ st), (otherKeys.getD 0 none).getD [] ++ reply)) <$>
        (List.take 2 <$> ProbOracleComp.query ((), req))
    | none => pure ([], [])

private theorem isPPT_framableWordStaticForger : framableWordStaticForger.IsPPT := by
  constructor
  · dsimp only [framableWordStaticForger]
    realize_ppt
  · dsimp only [IsOraclePPT, framableWordStaticForger]
    have hq :
        IsOraclePPTOn (encProd (encProd encUnary encBits) encStaticForgeInput) encBits
          fun p => List.take 2 <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
              ((), encProd encUnary encBits (0, p.2.1)) :=
      IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
    have _ := decStaticForgeInput.computable
    option_match_to_elim
    realize_ppt

private def framableWordVictimAdv : WordVictimFramingAdversary where
  choose n := pure (0, encUnary n)
  forge _ raw :=
    match decStaticForgeInput.decode raw with
    | some (st, vk, pkc, otherKeys) =>
      (fun reply => (true :: (vk ++ pkc ++ st), (otherKeys.getD 1 none).getD [] ++ reply)) <$>
        (List.take 2 <$> ProbOracleComp.query ((), st))
    | none => pure ([], [])

private theorem isPPT_framableWordVictimAdv : framableWordVictimAdv.IsPPT := by
  constructor
  · dsimp only [framableWordVictimAdv]
    realize_ppt
  · dsimp only [IsOraclePPT, framableWordVictimAdv]
    have hq :
        IsOraclePPTOn (encProd (encProd encUnary encBits) encStaticForgeInput) encBits
          fun p => List.take 2 <$>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), p.2.1) :=
      IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
    have _ := decStaticForgeInput.computable
    option_match_to_elim
    realize_ppt

private theorem not_wordVictimFramingSecure_framableWordATS :
    ¬ framableWordATS.VictimFramingSecure := by
  intro hsec
  have hneg := hsec framableWordVictimAdv isPPT_framableWordVictimAdv
  have h1 : ∀ n,
      (framableWordATS.wordVictimFramingGame framableWordVictimAdv n).succProbability = 1 := by
    intro n
    have hnot : true :: encUnary n ≠ encUnary n := by
      intro heq
      have hlen := congrArg List.length heq
      simp at hlen
    have hrun :
        ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (wordVictimFramingOracle framableWordATS n []))
          (framableWordVictimAdv.forge n (encStaticForgeInput
            (encUnary n, [], [], [none, some [], some []])))).run []) =
        ProbOracleComp.runWith
          (fun q state => ProbComp.eval (wordVictimFramingOracle framableWordATS n [] q state))
          (framableWordVictimAdv.forge n (encStaticForgeInput
            (encUnary n, [], [], [none, some [], some []]))) [] :=
      ProbOracleComp.eval_runState _ _ []
    have hev : ProbComp.eval (framableWordATS.wordVictimFramingGame framableWordVictimAdv n) =
        PMF.pure true := by
      dsimp only [WordAccountableScheme.wordVictimFramingGame]
      rw [show framableWordVictimAdv.choose n = pure (0, encUnary n) from rfl,
        show framableWordATS.numParties n = 3 from rfl,
        show framableWordATS.keyGen n = pure ([], [], [[], [], []]) from rfl]
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, Nat.reduceLT, ↓reduceIte]
      rw [show (List.range 3).map (fun i =>
          if i = 0 then none else some (([[], [], []] : List (List Bool)).getD i [])) =
          [none, some [], some []] from rfl,
        show ([[], [], []] : List (List Bool)).getD 0 [] = [] from rfl, hrun]
      dsimp only [framableWordVictimAdv]
      simp only [decStaticForgeInput.decode_enc, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, wordVictimFramingOracle, framableWordATS, ProbComp.eval_map,
        ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq, PMF.pure_bind,
        List.contains_eq_mem, List.nil_append, List.not_mem_nil, hnot, decide_false,
        Bool.not_false, List.mem_cons, zero_ne_one, or_false, decide_true, Bool.and_true]
    simp only [Experiment.succProbability, Game.succProbability, hev, PMF.pure_apply, ↓reduceIte,
      ENNReal.toNNReal_one]
  have heq : (fun n => Game.advantage
      (ProbComp.eval (framableWordATS.wordVictimFramingGame framableWordVictimAdv n))
      (PMF.pure false)) = fun _ => (1 : ℝ≥0) := by
    funext n
    simp only [Game.advantage, Game.succProbability, h1 n, PMF.pure_apply, Bool.true_eq_false,
      ↓reduceIte, ENNReal.toNNReal_zero]
    norm_num
  rw [heq] at hneg
  exact not_negligible_const one_ne_zero hneg

private theorem not_wordThresholdStaticEUFCMA_framableWordATS :
    ¬ framableWordATS.ThresholdStaticEUFCMA := by
  intro hsec
  have hneg := hsec framableWordStaticForger isPPT_framableWordStaticForger
  have h1 : ∀ n,
      (framableWordATS.wordThresholdEufCmaGame framableWordStaticForger n).succProbability =
        1 := by
    intro n
    have hne : encUnary n ≠ true :: encUnary n := by
      intro heq
      have hlen := congrArg List.length heq
      simp at hlen
    have hrun :
        ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (wordThresholdSigningOracle framableWordATS n [] [[], [], []]))
          (framableWordStaticForger.forge n (encStaticForgeInput
            (encUnary n, [], [], [none, none, none])))).run []) =
        ProbOracleComp.runWith
          (fun q state =>
            ProbComp.eval (wordThresholdSigningOracle framableWordATS n [] [[], [], []] q state))
          (framableWordStaticForger.forge n (encStaticForgeInput
            (encUnary n, [], [], [none, none, none]))) [] :=
      ProbOracleComp.eval_runState _ _ []
    have hev :
        ProbComp.eval (framableWordATS.wordThresholdEufCmaGame framableWordStaticForger n) =
          PMF.pure true := by
      dsimp only [WordAccountableScheme.wordThresholdEufCmaGame]
      rw [show framableWordStaticForger.choose n = pure ([], encUnary n) from rfl,
        show framableWordATS.numParties n = 3 from rfl,
        show framableWordATS.keyGen n = pure ([], [], [[], [], []]) from rfl]
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
      rw [show (List.range 3).map (fun i =>
          if ([] : List ℕ).contains i then some (([[], [], []] : List (List Bool)).getD i [])
          else none) = [none, none, none] from rfl, hrun]
      dsimp only [framableWordStaticForger]
      simp only [decStaticForgeInput.decode_enc, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, wordThresholdSigningOracle, shareQueryDecoder.decode_enc,
        framableWordATS, Nat.reduceLT, List.contains_nil, Bool.not_false, Bool.false_eq_true,
        and_true, ↓reduceIte, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map, Prod.map_apply,
        id_eq, PMF.pure_bind, listToFinsetFin, wordQueriedHonestFinset, List.nil_append,
        List.filterMap_cons, List.filterMap_nil, List.not_mem_nil, not_false_eq_true, true_and,
        hne, ↓reduceDIte, List.toFinset_nil, Finset.filter_false, Finset.card_empty, zero_add,
        decide_true, Bool.and_true]
    simp only [Experiment.succProbability, Game.succProbability, hev, PMF.pure_apply, ↓reduceIte,
      ENNReal.toNNReal_one]
  have heq : (fun n => Game.advantage
      (ProbComp.eval (framableWordATS.wordThresholdEufCmaGame framableWordStaticForger n))
      (PMF.pure false)) = fun _ => (1 : ℝ≥0) := by
    funext n
    simp only [Game.advantage, Game.succProbability, h1 n, PMF.pure_apply, Bool.true_eq_false,
      ↓reduceIte, ENNReal.toNNReal_zero]
    norm_num
  rw [heq] at hneg
  exact not_negligible_const one_ne_zero hneg

example :
    (wordToVictimFraming framableWordATS (fun _ _ => 4) framableWordStaticForger).IsPPT ∧
    (∀ n,
      let _ : Nonempty (Fin (framableWordATS.numParties n)) :=
        ⟨⟨0, show 0 < 3 from by decide⟩⟩
      (dyadicSize (framableWordATS.numParties n) : ℝ) *
        (framableWordATS.wordVictimFramingGame
          (wordToVictimFraming framableWordATS
            (fun _ _ => 4) framableWordStaticForger) n).succProbability =
      (framableWordATS.numParties n : ℝ) *
        (victimFramingExperiment (framableWordATS.toAccountableScheme n)
          (toVictimFraming (framableWordATS.toAccountableScheme n).toScheme
            (framableWordStaticForger.toTyped framableWordATS n))).succProbability) ∧
    (framableWordATS.VictimFramingSecure → framableWordATS.ThresholdStaticEUFCMA) := by
  have hN : ComputableInPolyTime framableWordATS.numParties encUnary encUnary := by
    dsimp only [framableWordATS]
    realize_ppt
  have hcap : ComputableInPolyTime (fun _ : ℕ × ℕ => 4) (encProd encUnary encUnary) encUnary := by
    realize_ppt
  have hkey : IsPPTOn encUnary (encProd encBits (encProd encBits (encList encBits)))
      framableWordATS.keyGen := by
    dsimp only [framableWordATS]
    realize_ppt
  have hsign : IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      fun p => framableWordATS.signShare p.1 p.2.1 p.2.2 := by
    dsimp only [framableWordATS]
    realize_ppt
  have hsound : ∀ n, (framableWordATS.toAccountableScheme n).TraceSound := by
    intro n vk pkc sk _ m sig _
    refine ⟨listToFinsetFin 3 [0, 1], rfl, ?_⟩
    exact show 2 ≤ (listToFinsetFin 3 [0, 1]).card from by decide
  refine ⟨isPPT_wordToVictimFraming hN hcap hsign isPPT_framableWordStaticForger, fun n => ?_, ?_⟩
  · intro _
    refine succProbability_wordVictimFraming_eq_mul_toVictimFraming framableWordATS
      (fun _ _ => 4) framableWordStaticForger n ?_
    intro vk pkc skList _ v m σ hσ
    simp only [framableWordATS, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hσ
    subst hσ
    exact show (encSilentOption encBits (some [])).length ≤ 4 from by decide
  · exact WordAccountableScheme.VictimFramingSecure.thresholdStaticEUFCMA
      hN hkey hsign hsound

end WordConcrete

end CslibFrontierTests.Crypto.ThresholdAccountablePrivate
