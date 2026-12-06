/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.Malicious.Concrete
import CslibFrontier.Probability.PMF.Bind
import CslibFrontierTests.Crypto.MaliciousMPC

/-!
# Concrete tests for Malicious MPC security lifts and abstract cheating witnesses

Exercises the positive concrete security lifts on `idealXorRealModel`, `noisyConstModel`, and
`detectableFairXorModel` from `CslibFrontierTests/Crypto/MaliciousMPC.lean` (real-vs-ideal
delivery/fair indistinguishability, nonzero `ε = 1 / 4` bounds, computational recovery, abort
delivery, unfairness, and false-blame bounds), alongside test-local abstract cheating witnesses
rejecting particular corrupt executions.
-/

set_option linter.privateModule false

namespace Cslib.Crypto.Protocols.ConcreteMpcMaliciousTests

open Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Malicious
open CslibFrontierTests.Crypto.MaliciousMPC
open scoped ENNReal NNReal

/-! ### 1. Positive delivery, fairness, and blame regression on existing fixtures -/

/-- `idealXorRealModel` lifts through `StatisticallyMaliciousSecure.indistinguishableWithin`,
`ComputationallyMaliciousSecure.of_indistinguishableWithin`, and
`StatisticallyMaliciousSecure.abort_succWithin` with `0` concrete error across every `Within`,
and `noisyConstModel` lifts with nonzero `ε = 1 / 4`. -/
private theorem positive_idealXorRealModel_delivery_concrete {C : Finset (Fin 2)}
    (hC : C.card ≤ 2) (A : ∀ _lam, idealXorRealModel.Adv C) (t : Fin 2 → Bool)
    {Resource : Type*}
    (WithinD : ℕ → Resource →
      (∀ lam, ExecutionOutcome (Fin 2) (fun _ => Bool) C (idealXorRealModel.AdvOut (A lam)) →
        Game) → Prop)
    (WithinA : ℕ → Resource → (∀ _lam, idealXorRealModel.Adv C) → Prop) :
    (∃ S : ∀ _lam, IdealSimulator .delivery (Fin 2) (fun _ => Bool) (fun _ => Bool) C
        ((i : C) → Bool),
      Game.IndistinguishableWithin (maliciousRealGame (fun _ => idealXorRealModel) C A t)
        (maliciousIdealGame .delivery xorFunc C (fun _ => (i : C) → Bool) S t)
        WithinD (fun _ _ => 0)) ∧
      ComputationallyMaliciousSecure .delivery 2 (fun _ => idealXorRealModel) xorFunc
        (fun _ _ => True) (fun _ _ _ => True) (fun _ _ _ => True) ∧
      Game.SuccWithin (maliciousAbortGame (fun _ => idealXorRealModel) C t)
        WithinA (fun _ _ => 0) := by
  have hstat : ∀ _lam : ℕ, StatisticallyMaliciousSecure .delivery 2 0 idealXorRealModel xorFunc :=
    fun _ => perfectMaliciousSecure_idealXorRealModel.statisticallySecure
  obtain ⟨S, hS⟩ := StatisticallyMaliciousSecure.indistinguishableWithin hstat hC A
  refine ⟨⟨S, hS t WithinD⟩, ?_, StatisticallyMaliciousSecure.abort_succWithin hstat hC t WithinA⟩
  refine ComputationallyMaliciousSecure.of_indistinguishableWithin
    (fun _ _ _ (_ : Unit) _ => True) (fun _ _ _ _ => 0) (fun _ => True)
    (fun C' hC' A' _ => ?_) (fun _ _ _ _ _ _ => ⟨fun _ => (), trivial, fun _ => trivial⟩)
    (fun _ _ _ _ _ _ => negligible_zero)
  obtain ⟨S', hS'⟩ := StatisticallyMaliciousSecure.indistinguishableWithin hstat hC' A'
  exact ⟨S', trivial, fun t' => hS' t' (fun _ (_ : Unit) _ => True)⟩

/-- `noisyConstModel` lifts through `StatisticallyMaliciousSecure.indistinguishableWithin` and
`StatisticallyMaliciousSecure.abort_succWithin` with nonzero error `1 / 4`. -/
private theorem positive_noisyConstModel_delivery_concrete {C : Finset (Fin 2)}
    (hC : C.card ≤ 1) (A : ∀ _lam, noisyConstModel.Adv C) (t : Fin 2 → PUnit)
    {Resource : Type*}
    (WithinD : ℕ → Resource →
      (∀ lam, ExecutionOutcome (Fin 2) (fun _ => Bool) C (noisyConstModel.AdvOut (A lam)) →
        Game) → Prop)
    (WithinA : ℕ → Resource → (∀ _lam, noisyConstModel.Adv C) → Prop) :
    (∃ S : ∀ _lam, IdealSimulator .delivery (Fin 2) (fun _ => PUnit) (fun _ => Bool) C PUnit,
      Game.IndistinguishableWithin (maliciousRealGame (fun _ => noisyConstModel) C A t)
        (maliciousIdealGame .delivery constFalseFunc C (fun _ => PUnit) S t)
        WithinD (fun _ _ => (1 / 4 : ℝ≥0))) ∧
      Game.SuccWithin (maliciousAbortGame (fun _ => noisyConstModel) C t)
        WithinA (fun _ _ => (1 / 4 : ℝ≥0)) := by
  have hstat : ∀ _lam : ℕ,
      StatisticallyMaliciousSecure .delivery 1 ((1 / 4 : ℝ≥0) : ℝ≥0∞)
        noisyConstModel constFalseFunc :=
    fun _ => (show ((1 / 4 : ℝ≥0) : ℝ≥0∞) = 1 / 4 by norm_num) ▸
      statisticallyMaliciousSecure_noisyConstModel
  obtain ⟨S, hS⟩ := StatisticallyMaliciousSecure.indistinguishableWithin hstat hC A
  exact ⟨⟨S, hS t WithinD⟩, StatisticallyMaliciousSecure.abort_succWithin hstat hC t WithinA⟩

/-- `detectableFairXorModel` lifts via `StatisticallyDetectableFairSecure.falseBlame_succWithin`,
`StatisticallyMaliciousSecure.unfair_succWithin` (`.toFairSecure.statisticallySecure`), and
`StatisticallyMaliciousSecure.indistinguishableWithin` with `0` error. -/
private theorem positive_detectableFairXorModel_blame_and_fair_concrete {C : Finset (Fin 2)}
    (hC : C.card ≤ 1) (A : ∀ _lam, detectableFairXorModel.toRealModel.Adv C) (t : Fin 2 → Bool)
    {Resource : Type*}
    (WithinB : ℕ → Resource → (∀ _lam, detectableFairXorModel.Adv C) → Prop)
    (WithinU : ℕ → Resource → (∀ _lam, detectableFairXorModel.toRealModel.Adv C) → Prop)
    (WithinD : ℕ → Resource →
      (∀ lam, ExecutionOutcome (Fin 2) (fun _ => Bool) C
        (detectableFairXorModel.toRealModel.AdvOut (A lam)) → Game) →
      Prop) :
    Game.SuccWithin (detectableFalseBlameGame (fun _ => detectableFairXorModel) C t)
        WithinB (fun _ _ => 0) ∧
      Game.SuccWithin (maliciousUnfairGame (fun _ => detectableFairXorModel.toRealModel) C t)
        WithinU (fun _ _ => 0) ∧
      ∃ S : ∀ _lam, IdealSimulator .fair (Fin 2) (fun _ => Bool) (fun _ => Bool) C
          (detectableFairXorModel.toRealModel.AdvOut (A _lam)),
        Game.IndistinguishableWithin
          (maliciousRealGame (fun _ => detectableFairXorModel.toRealModel) C A t)
          (maliciousIdealGame .fair xorFunc C
            (fun lam => detectableFairXorModel.toRealModel.AdvOut (A lam)) S t)
          WithinD (fun _ _ => 0) := by
  have hdet : ∀ _lam : ℕ, StatisticallyDetectableFairSecure 1 ((0 : ℝ≥0) : ℝ≥0∞)
      detectableFairXorModel xorFunc :=
    fun _ => by
      simpa only [ENNReal.coe_zero] using
        perfectDetectableFairSecure_detectableFairXorModel.statisticallySecure
  have hfair : ∀ _lam : ℕ, StatisticallyMaliciousSecure .fair 1 0
      detectableFairXorModel.toRealModel xorFunc :=
    fun _ => perfectDetectableFairSecure_detectableFairXorModel.toFairSecure.statisticallySecure
  obtain ⟨S, hS⟩ := StatisticallyMaliciousSecure.indistinguishableWithin hfair hC A
  exact ⟨StatisticallyDetectableFairSecure.falseBlame_succWithin hdet hC t WithinB,
    StatisticallyMaliciousSecure.unfair_succWithin hfair hC t WithinU,
    ⟨S, hS t WithinD⟩⟩

/-! ### 2. Test-local toy models and abstract execution-rejection witnesses -/

/-- Two-party model over `Bool` wires where corrupted party `0` supplies a wire-flip flag applied
to honest party `1`'s deterministic output relative to `OptFunctionality.ofDeterministic f`. -/
private noncomputable def unauthenticatedMacRealModel
    (f : (∀ _ : Fin 2, Option Bool) → ∀ _ : Fin 2, Bool) :
    RealModel (Fin 2) (fun _ => Bool) (fun _ => Bool) where
  Adv _ := Bool
  AdvOut _ := Bool
  exec {C} flip t :=
    ((OptFunctionality.ofDeterministic f) (fun i => some (t i))).map fun y =>
      ⟨fun i _ => if (0 : Fin 2) ∈ C then some (xor (y i) flip) else some (y i), flip⟩

/-- Active wire-flipping adversary `flip = true` for `unauthenticatedMacRealModel`. -/
private def wireFlipAdversary (f : (∀ _ : Fin 2, Option Bool) → ∀ _ : Fin 2, Bool) :
    ∀ (_lam : ℕ), (unauthenticatedMacRealModel f).Adv {0} :=
  fun _ => true

/-- Distinguisher checking whether honest party `1` received `some (!expected)` instead of
`some expected`. -/
private noncomputable def wrongBoolOutputDistinguisher (expected : Bool) :
    ∀ (_lam : ℕ), ExecutionOutcome (Fin 2) (fun _ => Bool) {0} Bool → Game :=
  fun _ o => PMF.pure (decide (o.honestOut 1 (by decide) = some (!expected)))

/-- In this constant-output two-party toy model with coalition `{0}`, `wireFlipAdversary` flips
party `1`'s output with advantage `1`, refuting any `< 1` bound over `{Within}` admitting
`wrongBoolOutputDistinguisher`. -/
private theorem not_unauthenticatedMac_indistinguishableWithin_lt
    (f : (∀ _ : Fin 2, Option Bool) → ∀ _ : Fin 2, Bool) (g : OutputGuarantee)
    (y : ∀ _i : Fin 2, Bool) (hf : ∀ a, f a = y)
    (S : ∀ _lam, IdealSimulator g (Fin 2) (fun _ => Bool) (fun _ => Bool) {0} Bool)
    {Resource : Type*}
    (Within : ℕ → Resource →
      (∀ _lam, ExecutionOutcome (Fin 2) (fun _ => Bool) {0} Bool → Game) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (lam : ℕ) (r : Resource)
    (hw : Within lam r (wrongBoolOutputDistinguisher (y 1))) (hε : ε lam r < 1) :
    ¬ Game.IndistinguishableWithin
        (maliciousRealGame (fun _ => unauthenticatedMacRealModel f) {0} (wireFlipAdversary f)
          (fun _ => false))
        (maliciousIdealGame g (OptFunctionality.ofDeterministic f) {0} (fun _ => Bool) S
          (fun _ => false))
        Within ε := by
  intro hsec
  have hreal : maliciousRealGame (fun _ => unauthenticatedMacRealModel f) {0}
      (wireFlipAdversary f) (fun _ => false) (wrongBoolOutputDistinguisher (y 1)) lam =
      PMF.pure true := by
    simp [maliciousRealGame, unauthenticatedMacRealModel, wireFlipAdversary,
      wrongBoolOutputDistinguisher, OptFunctionality.ofDeterministic, hf, PMF.map, PMF.pure_bind]
  have hideal : maliciousIdealGame g (OptFunctionality.ofDeterministic f) {0} (fun _ => Bool) S
      (fun _ => false) (wrongBoolOutputDistinguisher (y 1)) lam = PMF.pure false := by
    have hnone : ∀ o ∈ (idealExec g (OptFunctionality.ofDeterministic f) {0} (S lam)
        (fun _ => false)).support,
        wrongBoolOutputDistinguisher (y 1) lam o = PMF.pure false := by
      intro o ho
      have ho' : ∃ Sa : AbortSimulator (Fin 2) (fun _ => Bool) (fun _ => Bool) {0} Bool,
          o ∈ (idealWithAbort (OptFunctionality.ofDeterministic f) {0} Sa
            (fun _ => false)).support := by
        cases g with
        | delivery =>
          rw [idealExec, ← idealWithAbort_delivery_toAbortSimulator] at ho
          exact ⟨_, ho⟩
        | fair =>
          rw [idealExec, ← idealWithAbort_toAbortSimulator] at ho
          exact ⟨_, ho⟩
        | withAbort => exact ⟨_, ho⟩
      obtain ⟨_, ho''⟩ := ho'
      obtain ⟨t'C, ht'C⟩ := exists_effectiveInput_of_mem_support_idealWithAbort_deterministic ho''
      have hne : o.honestOut 1 (by decide) ≠ some (!(y 1)) := fun h => by
        have hfalse := (ht'C 1 (by decide) (!(y 1)) h).trans (congrFun (hf _) 1)
        cases hy1 : y 1 <;> simp [hy1] at hfalse
      simp [wrongBoolOutputDistinguisher, hne]
    exact (PMF.bind_congr_on_support _ _ _ hnone).trans (PMF.bind_const _ _)
  have hadv : Game.advantage
      (maliciousRealGame (fun _ => unauthenticatedMacRealModel f) {0} (wireFlipAdversary f)
        (fun _ => false) (wrongBoolOutputDistinguisher (y 1)) lam)
      (maliciousIdealGame g (OptFunctionality.ofDeterministic f) {0} (fun _ => Bool) S
        (fun _ => false) (wrongBoolOutputDistinguisher (y 1)) lam) = 1 := by
    rw [hreal, hideal]
    simp [Game.advantage, Game.succProbability]
  exact absurd (hadv.ge.trans (hsec lam r _ hw)) (not_le_of_gt hε)

/-- Three-party toy model where coalition `{0}` selectively cheats: `cheat = true` gives partial
delivery (party `1` receives `some false`, party `2` aborts with `none`) when `0 ∈ C`, while
`cheat = false` delivers `some false` to both honest parties. -/
private noncomputable def selectiveAbortRealModel :
    RealModel (Fin 3) (fun _ => Bool) (fun _ => Bool) where
  Adv _ := Bool
  AdvOut _ := PUnit
  exec {C} cheat _ :=
    PMF.pure
      ⟨fun i _ => if cheat ∧ (0 : Fin 3) ∈ C ∧ i = 2 then none else some false, PUnit.unit⟩

/-- Selective-abort witness `cheat = true` for `selectiveAbortRealModel`. -/
private def unfairCheatAdversary : ∀ (_lam : ℕ), selectiveAbortRealModel.Adv {0} :=
  fun _ => true

private theorem not_selectiveAbort_abort_succWithin_lt {Resource : Type*}
    (Within : ℕ → Resource → (∀ (_lam : ℕ), selectiveAbortRealModel.Adv {0}) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (lam : ℕ) (r : Resource)
    (hw : Within lam r unfairCheatAdversary) (hε : ε lam r < 1) :
    ¬ Game.SuccWithin (maliciousAbortGame (fun _ => selectiveAbortRealModel) {0} (fun _ => false))
        Within ε := by
  intro hsec
  have h1 : Game.succProbability (maliciousAbortGame (fun _ => selectiveAbortRealModel) {0}
      (fun _ => false) unfairCheatAdversary lam) = 1 := by
    have hnot : ¬ (⟨fun i (_ : i ∉ ({0} : Finset (Fin 3))) =>
        if i = 2 then (none : Option Bool) else some false, PUnit.unit⟩ :
        ExecutionOutcome (Fin 3) (fun _ => Bool) {0} PUnit).Delivered := by
      intro hd
      have h2 := hd 2 (by decide)
      simp at h2
    simp [maliciousAbortGame, selectiveAbortRealModel, unfairCheatAdversary, PMF.map,
      PMF.pure_bind, hnot, Game.succProbability]
  exact absurd (h1.ge.trans (hsec lam r _ hw)) (not_le_of_gt hε)

private theorem not_selectiveAbort_unfair_succWithin_lt {Resource : Type*}
    (Within : ℕ → Resource → (∀ (_lam : ℕ), selectiveAbortRealModel.Adv {0}) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (lam : ℕ) (r : Resource)
    (hw : Within lam r unfairCheatAdversary) (hε : ε lam r < 1) :
    ¬ Game.SuccWithin (maliciousUnfairGame (fun _ => selectiveAbortRealModel) {0} (fun _ => false))
        Within ε := by
  intro hsec
  have h1 : Game.succProbability (maliciousUnfairGame (fun _ => selectiveAbortRealModel) {0}
      (fun _ => false) unfairCheatAdversary lam) = 1 := by
    have hnot : ¬ (⟨fun i (_ : i ∉ ({0} : Finset (Fin 3))) =>
        if i = 2 then (none : Option Bool) else some false, PUnit.unit⟩ :
        ExecutionOutcome (Fin 3) (fun _ => Bool) {0} PUnit).IsFair := by
      rintro (hd | ha)
      · have h2 := hd 2 (by decide); simp at h2
      · have h1' := ha 1 (by decide); simp at h1'
    simp [maliciousUnfairGame, selectiveAbortRealModel, unfairCheatAdversary, PMF.map,
      PMF.pure_bind, hnot, Game.succProbability]
  exact absurd (h1.ge.trans (hsec lam r _ hw)) (not_le_of_gt hε)

/-- Detectable-abort toy model whose adversary sets `blame := some target` directly. -/
private noncomputable def falseBlameRealModel :
    DetectableFairModel (Fin 2) (fun _ => Bool) (fun _ => Bool) where
  Adv _ := Fin 2
  AdvOut _ := PUnit
  exec target _ := PMF.pure ⟨⟨fun _ _ => none, PUnit.unit⟩, some target⟩

private def falseBlameAdversary : ∀ (_lam : ℕ), falseBlameRealModel.Adv {0} :=
  fun _ => (1 : Fin 2)

private theorem not_falseBlame_succWithin_lt {Resource : Type*}
    (Within : ℕ → Resource → (∀ (_lam : ℕ), falseBlameRealModel.Adv {0}) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (lam : ℕ) (r : Resource)
    (hw : Within lam r falseBlameAdversary) (hε : ε lam r < 1) :
    ¬ Game.SuccWithin (detectableFalseBlameGame (fun _ => falseBlameRealModel) {0} (fun _ => false))
        Within ε := by
  intro hsec
  have h1 : Game.succProbability (detectableFalseBlameGame (fun _ => falseBlameRealModel) {0}
      (fun _ => false) falseBlameAdversary lam) = 1 := by
    have heq : detectableFalseBlameGame (fun _ => falseBlameRealModel) {0} (fun _ => false)
        falseBlameAdversary lam = PMF.pure true := by
      rw [detectableFalseBlameGame]
      simp only [falseBlameRealModel, falseBlameAdversary, PMF.map, PMF.pure_bind]
      exact congrArg PMF.pure (decide_eq_true ⟨(1 : Fin 2), rfl, by decide⟩)
    simp [heq, Game.succProbability]
  exact absurd (h1.ge.trans (hsec lam r _ hw)) (not_le_of_gt hε)

private def constFalseDetFun : (∀ _ : Fin 2, Option Bool) → ∀ _ : Fin 2, Bool :=
  fun _ _ => false

/-- Concrete regression combining positive lifts on `idealXorRealModel`, `noisyConstModel`, and
`detectableFairXorModel` with abstract rejection witnesses on the test-local toy models. -/
example (t : Fin 2 → Bool)
    (Adet : ∀ _lam : ℕ, detectableFairXorModel.toRealModel.Adv {0})
    (S : ∀ _lam, IdealSimulator .delivery (Fin 2) (fun _ => Bool) (fun _ => Bool) {0} Bool) :
    (∃ Sid : ∀ _lam, IdealSimulator .delivery (Fin 2) (fun _ => Bool) (fun _ => Bool) {0}
        ((i : ({0} : Finset (Fin 2))) → Bool),
      Game.IndistinguishableWithin (maliciousRealGame (fun _ => idealXorRealModel) {0}
        (fun _ _ => (fun _ => none)) t)
        (maliciousIdealGame .delivery xorFunc {0}
          (fun _ => (i : ({0} : Finset (Fin 2))) → Bool) Sid t)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0)) ∧
    Game.SuccWithin (maliciousAbortGame (fun _ => noisyConstModel) {0} (fun _ => PUnit.unit))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) ∧
    Game.SuccWithin (detectableFalseBlameGame (fun _ => detectableFairXorModel) {0} t)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
    ¬ Game.IndistinguishableWithin
        (maliciousRealGame (fun _ => unauthenticatedMacRealModel constFalseDetFun) {0}
          (wireFlipAdversary constFalseDetFun) (fun _ => false))
        (maliciousIdealGame .delivery (OptFunctionality.ofDeterministic constFalseDetFun) {0}
          (fun _ => Bool) S (fun _ => false))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.SuccWithin
        (maliciousAbortGame (fun _ => selectiveAbortRealModel) {0} (fun _ => false))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.SuccWithin
        (maliciousUnfairGame (fun _ => selectiveAbortRealModel) {0} (fun _ => false))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.SuccWithin
        (detectableFalseBlameGame (fun _ => falseBlameRealModel) {0} (fun _ => false))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hpos1 := positive_idealXorRealModel_delivery_concrete (C := {0}) (by decide)
    (fun _ _ => (fun _ => none)) t (fun _ (_ : Unit) _ => True) (fun _ (_ : Unit) _ => True)
  have hposNoisy := positive_noisyConstModel_delivery_concrete (C := {0}) (by decide)
    (fun _ => PUnit.unit) (fun _ => PUnit.unit) (fun _ (_ : Unit) _ => True)
    (fun _ (_ : Unit) _ => True)
  have hpos2 :=
    positive_detectableFairXorModel_blame_and_fair_concrete (C := {0}) (by decide) Adet t
      (fun _ (_ : Unit) _ => True) (fun _ (_ : Unit) _ => True) (fun _ (_ : Unit) _ => True)
  exact ⟨hpos1.1, hposNoisy.2, hpos2.1,
    not_unauthenticatedMac_indistinguishableWithin_lt constFalseDetFun .delivery
      (fun _ => false) (fun _ => rfl) S (fun (_ : ℕ) (_ : Unit) _ => True) 0 () trivial
      (by norm_num),
    not_selectiveAbort_abort_succWithin_lt (fun _ _ _ => True) 0 () trivial (by norm_num),
    not_selectiveAbort_unfair_succWithin_lt (fun _ _ _ => True) 0 () trivial (by norm_num),
    not_falseBlame_succWithin_lt (fun _ _ _ => True) 0 () trivial (by norm_num)⟩

end Cslib.Crypto.Protocols.ConcreteMpcMaliciousTests
