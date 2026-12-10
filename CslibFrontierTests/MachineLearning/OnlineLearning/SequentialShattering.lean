/-
Copyright (c) 2026 Edward Lockhart, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.MachineLearning.OnlineLearning.SequentialShattering
import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.AgnosticAnytime
import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.AgnosticLowerBound
import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Thresholds
import Mathlib.Tactic.NormNum

/-! # Tests for sequential shattering and adaptive agnostic online learning -/

set_option linter.privateModule false

namespace CslibFrontierTests.MachineLearning.OnlineLearning.SequentialShattering

open Cslib.MachineLearning.OnlineLearning

private def unitGapClass : Set (Bool → Fin 3) :=
  {fun b => if b then 2 else 0, fun b => if b then 2 else 1}

private theorem seqFatShatters_unitGapClass_depth_one :
    SeqFatShatters (finClassToReal unitGapClass) 1 (.branch false .nil .nil) := by
  refine ⟨.branch (1 / 2) .nil .nil, fun ε => ?_⟩
  cases h0 : ε 0
  · exact ⟨_, ⟨fun b => if b then 2 else 0, Or.inl rfl, rfl⟩,
      Fin.cases (by simp [h0]) fun j => j.elim0⟩
  · exact ⟨_, ⟨fun b => if b then 2 else 1, Or.inr rfl, rfl⟩,
      Fin.cases (by simp [h0]; norm_num) fun j => j.elim0⟩

private theorem seqFatDim_unitGapClass_one :
    seqFatDim (finClassToReal unitGapClass) 1 = 1 := by
  apply le_antisymm
  · refine seqFatDim_le_iff.mpr fun d x hx => ?_
    rcases d with _ | _ | d
    · exact bot_le
    · exact le_rfl
    · cases x with
      | branch r l rt =>
        obtain ⟨s₀, hl, hrt⟩ := seqFatShatters_branch_iff.mp hx
        cases r
        · cases l with
          | branch r' l' rt' =>
            obtain ⟨s₁, ⟨_, hl'⟩, ⟨_, hrt'⟩⟩ := seqFatShatters_branch_iff.mp hl
            obtain ⟨_, ⟨⟨⟨h₁, hh₁, rfl⟩, h₁0⟩, h₁1⟩, -⟩ := hl' fun _ => false
            obtain ⟨_, ⟨⟨⟨h₂, hh₂, rfl⟩, h₂0⟩, h₂1⟩, -⟩ := hrt' fun _ => false
            obtain ⟨_, hrt0⟩ := hrt
            obtain ⟨_, ⟨⟨h₃, hh₃, rfl⟩, h₃0⟩, -⟩ := hrt0 fun _ => false
            have h₃_le : ((h₃ false : ℕ) : ℝ) ≤ 1 := by
              rcases hh₃ with rfl | rfl <;> simp
            have hh₁_eq : h₁ = fun b => if b then 2 else 0 := by
              rcases hh₁ with rfl | rfl; · rfl
              exfalso; simp at h₁0; linarith
            have hh₂_eq : h₂ = fun b => if b then 2 else 0 := by
              rcases hh₂ with rfl | rfl; · rfl
              exfalso; simp at h₂0; linarith
            subst hh₁_eq; subst hh₂_eq
            linarith
        · obtain ⟨_, hl0⟩ := hl
          obtain ⟨_, hrt0⟩ := hrt
          obtain ⟨_, ⟨⟨h₁, hh₁, rfl⟩, h₁0⟩, -⟩ := hl0 fun _ => false
          obtain ⟨_, ⟨⟨h₂, hh₂, rfl⟩, h₂0⟩, -⟩ := hrt0 fun _ => false
          have hv₁ : ((h₁ true : ℕ) : ℝ) = 2 := by rcases hh₁ with rfl | rfl <;> simp
          have hv₂ : ((h₂ true : ℕ) : ℝ) = 2 := by rcases hh₂ with rfl | rfl <;> simp
          linarith
  · exact seqFatShatters_unitGapClass_depth_one.le_seqFatDim

example : seqFatDim (finClassToReal unitGapClass) 2 = 0 := by
  refine le_antisymm (seqFatDim_le_iff.mpr fun d x hx => ?_) bot_le
  rcases d with _ | d
  · exact bot_le
  · cases x with
    | branch r l rt =>
      obtain ⟨s₀, ⟨_, hl⟩, ⟨_, hrt⟩⟩ := seqFatShatters_branch_iff.mp hx
      obtain ⟨_, ⟨⟨h₁, hh₁, rfl⟩, h₁0⟩, -⟩ := hl fun _ => false
      obtain ⟨_, ⟨⟨h₂, hh₂, rfl⟩, h₂0⟩, -⟩ := hrt fun _ => false
      cases r <;> rcases hh₁ with rfl | rfl <;> rcases hh₂ with rfl | rfl <;>
        simp at h₁0 h₂0 <;> linarith

end CslibFrontierTests.MachineLearning.OnlineLearning.SequentialShattering

namespace CslibFrontierTests.MachineLearning.OnlineLearning.MistakeBound.AgnosticAnytime

open Cslib.MachineLearning.OnlineLearning.MistakeBound
open Cslib.MachineLearning.PACLearning (ConceptClass)

example (L : ℕ → RandomizedLearner Unit) :
    doublingLearner L [] () = L 1 [] () ∧
    doublingLearner L [((), true)] () = L 2 [] () ∧
    doublingLearner L [((), true), ((), false)] () = L 2 [((), false)] () ∧
    doublingLearner L [((), true), ((), false), ((), true)] () = L 4 [] () := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using doublingLearner_epoch L (k := 0) (h := []) (by decide) (by decide) ()
  · simpa using doublingLearner_epoch L (k := 1) (h := [((), true)]) (by decide) (by decide) ()
  · simpa using
      doublingLearner_epoch L (k := 1) (h := [((), true), ((), false)]) (by decide) (by decide) ()
  · simpa using
      doublingLearner_epoch L (k := 2) (h := [((), true), ((), false), ((), true)])
        (by decide) (by decide) ()

example :
    let constConcepts : ConceptClass Unit Bool := {fun _ => false, fun _ => true}
    let flipAdv : AdaptiveAdversary Unit :=
      { next := fun _ => ()
        label := fun τ => match τ.getLast? with
          | none => false
          | some (_, pred, _) => !pred }
    let fairCoin : RandomizedLearner Unit :=
      fun _ _ => PMF.ofFintype (fun _ : Bool => (2 : ENNReal)⁻¹) (by
        simp [ENNReal.mul_inv_cancel])
    let τ₀ : List (Unit × Bool × Bool) := [((), false, false), ((), false, true)]
    let τ₁ : List (Unit × Bool × Bool) := [((), true, false), ((), false, false)]
    transcriptExamples τ₀ ≠ transcriptExamples τ₁ ∧
    transcriptMistakes τ₀ = 1 ∧
    transcriptMistakes τ₁ = 1 ∧
    optMistakes constConcepts (transcriptExamples τ₀) = 1 ∧
    optMistakes constConcepts (transcriptExamples τ₁) = 0 ∧
    flipAdv.play fairCoin 2 τ₀ ≠ 0 ∧
    flipAdv.play fairCoin 2 τ₁ ≠ 0 := by
  intro constConcepts flipAdv fairCoin τ₀ τ₁
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · have h := optMistakes_le (C := constConcepts) (c := fun _ => false) (by simp [constConcepts])
        (transcriptExamples τ₀)
      simpa [τ₀, transcriptExamples] using h
    · obtain ⟨c, hc, hopt⟩ := exists_eq_optMistakes (C := constConcepts)
        ⟨fun _ => false, by simp [constConcepts]⟩ (transcriptExamples τ₀)
      rw [← hopt]
      rcases hc with rfl | rfl <;> decide
  · refine Nat.eq_zero_of_le_zero ?_
    have h := optMistakes_le (C := constConcepts) (c := fun _ => false) (by simp [constConcepts])
      (transcriptExamples τ₁)
    simpa [τ₁, transcriptExamples] using h
  · intro h0
    have hmem : τ₀ ∈ (flipAdv.play fairCoin 2).support := by
      simp only [AdaptiveAdversary.play, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
        PMF.support_pure, Set.mem_singleton_iff, exists_eq_left]
      refine ⟨[((), false, false)], ⟨false, ?_, ?_⟩, false, ?_, ?_⟩
      · simp [fairCoin]
      · simp [flipAdv]
      · simp [fairCoin]
      · simp [flipAdv, τ₀]
    exact (PMF.mem_support_iff _ _).mp hmem h0
  · intro h0
    have hmem : τ₁ ∈ (flipAdv.play fairCoin 2).support := by
      simp only [AdaptiveAdversary.play, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
        PMF.support_pure, Set.mem_singleton_iff, exists_eq_left]
      refine ⟨[((), true, false)], ⟨true, ?_, ?_⟩, false, ?_, ?_⟩
      · simp [fairCoin]
      · simp [flipAdv]
      · simp [fairCoin]
      · simp [flipAdv, τ₁]
    exact (PMF.mem_support_iff _ _).mp hmem h0

end CslibFrontierTests.MachineLearning.OnlineLearning.MistakeBound.AgnosticAnytime

/-! ## MachineLearning/OnlineLearning/MistakeBound/AgnosticLowerBound.lean (regret bounds) -/

section
namespace CslibFrontierTests.MachineLearning.OnlineLearning.MistakeBound.AgnosticLowerBound

open Cslib.MachineLearning.OnlineLearning.MistakeBound
open Cslib.MachineLearning.PACLearning (ConceptClass)

example (A : RandomizedLearner ℕ) :
    ∃ S : List (ℕ × Bool), S.length = 16 ∧
      ∃ c ∈ thresholdClassUpTo 15,
        (S.countP fun p => c p.1 ≠ p.2) + 2 ≤ expectedMistakes A S := by
  have hdim : littlestoneDim (thresholdClassUpTo 15) = (4 : ℕ) := by
    rw [littlestoneDim_thresholdClassUpTo]
    exact congrArg Nat.cast (by decide : Nat.log 2 (15 + 1) = 4)
  obtain ⟨S, hlen, c, hc, hreg⟩ :=
    exists_expectedMistakes_ge_of_littlestoneDim_eq (by decide : 1 ≤ 4) hdim (by decide : 4 ≤ 16) A
  refine ⟨S, hlen, c, hc, ?_⟩
  have h2 : √((4 * 16 : ℝ) / 16) = 2 := by
    rw [show (4 * 16 : ℝ) / 16 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simpa only [Nat.cast_ofNat, h2] using hreg

private theorem hasMistakeTree_two_finTwo :
    HasMistakeTree 2 (Set.univ : ConceptClass (Fin 2) Bool) := by
  rw [hasMistakeTree_succ_bool]
  refine ⟨0, fun y₀ => ?_⟩
  rw [hasMistakeTree_succ_bool]
  refine ⟨1, fun y₁ => ?_⟩
  refine ⟨fun x => if x = 0 then y₀ else y₁, ?_⟩
  simp [versionSpace]

example (A : RandomizedLearner (Fin 2)) :
    ∃ S : List (Fin 2 × Bool), S.length = 4 ∧
      ∃ c ∈ (Set.univ : ConceptClass (Fin 2) Bool),
        (S.countP fun p => c p.1 ≠ p.2) + 1 ≤ expectedMistakes A S := by
  obtain ⟨S, hlen, c, hc, hreg⟩ :=
    exists_expectedMistakes_ge_of_hasMistakeTree_mul hasMistakeTree_two_finTwo 2 A
  refine ⟨S, hlen, c, hc, ?_⟩
  have h1 : √((2 * (2 * 2) : ℝ) / 8) = 1 := by
    rw [show (2 * (2 * 2) : ℝ) / 8 = 1 by norm_num, Real.sqrt_one]
  simpa only [Nat.cast_ofNat, h1] using hreg

end CslibFrontierTests.MachineLearning.OnlineLearning.MistakeBound.AgnosticLowerBound
end
