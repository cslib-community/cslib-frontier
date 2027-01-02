/-
Copyright (c) 2026 Edward Lockhart, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.AgnosticAnytime
import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.AgnosticLowerBound
import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Thresholds
import CslibFrontier.MachineLearning.OnlineLearning.SequentialShattering
import Mathlib.Tactic.NormNum

/-! # Tests for sequential shattering, anytime online learning, and regret bounds -/

set_option linter.privateModule false

/-! ## MachineLearning/OnlineLearning/SequentialShattering.lean -/

section
namespace CslibFrontierTests.MachineLearning.OnlineLearning.SequentialShattering

open Cslib.MachineLearning.OnlineLearning

/-- A two-function `Fin 3`-valued class on `Bool` separated by a tight `1`-unit gap at `false`
(`0` vs `1`) and constant (`2`) at `true`: it sequentially `1`-shatters a depth-`1` tree at the
exact midpoint `1 / 2`, cannot `1`-shatter any depth-`2` tree, so its `seqFatDim` at scale `1`
is exactly `1`, and `exists_seqTree_cover_of_seqFatDim_le` applies directly with `K = 2, d = 1`. -/
def unitGapClass : Set (Bool → Fin 3) :=
  {fun b => if b then 2 else 0, fun b => if b then 2 else 1}

theorem seqFatShatters_unitGapClass_depth_one :
    SeqFatShatters (finClassToReal unitGapClass) 1 (.branch false .nil .nil) := by
  refine ⟨.branch (1 / 2) .nil .nil, fun ε => ?_⟩
  cases h0 : ε 0
  · exact ⟨_, ⟨fun b => if b then 2 else 0, Or.inl rfl, rfl⟩,
      Fin.cases (by simp [h0]) fun j => j.elim0⟩
  · exact ⟨_, ⟨fun b => if b then 2 else 1, Or.inr rfl, rfl⟩,
      Fin.cases (by simp [h0]; norm_num) fun j => j.elim0⟩

theorem seqFatDim_unitGapClass_one :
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

/-- Exercising `exists_seqTree_cover_of_seqFatDim_le` at the tight `1`-unit gap (`K = 2, d = 1`)
on an arbitrary depth-`3` tree yields a cover of size at most `1 + 3 * 2 = 7` (strictly below the
trivial `3 ^ 3 = 27` label trees). -/
example (x : SeqTree Bool 3) :
    ∃ V : Finset (SeqTree (Fin 3) 3),
      V.card ≤ 7 ∧
      ∀ h ∈ unitGapClass, ∀ ε : Fin 3 → Bool, ∃ v ∈ V, ∀ i : Fin 3,
        v.evalPath ε i = h (x.evalPath ε i) := by
  obtain ⟨V, hV, hcov⟩ :=
    exists_seqTree_cover_of_seqFatDim_le (d := 1) seqFatDim_unitGapClass_one.le x
  exact ⟨V, hV.trans (by decide), hcov⟩

/-- At the `1`-unit gap, increasing the scale to `γ = 2` kills depth-`1` shattering completely. -/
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
end

/-! ## MachineLearning/OnlineLearning/MistakeBound/AgnosticAnytime.lean -/

section
open Cslib.MachineLearning.OnlineLearning.MistakeBound
open Cslib.MachineLearning.PACLearning (ConceptClass)

namespace CslibFrontierTests.MachineLearning.OnlineLearning.MistakeBound.AgnosticAnytime

/-! ### Hoeffding–Hedge boundary cases (`log N > T`, `N = 1`) -/

/-- `expectedMistakes_hedgeLearner_half_sqrt_le` applies even when `log N > T` (here `N = 4`,
`T = 1`, where `log 4 > 1`). -/
example (E : Fin 4 → OnlineLearner Unit Bool) (S : List (Unit × Bool)) (hS : S.length ≤ 1)
    (i : Fin 4) :
    expectedMistakes (hedgeLearner (√(8 * Real.log 4 / 1)) E) S ≤
      mistakes (E i) S + √(Real.log 4 / 2) := by
  have h := expectedMistakes_hedgeLearner_half_sqrt_le E S hS i
  simpa only [Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one, one_mul] using h

/-- For a single expert (`N = 1`), Hoeffding–Hedge achieves exact zero regret on every sequence. -/
example (E : Fin 1 → OnlineLearner Unit Bool) (S : List (Unit × Bool)) :
    expectedMistakes (hedgeLearner (√(8 * Real.log 1 / S.length)) E) S ≤ mistakes (E 0) S := by
  have h := expectedMistakes_hedgeLearner_half_sqrt_le E S le_rfl 0
  simpa only [Fintype.card_fin, Nat.cast_one, Real.log_one, mul_zero, zero_div, Real.sqrt_zero,
    add_zero] using h

/-! ### Doubling-trick epoch reset witnesses -/

/-- `doublingLearner` resets at `t = 0` (`2^0 - 1`), resets fresh at `t = 1` (`2^1 - 1`), keeps the
epoch-1 history of length `1` at `t = 2`, and resets fresh again at `t = 3` (`2^2 - 1`). -/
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

/-! ### `optMistakes` and genuine non-oblivious adaptive adversary witnesses -/

/-- Under a genuinely non-oblivious adaptive adversary `flipAdv` whose round-1 label flips the
learner's realized round-0 prediction, two positive-probability 2-round transcripts against a fair
coin learner yield distinct realized example sequences with distinct `optMistakes` (`1` vs `0`) for
the constant concept class `{false, true}`. -/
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

/-! ### Sharp, two-sided `Θ(√(d T))`, and adaptive unknown-horizon bounds -/

/-- Sharp fixed-horizon Littlestone bound on `thresholdClassUpTo 15` (`littlestoneDim = 4`). -/
example (T : ℕ) (S : List (ℕ × Bool)) (hS : S.length ≤ T)
    {c : ℕ → Bool} (hc : c ∈ thresholdClassUpTo 15) :
    expectedMistakes (agnosticSOASharp (thresholdClassUpTo 15) T 4) S ≤
      (S.countP fun p => c p.1 ≠ p.2) + √((T : ℝ) * 4 * Real.log (T + 1) / 2) := by
  have hdim : littlestoneDim (thresholdClassUpTo 15) ≤ (4 : ℕ) := by
    rw [littlestoneDim_thresholdClassUpTo]
    exact Nat.cast_le.mpr (by decide : Nat.log 2 (15 + 1) ≤ 4)
  exact expectedMistakes_agnosticSOASharp_le hdim S hS hc

/-- Two-sided `Θ(√(d T))` sandwich on `Set.univ : ConceptClass (Fin 2) Bool` (`|C| = 4`,
`littlestoneDim = 2`): combining the `AgnosticLowerBound` lower bound with the sharp finite-class
upper bound `agnosticFinite`. -/
example (T : ℕ) (hT : 2 ≤ T) :
    let C : ConceptClass (Fin 2) Bool := Set.univ
    letI : Nonempty C := ⟨⟨fun _ => false, trivial⟩⟩
    (∀ S : List (Fin 2 × Bool), S.length ≤ T → ∀ c ∈ C,
      expectedMistakes (agnosticFinite C T) S ≤
        (S.countP fun p => c p.1 ≠ p.2) + √((T : ℝ) * Real.log 4 / 2)) ∧
    (∀ A : RandomizedLearner (Fin 2), ∃ S : List (Fin 2 × Bool), S.length = T ∧
      ∃ c ∈ C, (S.countP fun p => c p.1 ≠ p.2) + √((2 * T : ℝ) / 16) ≤ expectedMistakes A S) := by
  intro C
  let _ : Nonempty C := ⟨⟨fun _ => false, trivial⟩⟩
  refine ⟨fun S hS c hc => ?_, fun A => ?_⟩
  · have hcard : Fintype.card C = 4 := by
      simp [C, Nat.card_eq_fintype_card]
    simpa only [hcard, Nat.cast_ofNat] using expectedMistakes_agnosticFinite_le (C := C) S hS hc
  · have htree : HasMistakeTree 2 C := by
      rw [hasMistakeTree_succ_bool]
      refine ⟨0, fun y₀ => ?_⟩
      rw [hasMistakeTree_succ_bool]
      refine ⟨1, fun y₁ => ?_⟩
      refine ⟨fun x => if x = 0 then y₀ else y₁, ?_⟩
      simp [C, versionSpace]
    exact exists_expectedMistakes_ge_of_hasMistakeTree (by decide : 1 ≤ 2) htree hT A

/-- Adaptive unknown-horizon finite-class bound on `Set.univ : ConceptClass (Fin 2) Bool`
(`|C| = 4`) against a genuinely non-oblivious adaptive adversary. -/
example (T : ℕ) :
    let Adv : AdaptiveAdversary (Fin 2) :=
      { next := fun τ => ⟨τ.length % 2, Nat.mod_lt _ (by decide)⟩
        label := fun τ => match τ.getLast? with
          | none => false
          | some (_, pred, _) => !pred }
    letI : Nonempty (Set.univ : ConceptClass (Fin 2) Bool) := ⟨⟨fun _ => false, trivial⟩⟩
    ∑' τ, (Adv.play (agnosticFiniteAnytime (Set.univ : ConceptClass (Fin 2) Bool)) T τ).toReal *
        (transcriptMistakes τ : ℝ) ≤
      (∑' τ, (Adv.play (agnosticFiniteAnytime (Set.univ : ConceptClass (Fin 2) Bool)) T τ).toReal *
        (optMistakes (Set.univ : ConceptClass (Fin 2) Bool) (transcriptExamples τ) : ℝ)) +
        (√2 + 1) * √((T : ℝ) * Real.log 4) := by
  intro Adv
  let _ : Nonempty (Set.univ : ConceptClass (Fin 2) Bool) := ⟨⟨fun _ => false, trivial⟩⟩
  have hcard : Fintype.card (Set.univ : ConceptClass (Fin 2) Bool) = 4 := by
    simp [Nat.card_eq_fintype_card]
  simpa only [hcard, Nat.cast_ofNat] using
    adaptive_expectedMistakes_agnosticFiniteAnytime_le
      (C := (Set.univ : ConceptClass (Fin 2) Bool)) Adv T

/-- Adaptive unknown-horizon Littlestone bound on `thresholdClassUpTo 15` (`littlestoneDim = 4`). -/
example (Adv : AdaptiveAdversary ℕ) (T : ℕ) :
    ∑' τ, (Adv.play (agnosticSOAAnytime (thresholdClassUpTo 15) 4) T τ).toReal *
        (transcriptMistakes τ : ℝ) ≤
      (∑' τ, (Adv.play (agnosticSOAAnytime (thresholdClassUpTo 15) 4) T τ).toReal *
        (optMistakes (thresholdClassUpTo 15) (transcriptExamples τ) : ℝ)) +
        (√2 + 1) * √((T : ℝ) * 4 * Real.log (T + 1)) := by
  have hne : (thresholdClassUpTo 15).Nonempty :=
    ⟨thresholdConcept 0, mem_thresholdClassUpTo.mpr ⟨0, Nat.zero_le 15, rfl⟩⟩
  have hdim : littlestoneDim (thresholdClassUpTo 15) ≤ (4 : ℕ) := by
    rw [littlestoneDim_thresholdClassUpTo]
    exact Nat.cast_le.mpr (by decide : Nat.log 2 (15 + 1) ≤ 4)
  exact adaptive_expectedMistakes_agnosticSOAAnytime_le Adv hne hdim T

end CslibFrontierTests.MachineLearning.OnlineLearning.MistakeBound.AgnosticAnytime
end

/-! ## MachineLearning/OnlineLearning/MistakeBound/AgnosticLowerBound.lean -/

section
namespace Merged.AgnosticLowerBound

open Cslib.MachineLearning.OnlineLearning.MistakeBound
open Cslib.MachineLearning.PACLearning (ConceptClass)

-- Infinite Littlestone dimension (`thresholdClass ℕ`): linear `T / 2` expected regret.
example (A : RandomizedLearner ℕ) (T : ℕ) :
    ∃ S : List (ℕ × Bool), S.length = T ∧ Realizable (thresholdClass ℕ) S ∧
      (T : ℝ) / 2 ≤ expectedMistakes A S :=
  exists_realizable_expectedMistakes_ge_of_littlestoneDim_eq_top
    (littlestoneDim_thresholdClass (α := ℕ)) T A

-- Concrete `thresholdClassUpTo 15` (`littlestoneDim = 4`): lower bound `≥ 2` at `T = 16`.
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

-- Exact-block and general-horizon lower bounds on `Set.univ : ConceptClass (Fin 2) Bool`.
private theorem hasMistakeTree_two_finTwo :
    HasMistakeTree 2 (Set.univ : ConceptClass (Fin 2) Bool) := by
  rw [hasMistakeTree_succ_bool]
  refine ⟨0, fun y₀ => ?_⟩
  rw [hasMistakeTree_succ_bool]
  refine ⟨1, fun y₁ => ?_⟩
  refine ⟨fun x => if x = 0 then y₀ else y₁, ?_⟩
  simp [versionSpace]

example (T : ℕ) (hT : 2 ≤ T) (A : RandomizedLearner (Fin 2)) :
    ∃ S : List (Fin 2 × Bool), S.length = T ∧
      ∃ c ∈ (Set.univ : ConceptClass (Fin 2) Bool),
        (S.countP fun p => c p.1 ≠ p.2) + √((2 * T : ℝ) / 16) ≤ expectedMistakes A S :=
  exists_expectedMistakes_ge_of_hasMistakeTree (by decide : 1 ≤ 2) hasMistakeTree_two_finTwo hT A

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

end Merged.AgnosticLowerBound
end
