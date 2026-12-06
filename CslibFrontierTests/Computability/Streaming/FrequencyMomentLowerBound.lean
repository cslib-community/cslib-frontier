/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Streaming.FrequencyMomentLowerBound

set_option linter.privateModule false

open Cslib.Communication Cslib.Streaming

/-!
# Boundary witnesses for `NIH.UniqueDisjointDomain` and `disjStream`

Exercises included (disjoint and uniquely intersecting) and excluded (multi-intersection and
partial-overlap) inputs of `NIH.UniqueDisjointDomain 3 4`, together with concrete `disjStream`
length and `freqMoment 3` separation witnesses.
-/

private def xDisj : Fin 3 → Cslib.BitString 4 :=
  fun j i => decide (j.val = i.val)

private def xInter : Fin 3 → Cslib.BitString 4 :=
  fun j i => decide (i.val = 0 ∨ j.val = i.val)

private def xTwoCols : Fin 3 → Cslib.BitString 4 :=
  fun _ i => decide (i.val < 2)

private def xPartial : Fin 3 → Cslib.BitString 4 :=
  fun j i => decide (i.val = 0 ∧ j.val < 2)

example : xDisj ∈ NIH.UniqueDisjointDomain 3 4 := by
  refine ⟨fun i => Or.inl fun j₁ j₂ h₁ h₂ => ?_, fun i _ h => ?_⟩
  · simp only [xDisj, decide_eq_true_eq] at h₁ h₂
    exact Fin.ext (h₁.trans h₂.symm)
  · have h0 := h 0
    have h1 := h 1
    simp only [xDisj, decide_eq_true_eq] at h0 h1
    omega

example : NIH.disjointness 3 4 xDisj = true := by decide

example : (disjStream xDisj).length = 3 := by decide

example : freqMoment 3 (disjStream xDisj) = 3 := by decide

example : xInter ∈ NIH.UniqueDisjointDomain 3 4 := by
  refine ⟨fun i => ?_, fun i₁ i₂ h₁ h₂ => ?_⟩
  · by_cases hi : i.val = 0
    · exact Or.inr fun j => by simp [xInter, hi]
    · refine Or.inl fun j₁ j₂ h₁ h₂ => ?_
      simp only [xInter, hi, false_or, decide_eq_true_eq] at h₁ h₂
      exact Fin.ext (h₁.trans h₂.symm)
  · have h10 := h₁ 0
    have h11 := h₁ 1
    have h20 := h₂ 0
    have h21 := h₂ 1
    simp only [xInter, decide_eq_true_eq] at h10 h11 h20 h21
    exact Fin.ext (by omega)

example : NIH.disjointness 3 4 xInter = false := by decide

example : (disjStream xInter).length = 5 := by decide

example : freqMoment 3 (disjStream xInter) = 29 := by decide

example : xTwoCols ∉ NIH.UniqueDisjointDomain 3 4 := by
  intro hx
  have heq : (0 : Fin 4) = 1 :=
    hx.2 0 1 (by decide) (by decide)
  exact absurd heq (by decide)

example : xPartial ∉ NIH.UniqueDisjointDomain 3 4 := by
  intro hx
  rcases hx.1 0 with huniq | hall
  · exact absurd (huniq 0 1 (by decide) (by decide)) (by decide)
  · exact absurd (hall 2) (by decide)
