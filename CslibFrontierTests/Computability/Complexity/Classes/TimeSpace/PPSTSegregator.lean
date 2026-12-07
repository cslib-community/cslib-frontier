/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TimeSpace.PPSTSegregator

/-!
# Tests for `CslibFrontier.Computability.Complexity.Classes.TimeSpace.PPSTSegregator`

Concrete checks for `IsNonCrossing`, `card_edges_nonCrossing_le`, `isNonCrossing_condense`,
`scheduleMultiPushdownGraph`, `ancestorsAvoiding`, `computableInPolyTime_logStar`, and
`exists_segregator_multiPushdown_logStar`.
-/

namespace CslibFrontierTests.PPSTSegregator

open Finset Cslib.Complexity.PPST Cslib.Complexity.HPV Turing.MultiTapeTM Turing.MultiTapePTM

/-- Positive witness: maximal 5-edge outerplanar DAG on `Fin 4` is non-crossing, obeys the
`2 * m` edge bound, and condenses to a non-crossing relation on `Fin 2`. -/
example :
    let R : Fin 4 → Fin 4 → Prop := fun u v =>
      u.val + 1 = v.val ∨ (u.val = 0 ∧ v.val = 2) ∨ (u.val = 0 ∧ v.val = 3)
    haveI : DecidableRel R := fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))
    IsNonCrossing R ∧
      #(univ.filter fun p : Fin 4 × Fin 4 => R p.1 p.2) ≤ 2 * 4 ∧
      IsNonCrossing (fun p q : Fin 2 =>
        p < q ∧ ∃ u v : Fin 4, u.val / 2 = p.val ∧ v.val / 2 = q.val ∧ R u v) := by
  intro R
  have hnc : IsNonCrossing R := by
    refine ⟨fun u v h => ?_, fun u₁ v₁ u₂ v₂ h₁ h₂ hc => ?_⟩
    · fin_cases u <;> fin_cases v <;> simp_all [R]
    · fin_cases u₁ <;> fin_cases v₁ <;> fin_cases u₂ <;> fin_cases v₂ <;> simp_all [R]
  exact ⟨hnc, card_edges_nonCrossing_le R hnc, isNonCrossing_condense hnc⟩

/-- Model boundary: a crossing pair `(0, 2)` and `(1, 3)` is rejected by `IsNonCrossing`. -/
example : ¬ IsNonCrossing (fun u v : Fin 4 => (u.val = 0 ∧ v.val = 2) ∨ (u.val = 1 ∧ v.val = 3)) :=
  fun h => h.2 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩
    (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by decide)

/-- Model boundary: a self-loop `(0, 0)` is rejected by `IsNonCrossing`. -/
example : ¬ IsNonCrossing (fun u v : Fin 2 => u = 0 ∧ v = 0) :=
  fun h => lt_irrefl (0 : Fin 2) (h.1 0 0 ⟨rfl, rfl⟩)

/-- Spine edge `(0, 1)`, right-excursion edge `(0, 4)`, and ancestor-cone order property on a
concrete 5-epoch work-tape excursion schedule. -/
example :
    let σ : Schedule 1 5 := fun e _ =>
      match e.val with
      | 0 | 1 => SignType.pos
      | 2 | 3 => SignType.neg
      | _ => SignType.zero
    let G := scheduleMultiPushdownGraph σ
    G.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
      G.Adj ⟨0, by decide⟩ ⟨4, by decide⟩ ∧
      ∀ u ∈ ancestorsAvoiding G ({⟨1, by decide⟩} : Finset (Fin 5)) ⟨4, by decide⟩,
        u ≤ ⟨4, by decide⟩ := by
  intro σ G
  have hprev :
      prevSlot σ ⟨4, by decide⟩ 0 ⟨0, by decide⟩ = some (⟨0, by decide⟩, ⟨0, by decide⟩) := by
    rw [prevSlot_eq_some_iff]
    refine ⟨by decide, ?_, fun j h0j hj4 => ?_⟩
    · simp [portBlock, scheduleBlock, σ]
    · fin_cases j <;> simp [InWindow, portBlock, scheduleBlock, σ] at h0j hj4 ⊢
  exact ⟨scheduleMultiPushdownGraph_adj_of_succ σ rfl,
    scheduleMultiPushdownGraph_adj_of_prevSlot σ hprev,
    fun _ hu => le_of_mem_ancestorsAvoiding G _ hu⟩

example : ComputableInPolyTime Nat.logStar encNat encUnary ∧
    ComputableInPolyTime Nat.logStar encNat encNat :=
  ⟨computableInPolyTime_logStar_unary, computableInPolyTime_logStar⟩

example : ∃ N₀ : ℕ, ∃ _ : 1 ≤ N₀, ∀ (N : ℕ) (_ : N₀ ≤ N) (G : MultiPushdownGraph 1 N),
    ∃ J : Finset (Fin N),
      ⟨N - 1, by omega⟩ ∈ J ∧
      #J ≤ 8 * (1 + 1) * N / (Nat.logStar N + 1) + 2 ∧
      ∀ v : Fin N, #(ancestorsAvoiding G J v) ≤ 1 + 16 * 1 * N / (Nat.logStar N + 1) :=
  exists_segregator_multiPushdown_logStar (r := 1)

/-- Boundary case `r = 0`: edgeless graphs admit the trivial singleton segregator `{N - 1}`. -/
example : ∃ N₀ : ℕ, ∃ _ : 1 ≤ N₀, ∀ (N : ℕ) (_ : N₀ ≤ N) (G : MultiPushdownGraph 0 N),
    ∃ J : Finset (Fin N),
      ⟨N - 1, by omega⟩ ∈ J ∧
      #J ≤ 8 * (0 + 1) * N / (Nat.logStar N + 1) + 2 ∧
      ∀ v : Fin N, #(ancestorsAvoiding G J v) ≤ 1 + 16 * 0 * N / (Nat.logStar N + 1) :=
  exists_segregator_multiPushdown_logStar (r := 0)

end CslibFrontierTests.PPSTSegregator
