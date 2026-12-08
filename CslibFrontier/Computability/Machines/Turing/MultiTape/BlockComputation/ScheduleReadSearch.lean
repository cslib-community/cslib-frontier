/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ScheduleReadWindow
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExplicitBlockNetwork.Table

/-!
# Streaming the last earlier provider interval

The search retains the binary schedule, target interval and port, a binary cursor and at most one
previous matching index. It visits earlier intervals in increasing order, replacing the saved
index on a match. Window membership is computed by streamed digit counts. No list of indices or
runtime power is allocated.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.ScheduleRead

/-- Actual schedule number, target interval and target port. -/
abbrev SearchArgs := ℕ × ℕ × ℕ

/-- Retained search arguments, next candidate interval and last matching interval. -/
abbrev SearchState := SearchArgs × ℕ × Option ℕ

/-- The retained search arguments of a search state. -/
abbrev SearchState.args (s : SearchState) : SearchArgs := s.1

/-- The next candidate interval cursor of a search state. -/
abbrev SearchState.cursor (s : SearchState) : ℕ := s.2.1

/-- The last matching interval recorded by a search state, if any. -/
abbrev SearchState.latest (s : SearchState) : Option ℕ := s.2.2

/-- Check one candidate and advance the binary cursor, retaining the original arguments. -/
@[expose] def searchStep (k c : ℕ) : SearchState → SearchState :=
  fun (a, j, previous) =>
    let (σ, i, δ) := a
    (a, j + 1, if inWindow k c (σ, i, δ, j) then some j else previous)

/-- Search the earlier intervals without materializing their indices. -/
@[expose] def search (k c : ℕ) (a : SearchArgs) : Option ℕ :=
  let (_, i, _) := a
  ((searchStep k c)^[i] (a, 0, none)).latest

/-- Every iteration retains the original schedule and target. -/
theorem searchIterate_context (k c : ℕ) (a : SearchArgs) (j : ℕ) :
    ((searchStep k c)^[j] (a, 0, none)).args = a := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    simpa only [searchStep] using ih

/-- The search cursor equals the number of completed iterations. -/
theorem searchIterate_cursor (k c : ℕ) (a : SearchArgs) (j : ℕ) :
    ((searchStep k c)^[j] (a, 0, none)).cursor = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    simpa only [searchStep] using congrArg Nat.succ ih

/-- The retained option is absent exactly before any match, and otherwise records a greatest
matching candidate among the intervals already visited. -/
theorem searchIterate_spec (k c σ i δ j : ℕ) :
    match ((searchStep k c)^[j] ((σ, i, δ), 0, none)).latest with
    | none => ∀ n, n < j → inWindow k c (σ, i, δ, n) = false
    | some n => n < j ∧ inWindow k c (σ, i, δ, n) = true ∧
        ∀ m, m < j → inWindow k c (σ, i, δ, m) = true → m ≤ n := by
  induction j with
  | zero => intro n hn; omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases hst : (searchStep k c)^[j] ((σ, i, δ), 0, none) with ⟨a, cur, latest⟩
    have ha : a = (σ, i, δ) := by simpa only [hst] using searchIterate_context k c (σ, i, δ) j
    have hcur : cur = j := by simpa only [hst] using searchIterate_cursor k c (σ, i, δ) j
    simp only [hst, SearchState.latest] at ih
    simp only [ha, hcur, searchStep, SearchState.latest]
    cases hp : inWindow k c (σ, i, δ, j) with
    | true =>
      simp only [↓reduceIte]
      exact ⟨by omega, hp, fun m hm _ => by omega⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases latest with
      | none =>
        intro m hm
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hmj | rfl
        · exact ih m hmj
        · exact hp
      | some n =>
        refine ⟨by omega, ih.2.1, fun m hm hmatch => ?_⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hmj | rfl
        · exact ih.2.2 m hmj hmatch
        · exact absurd hmatch (by simp [hp])

/-- A retained predecessor is always smaller than the number of visited intervals. -/
theorem searchIterate_latest_bound (k c : ℕ) (a : SearchArgs) (j n : ℕ)
    (h : ((searchStep k c)^[j] (a, 0, none)).latest = some n) : n < j := by
  rcases a with ⟨σ, i, δ⟩
  have hs := searchIterate_spec k c σ i δ j
  rw [h] at hs
  exact hs.1

/-- Streaming search computes the existing numeric last-provider operation. -/
theorem search_eq_lastBeforeNum (k c σ i δ : ℕ) :
    search k c (σ, i, δ) = lastBeforeNum k σ c i δ := by
  have hs := searchIterate_spec k c σ i δ i
  change ((searchStep k c)^[i] ((σ, i, δ), 0, none)).latest = _
  cases hl : ((searchStep k c)^[i] ((σ, i, δ), 0, none)).latest with
  | none =>
    simp only [hl] at hs
    symm
    simp only [lastBeforeNum, Option.map_eq_none_iff, List.find?_eq_none, List.mem_range]
    intro j hj hmatch
    rw [← inWindow_eq, hs (i - 1 - j) (by omega)] at hmatch
    contradiction
  | some n =>
    simp only [hl] at hs
    have hfind : ((List.range i).find? fun j =>
        inWindowNum k σ c i δ (i - 1 - j)) = some (i - 1 - n) := by
      rw [List.find?_range_eq_some]
      refine ⟨?_, List.mem_range.mpr (by omega), ?_⟩
      · simpa only [show i - 1 - (i - 1 - n) = n by omega, ← inWindow_eq] using hs.2.1
      · intro j hj
        rw [Bool.not_eq_true', Bool.eq_false_iff, ← inWindow_eq]
        exact fun hmatch => absurd (hs.2.2 (i - 1 - j) (by omega) hmatch) (by omega)
    simp only [lastBeforeNum, hfind, Option.map_some, Option.some.injEq]
    omega

/-- The native reader finds exactly the functional schedule's last earlier provider. -/
theorem search_eq_lastBefore {k q : ℕ} (σ : ℕ) (i : Fin q) (h : Fin k) (δ : Fin 3) :
    search k (h + 1) (σ, i, δ) =
      (lastBefore (InWindow (scheduleOfNat k q σ) h
        (portBlock (scheduleOfNat k q σ) i h δ)) i).map Fin.val := by
  rw [search_eq_lastBeforeNum, lastBeforeNum_eq]

end Turing.MultiTapePTM.BlockComputation.ScheduleRead
