/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.CandidateList
import Mathlib.Tactic.Linarith

/-!
# The lists of all groups of a compressed row

Each group enumerates the previous list and the endpoints of its increment. Starting with the
empty list, its retention bits determine the next list. If the preceding groups retain only
representatives above the threshold and retain every representative above twice the threshold,
the list represents the corresponding clamped state.

## Main definitions

* `Cslib.RowCompression.CandidateRow`: the terms of the increments, and the tests.
* `Cslib.RowCompression.CandidateRow.pos`: the positions of the lists.
* `Cslib.RowCompression.CandidateRow.repPos`: the representatives of a group.

## Main results

* `Cslib.RowCompression.CandidateRow.posList`: the lists of the clamped states.
* `Cslib.RowCompression.CandidateRow.tests_of_approx`: retention from a buffered comparison.
* `Cslib.RowCompression.CandidateRow.threshold_eq`, `Cslib.RowCompression.CandidateRow.default_eq`:
  the thresholds and the defaults from the representatives.
-/

public section

namespace Cslib.RowCompression

open Finset
open scoped BigOperators

variable {ι : Type*}

/-- The terms of the increments of the groups, and the test of the candidates. -/
structure CandidateRow (s : Finset ι) (Δ : ℕ → ι → Fin 2 → ℝ) where
  /-- The number of terms of a group. -/
  terms : ℕ → ℕ
  /-- The endpoints of the terms. -/
  term : ℕ → ℕ → Option ι
  /-- The test whether a candidate of a group is kept. -/
  keep : ℕ → ℕ → Bool
  /-- Enumerated endpoints belong to the row's support set. -/
  mem (j e y) : e < terms j → term j e = some y → y ∈ s
  /-- The increment vanishes at positions absent from the enumeration. -/
  cover (j y) : (∀ e < terms j, term j e ≠ some y) → Δ j y = 0

namespace CandidateRow

variable {s : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ} (X : CandidateRow s Δ) (n : ℕ → ℕ)

/-- Candidate rows agree when their term enumeration and retention bits agree. -/
theorem eq_of_data {X Y : CandidateRow s Δ} (hc : X.terms = Y.terms) (ht : X.term = Y.term)
    (hk : X.keep = Y.keep) : X = Y := by
  cases X
  cases Y
  cases hc
  cases ht
  cases hk
  rfl

/-- The number of candidates of a group. -/
@[expose] def count : ℕ → ℕ
  | 0 => X.terms 0
  | j + 1 => n j + X.terms (j + 1)

/-- The length of the list before a group. -/
@[expose] def oldLen : ℕ → ℕ
  | 0 => 0
  | j + 1 => n j

theorem count_eq (j : ℕ) : X.count n j = oldLen n j + X.terms j := by
  cases j <;> simp [count, oldLen]

open Classical in
/-- The positions of the list before a group. -/
@[expose] noncomputable def pos : ℕ → ℕ → Option ι
  | 0 => fun _ => none
  | j + 1 => fun o => (nthCand (oldLen n j + X.terms j) (fun c => X.keep j c = true) o).bind
      fun c => if IsRep (candPos (oldLen n j) (pos j) (X.term j)) c then
        candPos (oldLen n j) (pos j) (X.term j) c else none

/-- The candidates of a group. -/
@[expose] noncomputable def cand (j : ℕ) : ℕ → Option ι :=
  candPos (oldLen n j) (X.pos n j) (X.term j)

open Classical in
/-- The representatives of a group. -/
@[expose] noncomputable def repPos (j c : ℕ) : Option ι :=
  if IsRep (X.cand n j) c then X.cand n j c else none

theorem pos_succ (j o : ℕ) : X.pos n (j + 1) o =
    (nthCand (X.count n j) (fun c => X.keep j c = true) o).bind (X.repPos n j) := by
  rw [count_eq]
  rfl

variable {X n} {K : ℕ → ℕ} {ρ R : ℕ → ℝ}

/-- The clamped state before a group. -/
noncomputable abbrev state (s : Finset ι) (n K : ℕ → ℕ) (ρ R : ℕ → ℝ)
    (Δ : ℕ → ι → Fin 2 → ℝ) (j : ℕ) : State ι := clampedIterate s n K ρ R Δ ⟨0, 0⟩ j

/-- The row of a group before the compression. -/
noncomputable abbrev input (s : Finset ι) (n K : ℕ → ℕ) (ρ R : ℕ → ℝ) (Δ : ℕ → ι → Fin 2 → ℝ)
    (j : ℕ) : ι → Fin 2 → ℝ := (state s n K ρ R Δ j).row + Δ j

/-- The threshold of a group. -/
noncomputable abbrev thresholdAt (s : Finset ι) (n K : ℕ → ℕ) (ρ R : ℕ → ℝ)
    (Δ : ℕ → ι → Fin 2 → ℝ) (j : ℕ) : ℝ :=
  threshold s (n j) (ρ j) (state s n K ρ R Δ j).defaultValue (input s n K ρ R Δ j)

variable (X n) in
/-- The test of a group errs only between the threshold and twice the threshold. -/
structure Tests (K : ℕ → ℕ) (ρ R : ℕ → ℝ) (j : ℕ) : Prop where
  sound : ∀ c < X.count n j, X.keep j c = true → ∃ y, X.repPos n j c = some y ∧
    thresholdAt s n K ρ R Δ j < entrySize (input s n K ρ R Δ j y)
  complete : ∀ c < X.count n j, ∀ y, X.repPos n j c = some y →
    2 * thresholdAt s n K ρ R Δ j < entrySize (input s n K ρ R Δ j y) → X.keep j c = true

/-- A buffered approximate comparison supplies the retention tests. Each estimate may err by
one eighth of the floor, and the comparison keeps representatives above the estimated threshold
plus half the floor. -/
theorem tests_of_approx {j : ℕ} (hρ : 0 ≤ ρ j) (estimatedThreshold : ℝ)
    (estimatedSize : ℕ → ℝ)
    (hthreshold : |estimatedThreshold - thresholdAt s n K ρ R Δ j| ≤ ρ j / 8)
    (hsize : ∀ c < X.count n j, ∀ y, X.repPos n j c = some y →
      |estimatedSize c - entrySize (input s n K ρ R Δ j y)| ≤ ρ j / 8)
    (hkeep : ∀ c < X.count n j, X.keep j c = true ↔
      (X.repPos n j c).isSome ∧ estimatedThreshold + ρ j / 2 < estimatedSize c) :
    X.Tests n K ρ R j := by
  have hfloor : ρ j ≤ thresholdAt s n K ρ R Δ j := floor_le_threshold
  obtain ⟨hunder, hover⟩ := abs_le.mp hthreshold
  constructor
  · intro c hc hk
    obtain ⟨hrep, hcmp⟩ := (hkeep c hc).mp hk
    cases hpos : X.repPos n j c with
    | none => simp [hpos] at hrep
    | some y =>
      refine ⟨y, rfl, ?_⟩
      have h := (abs_le.mp (hsize c hc y hpos)).2
      linarith
  · intro c hc y hpos hy
    refine (hkeep c hc).mpr ⟨by simp [hpos], ?_⟩
    have h := (abs_le.mp (hsize c hc y hpos)).1
    linarith

/-- The representatives of a group list its row before the compression. -/
theorem posList_reps {j : ℕ} (h : PosList s (state s n K ρ R Δ j).defaultValue
    (state s n K ρ R Δ j).row (oldLen n j) (X.pos n j)) :
    PosList s (state s n K ρ R Δ j).defaultValue (input s n K ρ R Δ j) (X.count n j)
      (X.repPos n j) := by
  classical
  rw [count_eq]
  exact h.reps (fun e he y hy => X.mem j e y he hy) fun y hy => X.cover j y hy

/-- **The lists of the clamped states**, if the tests of the earlier groups err only between the
threshold and twice the threshold. -/
theorem posList (hn : ∀ j, 0 < n j) (hR : ∀ j, 0 ≤ R j) :
    ∀ j, (∀ i < j, X.Tests n K ρ R i) → PosList s (state s n K ρ R Δ j).defaultValue
      (state s n K ρ R Δ j).row (oldLen n j) (X.pos n j) := by
  intro j
  induction j with
  | zero => exact fun _ => PosList.zero
  | succ j ih =>
    intro ht
    have hr := posList_reps (ih fun i hi => ht i (by omega))
    have hz : 0 ≤ (state s n K ρ R Δ j).defaultValue :=
      clampedIterate_default_nonneg le_rfl (fun i _ => hR i)
    have hk := hr.kept (n := n j) (K := K j) (ρ := ρ j) hz (hn j)
      (p := fun c => X.keep j c = true) (ht j (Nat.lt_succ_self j)).sound
      (ht j (Nat.lt_succ_self j)).complete
    have hc := PosList.clamp (a := advance s (n j) (K j) (ρ j) (Δ j) (state s n K ρ R Δ j)) hk
      newDefault_nonneg (hR j)
    have hp : (X.pos n (j + 1)) = nthPos (X.count n j) (fun c => X.keep j c = true)
        (X.repPos n j) := funext fun o => pos_succ X n j o
    rw [hp]
    exact hc

/-- **The threshold** of a group from its representatives. -/
theorem threshold_eq (hn : ∀ j, 0 < n j) (hR : ∀ j, 0 ≤ R j) {j : ℕ}
    (ht : ∀ i < j, X.Tests n K ρ R i) : thresholdAt s n K ρ R Δ j =
      max (state s n K ρ R Δ j).defaultValue (max (ρ j) (kthLargest (n j) (range (X.count n j))
        (PosList.guarded (X.repPos n j) fun y => entrySize (input s n K ρ R Δ j y)))) :=
  (posList_reps (posList hn hR j ht)).threshold_eq
    (clampedIterate_default_nonneg le_rfl (fun i _ => hR i))
    (hn j)

/-- **The default** after a group from its representatives. -/
theorem default_eq (hn : ∀ j, 0 < n j) (hK : ∀ j, 0 < K j) (hR : ∀ j, 0 ≤ R j) {j : ℕ}
    (ht : ∀ i < j, X.Tests n K ρ R i) : (state s n K ρ R Δ (j + 1)).defaultValue =
      min (R j) (max (thresholdAt s n K ρ R Δ j) (min (max (state s n K ρ R Δ j).defaultValue
        (kthLargest (K j) (range (X.count n j))
          (PosList.guarded (X.repPos n j) fun y => input s n K ρ R Δ j y 0)))
        (3 * thresholdAt s n K ρ R Δ j))) := by
  have h := (posList_reps (posList hn hR j ht)).newDefault_eq (n := n j) (ρ := ρ j)
    (clampedIterate_default_nonneg le_rfl (fun i _ => hR i)) (hK j)
  exact congrArg (min (R j)) h

/-- A representative from the new terms has the default entry in the preceding clamped row. -/
theorem state_row_cand (hn : ∀ j, 0 < n j) (hR : ∀ j, 0 ≤ R j) {j : ℕ}
    (ht : ∀ i < j, X.Tests n K ρ R i) {c : ℕ} {y : ι} (hc : X.repPos n j c = some y)
    (hco : oldLen n j ≤ c) :
    (state s n K ρ R Δ j).row y = defaultEntry (state s n K ρ R Δ j).defaultValue := by
  refine (posList hn hR j ht).cover y fun o ho he => ?_
  classical
  unfold repPos at hc
  split_ifs at hc with hrep
  have ho' : X.cand n j o = some y := by rw [cand, candPos, ite_eq_left ho, he]
  exact hrep.2 o (by omega) (ho'.trans hc.symm)

end CandidateRow

end Cslib.RowCompression
