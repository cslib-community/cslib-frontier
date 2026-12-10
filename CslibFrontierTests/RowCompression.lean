/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression
import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.CandidateRow
import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.Listing
import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.RowFunction
import CslibFrontier.Computability.LogSpaceDerandomization.NormalizedAtomRows.SecondEnvelope
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Row-compression and envelope boundary tests

Concrete boundary checks for `RowCompression` updates (preserved large entries, transition-band
clipping, signed entries, empty real rows), representative deduplication in `CandidateRow`,
tied-value `firstRank` from shorter lists, `RowFunction` / `clippedError` negative witnesses, and
width/usage counterexamples for `rowNormPow` and `kthLargest`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.RowCompression

open Finset Cslib Cslib.RowCompression

namespace Update

private def largeRow : Fin 2 → Fin 2 → ℝ := ![![10, 0], ![0, 0]]

private theorem large_threshold : threshold univ 2 1 0 largeRow = 1 := by
  norm_num [threshold, kthLargest, entrySize, largeRow, Fin.univ_succ, filter_insert,
    filter_singleton]

private theorem large_default : newDefault univ 2 1 1 0 largeRow = 3 := by
  unfold newDefault
  rw [large_threshold]
  norm_num [kthLargest, largeRow, Fin.univ_succ, filter_insert, filter_singleton]

example : update univ 2 1 1 0 largeRow = ![![10, 0], ![3, 0]] := by
  unfold update
  rw [large_threshold, large_default]
  funext y ν
  fin_cases y <;> fin_cases ν <;>
    norm_num [updateEntry, defaultEntry, radius, entrySize, largeRow]

example : candidates univ 2 1 0 largeRow = {0} := by
  unfold candidates
  rw [large_threshold]
  ext y
  fin_cases y <;> norm_num [entrySize, largeRow]

private noncomputable def transitionRow : Fin 2 → Fin 2 → ℝ := ![![0, 21 / 10], ![0, 0]]

private theorem transition_threshold : threshold univ 2 1 0 transitionRow = 1 := by
  have hr : kthLargest 2 univ (fun y => entrySize (transitionRow y)) = 0 := by
    refine le_antisymm (not_lt.mp fun hlt => ?_) kthLargest_nonneg
    have hcard := (lt_kthLargest_iff (by norm_num) le_rfl).mp hlt
    have hsupport : ({y | 0 < entrySize (transitionRow y)} : Finset (Fin 2)) = {0} := by
      ext y
      fin_cases y <;> norm_num [entrySize, transitionRow]
    rw [hsupport] at hcard
    norm_num at hcard
  norm_num [threshold, hr]

private theorem transition_default : newDefault univ 2 1 1 0 transitionRow = 1 := by
  unfold newDefault
  rw [transition_threshold]
  norm_num [kthLargest, transitionRow, Fin.univ_succ, filter_insert, filter_singleton]

-- Size 2.1 is in the transition band (2,3); radius 0.7 clips both coordinates.
example : update univ 2 1 1 0 transitionRow = ![![3 / 10, 7 / 10], ![1, 0]] := by
  unfold update
  rw [transition_threshold, transition_default]
  funext y ν
  fin_cases y <;> fin_cases ν <;>
    norm_num [updateEntry, defaultEntry, radius, entrySize, transitionRow]

-- Large signed entries are preserved; no nonnegativity premise on row entries is hidden.
example : updateEntry 1 3 (![(-10), -4] : Fin 2 → ℝ) = ![-10, -4] := by
  apply updateEntry_eq_self_of_three_mul_le <;> norm_num [entrySize]

-- The empty real row has a well-defined default; dummies are not counted as real IDs.
example : newDefault (∅ : Finset (Fin 2)) 1 1 1 2 largeRow = 2 ∧
    candidates (∅ : Finset (Fin 2)) 1 1 2 largeRow = ∅ := by
  norm_num [newDefault, candidates, threshold, kthLargest]

-- Negative witnesses: negative outputs fail `RowFunction`, and unclipping needs error `< 1`.
example (e g η₀ T R₀ L : ℝ) : ¬ RowFunction (fun _ _ _ => -1) e g η₀ T R₀ L :=
  fun h => by linarith [h.nonneg 0 0 0]

example : clippedError 0 0 ![2, 0] = 1 ∧ ¬ |(2 : ℝ) - 0| ≤ (1 + 0) * 1 := by
  norm_num [clippedError]

end Update

namespace Candidates

example :
    let old (_ : ℕ) : Option ℕ := some 0
    let fresh (i : ℕ) : Option ℕ := if i = 2 then some 1 else some 0
    let position := candPos 1 old fresh
    IsRep position 0 ∧ ¬ IsRep position 1 ∧ ¬ IsRep position 2 ∧ IsRep position 3 := by
  dsimp only
  refine ⟨by simp [IsRep, candPos], ?_, ?_, ?_⟩
  · intro h
    exact h.2 0 (by decide) (by simp [candPos])
  · intro h
    exact h.2 0 (by decide) (by simp [candPos])
  · refine ⟨by simp [candPos], ?_⟩
    intro i hi
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl | rfl | rfl <;> simp [candPos]

private def zeroRow : CandidateRow (Finset.univ : Finset Unit) (fun _ _ _ => 0) where
  terms _ := 1
  term _ _ := some ()
  keep _ _ := false
  mem _ _ _ _ _ := Finset.mem_univ _
  cover _ _ _ := rfl

example :
    let one : ℕ → ℕ := fun _ => 1
    let floor : ℕ → ℝ := fun _ => 1
    let prev := CandidateRow.state Finset.univ one one floor floor (fun _ _ _ => 0) 1
    0 < zeroRow.count one 0 ∧ zeroRow.repPos one 0 0 = some () ∧
      zeroRow.keep 0 0 = false ∧
      PosList Finset.univ prev.defaultValue prev.row 1 (zeroRow.pos one 1) := by
  dsimp only
  have hcount : 0 < zeroRow.count (fun _ => 1) 0 := by decide
  have hrep : zeroRow.repPos (fun _ => 1) 0 0 = some () := by
    simp [CandidateRow.repPos, CandidateRow.cand, CandidateRow.oldLen, candPos, IsRep, zeroRow]
  refine ⟨hcount, hrep, rfl, ?_⟩
  apply zeroRow.posList (fun _ => by decide) (fun _ => zero_le_one) 1
  intro j hj
  have hj0 : j = 0 := by omega
  subst j
  constructor
  · intro _ _ hk
    cases hk
  · intro _ _ y _ hlarge
    have hfloor : (1 : ℝ) ≤ CandidateRow.thresholdAt (Finset.univ : Finset Unit)
        (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ _ _ => 0) 0 :=
      floor_le_threshold
    have hsize : entrySize (CandidateRow.input (Finset.univ : Finset Unit)
        (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ _ _ => 0) 0 y) = 0 := by
      simp [clampedIterate, entrySize]
    rw [hsize] at hlarge
    linarith

end Candidates

namespace Listing

private def listed : Finset ℕ := {0, 1}

private noncomputable def tiedRow (y : ℕ) : Fin 2 → ℝ :=
  if y ∈ listed then defaultEntry 5 else defaultEntry 1

-- The two equal values both count, and the next rank is the positive default.
example :
    firstRank ({0, 1, 2} : Finset ℕ) 2 1 tiedRow = 5 ∧
      firstRank ({0, 1, 2} : Finset ℕ) 3 1 tiedRow = 1 := by
  classical
  have hl : Lists ({0, 1, 2} : Finset ℕ) 1 tiedRow listed id := by
    refine ⟨fun _ _ _ _ h => h, ?_, ?_⟩
    · intro c hc
      simp only [listed, mem_insert, mem_singleton] at hc ⊢
      tauto
    · intro y hy
      have h : y ∉ listed := fun hm => hy y hm rfl
      simp [tiedRow, h]
  have hv c (hc : c ∈ listed) : tiedRow c 0 = 5 := by
    simp [tiedRow, hc, defaultEntry]
  have hcard : #listed = 2 := by decide
  rw [hl.firstRank_eq (K := 2) (by norm_num) (by decide),
    hl.firstRank_eq (K := 3) (by norm_num) (by decide)]
  have h₂ : kthLargest 2 listed (fun c => tiedRow c 0) = 5 := by
    refine le_antisymm (kthLargest_le (by norm_num) fun c hc => (hv c hc).le) ?_
    apply (le_kthLargest_iff (by decide) (by norm_num)).mpr
    have hf : (listed.filter fun c => (5 : ℝ) ≤ tiedRow c 0) = listed :=
      filter_eq_self.mpr fun c hc => (hv c hc).ge
    rw [hf, hcard]
  have h₃ : kthLargest 3 listed (fun c => tiedRow c 0) ≤ 1 := by
    by_contra! h
    have hcount := (lt_kthLargest_iff (by decide) (by norm_num : (0 : ℝ) ≤ 1)).mp h
    have hle := hcount.trans (card_filter_le _ _)
    rw [hcard] at hle
    omega
  simpa only [id_eq, h₂, max_eq_left h₃] using
    (show max (1 : ℝ) 5 = 5 ∧ (1 : ℝ) = 1 by norm_num)

end Listing

namespace EnvelopeBoundaries

open Matrix Matrix.HierarchyParams.H4RankEnvironment.NormalizedMoments

attribute [local instance] Classical.propDecidable

-- A width-free replacement is false, rather than merely absent from the statement.
example : ¬ rowNormPow 4 2 1 (fun (_ : Unit) (_ : Bool) => True) (fun _ _ => True)
      (fun _ _ _ => (1 : ℝ)) ≤
    rowNormPow 4 2 1 (fun (_ : Unit) (_ : Bool) => True) (fun _ _ => True)
      (fun _ _ y => if y then (1 : ℝ) else 0) := by
  norm_num [rowNormPow, Fintype.sum_bool, Finset.expect]

-- Empty conditioning contributes zero despite a nonzero raw error.
example : rowNormPow 4 2 1 (fun (_ : Bool) (_ : Bool) => True) (fun _ _ => False)
    (fun _ x y => min 1 (|(3 : ℝ)| * rowSliceMean
      (fun (_ : Bool) (_ : Bool) => True) (fun _ _ => False) (fun _ _ _ => 7) x y)) = 0 := by
  simp [rowNormPow, rowSliceMean]

-- An error outside usage can dominate the full rank; replacing that max by usage loses it.
example : kthLargest 1 (univ : Finset Bool) (fun y => |if y then (0 : ℝ) else 3|) = 3 ∧
    kthLargest 1 ({true} : Finset Bool) (fun y => |if y then (0 : ℝ) else 3|) = 0 := by
  constructor
  · apply le_antisymm
    · apply kthLargest_le (by norm_num : (0 : ℝ) ≤ 3)
      intro y _
      cases y <;> norm_num
    · have hm := abs_le_kthLargest_one (univ : Finset Bool)
        (fun y => if y then (0 : ℝ) else 3) false (mem_univ _)
      norm_num only [Bool.false_eq_true, ↓reduceIte,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at hm
      exact hm
  · apply le_antisymm
    · apply kthLargest_le le_rfl
      intro y hy
      simp only [mem_singleton] at hy
      subst y
      norm_num
    · exact kthLargest_nonneg

end EnvelopeBoundaries

end CslibFrontierTests.RowCompression
