/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.Paging.FIFO
import CslibFrontier.DataStructure.Paging.LowerBound
import CslibFrontier.DataStructure.Paging.RandomizedLowerBound
import CslibFrontier.Init
import Mathlib.Tactic.NormNum

/-!
# Tests for Deterministic Paging (LRU, FIFO, LIFO) and `H_k` Lower Bounds

Covers computable LRU/FIFO/LIFO traces (including Belady's anomaly and the LIFO `k = 1` vs `k ≥ 2`
threshold), tight `k`-competitiveness witnesses, custom history-strategy instantiation, and
FKLMSY's `H_k` randomized lower bound on `BehavioralStrategy` and `RandStrategy` mixtures.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Paging

open Cslib.DataStructure.Online Cslib.DataStructure.Paging
open scoped ENNReal

/-! ### Computable LRU, FIFO, and LIFO traces -/

example :
    fifoRun 2 [2, 1] [1, 3] = [3, 2] ∧
    lruRun 2 [2, 1] [1, 3] = [3, 1] ∧
    lruFaults 3 ([] : List Nat) [1, 2, 3, 2, 4, 1, 2, 4] = 5 ∧
    lruRun 3 ([] : List Nat) [1, 2, 3, 2, 4, 1, 2, 4] = [4, 2, 1] := by
  decide

-- Belady's anomaly for FIFO (`9 < 10` faults at capacities `3` vs `4`).
example :
    let belady : List Nat := [1, 2, 3, 4, 1, 2, 5, 1, 2, 3, 4, 5]
    fifoFaults 3 [] belady = 9 ∧ fifoFaults 4 [] belady = 10 := by
  decide

private def cyclicReqs : List Nat := [2, 0, 1, 2, 0, 1]

private def cyclicOffStates : List (Finset Nat) :=
  offlineLookahead 2 0 [0, 1, 2] ({0, 1} : Finset Nat) cyclicReqs

-- Exact tightness `lruFaults = 6 = 2 * 3 = k * optFaults` on `cyclicReqs`.
example :
    lruFaults 2 [1, 0] cyclicReqs = 6 ∧
    (problem Nat 2).ValidSchedule ({0, 1} : Finset Nat) cyclicReqs cyclicOffStates ∧
    (problem Nat 2).scheduleCost ({0, 1} : Finset Nat) cyclicReqs cyclicOffStates = 3 :=
  ⟨by decide,
    validSchedule_offlineLookahead (by omega) 0 (by decide) rfl cyclicReqs
      (by decide) (by decide) (by decide),
    by decide⟩

/-! ### Non-LRU deterministic strategy via `DetStrategy.ofHistory` -/

private def minIndexNext (k : Nat) (s : Finset (Fin (k + 1))) (p : Fin (k + 1)) :
    Finset (Fin (k + 1)) :=
  if p ∈ s then s
  else if s.card < k then insert p s
  else
    match (List.finRange (k + 1)).find? (· ∈ s) with
    | some e => insert p (s.erase e)
    | none => insert p s

private theorem validStep_minIndexNext {k : Nat} (hk : 0 < k) {s : Finset (Fin (k + 1))}
    (hs : s.card ≤ k) (p : Fin (k + 1)) :
    ValidStep k s p (minIndexNext k s p) := by
  unfold minIndexNext
  split
  · next hp => exact validStep_hit hs hp
  · next hp =>
    split
    · next hlt => exact validStep_insert hlt hp
    · next hlt =>
      have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne
      cases hfind : (List.finRange (k + 1)).find? (· ∈ s) with
      | some e =>
        have he : e ∈ s := by simpa only [decide_eq_true_eq] using List.find?_some hfind
        exact validStep_replace hs hp he
      | none =>
        have hfalse := List.find?_eq_none.mp hfind x (List.mem_finRange x)
        simp only [hx, decide_true, not_true_eq_false] at hfalse

private def minIndexStrategy (k : Nat) (hk : 0 < k) : DetStrategy (problem (Fin (k + 1)) k) :=
  DetStrategy.ofHistory (fun _ _ s p => minIndexNext k s p)
    fun {s₀ _ s} r hs₀ ⟨states, hv, hf⟩ => by
      subst s
      exact validStep_minIndexNext hk (validCache_finalState hs₀ hv) r

example (b : Nat) :
    (minIndexStrategy 2 (by omega)).cost ∅
      (adversaryRequests 0 (List.finRange 3) (minIndexStrategy 2 (by omega)) ∅ 6) = 6 ∧
    ¬ (minIndexStrategy 2 (by omega)).IsCompetitiveFrom ∅ 1 b :=
  ⟨by decide,
    fin_not_isCompetitiveFrom_empty_of_lt (by omega) (minIndexStrategy 2 (by omega)) (by omega) b⟩

/-! ### Tightness for LRU, FIFO, LIFO, and randomized `H_k` lower bounds -/

example (k : Nat) (hk : 0 < k) (b : Nat) :
    (lruStrategy (α := Fin (k + 1)) k hk).IsCompetitive k 0 ∧
      (lruStrategy (α := Fin (k + 1)) k hk).IsCompetitiveAnyInit k k ∧
      ¬ (lruStrategy (α := Fin (k + 1)) k hk).IsCompetitiveFrom ∅ (k - 1) b ∧
    (fifoStrategy (α := Fin (k + 1)) k hk).IsCompetitive k 0 ∧
      (fifoStrategy (α := Fin (k + 1)) k hk).IsCompetitiveAnyInit k k ∧
      ¬ (fifoStrategy (α := Fin (k + 1)) k hk).IsCompetitiveFrom ∅ (k - 1) b :=
  ⟨lruStrategy_isCompetitive k hk, lruStrategy_isCompetitiveAnyInit k hk,
    fin_not_isCompetitiveFrom_empty_of_lt hk (lruStrategy k hk) (by omega) b,
    fifoStrategy_isCompetitive k hk, fifoStrategy_isCompetitiveAnyInit k hk,
    fin_not_isCompetitiveFrom_empty_of_lt hk (fifoStrategy k hk) (by omega) b⟩

example (c b : Nat) :
    (lifoStrategy (α := Fin 2) 1 (by omega)).IsCompetitive 1 0 ∧
      ¬ (lifoStrategy (α := Fin 3) 2 (by omega)).IsCompetitiveFrom ∅ c b ∧
    lifoFaults 2 [] (lifoCounterexample [0] 1 2 2) = 7 ∧
      ∃ offStates,
        (problem Nat 2).ValidSchedule ∅ (lifoCounterexample [0] 1 2 2) offStates ∧
          (problem Nat 2).scheduleCost ∅ (lifoCounterexample [0] 1 2 2) offStates = 3 :=
  ⟨lifoStrategy_one_isCompetitive,
    fin_lifo_not_isCompetitiveFrom_empty (k := 2) (by omega) c b,
    by decide,
    exists_offline_lifoCounterexample (k := 2) (by omega) rfl (by decide) 2⟩

example (A : DetStrategy (problem (Fin 2) 1)) (b : Nat) :
    ∃ reqs offStates,
      (problem (Fin 2) 1).ValidSchedule ∅ reqs offStates ∧
        99 * (problem (Fin 2) 1).scheduleCost ∅ reqs offStates + b < 100 * A.cost ∅ reqs :=
  fin_exists_ratio_violation_empty_of_lt (by omega) A (by omega) b

-- `H_2 = 3 / 2` tightness on `Fin 3` and `Fin 3` vs `Fin 4` separation for `markingStrategy 2`.
example {b : ℝ≥0∞} (hb : b ≠ ⊤) :
    (markingStrategy (α := Fin 3) 2 (by omega)).IsCompetitive (3 / 2) 0 ∧
      ¬ (markingStrategy (α := Fin 3) 2 (by omega)).IsCompetitiveFrom ∅ (7 / 5) b ∧
      ¬ (markingStrategy (α := Fin 4) 2 (by omega)).IsCompetitive
        (ENNReal.ofReal (harmonic 2)) b := by
  have hH2 : ENNReal.ofReal (harmonic 2) = (3 : ℝ≥0∞) / 2 := by
    have hq : (harmonic 2 : ℝ) = 3 / 2 := by
      simp only [harmonic_succ, harmonic_zero]; norm_num
    rw [hq, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  obtain ⟨hcomp, hlb⟩ := markingStrategy_tight_on_fin_succ (k := 2) (by omega)
  rw [hH2] at hcomp
  refine ⟨hcomp, hlb (markingStrategy 2 (by omega)) ?_ hb,
    markingStrategy_not_isCompetitive_harmonic_two_fin_four hb⟩
  rw [hH2]
  have h75 : ((7 : ℝ≥0∞) / 5) = ENNReal.ofReal (7 / 5) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have h32 : ((3 : ℝ≥0∞) / 2) = ENNReal.ofReal (3 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  rw [h75, h32]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

private noncomputable def lruFifoMixture : RandStrategy (problem (Fin 4) 3) :=
  (Cslib.Probability.PMF.uniformOfFintype Bool).map fun coin =>
    if coin then lruStrategy 3 (by omega) else fifoStrategy 3 (by omega)

example : ¬ lruFifoMixture.HasCompetitiveRatioFrom ∅ (9 / 5) := by
  rintro ⟨_, _, b, hb, hcomp⟩
  refine fin_not_isCompetitiveFrom_empty_rand_of_lt (k := 3) (n := 4) (by omega)
    lruFifoMixture ?_ hb hcomp
  have hH3 : (harmonic 3 : ℝ) = 11 / 6 := by
    simp only [harmonic_succ, harmonic_zero]; norm_num
  have h95 : ((9 : ℝ≥0∞) / 5) = ENNReal.ofReal (9 / 5) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  rw [hH3, h95]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

-- Capacity one excludes a two-page start, even if all nonempty schedules are impossible.
example (A : DetStrategy (problem (Fin 4) 1)) :
    ¬ A.HasCompetitiveRatioFrom {0, 1} 0 := by
  intro h
  have hcard : ({0, 1} : Finset (Fin 4)).card ≤ 1 := h.1
  exact (by decide : ¬ ({0, 1} : Finset (Fin 4)).card ≤ 1) hcard

example (B : BehavioralStrategy (problem (Fin 4) 1)) :
    ¬ B.HasCompetitiveRatioFrom ∅ ⊤ := fun h => h.2.1 rfl

-- Generalized hypotheses: `S.card > k + 1`, `s₀ ⊄ S`, `M ⊄ S`, omitted `0 < k`, `k = 0`, and
-- omitted `ValidCache` on `[]`.
example (B : BehavioralStrategy (problem (Fin 4) 1)) {b : ℝ≥0∞} (hb : b ≠ ⊤) :
    ¬ B.IsCompetitive 0 b ∧
      (∃ reqs offStates,
        (problem (Fin 4) 1).ValidSchedule ({0} : Finset (Fin 4)) reqs offStates ∧
        (problem (Fin 4) 1).scheduleCost ({0} : Finset (Fin 4)) reqs offStates = 1 ∧
        ENNReal.ofReal (harmonic 1) ≤ B.expectedCost ({0} : Finset (Fin 4)) reqs) ∧
      (∃ mid : List (Fin 4), ∃ j ∈ ({0, 1} : Finset (Fin 4)) \ ({2} : Finset (Fin 4)),
        (∀ x ∈ mid, x ∈ ({2} : Finset (Fin 4))) ∧
        (((({0, 1} : Finset (Fin 4)) \ ({2} : Finset (Fin 4))).card : ℝ)⁻¹ ≤
          (B.expectedCost ∅ ([] ++ (mid ++ [j]))).toReal - (B.expectedCost ∅ []).toReal)) ∧
      cleanCount 0 (initTracker ({0} : Finset (Fin 4))) [] ≤
        (problem (Fin 4) 0).scheduleCost {0} [] [] ∧
      (markingStrategy 1 (by omega)).expectedCost ({0, 1} : Finset (Fin 4)) [] ≤
        ENNReal.ofReal (harmonic 1) * (problem (Fin 4) 1).scheduleCost {0, 1} [] [] := by
  have hS : 1 + 1 ≤ ({1, 2, 3} : Finset (Fin 4)).card := by decide
  have h0lt : (0 : ℝ≥0∞) < ENNReal.ofReal (harmonic 1) := by
    simp only [harmonic_succ, harmonic_zero, zero_add, Nat.cast_one, inv_one, Rat.cast_one,
      ENNReal.ofReal_one, zero_lt_one]
  refine ⟨not_isCompetitive_behavioral_of_lt B hS h0lt hb, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_one, one_mul] using
      exists_witness_behavioral_of_card_eq (by omega) B (s₀ := {0}) (S := {1, 2, 3})
        (by decide) hS 1
  · exact exists_subphase
      (obliviousPagingCost_behavioral B (validCache_empty 1) (S := {0, 1}) (by decide))
      (M := {2}) (by decide) []
  · exact cleanCount_le_scheduleCost_of_subset (U := ({0} : Finset (Fin 4))) (by decide)
      (Finset.Subset.refl _) (reqs := []) (fun _ h => nomatch h) (offStates := []) trivial
  · exact markingStrategy_expectedCost_le_of_subset (by omega) (U := ({0, 1} : Finset (Fin 4)))
      (by decide) (Finset.Subset.refl _) (reqs := []) (fun _ h => nomatch h)
      (offStates := []) trivial

end CslibFrontierTests.Paging
