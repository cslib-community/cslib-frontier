/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Pebbling.BitReversalTradeoff
import Mathlib.Tactic.NormNum

/-!
# Tests for Lengauer–Tarjan time–space tradeoff on `BitRev_k`

Exercises every headline theorem on concrete instances (`k = 0, 1, 2, 3, 4, 5, 8`), including:
* explicit single-edge walk and exact price `2` at `k = 0` (`¬ BlackPebblable _ 1 _`);
* explicit `S = 3` (`T = 5`) and linear (`T = 4`) walks plus exact price `3`
  (`¬ BlackPebblable _ 2 _`) at `k = 1`;
* concrete `bitRev` values via `decide` and dyadic-block stride progressions at `k = 2, 3, 4, 5`;
* matching `S = 3` quadratic (`n * (n + 3) / 2`) vs `S = n + 1` linear (`2 * n`) endpoints and the
  nonlinear `BitRev_8` lower bound (`1024 ≤ placeCount ms`, attained at `33152` for `S = 3`).
-/

set_option linter.privateModule false

open Cslib.Pebbling

namespace Cslib.Pebbling.Tests.BitReversalTradeoff

/-! ## `BitRev_0` (`k = 0`, `n = 1`): single-edge witness, price `2` -/

example : (blackPebbleGame (bitRevDAG 0) 2).MTr
    ∅ [.place (false, 0), .place (true, 0)] {(true, 0), (false, 0)} ∧
    placeCount ([.place (false, 0), .place (true, 0)] : List (Move (Bool × Fin (2 ^ 0)))) = 2 ∧
    (2 ^ 0) ^ 2 ≤ 16 * (2 + 1) * placeCount
      ([.place (false, 0), .place (true, 0)] : List (Move (Bool × Fin (2 ^ 0)))) := by
  have h1 : (blackPebbleGame (bitRevDAG 0) 2).Tr ∅ (.place (false, 0)) {(false, 0)} := by
    have hins : insert ((false, 0) : Bool × Fin (2 ^ 0)) (∅ : Finset (Bool × Fin (2 ^ 0))) =
        {(false, 0)} := by decide
    refine ⟨hins ▸ .place fun u hu => ?_, by decide⟩
    rcases u with ⟨b, z⟩
    cases b
    · rw [bitRevDAG_adj_ff] at hu
      exact absurd hu (by omega)
    · exact False.elim (bitRevDAG_not_adj_tf hu)
  have h2 : (blackPebbleGame (bitRevDAG 0) 2).Tr {(false, 0)} (.place (true, 0))
      {(true, 0), (false, 0)} := by
    refine ⟨.place fun u hu => ?_, by decide⟩
    rcases u with ⟨b, z⟩
    cases b
    · rw [bitRevDAG_adj_ft] at hu
      simp only [Finset.mem_singleton]
      exact Prod.ext rfl (hu.trans (Fin.eq_zero _))
    · rw [bitRevDAG_adj_tt] at hu
      exact absurd hu (by omega)
  have hwalk : (blackPebbleGame (bitRevDAG 0) 2).MTr
      ∅ [.place (false, 0), .place (true, 0)] {(true, 0), (false, 0)} :=
    .stepL h1 (.stepL h2 .refl)
  exact ⟨hwalk, by decide, bitRevDAG_time_space_tradeoff hwalk (by decide)⟩

example : ¬ BlackPebblable (bitRevDAG 0) 1 (bitRevSink 0) ∧
    blackPebblingPrice (bitRevDAG 0) (bitRevSink 0) = 2 := by
  refine ⟨fun h => ?_, blackPebblingPrice_bitRevDAG_zero⟩
  have hle := blackPebblingPrice_le h
  rw [blackPebblingPrice_bitRevDAG_zero] at hle
  exact absurd hle (by decide)

/-! ## `BitRev_1` (`k = 1`, `n = 2`): explicit `S = 3` (`T = 5`) and linear `T = 4` walks -/

private theorem bitRev1_step_place_in {S : ℕ} {C : Finset (Bool × Fin (2 ^ 1))}
    (x : Fin (2 ^ 1)) (hpred : x.val = 0 ∨ (false, ⟨x.val - 1, by omega⟩) ∈ C)
    (hcard : (insert (false, x) C).card ≤ S) :
    (blackPebbleGame (bitRevDAG 1) S).Tr C (.place (false, x)) (insert (false, x) C) := by
  refine ⟨.place fun u hu => ?_, hcard⟩
  rcases u with ⟨b, z⟩
  cases b
  · rw [bitRevDAG_adj_ff] at hu
    rcases hpred with hx0 | hmem
    · omega
    · have hzx : z = ⟨x.val - 1, by omega⟩ := Fin.ext <| by
        change z.val = x.val - 1
        omega
      rwa [hzx]
  · exact False.elim (bitRevDAG_not_adj_tf hu)

private theorem bitRev1_step_place_out {S : ℕ} {C : Finset (Bool × Fin (2 ^ 1))}
    (y : Fin (2 ^ 1)) (hin : (false, y) ∈ C)
    (hprev : y.val = 0 ∨ (true, ⟨y.val - 1, by omega⟩) ∈ C)
    (hcard : (insert (true, y) C).card ≤ S) :
    (blackPebbleGame (bitRevDAG 1) S).Tr C (.place (true, y)) (insert (true, y) C) := by
  refine ⟨.place fun u hu => ?_, hcard⟩
  rcases u with ⟨b, z⟩
  cases b
  · rw [bitRevDAG_adj_ft] at hu
    have hyy : bitRev 1 y = y := (by decide : ∀ y : Fin (2 ^ 1), bitRev 1 y = y) y
    rwa [hu, hyy]
  · rw [bitRevDAG_adj_tt] at hu
    rcases hprev with hy0 | hmem
    · omega
    · have hzy : z = ⟨y.val - 1, by omega⟩ := Fin.ext <| by
        change z.val = y.val - 1
        omega
      rwa [hzy]

private theorem bitRev1_step_remove {S : ℕ} {C D : Finset (Bool × Fin (2 ^ 1))}
    (v : Bool × Fin (2 ^ 1)) (heq : C.erase v = D) (hcard : D.card ≤ S) :
    (blackPebbleGame (bitRevDAG 1) S).Tr C (.remove v) D :=
  ⟨heq ▸ .remove, hcard⟩

private def bitRev1ThreeMoves : List (Move (Bool × Fin (2 ^ 1))) :=
  [.place (false, 0), .place (true, 0), .remove (false, 0),
   .place (false, 0), .place (false, 1), .remove (false, 0),
   .place (true, 1), .remove (false, 1), .remove (true, 0)]

example : (blackPebbleGame (bitRevDAG 1) 3).MTr ∅ bitRev1ThreeMoves {bitRevSink 1} ∧
    placeCount bitRev1ThreeMoves = 5 ∧
    (2 ^ 1) ^ 2 ≤ 16 * (3 + 1) * placeCount bitRev1ThreeMoves := by
  have s1 : (blackPebbleGame (bitRevDAG 1) 3).Tr ∅ (.place (false, 0)) {(false, 0)} :=
    (by decide :
        insert ((false, 0) : Bool × Fin (2 ^ 1)) (∅ : Finset (Bool × Fin (2 ^ 1))) =
          {(false, 0)}) ▸
      bitRev1_step_place_in 0 (Or.inl rfl) (by decide)
  have s2 := bitRev1_step_place_out (S := 3) (C := {(false, 0)}) 0 (by decide) (Or.inl rfl)
    (by decide)
  have s3 := bitRev1_step_remove (S := 3) (C := {(true, 0), (false, 0)}) (D := {(true, 0)})
    (false, 0) (by decide) (by decide)
  have s4 := bitRev1_step_place_in (S := 3) (C := {(true, 0)}) 0 (Or.inl rfl) (by decide)
  have s5 := bitRev1_step_place_in (S := 3) (C := {(false, 0), (true, 0)}) 1 (Or.inr (by decide))
    (by decide)
  have s6 := bitRev1_step_remove (S := 3) (C := {(false, 1), (false, 0), (true, 0)})
    (D := {(false, 1), (true, 0)}) (false, 0) (by decide) (by decide)
  have s7 := bitRev1_step_place_out (S := 3) (C := {(false, 1), (true, 0)}) 1 (by decide)
    (Or.inr (by decide)) (by decide)
  have s8 := bitRev1_step_remove (S := 3) (C := {(true, 1), (false, 1), (true, 0)})
    (D := {(true, 1), (true, 0)}) (false, 1) (by decide) (by decide)
  have s9 := bitRev1_step_remove (S := 3) (C := {(true, 1), (true, 0)}) (D := {bitRevSink 1})
    (true, 0) (by decide) (by decide)
  have hwalk : (blackPebbleGame (bitRevDAG 1) 3).MTr ∅ bitRev1ThreeMoves {bitRevSink 1} :=
    .stepL s1 (.stepL s2 (.stepL s3 (.stepL s4 (.stepL s5
      (.stepL s6 (.stepL s7 (.stepL s8 (.stepL s9 .refl))))))))
  exact ⟨hwalk, by decide, bitRevDAG_time_space_tradeoff hwalk (Finset.mem_singleton_self _)⟩

private def bitRev1LinearMoves : List (Move (Bool × Fin (2 ^ 1))) :=
  [.place (false, 0), .place (false, 1), .place (true, 0), .remove (false, 0),
   .place (true, 1), .remove (false, 1), .remove (true, 0)]

example : (blackPebbleGame (bitRevDAG 1) 3).MTr ∅ bitRev1LinearMoves {bitRevSink 1} ∧
    placeCount bitRev1LinearMoves = 4 := by
  have s1 : (blackPebbleGame (bitRevDAG 1) 3).Tr ∅ (.place (false, 0)) {(false, 0)} :=
    (by decide :
        insert ((false, 0) : Bool × Fin (2 ^ 1)) (∅ : Finset (Bool × Fin (2 ^ 1))) =
          {(false, 0)}) ▸
      bitRev1_step_place_in 0 (Or.inl rfl) (by decide)
  have s2 := bitRev1_step_place_in (S := 3) (C := {(false, 0)}) 1 (Or.inr (by decide)) (by decide)
  have s3 := bitRev1_step_place_out (S := 3) (C := {(false, 1), (false, 0)}) 0 (by decide)
    (Or.inl rfl) (by decide)
  have s4 := bitRev1_step_remove (S := 3) (C := {(true, 0), (false, 1), (false, 0)})
    (D := {(true, 0), (false, 1)}) (false, 0) (by decide) (by decide)
  have s5 := bitRev1_step_place_out (S := 3) (C := {(true, 0), (false, 1)}) 1 (by decide)
    (Or.inr (by decide)) (by decide)
  have s6 := bitRev1_step_remove (S := 3) (C := {(true, 1), (true, 0), (false, 1)})
    (D := {(true, 1), (true, 0)}) (false, 1) (by decide) (by decide)
  have s7 := bitRev1_step_remove (S := 3) (C := {(true, 1), (true, 0)}) (D := {bitRevSink 1})
    (true, 0) (by decide) (by decide)
  exact ⟨.stepL s1 (.stepL s2 (.stepL s3 (.stepL s4 (.stepL s5 (.stepL s6 (.stepL s7 .refl)))))),
    by decide⟩

example : ¬ BlackPebblable (bitRevDAG 1) 2 (bitRevSink 1) ∧
    blackPebblingPrice (bitRevDAG 1) (bitRevSink 1) = 3 := by
  refine ⟨fun h => ?_, blackPebblingPrice_bitRevDAG (by omega)⟩
  have h3 := three_le_of_blackPebblable_bitRevDAG (by omega) h
  omega

/-! ## `BitRev_2`..`BitRev_5`: `bitRev`, dyadic blocks, fan-in ≤ 2, and exact endpoints -/

example :
    (bitRev 2 ⟨0, by decide⟩).val = 0 ∧ (bitRev 2 ⟨1, by decide⟩).val = 2 ∧
    (bitRev 2 ⟨2, by decide⟩).val = 1 ∧ (bitRev 2 ⟨3, by decide⟩).val = 3 ∧
    (bitRev 3 ⟨1, by decide⟩).val = 4 ∧ (bitRev 3 ⟨3, by decide⟩).val = 6 ∧
    (bitRev 3 ⟨5, by decide⟩).val = 5 ∧ (bitRev 4 ⟨1, by decide⟩).val = 8 ∧
    (bitRev 4 ⟨3, by decide⟩).val = 12 ∧ (bitRev 4 ⟨6, by decide⟩).val = 6 ∧
    (bitRev 5 ⟨1, by decide⟩).val = 16 ∧ (bitRev 5 ⟨5, by decide⟩).val = 20 ∧
    (bitRev 5 ⟨13, by decide⟩).val = 22 := by
  decide

example (x : Fin (2 ^ 2)) :
    (2 ≤ (bitRev 2 x).val ∧ (bitRev 2 x).val < 4) ↔ (x.val = 1 ∨ x.val = 3) := by
  have hiff : (2 ≤ (bitRev 2 x).val ∧ (bitRev 2 x).val < 4) ↔ _ :=
    bitRev_mem_dyadicBlock_iff (k := 2) (a := 1) (by omega) (q := 1) (by omega) x
  rw [hiff]
  revert x
  decide

example (x : Fin (2 ^ 3)) :
    (2 ≤ (bitRev 3 x).val ∧ (bitRev 3 x).val < 4) ↔ (x.val = 2 ∨ x.val = 6) := by
  have hiff : (2 ≤ (bitRev 3 x).val ∧ (bitRev 3 x).val < 4) ↔ _ :=
    bitRev_mem_dyadicBlock_iff (k := 3) (a := 1) (by omega) (q := 1) (by omega) x
  rw [hiff]
  revert x
  decide

example :
    (blackPebblingPrice (bitRevDAG 2) (bitRevSink 2) = 3 ∧
      (∃ ms, (blackPebbleGame (bitRevDAG 2) 3).MTr ∅ ms {bitRevSink 2} ∧ placeCount ms = 14) ∧
      (∃ ms, (blackPebbleGame (bitRevDAG 2) 5).MTr ∅ ms {bitRevSink 2} ∧ placeCount ms = 8)) ∧
    (blackPebblingPrice (bitRevDAG 3) (bitRevSink 3) = 3 ∧
      (∃ ms, (blackPebbleGame (bitRevDAG 3) 3).MTr ∅ ms {bitRevSink 3} ∧ placeCount ms = 44) ∧
      (∃ ms, (blackPebbleGame (bitRevDAG 3) 9).MTr ∅ ms {bitRevSink 3} ∧ placeCount ms = 16)) ∧
    (blackPebblingPrice (bitRevDAG 4) (bitRevSink 4) = 3 ∧
      (∃ ms, (blackPebbleGame (bitRevDAG 4) 3).MTr ∅ ms {bitRevSink 4} ∧ placeCount ms = 152) ∧
      (∃ ms, (blackPebbleGame (bitRevDAG 4) 17).MTr ∅ ms {bitRevSink 4} ∧ placeCount ms = 32)) ∧
    (blackPebblingPrice (bitRevDAG 5) (bitRevSink 5) = 3 ∧
      (∃ ms, (blackPebbleGame (bitRevDAG 5) 3).MTr ∅ ms {bitRevSink 5} ∧ placeCount ms = 560) ∧
      (∃ ms, (blackPebbleGame (bitRevDAG 5) 33).MTr ∅ ms {bitRevSink 5} ∧ placeCount ms = 64)) := by
  refine ⟨⟨blackPebblingPrice_bitRevDAG (by omega), ?_, ?_⟩,
    ⟨blackPebblingPrice_bitRevDAG (by omega), ?_, ?_⟩,
    ⟨blackPebblingPrice_bitRevDAG (by omega), ?_, ?_⟩,
    ⟨blackPebblingPrice_bitRevDAG (by omega), ?_, ?_⟩⟩
  · simpa using exists_mTr_bitRevDAG_three 2
  · simpa using exists_mTr_bitRevDAG_linear 2
  · simpa using exists_mTr_bitRevDAG_three 3
  · simpa using exists_mTr_bitRevDAG_linear 3
  · simpa using exists_mTr_bitRevDAG_three 4
  · simpa using exists_mTr_bitRevDAG_linear 4
  · simpa using exists_mTr_bitRevDAG_three 5
  · simpa using exists_mTr_bitRevDAG_linear 5

/-! ## `BitRev_8` (`k = 8`, `n = 256`): nonlinear lower bound vs `S = 3` upper bound -/

example : ∃ ms, (blackPebbleGame (bitRevDAG 8) 3).MTr ∅ ms {bitRevSink 8} ∧
    1024 ≤ placeCount ms ∧ placeCount ms = 33152 := by
  obtain ⟨ms, hwalk, hplaces⟩ := exists_mTr_bitRevDAG_three 8
  have hlb := bitRevDAG_time_space_tradeoff hwalk (Finset.mem_singleton_self _)
  norm_num at hlb hplaces
  exact ⟨ms, hwalk, by omega, hplaces⟩

end Cslib.Pebbling.Tests.BitReversalTradeoff
