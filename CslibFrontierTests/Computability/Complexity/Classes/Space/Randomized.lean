/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.LogSpace
import CslibFrontier.Computability.Complexity.Classes.Space.Randomized

/-!
# Client Witnesses for Parametric Randomized Space (`RPSPACE` and `BPSPACE`)

Concrete `MultiTapePTM` and deterministic `L` / `DSPACE` witnesses showing non-vacuous membership
in `RPSPACE`, `BPSPACE`, and `NSPACE`, together with space-bound monotonicity and `RL`/`BPL`
agreement at `Nat.log2`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.Space.Randomized

open Cslib Cslib.Complexity Turing MultiTapeMachine Turing.MultiTapeTM

/-- Concrete zero-work-tape fair-coin `MultiTapePTM` witness reading its input: `{true}` lies in
`RPSPACE encBool (fun _ => 0)`, and by monotonicity and inclusions also in `RL`, `BPL`, and
`NSPACE encBool id`. -/
example :
    ({true} : Set Bool) ∈ RPSPACE encBool (fun _ => 0) ∧
      ({true} : Set Bool) ∈ RL encBool ∧
      ({true} : Set Bool) ∈ BPL encBool ∧
      ({true} : Set Bool) ∈ NSPACE encBool id := by
  let oneBitPTM : MultiTapePTM 0 Bool Unit :=
    { initial := ()
      tr _ sym _ _ coin :=
        .step
          { inputTape := 0
            workTapes := Fin.elim0
            output := some (sym == some true && coin)
            state := none }
          Empty.elim Empty.elim }
  have hstep (b coin : Bool) :
      oneBitPTM.stepCoins [coin] (oneBitPTM.toNTM.initCfg (encBool b)) =
        ⟨none, 1, Fin.elim0, Fin.elim0, [b && coin]⟩ := by
    rw [MultiTapePTM.initCfg_toNTM, ← MultiTapePTM.tapes_runClosedConfigFromCoins]
    cases b <;> cases coin <;> exact Cfg.ext_zero_tapes rfl rfl rfl
  have htime (b : Bool) : oneBitPTM.toNTM.RunsInTime (encBool b) 1 := by
    refine (MultiTapePTM.runsInTime_toNTM_iff _).mpr fun final hfinal => ?_
    rw [MultiTapePTM.eval_runClosedConfigFrom_eq_map_coins] at hfinal
    obtain ⟨coins, hcoins, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hfinal
    obtain ⟨coin, rfl⟩ : ∃ coin, coins = [coin] := by
      rw [BitString.mem_support_uniformList_iff, List.length_eq_one_iff] at hcoins
      exact hcoins
    rw [MultiTapePTM.tapes_runClosedConfigFromCoins]
    exact congrArg Cfg.state (hstep b coin)
  have haccT : oneBitPTM.acceptCoins (encBool true) 1 = 1 := by
    rw [MultiTapePTM.acceptCoins, Finset.card_eq_one]
    refine ⟨fun _ => true, Finset.ext fun w => ?_⟩
    have hw : List.ofFn w = [w 0] := by simp
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, hw, hstep true, Bool.true_and]
    refine ⟨fun h => funext fun i => by rw [Fin.fin_one_eq_zero i]; simpa using h,
      fun h => by subst h; simp⟩
  have haccF : oneBitPTM.acceptCoins (encBool false) 1 = 0 := by
    rw [MultiTapePTM.acceptCoins, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _
    have hw : List.ofFn w = [w 0] := by simp
    simp only [hw, hstep false, Bool.false_and]
    exact fun h => Bool.noConfusion (List.cons.inj h.2).1
  have hRP0 : ({true} : Set Bool) ∈ RPSPACE encBool (fun _ => 0) := by
    refine ⟨0, Unit, inferInstance, oneBitPTM, 0, fun b => ⟨?_, 1, htime b, ?_, ?_⟩⟩
    · intro cfg
      exact (MultiTapeNTM.RunPath.space_le_sum_card cfg.toRunPath (S := Fin.elim0)
        fun _ _ i => Fin.elim0 i).trans (by simp)
    · rintro rfl
      rw [haccT]
      omega
    · intro hb
      cases b with
      | true => exact (hb rfl).elim
      | false => exact haccF
  have hlog : ({true} : Set Bool) ∈ RPSPACE encBool Nat.log2 :=
    RPSPACE_mono (fun _ => Nat.zero_le _) hRP0
  refine ⟨hRP0, ?_, ?_, RPSPACE_subset_NSPACE (RPSPACE_mono (fun _ => Nat.zero_le _) hRP0)⟩
  · rwa [← RPSPACE_log2_eq_RL]
  · rw [← BPSPACE_log2_eq_BPL]
    exact RPSPACE_subset_BPSPACE hlog

/-- Concrete deterministic logspace (`DSPACE encBool Nat.log2`) witness for `{true}` embedded into
`RPSPACE`, `BPSPACE`, and affine-monotone `BPSPACE encBool id`. -/
example :
    ({true} : Set Bool) ∈ RPSPACE encBool Nat.log2 ∧
      ({true} : Set Bool) ∈ BPSPACE encBool id := by
  have hL : ({true} : Set Bool) ∈ L encBool :=
    ⟨id, ComputableInLogSpace.id, fun b => by simp⟩
  have hD : ({true} : Set Bool) ∈ DSPACE encBool Nat.log2 :=
    mem_L_iff_mem_DSPACE.mp hL
  have hRP : ({true} : Set Bool) ∈ RPSPACE encBool Nat.log2 := DSPACE_subset_RPSPACE hD
  exact ⟨hRP, BPSPACE_mono Nat.log2_le_self (RPSPACE_subset_BPSPACE hRP)⟩

end CslibFrontierTests.Computability.Complexity.Classes.Space.Randomized
