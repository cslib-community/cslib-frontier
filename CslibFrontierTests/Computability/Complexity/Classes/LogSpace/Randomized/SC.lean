/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.Amplification
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.SC
import CslibFrontier.Computability.Complexity.Classes.LogSpace.USTCON
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.StevesClass

/-! # Steve's Class (`SC`, `SCᵏ`) and Nisan's Theorem (`BPL ⊆ SC²`)

Non-vacuity and client checks for `Cslib.Complexity.SCk`, `Cslib.Complexity.SC`, and the
`RL ⊆ BPL ⊆ SC² ⊆ SC ⊆ P ∩ PolyL` inclusion chain using both a concrete one-sided-error
randomized logspace machine on `Bool` and `USTCON`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Complexity.Classes.LogSpace.Randomized.SC

open Cslib Cslib.Complexity Turing MultiTapeMachine Turing.MultiTapeTM

/-- Zero-work-tape randomized machine accepting `[true]` with probability `1/2` and rejecting
every other input with probability `1`. -/
private def oneBitRL : MultiTapePTM 0 Bool Unit where
  initial := ()
  tr _ sym _ _ coin :=
    .step
      { inputTape := 0
        workTapes := Fin.elim0
        output := some (sym == some true && coin)
        state := none }
      Empty.elim Empty.elim

private theorem stepCoins_oneBitRL (b coin : Bool) :
    oneBitRL.stepCoins [coin] (oneBitRL.toNTM.initCfg (encBool b)) =
      ⟨none, 1, Fin.elim0, Fin.elim0, [b && coin]⟩ := by
  rw [MultiTapePTM.initCfg_toNTM, ← MultiTapePTM.tapes_runClosedConfigFromCoins]
  cases b <;> cases coin <;> exact Cfg.ext_zero_tapes rfl rfl rfl

private theorem runsInSpace_oneBitRL (b : Bool) :
    oneBitRL.toNTM.RunsInSpace (encBool b) (0 * (Nat.log2 (encBool b).length + 1)) :=
  fun cfg =>
    (MultiTapeNTM.RunPath.space_le_sum_card cfg.toRunPath (S := Fin.elim0)
      fun _ _ i => Fin.elim0 i).trans (by simp)

private theorem runsInTime_oneBitRL (b : Bool) :
    oneBitRL.toNTM.RunsInTime (encBool b) 1 := by
  refine (MultiTapePTM.runsInTime_toNTM_iff _).mpr fun final hfinal => ?_
  rw [MultiTapePTM.eval_runClosedConfigFrom_eq_map_coins] at hfinal
  obtain ⟨coins, hcoins, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hfinal
  obtain ⟨coin, rfl⟩ : ∃ coin, coins = [coin] := by
    rw [BitString.mem_support_uniformList_iff, List.length_eq_one_iff] at hcoins
    exact hcoins
  rw [MultiTapePTM.tapes_runClosedConfigFromCoins]
  exact congrArg Cfg.state (stepCoins_oneBitRL b coin)

private theorem acceptCoins_oneBitRL_true :
    oneBitRL.acceptCoins (encBool true) 1 = 1 := by
  rw [MultiTapePTM.acceptCoins, Finset.card_eq_one]
  refine ⟨fun _ => true, Finset.ext fun w => ?_⟩
  have hw : List.ofFn w = [w 0] := by simp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hw,
    stepCoins_oneBitRL, Bool.true_and]
  refine ⟨fun h => funext fun i => ?_, fun h => ?_⟩
  · rw [Fin.fin_one_eq_zero i]
    simpa using h
  · subst h
    simp

private theorem acceptCoins_oneBitRL_false :
    oneBitRL.acceptCoins (encBool false) 1 = 0 := by
  rw [MultiTapePTM.acceptCoins, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _
  have hw : List.ofFn w = [w 0] := by simp
  rw [hw, stepCoins_oneBitRL]
  simp

/-- Genuine one-sided-error `RL` witness for `{true} : Set Bool`. -/
private theorem singleton_true_mem_RL : ({true} : Set Bool) ∈ RL encBool := by
  refine ⟨0, Unit, inferInstance, oneBitRL, 0, fun b => ⟨runsInSpace_oneBitRL b, 1,
    runsInTime_oneBitRL b, ?_, ?_⟩⟩
  · intro hb
    obtain rfl : b = true := hb
    rw [acceptCoins_oneBitRL_true]
    decide
  · intro hb
    cases b
    · exact acceptCoins_oneBitRL_false
    · exact absurd rfl hb

/-- Nisan's theorem places `{true} ∈ RL` inside `SC²`, `SC`, `P`, `PolyL`, and `P ∩ PolyL`,
along with its complement. -/
example :
    ({true} : Set Bool) ∈ SCk 2 encBool ∧
    ({true} : Set Bool) ∈ SC encBool ∧
    ({true} : Set Bool)ᶜ ∈ SCk 2 encBool ∧
    ({true} : Set Bool)ᶜ ∈ SC encBool ∧
    ({true} : Set Bool) ∈ P encBool ∩ PolyL encBool := by
  have hRL : ({true} : Set Bool) ∈ RL encBool := singleton_true_mem_RL
  have hBPL : ({true} : Set Bool) ∈ BPL encBool := RL_subset_BPL hRL
  have hSC2 : ({true} : Set Bool) ∈ SCk 2 encBool := RL_subset_SC_two hRL
  have hSC : ({true} : Set Bool) ∈ SC encBool := BPL_subset_SC hBPL
  exact ⟨hSC2, hSC, compl_mem_SCk hSC2, compl_mem_SC hSC, SC_subset_P_inter_PolyL hSC⟩

/-- Infinite concrete witness via `USTCON ∈ L`: exercises `L ⊆ SC¹`, level monotonicity
`SC¹ ⊆ SC² ⊆ SC³`, `SCk ⊆ DSPACE(log²)`, `SC ⊆ P`, `SC ⊆ PolyL`, and `BPL ⊆ SC²`. -/
example :
    USTCON ∈ SCk 1 encUSTCON ∧
    USTCON ∈ SCk 2 encUSTCON ∧
    USTCON ∈ SCk 3 encUSTCON ∧
    USTCON ∈ SC encUSTCON ∧
    USTCON ∈ P encUSTCON ∧
    USTCON ∈ PolyL encUSTCON ∧
    USTCON ∈ DSPACE encUSTCON (fun n => Nat.log2 n ^ 2) ∧
    USTCONᶜ ∈ SCk 1 encUSTCON := by
  have hL : USTCON ∈ L encUSTCON := USTCON_mem_L
  have hSC1 : USTCON ∈ SCk 1 encUSTCON := L_subset_SCk_one hL
  have hSC2 : USTCON ∈ SCk 2 encUSTCON := BPL_subset_SC_two (L_subset_BPL hL)
  have hSC3 : USTCON ∈ SCk 3 encUSTCON := SCk_mono (by decide : 1 ≤ 3) hSC1
  have hSC : USTCON ∈ SC encUSTCON := SCk_subset_SC 2 hSC2
  exact ⟨hSC1, hSC2, hSC3, hSC, SCk_subset_P 2 hSC2, SC_subset_PolyL hSC,
    SCk_subset_DSPACE_log2_pow 2 hSC2, compl_mem_SCk hSC1⟩

/-- Unpacking `mem_SCk` and `mem_SC` yields explicit `TISP` witnesses for any `BPL` language. -/
example {α : Type} {enc : α ↪ List Bool} {A : Set α} (hA : A ∈ BPL enc) :
    (∃ c : ℕ, A ∈ TISP enc (fun n => (n + 1) ^ c) (fun n => (Nat.log2 n + 1) ^ 2)) ∧
    (∃ k : ℕ, A ∈ SCk k enc) ∧
    A ∈ P enc :=
  ⟨mem_SCk.mp (BPL_subset_SC_two hA), mem_SC.mp (BPL_subset_SC hA),
    SC_subset_P (BPL_subset_SC hA)⟩

end CslibFrontierTests.Computability.Complexity.Classes.LogSpace.Randomized.SC
