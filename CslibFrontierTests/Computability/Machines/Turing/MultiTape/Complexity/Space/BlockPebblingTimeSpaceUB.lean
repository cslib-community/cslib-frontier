/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import
  CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.BlockPebblingTimeSpaceUB
import CslibFrontier.Computability.Complexity.Classes.Space.HopcroftPaulValiant
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.DriverBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.WordTransducers
import CslibFrontier.Foundations.Data.Nat.Log2

/-!
# Tests and concrete non-vacuity witnesses for `BlockPebblingTimeSpaceUB`

Verifies:
1. Concrete evaluation of `blockPebblingGuessSpace` and `blockPebblingSpace` at `hpvParameters`,
   including a checked finite threshold (`H = 256`, `N = 8`) where `blockPebblingSpace` strictly
   beats the linear horizon `H`.
2. Concrete **multi-bit and sublinear transducer** witnesses:
   * `List.reverse : List Bool → List Bool` (output length `n` exceeding sublinear workspace)
     instantiating `exists_space_of_evaluator` (with Williams's `BalancedParameters.parameters` and
     `InitializedEvaluator.scheduleEvaluator` at `O(√(n log₂ n))`), `exists_space_blockPebbling`,
     `ComputableInTimeAndSpace.exists_space_div_log`,
     `ComputableInTimeAndSpaceOfLength.exists_space_div_log`, and
     `ComputableInBigO.exists_space_div_log` (including `ULift.{1}`).
   * Binary addition `fun p : ℕ × ℕ => p.1 + p.2` (`computableInDegree_add`), compressing a
     quadratic-time, quadratic-workspace multi-bit transducer to `O(|p|² / log₂ |p|)` workspace.
   * Constant-time (`t = 1`) transducer `fun w : List Bool => w.headD false`, exercising
     `ComputableInTimeAndSpace.exists_space_div_log` in the sublinear regime where `|w| ≤ t w`
     fails for `|w| ≥ 2`.
3. Concrete short-output `ComputableInSpace` witnesses (`List.getLast?` and quadratic-time
   `ComputableInDegree.eqWords`) instantiating
   `ComputableInTimeAndSpace.computableInSpace_div_log_of_length_le`.
-/

namespace Turing.MultiTapeTM.BlockPebblingTimeSpaceUBTests

open Cslib.Complexity Turing.MultiTapePTM.BlockComputation

/-! ### 1. Concrete `b`-block pebbling space envelope witnesses -/

example : blockPebblingGuessSpace hpvParameters 0 0 = 7 := by
  simp [blockPebblingGuessSpace, hpvParameters_blockWidth, hpvParameters_horizon,
    hpvBlockWidth_eq, hpvHorizon_eq]

/-- At `N = 8`, `H = 256`, the actual `b`-block pebbling space envelope is strictly smaller than
the linear horizon `256`. -/
example : blockPebblingSpace hpvParameters 8 256 < 256 := by
  have hlog8 : Nat.log2 8 = 3 := by decide
  have hlog256 : Nat.log2 256 = 8 := by decide
  have hsup : (Finset.range 257).sup (blockPebblingGuessSpace hpvParameters 8) ≤ 229 := by
    refine Finset.sup_le fun g hg => ?_
    have hg_le : g ≤ 256 := by have := Finset.mem_range.mp hg; omega
    simp only [blockPebblingGuessSpace, hpvParameters_blockWidth, hpvParameters_horizon,
      hpvBlockWidth_eq, hpvHorizon_eq, hlog8]
    rcases eq_or_lt_of_le hg_le with rfl | hlt
    · have hs : (256 : ℕ).size = 9 := by decide
      rw [hs]
      decide
    · have hs_le : g.size ≤ 8 := Nat.size_le.mpr (by omega : g < 2 ^ 8)
      set s := g.size
      set b := 2 ^ (2 * s / 3)
      have hb_pos : 0 < b := Nat.pow_pos (by decide)
      have hg_lt_pow : g < 2 ^ s := Nat.lt_size_self g
      have hhor_le : g ⌈/⌉ b ≤ 2 ^ (s - 2 * s / 3) := by
        rw [Nat.ceilDiv_eq_add_pred_div]
        have hpow : 2 ^ s = b * 2 ^ (s - 2 * s / 3) := by
          dsimp only [b]
          rw [← pow_add, show 2 * s / 3 + (s - 2 * s / 3) = s by omega]
        have hnum : g + b - 1 < b * (2 ^ (s - 2 * s / 3) + 1) := by
          rw [Nat.mul_add, Nat.mul_one, ← hpow]; omega
        exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hnum)
      have hq_le : g ⌈/⌉ b ≤ 8 := by
        refine hhor_le.trans ?_
        have : s - 2 * s / 3 ≤ 3 := by omega
        exact (Nat.pow_le_pow_right (by decide) this).trans (by decide)
      have hb_le : b ≤ 32 := by
        dsimp only [b]
        have : 2 * s / 3 ≤ 5 := by omega
        exact (Nat.pow_le_pow_right (by decide) this).trans (by decide)
      set q := g ⌈/⌉ b
      have hdiv_le : (q + 1) / (Nat.log2 (q + 1) + 1) ≤ 2 := by
        have hq9 : q + 1 ≤ 9 := by omega
        interval_cases q + 1 <;> decide
      have hlogq_le : Nat.log2 (q + 1) ≤ 3 :=
        (Nat.log2_mono_le (by omega : q + 1 ≤ 9)).trans (by decide)
      nlinarith
  unfold blockPebblingSpace
  linarith only [hsup, hlog256]

example : blockPebblingSpace hpvParameters 8 256 ≤ 512 * (256 / (Nat.log2 256 + 1)) + 512 :=
  blockPebblingSpace_dyadic_le
    (fun g => (hpvParameters_blockWidth g).trans (hpvBlockWidth_eq g))
    (fun g => by rw [hpvParameters_horizon, hpvHorizon_eq, hpvParameters_blockWidth])
    (by decide : 8 ≤ 256)

/-! ### 2. Multi-bit and sublinear transducer witnesses -/

example : ([true, true, false] : List Bool).reverse = [false, true, true] := rfl
example : ([false, true, false, true] : List Bool).reverse.length = 4 := rfl

/-- Evaluator-generic witness: instantiating `exists_space_of_evaluator` with Williams's
`BalancedParameters.parameters` and `InitializedEvaluator.scheduleEvaluator` simulates multi-bit
`List.reverse` in `O(√(n log₂ n))` workspace. -/
example :
    ∃ c : ℕ, ∃ t' : List Bool → ℕ,
      ComputableInTimeAndSpace List.reverse encBits encBits t'
        fun w => c * (Nat.sqrt ((32 * max w.length (2 * w.length + 2) + 32) *
          (Nat.log2 (32 * max w.length (2 * w.length + 2) + 32) + 1)) + 1) := by
  refine ComputableInTimeAndSpace.reverse_bits.exists_space_of_evaluator
    BalancedParameters.parameters ⟨1, fun w => ?_⟩ fun k' Q' _ M' e' => ?_
  · simp only [encBits_apply, one_mul]
    set H := 32 * max w.length (2 * w.length + 2) + 32
    have hpos : 0 < H := by dsimp only [H]; omega
    have hle : Nat.log2 H + 1 ≤ H := by
      rw [natLog2_add_one_eq_size hpos]
      exact Nat.size_le_self H
    have hrt : Nat.log2 H + 1 ≤ Nat.sqrt (H * (Nat.log2 H + 1)) :=
      Nat.le_sqrt.mpr (Nat.mul_le_mul_right _ hle)
    omega
  · obtain ⟨C, hC⟩ := Driver.space_sq_le k' (Fintype.card Q') Q'
    refine ⟨InitializedEvaluator.scheduleEvaluator M' e',
      InitializedEvaluator.scheduleAllowance k' (Fintype.card Q') Q', C + 1,
      InitializedEvaluator.scheduleEvaluator_correct M' e',
      fun w N_virt T_probe _ hmax => ?_⟩
    set H := 32 * max w.length (2 * w.length + 2) + 32
    set G := max (N_virt + 1) T_probe
    have hG_pos : 0 < G := lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)
    have hH_pos : 0 < H := by dsimp only [H]; omega
    have hGH : G ≤ H := by simpa only [encBits_apply] using hmax
    have hG_sz : G.size ≤ Nat.log2 H + 1 := by
      rw [← natLog2_add_one_eq_size hG_pos]
      exact Nat.succ_le_succ (Nat.log2_mono_le hGH)
    set y := H * (Nat.log2 H + 1)
    have hprod : G * G.size ≤ y := Nat.mul_le_mul hGH hG_sz
    have hsp_sq : (Driver.space k' (InitializedEvaluator.scheduleAllowance k' (Fintype.card Q') Q')
        BalancedParameters.parameters N_virt T_probe) ^ 2 ≤ ((C + 1) * (Nat.sqrt y + 1)) ^ 2 := by
      have hrt_sq : y < (Nat.sqrt y + 1) ^ 2 := by
        simpa only [pow_two] using Nat.lt_succ_sqrt y
      calc
        _ ≤ C * (G * G.size) := hC N_virt T_probe
        _ ≤ C * y := Nat.mul_le_mul_left C hprod
        _ ≤ (C + 1) ^ 2 * (Nat.sqrt y + 1) ^ 2 :=
          Nat.mul_le_mul (by nlinarith) (by omega)
        _ = ((C + 1) * (Nat.sqrt y + 1)) ^ 2 := by ring
    exact (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hsp_sq

example :
    ∃ c : ℕ, ∃ t' : List Bool → ℕ,
      ComputableInTimeAndSpace List.reverse encBits encBits t'
        fun w => c * blockPebblingSpace hpvParameters w.length
          (32 * max w.length (2 * w.length + 2) + 32) :=
  ComputableInTimeAndSpace.exists_space_blockPebbling hpvParameters
    ComputableInTimeAndSpace.reverse_bits

example :
    ∃ c : ℕ, ∃ t' : List Bool → ℕ,
      ComputableInTimeAndSpace List.reverse encBits encBits t'
        fun w => c * (max w.length (2 * w.length + 2) /
          (Nat.log2 (max w.length (2 * w.length + 2)) + 1) + 1) :=
  ComputableInTimeAndSpace.exists_space_div_log ComputableInTimeAndSpace.reverse_bits

example :
    ∃ c : ℕ, ∃ t' : ℕ → ℕ,
      ComputableInTimeAndSpaceOfLength List.reverse encBits encBits t'
        fun n => c * (max n (2 * n + 2) / (Nat.log2 (max n (2 * n + 2)) + 1) + 1) :=
  ComputableInTimeAndSpaceOfLength.exists_space_div_log (s := fun _ => 0)
    (ComputableInTimeAndSpace.reverse_bits.mono
      (fun w => by simp [encBits_apply]) (fun _ => le_rfl))

example :
    ∃ T' : List Bool → ℕ,
      ComputableInBigO List.reverse encBits encBits T'
        fun w => max w.length w.length / (Nat.log2 (max w.length w.length) + 1) :=
  ComputableInBigO.exists_space_div_log (S := fun _ => 0)
    (ComputableInBigO.of_bounds ComputableInTimeAndSpace.reverse_bits
      ⟨2, fun _ => by dsimp only; omega⟩
      ⟨1, fun _ => Nat.zero_le _⟩)

/-- Binary addition (`computableInDegree_add`): compresses a quadratic-time, quadratic-workspace
multi-bit transducer (`((|p| + 1) ^ 2)`) to `O(|p|² / log₂ |p|)` workspace. -/
example :
    ∃ T' : ℕ × ℕ → ℕ,
      ComputableInBigO (fun p : ℕ × ℕ => p.1 + p.2) (encProd encNat encNat) encNat T'
        fun p =>
          let n := (encProd encNat encNat p).length
          max n ((n + 1) ^ 2) / (Nat.log2 (max n ((n + 1) ^ 2)) + 1) := by
  obtain ⟨⟨t, s, ⟨ct, ht⟩, ⟨cs, hs⟩, hf⟩, _⟩ := computableInDegree_add
  exact (ComputableInBigO.of_bounds hf
    ⟨ct, fun p => (ht p).trans (Nat.mul_le_mul_left ct (Nat.le_succ _))⟩
    ⟨cs, fun p => (hs p).trans (Nat.mul_le_mul_left cs (Nat.le_succ _))⟩).exists_space_div_log

/-- Universe-polymorphic (`ULift.{1}`) multi-bit transducer witness. -/
example :
    let liftedBits : ULift.{1} (List Bool) ↪ List Bool := ⟨ULift.down, ULift.down_injective⟩
    ∃ c : ℕ, ∃ t' : ULift.{1} (List Bool) → ℕ,
      ComputableInTimeAndSpace (fun x : ULift.{1} (List Bool) => ULift.up.{1} x.down.reverse)
        liftedBits liftedBits t'
        fun x => c * (max x.down.length (2 * x.down.length + 2) /
          (Nat.log2 (max x.down.length (2 * x.down.length + 2)) + 1) + 1) := by
  obtain ⟨k, Q, hfin, tm, htm⟩ := ComputableInTimeAndSpace.reverse_bits
  exact ComputableInTimeAndSpace.exists_space_div_log
    ⟨k, Q, hfin, tm, fun x => htm x.down⟩

/-- Sublinear (`t = 1`) transducer witness where `|encIn w| ≤ t w` fails for all `|w| ≥ 2`. -/
example :
    ∃ c : ℕ, ∃ t' : List Bool → ℕ,
      ComputableInTimeAndSpace (fun w : List Bool => w.headD false) encBits encBool t'
        fun w => c * (max w.length 1 / (Nat.log2 (max w.length 1) + 1) + 1) := by
  have hhead : ComputableInTimeAndSpace (fun w : List Bool => w.headD false) encBits encBool
      (fun _ => 1) (fun _ => 0) := by
    let tm : MultiTapeTM 0 Bool Unit :=
      ofTr () fun _ inp _ =>
        { state := none
          output := some (inp.getD false)
          inputTape := 0
          workTapes := Fin.elim0 }
    refine ⟨0, Unit, inferInstance, tm, fun w => ?_⟩
    have hstep : tm.runFrom (tm.initCfg w) 1 =
        { state := none
          inputPos := ⟨1, by omega⟩
          workTapes := Fin.elim0
          workTapePos := Fin.elim0
          output := [w.headD false] } := by
      rw [MultiTapeTM.runFrom_one, MultiTapeNTM.initCfg, Cfg.init,
        MultiTapeTM.step_of_state rfl]
      simp only [tm, tr_ofTr]
      exact Cfg.ext_zero_tapes rfl (Fin.ext (by simp))
        (by cases w with | nil => rfl | cons _ _ => simp [Cfg.inputSymbol])
    have hhalt : (tm.runFrom (tm.initCfg w) 1).Halted := by rw [hstep]
    have hhalt' : (tm.runFrom (tm.initCfg (encBits w)) 1).Halted := by
      simpa only [encBits_apply] using hhalt
    exact ⟨⟨1, hhalt', by simp only [encBits_apply, encBool_apply, hstep]⟩,
      runsInTime_of_halted hhalt',
      runsInSpace_of_halted hhalt' (by simp [MultiTapeNTM.RunPath.space])⟩
  exact hhead.exists_space_div_log

/-! ### 3. Short-output `ComputableInSpace` witnesses (`List.getLast?` and `eqWords`) -/

example :
    ComputableInSpace (List.getLast? (α := Bool)) encBits (encOption encBool)
      fun w => max w.length (4 * w.length + 8) /
        (Nat.log2 (max w.length (4 * w.length + 8)) + 1) := by
  refine ComputableInTimeAndSpace.computableInSpace_div_log_of_length_le
    ComputableInTimeAndSpace.getLast?_bits ⟨2, fun w => ?_⟩
  have hlen : (encOption encBool w.getLast?).length ≤ 2 := by
    rcases w.getLast? with _ | (_ | _) <;> decide
  exact hlen.trans (Nat.le_mul_of_pos_right 2 (Nat.succ_pos _))

/-- Quadratic-time `ComputableInDegree.eqWords` compressed to `O(n² / log₂ n)` charged space. -/
example :
    ∃ c : ℕ,
      ComputableInSpace (fun p : List Bool × List Bool => decide (p.1 = p.2))
        (encProd encBits encBits) encBool
        fun p =>
          let n := (encProd encBits encBits p).length
          let t := c * (n + 1) ^ 2
          max n t / (Nat.log2 (max n t) + 1) := by
  obtain ⟨⟨t, s, ⟨ct, ht⟩, _, hf⟩, _⟩ := ComputableInDegree.eqWords
  refine ⟨ct, ComputableInTimeAndSpace.computableInSpace_div_log_of_length_le
    (hf.mono ht (fun _ => le_rfl)) ⟨1, fun p => ?_⟩⟩
  have hlen : (encBool (decide (p.1 = p.2))).length = 1 := by
    cases decide (p.1 = p.2) <;> rfl
  dsimp only
  rw [hlen]
  exact Nat.le_mul_of_pos_right 1 (Nat.succ_pos _)

end Turing.MultiTapeTM.BlockPebblingTimeSpaceUBTests
