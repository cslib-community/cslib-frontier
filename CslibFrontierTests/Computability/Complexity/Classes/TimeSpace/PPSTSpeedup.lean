/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.TimeSpace.PPSTSpeedup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators

/-!
# Tests for `CslibFrontier.Computability.Complexity.Classes.TimeSpace.PPSTSpeedup`

Concrete instantiations of the PPST (1983) `Σ₄TIME` speedup
(`Cslib.Complexity.PPST.DTIME_subset_SigmaFourTIME_div_logStar` and
`Cslib.Complexity.PPST.DTIME_mul_logStar_subset_SigmaFourTIME_id`), including boundary cases
(sublinear/zero time budget, non-vacuous input-reading language membership with positive and
negative inputs, and composition with `SigmaKTIME_id_subset_ATIME` and complement duality).
-/

namespace CslibFrontierTests.PPSTSpeedup

open Cslib.Complexity Cslib.Complexity.PPST Turing.MultiTapeTM

/-- Boundary case `t(n) = 0`: the explicit `n +` term absorbs linear input reading, giving
`DTIME(0) ⊆ Σ₄TIME(n)`. -/
example : DTIME encBits (fun _ => 0) ⊆ SigmaKTIME 4 encBits id := by
  refine (DTIME_subset_SigmaFourTIME_div_logStar (t := fun _ => 0)).trans ?_
  refine SigmaKTIME_mono_of_le_mul_add (C := 1) fun n => ?_
  simp only [Nat.zero_div, add_zero, id_eq, one_mul]
  exact Nat.le_succ n

/-- Concrete polynomial time bound `t(n) = n²` gets the `log*` speedup into `Σ₄TIME`. -/
example :
    DTIME encBits (fun n => n ^ 2) ⊆
      SigmaKTIME 4 encBits (fun n => n + n ^ 2 / (Nat.logStar (n ^ 2) + 1)) :=
  DTIME_subset_SigmaFourTIME_div_logStar

/-- Chaining PPST's linear-`log*` speedup with `SigmaKTIME_id_subset_ATIME` yields
`DTIME(n · (log* n + 1)) ⊆ ATIME(n)`. -/
example : DTIME encBits (fun n => n * (Nat.logStar n + 1)) ⊆ ATIME encBits id :=
  DTIME_mul_logStar_subset_SigmaFourTIME_id.trans SigmaKTIME_id_subset_ATIME

/-- Non-vacuous input-reading language membership: `L = {[true]} ∈ DTIME(n · (log* n + 1))`
(accepting `[true]` and rejecting `[false]` and `[]`) maps into `Σ₄TIME(n)`, its complement into
`Π₄TIME(n)`, and `L` into `Σ₄ᵖ`. -/
example :
    let L : Set (List Bool) := {w | w = [true]}
    [true] ∈ L ∧ [false] ∉ L ∧ [] ∉ L ∧
      L ∈ SigmaKTIME 4 encBits id ∧
      Lᶜ ∈ PiKTIME 4 encBits id ∧
      L ∈ SigmaP 4 encBits := by
  intro L
  have hL_dt : L ∈ DTIME encBits (fun n => n * (Nat.logStar n + 1)) := by
    have hcomp : ComputableInO (fun w : List Bool => decide ([true] = w)) encBits encBool
        (fun w => w.length) (fun w => w.length) :=
      (ComputableInO.eqWords.comp
        ((ComputableInO.const (encIn := encBits) (encMid := encBits) [true]).prod
          (ComputableInO.of_eq (encIn := encBits) (encMid := encBits) fun _ => rfl))).mono 16
        (fun _ => by simp only [encBits_apply, List.length_singleton]; omega)
        (fun _ => by simp only [encBits_apply, List.length_singleton]; omega)
    have hset : {w : List Bool | decide ([true] = w) = true} = L := by
      ext w
      simp [L, eq_comm]
    rw [← hset]
    exact setOf_mem_DTIME_of_computableInO hcomp
      (fun _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hL_s4 : L ∈ SigmaKTIME 4 encBits id := DTIME_mul_logStar_subset_SigmaFourTIME_id hL_dt
  have hL_s4_pow1 : L ∈ SigmaKTIME 4 encBits (fun n => n ^ 1) :=
    SigmaKTIME_mono_of_le_mul_add (C := 1) (fun n => by
      simp only [id_eq, pow_one, one_mul]
      exact Nat.le_succ n) hL_s4
  exact ⟨rfl, by decide, by decide, hL_s4, compl_mem_PiKTIME_iff.mpr hL_s4,
    mem_SigmaP_of_mem_SigmaKTIME hL_s4_pow1⟩

end CslibFrontierTests.PPSTSpeedup
