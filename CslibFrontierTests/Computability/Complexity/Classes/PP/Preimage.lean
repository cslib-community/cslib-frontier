/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Complexity.Classes.PP.Closure
import CslibFrontier.Computability.Complexity.Classes.PP.Preimage
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Client, non-vacuity, and axiom checks for `PP.Preimage`

Verifies ordinary-`import` usability (`0 import all`), concrete non-trivial input-dependent
witnesses for `PPTIME_mono_of_le_mul_add` and `preimage_mem_PPTIME`, and standard-axiom purity.
-/

open Cslib.Complexity _root_.Turing.MultiTapeTM

/-- Concrete non-trivial `PPTIME` clock-absorption witness: `B = {w | w.headD false = true}` is
input-dependent (`[true] ∈ B`, `[false] ∉ B`) and `PPTIME_mono_of_le_mul_add` absorbs affine
clock overhead `3 * n ^ k + 2 → n ^ k`. -/
example :
    let B : Set (List Bool) := {w | w.headD false = true}
    [true] ∈ B ∧ [false] ∉ B ∧
    ∃ k, B ∈ PPTIME encBits fun n => n ^ k := by
  intro B
  have hBP : B ∈ P encBits :=
    ⟨fun w => w.headD false,
      ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false, fun _ => Iff.rfl⟩
  obtain ⟨k, hk⟩ := mem_PP_iff_exists_mem_PPTIME.mp (P_subset_PP hBP)
  have hscaled : B ∈ PPTIME encBits fun n => 3 * n ^ k + 2 :=
    PPTIME_mono (fun n => by omega) hk
  refine ⟨rfl, by decide, k, PPTIME_mono_of_le_mul_add (C := 3) (fun n => by omega) hscaled⟩

/-- Concrete non-trivial `preimage_mem_PPTIME` witness: pulling back
`B = {w | w.headD false = true}` along `g x = x ++ [true]` gives an input-dependent language
(`[] ∈ g ⁻¹' B`, `[true] ∈ g ⁻¹' B`, `[false] ∉ g ⁻¹' B`) in polynomial `PPTIME`. -/
example :
    let B : Set (List Bool) := {w | w.headD false = true}
    let g : List Bool → List Bool := fun x => x ++ [true]
    [] ∈ g ⁻¹' B ∧ [true] ∈ g ⁻¹' B ∧ [false] ∉ g ⁻¹' B ∧
    ∃ e, g ⁻¹' B ∈ PPTIME encBits fun n => (n + 1) ^ e := by
  intro B g
  have hBP : B ∈ P encBits :=
    ⟨fun w => w.headD false,
      ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false, fun _ => Iff.rfl⟩
  obtain ⟨r, hr⟩ := mem_PP_iff_exists_mem_PPTIME.mp (P_subset_PP hBP)
  have hgPT : ComputableInPolyTime g encBits encBits :=
    ComputableInPolyTime.bitsAppend ComputableInPolyTime.id'
      (ComputableInPolyTime.const [true])
  obtain ⟨T, S, hT, -, hgO⟩ := hgPT.exists_computableInO
  obtain ⟨c, d, hTd⟩ := hT.exists_le
  refine ⟨rfl, rfl, by simp [B, g], max d r,
    preimage_mem_PPTIME (C := c + 1) hr hgO fun x => ?_⟩
  have h1 : T x ≤ c * (x.length + 1) ^ max d r :=
    (hTd x).trans (Nat.mul_le_mul_left c
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d r)))
  have h2 : (g x).length ^ r ≤ (x.length + 1) ^ max d r := by
    have hlen : (g x).length = x.length + 1 := by simp [g]
    rw [hlen]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right d r)
  simp only [encBits_apply]
  have hsum : c * (x.length + 1) ^ max d r + (x.length + 1) ^ max d r =
      (c + 1) * (x.length + 1) ^ max d r := by
    rw [Nat.add_mul, one_mul]
  omega

/-! ### Standard-axiom verification -/

/--
info: 'Cslib.Complexity.PPTIME_mono_of_le_mul_add' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Complexity.PPTIME_mono_of_le_mul_add

/--
info: 'Cslib.Complexity.preimage_mem_PPTIME' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Complexity.preimage_mem_PPTIME
