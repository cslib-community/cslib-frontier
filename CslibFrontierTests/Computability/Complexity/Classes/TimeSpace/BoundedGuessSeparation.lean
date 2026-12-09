/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Complexity.Classes.Constructible.Space
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.BoundedGuessSeparation
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Computability.Complexity.Classes.TimeSpace.BoundedGuessSeparation`
-/

open Cslib.Complexity Filter Turing.MultiTapeTM

/-- Non-vacuity of `SigmaKTIMEGUESS 1`: `∅` lies in `SigmaKTIMEGUESS 1 encBits id Nat.log2`. -/
example : (∅ : Set (List Bool)) ∈ SigmaKTIMEGUESS 1 encBits id Nat.log2 := by
  obtain ⟨c, hc⟩ :=
    computableInTimeAndSpace_of_const (encIn := encProd encBits encBits) (encOut := encBool) false
  refine mem_SigmaKTIMEGUESS_one_iff.mpr ⟨fun _ => false, ⟨0, c, fun _ => 0, ?_⟩, fun _ => by simp⟩
  exact decidableInTimeAndSpace_iff.mpr
    ⟨fun _ => false, hc.mono (fun _ => by omega) (fun _ => le_rfl), fun _ => Iff.rfl⟩

/-- Non-vacuity of `BPTIMERAND`: `Set.univ` lies in `BPTIMERAND encBits id Nat.log2`. -/
example : (Set.univ : Set (List Bool)) ∈ BPTIMERAND encBits id Nat.log2 := by
  obtain ⟨c, hc⟩ :=
    computableInTimeAndSpace_of_const (encIn := encProd encBits encBits) (encOut := encBool) true
  refine mem_BPTIMERAND_iff.mpr ⟨fun _ => true, ⟨0, c, fun _ => 0, ?_⟩, fun x => ?_⟩
  · exact decidableInTimeAndSpace_iff.mpr
      ⟨fun _ => true, hc.mono (fun _ => by omega) (fun _ => le_rfl), fun _ => Iff.rfl⟩
  · refine ⟨fun _ => ?_, fun hx => (hx trivial).elim⟩
    have hacc : acceptCount (fun _ : List Bool × List Bool => true) x (Nat.log2 x.length) =
        2 ^ Nat.log2 x.length := by
      simp [acceptCount]
    rw [encBits_apply, hacc]; omega

/-- Space collapse for `Σ₂TIMEGUESS(n, ⌊log₂ n⌋)`. -/
example :
    SigmaKTIMEGUESS 2 encBits id Nat.log2 ⊆
      DSPACE encBits (fun n => Nat.log2 n + Nat.sqrt (max n n * (Nat.log2 (max n n) + 1))) :=
  SigmaKTIMEGUESS_subset_DSPACE encBits 2 spaceConstructible_log2

/-- Space collapse for `BPTIMERAND(n, ⌊log₂ n⌋)`. -/
example :
    BPTIMERAND encBits id Nat.log2 ⊆
      DSPACE encBits (fun n => Nat.log2 n + Nat.sqrt (max n n * (Nat.log2 (max n n) + 1))) :=
  BPTIMERAND_subset_DSPACE encBits spaceConstructible_log2

/-- No time smuggling for exponential guesses `2 ^ n` in linear-time `NTIMEGUESS`. -/
example : SigmaKTIMEGUESS 1 encBits id (fun n => 2 ^ n) ⊆ DSPACE encBits (fun n => n) :=
  SigmaKTIMEGUESS_one_id_subset_DSPACE_id_of_eventually_le fun c₁ c₂ =>
    (Nat.eventually_mul_add_one_pow_le_pow (c₁ + c₂) 1 one_lt_two).mono fun n hn => by
      simp only [pow_one] at hn; nlinarith

/-- No time smuggling for exponential randomness `2 ^ n` in linear-time `BPTIMERAND`. -/
example : BPTIMERAND encBits id (fun n => 2 ^ n) ⊆ DSPACE encBits (fun n => n) :=
  BPTIMERAND_id_subset_DSPACE_id_of_eventually_le fun c₁ c₂ =>
    (Nat.eventually_mul_add_one_pow_le_pow (c₁ + c₂) 1 one_lt_two).mono fun n hn => by
      simp only [pow_one] at hn; nlinarith

/-- Linear-space separation for `Σ₂TIMEGUESS(⌊n ^ (3 / 2)⌋₊, ⌊log₂ n⌋)`. -/
example :
    SigmaKTIMEGUESS 2 encBits (fun n => ⌊(n : ℝ) ^ (2 - (1 / 2 : ℝ))⌋₊) Nat.log2 ⊂
      DSPACE encBits (fun n => n) :=
  SigmaKTIMEGUESS_rpow_sub_ssubset_DSPACE_id 2 spaceConstructible_log2
    (fun c => (Nat.eventually_add_mul_log_le c c one_lt_two).mono fun n hn => by
      rw [Nat.log2_eq_log_two]; omega)
    (by norm_num)

/-- Linear-space separation for `BPTIMERAND(⌊n ^ (3 / 2)⌋₊, ⌊log₂ n⌋)`. -/
example :
    BPTIMERAND encBits (fun n => ⌊(n : ℝ) ^ (2 - (1 / 2 : ℝ))⌋₊) Nat.log2 ⊂
      DSPACE encBits (fun n => n) :=
  BPTIMERAND_rpow_sub_ssubset_DSPACE_id spaceConstructible_log2
    (fun c => (Nat.eventually_add_mul_log_le c c one_lt_two).mono fun n hn => by
      rw [Nat.log2_eq_log_two]; omega)
    (by norm_num)

/-- Polylogarithmic-gap separation for `Σ₃TIMEGUESS(n ^ 2 / (⌊log₂ n⌋ + 1) ^ 2, ⌊log₂ n⌋)`. -/
example :
    SigmaKTIMEGUESS 3 encBits (fun n => n ^ 2 / (Nat.log2 n + 1) ^ 2) Nat.log2 ⊂
      DSPACE encBits (fun n => n) :=
  SigmaKTIMEGUESS_sq_div_log2_sq_ssubset_DSPACE_id 3 spaceConstructible_log2
    (fun c => (Nat.eventually_add_mul_log_le c c one_lt_two).mono fun n hn => by
      rw [Nat.log2_eq_log_two]; omega)

/-- Polylogarithmic-gap separation for `BPTIMERAND(n ^ 2 / (⌊log₂ n⌋ + 1) ^ 2, ⌊log₂ n⌋)`. -/
example :
    BPTIMERAND encBits (fun n => n ^ 2 / (Nat.log2 n + 1) ^ 2) Nat.log2 ⊂
      DSPACE encBits (fun n => n) :=
  BPTIMERAND_sq_div_log2_sq_ssubset_DSPACE_id spaceConstructible_log2
    (fun c => (Nat.eventually_add_mul_log_le c c one_lt_two).mono fun n hn => by
      rw [Nat.log2_eq_log_two]; omega)
