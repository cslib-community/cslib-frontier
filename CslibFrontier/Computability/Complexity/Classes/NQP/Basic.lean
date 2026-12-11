/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Time
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classical nondeterministic quasipolynomial time (`NQuasiPoly`)

This lightweight shared module defines classical nondeterministic quasipolynomial time
`Cslib.Complexity.NQuasiPoly` (`NQP` in [MurrayWilliams2018]), named `NQuasiPoly` to avoid
colliding with quantum `Cslib.Complexity.NQP = coC₌P` of Adleman–DeMarrais–Huang in
`CslibFrontier/Computability/Complexity/Classes/BQP/Nondeterministic.lean`.

Keeping `NQuasiPoly` in this lightweight shared module lets downstream derandomization and
easy-witness formalizations share a single canonical definition without circular or heavy circuit
imports.

## Main definitions

* `Cslib.Complexity.NQuasiPoly`: classical nondeterministic quasipolynomial time
  `⋃ c : ℕ, NTIME enc (fun n => 2 ^ (Nat.log 2 n + 1) ^ c)`.

## Main results

* `Cslib.Complexity.mem_NQuasiPoly_iff`: membership characterization of `NQuasiPoly`.
* `Cslib.Complexity.NTIME_two_pow_polylog_subset_NQuasiPoly`: absorption of
  `NTIME enc (fun n => 2 ^ (c * (Nat.log 2 (n + 2)) ^ k + c))` into `NQuasiPoly enc`.
* `Cslib.Complexity.NQuasiPoly_eq_iUnion_log_add_two`: equivalence between the `⌊log₂ n⌋ + 1` and
  `⌊log₂ (n + 2)⌋` polylogarithmic exponent parameterizations.
* `Cslib.Complexity.NP_subset_NQuasiPoly`, `Cslib.Complexity.P_subset_NQuasiPoly`,
  `Cslib.Complexity.NQuasiPoly_subset_NEXP`: standard inclusions `P ⊆ NP ⊆ NQuasiPoly ⊆ NEXP`.

## References

* [C. D. Murray, R. R. Williams, *Circuit Lower Bounds for Nondeterministic Quasi-Polytime: An
  Easy Witness Lemma for NP and NQP*, STOC 2018][MurrayWilliams2018]
-/

public section

namespace Cslib.Complexity

open Set Filter

/-- Classical nondeterministic quasipolynomial time (`NQP` in [MurrayWilliams2018]):
`NQuasiPoly = ⋃ c, NTIME (2 ^ (⌊log₂ n⌋ + 1) ^ c)` (named to avoid colliding with quantum
`Cslib.Complexity.NQP`). -/
@[expose] def NQuasiPoly {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ c : ℕ, NTIME enc (fun n => 2 ^ (Nat.log 2 n + 1) ^ c)

/-- Membership characterization for `NQuasiPoly`. -/
theorem mem_NQuasiPoly_iff {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ NQuasiPoly enc ↔ ∃ c : ℕ, A ∈ NTIME enc fun n => 2 ^ (Nat.log 2 n + 1) ^ c :=
  mem_iUnion

private theorem log_add_two_le_log_add_one (n : ℕ) : Nat.log 2 (n + 2) ≤ Nat.log 2 n + 1 := by
  rcases n with _ | _ | n
  · decide
  · decide
  · have hlt : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) :=
      Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 2)
    have h2 : 2 ≤ 2 ^ (Nat.log 2 (n + 2) + 1) :=
      (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.succ_pos _))
    have hlt2 : n + 2 + 2 < 2 ^ (Nat.log 2 (n + 2) + 2) := by
      rw [show Nat.log 2 (n + 2) + 2 = (Nat.log 2 (n + 2) + 1) + 1 by omega, pow_succ]
      omega
    exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) hlt2)

/-- Explicit-exponent bound: `NTIME enc (fun n => 2 ^ (c * (Nat.log 2 (n + 2)) ^ k + c))` is
contained in `NTIME enc (fun n => 2 ^ (Nat.log 2 n + 1) ^ (k + 1))`. -/
theorem NTIME_two_pow_polylog_subset_NTIME {α : Type} {enc : α ↪ List Bool} (c k : ℕ) :
    NTIME enc (fun n => 2 ^ (c * (Nat.log 2 (n + 2)) ^ k + c)) ⊆
      NTIME enc (fun n => 2 ^ (Nat.log 2 n + 1) ^ (k + 1)) := by
  intro A hA
  refine NTIME_mono_of_eventually_le ?_ hA
  filter_upwards [eventually_ge_atTop (2 ^ (2 * c))] with n hn
  have hlog : 2 * c ≤ Nat.log 2 n + 1 := by
    have hpos : 0 < 2 ^ (2 * c) := Nat.two_pow_pos _
    have h1 : 2 * c ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).2 hn
    omega
  have hpow1 : 1 ≤ (Nat.log 2 n + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hle : (Nat.log 2 (n + 2)) ^ k ≤ (Nat.log 2 n + 1) ^ k :=
    Nat.pow_le_pow_left (log_add_two_le_log_add_one n) k
  refine Nat.pow_le_pow_right Nat.one_lt_two.le ?_
  calc c * (Nat.log 2 (n + 2)) ^ k + c
      ≤ c * (Nat.log 2 n + 1) ^ k + c * (Nat.log 2 n + 1) ^ k :=
        Nat.add_le_add (Nat.mul_le_mul_left c hle) (Nat.le_mul_of_pos_right c hpow1)
    _ = (2 * c) * (Nat.log 2 n + 1) ^ k := by ring
    _ ≤ (Nat.log 2 n + 1) * (Nat.log 2 n + 1) ^ k := Nat.mul_le_mul_right _ hlog
    _ = (Nat.log 2 n + 1) ^ (k + 1) := by rw [pow_succ']

/-- Every `NTIME enc (fun n => 2 ^ (c * (Nat.log 2 (n + 2)) ^ k + c))` problem lies in
`NQuasiPoly enc`. -/
theorem NTIME_two_pow_polylog_subset_NQuasiPoly {α : Type} {enc : α ↪ List Bool} (c k : ℕ) :
    NTIME enc (fun n => 2 ^ (c * (Nat.log 2 (n + 2)) ^ k + c)) ⊆ NQuasiPoly enc :=
  fun _ hA => mem_NQuasiPoly_iff.2 ⟨k + 1, NTIME_two_pow_polylog_subset_NTIME c k hA⟩

/-- `NQuasiPoly enc` coincides with `⋃ k : ℕ, NTIME enc (fun n => 2 ^ (Nat.log 2 (n + 2)) ^ k)`. -/
theorem NQuasiPoly_eq_iUnion_log_add_two {α : Type} (enc : α ↪ List Bool) :
    NQuasiPoly enc = ⋃ k : ℕ, NTIME enc fun n => 2 ^ (Nat.log 2 (n + 2)) ^ k := by
  ext A
  simp only [mem_NQuasiPoly_iff, mem_iUnion]
  constructor
  · rintro ⟨c, hAc⟩
    refine ⟨c + 1, NTIME_mono_of_eventually_le ?_ hAc⟩
    filter_upwards [eventually_ge_atTop (2 ^ (2 ^ c))] with n hn
    have hlog_ge : 2 ^ c ≤ Nat.log 2 (n + 2) :=
      (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).2 (hn.trans (by omega))
    have hlog1 : 1 ≤ Nat.log 2 (n + 2) :=
      (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).2 (by omega)
    have hle : Nat.log 2 n + 1 ≤ 2 * Nat.log 2 (n + 2) := by
      have := Nat.log_mono_right (b := 2) (by omega : n ≤ n + 2)
      omega
    refine Nat.pow_le_pow_right Nat.one_lt_two.le ?_
    calc (Nat.log 2 n + 1) ^ c
        ≤ (2 * Nat.log 2 (n + 2)) ^ c := Nat.pow_le_pow_left hle c
      _ = 2 ^ c * (Nat.log 2 (n + 2)) ^ c := Nat.mul_pow 2 _ c
      _ ≤ Nat.log 2 (n + 2) * (Nat.log 2 (n + 2)) ^ c := Nat.mul_le_mul_right _ hlog_ge
      _ = (Nat.log 2 (n + 2)) ^ (c + 1) := by rw [pow_succ']
  · rintro ⟨k, hAk⟩
    refine ⟨k, NTIME_mono (fun n => ?_) hAk⟩
    exact Nat.pow_le_pow_right Nat.one_lt_two.le
      (Nat.pow_le_pow_left (log_add_two_le_log_add_one n) k)

/-- `NP ⊆ NQuasiPoly`. -/
theorem NP_subset_NQuasiPoly {α : Type} {enc : α ↪ List Bool} : NP enc ⊆ NQuasiPoly enc := by
  intro A hA
  obtain ⟨k, hAk⟩ := mem_NP_iff_exists_mem_NTIME.1 hA
  refine NTIME_two_pow_polylog_subset_NQuasiPoly (enc := enc) k 1 (NTIME_mono (fun n => ?_) hAk)
  have hn : n ≤ 2 ^ (Nat.log 2 (n + 2) + 1) :=
    (by omega : n ≤ n + 2).trans (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 2)).le
  calc n ^ k ≤ (2 ^ (Nat.log 2 (n + 2) + 1)) ^ k := Nat.pow_le_pow_left hn k
    _ = 2 ^ ((Nat.log 2 (n + 2) + 1) * k) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (k * (Nat.log 2 (n + 2)) ^ 1 + k) :=
        Nat.pow_le_pow_right Nat.one_lt_two.le (by rw [pow_one]; nlinarith)

/-- `P ⊆ NQuasiPoly`. -/
theorem P_subset_NQuasiPoly {α : Type} {enc : α ↪ List Bool} : P enc ⊆ NQuasiPoly enc :=
  P_subset_NP.trans NP_subset_NQuasiPoly

/-- `NQuasiPoly ⊆ NEXP`. -/
theorem NQuasiPoly_subset_NEXP {α : Type} {enc : α ↪ List Bool} :
    NQuasiPoly enc ⊆ NEXP enc := by
  intro A hA
  obtain ⟨c, hAc⟩ := mem_NQuasiPoly_iff.1 hA
  refine mem_iUnion.2 ⟨c, NTIME_mono_of_eventually_le ?_ hAc⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hlog : Nat.log 2 n + 1 ≤ n :=
    Nat.log_lt_of_lt_pow (by omega) n.lt_two_pow_self
  exact Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.pow_le_pow_left hlog c)

end Cslib.Complexity
