/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.MachineGap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Tests for Borodin's gap theorem on canonical multi-tape Turing machines

Strict `module`, ordinary-`import` client checks for
`CslibFrontier.Computability.Complexity.Classes.Hierarchy.MachineGap`:

* concrete instantiation of `exists_dtime_gap` with quadratic stretch `k ↦ (k + 1) ^ 2` and
  lower bound `n ↦ n + 5` (including Mathlib `Computable` export via `IsComputable.computable_nat`);
* concrete instantiation of `exists_dspace_gap` with superlinear quadratic stretch
  `k ↦ (k + 1) ^ 2` and lower bound `n ↦ (n + 1) ^ 2`;
* concrete instantiation of `SpaceConstructible.succ_mul` on `n ↦ n`;
* non-vacuous instantiation of `exists_computable_dtime_exp_gap_not_timeConstructible` and
  `exists_computable_dspace_exp_gap_not_spaceConstructible`, verifying strictly increasing
  computable non-constructible bounds above `n ↦ 2 * n + 1` with exponential `DTIME` / `DSPACE`
  gaps.
-/

public section

namespace CslibFrontierTests.MachineGap

open Cslib.Complexity Turing.MultiTapeTM Filter

private theorem isComputable_quad : IsComputable (fun k : ℕ => (k + 1) ^ 2) encNat encNat := by
  have hk1 : IsComputable (fun k : ℕ => k + 1) encNat encNat :=
    (ComputableInPolyTime.binary_add' .id' (ComputableInPolyTime.const 1)).isComputable
  have hmul : IsComputable (fun k : ℕ => (k + 1) * (k + 1)) encNat encNat :=
    ComputableInPolyTime.binary_mul.isComputable.comp (hk1.prod hk1)
  have heq : (fun k : ℕ => (k + 1) * (k + 1)) = fun k : ℕ => (k + 1) ^ 2 :=
    funext fun k => (sq (k + 1)).symm
  exact heq ▸ hmul

private theorem isComputable_lin (c₁ c₂ : ℕ) :
    IsComputable (fun n : ℕ => c₁ * n + c₂) encNat encNat := by
  have hm : IsComputable (fun n : ℕ => c₁ * n) encNat encNat :=
    ComputableInPolyTime.binary_mul.isComputable.comp
      ((ComputableInPolyTime.const (encOut := encNat) c₁).isComputable.prod
        (isComputable_id encNat))
  exact (ComputableInPolyTime.binary_add' (ComputableInPolyTime.fst encNat encNat)
    (ComputableInPolyTime.snd encNat encNat)).isComputable.comp
    (hm.prod (ComputableInPolyTime.const (encOut := encNat) c₂).isComputable)

/-- Concrete non-vacuity check for `exists_dtime_gap` with quadratic stretch `k ↦ (k + 1) ^ 2`
above `n ↦ n + 5`. -/
theorem witness_dtime_gap_quad :
    ∃ t : ℕ → ℕ, IsComputable t encNat encNat ∧ Computable t ∧ StrictMono t ∧
      (∀ n, n + 5 ≤ t n) ∧
      DTIME encBits (fun n => (t n + 1) ^ 2) = DTIME encBits t := by
  obtain ⟨t, ht, htm, hat, hgap⟩ := exists_dtime_gap isComputable_quad
    (fun k => (Nat.le_succ k).trans (Nat.le_self_pow two_ne_zero (k + 1)))
    (isComputable_lin 1 5)
  exact ⟨t, ht, ht.computable_nat, htm, fun n => by simpa using hat n, hgap⟩

/-- Concrete non-vacuity check for `exists_dspace_gap` with superlinear quadratic stretch
`k ↦ (k + 1) ^ 2` above `n ↦ (n + 1) ^ 2`. -/
theorem witness_dspace_gap_quad :
    ∃ s : ℕ → ℕ, IsComputable s encNat encNat ∧ Computable s ∧ StrictMono s ∧
      (∀ n, (n + 1) ^ 2 ≤ s n) ∧
      DSPACE encBits (fun n => (s n + 1) ^ 2) = DSPACE encBits s := by
  obtain ⟨s, hs, hsm, has, hgap⟩ := exists_dspace_gap isComputable_quad
    (fun k => (Nat.le_succ k).trans (Nat.le_self_pow two_ne_zero (k + 1))) isComputable_quad
  exact ⟨s, hs, hs.computable_nat, hsm, has, hgap⟩

/-- Concrete instantiation of `SpaceConstructible.succ_mul` on `spaceConstructible_id`. -/
theorem witness_spaceConstructible_succ_mul :
    SpaceConstructible fun n => (n + 1) * n :=
  spaceConstructible_id.succ_mul fun _ => le_rfl

/-- Concrete instantiation of the exponential `DTIME` gap and non-time-constructibility theorem
above `n ↦ 2 * n + 1`. -/
theorem witness_dtime_exp_gap_not_timeConstructible :
    ∃ t : ℕ → ℕ, IsComputable t encNat encNat ∧ Computable t ∧ StrictMono t ∧
      (∀ n, 2 * n + 1 ≤ t n) ∧
      DTIME encBits ((2 ^ ·) ∘ t) = DTIME encBits t ∧
      ¬TimeConstructible t := by
  obtain ⟨t, ht, hcomp, htm, hat, hgap, hnot, _⟩ :=
    exists_computable_dtime_exp_gap_not_timeConstructible (isComputable_lin 2 1)
  exact ⟨t, ht, hcomp, htm, hat, hgap, hnot⟩

/-- Concrete instantiation of the exponential `DSPACE` gap and non-space-constructibility theorem
above `n ↦ 2 * n + 1`. -/
theorem witness_dspace_exp_gap_not_spaceConstructible :
    ∃ s : ℕ → ℕ, IsComputable s encNat encNat ∧ Computable s ∧ StrictMono s ∧
      (∀ n, 2 * n + 1 ≤ s n) ∧
      DSPACE encBits ((2 ^ ·) ∘ s) = DSPACE encBits s ∧
      ¬SpaceConstructible s ∧ ¬SpaceConstructible ((2 ^ ·) ∘ s) := by
  obtain ⟨s, hs, hcomp, hsm, has, hgap, hnot_s, hnot_exp, _⟩ :=
    exists_computable_dspace_exp_gap_not_spaceConstructible (isComputable_lin 2 1)
  exact ⟨s, hs, hcomp, hsm, has, hgap, hnot_s, hnot_exp⟩

end CslibFrontierTests.MachineGap
