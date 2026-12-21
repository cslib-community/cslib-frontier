/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Models
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Wide clauses in slices with no splitting coordinate

A clause of width `w` removes at most a fraction `2⁻ʷ` of the models of
the other clauses. This gives a lower bound on the normalized count when
we can successively delete clauses wider than the current family.

## Main results

* `NoSplit.wide_lower` bounds the ratio from below in terms of the number
  of clauses left after these deletions.
-/

public section

namespace Cslib.BitString.SubcubePartition

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {P : Finset (PartialAssignment ι)} {d : PartialAssignment ι}

-- The scaled coefficient a * (b - 1) + 1 doubles minus one at each step.
private theorem wide_step {x y a b g : ℚ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hg : 0 ≤ g)
    (hx : (a * (b - 1) + 1) * g ≤ b * x)
    (hxy : (2 * (a * b) - 1) * x ≤ a * b * y) :
    (a * 2 * (b - 1) + 1) * g ≤ b * y := by
  have hab := one_le_mul_of_one_le_of_one_le ha hb
  apply (mul_le_mul_iff_right₀ (zero_lt_one.trans_le hab)).mp
  have h₁ := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2 * (a * b) - 1 by linarith only [hab])
  have h₂ := mul_le_mul_of_nonneg_left hxy (zero_le_one.trans hb)
  have h₃ := mul_nonneg (sub_nonneg.mpr ha) hg
  linarith only [h₁, h₂, h₃]

/-- When each subfamily with more than `r` clauses has a clause fixing
more free coordinates than the size of the subfamily, the normalized
model count grows almost by a factor of two per clause beyond `r`. -/
theorem NoSplit.wide_lower (h : NoSplit d P) (hne : (slice d P).Nonempty) {r : ℕ}
    (hr : r ≤ P.card) (hw : ∀ B ⊆ P, r < B.card → ∃ c ∈ B, B.card < sliceWidth d c) :
    (2 : ℚ) ^ (P.card - r) * (3 / 2) ^ r * (1 - 1 / 2 ^ (r + 1)) ≤ ratio d P := by
  -- Retaining the final summand 1 makes the bound exact at size r.
  have scaled : ((2 : ℚ) ^ (P.card - r) * (2 ^ (r + 1) - 1) + 1) * (3 / 2) ^ r ≤
      2 ^ (r + 1) * ratio d P := by
    induction P using Finset.eraseInduction with
    | _ P ih =>
      rcases hr.eq_or_lt with he | hl
      · rw [he, Nat.sub_self, pow_zero, one_mul, sub_add_cancel]
        exact mul_le_mul_of_nonneg_left (h.lower hne) (by positivity)
      obtain ⟨c, hc, hc'⟩ := hw P (Subset.refl _) hl
      have he : insert c (P.erase c) = P := insert_erase hc
      have hh : NoSplit d (insert c (P.erase c)) := he.symm ▸ h
      have hne' : (slice d (P.erase c)).Nonempty := by
        rw [← he, slice_insert] at hne
        exact hne.mono (filter_subset ..)
      have hk := card_erase_of_mem hc
      have hsmall := ih c hc (h.mono (erase_subset ..)) hne' (by omega)
        (fun B hB => hw B (Subset.trans hB (erase_subset ..)))
      have hstep := ratio_insert_lower (d := d) (notMem_erase c P) (w := P.card)
        ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hc')).trans
          hh.filter_le)
      rw [he] at hstep
      rw [show P.card - r = (P.erase c).card - r + 1 by omega, pow_succ]
      refine wide_step (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
        (by positivity) hsmall ?_
      rw [← pow_add, show (P.erase c).card - r + (r + 1) = P.card by omega]
      exact hstep
  field_simp
  linarith only [scaled, show 0 ≤ (3 / 2 : ℚ) ^ r by positivity]

end Cslib.BitString.SubcubePartition
