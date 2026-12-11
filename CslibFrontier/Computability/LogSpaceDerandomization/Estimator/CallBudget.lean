/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowStep
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize

/-!
# Stack payment for estimator row calls

A call within a row either advances to a later evaluation tier or returns to the preceding
compression group, whose slack is double. A call to an earlier table decreases the table budget
by at least the caller's slack. Each of these changes releases enough of the call level to pay
for a saved frame whose length is linear in that slack.

## Main definitions

* `RowCallLevel.rank` is the available stack credit in units of one slack charge.

## Main results

* `RowCallLevel.slack_add_rank_le` gives the level drop for each kind of call.
* `RowCallLevel.frame_add_need_le` gives the resulting stack payment.
* `RowCallLevel.place_add_rank_le` bounds the descendant's numerical scratch precision.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.RowCompression Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-- Compute the number of slack groups from the table budget. -/
theorem budget_groupCount {α : Type} {enc : α ↪ List Bool} {S M : α → ℕ}
    (hM : ComputableInSpace M enc encNat S) :
    ComputableInSpace (fun x => groups (M x)) enc encNat S :=
  budget_natSucc (budget_comp_linear natLogTwo hM)

/-- Recover a group's slack from the budget and group index in linear register space. -/
theorem budget_groupSlack {α : Type} {enc : α ↪ List Bool} {S M j : α → ℕ}
    (hM : ComputableInSpace M enc encNat S) (hj : ComputableInSpace j enc encNat S) :
    ComputableInSpace (fun x => dyadicSlack (groups (M x)) (j x)) enc encNat S := by
  let g := budget_groupCount hM
  refine budget_twoPow (budget_natSub g (budget_natSucc hj)) ?_
  refine (BigOLe.of_le fun x => ?_).trans hM.length_le
  rw [length_encNat_eq_size, groups, ← Nat.log2_eq_log_two, Nat.log2_eq_size_sub_one]
  omega

/-- The table budget, group and evaluation tier of a compressed-row call. Calls within a group
go toward larger tiers. -/
structure RowCallLevel (tiers : ℕ) where
  /-- The table budget. -/
  budget : ℕ
  /-- The compression group, from largest to smallest slack. -/
  group : Fin (groups budget)
  /-- The evaluation tier within the group. -/
  tier : Fin tiers

namespace RowCallLevel

variable {tiers : ℕ}

/-- The slack of the call's compression group. -/
@[expose] def slack (level : RowCallLevel tiers) : ℕ :=
  dyadicSlack (groups level.budget) level.group

/-- The rank is linear in the table budget and strictly decreases along row calls. -/
@[expose] def rank (level : RowCallLevel tiers) : ℕ :=
  (2 * tiers + 2) * (level.budget + 1) - (tiers + level.tier.val + 1) * level.slack

private theorem debt_le (level : RowCallLevel tiers) :
    (tiers + level.tier.val + 1) * level.slack ≤ (2 * tiers + 2) * (level.budget + 1) :=
  Nat.mul_le_mul (by have := level.tier.isLt; omega) (dyadicSlack_groups_le _ _)

/-- The level releases at least the caller's slack on a later-tier call, a call to an earlier group,
or a call whose table budget drops by the slack. -/
theorem slack_add_rank_le {caller callee : RowCallLevel tiers}
    (hcall : (callee.budget = caller.budget ∧
        ((callee.group.val = caller.group.val ∧ caller.tier < callee.tier) ∨
          callee.group.val < caller.group.val)) ∨
      callee.budget + caller.slack ≤ caller.budget) :
    caller.slack + callee.rank ≤ caller.rank := by
  have hc := debt_le caller
  have hd := debt_le callee
  unfold rank
  rcases hcall with ⟨hb, ⟨hg, ht⟩ | hg⟩ | hdrop
  · have hs : callee.slack = caller.slack := by
      simp only [slack, hb, hg]
    have hpay : (tiers + caller.tier.val + 1) * caller.slack + caller.slack ≤
        (tiers + callee.tier.val + 1) * callee.slack := by
      rw [hs, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by
        change caller.tier.val < callee.tier.val at ht
        omega)
    rw [hb] at hd ⊢
    omega
  · have hprev : caller.group.val - 1 + 1 = caller.group.val := by omega
    have hs : 2 * caller.slack ≤ callee.slack := by
      simp only [slack, hb]
      rw [← hprev, ← dyadicSlack_succ (hprev ▸ caller.group.isLt)]
      apply Nat.pow_le_pow_right (by decide)
      omega
    have hpay : (tiers + caller.tier.val + 1) * caller.slack + caller.slack ≤
        (tiers + callee.tier.val + 1) * callee.slack := by
      calc
        _ ≤ (tiers + callee.tier.val + 1) * (2 * caller.slack) := by
          rw [← Nat.mul_assoc, ← Nat.succ_mul]
          exact Nat.mul_le_mul_right _ (by have := caller.tier.isLt; omega)
        _ ≤ _ := Nat.mul_le_mul_left _ hs
    rw [hb] at hd ⊢
    omega
  · have hbudget : (2 * tiers + 2) * (callee.budget + 1) +
        (2 * tiers + 2) * caller.slack ≤ (2 * tiers + 2) * (caller.budget + 1) := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    have hpay : (tiers + caller.tier.val + 1) * caller.slack + caller.slack ≤
        (2 * tiers + 2) * caller.slack := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by have := caller.tier.isLt; omega)
    omega

/-- Even a call at the last tier can pay a slack-sized frame on its way to a leaf. -/
theorem slack_le_rank (level : RowCallLevel tiers) : level.slack ≤ level.rank := by
  have hcoef : tiers + level.tier.val + 1 + 1 ≤ 2 * tiers + 2 := by
    have := level.tier.isLt
    omega
  have hpay := Nat.mul_le_mul hcoef (dyadicSlack_groups_le level.budget level.group)
  change (tiers + level.tier.val + 1 + 1) * level.slack ≤
    (2 * tiers + 2) * (level.budget + 1) at hpay
  rw [Nat.add_mul, one_mul] at hpay
  unfold rank
  omega

/-- The caller's slack pays for digit lookahead. A root bound on place plus scaled
rank therefore bounds the scratch precision at every admitted descendant
([OpenAI2026LogSpace, §11.5, (11.6)]). -/
theorem place_add_rank_le {slack parent child rate t u : ℕ}
    (hdrop : slack + child ≤ parent) (hplace : u ≤ t + rate * slack) :
    u + rate * child ≤ t + rate * parent := by
  have hscaled := Nat.mul_le_mul_left rate hdrop
  rw [Nat.mul_add] at hscaled
  omega

/-- A saved frame and its stack delimiter fit in the decrease of the scaled level. -/
theorem frame_add_need_le {caller callee : RowCallLevel tiers} {charge frame : ℕ}
    (hdrop : caller.slack + callee.rank ≤ caller.rank)
    (hframe : frame + 1 ≤ charge * caller.slack) :
    frame + 1 + charge * callee.rank ≤ charge * caller.rank := by
  calc
    _ ≤ charge * caller.slack + charge * callee.rank := Nat.add_le_add_right hframe _
    _ = charge * (caller.slack + callee.rank) := (Nat.mul_add ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hdrop

end RowCallLevel

end Matrix.HierarchyParams.H4RankEnvironment
