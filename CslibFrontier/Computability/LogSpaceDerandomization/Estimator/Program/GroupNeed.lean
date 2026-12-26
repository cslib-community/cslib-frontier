/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.GroupInduction

/-!
# The needs and places of the group induction

The step of the group induction (`GroupStepAt`) holds the procedure inputs of a group
(`GroupInputsAt`) and conditions on the widths, places and needs. This file chooses the constants
so that the conditions hold at every group:

* the place factor `κ = groupPlaceFactor`: a group reads the previous one `κ * d` places further
  ahead for its slack `d`, which pays the delays and clips of `3 * d + 7` places and the
  lookahead of the compiled expressions;
* the share `ω = groupShare s nR nS` of the margin for the old entry;
* the need constants `2 * β`, `β` and `β` with the margin `β = groupMargin`: one group costs at
  most `β * d` beyond the need of the previous group, which `groupNeed_pred_add_le` pays, and the
  first group, with the slack at most the budget, fits below `2 * β * M + β`;
* the frame width `groupFrame J M`, linear in the places of the budget `M`.

What stays a hypothesis depends on the program layout: the register width `s` against the places
of each budget, the tape width `W` against the frame width, and the base place `J` against the
place of the retention cutoff.

## Main definitions

* `groupShare`, `groupConst`, `groupMargin`, `groupPlaceFactor`, `groupFrame`.

## Main results

* `le_groupFrame`: a frame of at most the places of a budget is within its frame.
* `GroupInputsAt.stepAt`: the inputs of the step at these constants from the procedure inputs.
* `updatedEntryProc_of_inputs`: the updated entry procedure (`UpdatedEntryProc`) at these
  constants from the procedure inputs of every group.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Cslib.RowCompression NormalizedMoments PositionDescent
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams
open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits

/-- The share of the margin of a group for its old entry: the frames of the old entry procedure
and the position tests of needs `nR` and `nS`. -/
@[expose] def groupShare (s nR nS : ℕ) : ℕ :=
  7 * (2 * s + 1) + 1 + (16 * (2 * s + 1) + 1 + max nR nS)

/-- The constant part of the cost of a group: the increment of need `nI` with its frame, and the
need of the updated entry at zero previous need and slack. The representative
test has the need `nr`, and the retention cutoff sits at `retentionPlace a 6 e d`. -/
@[expose] def groupConst (D s a e nI nr : ℕ) : ℕ :=
  nI + 3 * (2 * s + 1) + 1 + exprCost D retentionInputExpr +
    updatedNeed D s 0 0 nr (retentionPlace a 6 e 0 + 1) 0

/-- The margin `β` of the groups: one group of slack `d` costs at most `β * d` beyond the need of
the previous group. -/
@[expose] def groupMargin (D s a e nI nR nS nr : ℕ) : ℕ :=
  groupShare s nR nS + 19 * D + groupConst D s a e nI nr

/-- The place factor `κ` of the groups. -/
@[expose] def groupPlaceFactor : ℕ :=
  exprNeed entryUpdateExpr + exprNeed defaultQuarterExpr + exprNeed retentionThresholdExpr + 40

/-- The frame width of the budget `M` with the base place `J`. -/
@[expose] def groupFrame (J M : ℕ) : ℕ := (J + groupPlaceFactor * (2 * (M + 1))) / 4 + 24

/-- A frame of a quarter of at most the places of a budget, plus `24`, is within its frame. -/
theorem le_groupFrame {J J' M : ℕ} (h : J' ≤ J + groupPlaceFactor * (2 * (M + 1))) :
    J' / 4 + 24 ≤ groupFrame J M :=
  Nat.add_le_add_right (Nat.div_le_div_right h) _

/-- The need of the threshold leaves beyond its value at zero. -/
private theorem cutoffLeafNeed_le (D s b P : ℕ) :
    cutoffLeafNeed D s b P ≤ max b P + cutoffLeafNeed D s 0 0 := by
  unfold cutoffLeafNeed
  omega

/-- The need of the retention test grows by `16 * D` per place of slack beyond its value at
zero. -/
private theorem keepNeed_le (D s b P nr a e d : ℕ) :
    keepNeed D s b P nr (retentionPlace a 6 e d + 1) ≤
      max b P + 16 * (d * D) + keepNeed D s 0 0 nr (retentionPlace a 6 e 0 + 1) := by
  have e₁ : D * (retentionPlace a 6 e d + 1) =
      16 * (d * D) + D * (retentionPlace a 6 e 0 + 1) := by
    unfold retentionPlace
    ring
  have h := cutoffLeafNeed_le D s b P
  have hh : halfSizeNeed D s b = b + halfSizeNeed D s 0 := by
    unfold halfSizeNeed
    omega
  unfold keepNeed
  omega

/-- The need of the entry update grows by `3 * D` per place of slack beyond its value at zero. -/
private theorem entryUpdateNeed_le (D s b P d : ℕ) :
    entryUpdateNeed D s b P d ≤ max b P + 3 * (d * D) + entryUpdateNeed D s 0 0 0 := by
  have e : (3 * d + 7 + 5) * D = 3 * (d * D) + (3 * 0 + 7 + 5) * D := by ring
  have h := cutoffLeafNeed_le D s b P
  have hh : halfSizeNeed D s b = b + halfSizeNeed D s 0 := by
    unfold halfSizeNeed
    omega
  unfold entryUpdateNeed thresholdNeed
  omega

/-- The need of the updated entry grows by `19 * D` per place of slack beyond its value at zero. -/
private theorem updatedNeed_le (D s b P nr a e d : ℕ) :
    updatedNeed D s b P nr (retentionPlace a 6 e d + 1) d ≤
      max b P + 19 * (d * D) + updatedNeed D s 0 0 nr (retentionPlace a 6 e 0 + 1) 0 := by
  have h₁ := keepNeed_le D s b P nr a e d
  have h₂ := entryUpdateNeed_le D s b P d
  unfold updatedNeed
  omega

/-- The previous group's need plus `β` per place of slack fits the need of a group, also at the
first group, where the slack is at most the budget. -/
private theorem prevNeed_add_le {β M j : ℕ} (hj : j < groups M) :
    (if j = 0 then 0 else groupNeed (2 * β) β β M (j - 1)) + β * dyadicSlack (groups M) j ≤
      groupNeed (2 * β) β β M j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp only [↓reduceIte, Nat.zero_add]
    unfold groupNeed
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp [dyadicSlack, groups]
    · have h0 : dyadicSlack (groups M) 0 ≤ M := by
        simpa [dyadicSlack, groups] using Nat.pow_log_le_self 2 hM.ne'
      have := Nat.mul_le_mul_left β h0
      have e : 2 * β * M = 2 * (β * M) := by ring
      rw [e]
      omega
  · simp only [hj0.ne', ↓reduceIte]
    exact groupNeed_pred_add_le (by omega) hj0 hj

/-- A need within `ω + 19 * D` per place of slack and the constant `K` beyond the previous
group's need fits the need of the group at a margin `β ≥ ω + 19 * D + K`. -/
private theorem le_groupNeed {ω D K β M j x : ℕ} (hβ : ω + 19 * D + K ≤ β)
    (hj : j < groups M)
    (hx : x ≤ (if j = 0 then 0 else groupNeed (2 * β) β β M (j - 1)) +
      ω * dyadicSlack (groups M) j + 19 * (dyadicSlack (groups M) j * D) + K) :
    x ≤ groupNeed (2 * β) β β M j := by
  have h := prevNeed_add_le (β := β) hj
  have h' := Nat.mul_le_mul_right (dyadicSlack (groups M) j) hβ
  have e : (ω + 19 * D + K) * dyadicSlack (groups M) j = ω * dyadicSlack (groups M) j +
      19 * (dyadicSlack (groups M) j * D) + K * dyadicSlack (groups M) j := by ring
  have hK := Nat.le_mul_of_pos_right K (dyadicSlack_pos (groups M) j)
  omega

/-- The places of the back part of a step fit below the place `κ * (2 * d)` of the previous
group. -/
private theorem groupPlace_le (J d : ℕ) (hd : 0 < d) :
    J + groupPlaceFactor * d + (3 * d + 7) + 5 + exprNeed entryUpdateExpr +
      exprNeed defaultQuarterExpr + exprNeed retentionThresholdExpr + 25 ≤
    J + groupPlaceFactor * (2 * d) := by
  have e : groupPlaceFactor * (2 * d) = groupPlaceFactor * d + (exprNeed entryUpdateExpr * d +
      exprNeed defaultQuarterExpr * d + exprNeed retentionThresholdExpr * d + 40 * d) := by
    unfold groupPlaceFactor
    ring
  have h₁ := Nat.le_mul_of_pos_right (exprNeed entryUpdateExpr) hd
  have h₂ := Nat.le_mul_of_pos_right (exprNeed defaultQuarterExpr) hd
  have h₃ := Nat.le_mul_of_pos_right (exprNeed retentionThresholdExpr) hd
  omega

variable {P : ℕ} [Fact P.Prime] {read : DescriptorRead concreteParams.m} {p : EstimatorParams}
  {N ζBits ηBits c margin M : ℕ} {Q : WithCalls} {w : List Bool} {W G pl : ℕ}
  {Ok : List ℕ → Prop} {Y : RowCallIdx} {A : RowArgIdx} {E : GroupArgIdx} {J D : ℕ}

/-- **The step inputs at the chosen constants.** The procedure inputs of a group, with the
register width `s` holding the places of the budget, the tape width `W` holding the frame, and
the base place `J` past the retention cutoff, give the inputs of the step at the need constants
`2 * β`, `β`, `β` (`β = groupMargin`), the place factor `groupPlaceFactor`, the share
`groupShare` and the frame width `groupFrame`. -/
theorem GroupInputsAt.stepAt {X : GroupProcs} {F : GroupFront} {S : Spec}
    {s L nI nR nS nr j : ℕ}
    (h : GroupInputsAt P read p N ζBits ηBits c margin M Q w W G pl Ok Y A E J D X F S
      groupPlaceFactor s L nI nR nS nr j)
    (hj : j < groups M) (hw : J + groupPlaceFactor * (2 * (M + 1)) + 1024 ≤ 2 ^ s)
    (hWB : 16 * (2 * groupFrame J M + 1) ≤ W)
    (hJ : c + margin + ηBits + exprNeed retentionCutoffExpr + 38 ≤ J) :
    GroupStepAt P read p N ζBits ηBits c margin M Q w W G pl Ok Y A E J D
      (2 * groupMargin D s (c + 4 + margin + 2) ηBits nI nR nS nr)
      (groupMargin D s (c + 4 + margin + 2) ηBits nI nR nS nr)
      (groupMargin D s (c + 4 + margin + 2) ηBits nI nR nS nr) X F S groupPlaceFactor
      (groupShare s nR nS) s L (groupFrame J M) nI nR nS nr j := by
  have hd := dyadicSlack_pos (groups M) j
  have hdM := dyadicSlack_groups_le M j
  have h16 := Nat.mul_le_mul_right (2 * dyadicSlack (groups M) j)
    (show 8 ≤ groupPlaceFactor by unfold groupPlaceFactor; omega)
  have hmono : groupPlaceFactor * (2 * dyadicSlack (groups M) j) ≤
      groupPlaceFactor * (2 * (M + 1)) := Nat.mul_le_mul_left _ (by omega)
  have hcut : retentionPlace (c + 4 + margin + 2) 6 ηBits (dyadicSlack (groups M) j) + 1 +
      exprNeed retentionCutoffExpr + 25 ≤
        J + groupPlaceFactor * (2 * dyadicSlack (groups M) j) := by
    unfold retentionPlace
    omega
  have hB : (J + groupPlaceFactor * (2 * dyadicSlack (groups M) j)) / 4 + 24 ≤ groupFrame J M :=
    le_groupFrame (by omega)
  have hβ : groupShare s nR nS + 19 * D + groupConst D s (c + 4 + margin + 2) ηBits nI nr ≤
      groupMargin D s (c + 4 + margin + 2) ηBits nI nR nS nr := le_rfl
  refine ⟨h, by omega, hB, hWB,
    groupPlace_le J _ hd, hcut, le_rfl,
    le_groupNeed (ω := groupShare s nR nS) (K := groupConst D s (c + 4 + margin + 2) ηBits nI nr)
      hβ hj ((updatedNeed_le ..).trans ?_)⟩
  unfold groupConst
  omega

/-- **The updated entry procedure at the chosen constants.** If every budget `M` that some
registers of `Ok` hold has its places below the register width `s` and its frame within the tape
width `W`, and every group of it has its procedure inputs (`GroupInputsAt`), then `X.ue` meets
`UpdatedEntryProc` at the place factor `groupPlaceFactor` and the need constants `2 * β`, `β`,
`β` for the margin `β = groupMargin`. -/
theorem updatedEntryProc_of_inputs {X : GroupProcs} {F : GroupFront} {S : Spec}
    {s L nI nR nS nr : ℕ}
    (hX : X.Wired Q pl A E p N ηBits c margin) (hF : F.Wired X Q pl A E)
    (hD : 8 ≤ D)
    (hJ : c + margin + ηBits + exprNeed retentionCutoffExpr + 38 ≤ J)
    (hin : ∀ M, (∃ g, Ok g ∧ g.getD A.budget 0 = M) →
      J + groupPlaceFactor * (2 * (M + 1)) + 1024 ≤ 2 ^ s ∧
      16 * (2 * groupFrame J M + 1) ≤ W ∧
      ∀ j < groups M, GroupInputsAt P read p N ζBits ηBits c margin M Q w W G pl Ok Y A E J D
        X F S groupPlaceFactor s L nI nR nS nr j) :
    UpdatedEntryProc P read p N ζBits ηBits c margin Q w W G pl X.ue Ok Y A E J D
      (2 * groupMargin D s (c + 4 + margin + 2) ηBits nI nR nS nr)
      (groupMargin D s (c + 4 + margin + 2) ηBits nI nR nS nr)
      (groupMargin D s (c + 4 + margin + 2) ηBits nI nR nS nr) groupPlaceFactor :=
  updatedEntryProc_of_steps (s := fun _ => s) (L := fun _ => L) (B := groupFrame J)
    (nI := fun _ _ => nI) (nR := fun _ _ => nR) (nS := fun _ _ => nS) (nr := fun _ _ => nr)
    hX hF hD fun M hM j hj =>
      ((hin M hM).2.2 j hj).stepAt hj (hin M hM).1 (hin M hM).2.1 hJ

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
