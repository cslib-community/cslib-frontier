/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.GroupStep

/-!
# The groups of the clamped row by induction

The updated entry procedure of a group asks the previous group further ahead, by a multiple of the
slack `d` of the group (`UpdatedEntryProc κ`: the group `j` answers through the place
`J + κ * d`). This file runs the step from one group to the next (`candEntryAt_of_prev`, then
`GroupProcs.defaultAt_of_candEntry` and `GroupProcs.updatedEntryAt_of_candEntry`) at those
places and iterates it over the groups of a budget.

The step at the group `j` reads the previous group through the place
`J + κ * (2 * d)`, which is the place `J + κ * d'` of the previous group for its slack
`d' = 2 * d`. Its leaves sit `10` places below, and its outputs at `J + κ * d`. The inputs of the
step that do not come from the previous group (the position tests, the increment, the
representative test, the registers, the bounds and the needs) are collected per group in
`GroupStepAt`.

## Main definitions

* `GroupFront`, `GroupFront.Wired`: the procedures of the candidate entries of a group, beside the
  layout `GroupProcs` of the procedures after them, and their bodies and primitives.
* `GroupInputsAt`: the procedure inputs of the step at one group.
* `GroupStepAt`: the inputs of the step at one group, with its widths, places and needs.

## Main results

* `updatedEntry_default_of_steps`: the updated entries and defaults of all groups of a budget.
* `updatedEntryProc_of_steps`: the updated entry procedure (`UpdatedEntryProc κ`).
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Cslib.RowCompression NormalizedMoments PositionDescent
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams
open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits

/-- **The procedures of the candidate entries of a group**: the compiled input expression over the
old entry and the delayed increment, the representative test and the capacity of the old entry,
and the shift and the increment of the delay. -/
structure GroupFront where
  /-- The nodes of the compiled input expression. -/
  ix : List ℕ → ℕ
  /-- Its leaves: the old entry (`false`) and the delayed increment (`true`). -/
  lf : Bool → ℕ
  /-- The primitive of the length of the list before the group. -/
  cap : ℕ
  /-- The representative test of the old entry. -/
  rp : ℕ
  /-- The descent registers of the representative test. -/
  a : DescentIdx
  /-- The reach procedure of the position tests. -/
  reach : ℕ
  /-- The same-position procedure of the position tests. -/
  same : ℕ
  /-- The primitive of the shift of the delay. -/
  sh : ℕ
  /-- The increment procedure. -/
  inc : ℕ

/-- **The bodies and primitives of the candidate entries** in the program `Q`: the root of the
input expression is the candidate entry procedure `X.ce` of the layout `X`, and the old entry
calls the updated entry `X.ue` and the default `X.df` at the previous group. -/
structure GroupFront.Wired (F : GroupFront) (X : GroupProcs) (Q : WithCalls) (pl : ℕ)
    (A : RowArgIdx) (E : GroupArgIdx) : Prop where
  root : F.ix [] = X.ce
  old : Q.body (F.lf false) =
    oldEntryBody E.index E.group A.budget E.signal F.cap F.rp X.ue X.df
  cap : PrimComputes Q F.cap fun M j =>
    CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j
  rp : Q.body F.rp = isRepBody F.a F.reach F.same
  pair : PrimComputes Q F.a.pair Nat.pair
  input : Compiled Q pl F.ix F.lf [] retentionInputExpr
  delay : Q.body (F.lf true) = delayVarBody pl F.inc F.sh A.budget E.group
  sh : PrimComputes Q F.sh fun M j => 3 * dyadicSlack (groups M) j

open Classical in
/-- **The procedure inputs of the step at the group `j`** of the budget `M`, with the base place
`J`, the place factor `κ`, the register width `s`, and the needs `nI` of the increment, `nR` and
`nS` of the position tests and `nr` of the representative test: the registers, the procedures
that do not come from the previous group, and the bounds of the registers. The step reads the
previous group through the place `J + κ * (2 * d)` for the slack `d` of the group, and answers
through `J + κ * d`. -/
structure GroupInputsAt (P : ℕ) [Fact P.Prime] (read : DescriptorRead concreteParams.m)
    (p : EstimatorParams) (N ζBits ηBits c margin M : ℕ) (Q : WithCalls) (w : List Bool)
    (W G pl : ℕ) (Ok : List ℕ → Prop) (Y : RowCallIdx) (A : RowArgIdx) (E : GroupArgIdx)
    (J D : ℕ) (X : GroupProcs) (F : GroupFront) (S : Spec) (κ s L nI nR nS nr j : ℕ) :
    Prop where
  regs : X.Regs Ok Y A E pl L s M j
  rep : RepCallsAt P read p N ζBits ηBits c margin M Q w W G pl Ok Y A E
    (J + κ * (2 * dyadicSlack (groups M) j)) S F.reach F.same nR nS j
  incr : IncrAt P read p N ζBits ηBits c margin M Q w W G pl F.inc Ok Y A E
    (J + κ * (2 * dyadicSlack (groups M) j)) D 0 0 nI j
  rt : TestProc Q w W G pl X.rt (E.At A Ok M j) (fun g =>
    decide (IsRep (candRead P read p N ζBits ηBits c margin Y A j g) (g.getD E.index 0)))
    (J + κ * dyadicSlack (groups M) j) nr
  cand : ∀ g, E.At A Ok M j g → ∀ i ≤ g.getD E.index 0, Nat.pair
      (candCode (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j) i)
      (candCode (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j) i) <
        2 ^ s
  valid : ∀ g, E.At A Ok M j g → (A.call concreteParams.m Y g).task.frame.source ≠
      (A.call concreteParams.m Y g).task.frame.terminal ∧
    (A.call concreteParams.m Y g).task.frame.a ≤ (A.call concreteParams.m Y g).task.frame.t
  bounds : compatibleCapacity concreteParams.K (groups M) j < 2 ^ s ∧
    CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
      descCount concreteParams.m p.walk N (dyadicSlack (groups M) j) < 2 ^ s
  hW : 16 * (2 * s + 1) ≤ W
  hG : L * (2 * s + 1) ≤ G

/-- **The inputs of the step at the group `j`**: the procedure inputs (`GroupInputsAt`), and the
widths, places and needs, with the need constants `α β c₀`, the share `ω` of the margin for the
old entry and the frame width `B`. -/
structure GroupStepAt (P : ℕ) [Fact P.Prime] (read : DescriptorRead concreteParams.m)
    (p : EstimatorParams) (N ζBits ηBits c margin M : ℕ) (Q : WithCalls) (w : List Bool)
    (W G pl : ℕ) (Ok : List ℕ → Prop) (Y : RowCallIdx) (A : RowArgIdx) (E : GroupArgIdx)
    (J D α β c₀ : ℕ) (X : GroupProcs) (F : GroupFront) (S : Spec)
    (κ ω s L B nI nR nS nr j : ℕ) : Prop extends
    GroupInputsAt P read p N ζBits ηBits c margin M Q w W G pl Ok Y A E J D X F S κ s L nI nR nS
      nr j where
  width : J + κ * (2 * dyadicSlack (groups M) j) + 1024 ≤ 2 ^ s
  frame : (J + κ * (2 * dyadicSlack (groups M) j)) / 4 + 24 ≤ B
  hWB : 16 * (2 * B + 1) ≤ W
  place : J + κ * dyadicSlack (groups M) j + (3 * dyadicSlack (groups M) j + 7) + 5 +
    exprNeed entryUpdateExpr + exprNeed defaultQuarterExpr + exprNeed retentionThresholdExpr +
    25 ≤ J + κ * (2 * dyadicSlack (groups M) j)
  cutoffPlace : retentionPlace (c + 4 + margin + 2) 6 ηBits (dyadicSlack (groups M) j) + 1 +
    exprNeed retentionCutoffExpr + 25 ≤ J + κ * (2 * dyadicSlack (groups M) j)
  share : 7 * (2 * s + 1) + 1 + (16 * (2 * s + 1) + 1 + max nR nS) ≤ ω
  needU : updatedNeed D s
      (max ((if j = 0 then 0 else groupNeed α β c₀ M (j - 1)) + ω * dyadicSlack (groups M) j)
        (nI + 3 * (2 * s + 1) + 1) + exprCost D retentionInputExpr)
      (if j = 0 then 0 else groupNeed α β c₀ M (j - 1)) nr
      (retentionPlace (c + 4 + margin + 2) 6 ηBits (dyadicSlack (groups M) j) + 1)
      (dyadicSlack (groups M) j) ≤ groupNeed α β c₀ M j

variable {P : ℕ} [Fact P.Prime] {read : DescriptorRead concreteParams.m} {p : EstimatorParams}
  {N ζBits ηBits c margin M : ℕ} {Q : WithCalls} {w : List Bool} {W G pl : ℕ}
  {Ok : List ℕ → Prop} {Y : RowCallIdx} {A : RowArgIdx} {E : GroupArgIdx} {J D α β c₀ : ℕ}

/-- The default of a group needs at most its updated entry. -/
private theorem defaultNeed_le_updatedNeed (D s b P nr Jc d : ℕ) :
    defaultNeed D s b P d ≤ updatedNeed D s b P nr Jc d := by
  have h₁ := Nat.mul_le_mul_right D (show 3 * d + 3 + 5 ≤ 3 * d + 7 + 5 by omega)
  have h₂ := le_max_right (halfSizeNeed D s b)
    (thresholdNeed D s b P + exprCost D defaultQuarterExpr + 4)
  have h₃ : defaultNeed D s b P d ≤ entryUpdateNeed D s b P d := by
    unfold defaultNeed entryUpdateNeed
    omega
  unfold updatedNeed
  have h₄ := le_max_right (keepNeed D s b P nr Jc) (entryUpdateNeed D s b P d)
  omega

/-- **The step from one group to the next.** At the group `j`, with the updated entry and the
default of the previous group answered through the place `J + κ * (2 * d)`, the candidate entries
(`candEntryAt_of_prev`) and then the default and the updated entry of the group
(`GroupProcs.defaultAt_of_candEntry`, `GroupProcs.updatedEntryAt_of_candEntry`) are answered
through `J + κ * d`, at the need constants `α β c₀`. -/
private theorem GroupStepAt.step {X : GroupProcs} {F : GroupFront} {S : Spec}
    {κ ω s L B nI nR nS nr j : ℕ}
    (h : GroupStepAt P read p N ζBits ηBits c margin M Q w W G pl Ok Y A E J D α β c₀ X F S
      κ ω s L B nI nR nS nr j)
    (hX : X.Wired Q pl A E p N ηBits c margin) (hF : F.Wired X Q pl A E)
    (hD : 8 ≤ D)
    (hprev : 0 < j →
      UpdatedEntryAt P read p N ζBits ηBits c margin M Q w W G pl X.ue Ok Y A E
        (J + κ * (2 * dyadicSlack (groups M) j)) D α β c₀ (j - 1) ∧
      DefaultAt P read p N ζBits ηBits c margin M Q w W G pl X.df Ok Y A E
        (J + κ * (2 * dyadicSlack (groups M) j)) D α β c₀ (j - 1)) :
    UpdatedEntryAt P read p N ζBits ηBits c margin M Q w W G pl X.ue Ok Y A E
        (J + κ * dyadicSlack (groups M) j) D α β c₀ j ∧
      DefaultAt P read p N ζBits ηBits c margin M Q w W G pl X.df Ok Y A E
        (J + κ * dyadicSlack (groups M) j) D α β c₀ j := by
  have hgr := h.regs.scratch E.group (by simp)
  by_cases hne : ∃ g, E.At A Ok M j g
  swap
  · exact ⟨fun g hg => absurd ⟨g, hg⟩ hne, fun g hg => absurd ⟨g, hg⟩ hne⟩
  obtain ⟨g₀, hg₀⟩ := hne
  have hsig : E.signal ≠ E.group := fun he => by
    have h0 := (h.regs.sigWrite g₀ hg₀ 0).2.2.1
    have h1 := (h.regs.sigWrite g₀ hg₀ 1).2.2.1
    rw [he, getD_write_self] at h0 h1
    exact absurd (h0.trans h1.symm) (by decide)
  have hok : ∀ g, E.At A Ok M j g → 0 < j → Ok (write g E.group (j - 1)) := fun g hA _ =>
    hgr.2 g hA.1 _ ((Nat.sub_le j 1).trans_lt
      (hA.2.2.1 ▸ (h.regs.small g hA.1).getD_lt E.group))
  obtain ⟨hb₂, hb₃⟩ := h.bounds
  have hw := h.width
  have hfr := h.frame
  have hB := add_1024_le_two_pow hfr
  have hWB := h.hWB
  have hpl := h.place
  have hcp := h.cutoffPlace
  have hη : ηBits + 10 * dyadicSlack (groups M) j +
      retentionInputExp (c + 4 + margin) (dyadicSlack (groups M) j) < 2 ^ s := by
    simp only [retentionInputExp, retentionPlace] at hcp ⊢
    omega
  have hce := candEntryAt_of_prev (J := J + κ * (2 * dyadicSlack (groups M) j))
    (J' := J + κ * (2 * dyadicSlack (groups M) j) - 10) (B := B) hF.old hF.cap hF.rp hF.pair h.rep
    (fun hj => (hprev hj).1) (fun hj => (hprev hj).2) hok (fun _ _ => (call_write hgr.1).1)
    (fun he => hgr.1 (he ▸ List.mem_cons_self ..)) h.regs.ixGr hsig
    (fun g hA => ⟨h.regs.small g hA.1, h.cand g hA⟩) (by omega) hF.input hF.delay (hF.sh _)
    h.incr h.regs.ixPl h.regs.grPl h.regs.buPl h.regs.sgPl h.regs.pl (by omega) (by omega) h.hW
    h.hG (by omega) (by omega) (by omega) (by omega) h.share
  rw [hF.root] at hce
  have hdf : 0 < j → DefaultAt P read p N ζBits ηBits c margin M Q w W G pl X.df Ok Y A E
      (J + κ * (2 * dyadicSlack (groups M) j) - 10) D α β c₀ (j - 1) :=
    fun hj => DigitProc.le (hprev hj).2 (by omega)
  exact ⟨GroupProcs.updatedEntryAt_of_candEntry hX h.regs hce hdf h.rt h.bounds (by omega) h.hW
      h.hG hD hWB (by omega) (by omega) (by omega) h.needU,
    GroupProcs.defaultAt_of_candEntry hX h.regs hce hdf h.valid ⟨hη, h.bounds⟩ (by omega) h.hW
      h.hG hD hWB (by omega) (by omega) ((defaultNeed_le_updatedNeed ..).trans h.needU)⟩

/-- **All groups of a budget by induction.** If the inputs of the step hold at every group `j` of
the budget `M` (`GroupStepAt`, with needs that may depend on the group), the updated
entry and the default of every group are answered through the place `J + κ * d` of the group. -/
theorem updatedEntry_default_of_steps {X : GroupProcs} {F : GroupFront} {S : Spec}
    {κ ω s L B : ℕ} {nI nR nS nr : ℕ → ℕ}
    (hX : X.Wired Q pl A E p N ηBits c margin) (hF : F.Wired X Q pl A E)
    (hD : 8 ≤ D)
    (hstep : ∀ j < groups M, GroupStepAt P read p N ζBits ηBits c margin M Q w W G pl Ok Y A E
      J D α β c₀ X F S κ ω s L B (nI j) (nR j) (nS j) (nr j) j) :
    ∀ j < groups M,
      UpdatedEntryAt P read p N ζBits ηBits c margin M Q w W G pl X.ue Ok Y A E
          (J + κ * dyadicSlack (groups M) j) D α β c₀ j ∧
        DefaultAt P read p N ζBits ηBits c margin M Q w W G pl X.df Ok Y A E
          (J + κ * dyadicSlack (groups M) j) D α β c₀ j := by
  intro j
  induction j with
  | zero =>
    exact fun hj => (hstep 0 hj).step hX hF hD
      (fun h0 => absurd h0 (lt_irrefl 0))
  | succ k ih =>
    intro hj
    have hk := ih (by omega)
    rw [dyadicSlack_succ hj] at hk
    exact (hstep (k + 1) hj).step hX hF hD fun _ => hk

/-- **The updated entry procedure by induction over the groups.** If the inputs of the step hold
at every group of every budget that some registers of `Ok` hold, the updated entry procedure `X.ue`
meets `UpdatedEntryProc κ`. Other budgets and groups past the last one have no requests. -/
theorem updatedEntryProc_of_steps {X : GroupProcs} {F : GroupFront} {S : Spec} {κ ω : ℕ}
    {s L B : ℕ → ℕ} {nI nR nS nr : ℕ → ℕ → ℕ}
    (hX : X.Wired Q pl A E p N ηBits c margin) (hF : F.Wired X Q pl A E)
    (hD : 8 ≤ D)
    (hstep : ∀ M, (∃ g, Ok g ∧ g.getD A.budget 0 = M) → ∀ j < groups M,
      GroupStepAt P read p N ζBits ηBits c margin M Q w W G pl Ok Y A E J D α β c₀ X F S κ ω
        (s M) (L M) (B M) (nI M j) (nR M j) (nS M j) (nr M j) j) :
    UpdatedEntryProc P read p N ζBits ηBits c margin Q w W G pl X.ue Ok Y A E J D α β c₀
      κ := by
  intro M j g hg
  exact (updatedEntry_default_of_steps hX hF hD (hstep M ⟨g, hg.1, hg.2.1⟩) j hg.2.2.2).1 g hg

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
