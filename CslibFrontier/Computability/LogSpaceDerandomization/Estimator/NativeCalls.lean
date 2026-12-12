/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ForwardTerminal
-- The row bound unfolds the stack's parameters and rank, which `ForwardTerminal` does not expose.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ForwardTerminal

/-!
# Controller runs and probe admissions of the native arithmetic stack

Clients of the scored stack (`scoredTerminalShared_contour_graph_calls`) take a meaning `X` of
their arithmetic stack together with two kinds of premises: every occurring controller call has a
run under the replies that `X` records, and the stack's ordinal retention probes are legal for `X`
and need at most a multiple of the row clock. This file proves both for the native arithmetic
stack over the forward stack, `systemWithNativeOperands (ForwardTerminal.system …)`.

## Main results

* `ContributionStack.systemWithNativeOperands_controller_runsTo`: every controller of the native
  arithmetic stack over the forward stack has a run under the replies of any meaning. Its
  controllers are finite scripts, so no hypothesis on the meaning is needed.
* `ContributionStack.systemMeaning_keepProbe`: under the call semantics `systemMeaning`, a
  retention probe of an ordinal scan below a row entry is legal and needs at most a fixed multiple
  of the row clock, once the meaning's capacity covers that multiple.
* `ContributionStack.systemMeaning_rowOutputLeaf` and `ContributionStack.systemMeaning_idle`: the
  same for the reads of the exposure test, the clamped coordinates and padded rank of a retained
  ordinal (with the factor growing linearly in the digit limit) and the signed zero no-op.

The admission lemmas are stated for the shared evaluator `system` with any operand reader. A
client of the native stack rewrites it to `system` with `systemWithNativeOperands_eq_system`,
which also transports the reader's state invariant.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.ContributionStack

open Cslib.Complexity Turing.MultiTapeTM Cslib.Catalytic Cslib.StreamArithmetic Cslib.Encoding

variable {α : Type} {encA : α ↪ List Bool} (F : PairedTimeLayerFamily encA)
  (m l K N b ηBits rounds : ℕ) (p : EstimatorParams) (widths : α → VertexWidths)
  (hw : ComputableInSpace widths encA encVertexWidths fun a => Nat.log2 (encA a).length)
  (hwidth : (fun a => (widths a).size) ≼ fun a => Nat.log2 (encA a).length)
  (init : α → Context m)
  (hinit : ComputableInSpace init encA encContext fun a => Nat.log2 (encA a).length)
  (depth : ℕ) (hN : 0 < N) (hdepth : 20 + 8 * rounds ≤ depth)
  (henv : ∀ a, (init a).ValidEnvironment) (hgroup : ∀ a, (init a).ValidGroup)
  (hkind : ∀ a, ∀ r ∈ (init a).row, r.task.kind.depth rounds ≤ depth)
  (read : (Invocation m K × ℕ × VertexMemory) × α → Reply K × ℕ × VertexMemory)
  (hread : ComputableInSpace read (encPair (encReadRegisters m K) encA)
    (encPair (encReply K) encState)
    fun x => (encReadRegisters m K x.1).length + Nat.log2 (encA x.2).length)
  {readOperand : (Parameters m K × ℕ × VertexMemory) × α → Reply K × ℕ × VertexMemory}
  {hoperand : ComputableInSpace readOperand (encPair (encOperandRegisters m K) encA)
    (encPair (encReply K) encState)
    fun x => (encOperandRegisters m K x.1).length + Nat.log2 (encA x.2).length}

local notation "P" =>
  ForwardTerminal.system m l K N b ηBits rounds p encA F widths hw hwidth init hinit depth
    hN hdepth henv hgroup hkind read hread

/-- **Every controller of the native arithmetic stack has a run** under the replies that any
meaning records, when the native stack is built over the forward stack. The native stack is an
instance of the shared arithmetic evaluator (`systemWithNativeOperands_eq_system`), whose
controllers are finite scripts (`system_controller_runsTo`). This is the controller premise of
`ProcSystem.Meaning.calls` and of the scored stack's contour runs. -/
theorem systemWithNativeOperands_controller_runsTo
    (rate walk ζBits margin scale b' ηBits' : ℕ) (limit : α → ℕ)
    (hlimit : ComputableInSpace limit encA encNat fun a => Nat.log2 (encA a).length)
    (hlimitSize : limit ≼ fun a => Nat.log2 (encA a).length)
    (readValue : (Parameters m K × ℕ × VertexMemory) × α → Dig × ℕ × VertexMemory)
    (hvalue : ComputableInSpace readValue (encPair (encOperandRegisters m K) encA)
      (encPair encDig encState)
      fun x => (encOperandRegisters m K x.1).length + Nat.log2 (encA x.2).length)
    (a : α) :
    let sys := systemWithNativeOperands (P) F l N rate walk ζBits margin scale b' ηBits' limit
      hlimit hlimitSize readValue hvalue
    ∀ X : sys.Meaning a, ∀ i, X.Occurs i → ∀ k, X.kind i = some k → ∀ s, X.Inv s → ∃ t,
      (sys.proc k).RunsTo i (fun q => X.value (X.step i q)) ((sys.proc k).start i, none) s t := by
  obtain ⟨reader, hreader, native, -⟩ := systemWithNativeOperands_eq_system (P) F l N rate walk
    ζBits margin scale b' ηBits' limit hlimit hlimitSize readValue hvalue
  intro sys
  rw [show sys = _ from native]
  exact system_controller_runsTo F m l K N b ηBits rounds p widths hw hwidth init hinit depth hN
    hdepth henv hgroup hkind read hread rate a

/-- **A retention probe of an ordinal scan is admitted by the call semantics.** Below the group
frame of an ordinal request `addr` on a stack whose row entry reconstructs the row `r`, the
retention probe of every scanned candidate (or of the default) is legal for `systemMeaning` and
needs at most `B * (r.query.budget + 1)`, once the meaning's capacity covers that bound. The
factor `B` depends only on the stack, not on the input, the invariant or the row. -/
theorem systemMeaning_keepProbe (rate : ℕ) :
    let sys := system (P) l N rate readOperand hoperand
    let meaning := systemMeaning F m l K N b ηBits rounds p widths hw hwidth init hinit depth hN
      hdepth henv hgroup hkind read hread (hoperand := hoperand) rate
    ∃ B, ∀ (a : α) (Inv : ℕ × VertexMemory → Prop) (capacity live : ℕ)
      (hlive : ∀ s, Inv s → (encState s).length ≤ live)
      (hforward : ∀ (i : Invocation m K) s, i.base.ValidGroup → (P).kind i.request = none →
        Inv s → Inv ((P).leaf (((i.request, i.waiting.map fun q => (q, none)), s), a)).2)
      (hoperandInv : ∀ (i : Parameters m K) s, i.forward.base.ValidGroup → Inv s →
        Inv (readOperand ((i, s), a)).2)
      (waiting : List sys.Frame) (r : Row m) (addr : TerminalFrame.OrdinalRequest)
      (index : Option ℕ),
      let X := (meaning.2 a Inv capacity live hlive hforward hoperandInv).val
      let owner := (sys.par ((.inl (.inl (.row .enter)), waiting), a)).context
      let group := addr.replay r.query
      let child := sys.par ((keepProbe index, (.inl (.inl (.ordinalGroup addr)), none) :: waiting),
        a)
      owner.row = some r → r.query.producingGroup < groups r.query.budget →
      addr.lag ≤ r.query.producingGroup →
      (index.elim True fun i =>
        i < descriptorCandidateCount m l K N (groups group.budget) group.producingGroup) →
      B * (r.query.budget + 1) ≤ capacity →
      X.Legal child ∧ X.need child ≤ B * (r.query.budget + 1) := by
  intro sys meaning
  obtain ⟨B, entry⟩ := system_ordinalKeepProbe_entry F m l K N b ηBits rounds p widths hw hwidth
    init hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand) rate meaning.1
  refine ⟨B, ?_⟩
  intro a Inv capacity live hlive hforward hoperandInv waiting r addr index X owner group child
    hrow hgroupRow hlag hindex hcapacity
  obtain ⟨_, needEq, -, -, legal⟩ :=
    (meaning.2 a Inv capacity live hlive hforward hoperandInv).property
  obtain ⟨valid, agrees, cost⟩ := entry a waiting r addr index hrow hgroupRow hlag hindex
  refine ⟨(legal child).2 ⟨valid, cost.trans hcapacity, agrees⟩, ?_⟩
  rw [needEq]
  exact cost

/-- **The numeric leaves of a row's output are admitted by the call semantics.** On a stack whose
row entry reconstructs the row `r`, the leaf read `rowOutputLeafRoute ordinal input j` of a
retained ordinal (a clamped coordinate or the padded rank, as read by the exposure test) at a digit
place `j ≤ limit` is legal for `systemMeaning` and needs at most
`B * (limit + 1) * (r.query.budget + 1)`, once the meaning's capacity covers that bound. The
factor `B` depends only on the stack. -/
theorem systemMeaning_rowOutputLeaf (rate : ℕ) :
    let sys := system (P) l N rate readOperand hoperand
    let meaning := systemMeaning F m l K N b ηBits rounds p widths hw hwidth init hinit depth hN
      hdepth henv hgroup hkind read hread (hoperand := hoperand) rate
    ∃ B, ∀ (a : α) (Inv : ℕ × VertexMemory → Prop) (capacity live : ℕ)
      (hlive : ∀ s, Inv s → (encState s).length ≤ live)
      (hforward : ∀ (i : Invocation m K) s, i.base.ValidGroup → (P).kind i.request = none →
        Inv s → Inv ((P).leaf (((i.request, i.waiting.map fun q => (q, none)), s), a)).2)
      (hoperandInv : ∀ (i : Parameters m K) s, i.forward.base.ValidGroup → Inv s →
        Inv (readOperand ((i, s), a)).2)
      (waiting : List sys.Frame) (r : Row m) (ordinal : ℕ) (input : RowOutputInput)
      (j limit : ℕ),
      let X := (meaning.2 a Inv capacity live hlive hforward hoperandInv).val
      let owner := (sys.par ((.inl (.inl (.row .enter)), waiting), a)).context
      let child := sys.par ((rowOutputLeafRoute ordinal input j, waiting), a)
      owner.row = some r → r.query.producingGroup < groups r.query.budget →
      ordinal < NormalizedMoments.compatibleCapacity K 1 0 → j ≤ limit →
      B * (limit + 1) * (r.query.budget + 1) ≤ capacity →
      X.Legal child ∧ X.need child ≤ B * (limit + 1) * (r.query.budget + 1) := by
  intro sys meaning
  refine ⟨4 * NormalizedMoments.compatibleCapacity K 1 0 + 8 * Nat.card RawRowReadKind +
    4 * Nat.card RowReadKind + 4098 * meaning.1 + 100, ?_⟩
  intro a Inv capacity live hlive hforward hoperandInv waiting r ordinal input j limit X owner
    child hrow hgroupRow hordinal hj hcapacity
  obtain ⟨_, needEq, -, -, legal⟩ :=
    (meaning.2 a Inv capacity live hlive hforward hoperandInv).property
  let root := sys.par ((finalRankRoute false 0, waiting), a)
  have rootRow : root.forward.context.row = some r := by
    rw [← hrow]
    exact congrArg Context.row (system_finalRank_owner F m l K N b ηBits rounds p widths hw hwidth
      init hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand) rate a false 0
      waiting)
  obtain ⟨valid, agrees, cost⟩ := system_rowOutputLeaf_entry F m l K N b ηBits rounds p widths hw
    hwidth init hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand) rate a
    ordinal limit meaning.1 r input j hj waiting rootRow hgroupRow
  have rankBound : root.rank ≤ 4098 * (r.query.budget + 1) := by
    have hbase : root.forward.base.row = some r := rootRow
    unfold Parameters.rank Context.rankAt
    rw [hbase]
    simp only [Option.elim_some, dite_eq_left hgroupRow, RowCallLevel.rank]
    exact Nat.sub_le _ _
  -- The leaf budget is linear in the ordinal's and the limit's lengths and in the row rank.
  have arith : ∀ ol ll rk C x y n u : ℕ, ol ≤ n → ll ≤ limit →
      rk ≤ 4098 * (r.query.budget + 1) → u = (limit + 1) * (r.query.budget + 1) →
      2 * (2 * ol + ll + 4 * x + 2 * y + 16) + C * rk + 66 * limit ≤
        (4 * n + 8 * x + 4 * y + 4098 * C + 100) * u := by
    intro ol ll rk C x y n u hol hll hrk hu
    have one : 1 ≤ u := hu ▸ Nat.one_le_iff_ne_zero.mpr (by positivity)
    have lim : limit + 1 ≤ u := hu ▸ Nat.le_mul_of_pos_right _ (by omega)
    have bud : r.query.budget + 1 ≤ u := hu ▸ Nat.le_mul_of_pos_left _ (by omega)
    have rank := Nat.mul_le_mul_left C (hrk.trans (Nat.mul_le_mul_left 4098 bud))
    nlinarith
  have fit : rowOutputLeafBudget ordinal limit root.rank meaning.1 ≤
      (4 * NormalizedMoments.compatibleCapacity K 1 0 + 8 * Nat.card RawRowReadKind +
        4 * Nat.card RowReadKind + 4098 * meaning.1 + 100) * (limit + 1) *
          (r.query.budget + 1) := by
    unfold rowOutputLeafBudget
    rw [Nat.mul_assoc]
    exact arith (encNat ordinal).length (encNat limit).length root.rank meaning.1
      (Nat.card RawRowReadKind) (Nat.card RowReadKind) (NormalizedMoments.compatibleCapacity K 1 0)
      _ ((length_encNat_le_self ordinal).trans hordinal.le) (length_encNat_le_self limit)
      rankBound rfl
  have bound := cost.trans fit
  refine ⟨(legal child).2 ⟨valid, bound.trans hcapacity, agrees⟩, ?_⟩
  rw [needEq]
  exact bound

/-- **The arithmetic no-op is admitted by the call semantics.** On a stack whose row entry
reconstructs the row `r`, the idle route `.inl (.inr none)` (the signed zero leaf read by the
exposure test) is legal for `systemMeaning` and needs at most `B * (r.query.budget + 1)`, once
the meaning's capacity covers that bound. The factor `B` depends only on the stack. -/
theorem systemMeaning_idle (rate : ℕ) :
    let sys := system (P) l N rate readOperand hoperand
    let meaning := systemMeaning F m l K N b ηBits rounds p widths hw hwidth init hinit depth hN
      hdepth henv hgroup hkind read hread (hoperand := hoperand) rate
    ∃ B, ∀ (a : α) (Inv : ℕ × VertexMemory → Prop) (capacity live : ℕ)
      (hlive : ∀ s, Inv s → (encState s).length ≤ live)
      (hforward : ∀ (i : Invocation m K) s, i.base.ValidGroup → (P).kind i.request = none →
        Inv s → Inv ((P).leaf (((i.request, i.waiting.map fun q => (q, none)), s), a)).2)
      (hoperandInv : ∀ (i : Parameters m K) s, i.forward.base.ValidGroup → Inv s →
        Inv (readOperand ((i, s), a)).2)
      (waiting : List sys.Frame) (r : Row m),
      let X := (meaning.2 a Inv capacity live hlive hforward hoperandInv).val
      let owner := (sys.par ((.inl (.inl (.row .enter)), waiting), a)).context
      let child := sys.par ((.inl (.inr none), waiting), a)
      owner.row = some r → r.query.producingGroup < groups r.query.budget →
      B * (r.query.budget + 1) ≤ capacity →
      X.Legal child ∧ X.need child ≤ B * (r.query.budget + 1) := by
  intro sys meaning
  refine ⟨2 * (encRoute K (.inl (.inr none))).length + 4098 * meaning.1, ?_⟩
  intro a Inv capacity live hlive hforward hoperandInv waiting r X owner child hrow hgroupRow
    hcapacity
  obtain ⟨_, needEq, -, -, legal⟩ :=
    (meaning.2 a Inv capacity live hlive hforward hoperandInv).property
  -- The no-op replays no request, so its forward invocation is the row entry's.
  have hbase : child.forward.base.row = some r := hrow
  have valid : child.forward.base.ValidGroup := (Context.validGroup_iff_of_row hbase).2 hgroupRow
  have rankBound : child.rank ≤ 4098 * (r.query.budget + 1) := by
    unfold Parameters.rank Context.rankAt
    rw [hbase]
    simp only [Option.elim_some, dite_eq_left hgroupRow, RowCallLevel.rank]
    exact Nat.sub_le _ _
  have cost : child.need meaning.1 ≤
      (2 * (encRoute K (.inl (.inr none))).length + 4098 * meaning.1) * (r.query.budget + 1) := by
    have precision : child.precision = 0 := rfl
    change 2 * (encRoute K (.inl (.inr none))).length + meaning.1 * child.rank +
      66 * child.precision ≤ _
    rw [precision, Nat.mul_zero, Nat.add_zero, Nat.add_mul, Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
      ((Nat.mul_le_mul_left _ rankBound).trans_eq (by ring))
  have agrees (q : Request K) (h : child.current = .inl (.inl q)) : child.forward.request = q := by
    cases h
  refine ⟨(legal child).2 ⟨valid, cost.trans hcapacity, agrees⟩, ?_⟩
  rw [needEq]
  exact cost

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.ContributionStack
