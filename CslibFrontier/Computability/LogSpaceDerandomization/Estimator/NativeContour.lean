/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.NativeCalls
-- The row scope unfolds the forward stack's reconstruction, which `ForwardTerminal` keeps private.
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ForwardTerminal

/-!
# Row scopes of the native arithmetic stack

The scored stack's contour runs (`scoredTerminalShared_contour_graph_calls`) admit the retention
probes and exposure reads of its arithmetic stack below the row that the stack's history replays.
The admission lemmas of `NativeCalls` ask that this row's group lies in range and that the
meaning's capacity covers a multiple of the row's clock. For the native arithmetic stack over the
forward stack, `systemWithNativeOperands (ForwardTerminal.system …)`, both follow from the initial
row: every replay step keeps the group in range (`Context.validGroup_step`) and does not increase
the clock (`Context.rowBudget_step_le`). So one capacity, a multiple of the initial clock, covers
every row the stack reaches, and the group premise is dropped.

## Main results

* `ForwardTerminal.Invocation.context_validGroup_reconstruct`: a reconstructed invocation's row
  scope keeps its group in range when the initial row does.
* `ContributionStack.systemWithNativeOperands_context_validGroup` and
  `ContributionStack.systemWithNativeOperands_context_budget_le`: the row scope of every frame of
  the native stack keeps its group in range, and its clock is at most the initial clock.
* `ContributionStack.systemWithNativeOperands_ordinalGroup_context`: the active ordinal-group
  request applies its group offset to the row entry's scope (the `activeGroup` premise of
  `scoredTerminalShared_contour_graph_calls`).
* `ContributionStack.systemMeaning_keepProbe_of_clock`: the admission of retention probes with the
  group premise discharged and the capacity taken as a multiple of the initial clock.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal

open Cslib.Complexity Turing.MultiTapeTM

/-- **A reconstructed invocation's row scope keeps its group in range** when the initial row does:
every replay step preserves the group invariant, and so does resolving a comparison side. -/
theorem Invocation.context_validGroup_reconstruct {α : Type} (p : EstimatorParams) (rounds : ℕ)
    {m l K N b ηBits : ℕ} (init : α → Context m) (stack : Stack m l K N b ηBits) (a : α)
    (hgroup : (init a).ValidGroup) :
    (Invocation.reconstruct p rounds init (stack, a)).context.ValidGroup := by
  obtain ⟨q, waiting⟩ := stack
  let i := Invocation.reconstruct p rounds init ((q, waiting), a)
  have hbase : i.base.ValidGroup := by
    change (ProcSystem.reconstruct init (fun c q => c.step p rounds N q)
      ((q, waiting), a)).ValidGroup
    induction waiting generalizing q with
    | nil => exact (init a).validGroup_step p rounds N q hgroup
    | cons f waiting ih =>
      rw [ProcSystem.reconstruct_cons]
      exact Context.validGroup_step p rounds N _ q (ih f.1)
  have kept (q : Option ℕ ⊕ (ℕ ⊕ ℕ)) : (i.base.replayKept q).ValidGroup := by
    intro r hr
    obtain ⟨old, hold, hnew⟩ := Option.mem_bind_iff.mp hr
    change old.kept q = some r at hnew
    unfold Row.kept at hnew
    split at hnew
    · cases hnew
    · cases hnew
      simpa only [keptMotionContext_budget] using
        (keptMotionContext_group_le old.query q).trans_lt (hbase old hold)
  change i.context.ValidGroup
  unfold Invocation.context
  split
  · exact hbase
  · split
    · intro r hr
      simp at hr
    · exact kept _

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal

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

/-- **Every row scope of the arithmetic stack over the forward stack keeps its group in range.**
The scope is that of the forward invocation reconstructed from the initial row, whose group is in
range. -/
theorem system_context_validGroup (rate : ℕ) (a : α) :
    let sys := system (P) l N rate readOperand hoperand
    ∀ (route : Route K) (waiting : List sys.Frame),
      (sys.par ((route, waiting), a)).context.ValidGroup := by
  intro sys route waiting
  exact Invocation.context_validGroup_reconstruct p rounds init _ a (hgroup a)

/-- **Every row scope of the arithmetic stack over the forward stack has at most the initial
clock.** Replay steps do not increase the clock. -/
theorem system_context_budget_le (rate : ℕ) (a : α) :
    let sys := system (P) l N rate readOperand hoperand
    ∀ (route : Route K) (waiting : List sys.Frame),
      (sys.par ((route, waiting), a)).context.rowBudget ≤ (init a).rowBudget := by
  intro sys route waiting
  exact Invocation.context_budget_le_initial p rounds init _ a

/-- A row present in a scope of the arithmetic stack over the forward stack has its group in
range and at most the initial clock. -/
theorem system_context_row (rate : ℕ) (a : α) :
    let sys := system (P) l N rate readOperand hoperand
    ∀ (route : Route K) (waiting : List sys.Frame) {r : Row m},
      (sys.par ((route, waiting), a)).context.row = some r →
      r.query.producingGroup < groups r.query.budget ∧ r.query.budget ≤ (init a).rowBudget := by
  intro sys route waiting r hrow
  exact ⟨(Context.validGroup_iff_of_row hrow).1 (system_context_validGroup F m l K N b ηBits rounds
      p widths hw hwidth init hinit depth hN hdepth henv hgroup hkind read hread
      (hoperand := hoperand) rate a route waiting),
    Context.rowBudget_eq hrow ▸ system_context_budget_le F m l K N b ηBits rounds p widths hw
      hwidth init hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand) rate a
      route waiting⟩

/-- **The active ordinal group of the native arithmetic stack** applies its group offset and
candidate to the row entry's scope. This is the `activeGroup` premise of
`scoredTerminalShared_contour_graph_calls` for the native stack over the forward stack. -/
theorem systemWithNativeOperands_ordinalGroup_context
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
    ∀ (address : TerminalFrame.OrdinalRequest) (waiting : List sys.Frame),
      Parameters.context (sys.par ((.inl (.inl (.ordinalGroup address)), waiting), a)) =
        address.groupContext
          (Parameters.context (sys.par ((.inl (.inl (.row .enter)), waiting), a))) := by
  intro sys address waiting
  rfl

/-- **Retention probes are admitted at a capacity proportional to the initial clock.** This is
`systemMeaning_keepProbe` on the stack over the forward stack, whose row scopes keep their groups
in range and have at most the initial clock: one capacity `B * ((init a).rowBudget + 1)` covers
the probes below every row the stack reaches. -/
theorem systemMeaning_keepProbe_of_clock (rate : ℕ) :
    let sys := system (P) l N rate readOperand hoperand
    let meaning := systemMeaning F m l K N b ηBits rounds p widths hw hwidth init hinit depth hN
      hdepth henv hgroup hkind read hread (hoperand := hoperand) rate
    ∃ B, ∀ (a : α) (Inv : ℕ × VertexMemory → Prop) (capacity live : ℕ)
      (hlive : ∀ s, Inv s → (encState s).length ≤ live)
      (hforward : ∀ (i : Invocation m K) s, i.base.ValidGroup → (P).kind i.request = none →
        Inv s → Inv ((P).leaf (((i.request, i.waiting.map fun q => (q, none)), s), a)).2)
      (hoperandInv : ∀ (i : Parameters m K) s, i.forward.base.ValidGroup → Inv s →
        Inv (readOperand ((i, s), a)).2),
      B * ((init a).rowBudget + 1) ≤ capacity →
      ∀ (waiting : List sys.Frame) (r : Row m) (addr : TerminalFrame.OrdinalRequest)
        (index : Option ℕ),
      let X := (meaning.2 a Inv capacity live hlive hforward hoperandInv).val
      let owner := (sys.par ((.inl (.inl (.row .enter)), waiting), a)).context
      let group := addr.replay r.query
      let child := sys.par ((keepProbe index, (.inl (.inl (.ordinalGroup addr)), none) :: waiting),
        a)
      owner.row = some r → addr.lag ≤ r.query.producingGroup →
      (index.elim True fun i =>
        i < descriptorCandidateCount m l K N (groups group.budget) group.producingGroup) →
      X.Legal child ∧ X.need child ≤ B * (r.query.budget + 1) := by
  intro sys meaning
  obtain ⟨B, probe⟩ := systemMeaning_keepProbe F m l K N b ηBits rounds p widths hw hwidth init
    hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand) rate
  refine ⟨B, ?_⟩
  intro a Inv capacity live hlive hforward hoperandInv hcapacity waiting r addr index X owner
    group child hrow hlag hindex
  obtain ⟨valid, clock⟩ := system_context_row F m l K N b ηBits rounds p widths hw hwidth init
    hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand) rate a _ waiting hrow
  exact probe a Inv capacity live hlive hforward hoperandInv waiting r addr index hrow valid hlag
    hindex ((Nat.mul_le_mul_left B (Nat.succ_le_succ clock)).trans hcapacity)

/-- **The exposure test's numeric leaves are admitted at a capacity proportional to the initial
clock.** This is `systemMeaning_rowOutputLeaf` with the group premise discharged and one capacity
`B * (limit + 1) * ((init a).rowBudget + 1)` for every row the stack reaches. -/
theorem systemMeaning_rowOutputLeaf_of_clock (rate : ℕ) :
    let sys := system (P) l N rate readOperand hoperand
    let meaning := systemMeaning F m l K N b ηBits rounds p widths hw hwidth init hinit depth hN
      hdepth henv hgroup hkind read hread (hoperand := hoperand) rate
    ∃ B, ∀ (a : α) (Inv : ℕ × VertexMemory → Prop) (capacity live : ℕ)
      (hlive : ∀ s, Inv s → (encState s).length ≤ live)
      (hforward : ∀ (i : Invocation m K) s, i.base.ValidGroup → (P).kind i.request = none →
        Inv s → Inv ((P).leaf (((i.request, i.waiting.map fun q => (q, none)), s), a)).2)
      (hoperandInv : ∀ (i : Parameters m K) s, i.forward.base.ValidGroup → Inv s →
        Inv (readOperand ((i, s), a)).2) (limit : ℕ),
      B * (limit + 1) * ((init a).rowBudget + 1) ≤ capacity →
      ∀ (waiting : List sys.Frame) (r : Row m) (ordinal : ℕ) (input : RowOutputInput) (j : ℕ),
      let X := (meaning.2 a Inv capacity live hlive hforward hoperandInv).val
      let owner := (sys.par ((.inl (.inl (.row .enter)), waiting), a)).context
      let child := sys.par ((rowOutputLeafRoute ordinal input j, waiting), a)
      owner.row = some r → ordinal < NormalizedMoments.compatibleCapacity K 1 0 → j ≤ limit →
      X.Legal child ∧ X.need child ≤ B * (limit + 1) * (r.query.budget + 1) := by
  intro sys meaning
  obtain ⟨B, leaf⟩ := systemMeaning_rowOutputLeaf F m l K N b ηBits rounds p widths hw hwidth
    init hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand) rate
  refine ⟨B, ?_⟩
  intro a Inv capacity live hlive hforward hoperandInv limit hcapacity waiting r ordinal input j X
    owner child hrow hordinal hj
  obtain ⟨valid, clock⟩ := system_context_row F m l K N b ηBits rounds p widths hw hwidth init
    hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand) rate a _ waiting hrow
  exact leaf a Inv capacity live hlive hforward hoperandInv waiting r ordinal input j limit hrow
    valid hordinal hj ((Nat.mul_le_mul_left _ (Nat.succ_le_succ clock)).trans hcapacity)

/-- **The arithmetic no-op is admitted at a capacity proportional to the initial clock.** This is
`systemMeaning_idle` with the group premise discharged and one capacity
`B * ((init a).rowBudget + 1)` for every row the stack reaches. -/
theorem systemMeaning_idle_of_clock (rate : ℕ) :
    let sys := system (P) l N rate readOperand hoperand
    let meaning := systemMeaning F m l K N b ηBits rounds p widths hw hwidth init hinit depth hN
      hdepth henv hgroup hkind read hread (hoperand := hoperand) rate
    ∃ B, ∀ (a : α) (Inv : ℕ × VertexMemory → Prop) (capacity live : ℕ)
      (hlive : ∀ s, Inv s → (encState s).length ≤ live)
      (hforward : ∀ (i : Invocation m K) s, i.base.ValidGroup → (P).kind i.request = none →
        Inv s → Inv ((P).leaf (((i.request, i.waiting.map fun q => (q, none)), s), a)).2)
      (hoperandInv : ∀ (i : Parameters m K) s, i.forward.base.ValidGroup → Inv s →
        Inv (readOperand ((i, s), a)).2),
      B * ((init a).rowBudget + 1) ≤ capacity →
      ∀ (waiting : List sys.Frame) (r : Row m),
      let X := (meaning.2 a Inv capacity live hlive hforward hoperandInv).val
      let owner := (sys.par ((.inl (.inl (.row .enter)), waiting), a)).context
      let child := sys.par ((.inl (.inr none), waiting), a)
      owner.row = some r → X.Legal child ∧ X.need child ≤ B * (r.query.budget + 1) := by
  intro sys meaning
  obtain ⟨B, idle⟩ := systemMeaning_idle F m l K N b ηBits rounds p widths hw hwidth init hinit
    depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand) rate
  refine ⟨B, ?_⟩
  intro a Inv capacity live hlive hforward hoperandInv hcapacity waiting r X owner child hrow
  obtain ⟨valid, clock⟩ := system_context_row F m l K N b ηBits rounds p widths hw hwidth init
    hinit depth hN hdepth henv hgroup hkind read hread (hoperand := hoperand) rate a _ waiting hrow
  exact idle a Inv capacity live hlive hforward hoperandInv waiting r hrow valid
    ((Nat.mul_le_mul_left B (Nat.succ_le_succ clock)).trans hcapacity)

end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal.ContributionStack
