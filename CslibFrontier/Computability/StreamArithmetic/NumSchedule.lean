/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.StreamArithmetic.NumProc
public import CslibFrontier.Computability.StreamArithmetic.RelativeRequest
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcSystemEval
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FoldRight
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Requests of a fixed numeric expression

A numeric node's two local operand slots name nodes of the enclosing expression. The
procedure tags each operand request with its destination. The slot determines how the
caller reconstructs the outer digit place of a reciprocal.

## Main definitions

* `Cslib.StreamArithmetic.NumExpr.OperandCall`: a node, slot and requested digit place.
* `Cslib.StreamArithmetic.NumExpr.ScheduledNode.proc`: the arithmetic procedure with these
  requests.
* `Cslib.StreamArithmetic.NumExpr.ScheduleContext`: the node and places reconstructed above
  the waiting frames, with a cap for the unary places required by the procedures.
* `Cslib.StreamArithmetic.NumExpr.system`: the procedures and leaf reads on one stack.

## Main results

* `Cslib.StreamArithmetic.NumExpr.ScheduledNode.run_proc`: the tagged requests give the
  same run as the numeric expression, including the final state.
* `Cslib.StreamArithmetic.NumExpr.ScheduledNode.saves_some`: each saved frame is
  paid by the caller's clock and its request goes to a shallower node.
* `Cslib.StreamArithmetic.NumExpr.ScheduleContext.length_step_le`: the reconstruction step
  adds length proportional to the request.
* `Cslib.StreamArithmetic.NumExpr.ScheduleContext.saved_call_charge`: the local frame and
  outgoing request fit in a linear function of the unary cap.
* `Cslib.StreamArithmetic.NumExpr.computableInSpace_run`: the bounded stack computes the
  stateful result of a fixed expression with certified operand readers.
-/

public section

namespace Cslib.StreamArithmetic.NumExpr

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.SignedDigitStream

variable {ι : Type} {e : NumExpr ι}

/-- A node of the expression being evaluated. -/
abbrev ScheduledNode (e : NumExpr ι) := {n : NumNode ι // n ∈ e.nodes}

instance (e : NumExpr ι) : Finite e.ScheduledNode := e.finite_nodes.to_subtype

/-- A request for an operand of the current numeric node. -/
structure OperandCall (e : NumExpr ι) where
  /-- The node that supplies the answer. -/
  node : e.ScheduledNode
  /-- The slot of this operand at the caller. -/
  slot : Bool
  /-- The requested digit place. -/
  place : ℕ

noncomputable section

/-- Frame the finite destination node, slot bit and binary digit place in that order. -/
enc_structure encOperandCall (e : NumExpr ι) : OperandCall e logspace where
  node : (encFinite (ScheduledNode e)), slot : encBool, place : encNat

/-- An absent request or the framed operand call. -/
abbrev encScheduledRequest (e : NumExpr ι) := encOption (encOperandCall e)

end

/-- Interpret this request above the caller's node and digit places. -/
@[expose] def OperandCall.context (q : e.OperandCall) (caller : NumCtx ι) : NumCtx ι :=
  ⟨q.node.val, q.place, caller.node.outer q.slot caller.place caller.outer⟩

namespace ScheduledNode

private def child (n : e.ScheduledNode) (slot : Bool) : Option e.ScheduledNode :=
  (n.val.child slot).pmap (fun m hm => ⟨m, hm⟩) fun _ hm => child_mem_nodes n.property hm

private def route (n : e.ScheduledNode) : Option (Bool × ℕ) → Option e.OperandCall
  | none => none
  | some (slot, place) => (n.child slot).map fun m => ⟨m, slot, place⟩

private theorem budget_route (n : e.ScheduledNode) :
    ComputableInSpace (fun p : (ℕ × ℕ) × Option (Bool × ℕ) => n.route p.2)
      (encPair encNumPar encNumReq) (encScheduledRequest e) fun p =>
        (encPair encNumPar encNumReq p).length := by
  have hp := snd encNumPar (encPair encBool encNat)
  have branch (b : Bool) : ComputableInSpace
      (fun p : (ℕ × ℕ) × (Bool × ℕ) => (n.child b).map fun m => (⟨m, b, p.2.2⟩ : e.OperandCall))
      (encPair encNumPar (encPair encBool encNat)) (encScheduledRequest e)
      fun p => (encPair encNumPar (encPair encBool encNat) p).length := by
    cases h : n.child b with
    | none => exact budget_const none
    | some m =>
      exact budget_optionSome
        (encOperandCall_mk_budget e (budget_const m) (budget_const b) hp.snd')
  have present := (budget_ite hp.fst' (branch true) (branch false)).of_enc_eq
    (g := fun p : (ℕ × ℕ) × (Bool × ℕ) => n.route (some p.2)) (fun p => by
      rcases p with ⟨_, b, j⟩
      cases b <;> rfl)
  refine (optionElimSnd (f := fun _ => none) (budget_const none) present).of_enc_eq ?_
  rintro ⟨_, _ | _⟩ <;> rfl

/-- The node's procedure, with its local operand requests routed to their destination nodes. -/
noncomputable def proc (n : e.ScheduledNode) :
    Proc encNumPar (encScheduledRequest e) encDig encDig :=
  n.val.proc.mapAsk (fun p => n.route p.2) (budget_route n)

/-- Answer a routed request by evaluating its node above the caller's digit places. -/
@[expose] noncomputable def answer {S : Type} (n : e.ScheduledNode) (t k : ℕ)
    (read : ι → ℕ → S → Dig × S) (q : Option e.OperandCall) (s : S) : Dig × S :=
  match q with
  | none => (zeroDig, s)
  | some r => NumCtx.run read (r.context ⟨n.val, t, k⟩) s

/-- The scheduled procedure realizes the recursive digit run at a non-leaf node. The
destinations identify the same children and reconstruct their outer places from the caller. -/
theorem run_proc {S : Type} (n : e.ScheduledNode) (hleaf : n.val.leaf? = none)
    (t k : ℕ) (read : ι → ℕ → S → Dig × S) (s : S) :
    ((proc n).script (t, k)).run (answer n t k read) s = NumCtx.run read ⟨n.val, t, k⟩ s := by
  rw [NumCtx.run_node read hleaf]
  apply Proc.run_mapAsk n.route
  rintro (_ | ⟨b, j⟩) state
  · rfl
  · cases h : n.val.child b <;> simp [route, child, answer, NumCtx.step, OperandCall.context, h]

/-- Every present request saved by the scheduled node goes to a shallower operand. Its frame
is paid by the decrease from the caller's clock. Both the requested place and the child clock
are bounded by the caller's clock plus the node's gap. -/
theorem saves_some {n : e.ScheduledNode} {t k : ℕ} {z : (proc n).Z} {r : e.OperandCall}
    (h : (proc n).Saves (t, k) z (some r)) :
    let c : NumCtx ι := ⟨n.val, t, k⟩
    let next := r.context c
    next.node.depth < c.node.depth ∧
      ((proc n).enc z).length + 64 * next.clock ≤ n.val.slack + 64 * c.clock ∧
      max next.place next.clock ≤ c.clock + n.val.gap := by
  obtain ⟨q, hq, hr⟩ := h
  obtain _ | ⟨b, j⟩ := q
  · simp [route] at hr
  have hr' : some r = route n (some (b, j)) := hr
  cases he : n.val.child b with
  | none => simp [route, child, he] at hr'
  | some m =>
    have eq : r = ⟨⟨m, child_mem_nodes n.property he⟩, b, j⟩ := by
      simpa only [route, child, Option.pmap_some' he, Option.map_some, Option.some.injEq] using hr'
    subst r
    have hstep : (⟨n.val, t, k⟩ : NumCtx ι).step (b, j) =
        some ((⟨⟨m, child_mem_nodes n.property he⟩, b, j⟩ : e.OperandCall).context ⟨n.val, t, k⟩) :=
      by simp [NumCtx.step, OperandCall.context, he]
    obtain ⟨next, hnext, hlength, hclock⟩ := NumNode.length_saves_some_le hq
    rw [hstep] at hnext
    cases Option.some.inj hnext
    exact ⟨NumCtx.depth_step_lt hstep, hlength, hclock⟩

/-- An empty request is a local no-op. Its frame fits in the caller's clock and allowance. -/
theorem saves_none {n : e.ScheduledNode} {t k : ℕ} {z : (proc n).Z}
    (h : (proc n).Saves (t, k) z none) :
    ((proc n).enc z).length ≤ n.val.slack + 64 * n.val.clock t k := by
  obtain ⟨q, hq, hr⟩ := h
  obtain _ | ⟨b, j⟩ := q
  · exact NumNode.length_saves_none_le hq
  obtain ⟨next, hnext, -, -⟩ := NumNode.length_saves_some_le hq
  cases he : n.val.child b with
  | none => simp [NumCtx.step, he] at hnext
  | some m =>
    change none = route n (some (b, j)) at hr
    simp [route, child, he] at hr

end ScheduledNode

/-- The node and digit places reconstructed from the waiting numeric frames. -/
structure ScheduleContext (e : NumExpr ι) where
  /-- A bound for the unary places required by the node procedures. -/
  cap : ℕ
  /-- The current node, absent at an empty request. -/
  node : Option e.ScheduledNode
  /-- The digit place requested of the node. -/
  place : ℕ
  /-- The outer place for reciprocal subexpressions. -/
  outer : ℕ

noncomputable section

/-- Frame the unary cap, optional finite node, binary place and binary outer place in order. -/
enc_structure encScheduleContext (e : NumExpr ι) : ScheduleContext e logspace where
  cap : encUnary, node : (encOption (encFinite (ScheduledNode e))),
  place : encNat, outer : encNat

end

/-- A bound for the clock increase on any operand call in this fixed expression. -/
noncomputable def gapBound (e : NumExpr ι) : ℕ :=
  (e.finite_nodes.image NumNode.gap).bddAbove.choose

private theorem gap_le (n : e.ScheduledNode) : n.val.gap ≤ gapBound e :=
  (e.finite_nodes.image NumNode.gap).bddAbove.choose_spec (Set.mem_image_of_mem _ n.property)

private noncomputable def slackBound (e : NumExpr ι) : ℕ :=
  (e.finite_nodes.image NumNode.slack).bddAbove.choose

private theorem slack_le (n : e.ScheduledNode) : n.val.slack ≤ slackBound e :=
  (e.finite_nodes.image NumNode.slack).bddAbove.choose_spec (Set.mem_image_of_mem _ n.property)

namespace ScheduleContext

private def outerFor (p : e.ScheduleContext) (slot : Bool) : ℕ :=
  p.node.elim 0 fun n => n.val.outer slot p.place p.outer

/-- Reconstruct the child's places from the waiting caller and the tagged operand request. -/
def step (p : e.ScheduleContext) : Option e.OperandCall → e.ScheduleContext
  | none => ⟨p.cap, none, 0, 0⟩
  | some r => ⟨p.cap, some r.node, r.place, p.outerFor r.slot⟩

private theorem budget_outerFor {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {p : α → e.ScheduleContext} {slot : α → Bool}
    (hp : ComputableInSpace p enc (encScheduleContext e) S)
    (hb : ComputableInSpace slot enc encBool S) :
    ComputableInSpace (fun x => (p x).outerFor (slot x)) enc encNat S := by
  have ht := encScheduleContext_place_budget e hp
  have hk := encScheduleContext_outer_budget e hp
  have hcase (n : Option e.ScheduledNode) : ComputableInSpace
      (fun x => n.elim 0 fun n' => n'.val.outer (slot x) (p x).place (p x).outer) enc encNat S := by
    cases n with
    | none => exact budget_const 0
    | some n =>
      cases hn : n.val with
      | main f =>
        cases f <;> simp only [Option.elim_some, hn, NumNode.outer]
        all_goals first
          | exact budget_const 0
          | exact (budget_ite hb (budget_natPred ht) ht).of_enc_eq fun x => by
              cases slot x <;> rfl
      | half f => simpa only [Option.elim_some, hn, NumNode.outer] using hk
      | prod f => simpa only [Option.elim_some, hn, NumNode.outer] using hk
      | alpha f => simp only [Option.elim_some, hn, NumNode.outer]; exact budget_const 0
      | beta f => simp only [Option.elim_some, hn, NumNode.outer]; exact budget_const 0
      | suffix f => simp only [Option.elim_some, hn, NumNode.outer]; exact budget_const 0
  exact finite_cases (tagEncoding := encOption (encFinite e.ScheduledNode))
    (encScheduleContext_node_budget e hp) hcase

/-- The caller of a reciprocal-free expression can reconstruct every child with outer
place zero. Such a caller does not need to store an outer place in its requests. -/
theorem step_outer_eq_zero (he : e.NoReciprocal) (p : e.ScheduleContext)
    (q : Option e.OperandCall) : (p.step q).outer = 0 := by
  cases q with
  | none => rfl
  | some r =>
    cases h : p.node with
    | none => simp [step, outerFor, h]
    | some n =>
      simpa only [step, outerFor, h, Option.elim_some] using
        he.outer_eq_zero n.property r.slot p.place p.outer

/-- A numeric child uses the same unary cap as its caller. -/
theorem step_cap (p : e.ScheduleContext) (q : Option e.OperandCall) :
    (p.step q).cap = p.cap := by
  cases q <;> rfl

/-- Replay changes the unary cap only by carrying the caller's cap forward. -/
theorem step_setCap (p : e.ScheduleContext) (bound : ℕ) (q : Option e.OperandCall) :
    ({p with cap := bound} : e.ScheduleContext).step q = {p.step q with cap := bound} := by
  cases q <;> rfl

/-- The child place is the requested place, or zero at an idle call. -/
theorem step_place (p : e.ScheduleContext) (q : Option e.OperandCall) :
    (p.step q).place = (q.map OperandCall.place).getD 0 := by
  cases q <;> rfl

/-- The active operand becomes the next node while an idle request clears it. -/
theorem step_node (p : e.ScheduleContext) (q : Option e.OperandCall) :
    (p.step q).node = q.map OperandCall.node := by
  cases q <;> rfl

/-- Replay computes the child's outer place from the active caller node. -/
theorem step_outer {p : e.ScheduleContext} {n : e.ScheduledNode} (hn : p.node = some n)
    (q : e.OperandCall) : (p.step (some q)).outer = n.val.outer q.slot p.place p.outer := by
  simp only [step, outerFor, hn, Option.elim_some]

/-- Context reconstruction uses space linear in the encoded context and request. -/
theorem step_space (e : NumExpr ι) :
    ComputableInSpace (fun p : e.ScheduleContext × Option e.OperandCall => p.1.step p.2)
      (encPair (encScheduleContext e) (encScheduledRequest e)) (encScheduleContext e)
      fun p => (encPair (encScheduleContext e) (encScheduledRequest e) p).length := by
  let hc := budget_id (enc := encScheduleContext e) (.refl _)
  let c := fst (encScheduleContext e) (encOperandCall e)
  let r := snd (encScheduleContext e) (encOperandCall e)
  let hnone := encScheduleContext_mk_budget e (encScheduleContext_cap_budget e hc)
    (budget_const none) (budget_const 0) (budget_const 0)
  let hsome := encScheduleContext_mk_budget e (encScheduleContext_cap_budget e c)
    (budget_optionSome (encOperandCall_node_budget e r)) (encOperandCall_place_budget e r)
    (budget_outerFor c (encOperandCall_slot_budget e r))
  refine (optionElimSnd hnone hsome).of_enc_eq ?_
  rintro ⟨p, _ | q⟩ <;> rfl

private theorem outerFor_le (p : e.ScheduleContext) (slot : Bool) :
    p.outerFor slot ≤ max p.place p.outer := by
  cases h : p.node with
  | none => simp [outerFor, h]
  | some n =>
    cases hn : n.val with
    | main f =>
      cases f <;> cases slot <;>
        simp only [outerFor, h, Option.elim_some, hn, NumNode.outer,
          Bool.cond_false, Bool.cond_true]
      all_goals omega
    | half f => simp [outerFor, h, hn, NumNode.outer]
    | prod f => simp [outerFor, h, hn, NumNode.outer]
    | alpha f => simp [outerFor, h, hn, NumNode.outer]
    | beta f => simp [outerFor, h, hn, NumNode.outer]
    | suffix f => simp [outerFor, h, hn, NumNode.outer]

/-- Folding the tagged requests adds at most a constant times their encoded lengths to the
context. The cap is carried unchanged and each outer place comes from the previous context. -/
theorem length_step_le (p : e.ScheduleContext) (q : Option e.OperandCall) :
    (encScheduleContext e (p.step q)).length ≤
      (encScheduleContext e p).length + 2 * ((encScheduledRequest e q).length + 1) := by
  cases q with
  | none =>
    simp only [step, encScheduleContext_apply, encScheduledRequest, encOption_none, length_encPair,
      List.length_nil, length_encNat_eq_size, Nat.size_zero]
    omega
  | some r =>
    have ho : (encNat (p.outerFor r.slot)).length ≤
        (encNat p.place).length + (encNat p.outer).length := by
      simp only [length_encNat_eq_size]
      have h := p.outerFor_le r.slot
      rcases le_total p.place p.outer with hp | hk
      · exact (Nat.size_le_size (h.trans_eq (max_eq_right hp))).trans (Nat.le_add_left _ _)
      · exact (Nat.size_le_size (h.trans_eq (max_eq_left hk))).trans (Nat.le_add_right _ _)
    simp only [step, encScheduleContext_apply, encScheduledRequest, encOption_some,
      List.length_cons, encOperandCall_apply, length_encPair]
    omega

/-- Convert the places to the unary parameters of a numeric node. The cap bounds
the production of these unary fields, even on arbitrary encoded requests. -/
def parameters (p : e.ScheduleContext) : ℕ × ℕ := (min p.place p.cap, min p.outer p.cap)

private theorem parameters_space (e : NumExpr ι) :
    ComputableInSpace parameters (encScheduleContext e) encNumPar
      fun p => (encScheduleContext e p).length := by
  let h := budget_id (enc := encScheduleContext e) (.refl _)
  have hcap := encScheduleContext_cap_budget e h
  have hlen : (fun p : e.ScheduleContext => p.cap) ≼ fun p => (encScheduleContext e p).length := by
    simpa only [encUnary_apply, List.length_replicate] using hcap.length_le
  have conv {f : e.ScheduleContext → ℕ}
      (hf : ComputableInSpace f (encScheduleContext e) encNat
        fun p => (encScheduleContext e p).length) :
      ComputableInSpace (fun p => min (f p) p.cap) (encScheduleContext e) encUnary
        fun p => (encScheduleContext e p).length := by
    have hbound : (fun p => min (f p) p.cap) ≼ fun p => (encScheduleContext e p).length :=
      (BigOLe.of_le fun (p : e.ScheduleContext) => min_le_right (f p) p.cap).trans hlen
    exact budget_comp (of_inO ComputableInO.natToUnary)
      (budget_natMin hf (budget_unaryToNat hcap)) hbound
  exact budget_prod (conv (encScheduleContext_place_budget e h))
    (conv (encScheduleContext_outer_budget e h))

/-- Run a scheduled node on places reconstructed from its waiting caller. -/
noncomputable def proc (n : e.ScheduledNode) :
    Proc (encScheduleContext e) (encScheduledRequest e) encDig encDig :=
  (ScheduledNode.proc n).comap parameters (parameters_space e)

/-- Changing the cap preserves saved requests when the two places fit in both caps. -/
theorem saves_setCap {p : e.ScheduleContext} {n : e.ScheduledNode} {bound : ℕ}
    {z : (proc n).Z} {q : Option e.OperandCall}
    (ht : p.place ≤ p.cap) (hk : p.outer ≤ p.cap)
    (ht' : p.place ≤ bound) (hk' : p.outer ≤ bound) :
    (proc n).Saves {p with cap := bound} z q ↔ (proc n).Saves p z q := by
  change (ScheduledNode.proc n).Saves (parameters {p with cap := bound}) z q ↔
    (ScheduledNode.proc n).Saves (parameters p) z q
  simp only [parameters, min_eq_left ht, min_eq_left hk, min_eq_left ht', min_eq_left hk']

/-- At places within the cap, the procedure realizes the recursive digit run at the node. -/
theorem run_proc {S : Type} (n : e.ScheduledNode) (c : e.ScheduleContext)
    (hleaf : n.val.leaf? = none) (ht : c.place ≤ c.cap) (hk : c.outer ≤ c.cap)
    (read : ι → ℕ → S → Dig × S) (s : S) :
    ((proc n).script c).run (ScheduledNode.answer n c.place c.outer read) s =
      NumCtx.run read ⟨n.val, c.place, c.outer⟩ s := by
  rw [proc, Proc.script_comap, parameters, min_eq_left ht, min_eq_left hk]
  exact ScheduledNode.run_proc n hleaf c.place c.outer read s

/-- The remaining number of numeric levels, with zero at an idle request. -/
def rank (p : e.ScheduleContext) : ℕ :=
  p.node.elim 0 fun n => n.val.depth + 1

/-- The schedule rank depends on the active node. -/
theorem rank_setCap (p : e.ScheduleContext) (bound : ℕ) :
    ({p with cap := bound} : e.ScheduleContext).rank = p.rank := by rfl

/-- An active node has positive rank, with one level for the node itself. -/
theorem rank_of_node {p : e.ScheduleContext} {n : e.ScheduledNode} (hn : p.node = some n) :
    p.rank = n.val.depth + 1 := by
  simp only [rank, hn, Option.elim_some]

/-- A nonempty step that decreases the schedule rank enters a shallower node. -/
theorem depth_lt_of_step_rank_lt {p : e.ScheduleContext} {n : e.ScheduledNode}
    {q : e.OperandCall} (hn : p.node = some n) (h : (p.step (some q)).rank < p.rank) :
    q.node.val.depth < n.val.depth := by
  simpa only [step, rank, hn, Option.elim_some, Nat.add_lt_add_iff_right] using h

/-- Both places fit in the unary cap, with enough clock left for the remaining depth. -/
@[expose] def Legal (p : e.ScheduleContext) (B G : ℕ) : Prop :=
  p.cap = B ∧ p.place ≤ B ∧ p.outer ≤ B ∧
    ∀ n : e.ScheduledNode, p.node = some n →
      n.val.clock p.place p.outer + n.val.depth * G ≤ B

/-- Start an expression at a digit place with outer place zero and an explicit unary cap. -/
@[expose] def root (e : NumExpr ι) (cap place : ℕ) : e.ScheduleContext :=
  ⟨cap, some ⟨.main e, e.main_mem_nodes⟩, place, 0⟩

/-- Add the expression's fixed lookahead to a unary input place. -/
theorem budget_rootCap (e : NumExpr ι) {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {place : α → ℕ} (h : ComputableInSpace place enc encUnary S) :
    ComputableInSpace (fun x => place x + e.height * gapBound e) enc encUnary S :=
  (budget_bitsAppend (budget_bitsReplicate true h)
    (budget_const (List.replicate (e.height * gapBound e) true))).of_enc_eq
    (encC := encUnary) fun a => by
      simp only [encUnary_apply, encBits_apply, List.replicate_add]

/-- Construct the root in the caller's budget from its unary cap and binary place. -/
theorem budget_root (e : NumExpr ι) {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {cap place : α → ℕ} (hcap : ComputableInSpace cap enc encUnary S)
    (hplace : ComputableInSpace place enc encNat S) :
    ComputableInSpace (fun x => root e (cap x) (place x)) enc (encScheduleContext e) S :=
  encScheduleContext_mk_budget e hcap (budget_const
      (some (⟨.main e, e.main_mem_nodes⟩ : e.ScheduledNode)))
    hplace (budget_const 0)

/-- The root needs one maximum clock increase per remaining level. -/
theorem root_legal (e : NumExpr ι) {cap place : ℕ}
    (h : place + e.height * gapBound e ≤ cap) : (root e cap place).Legal cap (gapBound e) := by
  refine ⟨rfl, (Nat.le_add_right ..).trans h, Nat.zero_le _, fun n hn => ?_⟩
  have he : (⟨.main e, e.main_mem_nodes⟩ : e.ScheduledNode) = n := Option.some.inj hn
  subst n
  exact h

/-- The unclipped node's clock pays for its saved frame. At a routed operand, the
child's clock and place use at most the caller's clock and its fixed lookahead. -/
theorem saved_call_clock {p : e.ScheduleContext} {n : e.ScheduledNode}
    {r : e.OperandCall} {z : (proc n).Z} (ht : p.place ≤ p.cap) (hk : p.outer ≤ p.cap)
    (hs : (proc n).Saves p z (some r)) :
    let caller : NumCtx ι := ⟨n.val, p.place, p.outer⟩
    let child := r.context caller
    ((proc n).enc z).length + 64 * child.clock ≤ n.val.slack + 64 * caller.clock ∧
      max child.place child.clock ≤ caller.clock + n.val.gap := by
  change (ScheduledNode.proc n).Saves (parameters p) z (some r) at hs
  rw [parameters, min_eq_left ht, min_eq_left hk] at hs
  exact (ScheduledNode.saves_some hs).2

/-- An idle schedule frame is charged against the caller's actual clock. -/
theorem saved_idle_clock {p : e.ScheduleContext} {n : e.ScheduledNode}
    {z : (proc n).Z} (ht : p.place ≤ p.cap) (hk : p.outer ≤ p.cap)
    (hs : (proc n).Saves p z none) :
    ((proc n).enc z).length ≤ n.val.slack + 64 * n.val.clock p.place p.outer := by
  change (ScheduledNode.proc n).Saves (parameters p) z none at hs
  rw [parameters, min_eq_left ht, min_eq_left hk] at hs
  exact ScheduledNode.saves_none hs

private theorem saved_context {p : e.ScheduleContext} {n : e.ScheduledNode} {B G : ℕ}
    {q : Option e.OperandCall} {z : (proc n).Z}
    (hp : p.Legal B G) (hn : p.node = some n) (hg : n.val.gap ≤ G)
    (hs : (proc n).Saves p z q) :
    (p.step q).Legal B G ∧ (p.step q).rank < p.rank ∧
      ((proc n).enc z).length ≤ n.val.slack + 64 * B := by
  have hclock := hp.2.2.2 n hn
  have hclock' : n.val.clock p.place p.outer ≤ B := by omega
  change (ScheduledNode.proc n).Saves (parameters p) z q at hs
  rw [parameters, min_eq_left (hp.1 ▸ hp.2.1), min_eq_left (hp.1 ▸ hp.2.2.1)] at hs
  cases q with
  | none =>
    have hlen := ScheduledNode.saves_none hs
    refine ⟨?_, ?_, hlen.trans (by omega)⟩
    · exact ⟨hp.1, Nat.zero_le _, Nat.zero_le _, fun _ h => nomatch h⟩
    · simp [step, rank, hn]
  | some r =>
    obtain ⟨hd, hlen, hgap⟩ := ScheduledNode.saves_some hs
    change r.node.val.depth < n.val.depth at hd
    change max r.place (r.context ⟨n.val, p.place, p.outer⟩).clock ≤
      n.val.clock p.place p.outer + n.val.gap at hgap
    change ((proc n).enc z).length + 64 * (r.context ⟨n.val, p.place, p.outer⟩).clock ≤
      n.val.slack + 64 * n.val.clock p.place p.outer at hlen
    have hpay : r.node.val.depth * G + G ≤ n.val.depth * G := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hd)
    have hplace : r.place ≤ B := by omega
    have houter := (p.outerFor_le r.slot).trans (max_le hp.2.1 hp.2.2.1)
    refine ⟨⟨hp.1, hplace, houter, ?_⟩, ?_, by omega⟩
    · intro m hm
      change some r.node = some m at hm
      obtain rfl := Option.some.inj hm
      have hnext : (r.context ⟨n.val, p.place, p.outer⟩).clock + r.node.val.depth * G ≤ B := by
        omega
      simpa only [step, outerFor, hn, Option.elim_some, OperandCall.context, NumCtx.clock]
        using hnext
    · simpa only [step, rank, hn, Option.elim_some, Nat.add_lt_add_iff_right] using hd

private theorem length_request_le (q : Option e.OperandCall) {B : ℕ}
    (h : (q.map OperandCall.place).getD 0 ≤ B) :
    (encScheduledRequest e q).length ≤ B + 2 * Nat.card e.ScheduledNode + 5 := by
  cases q with
  | none => simp [encScheduledRequest]
  | some r =>
    have hn := length_encFinite_lt r.node
    have hp : (encNat r.place).length ≤ B := (length_encNat_le_self _).trans h
    simp only [encScheduledRequest, encOption_some, List.length_cons, encOperandCall_apply,
      length_encPair, encBool_apply, List.length_nil]
    omega

/-- Local charge for embedding this expression in a larger evaluator. The bound includes
the saved node frame and twice the encoded outgoing request, before the enclosing kind and
incoming request are framed. The child stays within the cap and strictly decreases depth. -/
theorem saved_call_charge (e : NumExpr ι) :
    ∃ C : ℕ, ∀ {p : e.ScheduleContext} {n : e.ScheduledNode} {cap : ℕ}
      {q : Option e.OperandCall} {z : (proc n).Z},
      p.Legal cap (gapBound e) → p.node = some n → (proc n).Saves p z q →
      (p.step q).Legal cap (gapBound e) ∧ (p.step q).rank < p.rank ∧
        ((proc n).enc z).length + 2 * (encScheduledRequest e q).length ≤ 66 * cap + C := by
  refine ⟨slackBound e + 4 * Nat.card e.ScheduledNode + 10,
    fun {p n cap q z} hp hn hs => ?_⟩
  obtain ⟨hlegal, hrank, hsize⟩ := saved_context hp hn (gap_le _) hs
  have hrequest := length_request_le q (step_place p q ▸ hlegal.2.1)
  have hslack := slack_le n
  exact ⟨hlegal, hrank, by omega⟩

/-- Keep the slot and displacement from the caller's place. The scheduled caller
determines the destination node from the slot. -/
def relativeRequest (p : e.ScheduleContext) (q : Option e.OperandCall) :
    Option IndexedDigitOffset :=
  IndexedDigitOffset.ofRequest p.place (q.map fun r => (if r.slot then 1 else 0, r.place))

/-- Computing the slot and displacement uses linear register space. -/
theorem relativeRequest_space (e : NumExpr ι) :
    ComputableInSpace (fun x : e.ScheduleContext × Option e.OperandCall =>
      relativeRequest x.1 x.2)
      (encPair (encScheduleContext e) (encScheduledRequest e)) (encOption encIndexedDigitOffset)
      fun x => (encPair (encScheduleContext e) (encScheduledRequest e) x).length := by
  let ep := encScheduleContext e
  let eq := encOperandCall e
  let fields := snd ep eq
  have slot := encOperandCall_slot_budget e fields
  have index := budget_ite slot (budget_const (encB := encNat) 1) (budget_const 0)
  have present := budget_optionSome
    (budget_prod index (encOperandCall_place_budget e fields))
  have pack := optionElimSnd
    (budget_const (encIn := ep) (encB := encIndexedDigitRequest) none) present
  refine IndexedDigitOffset.budget_ofRequest
    (encScheduleContext_place_budget e (fst ep (encScheduledRequest e))) ?_
  exact pack.of_enc_eq (by rintro ⟨_, _ | _⟩ <;> rfl)

private def relativeSlot (p : e.ScheduleContext) (q : Option IndexedDigitOffset) :
    Option (Bool × ℕ) :=
  if q.any (fun r => decide (r.operand ≤ 1) &&
      (r.forward || decide (r.distance ≤ p.place))) then
    (IndexedDigitOffset.decodeRequest p.place q).map (fun ij => (decide (ij.1 = 1), ij.2))
  else none

/-- Recover the numeric child and its absolute place from the waiting caller.
An unknown slot or a backward displacement beyond zero is rejected. -/
def resolveRelative (p : e.ScheduleContext) (q : Option IndexedDigitOffset) :
    Option e.OperandCall :=
  p.node.bind fun n => n.route (p.relativeSlot q)

/-- Reconstruct the child request in linear space from the caller and compact offset. -/
theorem resolveRelative_space (e : NumExpr ι) :
    ComputableInSpace (fun x : e.ScheduleContext × Option IndexedDigitOffset =>
      x.1.resolveRelative x.2)
      (encPair (encScheduleContext e) (encOption encIndexedDigitOffset)) (encScheduledRequest e)
      fun x => (encPair (encScheduleContext e) (encOption encIndexedDigitOffset) x).length := by
  let ep := encScheduleContext e
  let eo := encOption encIndexedDigitOffset
  let regs := encPair ep eo
  let parent := fst ep eo
  let offset := snd ep eo
  let place := encScheduleContext_place_budget e parent
  let r := budget_optionGetD (⟨0, false, 0⟩ : IndexedDigitOffset) offset
  have index := encIndexedDigitOffset_operand_budget r
  have positive := encIndexedDigitOffset_forward_budget r
  have distance := encIndexedDigitOffset_distance_budget r
  have guard := budget_boolAnd (budget_natLe index (budget_const 1))
    (budget_boolOr positive (budget_natLe distance place))
  have decode := IndexedDigitOffset.budget_decodeRequest place offset
  have slot := budget_natEq (fst encNat encNat) (budget_const 1)
  have changeSlot := optionElim (encE := encNumReq) none
    (budget_optionSome (budget_prod slot (snd encNat encNat)))
  let localRequest := budget_ite guard (budget_comp_linear changeSlot decode)
    (budget_const (encB := encNumReq) none)
  have hlocal : ComputableInSpace (fun x => x.1.relativeSlot x.2)
      regs encNumReq fun x => (regs x).length :=
    localRequest.of_enc_eq (by rintro ⟨p, _ | q⟩ <;> rfl)
  have routed (node : Option e.ScheduledNode) : ComputableInSpace
      (fun x => node.bind fun n => n.route (x.1.relativeSlot x.2)) regs (encScheduledRequest e)
      fun x => (regs x).length := by
    cases node with
    | none => exact budget_const none
    | some n =>
      change ComputableInSpace (fun x => n.route (x.1.relativeSlot x.2))
        regs (encScheduledRequest e) fun x => (regs x).length
      have composed := budget_comp_linear
        (g := fun x : (ℕ × ℕ) × Option (Bool × ℕ) => n.route x.2)
        (ScheduledNode.budget_route n)
        (budget_prod (budget_const (encB := encNumPar) (0, 0)) hlocal)
      exact composed
  exact finite_cases (tagEncoding := encOption (encFinite e.ScheduledNode))
    (encScheduleContext_node_budget e parent) routed

private theorem resolve_relativeRequest (p : e.ScheduleContext) (n : e.ScheduledNode)
    (hn : p.node = some n) (q : Option (Bool × ℕ)) :
    p.resolveRelative (p.relativeRequest (n.route q)) = n.route q := by
  rcases q with _ | ⟨slot, place⟩
  · simp [ScheduledNode.route, relativeRequest, resolveRelative, relativeSlot,
      IndexedDigitOffset.ofRequest, hn]
  · cases hchild : n.child slot with
    | none => simp [ScheduledNode.route, hchild, relativeRequest, resolveRelative, relativeSlot,
        IndexedDigitOffset.ofRequest]
    | some child =>
      have distance : p.place - place ≤ p.place := Nat.sub_le _ _
      cases slot <;> by_cases h : p.place ≤ place
      all_goals
        first
        | simp [ScheduledNode.route, hchild, relativeRequest, resolveRelative, relativeSlot,
            IndexedDigitOffset.ofRequest, IndexedDigitOffset.decodeRequest, h, hn,
            Nat.add_sub_of_le h]
        | have hback : place ≤ p.place := by omega
          simp [ScheduledNode.route, hchild, relativeRequest, resolveRelative, relativeSlot,
            IndexedDigitOffset.ofRequest, IndexedDigitOffset.decodeRequest, h, hn, distance,
            Nat.sub_sub_self hback]

end ScheduleContext

/-- A numeric child keeps a finite destination tag so the evaluator can select a
procedure before replaying its absolute digit place. -/
structure RelativeOperandCall (e : NumExpr ι) where
  /-- The node that supplies the answer. -/
  node : e.ScheduledNode
  /-- The caller-relative slot and digit displacement. -/
  offset : IndexedDigitOffset

noncomputable section

/-- Frame the finite destination before the slot and displacement. -/
enc_structure encRelativeOperandCall (e : NumExpr ι) : RelativeOperandCall e where
  node : (encFinite e.ScheduledNode), offset : encIndexedDigitOffset

/-- An empty request or the finite destination and relative digit address. -/
abbrev encRelativeScheduledRequest (e : NumExpr ι) :=
  encOption (encRelativeOperandCall e)

end

namespace ScheduleContext

/-- Encode an absolute numeric request using its destination and relative place. -/
def taggedRequest (p : e.ScheduleContext) (q : Option e.OperandCall) :
    Option e.RelativeOperandCall :=
  q.bind fun child => (p.relativeRequest q).map fun offset => ⟨child.node, offset⟩

/-- Computing a tagged relative request uses linear register space. -/
theorem taggedRequest_space (e : NumExpr ι) :
    ComputableInSpace (fun x : e.ScheduleContext × Option e.OperandCall =>
      x.1.taggedRequest x.2)
      (encPair (encScheduleContext e) (encScheduledRequest e)) (encRelativeScheduledRequest e)
      fun x => (encPair (encScheduleContext e) (encScheduledRequest e) x).length := by
  let ep := encScheduleContext e
  let eq := encOperandCall e
  let offset := encOption encIndexedDigitOffset
  let node := encOperandCall_node_budget e (fst eq encIndexedDigitOffset)
  let present := encRelativeOperandCall_mk_budget e node (snd eq encIndexedDigitOffset)
  let decoded := optionElimSnd (budget_const (encIn := eq) none) (budget_optionSome present)
  let swapped := budget_prod (snd offset eq) (fst offset eq)
  let packed := optionElimSnd
    (budget_const (encIn := offset) (encB := encRelativeScheduledRequest e) none)
    (budget_comp_linear decoded swapped)
  refine (budget_comp_linear packed
    (budget_prod (relativeRequest_space e) (snd ep (encScheduledRequest e)))).of_enc_eq ?_
  rintro ⟨p, _ | q⟩
  · rfl
  · simp only [taggedRequest, Option.bind_some]
    cases p.relativeRequest (some q) <;> rfl

/-- Replay the tagged request and check its destination against the caller's slot.
Missing, malformed, and inconsistent requests produce no child. -/
noncomputable def resolveTagged (p : e.ScheduleContext) (q : Option e.RelativeOperandCall) :
    Option e.OperandCall := by
  classical
  exact q.bind fun tag =>
    (p.resolveRelative (some tag.offset)).filter fun child => decide (child.node = tag.node)

/-- A successful replay agrees with the destination used to dispatch the request. -/
theorem resolveTagged_node {p : e.ScheduleContext} {q : Option e.RelativeOperandCall}
    {child : e.OperandCall} (h : p.resolveTagged q = some child) :
    q.map RelativeOperandCall.node = some child.node := by
  classical
  cases q with
  | none =>
    change none = some child at h
    exact nomatch h
  | some req =>
    change (p.resolveRelative (some req.offset)).filter
      (fun child => decide (child.node = req.node)) = some child at h
    obtain ⟨_, eq⟩ := Option.filter_eq_some_iff.mp h
    exact congrArg some (of_decide_eq_true eq).symm

private theorem resolveTagged_taggedRequest (p : e.ScheduleContext) (n : e.ScheduledNode)
    (hn : p.node = some n) (q : Option (Bool × ℕ)) :
    p.resolveTagged (p.taggedRequest (n.route q)) = n.route q := by
  classical
  have replay := resolve_relativeRequest p n hn q
  cases hq : n.route q with
  | none => rfl
  | some child =>
    rw [hq] at replay
    cases off : p.relativeRequest (some child) with
    | none => simp [off, resolveRelative, relativeSlot, ScheduledNode.route] at replay
    | some offset =>
      rw [off] at replay
      simp only [taggedRequest, off, Option.bind_some, Option.map_some]
      change (p.resolveRelative (some offset)).filter _ = _
      rw [replay]
      simp

/-- Replay and destination-tag checking use space linear in the caller and request. -/
theorem resolveTagged_space (e : NumExpr ι) :
    ComputableInSpace (fun x : e.ScheduleContext × Option e.RelativeOperandCall =>
      x.1.resolveTagged x.2)
      (encPair (encScheduleContext e) (encRelativeScheduledRequest e)) (encScheduledRequest e)
      fun x => (encPair (encScheduleContext e) (encRelativeScheduledRequest e) x).length := by
  classical
  let ep := encScheduleContext e
  let eq := encRelativeOperandCall e
  let regs := encPair ep eq
  let request := snd ep eq
  have relative := budget_optionSome (encRelativeOperandCall_offset_budget e request)
  have read := budget_comp_linear (resolveRelative_space e)
    (budget_prod (fst ep eq) relative)
  let pick := encPair eq (encScheduledRequest e)
  let inp := fst eq (encOperandCall e)
  let out := snd eq (encOperandCall e)
  have guard := budget_decideEq_encFinite
    (encOperandCall_node_budget e out) (encRelativeOperandCall_node_budget e inp)
  have check := budget_ite guard (budget_optionSome out)
    (budget_const (encB := encScheduledRequest e) none)
  have filter := optionElimSnd (budget_const (encIn := eq) (encB := encScheduledRequest e) none)
    check
  have present : ComputableInSpace
      (fun x : e.ScheduleContext × e.RelativeOperandCall =>
        (x.1.resolveRelative (some x.2.offset)).filter fun child => decide (child.node = x.2.node))
      regs (encScheduledRequest e) fun x => (regs x).length := by
    refine (budget_comp_linear filter (budget_prod request read)).of_enc_eq ?_
    rintro ⟨p, q⟩
    cases h : p.resolveRelative (some q.offset) <;> rfl
  exact (optionElimSnd (budget_const (encIn := ep) (encB := encScheduledRequest e) none)
    present).of_enc_eq (by rintro ⟨p, _ | q⟩ <;> rfl)

/-- Replay a compact numeric request within the unary cap. An invalid tag or a
child beyond the cap clears the active node. -/
noncomputable def stepTagged (p : e.ScheduleContext) (q : Option e.RelativeOperandCall) :
    e.ScheduleContext :=
  let child := p.step (p.resolveTagged q)
  if child.place ≤ p.cap ∧ child.outer ≤ p.cap then child else p.step none

/-- A legal resolved child keeps the original arithmetic semantics. -/
theorem stepTagged_of_legal {p : e.ScheduleContext} {q : Option e.RelativeOperandCall}
    {B G : ℕ} (h : (p.step (p.resolveTagged q)).Legal B G) :
    p.stepTagged q = p.step (p.resolveTagged q) := by
  have cap : p.cap = B := (p.step_cap (p.resolveTagged q)).symm.trans h.1
  simp [stepTagged, cap, h.2.1, h.2.2.1]

/-- Replay a compact child within the common register budget. -/
theorem stepTagged_space (e : NumExpr ι) :
    ComputableInSpace (fun x : e.ScheduleContext × Option e.RelativeOperandCall =>
      x.1.stepTagged x.2)
      (encPair (encScheduleContext e) (encRelativeScheduledRequest e)) (encScheduleContext e)
      fun x => (encPair (encScheduleContext e) (encRelativeScheduledRequest e) x).length := by
  let ep := encScheduleContext e
  let eq := encRelativeScheduledRequest e
  let parent := fst ep eq
  have child := budget_comp_linear (step_space e)
    (budget_prod parent (resolveTagged_space e))
  have cap := encScheduleContext_cap_budget e parent
  let bounded := budget_boolAnd
    (budget_natLe (encScheduleContext_place_budget e child) (budget_unaryToNat cap))
    (budget_natLe (encScheduleContext_outer_budget e child) (budget_unaryToNat cap))
  let idle := budget_comp_linear (step_space e)
    (budget_prod parent (budget_const (encB := encScheduledRequest e) none))
  exact (budget_ite bounded child idle).of_enc_eq (by intro x; simp [stepTagged])

private theorem stepTagged_bounds (p : e.ScheduleContext) (q : Option e.RelativeOperandCall) :
    let child := p.stepTagged q
    child.cap = p.cap ∧ child.place ≤ p.cap ∧ child.outer ≤ p.cap := by
  unfold stepTagged
  dsimp only
  split
  · next h => exact ⟨step_cap _ _, h⟩
  · exact ⟨step_cap _ _, Nat.zero_le _, Nat.zero_le _⟩

/-- Replay numeric frames from the root, with the most recent request first.
Only the root and a capped numeric context are live during the fold. -/
noncomputable def replayTagged (p : e.ScheduleContext)
    (requests : List (Option e.RelativeOperandCall)) : e.ScheduleContext :=
  requests.foldr (fun q ctx => ctx.stepTagged q) p

/-- The empty trace leaves the initial context unchanged. -/
theorem replayTagged_nil (p : e.ScheduleContext) : p.replayTagged [] = p := by
  unfold replayTagged
  rfl

/-- The most recent request advances the context obtained from the older trace. -/
theorem replayTagged_cons (p : e.ScheduleContext) (q : Option e.RelativeOperandCall)
    (qs : List (Option e.RelativeOperandCall)) :
    p.replayTagged (q :: qs) = (p.replayTagged qs).stepTagged q := by
  unfold replayTagged
  rfl

/-- The unary cap bounds every context in the replay, including traces with
fabricated destination tags or displacements. -/
theorem budget_replayTagged (e : NumExpr ι) {α : Type} {enc : α ↪ List Bool} {V : α → ℕ}
    {init : α → e.ScheduleContext} {requests : α → List (Option e.RelativeOperandCall)}
    (hi : ComputableInSpace init enc (encScheduleContext e) V)
    (hr : ComputableInSpace requests enc (encList (encRelativeScheduledRequest e)) V)
    (hplace : ∀ a, (init a).place ≤ (init a).cap)
    (houter : ∀ a, (init a).outer ≤ (init a).cap) :
    ComputableInSpace (fun a => (init a).replayTagged (requests a))
      enc (encScheduleContext e) V := by
  let C := 2 * Nat.card e.ScheduledNode + 20
  let invariant (a : α) (p : e.ScheduleContext) :=
    p.cap = (init a).cap ∧ p.place ≤ p.cap ∧ p.outer ≤ p.cap
  have capBudget : (fun a => (init a).cap) ≼ V := by
    simpa only [encUnary_apply, List.length_replicate] using
      (encScheduleContext_cap_budget e hi).length_le
  refine budget_foldr_invariant (Inv := invariant) (B := fun a => 6 * (init a).cap + C)
    (stepTagged_space e) hr hi (fun a => ⟨rfl, hplace a, houter a⟩) ?_ ?_
    ((capBudget.const_mul 6).add (.const _ _))
  · intro a q p _ h
    obtain ⟨eq, place, outer⟩ := p.stepTagged_bounds q
    exact ⟨eq.trans h.1, eq ▸ place, eq ▸ outer⟩
  · intro a p h
    have place := (length_encNat_le_log2 h.2.1).trans
      (Nat.add_le_add_right (Nat.log2_le_self _) 1)
    have outer := (length_encNat_le_log2 h.2.2).trans
      (Nat.add_le_add_right (Nat.log2_le_self _) 1)
    have node : (encOption (encFinite e.ScheduledNode) p.node).length ≤
        Nat.card e.ScheduledNode + 1 := by
      cases p.node with
      | none => exact Nat.zero_le _
      | some n =>
        rw [encOption_some, List.length_cons]
        exact Nat.add_le_add_right (length_encFinite_lt n).le _
    simp only [encScheduleContext_apply, length_encPair, encUnary_apply,
      List.length_replicate]
    dsimp only [C]
    have eq := h.1
    omega

private theorem taggedRequest_length_le (p : e.ScheduleContext) (q : Option e.OperandCall) :
    (encRelativeScheduledRequest e (p.taggedRequest q)).length ≤
      (encOption encIndexedDigitOffset (p.relativeRequest q)).length +
        2 * Nat.card e.ScheduledNode + 1 := by
  cases q with
  | none => simp [taggedRequest, encRelativeScheduledRequest]
  | some child =>
    cases h : p.relativeRequest (some child) with
    | none => simp [taggedRequest, encRelativeScheduledRequest, h]
    | some offset =>
      have tag := (length_encFinite_lt child.node).le
      simp only [taggedRequest, h, Option.bind_some, Option.map_some, encRelativeScheduledRequest,
        encOption_some, List.length_cons, encRelativeOperandCall_apply, length_encPair]
      omega

/-- Run a scheduled node with compact relative requests. A caller can replay the
child from its own node and places, with no second copy of the absolute place. -/
@[expose] noncomputable def relativeProc (n : e.ScheduledNode) :
    Proc (encScheduleContext e) (encRelativeScheduledRequest e) encDig encDig :=
  (proc n).mapAsk (fun x => x.1.taggedRequest x.2) (taggedRequest_space e)

/-- Saved relative requests reconstruct the same numeric child as the absolute
schedule, including the empty administrative request. -/
theorem relativeProc_saved {p : e.ScheduleContext} {n : e.ScheduledNode}
    {z : (relativeProc n).Z} {req : Option e.RelativeOperandCall}
    (hn : p.node = some n) (saved : (relativeProc n).Saves p z req) :
    let q := p.resolveTagged req
    (proc n).Saves p z q ∧ req = p.taggedRequest q := by
  obtain ⟨q, hq, rfl⟩ := saved
  have routed : ∃ localRequest, (n.val.proc).Saves p.parameters z localRequest ∧
      q = n.route localRequest := hq
  obtain ⟨localRequest, _, hroute⟩ := routed
  have replay : p.resolveTagged (p.taggedRequest q) = q := by
    rw [hroute]
    exact resolveTagged_taggedRequest p n hn localRequest
  change (proc n).Saves p z (p.resolveTagged (p.taggedRequest q)) ∧ _
  exact ⟨replay.symm ▸ hq, congrArg p.taggedRequest replay.symm⟩

/-- At a suspension the request tag and replayed child select the same node.
An administrative request has no active node in either representation. -/
theorem relativeProc_saved_node {p : e.ScheduleContext} {n : e.ScheduledNode}
    {z : (relativeProc n).Z} {req : Option e.RelativeOperandCall}
    (hn : p.node = some n) (saved : (relativeProc n).Saves p z req) :
    (p.step (p.resolveTagged req)).node = req.map RelativeOperandCall.node := by
  rw [step_node]
  cases resolved : p.resolveTagged req with
  | none =>
    have tagged := (relativeProc_saved hn saved).2
    rw [resolved] at tagged
    rw [tagged]
    rfl
  | some _ => exact (resolveTagged_node resolved).symm

/-- A saved relative request preserves a smaller logical cap if the caller's
unclipped places already fit it. The physical replay cap can remain larger. -/
theorem relativeProc_saved_within {p : e.ScheduleContext} {n : e.ScheduledNode}
    {z : (relativeProc n).Z} {req : Option e.RelativeOperandCall} {limit : ℕ}
    (hn : p.node = some n) (saved : (relativeProc n).Saves p z req)
    (room : limit ≤ p.cap)
    (legal : ({ p with cap := limit } : e.ScheduleContext).Legal limit (gapBound e)) :
    ({ p.step (p.resolveTagged req) with cap := limit } : e.ScheduleContext).Legal limit
      (gapBound e) := by
  let bounded : e.ScheduleContext := { p with cap := limit }
  have same : bounded.parameters = p.parameters := by
    change (min p.place limit, min p.outer limit) = (min p.place p.cap, min p.outer p.cap)
    rw [min_eq_left legal.2.1, min_eq_left legal.2.2.1,
      min_eq_left (legal.2.1.trans room), min_eq_left (legal.2.2.1.trans room)]
  have original := (relativeProc_saved hn saved).1
  have boundedSaved : (proc n).Saves bounded z (p.resolveTagged req) := by
    change (ScheduledNode.proc n).Saves bounded.parameters z (p.resolveTagged req)
    rw [same]
    exact original
  rw [← step_setCap]
  exact (saved_context legal hn (gap_le n) boundedSaved).1

/-- A relative schedule receives the same answers as the absolute schedule on
requests actually issued by the procedure. -/
theorem relativeProc_runsTo {S : Type} {p : e.ScheduleContext} {n : e.ScheduledNode}
    (hn : p.node = some n) (oracle : Option e.OperandCall → S → Dig × S)
    (s : S) (out : Dig × S)
    (run : (proc n).raw.RunsTo p oracle ((proc n).start p, none) s out) :
    (relativeProc n).raw.RunsTo p (fun req => oracle (p.resolveTagged req))
      ((relativeProc n).start p, none) s out := by
  let mapped (req : Option e.RelativeOperandCall) := oracle (p.resolveTagged req)
  have adjusted : (proc n).raw.RunsTo p (fun q => mapped (p.taggedRequest q))
      ((proc n).start p, none) s out := (run.congr (Inv := fun _ => True) (by
    intro z q state save _
    obtain ⟨request, _, route⟩ := save
    change q = n.route request at route
    refine ⟨?_, trivial⟩
    change oracle q state = oracle (p.resolveTagged (p.taggedRequest q)) state
    rw [route, resolveTagged_taggedRequest p n hn request]) trivial).1
  exact adjusted.mapAsk (taggedRequest_space e)

/-- For reciprocal-free schedules the encoded request and saved local state
are paid by the relative change in place and a fixed allowance of the node.
The unary cap still bounds legality, but need not be paid again at each call. -/
theorem relativeProc_saved_charge (he : e.NoReciprocal)
    {p : e.ScheduleContext} {n : e.ScheduledNode} {req : Option e.RelativeOperandCall}
    {z : (relativeProc n).Z}
    (legal : p.Legal p.cap (gapBound e)) (hn : p.node = some n)
    (saved : (relativeProc n).Saves p z req) :
    let child := p.step (p.resolveTagged req)
    child.Legal p.cap (gapBound e) ∧ child.rank < p.rank ∧
      ((relativeProc n).enc z).length + 2 * (encRelativeScheduledRequest e req).length +
        66 * child.place ≤
          66 * p.place + n.val.slack + 4 * n.val.gap + 4 * Nat.card e.ScheduledNode + 16 := by
  obtain ⟨absolute, encoded⟩ := relativeProc_saved hn saved
  let q := p.resolveTagged req
  change (proc n).Saves p z q at absolute
  obtain ⟨childLegal, childRank, _⟩ := saved_context legal hn (gap_le n) absolute
  refine ⟨childLegal, childRank, ?_⟩
  have clock_main (node : e.ScheduledNode) (place outer : ℕ) :
      node.val.clock place outer = place := by
    obtain ⟨f, hf, _, _⟩ := he.node_main node.property
    rw [hf]
    rfl
  change req = p.taggedRequest q at encoded
  have tagLength : (encRelativeScheduledRequest e req).length ≤
      (encOption encIndexedDigitOffset (p.relativeRequest q)).length +
        2 * Nat.card e.ScheduledNode + 1 := encoded.symm ▸ taggedRequest_length_le p q
  change ((relativeProc n).enc z).length + 2 * (encRelativeScheduledRequest e req).length +
    66 * (p.step q).place ≤ _
  refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 tagLength) _)
    _).trans ?_
  change ((proc n).enc z).length + 2 *
    ((encOption encIndexedDigitOffset (p.relativeRequest q)).length +
      2 * Nat.card e.ScheduledNode + 1) + 66 * (p.step q).place ≤ _
  generalize q = outgoing at absolute ⊢
  cases outgoing with
  | none =>
    have bits := saved_idle_clock legal.2.1 legal.2.2.1 absolute
    rw [clock_main] at bits
    simp only [relativeRequest, IndexedDigitOffset.ofRequest, Option.map_none, step_place,
      Option.getD_none, encOption_none, List.length_nil]
    omega
  | some r =>
    obtain ⟨bits, gap⟩ := saved_call_clock legal.2.1 legal.2.2.1 absolute
    change ((proc n).enc z).length + 64 * r.node.val.clock r.place
      (n.val.outer r.slot p.place p.outer) ≤
        n.val.slack + 64 * n.val.clock p.place p.outer at bits
    change max r.place (r.node.val.clock r.place (n.val.outer r.slot p.place p.outer)) ≤
      n.val.clock p.place p.outer + n.val.gap at gap
    simp only [clock_main] at bits gap
    let B := (p.place - r.place) + (r.place - p.place)
    let slot := if r.slot then 1 else 0
    have length := IndexedDigitOffset.length_ofRequest p.place slot r.place B
      (by dsimp only [B]; omega) (by dsimp only [B]; omega)
    have hslot : slot.size ≤ 1 := by
      by_cases h : r.slot = true <;> simp [slot, h]
    have hB : B.size ≤ B := by rw [← length_encNat_eq_size]; exact length_encNat_le_self _
    change ((proc n).enc z).length +
      2 * ((encOption encIndexedDigitOffset
        (IndexedDigitOffset.ofRequest p.place (some (slot, r.place)))).length +
        2 * Nat.card e.ScheduledNode + 1) + 66 * r.place ≤ _
    have hrequest : (encOption encIndexedDigitOffset
        (IndexedDigitOffset.ofRequest p.place (some (slot, r.place)))).length ≤ B + 7 := by omega
    have hlook := (le_max_left r.place r.place).trans gap
    dsimp only [B] at hrequest
    by_cases h : r.place ≤ p.place <;> omega

end ScheduleContext

private def procedureKind (n : e.ScheduledNode) : Option e.ScheduledNode :=
  if n.val.leaf?.isSome then none else some n

/-- Select an arithmetic procedure from the tag alone. An idle request or a
leaf tag needs no numeric procedure. -/
def relativeKind (q : Option e.RelativeOperandCall) : Option e.ScheduledNode :=
  (q.map RelativeOperandCall.node).bind procedureKind

/-- Dispatch reads the finite tag in linear space without replaying the digit place. -/
theorem relativeKind_space (e : NumExpr ι) :
    ComputableInSpace (relativeKind (e := e)) (encRelativeScheduledRequest e)
      (encOption (encFinite e.ScheduledNode))
      fun q => (encRelativeScheduledRequest e q).length := by
  let node := encRelativeOperandCall_node_budget e (budget_id (.refl _))
  have select := budget_finite (encC := encOption (encFinite e.ScheduledNode)) procedureKind node
  exact (optionElim none select).of_enc_eq (by intro q; cases q <;> rfl)

/-- Successful replay of a non-leaf certifies the node chosen for dispatch. -/
theorem relativeKind_of_replay {p : e.ScheduleContext} {q : Option e.RelativeOperandCall}
    {child : e.OperandCall} (h : p.resolveTagged q = some child)
    (hn : child.node.val.leaf? = none) :
    relativeKind q = some child.node := by
  have node := ScheduleContext.resolveTagged_node h
  change (q.map RelativeOperandCall.node).bind procedureKind = some child.node
  rw [node, Option.bind_some, procedureKind]
  simp only [hn, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]

/-- Waiting registers framed as the request followed by the list of waiting frames. Each
frame keeps its request and optional tagged arithmetic state. -/
noncomputable abbrev encScheduledRegisters (e : NumExpr ι) :=
  encPair (encScheduledRequest e) (encList (encPair (encScheduledRequest e) (encOption
    (encSigma (encFinite e.ScheduledNode) fun n => (ScheduleContext.proc n).enc))))

/-- The optional leaf node, binary place and shared state, framed in that order. -/
noncomputable abbrev encScheduledLeaf (e : NumExpr ι) {σ : Type} (encS : σ ↪ List Bool) :=
  encPair (encPair (encOption (encFinite e.ScheduledNode)) encNat) encS

private def leafData {σ : Type} (s : σ) (q : Option e.OperandCall) :
    (Option e.ScheduledNode × ℕ) × σ :=
  match q with
  | none => ((none, 0), s)
  | some r => ((some r.node, r.place), s)

private theorem leafData_space {σ : Type} (encS : σ ↪ List Bool) :
    ComputableInSpace (fun p : σ × Option e.OperandCall => leafData p.1 p.2)
      (encPair encS (encScheduledRequest e)) (encScheduledLeaf e encS)
      fun p => (encPair encS (encScheduledRequest e) p).length := by
  let r := snd encS (encOperandCall e)
  have hnone := budget_prod (budget_const (encB := encPair
    (encOption (encFinite e.ScheduledNode)) encNat) (none, 0))
    (budget_id (enc := encS) (.refl _))
  have hsome := budget_prod
    (budget_prod (budget_optionSome (encOperandCall_node_budget e r))
      (encOperandCall_place_budget e r)) (fst encS (encOperandCall e))
  refine (optionElimSnd hnone hsome).of_enc_eq ?_
  rintro ⟨s, _ | q⟩ <;> rfl

/-- A fixed expression's nodes on a single procedure stack. The waiting requests determine
the current node and its places. The leaf reader sees only the node, place, state and input. -/
noncomputable def system {α σ : Type} (encA : α ↪ List Bool) (encS : σ ↪ List Bool)
    (e : NumExpr ι) (init : α → e.ScheduleContext)
    (hinit : ComputableInSpace init encA (encScheduleContext e) fun a => Nat.log2 (encA a).length)
    (read : (((Option e.ScheduledNode × ℕ) × σ) × α) → Dig × σ)
    (hread : ComputableInSpace read (encPair (encScheduledLeaf e encS) encA) (encPair encDig encS)
      fun x => (encScheduledLeaf e encS x.1).length + Nat.log2 (encA x.2).length) :
    ProcSystem encA (encScheduleContext e) (encScheduledRequest e) encDig encS where
  κ := e.ScheduledNode
  finite := inferInstance
  kind q := q.bind fun r => procedureKind r.node
  proc n := (ScheduleContext.proc n).raw
  par := ProcSystem.reconstruct init ScheduleContext.step
  leaf := fun ((regs, s), a) => read (leafData s regs.1, a)
  kind_space := by
    have h := budget_finite (encC := encOption (encFinite e.ScheduledNode)) procedureKind
      (encOperandCall_node_budget e (budget_id (.refl _)))
    exact (optionElim none h).of_enc_eq fun q => by cases q <;> rfl
  par_space := ProcSystem.reconstruct_space hinit (ScheduleContext.step_space e)
    ScheduleContext.length_step_le
  leaf_space := by
    let encStack := encPair (encScheduledRegisters e) encS
    have h := budget_registers (encR := encStack) (encA := encA) (.refl _)
    have hl := budget_comp_linear (leafData_space (e := e) encS)
      (budget_prod h.snd' h.fst'.fst')
    exact budget_let (S := fun a => Nat.log2 (encA a).length)
      hl hread (.refl _) (.of_le fun _ => Nat.le_add_left _ _)

private noncomputable def frameBudget (e : NumExpr ι) (B : ℕ) : ℕ :=
  66 * B + (slackBound e + 6 * Nat.card e.ScheduledNode + 20)

private theorem kind_eq_node {q : Option e.OperandCall} {n : e.ScheduledNode}
    (h : (q.bind fun r => procedureKind r.node) = some n) : q.map OperandCall.node = some n := by
  cases q with
  | none => simp at h
  | some r =>
    change procedureKind r.node = some n at h
    unfold procedureKind at h
    split at h
    · simp at h
    · exact h

private noncomputable def meaning {α σ : Type} (encA : α ↪ List Bool) (encS : σ ↪ List Bool)
    (e : NumExpr ι) (init : α → e.ScheduleContext)
    (hinit : ComputableInSpace init encA (encScheduleContext e) fun a => Nat.log2 (encA a).length)
    (read : (((Option e.ScheduledNode × ℕ) × σ) × α) → Dig × σ)
    (hread : ComputableInSpace read (encPair (encScheduledLeaf e encS) encA) (encPair encDig encS)
      fun x => (encScheduledLeaf e encS x.1).length + Nat.log2 (encA x.2).length)
    (a : α) (Inv : σ → Prop) (V : ℕ) (hV : ∀ s, Inv s → (encS s).length ≤ V)
    (hInv : ∀ n t s, Inv s → Inv (read (((n, t), s), a)).2) :
    (system encA encS e init hinit read hread).Meaning a := by
  let P := system encA encS e init hinit read hread
  let B := (init a).cap
  let D := frameBudget e B
  have hnode (q : Option e.OperandCall) (l : List P.Frame) :
      (P.par ((q, l), a)).node = q.map OperandCall.node := by
    cases q <;> rfl
  have hplace (q : Option e.OperandCall) (l : List P.Frame) :
      (P.par ((q, l), a)).place = (q.map OperandCall.place).getD 0 := by
    cases q <;> rfl
  change P.Meaning a
  refine {
    step := ScheduleContext.step
    kind := fun p => p.node.bind procedureKind
    leaf := fun p s => read (((p.node, p.place), s), a)
    Legal := fun p => p.Legal B (gapBound e)
    rank := ScheduleContext.rank
    need := fun p => p.rank * (D + 1)
    Inv := Inv
    W := V + D
    par_cons := ProcSystem.reconstruct_cons init ScheduleContext.step a
    kind_eq := ?_
    leaf_eq := ?_
    leaf_inv := fun p s _ _ hs => hInv p.node p.place s hs
    state_le := fun s hs => (hV s hs).trans (Nat.le_add_right _ _)
    entry_le := ?_
    call := ?_ }
  · intro q l _
    change (q.bind fun r => procedureKind r.node) = (P.par ((q, l), a)).node.bind procedureKind
    rw [hnode]
    cases q <;> rfl
  · intro q l s _ _ _
    change read (leafData s q, a) =
      read ((((P.par ((q, l), a)).node, (P.par ((q, l), a)).place), s), a)
    rw [hnode, hplace]
    cases q <;> rfl
  · intro q l hp
    have hlen := ScheduleContext.length_request_le q (B := B) ((hplace q l) ▸ hp.2.1)
    change (encPair (encScheduledRequest e) (encOption P.encZ) (q, none)).length ≤ V + D
    simp only [length_encPair, encOption_none, List.length_nil, Nat.add_zero]
    unfold D frameBudget
    omega
  · intro q l n z r hp hk hs
    let p := P.par ((q, l), a)
    have hn : p.node = some n := (hnode q l).trans (kind_eq_node hk)
    change (ScheduleContext.proc n).Saves p z r at hs
    obtain ⟨hlegal, hrank, hsize⟩ := ScheduleContext.saved_context hp hn (gap_le n) hs
    have hsize' := slack_le n
    have hlen := ScheduleContext.length_request_le q (B := B) ((hplace q l) ▸ hp.2.1)
    have htag := length_encFinite_lt (α := e.ScheduledNode) n
    have hframe : (P.encFrame (q, some ⟨n, z⟩)).length ≤ D := by
      change (encPair (encScheduledRequest e) (encOption P.encZ) (q, some ⟨n, z⟩)).length ≤ D
      simp only [length_encPair, encOption_some, List.length_cons]
      have henc : (P.encZ ⟨n, z⟩).length = 2 * (encFinite e.ScheduledNode n).length +
          ((ScheduleContext.proc n).enc z).length + 1 := by
        change (encSigma (encFinite e.ScheduledNode) (fun k => (ScheduleContext.proc k).enc)
          ⟨n, z⟩).length = _
        rw [length_encSigma]
        dsimp only
        omega
      rw [henc]
      unfold D frameBudget
      omega
    refine ⟨hlegal, hrank, hframe.trans (Nat.le_add_left _ _), ?_⟩
    change (P.encFrame (q, some ⟨n, z⟩)).length + 1 + (p.step r).rank * (D + 1) ≤
      p.rank * (D + 1)
    calc
      _ ≤ D + 1 + (p.step r).rank * (D + 1) := by omega
      _ = ((p.step r).rank + 1) * (D + 1) := by rw [Nat.add_mul, one_mul, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hrank)

private noncomputable def model {σ : Type} (read : ι → ℕ → σ → Dig × σ)
    (p : e.ScheduleContext) (s : σ) : Dig × σ :=
  p.node.elim (zeroDig, s) fun n => NumCtx.run read ⟨n.val, p.place, p.outer⟩ s

private theorem procedureKind_some {p : e.ScheduleContext} {n : e.ScheduledNode}
    (h : p.node.bind procedureKind = some n) : p.node = some n ∧ n.val.leaf? = none := by
  cases he : p.node with
  | none => simp [he] at h
  | some d =>
    change (p.node.bind procedureKind) = some n at h
    rw [he, Option.bind_some, procedureKind] at h
    cases hd : d.val.leaf? with
    | none =>
      have h' : d = n := by simpa [hd] using h
      subst n
      exact ⟨rfl, hd⟩
    | some i => simp [hd] at h

local instance : Inhabited Dig := ⟨zeroDig⟩

private theorem value_eq_model {α σ : Type} (encA : α ↪ List Bool) (encS : σ ↪ List Bool)
    (e : NumExpr ι) (init : α → e.ScheduleContext)
    (hinit : ComputableInSpace init encA (encScheduleContext e) fun a => Nat.log2 (encA a).length)
    (read : (((Option e.ScheduledNode × ℕ) × σ) × α) → Dig × σ)
    (hread : ComputableInSpace read (encPair (encScheduledLeaf e encS) encA) (encPair encDig encS)
      fun x => (encScheduledLeaf e encS x.1).length + Nat.log2 (encA x.2).length)
    (a : α) (Inv : σ → Prop) (V : ℕ) (hV : ∀ s, Inv s → (encS s).length ≤ V)
    (hInv : ∀ n t s, Inv s → Inv (read (((n, t), s), a)).2)
    (leaf : ι → ℕ → σ → Dig × σ)
    (hreadEq : ∀ n t s, Inv s → read (((n, t), s), a) =
      (n.bind fun d => d.val.leaf?).elim (zeroDig, s) fun i => leaf i t s)
    (p : e.ScheduleContext) (s : σ) :
    let X := meaning encA encS e init hinit read hread a Inv V hV hInv
    X.Occurs p → Inv s → X.value p s = model leaf p s := by
  let X := meaning encA encS e init hinit read hread a Inv V hV hInv
  change X.Occurs p → Inv s → X.value p s = model leaf p s
  intro hp hs
  apply X.value_eq_of_spec ?_ ?_ hp hs
  · intro c _ hk state hstate
    change c.node.bind procedureKind = none at hk
    change read (((c.node, c.place), state), a) = model leaf c state
    rw [hreadEq _ _ _ hstate]
    cases hn : c.node with
    | none => simp [model, hn]
    | some n =>
      cases hleaf : n.val.leaf? with
      | none => simp [hn, procedureKind, hleaf] at hk
      | some i =>
        simp [model, hn, hleaf, NumCtx.run_leaf leaf
          (c := ⟨n.val, c.place, c.outer⟩) hleaf]
  · intro c hc n hn state _
    change c.node.bind procedureKind = some n at hn
    obtain ⟨he, hleaf⟩ := procedureKind_some hn
    have ht : c.place ≤ c.cap := hc.1.1 ▸ hc.1.2.1
    have hk : c.outer ≤ c.cap := hc.1.1 ▸ hc.1.2.2.1
    have horacle : (fun q => model leaf (c.step q)) =
        ScheduledNode.answer n c.place c.outer leaf := by
      funext q state
      cases q with
      | none => rfl
      | some r =>
        change model leaf (c.step (some r)) state =
          NumCtx.run leaf (r.context ⟨n.val, c.place, c.outer⟩) state
        rw [ScheduleContext.step, model, OperandCall.context, ScheduleContext.outerFor, he]
        rfl
    have heq : ((ScheduleContext.proc n).script c).run
        (fun q => model leaf (c.step q)) state = model leaf c state := by
      rw [horacle, ScheduleContext.run_proc n c hleaf ht hk, model, he]
      rfl
    exact heq ▸ (ScheduleContext.proc n).runsTo_raw c (fun q => model leaf (c.step q)) state

/-- Evaluate a fixed numeric expression in linear workspace with a certified leaf reader.
The output place is supplied in unary within the logarithmic input budget. The shared state
fits its declared budget, and each leaf call preserves its invariant. -/
private theorem computableInSpace_run_tagged {α σ : Type}
    (encA : α ↪ List Bool) (encS : σ ↪ List Bool)
    (e : NumExpr ι) (t : α → ℕ)
    (ht : ComputableInSpace t encA encUnary fun a => Nat.log2 (encA a).length)
    (read : (((Option e.ScheduledNode × ℕ) × σ) × α) → Dig × σ)
    (hread : ComputableInSpace read (encPair (encScheduledLeaf e encS) encA) (encPair encDig encS)
      fun x => (encScheduledLeaf e encS x.1).length + Nat.log2 (encA x.2).length)
    (leaf : α → ι → ℕ → σ → Dig × σ)
    (start : α → σ) {S W : α → ℕ} (hstart : ComputableInSpace start encA encS S)
    (Inv : α → σ → Prop) (hstartInv : ∀ a, Inv a (start a))
    (hW : ∀ a s, Inv a s → (encS s).length ≤ W a)
    (hInv : ∀ a i j s, Inv a s → Inv a (leaf a i j s).2)
    (hreadEq : ∀ a n j s, Inv a s → read (((n, j), s), a) =
      (n.bind fun d => d.val.leaf?).elim (zeroDig, s) fun i => leaf a i j s) :
    ComputableInSpace (fun a => NumCtx.run (leaf a) ⟨.main e, t a, 0⟩ (start a))
      encA (encPair encDig encS) fun a => S a + W a + Nat.log2 (encA a).length := by
  let extra := e.height * gapBound e
  let I a : e.ScheduleContext := ⟨t a + extra, none, 0, 0⟩
  have hcap := ScheduleContext.budget_rootCap e ht
  have hi := encScheduleContext_mk_budget e hcap (budget_const none)
    (budget_const 0) (budget_const 0)
  let root : e.ScheduledNode := ⟨.main e, e.main_mem_nodes⟩
  let request a : Option e.OperandCall := some ⟨root, false, t a⟩
  have hq := budget_optionSome
    (encOperandCall_mk_budget e (budget_const root) (budget_const false) (budget_unaryToNat ht))
  have invRead (a : α) (n : Option e.ScheduledNode) (j : ℕ) (s : σ) (hs : Inv a s) :
      Inv a (read (((n, j), s), a)).2 := by
    rw [hreadEq a n j s hs]
    cases n.bind (fun d => d.val.leaf?) with
    | none => exact hs
    | some i => exact hInv a i j s hs
  let P := system encA encS e I hi read hread
  let X a := meaning encA encS e I hi read hread a (Inv a) (W a) (hW a) (invRead a)
  let p a := P.par ((request a, []), a)
  have shape (a : α) : p a = ⟨t a + extra, some root, t a, 0⟩ := rfl
  have legal (a : α) : (X a).Legal (p a) := by
    change (p a).Legal (t a + extra) (gapBound e)
    rw [shape]
    exact ScheduleContext.root_legal e (cap := t a + extra) (place := t a) le_rfl
  have calls (a : α) := (X a).calls (fun c _ n _ s _ =>
      ⟨_, (ScheduleContext.proc n).runsTo_raw c _ s⟩) (request a) [] (legal a) (hstartInv a)
  let B a := S a + W a + Nat.log2 (encA a).length
  have hs : S ≼ B := .of_le fun a => by dsimp [B]; omega
  have hw : W ≼ B := .of_le fun a => by dsimp [B]; omega
  have hlog : (fun a => Nat.log2 (encA a).length) ≼ B := .of_le fun a => by dsimp [B]; omega
  have hspace := P.computableInSpace
    (budget_prod (hq.weaken hlog) (hstart.weaken hs)) (fun d => (length_encFinite_lt d).le) calls
  have hd : (fun a => frameBudget e ((I a).cap)) ≼ B := by
    have hbound : (fun a => (I a).cap) ≼ (fun a => Nat.log2 (encA a).length) := by
      simpa only [encUnary_apply, List.length_replicate] using hcap.length_le
    exact ((hbound.trans hlog).const_mul 66).add
      (.const (slackBound e + 6 * Nat.card e.ScheduledNode + 20) _)
  have hframe : (fun a => (X a).W) ≼ B := hw.add hd
  have hneed : (fun a => (X a).need (p a)) ≼ B := by
    have rootRank (a : α) : (p a).rank = e.height + 1 := rfl
    change (fun a => (p a).rank * (frameBudget e ((I a).cap) + 1)) ≼ B
    simp only [rootRank]
    exact (hd.add (.const _ _)).const_mul _
  refine (hspace.weaken ((((BigOLe.refl B).add hframe).add hneed).add hlog)).of_enc_eq ?_
  intro a
  apply congrArg (encPair encDig encS)
  symm
  have h := value_eq_model encA encS e I hi read hread a (Inv a) (W a) (hW a) (invRead a)
    (leaf a) (hreadEq a) (p a) (start a) ⟨legal a, request a, [], rfl⟩ (hstartInv a)
  change (X a).value (p a) (start a) = _
  rw [h, shape]
  rfl

/-- A leaf label and its binary digit place, framed before the shared state. -/
abbrev encLeafInput (encI : ι ↪ List Bool) {σ : Type} (encS : σ ↪ List Bool) :=
  encPair (encPair encI encNat) encS

private def readLeaf {α σ : Type} (leaf : α → ι → ℕ → σ → Dig × σ) :
    ((Option e.ScheduledNode × ℕ) × σ) × α → Dig × σ :=
  fun (((n, j), s), a) => (n.bind fun d => d.val.leaf?).elim (zeroDig, s) fun i => leaf a i j s

private theorem readLeaf_space {α σ : Type} (encA : α ↪ List Bool) (encI : ι ↪ List Bool)
    (encS : σ ↪ List Bool) (e : NumExpr ι) (leaf : α → ι → ℕ → σ → Dig × σ)
    (hleaf : ComputableInSpace (fun (((i, j), s), a) => leaf a i j s)
      (encPair (encLeafInput encI encS) encA) (encPair encDig encS)
      fun x => (encLeafInput encI encS x.1).length + Nat.log2 (encA x.2).length) :
    ComputableInSpace (readLeaf (e := e) leaf) (encPair (encScheduledLeaf e encS) encA)
      (encPair encDig encS) fun x =>
        (encScheduledLeaf e encS x.1).length + Nat.log2 (encA x.2).length := by
  let R := encScheduledLeaf e encS
  let B (x : ((Option e.ScheduledNode × ℕ) × σ) × α) :=
    (R x.1).length + Nat.log2 (encA x.2).length
  have hr := budget_registers (encR := R) (encA := encA) (Bs := B) (.refl _)
  have hlookup := optionElim (encE := encOption encI) none
    (budget_finite (fun n : e.ScheduledNode => n.val.leaf?)
      (budget_id (enc := encFinite e.ScheduledNode) (.refl _)))
  have htag := budget_comp_linear hlookup hr.fst'.fst'
  have hzero := budget_prod (budget_const (encB := encDig) zeroDig) hr.snd'
  rcases isEmpty_or_nonempty ι with empty | ⟨⟨fallback⟩⟩
  · refine hzero.of_enc_eq ?_
    intro ⟨⟨⟨n, j⟩, s⟩, a⟩
    cases h : n.bind (fun d => d.val.leaf?) with
    | none => simp [readLeaf, h]
    | some i => exact isEmptyElim i
  · have hargs := budget_prod (budget_prod (budget_optionGetD fallback htag) hr.fst'.snd') hr.snd'
    have hsome := budget_let (S := fun a => Nat.log2 (encA a).length) hargs hleaf (.refl _)
      (BigOLe.of_le fun _ => Nat.le_add_left _ _)
    refine (budget_ite (budget_optionIsSome htag) hsome hzero).of_enc_eq ?_
    intro ⟨⟨⟨n, j⟩, s⟩, a⟩
    have hn : n.elim none (fun d => d.val.leaf?) = n.bind (fun d => d.val.leaf?) := by
      cases n <;> rfl
    cases h : n.bind (fun d => d.val.leaf?) <;> simp [readLeaf, hn, h]

/-- Evaluate a fixed numeric expression in linear workspace with a certified leaf reader.
The output place is supplied in unary within the logarithmic input budget. The node stack
uses only that budget, in addition to the declared shared-state and initialization budgets. -/
theorem computableInSpace_run {α σ : Type} (encA : α ↪ List Bool) (encI : ι ↪ List Bool)
    (encS : σ ↪ List Bool) (e : NumExpr ι) (t : α → ℕ)
    (ht : ComputableInSpace t encA encUnary fun a => Nat.log2 (encA a).length)
    (leaf : α → ι → ℕ → σ → Dig × σ)
    (hleaf : ComputableInSpace (fun (((i, j), s), a) => leaf a i j s)
      (encPair (encLeafInput encI encS) encA) (encPair encDig encS)
      fun x => (encLeafInput encI encS x.1).length + Nat.log2 (encA x.2).length)
    (start : α → σ) {S W : α → ℕ} (hstart : ComputableInSpace start encA encS S)
    (Inv : α → σ → Prop) (hstartInv : ∀ a, Inv a (start a))
    (hW : ∀ a s, Inv a s → (encS s).length ≤ W a)
    (hInv : ∀ a i j s, Inv a s → Inv a (leaf a i j s).2) :
    ComputableInSpace (fun a => NumCtx.run (leaf a) ⟨.main e, t a, 0⟩ (start a))
      encA (encPair encDig encS) fun a => S a + W a + Nat.log2 (encA a).length :=
  computableInSpace_run_tagged encA encS e t ht (readLeaf leaf)
    (readLeaf_space encA encI encS e leaf hleaf) leaf start hstart Inv hstartInv hW hInv
    (fun _ _ _ _ _ => rfl)

end Cslib.StreamArithmetic.NumExpr
