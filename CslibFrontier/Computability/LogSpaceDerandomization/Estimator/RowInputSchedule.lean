/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CallBudget
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorIncrementProc
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RetentionInputProc
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcSystemEval
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import Mathlib.Tactic.DeriveFintype

/-!
# Routing row input digits

A row input reads the previous group's clamped entry and this group's
descriptor sum. The two scans pass only an operand and a relative digit place
to their callees. The table budget and absolute places are reconstructed.
The previous-entry request moves to the preceding group. Descriptor requests
stay in the group that produced them.

## Main definitions

* `RowInputRequest`: requests stored on the row stack.
* `RowInputContext.step`: reconstruction of a callee's group and place.
* `RowInputContext.proc`: the input and increment scans with these requests.

## Main results

* `RowInputContext.proc_saves`: the saved frame and child request fit in the decrease
  of the estimator stack budget.
* `RowInputContext.step_descriptor_bounds`: the descriptor request decodes to an index and
  a digit place inside the summation bounds.
* `RowInputContext.run_spec`: the two scans compute an input digit with the supplied leaves.
* `RowInputContext.computableInSpace_run`: the shared evaluator realizes the two scans.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.RowCompression Cslib.SignedDigitStream Cslib.StreamArithmetic
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-- Which operation will read a digit of the input or an operand. -/
inductive RowInputCall where
  /-- Read the input to the current group. -/
  | input
  /-- Read the current group's increment. -/
  | increment
  /-- Read the clamped entry produced by the preceding group. -/
  | previousEntry
  /-- Read one descriptor's contribution. -/
  | descriptor
  /-- Return a zero digit. -/
  | noop
  deriving DecidableEq, Fintype

/-- A compact request identifies the operation and carries its relative operand, when needed. -/
structure RowInputRequest where
  /-- The operation to perform. -/
  call : RowInputCall
  /-- The operand and relative digit place. -/
  offset : Option IndexedDigitOffset

noncomputable section

/-- Frame the finite operation tag before the optionally tagged relative operand. -/
enc_structure encRowInputRequest : RowInputRequest where
  call : (encFinite RowInputCall), offset : (encOption encIndexedDigitOffset)

end

/-- The reconstructed coordinates of a row input operation. -/
structure RowInputContext where
  /-- The table budget. -/
  clock : ℕ
  /-- The group being evaluated. -/
  group : ℕ
  /-- The absolute digit place. -/
  place : ℕ
  /-- The requested operation. -/
  call : RowInputCall
  /-- The selected descriptor index, when the operation reads a descriptor. -/
  operand : ℕ

noncomputable section

/-- Frame the unary table budget, binary group, binary place and finite operation before
the binary descriptor index. -/
enc_structure encRowInputContext : RowInputContext where
  clock : encUnary, group : encNat, place : encNat,
  call : (encFinite RowInputCall), operand : encNat

end

namespace RowInputRequest

private def inputAsk (q : Option IndexedDigitOffset) : RowInputRequest :=
  match q with
  | none => ⟨.noop, none⟩
  | some r => ⟨if r.operand = 0 then .previousEntry else .increment, q⟩

private def incrementAsk (q : Option IndexedDigitOffset) : RowInputRequest :=
  ⟨if q.isSome then .descriptor else .noop, q⟩

private theorem budget_inputAsk {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {q : α → Option IndexedDigitOffset}
    (hq : ComputableInSpace q enc (encOption encIndexedDigitOffset) S) :
    ComputableInSpace (fun x => inputAsk (q x)) enc encRowInputRequest S := by
  let r := encIndexedDigitOffset_operand_budget (budget_optionGetD ⟨0, false, 0⟩ hq)
  let tag (kind : RowInputCall) := encRowInputRequest_mk_budget (budget_const kind) hq
  refine (budget_ite (budget_optionIsSome hq)
    (budget_ite (budget_natEq r (budget_const 0)) (tag .previousEntry) (tag .increment))
    (tag .noop)).of_enc_eq ?_
  intro x
  cases q x with
  | none => rfl
  | some r => by_cases h : r.operand = 0 <;> simp [inputAsk, h]

private theorem budget_incrementAsk {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {q : α → Option IndexedDigitOffset}
    (hq : ComputableInSpace q enc (encOption encIndexedDigitOffset) S) :
    ComputableInSpace (fun x => incrementAsk (q x)) enc encRowInputRequest S :=
  encRowInputRequest_mk_budget
    (budget_ite (budget_optionIsSome hq)
      (budget_const RowInputCall.descriptor) (budget_const RowInputCall.noop)) hq

private theorem length_request (q : RowInputRequest) :
    (encRowInputRequest q).length =
      (encOption encIndexedDigitOffset q.offset).length +
        2 * (encFinite RowInputCall q.call).length + 1 := by
  rw [encRowInputRequest_apply, length_encPair]
  dsimp only
  omega

end RowInputRequest

namespace RowInputContext

/-- The slack of the context's group. -/
@[expose] def slack (p : RowInputContext) : ℕ := dyadicSlack (groups p.clock) p.group

/-- Reconstruct the coordinates of the next reader. The root request has no offset,
and uses the input's initial place. -/
def step (p : RowInputContext) (q : RowInputRequest) : RowInputContext :=
  let target := (IndexedDigitOffset.decodeRequest p.place q.offset).getD (0, p.place)
  { clock := p.clock, group := if q.call = .previousEntry then p.group - 1 else p.group
    place := target.2, call := q.call, operand := target.1 }

/-- Replay uses the requested operation tag. -/
theorem step_call (p : RowInputContext) (q : RowInputRequest) : (p.step q).call = q.call := by
  simp [step]

/-- Context reconstruction stays in the space of the encoded context and request. -/
theorem step_space : ComputableInSpace (fun x : RowInputContext × RowInputRequest => step x.1 x.2)
    (encPair encRowInputContext encRowInputRequest) encRowInputContext
    fun x => (encPair encRowInputContext encRowInputRequest x).length := by
  let hp := fst encRowInputContext encRowInputRequest
  let hq := snd encRowInputContext encRowInputRequest
  let hcall := encRowInputRequest_call_budget hq
  let hg := encRowInputContext_group_budget hp
  let ht := encRowInputContext_place_budget hp
  let hr := IndexedDigitOffset.budget_decodeRequest ht (encRowInputRequest_offset_budget hq)
  let hd := budget_ite (budget_optionIsSome hr) (budget_optionGetD (0, 0) hr)
    (budget_prod (budget_const 0) ht)
  let hgroup := budget_ite
    (budget_finite (encC := encBool) (fun k : RowInputCall => decide (k = .previousEntry)) hcall)
    (budget_natSub hg (budget_const 1)) hg
  refine (encRowInputContext_mk_budget (encRowInputContext_clock_budget hp) hgroup hd.snd'
    hcall hd.fst').of_enc_eq ?_
  rintro ⟨p, q⟩
  cases h : IndexedDigitOffset.decodeRequest p.place q.offset <;> simp [step, h]

private theorem length_context (p : RowInputContext) :
    (encRowInputContext p).length = 2 * p.clock + 2 * p.group.size + 2 * p.place.size +
      2 * (encFinite RowInputCall p.call).length + p.operand.size + 4 := by
  rw [encRowInputContext_apply]
  simp only [length_encPair, encUnary_apply, List.length_replicate, length_encNat_eq_size]
  omega

/-- Extending the reconstructed context costs only space proportional to the saved request.
The absolute place and the table clock need not be stored in a waiting frame. -/
theorem length_step_le (p : RowInputContext) (q : RowInputRequest) :
    (encRowInputContext (p.step q)).length ≤ (encRowInputContext p).length +
      (4 * Nat.card RowInputCall + 4) * ((encRowInputRequest q).length + 1) := by
  let next := p.step q
  have hoffset := RowInputRequest.length_request q
  have htag := length_encFinite_lt (α := RowInputCall) q.call
  have hmargin := Nat.le_mul_of_pos_right (4 * Nat.card RowInputCall)
    (Nat.succ_pos (encRowInputRequest q).length)
  have hg : (if q.call = .previousEntry then p.group - 1 else p.group).size ≤ p.group.size := by
    split_ifs
    · exact Nat.size_le_size (Nat.sub_le ..)
    · exact le_rfl
  change (encRowInputContext next).length ≤ _
  rw [length_context, length_context, Nat.add_mul]
  cases h : IndexedDigitOffset.decodeRequest p.place q.offset with
  | none =>
    simp only [next, step, h, Option.getD_none, Nat.size_zero]
    omega
  | some ij =>
    obtain ⟨i, t⟩ := ij
    have hi := IndexedDigitOffset.size_operand_decodeRequest_le h
    have ht := IndexedDigitOffset.size_decodeRequest_le h
    simp only [next, step, h, Option.getD_some]
    omega

private theorem budget_slack {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {p : α → RowInputContext} (hp : ComputableInSpace p enc encRowInputContext S) :
    ComputableInSpace (fun x => (p x).slack) enc encNat S :=
  budget_groupSlack (budget_unaryToNat (encRowInputContext_clock_budget hp))
    (encRowInputContext_group_budget hp)

private def inputParameters (p : RowInputContext) : RetentionInputQuery :=
  ⟨decide (p.group = 0), p.slack, p.place⟩

private theorem inputParameters_space :
    ComputableInSpace inputParameters encRowInputContext encRetentionInputQuery
      fun x => (encRowInputContext x).length := by
  let hp := budget_id (enc := encRowInputContext) (BigOLe.refl _)
  exact encRetentionInputQuery_mk_budget
    (budget_natEq (encRowInputContext_group_budget hp) (budget_const 0))
    (budget_slack hp) (encRowInputContext_place_budget hp)

private def incrementParameters (p : RowInputContext) : DescriptorIncrementQuery :=
  ⟨p.slack, p.place⟩

private theorem incrementParameters_space :
    ComputableInSpace incrementParameters encRowInputContext encDescriptorIncrementQuery
      fun x => (encRowInputContext x).length := by
  let hp := budget_id (enc := encRowInputContext) (BigOLe.refl _)
  let hc := encRowInputContext_clock_budget hp
  have hclock : (fun x : RowInputContext => x.clock) ≼ fun x => (encRowInputContext x).length := by
    simpa only [encUnary_apply, List.length_replicate] using hc.length_le
  have hslack : (fun x : RowInputContext => x.slack) ≼ fun x => (encRowInputContext x).length :=
    .trans (.of_le fun x => dyadicSlack_groups_le _ _) (hclock.add (.const 1 _))
  exact encDescriptorIncrementQuery_mk_budget
    (budget_comp (g := fun n : ℕ => n) (of_inO ComputableInO.natToUnary) (budget_slack hp) hslack)
    (encRowInputContext_place_budget hp)

/-- The input and increment digit procedures on a common request format.
The `true` procedure computes the increment. -/
noncomputable def proc (m l N : ℕ) (increment : Bool) :
    Proc encRowInputContext encRowInputRequest encDig encDig :=
  let hq := snd encRowInputContext (encOption encIndexedDigitOffset)
  if increment then
    ((descriptorIncrementProc m l N).comap incrementParameters incrementParameters_space).mapAsk
      (fun p => RowInputRequest.incrementAsk p.2) (RowInputRequest.budget_incrementAsk hq)
  else
    (retentionInputProc.comap inputParameters inputParameters_space).mapAsk
      (fun p => RowInputRequest.inputAsk p.2) (RowInputRequest.budget_inputAsk hq)

/-- The arithmetic route either stays in the group at a later tier or reads a clamped
entry in the preceding group. -/
def tier : RowInputCall → Fin 3
  | .input | .previousEntry => 0
  | .increment => 1
  | .descriptor | .noop => 2

/-- View the reconstructed row context as a level of the estimator stack. -/
def level (p : RowInputContext) (h : p.group < groups p.clock) : RowCallLevel 3 :=
  ⟨p.clock, ⟨p.group, h⟩, tier p.call⟩

private theorem decoded_operand {p : ℕ} {r : Option IndexedDigitOffset} {i j : ℕ}
    (h : IndexedDigitOffset.decodeRequest p r = some (i, j)) :
    ∃ q, r = some q ∧ q.operand = i := by
  cases r with
  | none => simp [IndexedDigitOffset.decodeRequest] at h
  | some q =>
    exact ⟨q, rfl, (Prod.mk.inj (Option.some.inj h)).1⟩

/-- An input suspension reads the preceding clamped entry, reads the current increment
with the alignment delay removed, or returns zero. The compact frame and request fit
within the stated allowance in the caller's group slack. -/
theorem input_saves (m l N : ℕ) {p : RowInputContext}
    {z : (proc m l N false).Z} {q : RowInputRequest}
    (h : (proc m l N false).Saves p z q) :
    let child := p.step q
    (q.call = .noop ∨
      (q.call = .previousEntry ∧ child.group + 1 = p.group ∧ child.operand = 0 ∧
        child.place ≤ p.place + 4 ∧ p.place ≤ child.place + 5) ∨
      (q.call = .increment ∧ child.group = p.group ∧ child.operand = 1 ∧
        child.place + 3 * p.slack ≤ p.place + 4 ∧ p.place ≤ child.place + 3 * p.slack + 5)) ∧
    ((proc m l N false).enc z).length + (encRowInputRequest q).length + 1 ≤
      3 * p.slack + 148 + 4 * Nat.card RowInputCall := by
  obtain ⟨r, hr, rfl⟩ := h
  have hr' : retentionInputProc.Saves (inputParameters p) z r := hr
  obtain ⟨hsize, hroute⟩ := retentionInputProc_saves hr'
  have hoffset : (RowInputRequest.inputAsk r).offset = r := by cases r <;> rfl
  have hlen := RowInputRequest.length_request (RowInputRequest.inputAsk r)
  have htag := length_encFinite_lt (α := RowInputCall) (RowInputRequest.inputAsk r).call
  change ((proc m l N false).enc z).length + (encOption encIndexedDigitOffset r).length + 1 ≤
    3 * p.slack + 147 at hsize
  dsimp only
  refine ⟨?_, by rw [hoffset] at hlen; omega⟩
  rcases hroute with rfl | ⟨t, hupper, hlower, hfirst, ht⟩ | ⟨t, hupper, hlower, ht⟩
  · exact .inl rfl
  · obtain ⟨offset, rfl, hoperand⟩ := decoded_operand ht
    change IndexedDigitOffset.decodeRequest p.place (some offset) = some (0, t) at ht
    have hg : p.group ≠ 0 := of_decide_eq_false hfirst
    refine .inr (.inl ?_)
    change t ≤ p.place + 4 at hupper
    change p.place ≤ t + 5 at hlower
    have hgroup : p.group - 1 + 1 = p.group := by omega
    simpa [step, RowInputRequest.inputAsk, hoperand, ht] using
      And.intro hgroup (And.intro hupper hlower)
  · obtain ⟨offset, rfl, hoperand⟩ := decoded_operand ht
    change IndexedDigitOffset.decodeRequest p.place (some offset) = some (1, t) at ht
    refine .inr (.inr ?_)
    change t + 3 * p.slack ≤ p.place + 4 at hupper
    change p.place ≤ t + 3 * p.slack + 5 at hlower
    simpa [step, RowInputRequest.inputAsk, hoperand, ht] using And.intro hupper hlower

private theorem saved_increment_group (m l N C : ℕ)
    (hbound : ∀ {p : DescriptorIncrementQuery} {z : (descriptorIncrementProc m l N).Z}
      {r : Option IndexedDigitOffset}, (descriptorIncrementProc m l N).Saves p z r →
      ((descriptorIncrementProc m l N).enc z).length +
        ((encOption encIndexedDigitOffset) r).length + 1 ≤ C * (p.slack + 1))
    {p : RowInputContext} {z : (proc m l N true).Z} {q : RowInputRequest}
    (h : (proc m l N true).Saves p z q) :
    let child := p.step q
    (child.group = p.group ∧ (q.call = .descriptor ∨ q.call = .noop)) ∧
    ((proc m l N true).enc z).length + (encRowInputRequest q).length + 1 ≤
      C * (p.slack + 1) + 1 + 4 * Nat.card RowInputCall := by
  obtain ⟨r, hr, rfl⟩ := h
  have hr' : (descriptorIncrementProc m l N).Saves (incrementParameters p) z r := hr
  have hsize := hbound hr'
  have hlen := RowInputRequest.length_request (RowInputRequest.incrementAsk r)
  have htag := length_encFinite_lt (α := RowInputCall) (RowInputRequest.incrementAsk r).call
  change ((proc m l N true).enc z).length + (encOption encIndexedDigitOffset r).length + 1 ≤
    C * (p.slack + 1) at hsize
  dsimp only
  have hoffset : (RowInputRequest.incrementAsk r).offset = r := rfl
  refine ⟨?_, by rw [hoffset] at hlen; omega⟩
  cases r with
  | none => exact ⟨rfl, .inr rfl⟩
  | some r => exact ⟨rfl, .inl rfl⟩

/-- A suspended descriptor request keeps the row's budget and group. The decoded index
and place fit the summation bound, including the four-place backward displacement. -/
theorem step_descriptor_bounds (m l N : ℕ) {p : RowInputContext} {q : RowInputRequest}
    {z : (proc m l N true).Z} (h : (proc m l N true).Saves p z q)
    (hq : q.call = .descriptor) :
    let child := p.step q
    child.call = .descriptor ∧ child.clock = p.clock ∧ child.group = p.group ∧
      child.operand < descCount m l N p.slack ∧
      child.place ≤ p.place + descriptorSumWidth m l N p.slack + 4 ∧
        p.place ≤ child.place + 4 := by
  obtain ⟨r, hr, rfl⟩ := h
  have hr' : (descriptorIncrementProc m l N).Saves (incrementParameters p) z r := hr
  rcases ((descriptorIncrementProc_saves m l N).choose_spec hr').2 with
    rfl | ⟨i, hi, t, ht, hplace, hback⟩
  · cases hq
  · have hoffset : (RowInputRequest.incrementAsk r).offset = r := rfl
    change (IndexedDigitOffset.decodeRequest p.place r) = some (i, t) at ht
    change i < descCount m l N p.slack at hi
    change t ≤ p.place + descriptorSumWidth m l N p.slack + 4 at hplace
    dsimp only [step]
    rw [hoffset, ht, hq]
    exact ⟨rfl, rfl, rfl, hi, hplace, hback⟩

/-- Every arithmetic call releases at least one group-slack charge in the estimator stack.
The local frame, saved child request and delimiter take space linear in that charge. -/
theorem proc_saves (m l N : ℕ) :
    ∃ C : ℕ, ∀ {increment : Bool} {p : RowInputContext} {q : RowInputRequest}
      {z : (proc m l N increment).Z}
      (hp : p.group < groups p.clock),
      p.call = (if increment then .increment else .input) →
      (proc m l N increment).Saves p z q →
      let next := p.step q
      ∃ hn : next.group < groups next.clock,
        p.slack + (next.level hn).rank ≤ (p.level hp).rank ∧
        ((proc m l N increment).enc z).length + (encRowInputRequest q).length + 1 ≤
          C * p.slack := by
  obtain ⟨C, hsize⟩ := descriptorIncrementProc_saves m l N
  let c := 4 * Nat.card RowInputCall + 1
  refine ⟨2 * C + 150 + c, fun {increment p q z} hp hcall h => ?_⟩
  let next := p.step q
  have hclock : next.clock = p.clock := rfl
  have hnextCall : next.call = q.call := step_call p q
  have hd : 0 < p.slack := dyadicSlack_pos _ _
  have pay (hn : next.group < groups next.clock)
      (hgroup : next.group + 1 = p.group ∨ (next.group = p.group ∧ tier p.call < tier q.call)) :
      p.slack + (next.level hn).rank ≤ (p.level hp).rank := by
    change (p.level hp).slack + (next.level hn).rank ≤ (p.level hp).rank
    apply RowCallLevel.slack_add_rank_le
    refine .inl ⟨hclock, ?_⟩
    rcases hgroup with hg | ⟨hg, ht⟩
    · exact .inr (Nat.lt_of_succ_le hg.le)
    · refine .inl ⟨hg, ?_⟩
      change tier p.call < tier next.call
      rw [hnextCall]
      exact ht
  have hc : c ≤ c * p.slack := Nat.le_mul_of_pos_right c hd
  have hc0 : c = 4 * Nat.card RowInputCall + 1 := rfl
  cases increment
  · obtain ⟨hr, hw⟩ := input_saves m l N h
    have hg : next.group + 1 = p.group ∨
        (next.group = p.group ∧ (q.call = .increment ∨ q.call = .noop)) := by
      rcases hr with hq | ⟨_, hq, _⟩ | ⟨hq, hgroup, _⟩
      · exact .inr ⟨by simp [next, step, hq], .inr hq⟩
      · exact .inl hq
      · exact .inr ⟨hgroup, .inl hq⟩
    have hn : next.group < groups next.clock := by
      rw [hclock]
      rcases hg with hg | ⟨hg, _⟩ <;> omega
    refine ⟨hn, pay hn (hg.imp_right ?_), ?_⟩
    · rintro ⟨hg, hc | hc⟩ <;> exact ⟨hg, by rw [hcall, hc]; decide⟩
    · rw [Nat.add_mul, Nat.add_mul]
      omega
  · obtain ⟨⟨hg, hk⟩, hw⟩ := saved_increment_group m l N C (fun hr => (hsize hr).1) h
    change next.group = p.group at hg
    have hn : next.group < groups next.clock := by rw [hclock, hg]; exact hp
    refine ⟨hn, pay hn (.inr ⟨hg, ?_⟩), ?_⟩
    · rcases hk with hk | hk <;> rw [hcall, hk] <;> decide
    · have hC : C * (p.slack + 1) ≤ 2 * C * p.slack := by
        rw [Nat.mul_comm 2 C, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
      rw [Nat.add_mul, Nat.add_mul]
      omega

private theorem inputAsk_encoded (t i : ℕ) :
    RowInputRequest.inputAsk (IndexedDigitOffset.ofRequest t (some (0, i))) =
      ⟨.previousEntry, IndexedDigitOffset.ofRequest t (some (0, i))⟩ ∧
    RowInputRequest.inputAsk (IndexedDigitOffset.ofRequest t (some (1, i))) =
      ⟨.increment, IndexedDigitOffset.ofRequest t (some (1, i))⟩ := by
  by_cases h : t ≤ i <;>
    simp [RowInputRequest.inputAsk, IndexedDigitOffset.ofRequest, h]

private theorem incrementAsk_encoded (t i j : ℕ) :
    RowInputRequest.incrementAsk (IndexedDigitOffset.ofRequest t (some (i, j))) =
      ⟨.descriptor, IndexedDigitOffset.ofRequest t (some (i, j))⟩ := by
  by_cases h : t ≤ j <;>
    simp [RowInputRequest.incrementAsk, IndexedDigitOffset.ofRequest, h]

private theorem step_encoded (p : RowInputContext) (tag : RowInputCall) (i t : ℕ) :
    p.step ⟨tag, IndexedDigitOffset.ofRequest p.place (some (i, t))⟩ =
      ⟨p.clock, if tag = .previousEntry then p.group - 1 else p.group, t, tag, i⟩ := by
  unfold step
  rw [IndexedDigitOffset.decodeRequest_ofRequest]
  rfl

private def incrementReply {S : Type} (p : RowInputContext)
    (read : RowInputContext → S → Dig × S) (q : RowInputRequest) (s : S) : Dig × S :=
  if q.call = .descriptor then read (p.step q) s else (zeroDig, s)

private noncomputable def runIncrement {S : Type} (m l N : ℕ) (p : RowInputContext)
    (read : RowInputContext → S → Dig × S) (s : S) : Dig × S :=
  ((proc m l N true).script p).run (incrementReply p read) s

private noncomputable def inputReply {S : Type} (m l N : ℕ) (p : RowInputContext)
    (read : RowInputContext → S → Dig × S) (q : RowInputRequest) (s : S) : Dig × S :=
  let next := p.step q
  match q.call with
  | .previousEntry => read next s
  | .increment => runIncrement m l N next read s
  | _ => (zeroDig, s)

/-- Run the row input and its descriptor sum. The external reader supplies previous entries
and individual descriptor contributions at their reconstructed coordinates. -/
noncomputable def run {S : Type} (m l N : ℕ) (p : RowInputContext)
    (read : RowInputContext → S → Dig × S) (s : S) : Dig × S :=
  ((proc m l N false).script p).run (inputReply m l N p read) s

/-- The scheduled increment computes the sum digit and restores the caller's state. -/
theorem runIncrement_spec {S : Type} (m l N : ℕ) (p : RowInputContext)
    (read : RowInputContext → S → Dig × S) (s : S) (term : ℕ → ℕ → Dig)
    (hterm : ∀ i < descCount m l N p.slack, ∀ t,
      read ⟨p.clock, p.group, t, .descriptor, i⟩ s = (term i t, s))
    (hnorm : |∑ i ∈ Finset.range (descCount m l N p.slack),
      streamVal (fun t => (term i t).val)| ≤ 1) :
    ((proc m l N true).script p).run
      (fun q state => if q.call = .descriptor then read (p.step q) state else (zeroDig, state)) s =
        (descriptorIncrementDigit m l N p.slack term p.place, s) := by
  change (((descriptorIncrementProc m l N).script (incrementParameters p)).mapAsk
    RowInputRequest.incrementAsk).run _ s = _
  rw [Proc.run_mapAsk RowInputRequest.incrementAsk _ (fun _ _ => rfl)]
  refine run_descriptorIncrementProc m l N _ _ _ _ ?_ rfl hnorm
  intro i hi j
  rw [incrementAsk_encoded]
  change read (p.step ⟨.descriptor, IndexedDigitOffset.ofRequest p.place (some (i, j))⟩) s = _
  rw [step_encoded]
  exact hterm i hi j

/-- The scheduled input read aligns the preceding entry with the current increment.
A first group issues no preceding-entry read. The supplied reads restore the state. -/
theorem runInput_spec {S : Type} (m l N : ℕ) (p : RowInputContext)
    (read : RowInputContext → S → Dig × S) (s : S) (previous increment : ℕ → Dig)
    (hprev : p.group ≠ 0 → ∀ t,
      read ⟨p.clock, p.group - 1, t, .previousEntry, 0⟩ s = (previous t, s))
    (hinc : ∀ t, read ⟨p.clock, p.group, t, .increment, 1⟩ s = (increment t, s))
    (hprevNorm : p.group ≠ 0 → |streamVal fun t => (previous t).val| ≤ 1)
    (hincNorm : |streamVal fun t => (increment t).val| ≤ 1) :
    ((proc m l N false).script p).run
      (fun q state => if q.call = .increment ∨ q.call = .previousEntry then
        read (p.step q) state else (zeroDig, state)) s =
        (retentionInputDigit (decide (p.group = 0)) p.slack previous increment p.place, s) := by
  change ((retentionInputProc.script (inputParameters p)).mapAsk
    RowInputRequest.inputAsk).run _ s = _
  rw [Proc.run_mapAsk RowInputRequest.inputAsk _ (fun _ _ => rfl)]
  refine run_retentionInputProc _ previous increment _ s
    (fun h => hprevNorm (of_decide_eq_false h)) hincNorm ?_ ?_ rfl
  · intro h t
    change (let ask := RowInputRequest.inputAsk (IndexedDigitOffset.ofRequest p.place (some (0, t)))
      if ask.call = .increment ∨ ask.call = .previousEntry then read (p.step ask) s
      else (zeroDig, s)) = _
    rw [(inputAsk_encoded p.place t).1]
    simp only [reduceCtorEq, or_true, ↓reduceIte, step_encoded]
    exact hprev (of_decide_eq_false h) t
  · intro t
    change (let ask := RowInputRequest.inputAsk (IndexedDigitOffset.ofRequest p.place (some (1, t)))
      if ask.call = .increment ∨ ask.call = .previousEntry then read (p.step ask) s
      else (zeroDig, s)) = _
    rw [(inputAsk_encoded p.place t).2]
    simp only [true_or, ↓reduceIte, step_encoded]
    exact hinc t

/-- The routed scans recover the previous entry and sum the numbered descriptors in the
specified units. The supplied leaves preserve the state. -/
theorem run_spec {S : Type} (m l N : ℕ) (p : RowInputContext)
    (read : RowInputContext → S → Dig × S) (s : S)
    (previous : ℕ → Dig) (term : ℕ → ℕ → Dig)
    (hprev : p.group ≠ 0 → ∀ t,
      read ⟨p.clock, p.group - 1, t, .previousEntry, 0⟩ s = (previous t, s))
    (hterm : ∀ i < descCount m l N p.slack, ∀ t,
      read ⟨p.clock, p.group, t, .descriptor, i⟩ s = (term i t, s))
    (hprevNorm : p.group ≠ 0 → |streamVal fun t => (previous t).val| ≤ 1)
    (hnorm : |∑ i ∈ Finset.range (descCount m l N p.slack),
      streamVal (fun t => (term i t).val)| ≤ 1) :
    run m l N p read s =
      (retentionInputDigit (decide (p.group = 0)) p.slack previous
        (descriptorIncrementDigit m l N p.slack term) p.place, s) := by
  let increment := descriptorIncrementDigit m l N p.slack term
  have hinc (t : ℕ) :
      runIncrement m l N ⟨p.clock, p.group, t, .increment, 1⟩ read s = (increment t, s) :=
    runIncrement_spec m l N ⟨p.clock, p.group, t, .increment, 1⟩ read s term hterm hnorm
  have hincNorm : |streamVal fun t => (increment t).val| ≤ 1 := by
    dsimp only [increment]
    rw [descriptorIncrementDigit_sum _ _ _ _ _ hnorm]
    exact hnorm
  let readInput (x : RowInputContext) :=
    if x.call = .increment then runIncrement m l N x read else read x
  have he : inputReply m l N p read =
      fun q state => if q.call = .increment ∨ q.call = .previousEntry then
        readInput (p.step q) state else (zeroDig, state) := by
    funext q state
    cases hq : q.call <;> simp [inputReply, hq, readInput, step]
  rw [run, he]
  exact runInput_spec m l N p readInput s previous increment
    (fun h t => by simpa [readInput] using hprev h t)
    (fun t => by simpa [readInput] using hinc t) hprevNorm hincNorm

/-- The delimited reconstructed coordinates followed by the request that selected them.
The stack already stores the request in its frame. -/
noncomputable abbrev encStackContext := encPair encRowInputContext encRowInputRequest

/-- The delimited row coordinates followed by the shared state. -/
noncomputable abbrev encLeafInput {S : Type} (encS : S ↪ List Bool) :=
  encPair encRowInputContext encS

private def procKind : RowInputCall → Option Bool
  | .input => some false
  | .increment => some true
  | _ => none

private def initialRequest : RowInputRequest := ⟨.input, none⟩

private def stackStep (p : RowInputContext × RowInputRequest) (q : RowInputRequest) :=
  (p.1.step q, q)

private theorem stackStep_space :
    ComputableInSpace (fun x : (RowInputContext × RowInputRequest) × RowInputRequest =>
      stackStep x.1 x.2) (encPair encStackContext encRowInputRequest) encStackContext
      fun x => (encPair encStackContext encRowInputRequest x).length :=
  let hr := snd encStackContext encRowInputRequest
  let hp := (fst encStackContext encRowInputRequest).fst'
  budget_prod (budget_comp_linear step_space (budget_prod hp hr)) hr

private theorem length_stackStep_le (p : RowInputContext × RowInputRequest) (q : RowInputRequest) :
    (encStackContext (stackStep p q)).length ≤ (encStackContext p).length +
      (2 * (4 * Nat.card RowInputCall + 4) + 1) * ((encRowInputRequest q).length + 1) := by
  have h := length_step_le p.1 q
  simp only [encStackContext, stackStep, length_encPair]
  rw [Nat.add_mul, one_mul, Nat.mul_assoc]
  omega

private noncomputable def stackProc (m l N : ℕ) (kind : Bool) :
    Proc encStackContext encRowInputRequest encDig encDig :=
  (proc m l N kind).comap Prod.fst (fst encRowInputContext encRowInputRequest)

private noncomputable abbrev encStackRegisters (m l N : ℕ) :=
  encPair encRowInputRequest (encList (encPair encRowInputRequest
    (encOption (encSigma (encFinite Bool) fun k => (stackProc m l N k).enc))))

private def readLeaf {α S : Type} (read : α → RowInputContext → S → Dig × S)
    (x : (RowInputContext × S) × α) : Dig × S :=
  let ((p, s), a) := x
  if p.call = .noop then (zeroDig, s) else read a p s

private theorem readLeaf_space {α S : Type} {encA : α ↪ List Bool} {encS : S ↪ List Bool}
    {read : α → RowInputContext → S → Dig × S}
    (hread : ComputableInSpace (fun ((p, s), a) => read a p s)
      (encPair (encLeafInput encS) encA) (encPair encDig encS)
      fun x => (encLeafInput encS x.1).length + Nat.log2 (encA x.2).length) :
    ComputableInSpace (readLeaf read) (encPair (encLeafInput encS) encA) (encPair encDig encS)
      fun x => (encLeafInput encS x.1).length + Nat.log2 (encA x.2).length := by
  let encR := encLeafInput encS
  have regs := budget_registers (encR := encR) (encA := encA) (.refl _)
  have hc := encRowInputContext_call_budget regs.fst'
  exact budget_iteProp
    (budget_finite (encC := encBool) (fun k : RowInputCall => decide (k = .noop)) hc)
    (budget_prod (budget_const zeroDig) regs.snd') hread

/-- Run the row-input arithmetic on the shared procedure stack. The only external operations
are the previous clamped entry and individual descriptor contributions. -/
noncomputable def system {α S : Type} (m l N : ℕ) (encA : α ↪ List Bool) (encS : S ↪ List Bool)
    (init : α → RowInputContext)
    (hinit : ComputableInSpace init encA encRowInputContext fun a => Nat.log2 (encA a).length)
    (read : α → RowInputContext → S → Dig × S)
    (hread : ComputableInSpace (fun ((p, s), a) => read a p s)
      (encPair (encLeafInput encS) encA) (encPair encDig encS)
      fun x => (encLeafInput encS x.1).length + Nat.log2 (encA x.2).length) :
    ProcSystem encA encStackContext encRowInputRequest encDig encS := by
  let initial a := (init a, initialRequest)
  have hpar := ProcSystem.reconstruct_space (encZ := encOption (encSigma (encFinite Bool)
    fun k => (stackProc m l N k).enc))
    (budget_prod hinit (budget_const (encB := encRowInputRequest) initialRequest))
    stackStep_space length_stackStep_le
  refine {
    κ := Bool
    finite := inferInstance
    kind := procKind ∘ RowInputRequest.call
    proc := fun k => (stackProc m l N k).raw
    par := ProcSystem.reconstruct initial stackStep
    leaf := fun ((regs, s), a) =>
      readLeaf read (((ProcSystem.reconstruct initial stackStep (regs, a)).1, s), a)
    kind_space := budget_finite procKind (encRowInputRequest_call_budget (budget_id (.refl _)))
    par_space := hpar
    leaf_space := ?_ }
  let encR := encStackRegisters m l N
  let encRegs := encPair encR encS
  have hregs := budget_registers (encR := encRegs) (encA := encA) (.refl _)
  have hprojection : ComputableInLogSpace (fun x => x.1.1) (encPair encRegs encA) encR :=
    (ComputableInLogSpace.fst encR encS).comp' (.fst encRegs encA)
  have hp := budget_subst hpar hprojection (.refl _) (.of_le fun x => by
    change (encR x.1.1).length + Nat.log2 (encA x.2).length ≤
      (encPair encR encS x.1).length + Nat.log2 (encA x.2).length
    have hl : (encPair encR encS x.1).length =
        2 * (encR x.1.1).length + (encS x.1.2).length + 1 := by
      rw [length_encPair]
      omega
    rw [hl]
    omega)
  exact budget_let (S := fun a => Nat.log2 (encA a).length)
    (budget_prod hp.fst' hregs.snd') (readLeaf_space hread) (.refl _)
    (.of_le fun _ => Nat.le_add_left _ _)

private noncomputable def localCharge (m l N : ℕ) : ℕ :=
  (proc_saves m l N).choose + (encRowInputRequest initialRequest).length

private noncomputable def stackCharge (m l N : ℕ) : ℕ := 3 * localCharge m l N + 16

private def legal (M C : ℕ) (p : RowInputContext × RowInputRequest) : Prop :=
  p.1.clock = M ∧ p.1.group < groups p.1.clock ∧
    (encRowInputRequest p.2).length ≤ C * p.1.slack

private def callRank (p : RowInputContext) : ℕ :=
  if h : p.group < groups p.clock then (p.level h).rank else 0

private theorem callRank_le (p : RowInputContext) : callRank p ≤ 8 * (p.clock + 1) := by
  unfold callRank
  split
  · exact Nat.sub_le _ _
  · omega

private theorem step_slack_ge (p : RowInputContext) (q : RowInputRequest) :
    p.slack ≤ (p.step q).slack := by
  have hg : (p.step q).group ≤ p.group := by
    change (if q.call = .previousEntry then p.group - 1 else p.group) ≤ p.group
    split_ifs
    · exact Nat.sub_le ..
    · exact le_rfl
  change 2 ^ (groups p.clock - (p.group + 1)) ≤ 2 ^ (groups p.clock - ((p.step q).group + 1))
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem call_eq_of_procKind {k : RowInputCall} {b : Bool} (h : procKind k = some b) :
    k = (if b then .increment else .input) := by
  cases k <;> cases b <;> simp [procKind] at h ⊢

private noncomputable def meaning {α S : Type}
    (m l N : ℕ) (encA : α ↪ List Bool) (encS : S ↪ List Bool)
    (init : α → RowInputContext)
    (hinit : ComputableInSpace init encA encRowInputContext fun a => Nat.log2 (encA a).length)
    (read : α → RowInputContext → S → Dig × S)
    (hread : ComputableInSpace (fun ((p, s), a) => read a p s)
      (encPair (encLeafInput encS) encA) (encPair encDig encS)
      fun x => (encLeafInput encS x.1).length + Nat.log2 (encA x.2).length)
    (a : α) (Inv : S → Prop) (V : ℕ) (hV : ∀ s, Inv s → (encS s).length ≤ V)
    (hInv : ∀ p s, p.call = .previousEntry ∨ p.call = .descriptor →
      Inv s → Inv (read a p s).2) :
    (system m l N encA encS init hinit read hread).Meaning a := by
  let P := system m l N encA encS init hinit read hread
  let M := (init a).clock
  let C := localCharge m l N
  let D := stackCharge m l N
  have hD : D = 3 * C + 16 := rfl
  have hC : (proc_saves m l N).choose ≤ C := Nat.le_add_right ..
  have hstamp (q : RowInputRequest) (l : List P.Frame) : (P.par ((q, l), a)).2 = q := rfl
  have hcall (q : RowInputRequest) (l : List P.Frame) : (P.par ((q, l), a)).1.call = q.call :=
    rfl
  refine {
    step := stackStep
    kind := fun p => procKind p.1.call
    leaf := fun p s => readLeaf read ((p.1, s), a)
    Legal := legal M C
    rank := fun p => callRank p.1
    need := fun p => D * callRank p.1
    Inv := Inv
    W := V + D * (M + 1)
    par_cons := ProcSystem.reconstruct_cons (fun a => (init a, initialRequest)) stackStep a
    kind_eq := fun q l _ => congrArg procKind (hcall q l).symm
    leaf_eq := fun _ _ _ _ _ _ => rfl
    leaf_inv := ?_
    state_le := fun s hs => (hV s hs).trans (Nat.le_add_right _ _)
    entry_le := ?_
    call := ?_ }
  · rintro ⟨p, q⟩ s _ hk hs
    by_cases h : p.call = .noop
    · simpa only [readLeaf, h, ↓reduceIte] using hs
    · have hreadCall : p.call = .previousEntry ∨ p.call = .descriptor := by
        cases hc : p.call <;> simp [procKind, hc] at hk h ⊢
      simpa only [readLeaf, h, ↓reduceIte] using hInv p s hreadCall hs
  · intro q l hp
    let p := (P.par ((q, l), a)).1
    have hq : (encRowInputRequest q).length ≤ C * p.slack :=
      (hstamp q l) ▸ hp.2.2
    have hd : p.slack ≤ M + 1 := by
      have hpM : p.clock = M := hp.1
      change dyadicSlack (groups p.clock) p.group ≤ M + 1
      rw [← hpM]
      exact dyadicSlack_groups_le ..
    have hd' := Nat.mul_le_mul_left C hd
    have hmargin := Nat.le_mul_of_pos_right 16 (Nat.succ_pos M)
    change (encPair encRowInputRequest (encOption P.encZ) (q, none)).length ≤ _
    simp only [length_encPair, encOption_none, List.length_nil]
    rw [hD, Nat.add_mul, Nat.mul_assoc]
    omega
  · intro q frames k z r hp hk hz
    let p := (P.par ((q, frames), a)).1
    have hpM : p.clock = M := hp.1
    have hpG : p.group < groups p.clock := hp.2.1
    have hq : (encRowInputRequest q).length ≤ C * p.slack := (hstamp q frames) ▸ hp.2.2
    have hk' : procKind p.call = some k := (hcall q frames).symm ▸ hk
    have hz' : (proc m l N k).Saves p z r := hz
    obtain ⟨hg, hrank, hs⟩ := (proc_saves m l N).choose_spec hpG (call_eq_of_procKind hk') hz'
    let next := p.step r
    have hc : ((proc m l N k).enc z).length + (encRowInputRequest r).length + 1 ≤
        C * p.slack := hs.trans (Nat.mul_le_mul_right _ hC)
    have hreq : (encRowInputRequest r).length ≤ C * next.slack := by
      exact (show (encRowInputRequest r).length ≤ C * p.slack by omega).trans
        (Nat.mul_le_mul_left _ (step_slack_ge p r))
    have hlink : p.slack + callRank next ≤ callRank p := by
      change p.slack + callRank (p.step r) ≤ callRank p
      simpa only [callRank, dite_eq_left hg, dite_eq_left hpG] using hrank
    have hpos : 0 < p.slack := dyadicSlack_pos _ _
    have hlt : callRank next < callRank p := by omega
    have htag : (encFinite Bool k).length ≤ 4 :=
      (length_encFinite_lt (α := Bool) k).le.trans (by simp)
    have hzlen : (P.encZ ⟨k, z⟩).length =
        2 * (encFinite Bool k).length + ((proc m l N k).enc z).length + 1 := by
      change (encSigma (encFinite Bool) (fun k => (stackProc m l N k).enc) ⟨k, z⟩).length = _
      rw [length_encSigma]
      change 2 * (encFinite Bool k).length + 1 + ((proc m l N k).enc z).length = _
      omega
    have hframe : (P.encFrame (q, some ⟨k, z⟩)).length + 1 ≤ D * p.slack := by
      change (encPair encRowInputRequest (encOption P.encZ) (q, some ⟨k, z⟩)).length + 1 ≤ _
      simp only [length_encPair, encOption_some, List.length_cons]
      rw [hzlen, hD, Nat.add_mul, Nat.mul_assoc]
      have hmargin := Nat.le_mul_of_pos_right 16 hpos
      omega
    have hd : p.slack ≤ M + 1 := hpM ▸ dyadicSlack_groups_le p.clock p.group
    have hW : (P.encFrame (q, some ⟨k, z⟩)).length ≤ V + D * (M + 1) :=
      (Nat.le_succ _).trans (hframe.trans ((Nat.mul_le_mul_left D hd).trans
        (Nat.le_add_left _ _)))
    have hpay : (P.encFrame (q, some ⟨k, z⟩)).length + 1 + D * callRank next ≤ D * callRank p :=
      calc
        _ ≤ D * p.slack + D * callRank next := Nat.add_le_add_right hframe _
        _ = D * (p.slack + callRank next) := (Nat.mul_add ..).symm
        _ ≤ _ := Nat.mul_le_mul_left _ hlink
    exact ⟨⟨hpM, hg, hreq⟩, hlt, hW, hpay⟩

private noncomputable def model {S : Type} (m l N : ℕ) (p : RowInputContext)
    (read : RowInputContext → S → Dig × S) (s : S) : Dig × S :=
  match p.call with
  | .input => run m l N p read s
  | .increment => runIncrement m l N p read s
  | .noop => (zeroDig, s)
  | _ => read p s

private theorem model_runsTo {S : Type} (m l N : ℕ) (p : RowInputContext × RowInputRequest)
    (read : RowInputContext → S → Dig × S) (s : S) {k : Bool}
    (hk : procKind p.1.call = some k) :
    (stackProc m l N k).raw.RunsTo p (fun q => model m l N (p.1.step q) read)
      ((stackProc m l N k).start p, none) s (model m l N p.1 read s) := by
  cases k
  · have hcall : p.1.call = .input := call_eq_of_procKind hk
    have hrun := (stackProc m l N false).runsTo_raw p (inputReply m l N p.1 read) s
    have he : ((stackProc m l N false).script p).run (inputReply m l N p.1 read) s =
        model m l N p.1 read s := by
      rw [model, hcall]
      rfl
    rw [he] at hrun
    refine (hrun.congr (Inv := fun _ => True) ?_ trivial).1
    intro z q state hz _
    change (proc m l N false).Saves p.1 z q at hz
    obtain ⟨r, _, rfl⟩ := hz
    refine ⟨?_, trivial⟩
    cases r with
    | none => rfl
    | some offset =>
      by_cases h : offset.operand = 0 <;>
        simp [inputReply, model, RowInputRequest.inputAsk, step, h]
  · have hcall : p.1.call = .increment := call_eq_of_procKind hk
    have hrun := (stackProc m l N true).runsTo_raw p (incrementReply p.1 read) s
    have he : ((stackProc m l N true).script p).run (incrementReply p.1 read) s =
        model m l N p.1 read s := by
      rw [model, hcall]
      rfl
    rw [he] at hrun
    refine (hrun.congr (Inv := fun _ => True) ?_ trivial).1
    intro z q state hz _
    change (proc m l N true).Saves p.1 z q at hz
    obtain ⟨r, _, rfl⟩ := hz
    refine ⟨?_, trivial⟩
    cases r <;> rfl

/-- The shared evaluator realizes the row-input run with workspace linear in the state budget
and logarithmic input space. The initializer provides the table clock in unary. The external
readers supply only preceding-group entries and descriptor contributions. -/
theorem computableInSpace_run {α S : Type} (m l N : ℕ)
    (encA : α ↪ List Bool) (encS : S ↪ List Bool) (init : α → RowInputContext)
    (hinit : ComputableInSpace init encA encRowInputContext fun a => Nat.log2 (encA a).length)
    (hgroup : ∀ a, (init a).group < groups (init a).clock)
    (read : α → RowInputContext → S → Dig × S)
    (hread : ComputableInSpace (fun ((p, s), a) => read a p s)
      (encPair (encLeafInput encS) encA) (encPair encDig encS)
      fun x => (encLeafInput encS x.1).length + Nat.log2 (encA x.2).length)
    (start : α → S) {B₀ V : α → ℕ} (hstart : ComputableInSpace start encA encS B₀)
    (Inv : α → S → Prop) (hstartInv : ∀ a, Inv a (start a))
    (hV : ∀ a s, Inv a s → (encS s).length ≤ V a)
    (hInv : ∀ a p s, p.call = .previousEntry ∨ p.call = .descriptor →
      Inv a s → Inv a (read a p s).2) :
    ComputableInSpace (fun a => run m l N {init a with call := .input, operand := 0}
      (read a) (start a)) encA (encPair encDig encS)
      fun a => B₀ a + V a + Nat.log2 (encA a).length := by
  let _ : Inhabited Dig := ⟨zeroDig⟩
  let P := system m l N encA encS init hinit read hread
  let X a := meaning m l N encA encS init hinit read hread a (Inv a) (V a) (hV a) (hInv a)
  let p a := P.par ((initialRequest, []), a)
  have hroot (a : α) : p a = ({init a with call := .input, operand := 0}, initialRequest) := rfl
  have hlegal (a : α) : (X a).Legal (p a) := by
    refine ⟨rfl, hgroup a, ?_⟩
    exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (dyadicSlack_pos _ _))
  have hcalls (a : α) := (X a).calls (fun c _ k _ s _ =>
    ⟨_, (stackProc m l N k).runsTo_raw c _ s⟩) initialRequest [] (hlegal a) (hstartInv a)
  have hmodel (a : α) :
      (X a).value (p a) (start a) = model m l N (p a).1 (read a) (start a) := by
    refine (X a).value_eq_of_spec (spec := fun c => model m l N c.1 (read a))
      ?_ ?_ ⟨hlegal a, initialRequest, [], rfl⟩ (hstartInv a)
    · intro c _ hk s _
      change procKind c.1.call = none at hk
      change readLeaf read ((c.1, s), a) = model m l N c.1 (read a) s
      cases hc : c.1.call <;> simp [procKind, model, readLeaf, hc] at hk ⊢
    · intro c _ k hk s _
      exact model_runsTo m l N c (read a) s hk
  let B a := B₀ a + V a + Nat.log2 (encA a).length
  have hbase : B₀ ≼ B := .of_le fun a => by dsimp [B]; omega
  have hstate : V ≼ B := .of_le fun a => by dsimp [B]; omega
  have hlog : (fun a => Nat.log2 (encA a).length) ≼ B := .of_le fun a => by dsimp [B]; omega
  have hstart' := budget_prod (budget_const (encB := encRowInputRequest) initialRequest)
    (hstart.weaken hbase)
  have hspace := P.computableInSpace hstart' (fun d => (length_encFinite_lt d).le) hcalls
  have hclock : (fun a => (init a).clock) ≼ B := by
    refine .trans ?_ hlog
    simpa only [encUnary_apply, List.length_replicate] using
      (encRowInputContext_clock_budget hinit).length_le
  let D := stackCharge m l N
  have hclock' : (fun a => (init a).clock + 1) ≼ B := hclock.add (.const 1 _)
  have hframe : (fun a => (X a).W) ≼ B := hstate.add (hclock'.const_mul D)
  have hneed : (fun a => (X a).need (p a)) ≼ B := by
    refine .trans (.of_le fun a => ?_) (hclock'.const_mul (D * 8))
    change D * callRank (p a).1 ≤ (D * 8) * ((init a).clock + 1)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (callRank_le _)
  refine (hspace.weaken ((((BigOLe.refl B).add hframe).add hneed).add hlog)).of_enc_eq ?_
  intro a
  apply congrArg (encPair encDig encS)
  symm
  change (X a).value (p a) (start a) = _
  rw [hmodel, hroot]
  rfl

end RowInputContext

end Matrix.HierarchyParams.H4RankEnvironment
