/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorPrefixCombine
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorLineDigits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcSystemEval
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CallBudget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcGuard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Reconstructing vector prefix calls

A prefix request carries a signed displacement from the waiting digit place. A group keeps the
prefix count it was selected from and reconstructs its slack from the table clock. A flat operand
records its displacement for the cursor test and earlier digit read. These requests suffice to
recompute the working context from the stack.

## Main results

* `VectorPrefixContext.budget_step`: advance a reconstructed context in the register budget.
* `VectorPrefixContext.length_step_le`: bound context growth by the size of the new request.
* `VectorPrefixProcKind.system`: run the prefix, group and operand procedures on a single stack.
* `VectorPrefixProcKind.proc_callRank_lt`: every saved request descends in the schedule's rank.
* `VectorPrefixProcKind.value_eq_runVectorPrefix`: the stack schedule computes the vector prefix.
* `VectorPrefixProcKind.computableInSpace_runVectorPrefix`: a linear workspace bound with a
  certified earlier-line reader.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib Cslib.RowCompression Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open Cslib.SignedDigitStream Cslib.StreamArithmetic

/-- The kinds of requests within one vector prefix evaluation. -/
inductive VectorPrefixCall where
  /-- Read a partial sum. A missing displacement starts at the initial partial sum. -/
  | prefixSum
  /-- Read the aligned group of the current prefix addition. -/
  | group
  /-- Read one flat operand of the group. -/
  | operand
  /-- Check the walk at the cursor. -/
  | check
  /-- Read the scheduled digit of the earlier line. -/
  | digit
  /-- Answer zero and preserve the cursor. -/
  | noop
  deriving Fintype

/-- A request tag and an optional relative operand place. -/
structure VectorPrefixRequest where
  /-- Which operation the evaluator requests. -/
  call : VectorPrefixCall
  /-- Relative place when the caller issues an arithmetic request. -/
  offset : Option IndexedDigitOffset

noncomputable section

/-- Frame the finite call tag before the optional signed binary operand displacement. -/
enc_structure encVectorPrefixRequest : VectorPrefixRequest where
  call : (encFinite VectorPrefixCall), offset : (encOption encIndexedDigitOffset)

end

/-- Parameters reconstructed while evaluating a single vector prefix. -/
structure VectorPrefixContext where
  /-- Budget of the vector table, encoded in unary to cover group reconstruction. -/
  clock : ℕ
  /-- Number of groups in the current prefix, including the selected group. -/
  count : ℕ
  /-- Digit place relative to the current arithmetic unit. -/
  place : ℕ
  /-- Whether the group request reached its first digit. -/
  aligned : Bool
  /-- The current request, so its encoding can be charged to the caller. -/
  request : VectorPrefixRequest
  /-- Flat operand request, retained while checking and reading the earlier line. -/
  pending : Option IndexedDigitOffset

noncomputable section

/-- Frame the unary clock, binary count and place, alignment bit and call tag before the operand. -/
enc_structure encVectorPrefixContext : VectorPrefixContext where
  clock : encUnary, count : encNat, place : encNat, aligned : encBool,
  request : encVectorPrefixRequest, pending : (encOption encIndexedDigitOffset)

end

namespace VectorPrefixContext

/-- The operation associated with this context. -/
abbrev call (p : VectorPrefixContext) : VectorPrefixCall := p.request.call

/-- The current group is the last one in the partial sum. -/
def slack (p : VectorPrefixContext) : ℕ := dyadicSlack (groups p.clock) (p.count - 1)

/-- The current group always contributes positive clock slack. -/
theorem slack_pos (p : VectorPrefixContext) : 0 < p.slack :=
  dyadicSlack_pos _ _

private def stepCall (lines : ℕ) (tag : VectorPrefixCall) (p : VectorPrefixContext)
    (q : Option IndexedDigitOffset) : VectorPrefixContext :=
  match tag with
  | .prefixSum =>
    match IndexedDigitOffset.decodeRequest p.place q with
    | none => p
    | some (_, j) => { p with count := p.count - 1, place := j }
  | .group =>
    let target := (IndexedDigitOffset.decodeRequest p.place q).bind fun (_, j) =>
      vecPrefixGroupPlace lines p.clock p.slack j
    { p with place := target.getD p.place, aligned := target.isSome }
  | .operand => { p with pending := q }
  | .check | .digit | .noop => p

/-- Interpret the compact request above its waiting caller. -/
def step (lines : ℕ) (p : VectorPrefixContext) (q : VectorPrefixRequest) : VectorPrefixContext :=
  { stepCall lines q.call p q.offset with request := q }

/-- The reconstructed context records the current request. -/
@[simp] theorem step_request (lines : ℕ) (p : VectorPrefixContext) (q : VectorPrefixRequest) :
    (p.step lines q).request = q := by simp [step]

/-- The group slack never exceeds the table clock plus one, including at the empty prefix. -/
theorem slack_le (p : VectorPrefixContext) : p.slack ≤ p.clock + 1 :=
  dyadicSlack_groups_le _ _

/-- Recover the group's binary slack from the current clock and prefix count. -/
theorem budget_slack {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {p : α → VectorPrefixContext}
    (hp : ComputableInSpace p enc encVectorPrefixContext S) :
    ComputableInSpace (fun x => (p x).slack) enc encNat S :=
  budget_groupSlack (budget_unaryToNat (encVectorPrefixContext_clock_budget hp))
    (budget_natPred (encVectorPrefixContext_count_budget hp))

/-- Bits needed for the current binary place and pending relative operand. -/
noncomputable def precisionLength (p : VectorPrefixContext) : ℕ :=
  (encNat p.place).length + (encOption encIndexedDigitOffset p.pending).length

/-- Relative replay increases the precision allowance by at most the encoded
request and one bit. In a group alignment the place can only decrease after decoding. -/
theorem step_precisionLength_le (lines : ℕ) (p : VectorPrefixContext)
    (q : VectorPrefixRequest) :
    (p.step lines q).precisionLength ≤ p.precisionLength +
      (encVectorPrefixRequest q).length + 1 := by
  obtain ⟨call, offset⟩ := q
  have hoff : (encOption encIndexedDigitOffset offset).length ≤
      (encVectorPrefixRequest ⟨call, offset⟩).length := by
    rw [encVectorPrefixRequest_apply]
    exact length_le_encPair_right (encFinite VectorPrefixCall)
      (encOption encIndexedDigitOffset) (call, offset)
  cases call with
  | prefixSum =>
    cases h : IndexedDigitOffset.decodeRequest p.place offset with
    | none =>
      simp only [step, stepCall, h, precisionLength]
      omega
    | some pos =>
      obtain ⟨i, j⟩ := pos
      have hbits := IndexedDigitOffset.size_decodeRequest_le h
      simp only [step, stepCall, h, precisionLength, length_encNat_eq_size]
      omega
  | group =>
    cases h : IndexedDigitOffset.decodeRequest p.place offset with
    | none =>
      simp only [step, stepCall, h, precisionLength, Option.bind_none, Option.getD_none]
      omega
    | some pos =>
      obtain ⟨i, j⟩ := pos
      cases hg : vecPrefixGroupPlace lines p.clock p.slack j with
      | none =>
        simp only [step, stepCall, h, hg, precisionLength, Option.bind_some, Option.getD_none]
        omega
      | some u =>
        have hbits := IndexedDigitOffset.size_decodeRequest_le h
        have hle := Nat.size_le_size
          (show u ≤ j from Nat.le.intro (vecPrefixGroupPlace_eq_some_iff.mp hg))
        simp only [step, stepCall, h, hg, Option.bind_some, Option.getD_some,
          precisionLength, length_encNat_eq_size]
        omega
  | operand =>
    simp only [step, stepCall, precisionLength]
    omega
  | check | digit | noop =>
    simp only [step, stepCall, precisionLength]
    omega

open Classical in
private theorem budget_stepCall (lines : ℕ) (tag : VectorPrefixCall) {α : Type}
    {enc : α ↪ List Bool} {S : α → ℕ} {p : α → VectorPrefixContext}
    {q : α → Option IndexedDigitOffset} (hp : ComputableInSpace p enc encVectorPrefixContext S)
    (hq : ComputableInSpace q enc (encOption encIndexedDigitOffset) S) :
    ComputableInSpace (fun x => stepCall lines tag (p x) (q x)) enc encVectorPrefixContext S := by
  let hM := encVectorPrefixContext_clock_budget hp
  let hcount := encVectorPrefixContext_count_budget hp
  let hplace := encVectorPrefixContext_place_budget hp
  let halign := encVectorPrefixContext_aligned_budget hp
  let hcall := encVectorPrefixContext_request_budget hp
  let hpending := encVectorPrefixContext_pending_budget hp
  let habs := IndexedDigitOffset.budget_decodeRequest hplace hq
  let hj := (budget_optionGetD (0, 0) habs).snd'
  cases tag with
  | prefixSum =>
    refine (budget_ite (budget_optionIsSome habs)
      (encVectorPrefixContext_mk_budget hM (budget_natPred hcount) hj halign hcall hpending)
      hp).of_enc_eq ?_
    intro x
    cases h : IndexedDigitOffset.decodeRequest (p x).place (q x) <;> simp [stepCall, h]
  | group =>
    let htarget := budget_ite (budget_optionIsSome habs)
      (budget_vecPrefixGroupPlace lines (budget_unaryToNat hM) (budget_slack hp) hj)
      (budget_const none)
    have he : ComputableInSpace (fun x => (IndexedDigitOffset.decodeRequest (p x).place (q x)).bind
        fun (_, j) => vecPrefixGroupPlace lines (p x).clock (p x).slack j)
        enc (encOption encNat) S := by
      refine htarget.of_enc_eq ?_
      intro x
      cases h : IndexedDigitOffset.decodeRequest (p x).place (q x) with
      | none => simp
      | some z => rcases z with ⟨i, j⟩; simp
    let hsome := budget_optionIsSome he
    let hd := budget_ite hsome (budget_optionGetD 0 he) hplace
    refine (encVectorPrefixContext_mk_budget hM hcount hd hsome hcall hpending).of_enc_eq ?_
    intro x
    cases h : IndexedDigitOffset.decodeRequest (p x).place (q x) with
    | none => simp [stepCall, h]
    | some z =>
      obtain ⟨i, j⟩ := z
      cases htarget' : vecPrefixGroupPlace lines (p x).clock (p x).slack j <;>
        simp [stepCall, h, htarget']
  | operand => exact encVectorPrefixContext_mk_budget hM hcount hplace halign hcall hq
  | check | digit | noop => exact hp

/-- Advance a reconstructed context with the stored call, in the same register budget. -/
theorem budget_step {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {p : α → VectorPrefixContext} {q : α → VectorPrefixRequest} (lines : ℕ)
    (hp : ComputableInSpace p enc encVectorPrefixContext S)
    (hq : ComputableInSpace q enc encVectorPrefixRequest S) :
    ComputableInSpace (fun x => (p x).step lines (q x)) enc encVectorPrefixContext S := by
  let tag := encVectorPrefixRequest_call_budget hq
  have h := finite_cases (tagEncoding := encFinite VectorPrefixCall)
    (branch := fun tag x => stepCall lines tag (p x) (q x).offset) tag
    (fun tag => budget_stepCall lines tag hp (encVectorPrefixRequest_offset_budget hq))
  exact encVectorPrefixContext_mk_budget (encVectorPrefixContext_clock_budget h)
    (encVectorPrefixContext_count_budget h) (encVectorPrefixContext_place_budget h)
    (encVectorPrefixContext_aligned_budget h) hq (encVectorPrefixContext_pending_budget h)

private theorem length_context (p : VectorPrefixContext) :
    (encVectorPrefixContext p).length =
      2 * p.clock + 2 * p.count.size + 2 * p.place.size +
        2 * (encVectorPrefixRequest p.request).length + 7 +
        (encOption encIndexedDigitOffset p.pending).length := by
  have hc := Nat.size_eq_bits_len p.count
  have hp := Nat.size_eq_bits_len p.place
  simp [encVectorPrefixContext_apply, encUnary_apply, encBool_apply]
  omega

private theorem length_offset_le (q : VectorPrefixRequest) :
    (encOption encIndexedDigitOffset q.offset).length ≤ (encVectorPrefixRequest q).length := by
  rw [encVectorPrefixRequest_apply, length_encPair]
  dsimp only
  omega

private theorem length_stepCall_le (lines : ℕ) (p : VectorPrefixContext)
    (q : VectorPrefixRequest) :
    (encVectorPrefixContext (stepCall lines q.call p q.offset)).length ≤
      (encVectorPrefixContext p).length + 2 * ((encVectorPrefixRequest q).length + 1) := by
  have hlen := length_offset_le q
  rcases q with ⟨tag, offset⟩
  cases tag with
  | prefixSum =>
    change (encVectorPrefixContext (stepCall lines .prefixSum p offset)).length ≤ _
    cases h : IndexedDigitOffset.decodeRequest p.place offset with
    | none => simp [stepCall, h]
    | some ij =>
      obtain ⟨i, j⟩ := ij
      have hj := IndexedDigitOffset.size_decodeRequest_le h
      have hc := Nat.size_le_size (Nat.sub_le p.count 1)
      simp only [stepCall, h, length_context]
      dsimp only at hlen ⊢
      omega
  | group =>
    change (encVectorPrefixContext (stepCall lines .group p offset)).length ≤ _
    cases h : IndexedDigitOffset.decodeRequest p.place offset with
    | none => simp [stepCall, h]
    | some ij =>
      obtain ⟨i, j⟩ := ij
      have hj := IndexedDigitOffset.size_decodeRequest_le h
      cases ht : vecPrefixGroupPlace lines p.clock p.slack j with
      | none => simp [stepCall, h, ht]
      | some u =>
        have hu := Nat.size_le_size (show u ≤ j from by
          have := vecPrefixGroupPlace_eq_some_iff.mp ht
          omega)
        simp only [stepCall, h, Option.bind_some, ht, Option.getD_some, length_context]
        dsimp only at hlen ⊢
        omega
  | operand =>
    simp only [stepCall, length_context]
    dsimp only at hlen
    omega
  | check | digit | noop =>
    simp only [stepCall]
    omega

/-- Recomputing a child can add only a constant times the length of its request to the
encoded context. No frame has to keep a copy of the absolute place or unary clock. -/
theorem length_step_le (lines : ℕ) (p : VectorPrefixContext) (q : VectorPrefixRequest) :
    (encVectorPrefixContext (p.step lines q)).length ≤
      (encVectorPrefixContext p).length + 4 * ((encVectorPrefixRequest q).length + 1) := by
  let next := stepCall lines q.call p q.offset
  have hnext := length_stepCall_le lines p q
  have hstamp : (encVectorPrefixContext (p.step lines q)).length ≤
      (encVectorPrefixContext next).length + 2 * (encVectorPrefixRequest q).length := by
    simp only [step, length_context, next]
    omega
  change (encVectorPrefixContext next).length ≤ _ at hnext
  omega

/-- Recover the pending earlier operand from its compact request and the current group place. -/
noncomputable def operandPlan (walk : ℕ) (p : VectorPrefixContext) : Option VecGroupDigitPlan :=
  vectorOperandPlan p.clock walk p.slack p.place p.pending

/-- The state-reading check retains the operand selected by its caller. -/
theorem operandPlan_step_check (walk lines : ℕ) (p : VectorPrefixContext) :
    (p.step lines ⟨.check, none⟩).operandPlan walk = p.operandPlan walk := by
  cases p
  rfl

/-- Bound the admitted operand clock, walk length and encoded place. -/
theorem operandPlan_bounds (walk : ℕ) {p : VectorPrefixContext} {plan : VecGroupDigitPlan}
    (h : p.operandPlan walk = some plan) :
    plan.digit.walk.clock + p.slack ≤ p.clock ∧
      plan.digit.walk.word.length ≤ 4 * walk * p.slack ∧
      (encNat plan.digit.place).length ≤
        (encNat p.place).length + (encOption encIndexedDigitOffset p.pending).length + 1 :=
  vectorOperandPlan_bounds p.clock walk p.slack p.place p.pending h

/-- The unary table clock pays for decoding the group word, even on an arbitrary stack. -/
theorem budget_operandPlan {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {p : α → VectorPrefixContext} (walk : ℕ)
    (hp : ComputableInSpace p enc encVectorPrefixContext S) :
    ComputableInSpace (fun x => (p x).operandPlan walk) enc (encOption encVecGroupDigitPlan) S := by
  have hM := encVectorPrefixContext_clock_budget hp
  refine budget_vectorOperandPlan walk (budget_unaryToNat hM) (budget_slack hp)
    (encVectorPrefixContext_place_budget hp) (encVectorPrefixContext_pending_budget hp) ?_
  refine .trans ⟨1, fun x => ?_⟩ hM.length_le
  simpa only [one_mul, encUnary_apply, List.length_replicate] using (p x).slack_le

private theorem slack_budget_unary (p : VectorPrefixContext) :
    p.slack ≤ (encVectorPrefixContext p).length := by
  rw [length_context]
  have := p.slack_le
  omega

private theorem budget_groupParameters :
    ComputableInSpace (fun p : VectorPrefixContext => (p.slack, p.place))
      encVectorPrefixContext (encPair encUnary encNat)
      fun p => (encVectorPrefixContext p).length := by
  have hp := budget_id (enc := encVectorPrefixContext) (.refl _)
  have hd := budget_comp (of_inO ComputableInO.natToUnary) (budget_slack hp)
    (.of_le slack_budget_unary)
  exact budget_prod hd (encVectorPrefixContext_place_budget hp)

end VectorPrefixContext

/-- The stateful leaves of the vector prefix. The test preserves the state, and the operand
procedure must pass that test before requesting the earlier line digit. -/
noncomputable def VectorPrefixContext.readLeaf {S : Type} (p : VectorPrefixContext)
    (a : VecCallData)
    (P m walk x : ℕ) (line : VecGroupDigitCall → S → Dig × S) (s : S) : Dig × S :=
  match p.call with
  | .check => (p.operandPlan walk).elim (zeroDig, s) fun o =>
      a.groupOperandAnswer P m x line o .check s
  | .digit => (p.operandPlan walk).elim (zeroDig, s) fun o =>
      a.groupOperandAnswer P m x line o .digit s
  | _ => (zeroDig, s)

namespace VectorPrefixContext

variable {m : ℕ}

/-- The current prefix context, the owning vector, and the field modulus.
The modulus is binary and the table clock in the prefix context is unary. -/
noncomputable abbrev encDetectorLineRegisters :=
  encPair encVectorPrefixContext (encPair encVecCallData encNat)

/-- A ready detector digit looks up the score rank after replaying its walk.
The vector operand controller performs the cursor test before issuing the digit
request. The score row uses the environment and clock reached by that walk. -/
noncomputable def detectorRankAddress (walk scale : ℕ)
    (p : VectorPrefixContext) (vector : VecCallData) (modulus : ℕ) :
    Option (DetectorRankCall m) :=
  match p.call with
  | .digit => (p.operandPlan walk).bind fun plan =>
    DetectorRankCall.ofLine scale (plan.target vector modulus)
  | _ => none

/-- Replaying the walk and recovering the rank address uses the live register budget. -/
theorem detectorRankAddress_space (walk scale : ℕ) :
    ComputableInSpace
      (fun (p, vector, modulus) => detectorRankAddress (m := m) walk scale p vector modulus)
      encDetectorLineRegisters (encOption encDetectorRankCall)
      fun x => (encDetectorLineRegisters x).length := by
  let input := encPair encVecCallData encNat
  let current := fst encVectorPrefixContext input
  let plan := budget_operandPlan walk current
  let tag := encVectorPrefixRequest_call_budget (encVectorPrefixContext_request_budget current)
  let valid := budget_finite (encC := encBool) (fun q : VectorPrefixCall => match q with
    | .digit => true
    | _ => false) tag
  let read := snd input encVecGroupDigitPlan
  let call := VecGroupDigitPlan.budget_target read (fst input encVecGroupDigitPlan).fst'
    (fst input encVecGroupDigitPlan).snd'
  let target := DetectorRankCall.budget_ofLine (m := m) call (budget_const scale)
  have pick := optionElimSnd (budget_const none) target
  refine (budget_ite valid (budget_comp_linear pick
    (budget_prod (snd encVectorPrefixContext input) plan)) (budget_const none)).of_enc_eq ?_
  rintro ⟨p, vector, modulus⟩
  cases h : p.call <;> cases hp : p.operandPlan walk <;> simp [detectorRankAddress, h, hp]

/-- A successful detector request has a waiting digit tag, a replayed operand plan,
and a rank address in that operand's moved vector context. -/
theorem detectorRankAddress_eq_some_iff (walk scale : ℕ)
    {p : VectorPrefixContext} {vector : VecCallData} {modulus : ℕ} {q : DetectorRankCall m} :
    detectorRankAddress walk scale p vector modulus = some q ↔
      p.call = .digit ∧ ∃ plan, p.operandPlan walk = some plan ∧
        DetectorRankCall.ofLine scale (plan.target vector modulus) = some q := by
  cases h : p.call <;> simp [detectorRankAddress, h, Option.bind_eq_some_iff]

/-- Every detector rank request spends the vector group's slack. Its row
retains the lower walk clock recovered from the saved operand. -/
theorem detectorRankAddress_clock_add_slack_le (walk scale : ℕ)
    {p : VectorPrefixContext} {vector : VecCallData} {modulus : ℕ} {q : DetectorRankCall m}
    (h : detectorRankAddress walk scale p vector modulus = some q) :
    q.score.clock + p.slack ≤ p.clock := by
  obtain ⟨_, plan, hp, hq⟩ := (detectorRankAddress_eq_some_iff walk scale).mp h
  rw [DetectorRankCall.clock_ofLine hq, VecGroupDigitPlan.target_clock]
  exact (operandPlan_bounds walk hp).1

section
variable {Q B : Type} {eq : Q ↪ List Bool} {eb : B ↪ List Bool}
  (walk scale : ℕ) (route : DetectorRankCall m → Q) (idle : Q) (zero : B)
  (routeSpace : ComputableInSpace route encDetectorRankCall eq
    fun x => (encDetectorRankCall x).length)

private noncomputable def detectorAddress (x : VectorPrefixContext × VecCallData × ℕ) :=
  detectorRankAddress (m := m) walk scale x.1 x.2.1 x.2.2

/-- Turn the detector digit leaf into one scored-stack call. A digit before
the line's delay or a missing plan returns zero without suspending. The request
encoder may use a tag alone and recover the address from the waiting frame. -/
noncomputable def detectorRankProc : Proc encDetectorLineRegisters eq eb eb :=
  let address := detectorRankAddress_space (m := m) walk scale
  let ask := budget_comp_linear (optionElim idle routeSpace) address
  (Proc.ask (fun x => (detectorAddress (m := m) walk scale x).elim idle route)
    Prod.snd ask (snd _ eb)).guard zero (budget_optionIsSome address)

/-- The controller forwards the rank result and its state. Off the detector
line it returns the signed zero and preserves the caller's state. -/
theorem detectorRankProc_runsTo {S : Type} (p : VectorPrefixContext)
    (vector : VecCallData) (modulus : ℕ) (oracle : Q → S → B × S) (s : S) :
    let proc := detectorRankProc (eb := eb) walk scale route idle zero routeSpace
    let x := (p, vector, modulus)
    proc.raw.RunsTo x oracle (proc.start x, none) s
      ((detectorRankAddress walk scale p vector modulus).elim (zero, s)
        (fun addr => oracle (route addr) s)) := by
  intro proc x
  have ran := proc.runsTo_raw x oracle s
  suffices eq : (proc.script x).run oracle s =
      (detectorAddress (m := m) walk scale x).elim (zero, s)
        (fun addr => oracle (route addr) s) by
    exact eq ▸ ran
  dsimp only [proc, detectorRankProc]
  rw [Proc.run_guard]
  change (if (detectorAddress (m := m) walk scale x).isSome then _ else _) = _
  cases h : detectorAddress (m := m) walk scale x with
  | none => rfl
  | some addr =>
    simp only [Option.isSome_some, ↓reduceIte, Option.elim_some]
    change oracle ((detectorAddress (m := m) walk scale x).elim idle route) s = _
    rw [h]
    rfl

/-- A detector rank suspends an empty local frame and issues its replayed
request. The common stack still pays for the framing and the request tag. -/
theorem detectorRankProc_saves (p : VectorPrefixContext) (vector : VecCallData) (modulus : ℕ) :
    let proc := detectorRankProc (eb := eb) walk scale route idle zero routeSpace
    ∀ z q, proc.Saves (p, vector, modulus) z q →
      (proc.enc z).length = 0 ∧
        ∃ addr, detectorRankAddress walk scale p vector modulus = some addr ∧
          q = route addr := by
  intro proc z q saved
  let address := detectorAddress (m := m) walk scale (p, vector, modulus)
  change (if address.isSome then q = address.elim idle route else False) at saved
  cases h : address with
  | none => simp [h] at saved
  | some addr => exact ⟨rfl, addr, h, by simpa [h] using saved⟩

end
end VectorPrefixContext

namespace VectorPrefixRequest

private def prefixAsk (q : Option IndexedDigitOffset) : VectorPrefixRequest :=
  match q with
  | none => ⟨.noop, none⟩
  | some r =>
    if r.operand = 0 then ⟨.group, q⟩
    else if r.operand = 1 then ⟨.prefixSum, q⟩
    else ⟨.noop, none⟩

private def groupAsk (q : Option IndexedDigitOffset) : VectorPrefixRequest :=
  if q.isSome then ⟨.operand, q⟩ else ⟨.noop, none⟩

private def operandAsk : VectorOperandRequest → VectorPrefixRequest
  | .check => ⟨.check, none⟩
  | .digit => ⟨.digit, none⟩
  | .resume => ⟨.noop, none⟩

private theorem budget_prefixAsk {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {q : α → Option IndexedDigitOffset}
    (hq : ComputableInSpace q enc (encOption encIndexedDigitOffset) S) :
    ComputableInSpace (fun x => prefixAsk (q x)) enc encVectorPrefixRequest S := by
  let operand := encIndexedDigitOffset_operand_budget (budget_optionGetD ⟨0, false, 0⟩ hq)
  let hcall (tag : VectorPrefixCall) := encVectorPrefixRequest_mk_budget (budget_const tag) hq
  have hzero : ComputableInSpace (fun _ : α => ⟨.noop, none⟩) enc encVectorPrefixRequest S :=
    budget_const (⟨.noop, none⟩ : VectorPrefixRequest)
  refine (budget_ite (budget_optionIsSome hq)
    (budget_ite (budget_natEq operand (budget_const 0)) (hcall .group)
      (budget_ite (budget_natEq operand (budget_const 1)) (hcall .prefixSum) hzero)) hzero
      ).of_enc_eq ?_
  intro x
  cases h : q x with
  | none => simp [prefixAsk]
  | some r =>
    by_cases h0 : r.operand = 0
    · simp [prefixAsk, h0]
    · by_cases h1 : r.operand = 1 <;> simp [prefixAsk, h0, h1]

private theorem budget_groupAsk {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {q : α → Option IndexedDigitOffset}
    (hq : ComputableInSpace q enc (encOption encIndexedDigitOffset) S) :
    ComputableInSpace (fun x => groupAsk (q x)) enc encVectorPrefixRequest S :=
  budget_ite (budget_optionIsSome hq)
    (encVectorPrefixRequest_mk_budget (budget_const VectorPrefixCall.operand) hq)
    (budget_const (encB := encVectorPrefixRequest) ⟨.noop, none⟩)

end VectorPrefixRequest

/-- Arithmetic procedures in the vector-prefix schedule. The other requests are leaves. -/
inductive VectorPrefixProcKind where
  /-- Sum a group and the earlier prefix. -/
  | prefixSum
  /-- Scan the current group's operands. -/
  | group
  /-- Read a guarded operand. -/
  | operand
  deriving Fintype

namespace VectorPrefixProcKind

/-- Decode the procedure kind without reconstructing the context. -/
def ofCall : VectorPrefixCall → Option VectorPrefixProcKind
  | .prefixSum => some .prefixSum
  | .group => some .group
  | .operand => some .operand
  | .check | .digit | .noop => none

/-- The walk check is handled by the state-reading leaf. -/
theorem ofCall_check : ofCall .check = none := by simp [ofCall]

private noncomputable def prefixSumProc :
    Proc encVectorPrefixContext encVectorPrefixRequest encDig encDig :=
  let hp := budget_id (enc := encVectorPrefixContext) (.refl _)
  let it := vectorPrefixFoldProc.comap VectorPrefixContext.place
    (encVectorPrefixContext_place_budget hp)
  let enabled := budget_boolNot (budget_natEq (encVectorPrefixContext_count_budget hp)
    (budget_const 0))
  (it.guard zeroDig enabled).mapAsk (fun (_, q) => VectorPrefixRequest.prefixAsk q)
    (VectorPrefixRequest.budget_prefixAsk
      (snd encVectorPrefixContext (encOption encIndexedDigitOffset)))

private noncomputable def groupProc (lines walk : ℕ) :
    Proc encVectorPrefixContext encVectorPrefixRequest encDig encDig :=
  let hp := budget_id (enc := encVectorPrefixContext) (.refl _)
  let it := (vectorGroupProc lines walk).comap (fun p => (p.slack, p.place))
    VectorPrefixContext.budget_groupParameters
  (it.guard zeroDig (encVectorPrefixContext_aligned_budget hp)).mapAsk
    (fun (_, q) => VectorPrefixRequest.groupAsk q)
    (VectorPrefixRequest.budget_groupAsk
      (snd encVectorPrefixContext (encOption encIndexedDigitOffset)))

private noncomputable def operandProc (walk : ℕ) :
    Proc encVectorPrefixContext encVectorPrefixRequest encDig encDig :=
  let hp := budget_id (enc := encVectorPrefixContext) (.refl _)
  let hplan := VectorPrefixContext.budget_operandPlan walk hp
  let hpos := encVecGroupDigitPlan_positive_budget
    (budget_optionGetD ⟨0, false, ⟨⟨0, []⟩, 0⟩⟩ hplan)
  let it := vectorOperandProc.comap _ hpos
  (it.guard zeroDig (budget_optionIsSome hplan)).mapAsk
    (fun (_, q) => VectorPrefixRequest.operandAsk q)
    (budget_finite VectorPrefixRequest.operandAsk
      (snd encVectorPrefixContext encVectorOperandRequest))

/-- The native procedure for each vector prefix operation, using the reconstructed parameters. -/
noncomputable def proc (lines walk : ℕ) : VectorPrefixProcKind →
    Proc encVectorPrefixContext encVectorPrefixRequest encDig encDig
  | .prefixSum => prefixSumProc
  | .group => groupProc lines walk
  | .operand => operandProc walk

private theorem prefix_script (p : VectorPrefixContext) :
    prefixSumProc.script p = if p.count = 0 then .ret zeroDig
      else (vectorPrefixFoldProc.script p.place).mapAsk VectorPrefixRequest.prefixAsk := by
  by_cases h : p.count = 0
  · simp only [prefixSumProc, Proc.mapAsk, Proc.guard, h, decide_true, Bool.not_true,
      Bool.false_eq_true, ite_false, ite_true]
    rfl
  · simp [prefixSumProc, Proc.mapAsk, Proc.guard, Proc.comap, h]

private theorem group_script (lines walk : ℕ) (p : VectorPrefixContext) :
    (groupProc lines walk).script p = if p.aligned then
      ((vectorGroupProc lines walk).script (p.slack, p.place)).mapAsk VectorPrefixRequest.groupAsk
      else .ret zeroDig := by
  by_cases h : p.aligned
  · simp [groupProc, Proc.mapAsk, Proc.guard, Proc.comap, h]
  · simp only [groupProc, Proc.mapAsk, Proc.guard, ite_eq_right h]
    rfl

private theorem operand_script (walk : ℕ) (p : VectorPrefixContext) :
    (operandProc walk).script p = match p.operandPlan walk with
      | none => .ret zeroDig
      | some o => (vectorOperandProc.script o.positive).mapAsk VectorPrefixRequest.operandAsk := by
  cases h : p.operandPlan walk with
  | none =>
    simp only [operandProc, Proc.mapAsk, Proc.guard, h, Option.isSome_none,
      Bool.false_eq_true, ite_false]
    rfl
  | some _ => simp [operandProc, Proc.mapAsk, Proc.guard, Proc.comap, h]

/-- Evaluate the vector operation selected by the current scheduled context. -/
noncomputable def scheduledValue {S : Type} (a : VecCallData) (P m lines walk x : ℕ)
    (line : VecGroupDigitCall → S → Dig × S) (p : VectorPrefixContext) (s : S) : Dig × S :=
  match p.call with
  | .prefixSum => a.runVectorPrefix P m lines walk x line p.count p.place s
  | .group =>
    if p.aligned then a.runVectorGroup P m lines walk x p.slack p.place line s else (zeroDig, s)
  | .operand => a.runGroupOperand P m x line (p.operandPlan walk) s
  | .check | .digit | .noop => p.readLeaf a P m walk x line s

private theorem prefixAnswer_eq {S : Type} (a : VecCallData) (P m lines walk x n : ℕ)
    (line : VecGroupDigitCall → S → Dig × S) (p : VectorPrefixContext) (hclock : p.clock = a.clock)
    (hcount : p.count = n + 1) (r : Option IndexedDigitOffset) (s : S) :
    scheduledValue a P m lines walk x line (p.step lines (VectorPrefixRequest.prefixAsk r)) s =
      a.prefixReply P m lines walk x (n + 1) line
        (fun child => a.runVectorPrefix P m lines walk x line n child.place)
        (IndexedDigitOffset.decodeRequest p.place r) s := by
  cases r with
  | none =>
    simp [scheduledValue, VectorPrefixContext.readLeaf, VectorPrefixContext.step,
      VectorPrefixContext.stepCall, VectorPrefixRequest.prefixAsk, VecCallData.prefixReply,
      vecPrefixTarget, IndexedDigitOffset.decodeRequest]
  | some o =>
    by_cases h0 : o.operand = 0
    · let j := if o.forward then p.place + o.distance else p.place - o.distance
      have he : IndexedDigitOffset.decodeRequest p.place (some o) = some (0, j) := by
        simp [IndexedDigitOffset.decodeRequest, h0, j]
      cases ht : vecPrefixGroupPlace lines p.clock (dyadicSlack (groups p.clock) n) j <;>
        simp [scheduledValue, VectorPrefixContext.step, VectorPrefixContext.stepCall,
          VectorPrefixRequest.prefixAsk, VecCallData.prefixReply, vecPrefixTarget,
          h0, he, ht, ← hclock, hcount, VectorPrefixContext.slack]
    · by_cases h1 : o.operand = 1
      · simp [scheduledValue, VectorPrefixContext.step, VectorPrefixContext.stepCall,
          VectorPrefixRequest.prefixAsk, VecCallData.prefixReply, vecPrefixTarget,
          IndexedDigitOffset.decodeRequest, h1, hcount]
      · simp [scheduledValue, VectorPrefixContext.readLeaf, VectorPrefixContext.step,
          VectorPrefixContext.stepCall, VectorPrefixRequest.prefixAsk, VecCallData.prefixReply,
          vecPrefixTarget, IndexedDigitOffset.decodeRequest, h0, h1, hcount]

private theorem groupAnswer_eq {S : Type} (a : VecCallData) (P m lines walk x : ℕ)
    (line : VecGroupDigitCall → S → Dig × S) (p : VectorPrefixContext) (hclock : p.clock = a.clock)
    (r : Option IndexedDigitOffset) (s : S) :
    scheduledValue a P m lines walk x line (p.step lines (VectorPrefixRequest.groupAsk r)) s =
      a.runGroupOperand P m x line (vectorOperandPlan a.clock walk p.slack p.place r) s := by
  cases r with
  | none => simp [scheduledValue, VectorPrefixContext.step, VectorPrefixContext.stepCall,
      VectorPrefixRequest.groupAsk, VectorPrefixContext.readLeaf, VecCallData.runGroupOperand,
      vectorOperandPlan, IndexedDigitOffset.decodeRequest]
  | some o => simp [scheduledValue, VectorPrefixContext.step, VectorPrefixContext.stepCall,
      VectorPrefixRequest.groupAsk, VectorPrefixContext.operandPlan, VectorPrefixContext.slack,
      hclock]

private theorem operandAnswer_eq {S : Type} (a : VecCallData) (P m lines walk x : ℕ)
    (line : VecGroupDigitCall → S → Dig × S) (p : VectorPrefixContext) (o : VecGroupDigitPlan)
    (ho : p.operandPlan walk = some o) (r : VectorOperandRequest) (s : S) :
    scheduledValue a P m lines walk x line (p.step lines (VectorPrefixRequest.operandAsk r)) s =
      a.groupOperandAnswer P m x line o r s := by
  have h := ho
  simp only [VectorPrefixContext.operandPlan, VectorPrefixContext.slack] at h
  cases r <;> simp [scheduledValue, VectorPrefixContext.step, VectorPrefixContext.stepCall,
    VectorPrefixRequest.operandAsk, VectorPrefixContext.readLeaf, VectorPrefixContext.operandPlan,
    VectorPrefixContext.slack, h, VecCallData.groupOperandAnswer]

private theorem run_model {S : Type} (a : VecCallData) (P m lines walk x : ℕ)
    (line : VecGroupDigitCall → S → Dig × S) (p : VectorPrefixContext) (hclock : p.clock = a.clock)
    (k : VectorPrefixProcKind) (hk : ofCall p.call = some k) (s : S) :
    ((proc lines walk k).script p).run (fun q =>
      scheduledValue a P m lines walk x line (p.step lines q)) s =
        scheduledValue a P m lines walk x line p s := by
  cases k with
  | prefixSum =>
    have hp : p.call = .prefixSum := by cases h : p.call <;> simp [ofCall, h] at hk ⊢
    change (prefixSumProc.script p).run _ s = _
    rw [prefix_script]
    cases hn : p.count with
    | zero => simp [scheduledValue, hp, hn, VecCallData.runVectorPrefix, Script.run_ret]
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      unfold scheduledValue at ⊢
      rw [hp, hn, VecCallData.runVectorPrefix]
      exact Proc.run_mapAsk VectorPrefixRequest.prefixAsk (vectorPrefixFoldProc.script p.place)
        (prefixAnswer_eq a P m lines walk x n line p hclock hn) s
  | group =>
    have hp : p.call = .group := by cases h : p.call <;> simp [ofCall, h] at hk ⊢
    change ((groupProc lines walk).script p).run _ s = _
    rw [group_script]
    by_cases ha : p.aligned
    · simp only [ha, ↓reduceIte]
      unfold scheduledValue at ⊢
      rw [hp]
      simp only [ha, ↓reduceIte, VecCallData.runVectorGroup]
      exact Proc.run_mapAsk VectorPrefixRequest.groupAsk
        ((vectorGroupProc lines walk).script (p.slack, p.place))
        (groupAnswer_eq a P m lines walk x line p hclock) s
    · simp [scheduledValue, hp, ha, Script.run_ret]
  | operand =>
    have hp : p.call = .operand := by cases h : p.call <;> simp [ofCall, h] at hk ⊢
    change ((operandProc walk).script p).run _ s = _
    rw [operand_script]
    cases ho : p.operandPlan walk with
    | none => simp [scheduledValue, hp, ho, VecCallData.runGroupOperand, Script.run_ret]
    | some o =>
      unfold scheduledValue at ⊢
      rw [hp, ho, VecCallData.runGroupOperand]
      exact Proc.run_mapAsk VectorPrefixRequest.operandAsk (vectorOperandProc.script o.positive)
        (operandAnswer_eq a P m lines walk x line p o ho) s

/-- The arithmetic controller realizes its scheduled operation when its
replies supply the same specification at each reconstructed child context. -/
theorem scheduledValue_runsTo {S : Type} (a : VecCallData) (P m lines walk x : ℕ)
    (line : VecGroupDigitCall → S → Dig × S) (p : VectorPrefixContext)
    (hclock : p.clock = a.clock) (k : VectorPrefixProcKind) (hk : ofCall p.call = some k) (s : S) :
    let controller := proc lines walk k
    controller.raw.RunsTo p (fun q => scheduledValue a P m lines walk x line (p.step lines q))
      (controller.start p, none) s (scheduledValue a P m lines walk x line p s) := by
  intro controller
  have result := run_model a P m lines walk x line p hclock k hk s
  exact result ▸ controller.runsTo_raw p
    (fun q => scheduledValue a P m lines walk x line (p.step lines q)) s

/-- The current request followed by the waiting frames, where each frame stores its request
and an optional tagged arithmetic state. -/
noncomputable abbrev encRegisters (lines walk : ℕ) :=
  encPair encVectorPrefixRequest (encList (encPair encVectorPrefixRequest
    (encOption (encSigma (encFinite VectorPrefixProcKind) fun k => (proc lines walk k).enc))))

/-- The reconstructed parameters and current request, framed before the shared state. -/
noncomputable abbrev encLeafRegisters {σ : Type} (encS : σ ↪ List Bool) :=
  encPair (encPair encVectorPrefixContext encVectorPrefixRequest) encS

/-- The earlier digit request is framed before the shared state. -/
noncomputable abbrev encLineRegisters {σ : Type} (encS : σ ↪ List Bool) :=
  encPair encVecGroupDigitCall encS

/-- Read the vector prefix leaves from the reconstructed registers. The cursor test is
computed locally. An admitted digit is delegated to the supplied earlier-line operation. -/
theorem budget_readLeaf {α σ : Type} (encA : α ↪ List Bool) (encS : σ ↪ List Bool)
    (m walk : ℕ) {v : α → VecCallData} {π x : α → ℕ}
    (hv : ComputableInSpace v encA encVecCallData fun a => Nat.log2 (encA a).length)
    (hP : ComputableInSpace π encA encNat fun a => Nat.log2 (encA a).length)
    (hx : ComputableInSpace x encA encNat fun a => Nat.log2 (encA a).length)
    {line : α → VecGroupDigitCall → σ → Dig × σ}
    (hline : ComputableInSpace (fun ((b, s), a) => line a b s)
      (encPair (encLineRegisters encS) encA) (encPair encDig encS)
      fun q => (encLineRegisters encS q.1).length + Nat.log2 (encA q.2).length) :
    ComputableInSpace (fun (((p, _), s), a) => p.readLeaf (v a) (π a) m walk (x a) (line a) s)
      (encPair (encLeafRegisters encS) encA) (encPair encDig encS)
      fun q => (encLeafRegisters encS q.1).length + Nat.log2 (encA q.2).length := by
  let bounded : CoversContext (encLeafRegisters encS) encA
      (fun q => (encLeafRegisters encS q.1).length + Nat.log2 (encA q.2).length) := .refl _
  have hlog : (fun q : _ × α => Nat.log2 (encA q.2).length) ≼
      (fun q => (encLeafRegisters encS q.1).length + Nat.log2 (encA q.2).length) :=
    .of_le fun _ => Nat.le_add_left _ _
  have hregs := budget_registers bounded
  have hp := hregs.fst'.fst'
  have hs := hregs.snd'
  have ht := budget_ofInput hv bounded hlog
  have hπ := budget_ofInput hP bounded hlog
  have hcur := budget_ofInput hx bounded hlog
  have hplan := VectorPrefixContext.budget_operandPlan walk hp
  let fallback : VecGroupDigitPlan := ⟨0, false, ⟨⟨0, []⟩, 0⟩⟩
  have ho := budget_optionGetD fallback hplan
  have hword := encVecWalkPlan_word_budget
    (encVecWalkDigitPlan_walk_budget (encVecGroupDigitPlan_digit_budget ho))
  have hfits := VecCallData.budget_walkFits m ht hπ hword hcur
  let hread := budget_let (S := fun a => Nat.log2 (encA a).length)
    (budget_prod (VecGroupDigitPlan.budget_target ho ht hπ) hs) hline bounded hlog
  let hcheck := budget_prod (budget_ite hfits (budget_const (encB := encDig) (toDig 1))
    (budget_const zeroDig)) hs
  let hzero := budget_prod (budget_const (encB := encDig) zeroDig) hs
  have hchoice (tag : VectorPrefixCall) : ComputableInSpace
      (fun ((((p, _), s), a) : ((VectorPrefixContext × VectorPrefixRequest) × σ) × α) =>
        let plan := (p.operandPlan walk).getD fallback
        match tag with
        | .check => (v a).groupOperandAnswer (π a) m (x a) (line a) plan .check s
        | .digit => line a (plan.target (v a) (π a)) s
        | _ => (zeroDig, s))
      (encPair (encLeafRegisters encS) encA) (encPair encDig encS)
      (fun q => (encLeafRegisters encS q.1).length + Nat.log2 (encA q.2).length) := by
    cases tag
    · exact hzero
    · exact hzero
    · exact hzero
    · exact hcheck
    · exact hread
    · exact hzero
  have htag := encVectorPrefixRequest_call_budget (encVectorPrefixContext_request_budget hp)
  have hr := finite_cases (tagEncoding := encFinite VectorPrefixCall) htag hchoice
  refine (budget_ite (budget_optionIsSome hplan) hr hzero).of_enc_eq ?_
  intro ⟨⟨⟨p, q⟩, s⟩, a⟩
  cases h : p.operandPlan walk <;> cases hk : p.call <;>
    simp [VectorPrefixContext.readLeaf, h, hk, VecCallData.groupOperandAnswer]

private theorem budget_parameters {α : Type} {encA : α ↪ List Bool}
    {init : α → VectorPrefixContext} (lines walk : ℕ)
    (hinit : ComputableInSpace init encA encVectorPrefixContext fun a => Nat.log2 (encA a).length) :
    ComputableInSpace (ProcSystem.reconstruct init (VectorPrefixContext.step lines))
      (encPair (encRegisters lines walk) encA) encVectorPrefixContext fun x =>
        (encRegisters lines walk x.1).length + Nat.log2 (encA x.2).length :=
  ProcSystem.reconstruct_space hinit
    (VectorPrefixContext.budget_step lines (fst encVectorPrefixContext encVectorPrefixRequest)
      (snd encVectorPrefixContext encVectorPrefixRequest))
    (VectorPrefixContext.length_step_le lines)

/-- The vector-prefix procedures share one stack. The caller supplies the initial context and
leaf operations for the cursor test and earlier digit. Each arithmetic procedure keeps just its
own finite tag and relative request while its parameters are recomputed from the stack. -/
noncomputable def system {α σ : Type} (encA : α ↪ List Bool) (encS : σ ↪ List Bool)
    (lines walk : ℕ) (init : α → VectorPrefixContext)
    (hinit : ComputableInSpace init encA encVectorPrefixContext fun a => Nat.log2 (encA a).length)
    (leaf : (((VectorPrefixContext × VectorPrefixRequest) × σ) × α) → Dig × σ)
    (hleaf : ComputableInSpace leaf (encPair (encLeafRegisters encS) encA) (encPair encDig encS)
      fun x => (encLeafRegisters encS x.1).length + Nat.log2 (encA x.2).length) :
    ProcSystem encA encVectorPrefixContext encVectorPrefixRequest encDig encS where
  κ := VectorPrefixProcKind
  finite := inferInstance
  kind q := ofCall q.call
  proc k := (proc lines walk k).raw
  par := ProcSystem.reconstruct init (VectorPrefixContext.step lines)
  leaf := fun ((regs, s), a) =>
    leaf (((ProcSystem.reconstruct init (VectorPrefixContext.step lines) (regs, a), regs.1), s), a)
  kind_space := budget_finite ofCall
    (encVectorPrefixRequest_call_budget (budget_id (.refl _)))
  par_space := budget_parameters lines walk hinit
  leaf_space := by
    let encR := encRegisters lines walk
    let encStack := encPair encR encS
    have hregs := budget_registers (encR := encStack) (encA := encA) (.refl _)
    have hp := budget_subst (budget_parameters lines walk hinit)
      ((ComputableInLogSpace.fst encR encS).comp' (.fst encStack encA)) (.refl _)
      (.of_le fun x => by
        change (encR x.1.1).length + Nat.log2 (encA x.2).length ≤
          (encPair encR encS x.1).length + Nat.log2 (encA x.2).length
        have hlen : (encPair encR encS x.1).length =
            2 * (encR x.1.1).length + (encS x.1.2).length + 1 := by
          rw [length_encPair]
          omega
        rw [hlen]
        omega)
    have hout := budget_prod (budget_prod hp hregs.fst'.fst') hregs.snd'
    exact budget_let (S := fun a => Nat.log2 (encA a).length)
      hout hleaf (.refl _) (.of_le fun _ => Nat.le_add_left _ _)

private def phase (p : VectorPrefixContext) : ℕ :=
  match p.call with
  | .prefixSum => 3
  | .group => 2
  | .operand => 1
  | .check | .digit | .noop => 0

/-- The order on the vector prefix calls. A prefix can read the group at its current count or
recurse at a smaller count. The group and operand phases stay at the same count. -/
def callRank (p : VectorPrefixContext) : ℕ := 4 * p.count + phase p

private def childShape (p child : VectorPrefixContext) : Prop :=
  child.clock = p.clock ∧
    ((child.call = .prefixSum ∧ p.call = .prefixSum ∧ child.count + 1 = p.count) ∨
      (child.count = p.count ∧ phase child < phase p))

private theorem prefixShape (lines : ℕ) {p : VectorPrefixContext} (hp : p.call = .prefixSum)
    (hc : 0 < p.count) (r : Option IndexedDigitOffset) :
    childShape p (p.step lines (VectorPrefixRequest.prefixAsk r)) := by
  cases r with
  | none => simp [childShape, phase, VectorPrefixRequest.prefixAsk, VectorPrefixContext.step,
      VectorPrefixContext.stepCall, hp]
  | some o =>
    by_cases h0 : o.operand = 0
    · simp [childShape, phase, VectorPrefixRequest.prefixAsk, VectorPrefixContext.step,
        VectorPrefixContext.stepCall, hp, h0]
    · by_cases h1 : o.operand = 1
      · simp [childShape, phase, VectorPrefixRequest.prefixAsk, VectorPrefixContext.step,
          VectorPrefixContext.stepCall, IndexedDigitOffset.decodeRequest, hp, h1]
        omega
      · simp [childShape, phase, VectorPrefixRequest.prefixAsk, VectorPrefixContext.step,
          VectorPrefixContext.stepCall, hp, h0, h1]

private theorem proc_childShape (lines walk : ℕ) {p : VectorPrefixContext}
    {k : VectorPrefixProcKind} {z : (proc lines walk k).Z} {q : VectorPrefixRequest}
    (hkind : ofCall p.call = some k) (h : (proc lines walk k).Saves p z q) :
    childShape p (p.step lines q) := by
  cases k with
  | prefixSum =>
    have hp : p.call = .prefixSum := by cases he : p.call <;> simp [ofCall, he] at hkind ⊢
    obtain ⟨r, hr, rfl⟩ := h
    have hc : 0 < p.count := by
      by_contra! hle
      have he : p.count = 0 := by omega
      simp [Proc.guard, he] at hr
    exact prefixShape lines hp hc r
  | group =>
    have hp : p.call = .group := by cases he : p.call <;> simp [ofCall, he] at hkind ⊢
    obtain ⟨r, -, rfl⟩ := h
    cases r <;> simp [childShape, phase, VectorPrefixRequest.groupAsk, VectorPrefixContext.step,
      VectorPrefixContext.stepCall, hp]
  | operand =>
    have hp : p.call = .operand := by cases he : p.call <;> simp [ofCall, he] at hkind ⊢
    obtain ⟨r, -, rfl⟩ := h
    cases r <;> simp [childShape, phase, VectorPrefixRequest.operandAsk, VectorPrefixContext.step,
      VectorPrefixContext.stepCall, hp]

/-- Every saved call keeps the same table clock while evaluating the vector prefix. -/
theorem proc_clock_eq (lines walk : ℕ) {p : VectorPrefixContext} {k : VectorPrefixProcKind}
    {z : (proc lines walk k).Z} {q : VectorPrefixRequest} (hkind : ofCall p.call = some k)
    (h : (proc lines walk k).Saves p z q) : (p.step lines q).clock = p.clock :=
  (proc_childShape lines walk hkind h).1

/-- Every saved call of a vector prefix procedure descends in the reconstructed context's rank. -/
theorem proc_callRank_lt (lines walk : ℕ) {p : VectorPrefixContext} {k : VectorPrefixProcKind}
    {z : (proc lines walk k).Z} {q : VectorPrefixRequest} (hkind : ofCall p.call = some k)
    (h : (proc lines walk k).Saves p z q) : callRank (p.step lines q) < callRank p := by
  obtain ⟨-, ⟨hq, hp, hc⟩ | ⟨hc, ht⟩⟩ := proc_childShape lines walk hkind h
  · simp only [callRank, phase, hq, hp]
    omega
  · unfold callRank
    omega

private theorem phase_le (p : VectorPrefixContext) : phase p ≤ 3 := by
  cases hp : p.call <;> simp [phase, hp]

private theorem phase_pos {p : VectorPrefixContext} {k : VectorPrefixProcKind}
    (h : ofCall p.call = some k) : 0 < phase p := by
  cases hp : p.call <;> simp [ofCall, hp, phase] at h ⊢

private def level (p : VectorPrefixContext) (hc : 0 < p.count ∧ p.count ≤ groups p.clock) :
    RowCallLevel 3 where
  budget := p.clock
  group := ⟨p.count - 1, by omega⟩
  tier := ⟨(3 - phase p) % 3, Nat.mod_lt _ (by decide)⟩

private theorem level_slack (p : VectorPrefixContext)
    (hc : 0 < p.count ∧ p.count ≤ groups p.clock) :
    (level p hc).slack = p.slack := by
  simp [level, RowCallLevel.slack, VectorPrefixContext.slack]

/-- The unscaled space credit of a prefix call, in units of one slack-sized frame.
An empty prefix and the leaf operations carry no credit for further recursion. -/
def reserve (p : VectorPrefixContext) : ℕ :=
  if h : (0 < p.count ∧ p.count ≤ groups p.clock) ∧ 0 < phase p then
    (level p h.1).rank
  else 0

/-- The available credit is linear in the vector table clock. -/
theorem reserve_le (p : VectorPrefixContext) : reserve p ≤ 8 * (p.clock + 1) := by
  unfold reserve
  split
  · exact Nat.sub_le _ _
  · omega

/-- A saved call releases a full slack charge, including when its child is a leaf
or the empty prefix. -/
theorem proc_reserve_drop (lines walk : ℕ) {p : VectorPrefixContext} {k : VectorPrefixProcKind}
    {z : (proc lines walk k).Z} {q : VectorPrefixRequest} (hkind : ofCall p.call = some k)
    (h : (proc lines walk k).Saves p z q) (hpos : 0 < p.count) (hcount : p.count ≤ groups p.clock) :
    p.slack + reserve (p.step lines q) ≤ reserve p := by
  let child := p.step lines q
  have he : childShape p child := proc_childShape lines walk hkind h
  have hp := phase_pos hkind
  have hain : (0 < p.count ∧ p.count ≤ groups p.clock) ∧ 0 < phase p := ⟨⟨hpos, hcount⟩, hp⟩
  change p.slack + reserve child ≤ reserve p
  unfold reserve
  rw [dite_eq_left hain]
  by_cases hb : (0 < child.count ∧ child.count ≤ groups child.clock) ∧ 0 < phase child
  · rw [dite_eq_left hb]
    rw [← level_slack p ⟨hpos, hcount⟩]
    apply RowCallLevel.slack_add_rank_le
    refine .inl ⟨he.1, ?_⟩
    rcases he.2 with ⟨-, -, hc⟩ | ⟨hc, ht⟩
    · right
      change child.count - 1 < p.count - 1
      omega
    · left
      refine ⟨congrArg (fun n : ℕ => n - 1) hc, ?_⟩
      change (3 - phase p) % 3 < (3 - phase child) % 3
      have hcp := hb.2
      have hpp := phase_le p
      rw [Nat.mod_eq_of_lt (by omega : 3 - phase p < 3),
        Nat.mod_eq_of_lt (by omega : 3 - phase child < 3)]
      omega
  · rw [dite_eq_right hb, Nat.add_zero, ← level_slack p ⟨hpos, hcount⟩]
    exact RowCallLevel.slack_le_rank _

private theorem length_request_le (q : VectorPrefixRequest) :
    (encVectorPrefixRequest q).length ≤
      (encOption encIndexedDigitOffset q.offset).length + (2 * Nat.card VectorPrefixCall + 1) := by
  have htag := length_encFinite_lt q.call
  rw [encVectorPrefixRequest_apply, length_encPair]
  dsimp only
  omega

private theorem length_prefixAsk_le (r : Option IndexedDigitOffset) :
    (encVectorPrefixRequest (VectorPrefixRequest.prefixAsk r)).length ≤
      (encOption encIndexedDigitOffset r).length + (2 * Nat.card VectorPrefixCall + 1) := by
  refine (length_request_le _).trans (Nat.add_le_add_right ?_ _)
  cases r with
  | none => rfl
  | some r =>
    by_cases h0 : r.operand = 0
    · simp [VectorPrefixRequest.prefixAsk, h0]
    · by_cases h1 : r.operand = 1 <;> simp [VectorPrefixRequest.prefixAsk, h0, h1]

private theorem length_groupAsk_le (r : Option IndexedDigitOffset) :
    (encVectorPrefixRequest (VectorPrefixRequest.groupAsk r)).length ≤
      (encOption encIndexedDigitOffset r).length + (2 * Nat.card VectorPrefixCall + 1) := by
  refine (length_request_le _).trans (Nat.add_le_add_right ?_ _)
  cases r <;> rfl

/-- The arithmetic state saved by a vector procedure and the new request together use
space linear in the current group slack, independently of the absolute digit place. -/
theorem proc_saved_length_le (lines walk : ℕ) :
    ∃ C : ℕ, ∀ {p : VectorPrefixContext} {k : VectorPrefixProcKind} {z : (proc lines walk k).Z}
      {q : VectorPrefixRequest}, (proc lines walk k).Saves p z q →
        ((proc lines walk k).enc z).length + (encVectorPrefixRequest q).length ≤
          C * (p.slack + 1) := by
  obtain ⟨B, hB⟩ := vectorOperandProc_length
  let c := 80 * walk + lines + 2
  let tag := 2 * Nat.card VectorPrefixCall + 1
  refine ⟨15 * c + 300 + tag + B, ?_⟩
  intro p k z q h
  have hscale (n : ℕ) : n ≤ n * (p.slack + 1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left n (Nat.succ_pos p.slack)
  cases k with
  | prefixSum =>
    obtain ⟨r, hr, rfl⟩ := h
    have hs : vectorPrefixFoldProc.Saves p.place z r := by
      by_cases h0 : p.count = 0
      · simp [Proc.guard, h0] at hr
      · simpa [Proc.guard, Proc.comap, h0] using hr
    obtain ⟨hz, hq, -⟩ := vectorPrefixFoldProc_saves hs
    have hlen := length_prefixAsk_le r
    change (vectorPrefixFoldProc.enc z).length +
      (encVectorPrefixRequest (VectorPrefixRequest.prefixAsk r)).length ≤ _
    change _ ≤ (encOption encIndexedDigitOffset r).length + tag at hlen
    have hb := hscale (15 * c + 300 + tag + B)
    omega
  | group =>
    obtain ⟨r, hr, rfl⟩ := h
    have hs : (vectorGroupProc lines walk).Saves (p.slack, p.place) z r := by
      by_cases ha : p.aligned
      · simpa [Proc.guard, Proc.comap, ha] using hr
      · simp [Proc.guard, ha] at hr
    obtain ⟨hz, hq, -⟩ := vectorGroupProc_saves hs
    have hw : (vecGroupCount lines walk p.slack).size ≤ c * (p.slack + 1) + 1 :=
      vecGroupCount_size_le lines walk p.slack
    have hlen := length_groupAsk_le r
    change ((vectorGroupProc lines walk).enc z).length +
      (encVectorPrefixRequest (VectorPrefixRequest.groupAsk r)).length ≤ _
    change _ ≤ (encOption encIndexedDigitOffset r).length + tag at hlen
    change ((vectorGroupProc lines walk).enc z).length ≤ (12 * c + 132) * (p.slack + 1) at hz
    have hb := hscale (168 + tag + B)
    rw [Nat.add_mul, Nat.mul_assoc] at hz
    rw [show 15 * c + 300 + tag + B = 15 * c + 132 + (168 + tag + B) by omega,
      Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
    omega
  | operand =>
    obtain ⟨r, -, rfl⟩ := h
    have hl := length_request_le (VectorPrefixRequest.operandAsk r)
    have hzero : (VectorPrefixRequest.operandAsk r).offset = none := by cases r <;> rfl
    rw [hzero] at hl
    have hn : (encOption encIndexedDigitOffset none).length ≤ 1 := by decide
    change (vectorOperandProc.enc z).length +
      (encVectorPrefixRequest (VectorPrefixRequest.operandAsk r)).length ≤ _
    change _ ≤ (encOption encIndexedDigitOffset none).length + tag at hl
    have hz := hB z
    have hscale := hscale (15 * c + 300 + tag + B)
    omega

private noncomputable def localCharge (lines walk : ℕ) : ℕ :=
  (proc_saved_length_le lines walk).choose + (2 * Nat.card VectorPrefixCall + 2)

private theorem localCharge_spec (lines walk : ℕ) {p : VectorPrefixContext}
    {k : VectorPrefixProcKind} {z : (proc lines walk k).Z} {q : VectorPrefixRequest}
    (h : (proc lines walk k).Saves p z q) :
    ((proc lines walk k).enc z).length + (encVectorPrefixRequest q).length ≤
      localCharge lines walk * (p.slack + 1) :=
  ((proc_saved_length_le lines walk).choose_spec h).trans (Nat.mul_le_mul_right _ (by
    unfold localCharge
    omega))

private noncomputable abbrev frameOverhead : ℕ := 2 * Nat.card VectorPrefixProcKind + 4

private def legalContext (C M : ℕ) (p : VectorPrefixContext) : Prop :=
  p.clock = M ∧ p.count ≤ groups M ∧ (p.count = 0 → p.call = .prefixSum) ∧
    (encVectorPrefixRequest p.request).length ≤ 2 * (C * (M + 1))

private theorem saved_pos (lines walk : ℕ) {p : VectorPrefixContext} {k : VectorPrefixProcKind}
    {z : (proc lines walk k).Z} {q : VectorPrefixRequest} (hkind : ofCall p.call = some k)
    (hs : (proc lines walk k).Saves p z q) (hzero : p.count = 0 → p.call = .prefixSum) :
    0 < p.count := by
  by_contra! hle
  have hz : p.count = 0 := by omega
  have hk : k = .prefixSum := by simpa [ofCall, hzero hz] using hkind.symm
  subst k
  obtain ⟨r, hr, -⟩ := hs
  simp [Proc.guard, hz] at hr

/-- The shared-stack vector prefix has a linear frame and stack budget. The input callback
supplies the initial context, and leaves must preserve the state invariant. -/
noncomputable def meaning {α σ : Type} (encA : α ↪ List Bool) (encS : σ ↪ List Bool)
    (lines walk : ℕ) (init : α → VectorPrefixContext)
    (hinit : ComputableInSpace init encA encVectorPrefixContext fun a => Nat.log2 (encA a).length)
    (leaf : (((VectorPrefixContext × VectorPrefixRequest) × σ) × α) → Dig × σ)
    (hleaf : ComputableInSpace leaf (encPair (encLeafRegisters encS) encA) (encPair encDig encS)
      fun x => (encLeafRegisters encS x.1).length + Nat.log2 (encA x.2).length)
    (a : α) (Inv : σ → Prop) (W : ℕ) (hW : ∀ s, Inv s → (encS s).length ≤ W)
    (hInv : ∀ p s, ofCall p.call = none → Inv s → Inv (leaf (((p, p.request), s), a)).2) :
    (system encA encS lines walk init hinit leaf hleaf).Meaning a := by
  let P := system encA encS lines walk init hinit leaf hleaf
  let C := localCharge lines walk
  let M := (init a).clock
  have hrequest (q : VectorPrefixRequest) (l : List P.Frame) :
      (P.par ((q, l), a)).request = q := by
    change (ProcSystem.reconstruct init (VectorPrefixContext.step lines) ((q, l), a)).request = q
    simp [ProcSystem.reconstruct]
  change P.Meaning a
  refine {
    step := VectorPrefixContext.step lines
    kind := fun p => ofCall p.call
    leaf := fun p s => leaf (((p, p.request), s), a)
    Legal := legalContext C M
    rank := callRank
    need := fun p => (4 * C + frameOverhead + 1) * reserve p +
      2 * (encVectorPrefixRequest p.request).length
    Inv := Inv
    W := W + 6 * (C * (M + 1)) + frameOverhead
    par_cons := ?_
    kind_eq := ?_
    leaf_eq := ?_
    leaf_inv := fun p s _ hk hs => hInv p s hk hs
    state_le := ?_
    entry_le := ?_
    call := ?_ }
  · intro q f l
    exact ProcSystem.reconstruct_cons init (VectorPrefixContext.step lines) a q f l
  · intro q l _
    change ofCall q.call = ofCall (P.par ((q, l), a)).request.call
    rw [hrequest]
  · intro q l s _ _ _
    change leaf (((P.par ((q, l), a), q), s), a) =
      leaf (((P.par ((q, l), a), (P.par ((q, l), a)).request), s), a)
    rw [hrequest]
  · intro s hs
    exact (hW s hs).trans (by omega)
  · intro q l hl
    have hlen := hl.2.2.2
    rw [hrequest q l] at hlen
    change ((encPair encVectorPrefixRequest (encOption P.encZ)) (q, none)).length ≤ _
    rw [length_encPair]
    simp only [encOption_none, List.length_nil, Nat.add_zero]
    unfold frameOverhead
    omega
  · intro q l k z r hl hk hs
    let p := P.par ((q, l), a)
    let child := p.step lines r
    change (proc lines walk k).Saves p z r at hs
    have hp : ofCall p.call = some k := by
      change ofCall p.request.call = some k
      rw [hrequest q l]
      exact hk
    have hpos := saved_pos lines walk hp hs hl.2.2.1
    have hcount : p.count ≤ groups p.clock := by rw [hl.1]; exact hl.2.1
    have hshape : childShape p child := proc_childShape lines walk hp hs
    have hM : child.clock = M := hshape.1.trans hl.1
    have hdesc : child.count ≤ p.count := by
      rcases hshape.2 with ⟨-, -, hc⟩ | ⟨hc, -⟩ <;> omega
    have hzero : child.count = 0 → child.call = .prefixSum := by
      intro hz
      rcases hshape.2 with ⟨hq, -, -⟩ | ⟨hc, -⟩
      · exact hq
      · omega
    have hcharge := localCharge_spec lines walk hs
    change _ ≤ C * (p.slack + 1) at hcharge
    have hlarge : C * (p.slack + 1) ≤ 2 * (C * (M + 1)) := by
      have hd := p.slack_le
      rw [hl.1] at hd
      rw [← Nat.mul_assoc, Nat.mul_comm 2 C, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    have hw : (encVectorPrefixRequest p.request).length ≤ 2 * (C * (M + 1)) := hl.2.2.2
    rw [hrequest q l] at hw
    have hsframe : (P.encFrame (q, some ⟨k, z⟩)).length ≤
        2 * (encVectorPrefixRequest q).length + ((proc lines walk k).enc z).length +
          frameOverhead := by
      change ((encPair encVectorPrefixRequest (encOption P.encZ)) (q, some ⟨k, z⟩)).length ≤ _
      rw [length_encPair, encOption_some, List.length_cons]
      have htag := length_encFinite_lt (α := VectorPrefixProcKind) k
      have hsz : (P.encZ ⟨k, z⟩).length =
          2 * (encFinite VectorPrefixProcKind k).length +
            ((proc lines walk k).enc z).length + 1 := by
        change (encSigma (encFinite VectorPrefixProcKind) (fun k => (proc lines walk k).enc)
          ⟨k, z⟩).length = _
        rw [length_encSigma]
        dsimp only
        omega
      dsimp only
      rw [hsz]
      unfold frameOverhead
      omega
    refine ⟨⟨hM, hdesc.trans hl.2.1, hzero, ?_⟩, proc_callRank_lt lines walk hp hs, ?_, ?_⟩
    · rw [VectorPrefixContext.step_request]
      exact (Nat.le_add_left _ _).trans (hcharge.trans hlarge)
    · omega
    · have hpositive := p.slack_pos
      have hd : C * (p.slack + 1) ≤ 2 * (C * p.slack) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 2 C, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
      have hconst : frameOverhead + 1 ≤ (frameOverhead + 1) * p.slack := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (frameOverhead + 1) hpositive
      have hsum : ((proc lines walk k).enc z).length +
          2 * (encVectorPrefixRequest r).length + frameOverhead + 1 ≤
        (4 * C + frameOverhead + 1) * p.slack := by
        rw [show 4 * C + frameOverhead + 1 = 4 * C + (frameOverhead + 1) by omega,
          Nat.add_mul, Nat.mul_assoc]
        omega
      have hpay := Nat.mul_le_mul_left (4 * C + frameOverhead + 1)
        (proc_reserve_drop lines walk hp hs hpos hcount)
      rw [Nat.mul_add] at hpay
      change (P.encFrame (q, some ⟨k, z⟩)).length + 1 +
          ((4 * C + frameOverhead + 1) * reserve child +
            2 * (encVectorPrefixRequest child.request).length) ≤
        (4 * C + frameOverhead + 1) * reserve p + 2 * (encVectorPrefixRequest p.request).length
      change _ + (4 * C + frameOverhead + 1) * reserve child ≤ _ at hpay
      rw [hrequest q l, show child.request = r from VectorPrefixContext.step_request lines p r]
      omega

/-- The top request starts the partial sum at the initial count and place. -/
def initialRequest : VectorPrefixRequest := ⟨.prefixSum, none⟩

private theorem initial_reconstruct {α Z : Type} (lines : ℕ) (init : α → VectorPrefixContext)
    (a : α) :
    ProcSystem.reconstruct (Z := Z) init (VectorPrefixContext.step lines)
      ((initialRequest, []), a) = { init a with request := initialRequest } := by
  simp [ProcSystem.reconstruct, VectorPrefixContext.step, VectorPrefixContext.stepCall,
    initialRequest, IndexedDigitOffset.decodeRequest]

private theorem initial_legal (lines walk : ℕ) (p : VectorPrefixContext)
    (hcount : p.count ≤ groups p.clock) :
    legalContext (localCharge lines walk) p.clock { p with request := initialRequest } := by
  let C := localCharge lines walk
  have hlen := length_request_le initialRequest
  have hnil : (encOption encIndexedDigitOffset none).length ≤ 1 := by decide
  have hC : 2 * Nat.card VectorPrefixCall + 2 ≤ C := by dsimp [C, localCharge]; omega
  have hC₂ : C ≤ C * (p.clock + 1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left C (Nat.succ_pos p.clock)
  refine ⟨rfl, hcount, fun _ => rfl, ?_⟩
  change (encVectorPrefixRequest initialRequest).length ≤ 2 * (C * (p.clock + 1))
  change _ ≤ (encOption encIndexedDigitOffset none).length + _ at hlen
  omega

local instance : Inhabited Dig := ⟨zeroDig⟩

/-- The shared-stack vector prefix computes the value of its procedure schedule in space
linear in the table clock, the state budget, and the logarithm of the input length.
The caller supplies the cursor-test and earlier-line leaves. -/
theorem computableInSpace_value {α σ : Type}
    (encA : α ↪ List Bool) (encS : σ ↪ List Bool) (lines walk : ℕ)
    (init : α → VectorPrefixContext)
    (hinit : ComputableInSpace init encA encVectorPrefixContext fun a => Nat.log2 (encA a).length)
    (hcount : ∀ a, (init a).count ≤ groups (init a).clock)
    (leaf : (((VectorPrefixContext × VectorPrefixRequest) × σ) × α) → Dig × σ)
    (hleaf : ComputableInSpace leaf (encPair (encLeafRegisters encS) encA) (encPair encDig encS)
      fun x => (encLeafRegisters encS x.1).length + Nat.log2 (encA x.2).length)
    (start : α → σ) {S W : α → ℕ} (hstart : ComputableInSpace start encA encS S)
    (Inv : α → σ → Prop) (hstartInv : ∀ a, Inv a (start a))
    (hW : ∀ a s, Inv a s → (encS s).length ≤ W a)
    (hInv : ∀ a p s, ofCall p.call = none → Inv a s → Inv a (leaf (((p, p.request), s), a)).2) :
    ComputableInSpace (fun a =>
      let P := system encA encS lines walk init hinit leaf hleaf
      let X := meaning encA encS lines walk init hinit leaf hleaf a (Inv a) (W a) (hW a) (hInv a)
      X.value (P.par ((initialRequest, []), a)) (start a)) encA (encPair encDig encS)
      fun a => S a + W a + (init a).clock + Nat.log2 (encA a).length := by
  let P := system encA encS lines walk init hinit leaf hleaf
  let X a := meaning encA encS lines walk init hinit leaf hleaf a (Inv a) (W a) (hW a) (hInv a)
  let C := localCharge lines walk
  let scale := 4 * C + frameOverhead + 1
  let root a := P.par ((initialRequest, []), a)
  have hroot (a : α) : root a = { init a with request := initialRequest } :=
    initial_reconstruct lines init a
  have hlegal (a : α) : (X a).Legal (root a) := by
    change legalContext C (init a).clock (root a)
    rw [hroot]
    exact initial_legal lines walk _ (hcount a)
  have hcalls (a : α) := (X a).calls (fun p _ k _ s _ =>
      ⟨_, (proc lines walk k).runsTo_raw p _ s⟩) initialRequest [] (hlegal a) (hstartInv a)
  have hspace := P.computableInSpace
    (budget_prod (budget_const initialRequest) hstart) (fun d => (length_encFinite_lt d).le) hcalls
  let B a := S a + W a + (init a).clock + Nat.log2 (encA a).length
  have hclock : (fun a => (init a).clock + 1) ≼ B :=
    BigOLe.of_le_linear 1 1 (fun a => by dsimp [B]; omega)
  have hframe : (fun a => (X a).W) ≼ B := by
    change (fun a => W a + 6 * (C * ((init a).clock + 1)) + frameOverhead) ≼ B
    have hw : W ≼ B := .of_le fun a => by dsimp [B]; omega
    exact (hw.add ((hclock.const_mul C).const_mul 6)).add (.const _ _)
  have hneed : (fun a => (X a).need (root a)) ≼ B := by
    change (fun a => scale * reserve (root a) +
      2 * (encVectorPrefixRequest (root a).request).length) ≼ B
    have hr : (fun a => reserve (root a)) ≼ B :=
      (BigOLe.of_le fun a => by rw [hroot]; exact reserve_le _).trans (hclock.const_mul 8)
    have hq : (fun a => (encVectorPrefixRequest (root a).request).length) ≼ B :=
      (BigOLe.of_le fun a => (hlegal a).2.2.2).trans ((hclock.const_mul C).const_mul 2)
    exact (hr.const_mul scale).add (hq.const_mul 2)
  exact hspace.weaken (((BigOLe.of_le fun a => by dsimp [B]; omega).add hframe).add hneed |>.add
    (BigOLe.of_le fun a => by dsimp [B]; omega))

/-- The shared-stack schedule agrees with the vector prefix scan when its leaf replies
implement the cursor test and earlier line read. -/
theorem value_eq_runVectorPrefix {α σ : Type} (encA : α ↪ List Bool) (encS : σ ↪ List Bool)
    (lines walk : ℕ) (init : α → VectorPrefixContext)
    (hinit : ComputableInSpace init encA encVectorPrefixContext fun a => Nat.log2 (encA a).length)
    (leaf : (((VectorPrefixContext × VectorPrefixRequest) × σ) × α) → Dig × σ)
    (hleaf : ComputableInSpace leaf (encPair (encLeafRegisters encS) encA) (encPair encDig encS)
      fun x => (encLeafRegisters encS x.1).length + Nat.log2 (encA x.2).length)
    (a : α) (Inv : σ → Prop) (W : ℕ) (hW : ∀ s, Inv s → (encS s).length ≤ W)
    (hInv : ∀ p s, ofCall p.call = none → Inv s → Inv (leaf (((p, p.request), s), a)).2)
    (v : VecCallData) (P m x : ℕ) (line : VecGroupDigitCall → σ → Dig × σ)
    (hclock : (init a).clock = v.clock) (hcount : (init a).count ≤ groups (init a).clock)
    (hread : ∀ p s, ofCall p.call = none → Inv s → p.clock = v.clock →
      leaf (((p, p.request), s), a) = p.readLeaf v P m walk x line s)
    (s : σ) (hs : Inv s) :
    let procSystem := system encA encS lines walk init hinit leaf hleaf
    let X := meaning encA encS lines walk init hinit leaf hleaf a Inv W hW hInv
    X.value (procSystem.par ((initialRequest, []), a)) s =
      v.runVectorPrefix P m lines walk x line (init a).count (init a).place s := by
  intro procSystem X
  let p := procSystem.par ((initialRequest, []), a)
  have hroot : p = { init a with request := initialRequest } := initial_reconstruct lines init a
  have hp : X.Occurs p := ⟨by
    change legalContext (localCharge lines walk) (init a).clock p
    rw [hroot]
    exact initial_legal lines walk _ hcount, initialRequest, [], rfl⟩
  have hLegalClock (q : VectorPrefixContext) (hq : X.Occurs q) : q.clock = v.clock :=
    hq.1.1.trans hclock
  have hv := X.value_eq_of_spec (spec := scheduledValue v P m lines walk x line) (p := p) (s := s)
  refine (hv ?_ ?_ hp hs).trans ?_
  · intro q hq hkind state hstate
    change ofCall q.call = none at hkind
    change leaf (((q, q.request), state), a) = _
    rw [hread q state hkind hstate (hLegalClock q hq)]
    cases he : q.call <;> simp [ofCall, he] at hkind <;> simp [scheduledValue, he]
  · intro q hq k hkind state _
    exact scheduledValue_runsTo v P m lines walk x line q (hLegalClock q hq) k hkind state
  · rw [hroot]
    simp [scheduledValue, initialRequest]

/-- The vector prefix scan runs in linear workspace with a certified earlier-line reader.
The scheduler computes the cursor tests, reconstructs the earlier requests, and uses the
supplied reader only for the corresponding digit. -/
theorem computableInSpace_runVectorPrefix {α σ : Type}
    (encA : α ↪ List Bool) (encS : σ ↪ List Bool) (m lines walk : ℕ)
    (init : α → VectorPrefixContext)
    (hinit : ComputableInSpace init encA encVectorPrefixContext fun a => Nat.log2 (encA a).length)
    (hcount : ∀ a, (init a).count ≤ groups (init a).clock)
    (v : α → VecCallData) (π x : α → ℕ) (hclock : ∀ a, (init a).clock = (v a).clock)
    (hv : ComputableInSpace v encA encVecCallData fun a => Nat.log2 (encA a).length)
    (hP : ComputableInSpace π encA encNat fun a => Nat.log2 (encA a).length)
    (hx : ComputableInSpace x encA encNat fun a => Nat.log2 (encA a).length)
    (line : α → VecGroupDigitCall → σ → Dig × σ)
    (hline : ComputableInSpace (fun ((b, s), a) => line a b s)
      (encPair (encLineRegisters encS) encA) (encPair encDig encS)
      fun q => (encLineRegisters encS q.1).length + Nat.log2 (encA q.2).length)
    (start : α → σ) {S W : α → ℕ} (hstart : ComputableInSpace start encA encS S)
    (Inv : α → σ → Prop) (hstartInv : ∀ a, Inv a (start a))
    (hW : ∀ a s, Inv a s → (encS s).length ≤ W a)
    (hInv : ∀ a b s, Inv a s → Inv a (line a b s).2) :
    ComputableInSpace (fun a => (v a).runVectorPrefix (π a) m lines walk (x a) (line a)
      (init a).count (init a).place (start a)) encA (encPair encDig encS)
      fun a => S a + W a + (init a).clock + Nat.log2 (encA a).length := by
  let leaf : (((VectorPrefixContext × VectorPrefixRequest) × σ) × α) → Dig × σ :=
    fun (((p, _), s), a) => p.readLeaf (v a) (π a) m walk (x a) (line a) s
  have hleaf := budget_readLeaf encA encS m walk hv hP hx hline
  have hleafInv (a : α) (p : VectorPrefixContext) (s : σ) (_ : ofCall p.call = none)
      (hs : Inv a s) : Inv a (leaf (((p, p.request), s), a)).2 := by
    cases hk : p.call <;> cases ho : p.operandPlan walk <;>
      simp [leaf, VectorPrefixContext.readLeaf, hk, ho, VecCallData.groupOperandAnswer, hs, hInv]
  refine (computableInSpace_value encA encS lines walk init hinit hcount leaf hleaf
    start hstart Inv hstartInv hW hleafInv).of_enc_eq ?_
  intro a
  apply congrArg (encPair encDig encS)
  symm
  exact value_eq_runVectorPrefix encA encS lines walk init hinit leaf hleaf a (Inv a) (W a) (hW a)
    (hleafInv a) (v a) (π a) m (x a) (line a) (hclock a) (hcount a) (fun _ _ _ _ _ => rfl)
    (start a) (hstartInv a)

end VectorPrefixProcKind

end Matrix.HierarchyParams.H4RankEnvironment
