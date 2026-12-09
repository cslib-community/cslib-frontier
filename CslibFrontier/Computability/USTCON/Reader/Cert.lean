/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.USTCON.Reader.Encode
public import CslibFrontier.Computability.Machines.ReadMachine.Tidy
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.Space
import CslibFrontier.Tactic.EncLen

/-!
# The read machine for undirected connectivity within linear work space

The halting test, the address and the step of `Cslib.USTCON.Reader.machine` are computable within
work space linear in the length of the encoded state (and the bit read): every step is a bounded
number of operations on the numbers and the heads of the lists of the state — comparisons,
successors and predecessors, products for the address, divisions by the number of labels, and
functions of the finitely many controls, labels and frames. So the step machine simulating the read
machine has a resource certificate within space linear in its states and the position of its head
(`Cslib.USTCON.Reader.machine_resourceCertificate`).

## Main definitions

* `Cslib.USTCON.Reader.encStepIn`, `Cslib.USTCON.Reader.stepBudget`: the encoded inputs of a step
  and their length.

## Main results

* `Cslib.USTCON.Reader.halt_inSpace`, `Cslib.USTCON.Reader.addr_inSpace`,
  `Cslib.USTCON.Reader.step_inSpace`: the components of the machine within linear space.
* `Cslib.USTCON.Reader.machine_resourceCertificate`: the simulating step machine has a resource
  certificate.
-/

@[expose] public section

namespace Cslib.USTCON.Reader

open Turing MultiTapeTM ComputableInSpace Cslib.RotationMap Cslib.Reachability.Reingold

/-- The encoding of the inputs of a step: the tuple and the bit read. -/
abbrev encStepIn : Tuple × Bool ↪ List Bool :=
  encProd encTuple encBool

/-- **The space budget of a step**: the length of the encoded tuple and bit. -/
def stepBudget (y : Tuple × Bool) : ℕ :=
  (encStepIn y).length

private theorem len_le_stepBudget : (fun y => (encStepIn y).length) ≼ stepBudget :=
  .refl _

/-- Private evaluation sub-state `(vertex, lower, frames)` of the Reingold USTCON reader. -/
private structure EvalState where
  /-- Current vertex pair `(u, slot)` in the expander graph. -/
  vertex : ℕ × ℕ
  /-- Lower-level rotation labels below the active frame. -/
  lower : List Label
  /-- Stack of active Reingold evaluation frames. -/
  frames : List (ReingoldPc × Label)

/-- Private right-nested `encProd` framing for `EvalState`: `vertex` (`encProd encNat encNat`),
`lower` (`encList encLab`), and `frames` (`encList encFrame`) in field order, matching `encEval`
bit-for-bit. -/
private enc_structure encEvalState : EvalState where
  vertex : (encProd encNat encNat), lower : (encList encLab), frames : (encList encFrame)

/-- Private flat state record for the Reingold USTCON reader step proofs. -/
private structure StepState where
  /-- Current control phase of the reader machine. -/
  ctl : Ctl
  /-- Unary-input scanning counter. -/
  cnt : ℕ
  /-- Graph vertex count `n`. -/
  n : ℕ
  /-- Source vertex index `s`. -/
  s : ℕ
  /-- Target vertex index `t`. -/
  t : ℕ
  /-- Current Reingold recursion depth. -/
  depth : ℕ
  /-- Current walk length budget. -/
  len : ℕ
  /-- Candidate walk index `c`. -/
  c : ℕ
  /-- Remaining walk-word accumulator `w`. -/
  w : ℕ
  /-- Remaining walk-step counter `j`. -/
  j : ℕ
  /-- Active Reingold evaluation sub-state. -/
  eval : EvalState

/-- Private right-nested `encProd` framing for `StepState`: `ctl` (`encCtl`), binary counters
`cnt`, `n`, `s`, `t`, `depth`, `len`, `c`, `w`, `j` (`encNat`), and `eval` (`encEvalState`)
in field order. Purely private flattened helper replacing the nested `Tuple` encoding inside
the step-certificate proofs; does not affect any public encoding. -/
private enc_structure encStepState : StepState where
  ctl : encCtl, cnt : encNat, n : encNat, s : encNat, t : encNat, depth : encNat, len : encNat,
  c : encNat, w : encNat, j : encNat, eval : encEvalState

private def StepState.ofTuple : Tuple → StepState
  | ((ctl, cnt), ((n, s, t), (depth, len)), ((c, w, j), (v, low, fr))) =>
    ⟨ctl, cnt, n, s, t, depth, len, c, w, j, ⟨v, low, fr⟩⟩

private def StepState.toTuple (q : StepState) : Tuple :=
  ((q.ctl, q.cnt), ((q.n, q.s, q.t), (q.depth, q.len)),
    ((q.c, q.w, q.j), (q.eval.vertex, q.eval.lower, q.eval.frames)))

private abbrev encStepInStruct : StepState × Bool ↪ List Bool :=
  encProd encStepState encBool

private def stepBudgetStruct (y : StepState × Bool) : ℕ :=
  (encStepInStruct y).length

private theorem len_le_stepBudgetStruct :
    (fun y => (encStepInStruct y).length) ≼ stepBudgetStruct :=
  .refl _

private theorem stepInToStruct_inSpace :
    ComputableInSpace (fun y : Tuple × Bool => (StepState.ofTuple y.1, y.2))
      encStepIn encStepInStruct stepBudget := by
  have := len_le_stepBudget
  space [StepState.ofTuple]

private theorem stepOutToTuple_inSpace :
    ComputableInSpace (fun p : StepState × List Bool => (p.1.toTuple, p.2))
      (encProd encStepState encBits) (encProd encTuple encBits)
      fun p => (encProd encStepState encBits p).length := by
  have : (fun p => (encProd encStepState encBits p).length) ≼
      fun p => (encProd encStepState encBits p).length := .refl _
  space [StepState.toTuple]

/-! ### The halting test and the address -/

/-- Pairing a tuple with `false` within `stepBudget (x, false)`. -/
private theorem pairFalse_inSpace :
    ComputableInSpace (fun x : Tuple => (x, false)) encTuple encStepIn
      fun x => stepBudget (x, false) :=
  (budget_prod (of_inO (ComputableInO.of_eq (f := id) fun _ => rfl))
    (budget_const (encB := encBool) false)).weaken
    (.of_le fun x => by
      enc_len [stepBudget, encStepIn, List.length_singleton])

/-- Evaluating a step-input function on `(x, false)`. -/
private theorem onTuple {β : Type} {encB : β ↪ List Bool} {f : Tuple × Bool → β}
    (h : ComputableInSpace f encStepIn encB stepBudget) :
    ComputableInSpace (fun x : Tuple => f (x, false)) encTuple encB
      fun x => stepBudget (x, false) :=
  budget_comp h pairFalse_inSpace (.refl _)

/-- The halting test on tuples. -/
private theorem haltT_inSpace :
    ComputableInSpace (fun x : Tuple => decide (x.1.1 = .done)) encTuple encBool
      fun x => stepBudget (x, false) :=
  onTuple (budget_finite (fun k : Ctl => decide (k = .done)) (fst' (fst' (fst encTuple encBool))))

/-- Whether the next step of the evaluation is a step of the slot graph, from the labels and the
frames. -/
private def atRootT (low : List Label) (fr : List (ReingoldPc × Label)) : Bool :=
  !low.isEmpty && low.tail.isEmpty && !fr.isEmpty &&
    (fun p : ReingoldPc × Label ↦ decide (p.1 = .call₀) || decide (p.1 = .call₁))
      (fr.headD (.zig₀, 0))

private theorem atRootT_eq (v : ℕ × ℕ) (low : List Label) (fr : List (ReingoldPc × Label)) :
    atRootT low fr = (⟨v, low, fr⟩ : ReingoldEvalState (ℕ × ℕ) Label).atRoot := by
  rcases low with _ | ⟨b, _ | ⟨b', l⟩⟩ <;> rcases fr with _ | ⟨⟨pc, a⟩, rest⟩ <;>
    try rfl
  cases pc <;> rfl

/-- Whether the next step of the evaluation is a step of the slot graph, within the budget. -/
private theorem atRootT_inSpace : ComputableInSpace
    (fun y : StepState × Bool ↦ atRootT y.1.eval.lower y.1.eval.frames)
    encStepInStruct encBool stepBudgetStruct := by
  have := len_le_stepBudgetStruct
  space [atRootT]

/-- The address on tuples. -/
private theorem addrT_inSpace :
    ComputableInSpace (fun x : Tuple ↦ addr (State.ofTuple x)) encTuple (encSilentOption encNat)
      fun x => stepBudget (x, false) := by
  have := len_le_stepBudgetStruct
  have := atRootT_inSpace
  have hstruct : ComputableInSpace (fun y : StepState × Bool =>
      if y.1.ctl = .hdrN then some y.1.cnt
      else if y.1.ctl = .hdrS then some (y.1.n + 1 + y.1.cnt)
      else if y.1.ctl = .hdrT then some (y.1.n + 1 + y.1.s + 1 + y.1.cnt)
      else if y.1.ctl = .eval then
        if atRootT y.1.eval.lower y.1.eval.frames then
          some (y.1.n + y.1.s + y.1.t + 3 + (y.1.eval.vertex.1 * y.1.n + y.1.eval.vertex.2))
        else none
      else none) encStepInStruct (encSilentOption encNat) stepBudgetStruct := by
    space
  refine (onTuple (budget_comp_linear hstruct stepInToStruct_inSpace)).of_enc_eq fun x ↦ ?_
  obtain ⟨⟨ctl, cnt⟩, ⟨⟨n, s, t⟩, d, l⟩, ⟨c, w, j⟩, v, low, fr⟩ := x
  cases ctl
  case eval => simp only [addr, State.ofTuple, StepState.ofTuple, atRootT_eq v]; rfl
  all_goals simp [addr, State.ofTuple, StepState.ofTuple]

/-! ### The step of the evaluation -/

/-- The next program counter of a frame. -/
private def nextPc : ReingoldPc → ReingoldPc
  | .zig₀ => .call₀
  | .call₀ => .zag₀
  | .zag₀ => .zig₁
  | .zig₁ => .call₁
  | .call₁ => .zag₁
  | .zag₁ => .finish
  | .finish => .finish

/-- Whether a program counter is a step of `H`. -/
private def isHStep : ReingoldPc → Bool
  | .zig₀ | .zag₀ | .zig₁ | .zag₁ => true
  | _ => false

/-- Whether a program counter is a rotation of the level below. -/
private def isCall : ReingoldPc → Bool
  | .call₀ | .call₁ => true
  | _ => false

/-- **The step of the evaluation, from the heads of the lists**: a step of `H` on the head label and
the label of the top frame, a rotation of the level below, as a step of the slot graph at level `1`
or a push, or the final permutation and a pop. -/
private def evalStepT (n : ℕ) (bit : Bool) (v : ℕ × ℕ) (low : List Label)
    (fr : List (ReingoldPc × Label)) : (ℕ × ℕ) × List Label × List (ReingoldPc × Label) :=
  if low.isEmpty || fr.isEmpty then (v, low, fr)
  else if isHStep (fr.headD (.zig₀, 0)).1 then
    ((v, (reingoldHStep base baseEquiv (fr.headD (.zig₀, 0)).1
        (low.headD 0, (fr.headD (.zig₀, 0)).2)).1 :: low.tail,
      (nextPc (fr.headD (.zig₀, 0)).1, (reingoldHStep base baseEquiv (fr.headD (.zig₀, 0)).1
        (low.headD 0, (fr.headD (.zig₀, 0)).2)).2) :: fr.tail))
  else if isCall (fr.headD (.zig₀, 0)).1 then
    if low.tail.isEmpty then
      ((slotRotN n v (low.headD 0) bit).1, (slotRotN n v (low.headD 0) bit).2 :: low.tail,
        (nextPc (fr.headD (.zig₀, 0)).1, (fr.headD (.zig₀, 0)).2) :: fr.tail)
    else
      (v, low.tail, (.zig₀, low.headD 0) ::
        (nextPc (fr.headD (.zig₀, 0)).1, (fr.headD (.zig₀, 0)).2) :: fr.tail)
  else (v, reingoldFinish baseEquiv (fr.headD (.zig₀, 0)).2 :: low, fr.tail)

private theorem evalStepT_eq (n : ℕ) (bit : Bool) (s : ReingoldEvalState (ℕ × ℕ) Label) :
    evalStepT n bit s.vertex s.lower s.frames =
      ((reingoldEvalStep base baseEquiv (slotRot n bit) s).vertex,
        (reingoldEvalStep base baseEquiv (slotRot n bit) s).lower,
        (reingoldEvalStep base baseEquiv (slotRot n bit) s).frames) := by
  obtain ⟨v, _ | ⟨b, l⟩, _ | ⟨⟨pc, a⟩, rest⟩⟩ := s
  all_goals try rfl
  cases pc <;> by_cases hl : l = [] <;> simp [evalStepT, reingoldEvalStep, isHStep, isCall, nextPc,
    slotRot, hl]

/-- **The step of the slot graph** on the slot, the head label and the bit read. -/
private theorem slotRotN_inSpace : ComputableInSpace
    (fun y : StepState × Bool => slotRotN y.1.n y.1.eval.vertex (y.1.eval.lower.headD 0) y.2)
    encStepInStruct (encProd (encProd encNat encNat) encLab) stepBudgetStruct :=
  ComputableInSpace.weaken (by space [slotRotN]) len_le_stepBudgetStruct

private def evalStepS (n : ℕ) (bit : Bool) (ev : EvalState) : EvalState :=
  let res := evalStepT n bit ev.vertex ev.lower ev.frames
  ⟨res.1, res.2.1, res.2.2⟩

/-- **The step of the evaluation** within the budget. -/
private theorem evalStepS_inSpace : ComputableInSpace
    (fun y : StepState × Bool => evalStepS y.1.n y.2 y.1.eval)
    encStepInStruct encEvalState stepBudgetStruct := by
  have := len_le_stepBudgetStruct
  have := slotRotN_inSpace
  have hHeadLab : ComputableInSpace (fun y : StepState × Bool => y.1.eval.lower.headD 0)
      encStepInStruct encLab stepBudgetStruct := by space
  have hTop : ComputableInSpace (fun y : StepState × Bool => y.1.eval.frames.headD (.zig₀, 0))
      encStepInStruct encFrame stepBudgetStruct := by space
  have hH := budget_finite (encC := encProd encLab encLab)
    (fun p : (ReingoldPc × Label) × Label => reingoldHStep base baseEquiv p.1.1 (p.2, p.1.2))
    (budget_prod hTop hHeadLab)
  have := budget_finite (encC := encFrame)
    (fun p : (ReingoldPc × Label) × (Label × Label) => (nextPc p.1.1, p.2.2))
    (budget_prod hTop hH)
  have := budget_finite (encC := encFrame)
    (fun p : ReingoldPc × Label => (nextPc p.1, p.2)) hTop
  have := budget_finite (encC := encFrame) (fun b : Label => (ReingoldPc.zig₀, b)) hHeadLab
  have := budget_finite (encC := encLab)
    (fun p : ReingoldPc × Label => reingoldFinish baseEquiv p.2) hTop
  have := budget_finite (encC := encBool) (fun p : ReingoldPc × Label => isHStep p.1) hTop
  have := budget_finite (encC := encBool) (fun p : ReingoldPc × Label => isCall p.1) hTop
  have hraw : ComputableInSpace
      (fun y : StepState × Bool =>
        evalStepT y.1.n y.2 y.1.eval.vertex y.1.eval.lower y.1.eval.frames)
      encStepInStruct encEval stepBudgetStruct := by
    space [evalStepT]
  exact hraw.of_enc_eq fun _ => rfl

/-! ### The step -/

/-- The step on tuples. -/
private def stepT (y : Tuple × Bool) : Tuple × List Bool :=
  ((step (State.ofTuple y.1) y.2).1.toTuple, (step (State.ofTuple y.1) y.2).2)

/-- **The step on tuples** within the budget. -/
private theorem stepT_inSpace : ComputableInSpace stepT encStepIn (encProd encTuple encBits)
    stepBudget := by
  have := len_le_stepBudgetStruct
  have := evalStepS_inSpace
  have hstate : ComputableInSpace (fun y : StepState × Bool => y.1)
      encStepInStruct encStepState stepBudgetStruct := fst encStepState encBool
  have hctl := encStepState_ctl_budget hstate
  have hcnt := encStepState_cnt_budget hstate
  have hn := encStepState_n_budget hstate
  have hs := encStepState_s_budget hstate
  have ht := encStepState_t_budget hstate
  have hdepth := encStepState_depth_budget hstate
  have hlen := encStepState_len_budget hstate
  have hc := encStepState_c_budget hstate
  have hw := encStepState_w_budget hstate
  have hj := encStepState_j_budget hstate
  have heval := encStepState_eval_budget hstate
  have := budget_finite (encC := encFrame)
    (fun l : Fin numLabels => (ReingoldPc.zig₀, labelEquiv l))
    (budget_finMod numLabels_pos hw)
  have hCtl (p : Ctl → Bool) := budget_finite (encC := encBool) p hctl
  have hHdr : ComputableInSpace (fun y : StepState × Bool =>
      if y.2 then { y.1 with cnt := y.1.cnt + 1 }
      else if y.1.ctl = .hdrN then { y.1 with ctl := .hdrS, cnt := 0, n := y.1.cnt }
      else if y.1.ctl = .hdrS then { y.1 with ctl := .hdrT, cnt := 0, s := y.1.cnt }
      else { y.1 with ctl := .size, cnt := y.1.n, t := y.1.cnt, depth := 524, len := 136240 })
      encStepInStruct encStepState stepBudgetStruct := by space
  have hSize0 : ComputableInSpace (fun y : StepState × Bool =>
      { y.1 with ctl := .start, c := 0 })
      encStepInStruct encStepState stepBudgetStruct := by space
  have hSize1 : ComputableInSpace (fun y : StepState × Bool =>
      { y.1 with cnt := y.1.cnt / 2, depth := y.1.depth + 16, len := y.1.len + 4168 })
      encStepInStruct encStepState stepBudgetStruct :=
    encStepState_mk_budget hctl (by space) hn hs ht (budget_natAdd hdepth (budget_const 16))
      (budget_natAdd hlen (budget_const 4168)) hc hw hj heval
  have hStart : ComputableInSpace (fun y : StepState × Bool =>
      { y.1 with ctl := .fill, w := y.1.c, j := y.1.len, eval := ⟨(y.1.s, y.1.s), [], []⟩ })
      encStepInStruct encStepState stepBudgetStruct :=
    encStepState_mk_budget (budget_const Ctl.fill) hcnt hn hs ht hdepth hlen hc hc hlen
      (encEvalState_mk_budget (budget_prod hs hs) (budget_const []) (budget_const []))
  have hSizeStart := budget_ite (hCtl fun k => decide (k = .size))
    (budget_ite (budget_natIsZero hcnt) hSize0 hSize1) hStart
  have hFillNext : ComputableInSpace (fun y : StepState × Bool =>
      if y.1.ctl = .fill then
        if y.1.eval.lower.length = y.1.depth then { y.1 with ctl := .next }
        else { y.1 with eval := { y.1.eval with lower := (0 : Label) :: y.1.eval.lower } }
      else if y.1.j = 0 then { y.1 with ctl := .check }
      else
        { y.1 with
          ctl := .eval, w := y.1.w / numLabels, j := y.1.j - 1,
          eval := { y.1.eval with frames := [(ReingoldPc.zig₀,
            labelEquiv ⟨y.1.w % numLabels, Nat.mod_lt _ numLabels_pos⟩)] } })
      encStepInStruct encStepState stepBudgetStruct := by space
  have hEvalCheck : ComputableInSpace (fun y : StepState × Bool =>
      if y.1.ctl = .eval then
        if y.1.eval.frames.isEmpty then
          { y.1 with ctl := .next, eval := { y.1.eval with lower := y.1.eval.lower.tail } }
        else { y.1 with eval := evalStepS y.1.n y.2 y.1.eval }
      else if y.1.ctl = .check then
        if y.1.w ≠ 0 ∨ y.1.eval.vertex.1 = y.1.t then { y.1 with ctl := .done }
        else { y.1 with ctl := .start, c := y.1.c + 1 }
      else y.1) encStepInStruct encStepState stepBudgetStruct := by space
  have hOut : ComputableInSpace (fun y : StepState × Bool =>
      if y.1.ctl = .check then if y.1.w ≠ 0 then [false]
        else if y.1.eval.vertex.1 = y.1.t then [true] else [] else [])
      encStepInStruct encBits stepBudgetStruct := by space
  have hStepStruct := budget_prod
    (budget_ite (hCtl fun k => decide (k = .hdrN ∨ k = .hdrS ∨ k = .hdrT)) hHdr
      (budget_ite (hCtl fun k => decide (k = .size ∨ k = .start)) hSizeStart
        (budget_ite (hCtl fun k => decide (k = .fill ∨ k = .next)) hFillNext hEvalCheck)))
    hOut
  refine (budget_comp_linear stepOutToTuple_inSpace
    (budget_comp_linear hStepStruct stepInToStruct_inSpace)).of_enc_eq
      fun ⟨⟨⟨ctl, cnt⟩, ⟨⟨n, s, t⟩, d, l⟩, ⟨c, w, j⟩, v, low, fr⟩, b⟩ ↦ ?_
  apply congrArg (encProd encTuple encBits)
  simp only [stepT, step, State.ofTuple, State.toTuple,
    StepState.ofTuple, StepState.toTuple, evalStepS]
  cases ctl <;> dsimp only
  case eval => by_cases h : fr = [] <;> simp [h, evalStepT_eq n b ⟨v, low, fr⟩]
  case size => by_cases h : cnt = 0 <;> simp [h]
  case fill => by_cases h : low.length = d <;> simp [h]
  case next => by_cases h : j = 0 <;> simp [h, labelOfNat]
  case check => by_cases hw : w = 0 <;> by_cases hv : v.1 = t <;> simp [hw, hv]
  all_goals cases b <;> simp

/-! ### On states -/

/-- **The space budget of a state**: the length of its encoded tuple with a bit. -/
def stateBudget (q : State) : ℕ :=
  stepBudget (q.toTuple, false)

private theorem stepBudget_bool (x : Tuple) (b : Bool) : stepBudget (x, b) = stepBudget
    (x, false) := by
  cases b <;> simp [stepBudget, encBool_apply]

/-- The halting test of `machine` is computable within the space budget of the state. -/
theorem halt_inSpace : ComputableInSpace machine.halt encState encBool stateBudget :=
  (haltT_inSpace.of_encIn_eq State.toTuple fun _ ↦ rfl).of_enc_eq fun _ ↦ rfl

/-- The address of `machine` is computable within the space budget of the state. -/
theorem addr_inSpace : ComputableInSpace machine.addr encState (encSilentOption encNat)
    stateBudget :=
  (addrT_inSpace.of_encIn_eq State.toTuple fun _ ↦ rfl).of_enc_eq fun _ ↦ rfl

/-- The step of `machine`, on a state and the bit read, is computable within the space budget of
the state. -/
theorem step_inSpace :
    ComputableInSpace (fun p : State × Bool => machine.step p.1 p.2)
      (encProd encState encBool) (encProd encState encBits) fun p => stateBudget p.1 := by
  have h := stepT_inSpace.of_encIn_eq (α' := State × Bool) (encIn' := encProd encState encBool)
    (fun p ↦ (p.1.toTuple, p.2)) fun _ ↦ rfl
  refine (h.mono_le fun p ↦ ?_).of_enc_eq fun _ ↦ rfl
  rw [stateBudget, stepBudget_bool]

/-- The step machine simulating the read machine has a resource certificate within the space
of its states together with the position of its head. -/
theorem machine_resourceCertificate :
    ∃ T, machine.toStepMachine.ResourceCertificate (encProd encState encNat)
    (ReadMachine.stateT encState T stateBudget) (ReadMachine.stateS encState stateBudget) :=
  ReadMachine.exists_toStepMachine_resourceCertificate halt_inSpace addr_inSpace step_inSpace

end Cslib.USTCON.Reader
