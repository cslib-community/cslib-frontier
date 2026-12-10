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

/-- Private right-nested `encProd` framing for `ReingoldEvalState (ℕ × ℕ) Label`: `vertex`
(`encProd encNat encNat`), `lower` (`encList encLab`), and `frames` (`encList encFrame`) in field
order, matching `encEval` bit-for-bit. -/
private enc_structure encReingoldEval : ReingoldEvalState (ℕ × ℕ) Label where
  vertex : (encProd encNat encNat), lower : (encList encLab), frames : (encList encFrame)

/-- Private right-nested `encProd` framing for `State`: `ctl` (`encCtl`), binary counters `cnt`,
`n`, `s`, `t`, `depth`, `len`, `c`, `w`, `j` (`encNat`), and `ev` (`encReingoldEval`) in field
order. Purely private flattened helper replacing the nested `Tuple` encoding inside the
step-certificate proofs; does not affect any public encoding. -/
private enc_structure encStateFlat : State where
  ctl : encCtl, cnt : encNat, n : encNat, s : encNat, t : encNat, depth : encNat, len : encNat,
  c : encNat, w : encNat, j : encNat, ev : encReingoldEval

private abbrev encStepInFlat : State × Bool ↪ List Bool :=
  encProd encStateFlat encBool

private def stepBudgetFlat (y : State × Bool) : ℕ :=
  (encStepInFlat y).length

private theorem len_le_stepBudgetFlat :
    (fun y => (encStepInFlat y).length) ≼ stepBudgetFlat :=
  .refl _

private theorem stepInToFlat_inSpace :
    ComputableInSpace (fun y : Tuple × Bool => (State.ofTuple y.1, y.2))
      encStepIn encStepInFlat stepBudget := by
  have := len_le_stepBudget
  space [State.ofTuple]

private theorem stepOutFromFlat_inSpace :
    ComputableInSpace (fun p : State × List Bool => (p.1.toTuple, p.2))
      (encProd encStateFlat encBits) (encProd encTuple encBits)
      fun p => (encProd encStateFlat encBits p).length := by
  have : (fun p => (encProd encStateFlat encBits p).length) ≼
      fun p => (encProd encStateFlat encBits p).length := .refl _
  space [State.toTuple]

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
    (fun y : State × Bool ↦ atRootT y.1.ev.lower y.1.ev.frames)
    encStepInFlat encBool stepBudgetFlat := by
  have := len_le_stepBudgetFlat
  space [atRootT]

/-- The address on tuples. -/
private theorem addrT_inSpace :
    ComputableInSpace (fun x : Tuple ↦ addr (State.ofTuple x)) encTuple (encSilentOption encNat)
      fun x => stepBudget (x, false) := by
  have := len_le_stepBudgetFlat
  have := atRootT_inSpace
  have hflat : ComputableInSpace (fun y : State × Bool =>
      if y.1.ctl = .hdrN then some y.1.cnt
      else if y.1.ctl = .hdrS then some (y.1.n + 1 + y.1.cnt)
      else if y.1.ctl = .hdrT then some (y.1.n + 1 + y.1.s + 1 + y.1.cnt)
      else if y.1.ctl = .eval then
        if atRootT y.1.ev.lower y.1.ev.frames then
          some (y.1.n + y.1.s + y.1.t + 3 + (y.1.ev.vertex.1 * y.1.n + y.1.ev.vertex.2))
        else none
      else none) encStepInFlat (encSilentOption encNat) stepBudgetFlat := by
    space
  refine (onTuple (budget_comp_linear hflat stepInToFlat_inSpace)).of_enc_eq fun x ↦ ?_
  obtain ⟨⟨ctl, cnt⟩, ⟨⟨n, s, t⟩, d, l⟩, ⟨c, w, j⟩, v, low, fr⟩ := x
  cases ctl
  case eval => simp only [addr, State.ofTuple, atRootT_eq v]; rfl
  all_goals simp [addr, State.ofTuple]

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
    (fr : List (ReingoldPc × Label)) : ReingoldEvalState (ℕ × ℕ) Label :=
  if low.isEmpty || fr.isEmpty then ⟨v, low, fr⟩
  else if isHStep (fr.headD (.zig₀, 0)).1 then
    ⟨v, (reingoldHStep base baseEquiv (fr.headD (.zig₀, 0)).1
        (low.headD 0, (fr.headD (.zig₀, 0)).2)).1 :: low.tail,
      (nextPc (fr.headD (.zig₀, 0)).1, (reingoldHStep base baseEquiv (fr.headD (.zig₀, 0)).1
        (low.headD 0, (fr.headD (.zig₀, 0)).2)).2) :: fr.tail⟩
  else if isCall (fr.headD (.zig₀, 0)).1 then
    if low.tail.isEmpty then
      ⟨(slotRotN n v (low.headD 0) bit).1, (slotRotN n v (low.headD 0) bit).2 :: low.tail,
        (nextPc (fr.headD (.zig₀, 0)).1, (fr.headD (.zig₀, 0)).2) :: fr.tail⟩
    else
      ⟨v, low.tail, (.zig₀, low.headD 0) ::
        (nextPc (fr.headD (.zig₀, 0)).1, (fr.headD (.zig₀, 0)).2) :: fr.tail⟩
  else ⟨v, reingoldFinish baseEquiv (fr.headD (.zig₀, 0)).2 :: low, fr.tail⟩

private theorem evalStepT_eq (n : ℕ) (bit : Bool) (s : ReingoldEvalState (ℕ × ℕ) Label) :
    evalStepT n bit s.vertex s.lower s.frames =
      reingoldEvalStep base baseEquiv (slotRot n bit) s := by
  obtain ⟨v, _ | ⟨b, l⟩, _ | ⟨⟨pc, a⟩, rest⟩⟩ := s
  all_goals try rfl
  cases pc <;> by_cases hl : l = [] <;> simp [evalStepT, reingoldEvalStep, isHStep, isCall, nextPc,
    slotRot, hl]

/-- **The step of the slot graph** on the slot, the head label and the bit read. -/
private theorem slotRotN_inSpace : ComputableInSpace
    (fun y : State × Bool => slotRotN y.1.n y.1.ev.vertex (y.1.ev.lower.headD 0) y.2)
    encStepInFlat (encProd (encProd encNat encNat) encLab) stepBudgetFlat :=
  ComputableInSpace.weaken (by space [slotRotN]) len_le_stepBudgetFlat

/-- **The step of the evaluation** within the budget. -/
private theorem evalStepT_inSpace : ComputableInSpace
    (fun y : State × Bool => evalStepT y.1.n y.2 y.1.ev.vertex y.1.ev.lower y.1.ev.frames)
    encStepInFlat encReingoldEval stepBudgetFlat := by
  have := len_le_stepBudgetFlat
  have := slotRotN_inSpace
  have hHeadLab : ComputableInSpace (fun y : State × Bool => y.1.ev.lower.headD 0)
      encStepInFlat encLab stepBudgetFlat := by space
  have hTop : ComputableInSpace (fun y : State × Bool => y.1.ev.frames.headD (.zig₀, 0))
      encStepInFlat encFrame stepBudgetFlat := by space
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
  space [evalStepT]

/-! ### The step -/

/-- The step on tuples. -/
private def stepT (y : Tuple × Bool) : Tuple × List Bool :=
  ((step (State.ofTuple y.1) y.2).1.toTuple, (step (State.ofTuple y.1) y.2).2)

/-- **The step on tuples** within the budget. -/
private theorem stepT_inSpace : ComputableInSpace stepT encStepIn (encProd encTuple encBits)
    stepBudget := by
  have := len_le_stepBudgetFlat
  have := evalStepT_inSpace
  have := budget_finite (encC := encFrame)
    (fun l : Fin numLabels => (ReingoldPc.zig₀, labelEquiv l))
    (budget_finMod numLabels_pos (encStateFlat_w_budget (fst encStateFlat encBool)))
  have hCtl (p : Ctl → Bool) :=
    budget_finite (encC := encBool) p (encStateFlat_ctl_budget (fst encStateFlat encBool))
  have hHdr : ComputableInSpace (fun y : State × Bool =>
      if y.2 then { y.1 with cnt := y.1.cnt + 1 }
      else if y.1.ctl = .hdrN then { y.1 with ctl := .hdrS, cnt := 0, n := y.1.cnt }
      else if y.1.ctl = .hdrS then { y.1 with ctl := .hdrT, cnt := 0, s := y.1.cnt }
      else { y.1 with ctl := .size, cnt := y.1.n, t := y.1.cnt, depth := 524, len := 136240 })
      encStepInFlat encStateFlat stepBudgetFlat := by space
  have hSizeStart := budget_ite (hCtl fun k => decide (k = .size))
    (budget_ite (budget_natIsZero (encStateFlat_cnt_budget (fst encStateFlat encBool)))
      (show ComputableInSpace (fun y : State × Bool => { y.1 with ctl := .start, c := 0 })
        encStepInFlat encStateFlat stepBudgetFlat by space)
      (show ComputableInSpace (fun y : State × Bool =>
          { y.1 with cnt := y.1.cnt / 2, depth := y.1.depth + 16, len := y.1.len + 4168 })
        encStepInFlat encStateFlat stepBudgetFlat by
          apply encStateFlat_mk_budget <;>
            first | exact budget_natAdd (by space) (budget_const _) | space))
    (show ComputableInSpace (fun y : State × Bool =>
        { y.1 with ctl := .fill, w := y.1.c, j := y.1.len, ev := ⟨(y.1.s, y.1.s), [], []⟩ })
      encStepInFlat encStateFlat stepBudgetFlat by apply encStateFlat_mk_budget <;> space)
  have hFillNext : ComputableInSpace (fun y : State × Bool =>
      if y.1.ctl = .fill then
        if y.1.ev.lower.length = y.1.depth then { y.1 with ctl := .next }
        else { y.1 with ev := { y.1.ev with lower := (0 : Label) :: y.1.ev.lower } }
      else if y.1.j = 0 then { y.1 with ctl := .check }
      else
        { y.1 with
          ctl := .eval, w := y.1.w / numLabels, j := y.1.j - 1,
          ev := { y.1.ev with frames := [(ReingoldPc.zig₀,
            labelEquiv ⟨y.1.w % numLabels, Nat.mod_lt _ numLabels_pos⟩)] } })
      encStepInFlat encStateFlat stepBudgetFlat := by space
  have hEvalCheck : ComputableInSpace (fun y : State × Bool =>
      if y.1.ctl = .eval then
        if y.1.ev.frames.isEmpty then
          { y.1 with ctl := .next, ev := { y.1.ev with lower := y.1.ev.lower.tail } }
        else { y.1 with ev := evalStepT y.1.n y.2 y.1.ev.vertex y.1.ev.lower y.1.ev.frames }
      else if y.1.ctl = .check then
        if y.1.w ≠ 0 ∨ y.1.ev.vertex.1 = y.1.t then { y.1 with ctl := .done }
        else { y.1 with ctl := .start, c := y.1.c + 1 }
      else y.1) encStepInFlat encStateFlat stepBudgetFlat := by space
  have hOut : ComputableInSpace (fun y : State × Bool =>
      if y.1.ctl = .check then if y.1.w ≠ 0 then [false]
        else if y.1.ev.vertex.1 = y.1.t then [true] else [] else [])
      encStepInFlat encBits stepBudgetFlat := by space
  have hStepFlat := budget_prod
    (budget_ite (hCtl fun k => decide (k = .hdrN ∨ k = .hdrS ∨ k = .hdrT)) hHdr
      (budget_ite (hCtl fun k => decide (k = .size ∨ k = .start)) hSizeStart
        (budget_ite (hCtl fun k => decide (k = .fill ∨ k = .next)) hFillNext hEvalCheck)))
    hOut
  refine (budget_comp_linear stepOutFromFlat_inSpace
    (budget_comp_linear hStepFlat stepInToFlat_inSpace)).of_enc_eq
      fun ⟨⟨⟨ctl, cnt⟩, ⟨⟨n, s, t⟩, d, l⟩, ⟨c, w, j⟩, v, low, fr⟩, b⟩ ↦ ?_
  apply congrArg (encProd encTuple encBits)
  simp only [stepT, step, State.ofTuple, State.toTuple]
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
