/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Computability.Machines.Turing.MultiTape.Alternating.Views
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Configurations
import CslibFrontier.Computability.Machines.Turing.MultiTape.InputAt
import CslibFrontier.Foundations.Data.BiTape.Operations
import CslibFrontier.Logics.Propositional.CNF
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Native alternating-machine transition rows

A paced machine view records whose turn it is separately from the owner of the current state. A
transition row reads an old configuration and determines all fields of the new one.

## Main results

`eval_compiledRow` checks the row on the bounded work window without clamping reads.

## References

* [Stockmeyer and Chandra, *Provably Difficult Combinatorial Games*][StockmeyerChandra1979]
-/

-- This companion module shares implementation details, not a public API.
set_option linter.privateModule false

/-!
## Strictly alternating play on ATM views

`nextViews` gives the legal moves; `Position.after` flips the turn on every move.
`WinsWithin` uses G₃'s finite marking convention: II stuck at stage zero, then retain
old wins and add existential or universal predecessors. The two stage transfers below
do not require the view graph to be acyclic. This pilot does not realize the moves
by G₃ variable flips.
-/

namespace Turing.MultiTapeATM.G3PacedViews

variable {k : ℕ} {State : Type}

/-- A finite ATM view together with the actual turn of the paced game. -/
structure Position (k : ℕ) (State : Type) where
  /-- `false` for I, `true` for II. -/
  secondToMove : Bool
  /-- The underlying machine view. -/
  view : FiniteCfg k Bool State

/-- Every move changes turns, even when the view is unchanged. -/
def Position.after (p : Position k State) (w : FiniteCfg k Bool State) : Position k State :=
  ⟨!p.secondToMove, w⟩

theorem Position.after_eq (p : Position k State) (w : FiniteCfg k Bool State) :
    p.after w = ⟨!p.secondToMove, w⟩ := by
  simp only [Position.after]

variable (atm : MultiTapeATM k Bool State)

/-- The native owner on a running view, and the losing player on a halted view. -/
def preferred (v : FiniteCfg k Bool State) : Bool :=
  match v.state with
  | some q => atm.universal q
  | none => decide (v.output = [true])

private def native (v : FiniteCfg k Bool State) (q : State) (b : Bool) : FiniteCfg k Bool State :=
  (v.step (atm.action q v.inputSymbol v.workTapeSymbols b)).summarizeOutput

/-- Each listed view `w` is reached in one move to `p.after w`. A wrong turn has exactly
one dummy move; a matched running turn has both native choices; a matched halt is stuck. -/
def nextViews (p : Position k State) : List (FiniteCfg k Bool State) :=
  if p.secondToMove = preferred atm p.view then
    match p.view.state with
    | none => []
    | some q => [native atm p.view q false, native atm p.view q true]
  else [p.view]

/-- Start on I's turn, regardless of which player owns the initial ATM state. -/
def start (input : List Bool) : Position k State :=
  ⟨false, atm.toPTM.toNTM.initView input⟩

private def Pre (t : Bool) (xs : List (FiniteCfg k Bool State))
    (P : FiniteCfg k Bool State → Prop) : Prop :=
  match t with
  | false => ∃ w ∈ xs, P w
  | true => ∀ w ∈ xs, P w

/-- Finite winning stages for I in the paced game. -/
def WinsWithin : ℕ → Position k State → Prop
  | 0, p => p.secondToMove = true ∧ nextViews atm p = []
  | n + 1, p => WinsWithin n p ∨
      Pre p.secondToMove (nextViews atm p) (fun w => WinsWithin n (p.after w))

variable {atm}

theorem preferred_running {v : FiniteCfg k Bool State} {q : State} (h : v.state = some q) :
    preferred atm v = atm.universal q := by
  simp only [preferred, h]

theorem preferred_halted {v : FiniteCfg k Bool State} (h : v.state = none) :
    preferred atm v = decide (v.output = [true]) := by
  simp only [preferred, h]

theorem nextViews_wrong {p : Position k State} (h : p.secondToMove ≠ preferred atm p.view) :
    nextViews atm p = [p.view] :=
  ite_eq_right h

theorem nextViews_halted {p : Position k State} (ht : p.secondToMove = preferred atm p.view)
    (hs : p.view.state = none) : nextViews atm p = [] := by
  simp only [nextViews, ite_eq_left ht, hs]

theorem mem_nextViews_running [Finite State] {p : Position k State} {q : State}
    {w : FiniteCfg k Bool State} (ht : p.secondToMove = preferred atm p.view)
    (hs : p.view.state = some q) :
    w ∈ nextViews atm p ↔ w ∈ atm.toPTM.toNTM.viewSucc p.view := by
  rw [nextViews, ite_eq_left ht, hs, mem_viewSucc_iff (atm := atm) hs]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (hw | hw)
    · exact ⟨false, hw⟩
    · exact ⟨true, hw⟩
  · rintro ⟨b, hb⟩
    cases b
    · exact Or.inl hb
    · exact Or.inr hb

theorem winsWithin_zero_iff {p : Position k State} :
    WinsWithin atm 0 p ↔
      p.secondToMove = true ∧ p.view.state = none ∧ p.view.output = [true] := by
  rcases p with ⟨t, v⟩
  cases t with
  | false => simp [WinsWithin]
  | true =>
    cases hs : v.state with
    | none => by_cases ho : v.output = [true] <;> simp [WinsWithin, nextViews, preferred, hs, ho]
    | some q => cases hq : atm.universal q <;> simp [WinsWithin, nextViews, preferred, hs, hq]

private theorem pre_singleton {t : Bool} {v : FiniteCfg k Bool State}
    {P : FiniteCfg k Bool State → Prop} : Pre t [v] P ↔ P v := by
  cases t <;> simp [Pre]

private theorem pre_nil {t : Bool} {P : FiniteCfg k Bool State → Prop} :
    Pre t [] P ↔ t = true := by
  cases t <;> simp [Pre]

private theorem pre_mono {t : Bool} {xs : List (FiniteCfg k Bool State)}
    {P Q : FiniteCfg k Bool State → Prop} (h : ∀ w, P w → Q w) : Pre t xs P → Pre t xs Q := by
  cases t with
  | false =>
    rintro ⟨w, hw, hP⟩
    exact ⟨w, hw, h w hP⟩
  | true => exact fun hP w hw => h w (hP w hw)

private theorem winsWithin_succ_pre_iff {p : Position k State} (n : ℕ) :
    WinsWithin atm (n + 1) p ↔
      Pre p.secondToMove (nextViews atm p) (fun w => WinsWithin atm n (p.after w)) := by
  refine ⟨?_, Or.inr⟩
  induction n generalizing p with
  | zero =>
    rintro (h | h)
    · obtain ⟨ht, hnil⟩ := h
      rw [ht, hnil, pre_nil]
    · exact h
  | succ n ih =>
    rintro (h | h)
    · exact pre_mono (fun _ hwin => Or.inl hwin) (ih h)
    · exact h

theorem winsWithin_succ_move_iff {p : Position k State} (n : ℕ) :
    WinsWithin atm (n + 1) p ↔
      if p.secondToMove then ∀ w ∈ nextViews atm p, WinsWithin atm n (p.after w)
      else ∃ w ∈ nextViews atm p, WinsWithin atm n (p.after w) := by
  rw [winsWithin_succ_pre_iff]
  cases p.secondToMove <;> rfl

private theorem pre_running [Finite State] {p : Position k State} {q : State}
    {P : FiniteCfg k Bool State → Prop} (ht : p.secondToMove = atm.universal q)
    (hs : p.view.state = some q) :
    Pre p.secondToMove (nextViews atm p) P ↔
      Pre (atm.universal q) (atm.toPTM.toNTM.viewSucc p.view) P := by
  have ha : p.secondToMove = preferred atm p.view := by simpa only [preferred, hs] using ht
  have hm (w) := mem_nextViews_running (p := p) (w := w) ha hs
  rw [ht]
  cases atm.universal q
  · exact exists_congr fun w => and_congr (hm w) Iff.rfl
  · exact forall_congr' fun w => imp_congr (hm w) Iff.rfl

private theorem view_succ_running [Finite State] {v : FiniteCfg k Bool State} {q : State}
    {n : ℕ} (hs : v.state = some q) :
    atm.ViewAcceptsWithin (n + 1) v ↔
      Pre (atm.universal q) (atm.toPTM.toNTM.viewSucc v) (atm.ViewAcceptsWithin n) := by
  cases ht : atm.universal q
  · exact viewAcceptsWithin_succ_of_existential hs ht
  · exact viewAcceptsWithin_succ_of_universal hs ht

private theorem pad {n : ℕ} (p : Position k State)
    (h : WinsWithin atm n ⟨preferred atm p.view, p.view⟩) : WinsWithin atm (n + 1) p := by
  rcases p with ⟨t, v⟩
  by_cases ht : t = preferred atm v
  · subst t
    exact Or.inl h
  · have hflip : (!t) = preferred atm v := by
      cases t <;> cases hv : preferred atm v <;> simp_all
    refine Or.inr ?_
    change Pre t (nextViews atm ⟨t, v⟩) (fun w => WinsWithin atm n ⟨!t, w⟩)
    rw [nextViews_wrong (p := ⟨t, v⟩) ht, pre_singleton]
    change WinsWithin atm n ⟨!t, v⟩
    rwa [hflip]

/-- Each native step costs at most two game moves; allow one extra for a terminal dummy. -/
theorem winsWithin_of_viewAcceptsWithin [Finite State] {n : ℕ} {p : Position k State}
    (h : atm.ViewAcceptsWithin n p.view) : WinsWithin atm (2 * n + 1) p := by
  induction n generalizing p with
  | zero =>
    obtain ⟨hs, ho⟩ := viewAcceptsWithin_zero_iff.mp h
    have ht : preferred atm p.view = true := by simp [preferred, hs, ho]
    exact pad (n := 0) p (winsWithin_zero_iff.mpr ⟨ht, hs, ho⟩)
  | succ n ih =>
    rw [Nat.mul_succ]
    apply pad (atm := atm) p
    let a : Position k State := ⟨preferred atm p.view, p.view⟩
    change WinsWithin atm ((2 * n + 1) + 1) a
    cases hs : p.view.state with
    | none =>
      have ho := (viewAcceptsWithin_of_halted hs).mp h
      exact Or.inl (ih (p := a) ((viewAcceptsWithin_of_halted hs).mpr ho))
    | some q =>
      have ht : a.secondToMove = atm.universal q := by simp only [a, preferred, hs]
      refine Or.inr ((pre_running (p := a) ht hs).mpr ?_)
      exact pre_mono (fun w hw => ih (p := a.after w) hw) ((view_succ_running hs).mp h)

/-- Erasing dummy moves never increases the finite stage. -/
theorem viewAcceptsWithin_of_winsWithin [Finite State] {n : ℕ} {p : Position k State}
    (h : WinsWithin atm n p) : atm.ViewAcceptsWithin n p.view := by
  induction n generalizing p with
  | zero =>
    obtain ⟨_, hs, ho⟩ := winsWithin_zero_iff.mp h
    exact viewAcceptsWithin_zero_iff.mpr ⟨hs, ho⟩
  | succ n ih =>
    change WinsWithin atm n p ∨
      Pre p.secondToMove (nextViews atm p) (fun w => WinsWithin atm n (p.after w)) at h
    rcases h with h | h
    · exact (ih h).mono (Nat.le_succ n)
    by_cases ht : p.secondToMove = preferred atm p.view
    · cases hs : p.view.state with
      | none =>
        have hII : p.secondToMove = true := by
          simpa only [nextViews_halted (p := p) ht hs, pre_nil] using h
        have ho : decide (p.view.output = [true]) = true := by
          simpa only [preferred, hs] using ht.symm.trans hII
        exact (viewAcceptsWithin_of_halted hs).mpr (of_decide_eq_true ho)
      | some q =>
        have hq : p.secondToMove = atm.universal q := by simpa only [preferred, hs] using ht
        exact (view_succ_running hs).mpr
          (pre_mono (fun w hw => ih (p := p.after w) hw) ((pre_running (p := p) hq hs).mp h))
    · have hstep : WinsWithin atm n (p.after p.view) := by
        simpa only [nextViews_wrong (p := p) ht, pre_singleton] using h
      exact (ih hstep).mono (Nat.le_succ n)

/-- In particular, a closed region of running views, such as a closed cycle, cannot win
at any finite stage. -/
theorem not_winsWithin_of_running_closed [Finite State] {C : FiniteCfg k Bool State → Prop}
    (hrun : ∀ v, C v → ∃ q, v.state = some q)
    (hclosed : ∀ v, C v → ∀ w ∈ atm.toPTM.toNTM.viewSucc v, C w)
    {p : Position k State} (hp : C p.view) (n : ℕ) : ¬ WinsWithin atm n p := by
  have hnever (m : ℕ) (v : FiniteCfg k Bool State) (hv : C v) :
      ¬ atm.ViewAcceptsWithin m v := by
    induction m generalizing v with
    | zero =>
      obtain ⟨q, hq⟩ := hrun v hv
      exact not_viewAcceptsWithin_zero hq
    | succ m ih =>
      obtain ⟨q, hq⟩ := hrun v hv
      intro h
      cases ht : atm.universal q
      · obtain ⟨w, hw, ha⟩ := (viewAcceptsWithin_succ_of_existential hq ht).mp h
        exact ih w (hclosed v hv w hw) ha
      · have hw : native atm v q false ∈ atm.toPTM.toNTM.viewSucc v :=
          (mem_viewSucc_iff hq).mpr ⟨false, rfl⟩
        exact ih _ (hclosed v hv _ hw) ((viewAcceptsWithin_succ_of_universal hq ht).mp h _ hw)
  exact fun h => hnever n p.view hp (viewAcceptsWithin_of_winsWithin h)

/-- ATM acceptance is a finite win from the initial I-turn position. -/
theorem accepts_iff_exists_winsWithin [Finite State] (input : List Bool) :
    atm.Accepts input ↔ ∃ n, WinsWithin atm n (start atm input) := by
  rw [accepts_iff_exists_viewAcceptsWithin (atm := atm) (input := input)]
  constructor
  · rintro ⟨n, h⟩
    exact ⟨2 * n + 1, winsWithin_of_viewAcceptsWithin (p := start atm input) h⟩
  · rintro ⟨n, h⟩
    exact ⟨n, viewAcceptsWithin_of_winsWithin h⟩

end Turing.MultiTapeATM.G3PacedViews

/-!
## Local work-tape cells on bounded native views

At radius `r`, slot `j` holds relative cell `j - r`. The padded read is blank
outside the window. An action reads a destination's shifted source slot, except
when the source is the head cell and the action replaces its symbol.
-/

namespace Turing.G3TapeWindow

open Cslib.Turing

private def capture {α : Type*} (tape : BiTape α) (r : ℕ) (j : Fin (2 * r + 1)) : Option α :=
  tape.read ((j.val : ℤ) - r)

private def offsetSlot (r : ℕ) (z : ℤ) : Option (Fin (2 * r + 1)) :=
  if h : -(r : ℤ) ≤ z ∧ z ≤ (r : ℤ) then
    some ⟨((r : ℤ) + z).toNat, by omega⟩
  else none

private def paddedRead {α : Type*} {r : ℕ} (cells : Fin (2 * r + 1) → Option α) (z : ℤ) :
    Option α :=
  (offsetSlot r z).elim none cells

private theorem outside_blank {α : Type*} (tape : BiTape α) (r : ℕ)
    (hsize : tape.spaceUsed ≤ r + 1) (z : ℤ)
    (hout : ¬ (-(r : ℤ) ≤ z ∧ z ≤ (r : ℤ))) : tape.read z = none := by
  change 1 + tape.left.toList.length + tape.right.toList.length ≤ r + 1 at hsize
  cases z with
  | ofNat n =>
    change ¬ (-(r : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) ≤ (r : ℤ)) at hout
    cases n with
    | zero => exact (hout (by omega)).elim
    | succ n =>
      have hlen : tape.right.toList.length ≤ n := by omega
      simp only [BiTape.read, StackTape.read_eq_getElem?, List.getElem?_eq_none hlen, Option.join]
      rfl
  | negSucc n =>
    have hlen : tape.left.toList.length ≤ n := by
      simp only [Int.negSucc_eq] at hout
      omega
    simp only [BiTape.read, StackTape.read_eq_getElem?, List.getElem?_eq_none hlen, Option.join]
    rfl

private theorem paddedRead_capture {α : Type*} (tape : BiTape α) (r : ℕ)
    (hsize : tape.spaceUsed ≤ r + 1) (z : ℤ) :
    paddedRead (capture tape r) z = tape.read z := by
  unfold paddedRead offsetSlot
  split
  next hin =>
    change tape.read (((r : ℤ) + z).toNat - (r : ℤ)) = tape.read z
    apply congrArg tape.read
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  next hout => exact (outside_blank tape r hsize z hout).symm

private def afterWrite {α : Type*} (cells : ℤ → Option α)
    (write : Option (Option α)) (z : ℤ) : Option α :=
  write.elim (cells z) (fun symbol => if z = 0 then symbol else cells z)

private inductive WorkCellSource (α : Type*) (r : ℕ)
  | constant (symbol : Option α)
  | copy (slot : Fin (2 * r + 1))

private def WorkCellSource.eval {α : Type*} {r : ℕ}
    (source : WorkCellSource α r) (cells : Fin (2 * r + 1) → Option α) : Option α :=
  match source with
  | .constant symbol => symbol
  | .copy i => cells i

private def workCellSource {α : Type*} (r : ℕ) (write : Option (Option α)) (z : ℤ) :
    WorkCellSource α r :=
  let old := (offsetSlot r z).elim (.constant none) .copy
  write.elim old fun symbol => if z = 0 then .constant symbol else old

private theorem eval_workCellSource {α : Type*} {r : ℕ}
    (cells : Fin (2 * r + 1) → Option α) (write : Option (Option α)) (z : ℤ) :
    (workCellSource r write z).eval cells = afterWrite (paddedRead cells) write z := by
  cases write with
  | none =>
    cases h : offsetSlot r z <;>
      simp [workCellSource, WorkCellSource.eval, afterWrite, paddedRead, h]
  | some symbol =>
    by_cases h : z = 0
    · simp [workCellSource, WorkCellSource.eval, afterWrite, h]
    · cases hslot : offsetSlot r z <;>
        simp [workCellSource, WorkCellSource.eval, afterWrite, paddedRead, h, hslot]

private theorem read_step {α : Type*} (tape : BiTape α)
    (action : Option (Option α) × SignType) (z : ℤ) :
    (tape.step action).read z = afterWrite tape.read action.1 (z + (action.2 : ℤ)) := by
  have hr : tape.Represents tape.read 0 := fun p => by simp only [zero_add]
  have hs := (hr.step action) z
  cases hw : action.1 <;> simpa only [afterWrite, hw, Option.elim_none, Option.elim_some,
    zero_add, Function.update_apply, add_comm (action.2 : ℤ) z] using hs

private theorem capture_step {α : Type*} (tape : BiTape α) (r : ℕ)
    (hsize : tape.spaceUsed ≤ r + 1) (action : Option (Option α) × SignType)
    (j : Fin (2 * r + 1)) :
    capture (tape.step action) r j =
      afterWrite (paddedRead (capture tape r)) action.1 ((j.val : ℤ) - r + (action.2 : ℤ)) := by
  change (tape.step action).read ((j.val : ℤ) - r) = _
  rw [read_step]
  have hpad : paddedRead (capture tape r) = tape.read := funext (paddedRead_capture tape r hsize)
  rw [hpad]

private theorem capture_step_source {α : Type*} (tape : BiTape α) (r : ℕ)
    (hsize : tape.spaceUsed ≤ r + 1) (action : Option (Option α) × SignType)
    (j : Fin (2 * r + 1)) :
    capture (tape.step action) r j =
      (workCellSource r action.1 ((j.val : ℤ) - r + (action.2 : ℤ))).eval (capture tape r) := by
  rw [eval_workCellSource, capture_step _ _ hsize]

private structure Snapshot (k r : ℕ) (State : Type) where
  state : Option State
  inputPos : ℕ
  work : Fin k → Fin (2 * r + 1) → Option Bool
  output : OutputSummary

private def snapshot {k : ℕ} {State : Type} (r : ℕ) (v : FiniteCfg k Bool State) :
    Snapshot k r State :=
  ⟨v.state, v.inputPos.val, fun tape => capture (v.workTapes tape) r,
    OutputSummary.ofList v.output⟩

private inductive CoreBit (k r n : ℕ) (State : Type)
  | turn
  | state (q : Option State)
  | output (summary : OutputSummary)
  | input (slot : Fin (n + 2))
  | work (tape : Fin k) (slot : Fin (2 * r + 1)) (valueBit : Bool)

private def CoreBit.fields (k r n : ℕ) (State : Type) :
    CoreBit k r n State ≃
      Unit ⊕ Option State ⊕ OutputSummary ⊕ Fin (n + 2) ⊕ (Fin k × Fin (2 * r + 1) × Bool) where
  toFun
    | .turn => .inl ()
    | .state q => .inr (.inl q)
    | .output s => .inr (.inr (.inl s))
    | .input j => .inr (.inr (.inr (.inl j)))
    | .work t j b => .inr (.inr (.inr (.inr (t, j, b))))
  invFun
    | .inl _ => .turn
    | .inr (.inl q) => .state q
    | .inr (.inr (.inl s)) => .output s
    | .inr (.inr (.inr (.inl j))) => .input j
    | .inr (.inr (.inr (.inr (t, j, b)))) => .work t j b
  left_inv b := by cases b <;> rfl
  right_inv := by
    rintro (⟨⟩ | q | s | i | ⟨t, j, b⟩) <;> rfl

private noncomputable def CoreBit.numbering (k r n : ℕ) (State : Type) [Fintype State] :
    CoreBit k r n State ≃
      Fin (1 + (Fintype.card (Option State) + (Fintype.card OutputSummary +
        ((n + 2) + k * ((2 * r + 1) * 2))))) :=
  let cell := ((Equiv.refl (Fin (2 * r + 1))).prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  let work := ((Equiv.refl (Fin k)).prodCongr cell).trans finProdFinEquiv
  let tapes := ((Equiv.refl (Fin (n + 2))).sumCongr work).trans finSumFinEquiv
  let output := ((Fintype.equivFin OutputSummary).sumCongr tapes).trans finSumFinEquiv
  let state := ((Fintype.equivFin (Option State)).sumCongr output).trans finSumFinEquiv
  (CoreBit.fields k r n State).trans ((finOneEquiv.symm.sumCongr state).trans finSumFinEquiv)

private def workBit (cell : Option Bool) (valueBit : Bool) : Bool :=
  if valueBit then cell.getD false else cell.isSome

private theorem workBit_injective : Function.Injective workBit := by
  intro left right h
  have hp := congrFun h false
  have hv := congrFun h true
  cases left <;> cases right <;> simp_all [workBit]

private def coreVal {k r n : ℕ} {State : Type} [DecidableEq State]
    (second : Bool) (s : Snapshot k r State) : CoreBit k r n State → Bool
  | .turn => second
  | .state q => decide (s.state = q)
  | .output summary => decide (s.output = summary)
  | .input slot => decide (s.inputPos = slot.val)
  | .work tape slot tag => workBit (s.work tape slot) tag

end Turing.G3TapeWindow

/-!
## A finite table for paced native moves

A native row combines an existing transition-table instruction with the old
output summary. Two dummy row families align the turn without changing the
view. An aligned halt enables no row.
-/

namespace Turing.MultiTapeATM.G3NativeRows

open G3PacedViews (Position preferred preferred_running preferred_halted
  nextViews nextViews_halted nextViews_wrong mem_nextViews_running)
open MultiTapeNTM.ConfigurationGraph (Instruction instructions mem_instructions)

private inductive Row (k : ℕ) (State : Type)
  | native (entry : Instruction k State) (output : OutputSummary)
  | dummyRunning (state : State)
  | dummyHalted (output : OutputSummary)

variable {k : ℕ} {State : Type} (atm : MultiTapeATM k Bool State)

private noncomputable def rows [Fintype State] : List (Row k State) :=
  let outputs := (Finset.univ : Finset OutputSummary).toList
  (instructions atm.toPTM.toNTM).flatMap (fun entry => outputs.map (.native entry)) ++
    (Finset.univ : Finset State).toList.map .dummyRunning ++ outputs.map .dummyHalted

private theorem mem_rows_native [Fintype State] (entry : Instruction k State)
    (output : OutputSummary) :
    Row.native entry output ∈ rows atm ↔
      atm.toPTM.toNTM.Tr entry.state entry.input entry.workTapes entry.action := by
  simp [rows, List.mem_flatMap, List.mem_map, mem_instructions]

private theorem dummyRunning_mem_rows [Fintype State] (q : State) :
    Row.dummyRunning (k := k) q ∈ rows atm := by
  simp [rows, List.mem_flatMap, List.mem_map]

private theorem dummyHalted_mem_rows [Fintype State] (output : OutputSummary) :
    Row.dummyHalted (k := k) output ∈ rows atm := by
  simp [rows, List.mem_flatMap, List.mem_map]

private def enabled (p : Position k State) : Row k State → Prop
  | .native entry output =>
    p.secondToMove = atm.universal entry.state ∧ p.view.state = some entry.state ∧
      p.view.inputSymbol = entry.input ∧ p.view.workTapeSymbols = entry.workTapes ∧
      OutputSummary.ofList p.view.output = output
  | .dummyRunning q => p.view.state = some q ∧ p.secondToMove ≠ atm.universal q
  | .dummyHalted output =>
    p.view.state = none ∧ OutputSummary.ofList p.view.output = output ∧
      p.secondToMove ≠ decide (output = .accept)

private def sourceTurn : Row k State → Bool
  | .native entry _ => atm.universal entry.state
  | .dummyRunning q => !(atm.universal q)
  | .dummyHalted output => !(decide (output = .accept))

private def Row.requiredState : Row k State → Option State
  | .native entry _ => some entry.state
  | .dummyRunning q => some q
  | .dummyHalted _ => none

private def Row.requiredOutput : Row k State → Option OutputSummary
  | .native _ output | .dummyHalted output => some output
  | .dummyRunning _ => none

private def Row.instruction : Row k State → Option (Instruction k State)
  | .native entry _ => some entry
  | .dummyRunning _ | .dummyHalted _ => none

private theorem enabled_iff_required {p : Position k State} (row : Row k State) :
    enabled atm p row ↔
      p.secondToMove = sourceTurn atm row ∧ p.view.state = row.requiredState ∧
      (∀ entry, row.instruction = some entry →
        p.view.inputSymbol = entry.input ∧ p.view.workTapeSymbols = entry.workTapes) ∧
      (∀ output, row.requiredOutput = some output →
        OutputSummary.ofList p.view.output = output) := by
  cases row with
  | native entry output =>
    simp [enabled, sourceTurn, Row.requiredState, Row.requiredOutput, Row.instruction, and_assoc]
  | dummyRunning q =>
    cases ht : p.secondToMove <;> cases hq : atm.universal q <;>
      simp [enabled, sourceTurn, Row.requiredState, Row.requiredOutput, Row.instruction, ht, hq]
  | dummyHalted output =>
    cases ht : p.secondToMove <;> cases ho : decide (output = .accept) <;>
      simp [enabled, sourceTurn, Row.requiredState, Row.requiredOutput, Row.instruction, ht, ho]

private theorem enabled_sourceTurn {p : Position k State} {row : Row k State}
    (he : enabled atm p row) : p.secondToMove = sourceTurn atm row :=
  ((enabled_iff_required atm row).mp he).1

private def target (v : FiniteCfg k Bool State) : Row k State → FiniteCfg k Bool State
  | .native entry output =>
    { v.step entry.action with output := (output.append entry.action.output).toList }
  | .dummyRunning _ | .dummyHalted _ => v

private def Row.writtenOutput : Row k State → Option OutputSummary
  | .native entry output => some (output.append entry.action.output)
  | .dummyRunning _ | .dummyHalted _ => none

private theorem target_state (v : FiniteCfg k Bool State) (row : Row k State) :
    (target v row).state = (row.instruction.map fun entry => entry.action.state).getD v.state := by
  cases row <;> rfl

private theorem target_outputSummary (v : FiniteCfg k Bool State) (row : Row k State) :
    OutputSummary.ofList (target v row).output =
      row.writtenOutput.getD (OutputSummary.ofList v.output) := by
  cases row <;> simp [target, Row.writtenOutput, OutputSummary.ofList_toList]

private theorem target_input (v : FiniteCfg k Bool State) (row : Row k State) :
    (target v row).input = v.input := by
  cases row <;> rfl

private theorem preferred_of_halted {v : FiniteCfg k Bool State} (h : v.state = none) :
    preferred atm v = decide (OutputSummary.ofList v.output = .accept) := by
  simp only [preferred_halted h, OutputSummary.ofList_eq_accept_iff]

private theorem target_native (v : FiniteCfg k Bool State) (entry : Instruction k State)
    (output : OutputSummary) (ho : OutputSummary.ofList v.output = output) :
    target v (.native entry output) = (v.step entry.action).summarizeOutput := by
  simp only [target, ← ho, FiniteCfg.summarizeOutput, MultiTapeNTM.outputClass, FiniteCfg.step,
    OutputSummary.ofList_append]

private theorem mem_nextViews_iff_exists_row [Fintype State] {p : Position k State}
    {w : FiniteCfg k Bool State} :
    w ∈ nextViews atm p ↔ ∃ row ∈ rows atm, enabled atm p row ∧ w = target p.view row := by
  constructor
  · intro hm
    by_cases ht : p.secondToMove = preferred atm p.view
    · cases hs : p.view.state with
      | none => simp only [nextViews_halted ht hs, List.not_mem_nil] at hm
      | some q =>
        obtain ⟨b, he⟩ :=
          (mem_viewSucc_iff (atm := atm) hs).mp ((mem_nextViews_running ht hs).mp hm)
        let entry : Instruction k State :=
          ⟨q, p.view.inputSymbol, p.view.workTapeSymbols,
            atm.action q p.view.inputSymbol p.view.workTapeSymbols b⟩
        refine ⟨.native entry (OutputSummary.ofList p.view.output), ?_,
          ⟨?_, hs, rfl, rfl, rfl⟩, ?_⟩
        · exact (mem_rows_native atm _ _).mpr ((tr_toNTM_iff_action atm).mpr ⟨b, rfl⟩)
        · simpa only [entry, preferred_running hs] using ht
        · rw [target_native _ _ _ rfl]
          exact he
    · rw [nextViews_wrong ht, List.mem_singleton] at hm
      cases hs : p.view.state with
      | none =>
        exact ⟨.dummyHalted (OutputSummary.ofList p.view.output),
          dummyHalted_mem_rows atm _,
          ⟨hs, rfl, (preferred_of_halted atm hs) ▸ ht⟩, hm⟩
      | some q =>
        exact ⟨.dummyRunning q, dummyRunning_mem_rows atm _,
          ⟨hs, by simpa only [preferred_running hs] using ht⟩, hm⟩
  · rintro ⟨row, hr, he, rfl⟩
    cases row with
    | native entry output =>
      obtain ⟨ht, hs, hi, hh, ho⟩ := he
      have hturn : p.secondToMove = preferred atm p.view := by
        rwa [preferred_running hs]
      obtain ⟨b, hb⟩ := (tr_toNTM_iff_action atm).mp ((mem_rows_native atm _ _).mp hr)
      refine (mem_nextViews_running hturn hs).mpr ((mem_viewSucc_iff (atm := atm) hs).mpr ⟨b, ?_⟩)
      rw [target_native _ _ _ ho, hb, hi, hh]
    | dummyRunning q =>
      obtain ⟨hs, ht⟩ := he
      have hturn : p.secondToMove ≠ preferred atm p.view := by
        rwa [preferred_running hs]
      rw [nextViews_wrong hturn]
      exact List.mem_singleton_self _
    | dummyHalted output =>
      obtain ⟨hs, ho, ht⟩ := he
      have hturn : p.secondToMove ≠ preferred atm p.view := by
        rwa [preferred_of_halted atm hs, ho]
      rw [nextViews_wrong hturn]
      exact List.mem_singleton_self _

private theorem reachable_of_mem_nextViews [Finite State] {input : List Bool} {p : Position k State}
    {w : FiniteCfg k Bool State}
    (hp : Relation.ReflTransGen atm.toPTM.toNTM.ViewStep (atm.toPTM.toNTM.initView input) p.view)
    (hw : w ∈ nextViews atm p) :
    Relation.ReflTransGen atm.toPTM.toNTM.ViewStep (atm.toPTM.toNTM.initView input) w := by
  by_cases ht : p.secondToMove = preferred atm p.view
  · cases hs : p.view.state with
    | none => simp only [nextViews_halted ht hs, List.not_mem_nil] at hw
    | some q => exact hp.tail (MultiTapeNTM.viewStep_of_mem_viewSucc
        ((mem_nextViews_running ht hs).mp hw))
  · rw [nextViews_wrong ht, List.mem_singleton] at hw
    exact hw ▸ hp

end Turing.MultiTapeATM.G3NativeRows

/-!
## A fixed-stride clause row

Use one slot per old header bit, two per new header bit, and one input-symbol check
plus four marker-movement clauses per input position. Work tapes use two head-symbol
checks and four clauses per cell. Tautologies fill unused slots, so the emitter can
find a clause's row and position without counting any preceding active checks.
-/

namespace Cslib.Complexity.G3IndexedRow

open Cslib.Logic.PL
open _root_.Turing (moveInputPos moveInputPosNat val_moveInputPos_eq_moveInputPosNat
  le_add_one_of_moveInputPosNat_eq)

variable {V : Type*} {header inputs tapes cells : ℕ}

private def tautology (v : V) : Clause V :=
  [(v, false), (v, true)]

private theorem eval_tautology (a : V → Bool) (v : V) :
    (tautology v).eval a = true := by
  cases h : a v <;> simp [tautology, h]

private def pin (v : V) (required : Option Bool) : Clause V :=
  required.elim (tautology v) fun b => [(v, b)]

private theorem eval_pin (a : V → Bool) (v : V) (required : Option Bool) :
    (pin v required).eval a = true ↔ ∀ b, required = some b → a v = b := by
  cases required <;> simp [pin, eval_tautology]

private theorem length_pin_le (v : V) (required : Option Bool) :
    (pin v required).length ≤ 2 := by
  cases required <;> simp [pin, tautology]

private def writeClause (dst : V) (src : Bool ⊕ V) (direction : Bool) : Clause V :=
  match src with
  | .inl b => if direction then tautology dst else [(dst, b)]
  | .inr v => [(v, !direction), (dst, direction)]

private theorem eval_write (a : V → Bool) (dst : V) (src : Bool ⊕ V) :
    (∀ d, (writeClause dst src d).eval a = true) ↔ a dst = src.elim id a := by
  cases src with
  | inl b => simp [Bool.forall_bool, writeClause, eval_tautology]
  | inr v =>
    cases hs : a v <;> cases hd : a dst <;> simp [Bool.forall_bool, writeClause, hs, hd]

private theorem length_writeClause_le (dst : V) (src : Bool ⊕ V) (direction : Bool) :
    (writeClause dst src direction).length ≤ 2 := by
  cases src <;> cases direction <;> simp [writeClause, tautology]

private def markerClause (dst : V) (incoming : Fin 3 → Option V) : Fin 4 → Clause V :=
  Fin.cases
    ((dst, false) :: List.ofFn fun i => (incoming i).elim (dst, false) fun v => (v, true))
    (fun i => (incoming i).elim (tautology dst) fun v => [(v, false), (dst, true)])

private theorem eval_marker_back (a : V → Bool) (dst : V) (incoming : Fin 3 → Option V) :
    (markerClause dst incoming 0).eval a = true ↔
      a dst = true → ∃ j v, incoming j = some v ∧ a v = true := by
  change Clause.eval a
    ((dst, false) :: List.ofFn fun i => (incoming i).elim (dst, false) fun v => (v, true)) =
      true ↔ _
  rw [Clause.eval_eq_true_iff]
  constructor
  · intro h hd
    obtain ⟨l, hl, hv⟩ := h
    rcases List.mem_cons.mp hl with rfl | hl
    · simp [hd] at hv
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      cases hi : incoming j with
      | none => simp [hi, hd] at hv
      | some v => exact ⟨j, v, hi, by simpa only [hi, Option.elim_some] using hv⟩
  · intro h
    cases hd : a dst with
    | false => exact ⟨(dst, false), List.mem_cons_self, hd⟩
    | true =>
      obtain ⟨j, v, hj, hv⟩ := h hd
      refine ⟨(v, true), List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, ?_⟩), hv⟩
      simp only [hj, Option.elim_some]

private theorem eval_marker_forward (a : V → Bool) (dst : V) (incoming : Fin 3 → Option V)
    (j : Fin 3) : (markerClause dst incoming j.succ).eval a = true ↔
      ∀ v, incoming j = some v → a v = true → a dst = true := by
  change ((incoming j).elim (tautology dst) fun v => [(v, false), (dst, true)]).eval a =
    true ↔ _
  cases incoming j with
  | none => simp [eval_tautology]
  | some v => cases hv : a v <;> cases hd : a dst <;> simp [hv, hd]

private theorem eval_marker (a : V → Bool) (dst : V) (incoming : Fin 3 → Option V) :
    (∀ j, (markerClause dst incoming j).eval a = true) ↔
      (a dst = true ↔ ∃ j v, incoming j = some v ∧ a v = true) := by
  constructor
  · intro h
    exact ⟨(eval_marker_back a dst incoming).mp (h 0), fun ⟨j, v, hj, hv⟩ =>
      (eval_marker_forward a dst incoming j).mp (h j.succ) v hj hv⟩
  · intro h j
    exact Fin.cases ((eval_marker_back a dst incoming).mpr h.mp)
      (fun i => (eval_marker_forward a dst incoming i).mpr fun v hi hv => h.mpr ⟨i, v, hi, hv⟩) j

private theorem length_markerClause_le (dst : V) (incoming : Fin 3 → Option V) (j : Fin 4) :
    (markerClause dst incoming j).length ≤ 4 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [markerClause]
  · cases h : incoming i <;> simp [markerClause, h, tautology]

private def candidate (j : ℕ) (i : Fin 3) : ℕ :=
  if i.val = 0 then j - 1 else if i.val = 1 then j else j + 1

private def markerSourceAt {n : ℕ} (d : SignType) (j : Fin (n + 2)) (i : Fin 3) :
    Option (Fin (n + 2)) :=
  if h : candidate j.val i < n + 2 ∧ moveInputPosNat n (candidate j.val i) d = j.val then
    some ⟨candidate j.val i, h.1⟩
  else none

private theorem exists_markerSourceAt_iff {n : ℕ} (p j : Fin (n + 2)) (d : SignType) :
    (∃ i, markerSourceAt d j i = some p) ↔ moveInputPos p d = j := by
  constructor
  · rintro ⟨i, hi⟩
    unfold markerSourceAt at hi
    split at hi
    next h =>
      have hv : candidate j.val i = p.val := congrArg Fin.val (Option.some.inj hi)
      exact Fin.ext ((val_moveInputPos_eq_moveInputPosNat p d).trans (hv ▸ h.2))
    next _ => cases hi
  · intro hm
    have he := (val_moveInputPos_eq_moveInputPosNat p d).symm.trans (congrArg Fin.val hm)
    have hb := le_add_one_of_moveInputPosNat_eq p.isLt he
    have hc : p.val = j.val - 1 ∨ p.val = j.val ∨ p.val = j.val + 1 := by omega
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, candidate j.val i = p.val := by
      rcases hc with h | h | h
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
      · exact ⟨2, h.symm⟩
    have hvalid : candidate j.val i < n + 2 ∧
        moveInputPosNat n (candidate j.val i) d = j.val := by
      rw [hi]
      exact ⟨p.isLt, he⟩
    exact ⟨i, by
      rw [markerSourceAt, dite_eq_left hvalid]
      exact congrArg some (Fin.ext hi)⟩

/-- Variable names for the header, one-hot input marker, and bounded work cells of a bank. -/
private structure Fields (V : Type*) (header inputs tapes cells : ℕ) where
  headerBit : Fin header → V
  markerBit : Fin inputs → V
  workBit : Fin tapes → Fin cells → Bool → V

/-- The old bit requirements and new bit sources for one native transition-table row. -/
private structure Row (header inputs tapes cells : ℕ) where
  headerGuard : Fin header → Option Bool
  headerSource : Fin header → Bool ⊕ Fin header
  inputGuard : Fin inputs → Option Bool
  markerSource : Fin inputs → Fin 3 → Option (Fin inputs)
  headGuard : Fin tapes → Bool → Option Bool
  cellSource : Fin tapes → Fin cells → Bool → Bool ⊕ Fin cells

/-- The six regions of a row's fixed-stride clause block, in serialization order. -/
private abbrev Slot (header inputs tapes cells : ℕ) :=
  Fin header ⊕ (Fin header × Bool) ⊕ Fin inputs ⊕ (Fin inputs × Fin 4) ⊕
    (Fin tapes × Bool) ⊕ (Fin tapes × Fin cells × Bool × Bool)

private abbrev Stride (header inputs tapes cells : ℕ) :=
  header + (header * 2 + (inputs + (inputs * 4 + (tapes * 2 + tapes * (cells * (2 * 2))))))

private def slotNumbering :
    Slot header inputs tapes cells ≃ Fin (Stride header inputs tapes cells) :=
  let boolPair := (finTwoEquiv.symm.prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  let workCell := ((Equiv.refl (Fin cells)).prodCongr boolPair).trans finProdFinEquiv
  let workWrite := ((Equiv.refl (Fin tapes)).prodCongr workCell).trans finProdFinEquiv
  let workRead := ((Equiv.refl (Fin tapes)).prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  let work := (workRead.sumCongr workWrite).trans finSumFinEquiv
  let move := ((finProdFinEquiv : Fin inputs × Fin 4 ≃ _).sumCongr work).trans finSumFinEquiv
  let input := ((Equiv.refl (Fin inputs)).sumCongr move).trans finSumFinEquiv
  let headerWrite := ((Equiv.refl (Fin header)).prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  let afterRead := (headerWrite.sumCongr input).trans finSumFinEquiv
  ((Equiv.refl (Fin header)).sumCongr afterRead).trans finSumFinEquiv

private def clauseAt (old new : Fields V header inputs tapes cells) (head : Fin cells)
    (row : Row header inputs tapes cells) : Slot header inputs tapes cells → Clause V
  | .inl i => pin (old.headerBit i) (row.headerGuard i)
  | .inr (.inl (i, d)) =>
    writeClause (new.headerBit i) ((row.headerSource i).map id old.headerBit) d
  | .inr (.inr (.inl j)) => pin (old.markerBit j) (row.inputGuard j)
  | .inr (.inr (.inr (.inl (j, d)))) =>
    markerClause (new.markerBit j) (fun i => (row.markerSource j i).map old.markerBit) d
  | .inr (.inr (.inr (.inr (.inl (t, b))))) => pin (old.workBit t head b) (row.headGuard t b)
  | .inr (.inr (.inr (.inr (.inr (t, j, b, d))))) =>
    writeClause (new.workBit t j b) ((row.cellSource t j b).map id fun i => old.workBit t i b) d

private def clauses (old new : Fields V header inputs tapes cells) (head : Fin cells)
    (row : Row header inputs tapes cells) : CNF V :=
  List.ofFn (clauseAt old new head row ∘ slotNumbering.symm)

private theorem length_of_mem_clauses_le (old new : Fields V header inputs tapes cells)
    (head : Fin cells) (row : Row header inputs tapes cells) {c : Clause V}
    (hc : c ∈ clauses old new head row) : c.length ≤ 4 := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
  change (clauseAt old new head row (slotNumbering.symm i)).length ≤ 4
  rcases slotNumbering.symm i with j | ⟨j, d⟩ | j | ⟨j, d⟩ | ⟨t, b⟩ | ⟨t, j, b, d⟩
  · exact (length_pin_le _ _).trans (by decide)
  · exact (length_writeClause_le _ _ _).trans (by decide)
  · exact (length_pin_le _ _).trans (by decide)
  · exact length_markerClause_le _ _ _
  · exact (length_pin_le _ _).trans (by decide)
  · exact (length_writeClause_le _ _ _).trans (by decide)

private theorem eval_clauses (a : V → Bool) (old new : Fields V header inputs tapes cells)
    (head : Fin cells) (row : Row header inputs tapes cells) :
    (clauses old new head row).eval a = true ↔
      (∀ i b, row.headerGuard i = some b → a (old.headerBit i) = b) ∧
      (∀ i, a (new.headerBit i) = ((row.headerSource i).map id old.headerBit).elim id a) ∧
      (∀ i b, row.inputGuard i = some b → a (old.markerBit i) = b) ∧
      (∀ i, a (new.markerBit i) = true ↔
        ∃ j v, (row.markerSource i j).map old.markerBit = some v ∧ a v = true) ∧
      (∀ t b v, row.headGuard t b = some v → a (old.workBit t head b) = v) ∧
      (∀ t j b, a (new.workBit t j b) =
        ((row.cellSource t j b).map id fun i => old.workBit t i b).elim id a) := by
  rw [CNF.eval_eq_true_iff]
  have heval :
      (∀ c ∈ clauses old new head row, Clause.eval a c = true) ↔
        ∀ s, (clauseAt old new head row s).eval a = true := by
    constructor
    · intro h s
      exact h _ (List.mem_ofFn.mpr ⟨slotNumbering s, by
        simp only [Function.comp_apply, Equiv.symm_apply_apply]⟩)
    · intro h c hc
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
      exact h (slotNumbering.symm i)
  rw [heval]
  simp only [Sum.forall, Prod.forall, clauseAt, eval_pin, eval_write, eval_marker]

private def guardedGridClause {rows stride : ℕ} (select : Fin rows → V)
    (checks : Fin rows → Fin stride → Clause V) (i : Fin (rows * stride)) : Clause V :=
  let slot := finProdFinEquiv.symm i
  (select slot.1, false) :: checks slot.1 slot.2

private theorem guardedGrid_order {rows stride : ℕ} (select : Fin rows → V)
    (checks : Fin rows → Fin stride → Clause V) :
    List.ofFn (guardedGridClause select checks) =
      (List.ofFn fun r => List.ofFn fun s => (select r, false) :: checks r s).flatten := by
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext r
  apply congrArg List.ofFn
  funext s
  have hi : finProdFinEquiv (r, s) =
      ⟨r.val * stride + s.val, by
        calc
          r.val * stride + s.val < (r.val + 1) * stride := by
            rw [Nat.add_mul, Nat.one_mul]
            exact Nat.add_lt_add_left s.isLt _
          _ ≤ rows * stride := Nat.mul_le_mul_right _ r.isLt⟩ :=
    Fin.ext (by
      change s.val + stride * r.val = r.val * stride + s.val
      ac_rfl)
  simp only [guardedGridClause, ← hi, Equiv.symm_apply_apply]

end Cslib.Complexity.G3IndexedRow

/-!
## Lowering a native row to indexed bit constraints

Old one-hot fields need only positive pins. New one-hot fields are written in
full. A dummy row copies the input marker, work cells and header except for
turn; a native row uses the actual input movement and work-tape update.
-/

namespace Turing.MultiTapeATM.G3NativeCompiler

open G3PacedViews (Position)
open G3TapeWindow (CoreBit capture capture_step_source coreVal snapshot
  workBit workBit_injective workCellSource)
open Cslib.Complexity.G3IndexedRow (Fields markerSourceAt)

variable {k r n : ℕ} {State V : Type}

/-- Turn, state, and output-summary fields of the core header. -/
private abbrev Header (State : Type) := Unit ⊕ Option State ⊕ OutputSummary

private abbrev HeaderSize (State : Type) [Fintype State] :=
  1 + (Fintype.card (Option State) + Fintype.card OutputSummary)

private noncomputable def headerNumbering [Fintype State] : Header State ≃ Fin (HeaderSize State) :=
  let stateOutput :=
    ((Fintype.equivFin (Option State)).sumCongr (Fintype.equivFin OutputSummary)).trans
      finSumFinEquiv
  (finOneEquiv.symm.sumCongr stateOutput).trans finSumFinEquiv

private def headerCoreBit : Header State → CoreBit k r n State
  | .inl _ => .turn
  | .inr (.inl state) => .state state
  | .inr (.inr output) => .output output

private noncomputable def coreFields [Fintype State] (label : CoreBit k r n State → V) :
    Fields V (HeaderSize State) (n + 2) k (2 * r + 1) where
  headerBit i := label (headerCoreBit (headerNumbering.symm i))
  markerBit i := label (.input i)
  workBit t j b := label (.work t j b)

private def requiredHeader [DecidableEq State] (atm : MultiTapeATM k Bool State)
    (row : G3NativeRows.Row k State) : Header State → Option Bool
  | .inl _ => some (G3NativeRows.sourceTurn atm row)
  | .inr (.inl q) => if row.requiredState = q then some true else none
  | .inr (.inr o) => if row.requiredOutput = some o then some true else none

private def headerValue [DecidableEq State] (turn : Bool) (state : Option State)
    (output : OutputSummary) : Header State → Bool
  | .inl _ => turn
  | .inr (.inl q) => decide (state = q)
  | .inr (.inr o) => decide (output = o)

private theorem coreVal_headerCoreBit [DecidableEq State] (turn : Bool)
    (v : FiniteCfg k Bool State) (i : Header State) :
    coreVal (n := n) turn (snapshot r v) (headerCoreBit i) =
      headerValue turn v.state (OutputSummary.ofList v.output) i := by
  rcases i with u | q | o <;> rfl

private theorem requiredHeader_iff [DecidableEq State] (atm : MultiTapeATM k Bool State)
    (row : G3NativeRows.Row k State) (turn : Bool) (state : Option State)
    (output : OutputSummary) :
    (∀ i b, requiredHeader atm row i = some b → headerValue turn state output i = b) ↔
      turn = G3NativeRows.sourceTurn atm row ∧ state = row.requiredState ∧
      (∀ o, row.requiredOutput = some o → output = o) := by
  constructor
  · intro h
    refine ⟨h (.inl ()) _ rfl, ?_, ?_⟩
    · exact of_decide_eq_true (h (.inr (.inl row.requiredState)) true (by simp [requiredHeader]))
    · intro o ho
      exact of_decide_eq_true (h (.inr (.inr o)) true (by simp [requiredHeader, ho]))
  · rintro ⟨ht, hs, ho⟩ (u | q | o) b hb
    · exact ht.trans (Option.some.inj hb)
    · by_cases hq : row.requiredState = q
      · have hp : true = b :=
          Option.some.inj (by simpa only [requiredHeader, ite_eq_left hq] using hb)
        exact (decide_eq_true (hs.trans hq)).trans hp
      · simp [requiredHeader, hq] at hb
    · by_cases hout : row.requiredOutput = some o
      · have hp : true = b :=
          Option.some.inj (by simpa only [requiredHeader, ite_eq_left hout] using hb)
        exact (decide_eq_true (ho o hout)).trans hp
      · simp [requiredHeader, hout] at hb

private def writtenHeader [DecidableEq State] (atm : MultiTapeATM k Bool State)
    (row : G3NativeRows.Row k State) : Header State → Option Bool
  | .inl _ => some (!(G3NativeRows.sourceTurn atm row))
  | .inr (.inl q) => row.instruction.map fun entry => decide (entry.action.state = q)
  | .inr (.inr o) => row.writtenOutput.map fun output => decide (output = o)

private def requiredInput (word : List Bool) (row : G3NativeRows.Row k State)
    (pos : Fin (word.length + 2)) : Option Bool :=
  row.instruction.bind fun entry => if inputAt word pos.val = entry.input then none else some false

private theorem requiredInput_iff (word : List Bool) (row : G3NativeRows.Row k State)
    (p : Fin (word.length + 2)) :
    (∀ j b, requiredInput word row j = some b → decide (p = j) = b) ↔
      ∀ entry, row.instruction = some entry → inputAt word p.val = entry.input := by
  constructor
  · intro h entry he
    by_contra hread
    have hb : requiredInput word row p = some false := by simp [requiredInput, he, hread]
    have hp := h p false hb
    simp at hp
  · intro h j b hb
    unfold requiredInput at hb
    generalize he : row.instruction = instruction at hb
    cases instruction with
    | none => cases hb
    | some entry =>
      by_cases hj : inputAt word j.val = entry.input
      · simp [hj] at hb
      · have hfalse : false = b :=
          Option.some.inj (by simpa [hj] using hb)
        have hne : p ≠ j := fun hpj => hj (hpj ▸ h entry he)
        exact (decide_eq_false hne).trans hfalse

private theorem requiredWork_iff (row : G3NativeRows.Row k State)
    (current : Fin k → Option Bool) :
    (∀ t tag b, (row.instruction.map fun entry => workBit (entry.workTapes t) tag) = some b →
      workBit (current t) tag = b) ↔
      ∀ entry, row.instruction = some entry → current = entry.workTapes := by
  constructor
  · intro h entry he
    funext t
    apply workBit_injective
    funext tag
    exact h t tag _ (by simp only [he, Option.map_some])
  · intro h t tag b hb
    generalize he : row.instruction = instruction at hb
    cases instruction with
    | none => cases hb
    | some entry =>
      have hbit := congrFun (h entry he) t
      rw [hbit]
      exact Option.some.inj hb

private def inputSource (row : G3NativeRows.Row k State) (dst : Fin (n + 2)) (i : Fin 3) :
    Option (Fin (n + 2)) :=
  row.instruction.elim (if i = 0 then some dst else none)
    (fun entry => markerSourceAt entry.action.inputTape dst i)

private def cellSource (row : G3NativeRows.Row k State) (t : Fin k)
    (j : Fin (2 * r + 1)) (tag : Bool) : Bool ⊕ Fin (2 * r + 1) :=
  row.instruction.elim (.inr j) fun entry =>
    let update := entry.action.workTapes t
    match workCellSource r update.1 ((j.val : ℤ) - r + (update.2 : ℤ)) with
    | .constant symbol => .inl (workBit symbol tag)
    | .copy i => .inr i

private noncomputable def compileRow [Fintype State] [DecidableEq State]
    (atm : MultiTapeATM k Bool State) (word : List Bool) (r : ℕ) (row : G3NativeRows.Row k State) :
    Cslib.Complexity.G3IndexedRow.Row (HeaderSize State) (word.length + 2) k (2 * r + 1) where
  headerGuard i := requiredHeader atm row (headerNumbering.symm i)
  headerSource i := (writtenHeader atm row (headerNumbering.symm i)).elim (.inr i) Sum.inl
  inputGuard := requiredInput word row
  markerSource := inputSource row
  headGuard t b := row.instruction.map fun entry => workBit (entry.workTapes t) b
  cellSource := cellSource row

private def inputCursor (word : List Bool) (v : FiniteCfg k Bool State) (hword : v.input = word) :
    Fin (word.length + 2) :=
  Fin.cast (congrArg (fun w : List Bool => w.length + 2) hword) v.inputPos

private theorem input_at_cursor (word : List Bool) (v : FiniteCfg k Bool State)
    (hword : v.input = word) : inputAt word (inputCursor word v hword).val = v.inputSymbol := by
  subst word
  exact (Cfg.inputSymbol_eq_inputAt v.toCfg).symm

private abbrev headSlot (r : ℕ) : Fin (2 * r + 1) :=
  ⟨r, by omega⟩

private theorem capture_head (v : FiniteCfg k Bool State) (r : ℕ) (t : Fin k) :
    capture (v.workTapes t) r (headSlot r) = v.workTapeSymbols t := by
  change (v.workTapes t).read ((r : ℤ) - r) = (v.workTapes t).head
  rw [sub_self]
  rfl

private theorem sourceChecks_iff [Fintype State] [DecidableEq State]
    (atm : MultiTapeATM k Bool State) (word : List Bool) (p : Position k State)
    (hword : p.view.input = word) (r : ℕ) (row : G3NativeRows.Row k State) :
    let c := compileRow atm word r row
    (∀ i b, c.headerGuard i = some b → headerValue p.secondToMove p.view.state
      (OutputSummary.ofList p.view.output) (headerNumbering.symm i) = b) ∧
    (∀ j b, c.inputGuard j = some b → decide (inputCursor word p.view hword = j) = b) ∧
    (∀ t tag b, c.headGuard t tag = some b →
      workBit (capture (p.view.workTapes t) r (headSlot r)) tag = b) ↔
      G3NativeRows.enabled atm p row := by
  dsimp only [compileRow]
  have hheader : ∀ i : Header State, ∃ j, headerNumbering.symm j = i :=
    headerNumbering.symm.surjective
  rw [show (∀ i b, requiredHeader atm row (headerNumbering.symm i) = some b →
        headerValue p.secondToMove p.view.state (OutputSummary.ofList p.view.output)
          (headerNumbering.symm i) = b) ↔
      (∀ j b, requiredHeader atm row j = some b →
        headerValue p.secondToMove p.view.state (OutputSummary.ofList p.view.output) j = b) from
      ⟨fun h j => by obtain ⟨i, rfl⟩ := hheader j; exact h i, fun h i => h _⟩,
    requiredHeader_iff, requiredInput_iff]
  simp only [capture_head, requiredWork_iff, input_at_cursor, G3NativeRows.enabled_iff_required]
  exact ⟨fun ⟨⟨ht, hs, ho⟩, hi, hw⟩ => ⟨ht, hs, fun e he => ⟨hi e he, hw e he⟩, ho⟩,
    fun ⟨ht, hs, hreads, ho⟩ => ⟨⟨ht, hs, ho⟩, fun e he => (hreads e he).1,
      fun e he => (hreads e he).2⟩⟩

private theorem exists_inputSource_iff (row : G3NativeRows.Row k State)
    (p j : Fin (n + 2)) :
    (∃ i, inputSource row j i = some p) ↔
      row.instruction.elim p (fun entry => moveInputPos p entry.action.inputTape) = j := by
  cases he : row.instruction with
  | none =>
    simp only [inputSource, he, Option.elim_none]
    constructor
    · rintro ⟨i, hi⟩
      split at hi
      · exact (Option.some.inj hi).symm
      · cases hi
    · rintro rfl
      exact ⟨0, by simp⟩
  | some entry =>
    simpa only [inputSource, he, Option.elim_some] using
      Cslib.Complexity.G3IndexedRow.exists_markerSourceAt_iff p j entry.action.inputTape

private theorem writtenHeader_spec [DecidableEq State] (atm : MultiTapeATM k Bool State)
    (row : G3NativeRows.Row k State) (v : FiniteCfg k Bool State) (turn : Bool)
    (i : Header State) :
    (writtenHeader atm row i).getD (headerValue turn v.state (OutputSummary.ofList v.output) i) =
      headerValue (!(G3NativeRows.sourceTurn atm row)) (G3NativeRows.target v row).state
        (OutputSummary.ofList (G3NativeRows.target v row).output) i := by
  rcases i with u | q | o
  · rfl
  · rw [G3NativeRows.target_state]
    cases row <;> rfl
  · rw [G3NativeRows.target_outputSummary]
    cases row <;> rfl

private theorem target_cursor_eq (word : List Bool) (v : FiniteCfg k Bool State)
    (hword : v.input = word) (row : G3NativeRows.Row k State) :
    inputCursor word (G3NativeRows.target v row)
      ((G3NativeRows.target_input v row).trans hword) =
        row.instruction.elim (inputCursor word v hword)
          (fun entry => moveInputPos (inputCursor word v hword) entry.action.inputTape) := by
  subst word
  cases row <;> apply Fin.ext <;> rfl

private theorem cellSource_spec (v : FiniteCfg k Bool State) (row : G3NativeRows.Row k State)
    (t : Fin k) (j : Fin (2 * r + 1)) (tag : Bool) (hsize : (v.workTapes t).spaceUsed ≤ r + 1) :
    (cellSource row t j tag).elim id (fun i => workBit (capture (v.workTapes t) r i) tag) =
      workBit (capture ((G3NativeRows.target v row).workTapes t) r j) tag := by
  cases row with
  | native entry output =>
    have hread := capture_step_source (v.workTapes t) r hsize (entry.action.workTapes t) j
    change capture ((G3NativeRows.target v (.native entry output)).workTapes t) r j = _ at hread
    rw [hread]
    let src := workCellSource r (entry.action.workTapes t).1
      ((j.val : ℤ) - r + ((entry.action.workTapes t).2 : ℤ))
    change (match src with
      | .constant symbol => Sum.inl (workBit symbol tag)
      | .copy i => Sum.inr i).elim id (fun i => workBit (capture (v.workTapes t) r i) tag) =
        workBit (src.eval (capture (v.workTapes t) r)) tag
    cases src <;> rfl
  | dummyRunning _ | dummyHalted _ => rfl

private theorem eval_compiledRow [Fintype State] [DecidableEq State]
    (atm : MultiTapeATM k Bool State) (word : List Bool) (p : Position k State)
    (hword : p.view.input = word) (r : ℕ) (row : G3NativeRows.Row k State)
    (hsize : ∀ t, (p.view.workTapes t).spaceUsed ≤ r + 1)
    (old new : CoreBit k r word.length State → V) (a : V → Bool)
    (hold : ∀ b, a (old b) = coreVal p.secondToMove (snapshot r p.view) b) :
    (Cslib.Complexity.G3IndexedRow.clauses (coreFields old) (coreFields new)
      (headSlot r) (compileRow atm word r row)).eval a = true ↔
      G3NativeRows.enabled atm p row ∧ ∀ b, a (new b) =
        coreVal (!(G3NativeRows.sourceTurn atm row))
          (snapshot r (G3NativeRows.target p.view row)) b := by
  let c := compileRow atm word r row
  let v' := G3NativeRows.target p.view row
  let turn' := !(G3NativeRows.sourceTurn atm row)
  let cursor := inputCursor word p.view hword
  let cursor' := inputCursor word v' ((G3NativeRows.target_input p.view row).trans hword)
  have oldHeader (i : Header State) :
      a (old (headerCoreBit i)) =
        headerValue p.secondToMove p.view.state (OutputSummary.ofList p.view.output) i :=
    (hold _).trans (coreVal_headerCoreBit _ _ _)
  have oldMarker (j : Fin (word.length + 2)) : a (old (.input j)) = decide (cursor = j) := by
    rw [hold]
    change decide (p.view.inputPos.val = j.val) = decide (cursor = j)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have oldWork (t : Fin k) (j : Fin (2 * r + 1)) (tag : Bool) :
      a (old (.work t j tag)) = workBit (capture (p.view.workTapes t) r j) tag :=
    hold _
  have newHeader (i : Fin (HeaderSize State)) :
      ((c.headerSource i).map id (coreFields old).headerBit).elim id a =
        coreVal (n := word.length) turn' (snapshot r v')
          (headerCoreBit (headerNumbering.symm i)) := by
    rw [coreVal_headerCoreBit, ← writtenHeader_spec atm row p.view p.secondToMove, ← oldHeader]
    dsimp only [c, compileRow, coreFields]
    cases writtenHeader atm row (headerNumbering.symm i) <;> rfl
  have newMarker (j : Fin (word.length + 2)) :
      (∃ i v, (c.markerSource j i).map (coreFields old).markerBit = some v ∧ a v = true) ↔
        coreVal (n := word.length) turn' (snapshot r v') (.input j) = true := by
    have h : (∃ i v, (c.markerSource j i).map (coreFields old).markerBit = some v ∧ a v = true) ↔
        ∃ i, inputSource row j i = some cursor := by
      change (∃ i v, (inputSource row j i).map (fun q => old (.input q)) = some v ∧ a v = true) ↔ _
      constructor
      · rintro ⟨i, v, hv, ha⟩
        obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hv
        rw [oldMarker, decide_eq_true_eq] at ha
        exact ⟨i, hq.trans (congrArg some ha.symm)⟩
      · rintro ⟨i, hi⟩
        exact ⟨i, _, Option.map_eq_some_iff.mpr ⟨cursor, hi, rfl⟩,
          (oldMarker cursor).trans (decide_eq_true rfl)⟩
    rw [h, exists_inputSource_iff, ← target_cursor_eq word p.view hword row]
    change cursor' = j ↔ decide (v'.inputPos.val = j.val) = true
    rw [decide_eq_true_eq, Fin.ext_iff]
    rfl
  have newWork (t : Fin k) (j : Fin (2 * r + 1)) (tag : Bool) :
      ((c.cellSource t j tag).map id (fun i => (coreFields old).workBit t i tag)).elim id a =
        coreVal (n := word.length) turn' (snapshot r v') (.work t j tag) := by
    change ((cellSource row t j tag).map id (fun i => old (.work t i tag))).elim id a =
      workBit (capture ((G3NativeRows.target p.view row).workTapes t) r j) tag
    rw [← cellSource_spec p.view row t j tag (hsize t), ← funext (fun i => oldWork t i tag)]
    cases cellSource row t j tag <;> rfl
  have hguard := sourceChecks_iff atm word p hword r row
  change (Cslib.Complexity.G3IndexedRow.clauses (coreFields old) (coreFields new)
    (headSlot r) c).eval a = true ↔ _
  rw [Cslib.Complexity.G3IndexedRow.eval_clauses]
  simp only [newHeader, newMarker, newWork, ← Bool.eq_iff_iff]
  simp only [coreFields, oldHeader, oldMarker, oldWork]
  constructor
  · rintro ⟨hh, wh, hi, wi, hw, ww⟩
    refine ⟨hguard.mp ⟨hh, hi, hw⟩, ?_⟩
    intro b
    cases b with
    | turn =>
      simpa only [Equiv.symm_apply_apply, headerCoreBit] using wh (headerNumbering (.inl ()))
    | state q =>
      simpa only [Equiv.symm_apply_apply, headerCoreBit] using wh (headerNumbering (.inr (.inl q)))
    | output o =>
      simpa only [Equiv.symm_apply_apply, headerCoreBit] using wh (headerNumbering (.inr (.inr o)))
    | input j => exact wi j
    | work t j b => exact ww t j b
  · rintro ⟨hen, hnew⟩
    obtain ⟨hh, hi, hw⟩ := hguard.mpr hen
    exact ⟨hh, fun i => hnew _, hi, fun j => hnew _, hw, fun t j b => hnew _⟩

end Turing.MultiTapeATM.G3NativeCompiler
