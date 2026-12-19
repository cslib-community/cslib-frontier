/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.BoolExpr
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD

/-!
# Cell netlists and the equivalence of cones

A **cell netlist** (`Cslib.Digital.CellNetlist`) is a synchronous netlist whose combinational
elements are library cells: each cell is a Boolean function of its input pins, given as an
expression (`Cslib.Digital.BoolExpr`, variable `k` being pin `k`), with the numbers of the
signals on its pins. Signals are numbered as in `Cslib.Digital.Netlist`: the inputs, the
flip-flop outputs, then one signal per cell (its output). A cell with several outputs is several
cells on the same pins.

Cell netlists are compared with gate netlists cone by cone over the register boundary: the truth
table of a cell signal over a few stable signals (`Cslib.Digital.CellNetlist.truthTable`) is
computed bit-parallel on a cone of cells, like `Cslib.Digital.Netlist.truthTable` for gates, and
is exact (`Cslib.Digital.CellNetlist.testBit_truthTable`). So equal tables of a cell signal and
a gate signal mean equal values in every cycle in which the stable signals agree
(`Cslib.Digital.CellNetlist.getD_signals_eq_of_truthTable_eq`), which the kernel checks by
comparing two natural numbers.

## Main definitions

* `Cslib.Digital.CellNetlist`, `Cslib.Digital.CellNetlist.signals`,
  `Cslib.Digital.CellNetlist.step`, `Cslib.Digital.CellNetlist.WellFormed`.
* `Cslib.Digital.CellNetlist.coneEval`, `Cslib.Digital.CellNetlist.coneClosed`,
  `Cslib.Digital.CellNetlist.truthTable`.

## Main results

* `Cslib.Digital.CellNetlist.getD_signals_cell`: a cell's output is its function of its pins.
* `Cslib.Digital.CellNetlist.testBit_truthTable`: the truth table of a cell signal is exact.
* `Cslib.Digital.CellNetlist.getD_signals_eq_of_truthTable_eq`: equal tables give equal signals.
-/

@[expose] public section

namespace Cslib.Digital

/-- A synchronous netlist of cells: `inputs` inputs, one D flip-flop per entry of `next` (the
signal on its input `D`), and the cells, each a Boolean function of its pins (variable `k` is pin
`k`) with the signals on its pins. -/
structure CellNetlist where
  /-- The number of inputs. -/
  inputs : ℕ
  /-- The signal on the input `D` of each flip-flop. -/
  next : List ℕ
  /-- The cells: the function and the signals on the pins. -/
  cells : List (BoolExpr × List ℕ)
  deriving DecidableEq, Repr

namespace CellNetlist

variable (C : CellNetlist)

/-- The number of flip-flops. -/
abbrev regs : ℕ := C.next.length

/-- The number of stable signals (inputs and flip-flop outputs). -/
abbrev stable : ℕ := C.inputs + C.regs

/-- The value on pin `k`, from the values `acc` of the signals: a missing pin reads `false`. -/
def pinVal (acc : List Bool) (args : List ℕ) (k : ℕ) : Bool :=
  match args[k]? with
  | some a => acc.getD a false
  | none => false

/-- The values of the signals, appending the cells' outputs one by one. -/
def evalCells : List Bool → List (BoolExpr × List ℕ) → List Bool
  | acc, [] => acc
  | acc, c :: cs => evalCells (acc ++ [c.1.eval (pinVal acc c.2)]) cs

/-- The values of all signals in one clock cycle, from the inputs `u` and the state `x`. -/
def signals (u : BitString C.inputs) (x : BitString C.regs) : List Bool :=
  evalCells (List.ofFn u ++ List.ofFn x) C.cells

/-- **The step map**: flip-flop `i` takes the value of its input `D`. -/
def step (u : BitString C.inputs) (x : BitString C.regs) : BitString C.regs :=
  fun i => (C.signals u x).getD (C.next.getD i 0) false

/-- Every cell reads only signals numbered below its own, starting at signal `n`. -/
def cellsOrdered : List (BoolExpr × List ℕ) → ℕ → Bool
  | [], _ => true
  | c :: cs, n => c.2.all (· < n) && cellsOrdered cs (n + 1)

/-- **Well-formedness**: the cells are in topological order (no combinational loop). -/
def WellFormed : Bool := cellsOrdered C.cells C.stable

/-! ### The value of a cell -/

private theorem evalCells_eq_append :
    ∀ (acc : List Bool) (cs : List (BoolExpr × List ℕ)), ∃ t, evalCells acc cs = acc ++ t
  | _, [] => ⟨[], by simp [evalCells]⟩
  | acc, c :: cs => by
    obtain ⟨t, ht⟩ := evalCells_eq_append (acc ++ [c.1.eval (pinVal acc c.2)]) cs
    exact ⟨c.1.eval (pinVal acc c.2) :: t, by rw [evalCells, ht]; simp⟩

private theorem pinVal_append {acc t : List Bool} {args : List ℕ}
    (h : args.all (· < acc.length) = true) :
    pinVal (acc ++ t) args = pinVal acc args := by
  funext k
  unfold pinVal
  rcases hk : args[k]? with _ | a
  · rfl
  · have ha : a < acc.length := by
      have := List.all_eq_true.1 h a (List.mem_of_getElem? hk)
      simpa using this
    simp only
    rw [List.getD_append _ _ _ _ ha]

/-- The cell at position `i` of `cs`, evaluated after `acc`, has its function of its pins. -/
private theorem getD_evalCells :
    ∀ (acc : List Bool) (cs : List (BoolExpr × List ℕ)) (i : ℕ) (hi : i < cs.length),
      cellsOrdered cs acc.length = true →
      (evalCells acc cs).getD (acc.length + i) false =
        cs[i].1.eval (pinVal (evalCells acc cs) cs[i].2)
  | _, [], _, hi, _ => absurd hi (by simp)
  | acc, c :: cs, i, hi, hw => by
    simp only [cellsOrdered, Bool.and_eq_true] at hw
    obtain ⟨hc, hw⟩ := hw
    set acc' := acc ++ [c.1.eval (pinVal acc c.2)]
    have hlen : acc'.length = acc.length + 1 := by simp [acc']
    obtain ⟨t, ht⟩ := evalCells_eq_append acc' cs
    cases i with
    | zero =>
      simp only [evalCells, Nat.add_zero, List.getElem_cons_zero]
      rw [ht, show acc' ++ t = acc ++ ([c.1.eval (pinVal acc c.2)] ++ t) by simp [acc'],
        pinVal_append hc]
      simp
    | succ i =>
      have := getD_evalCells acc' cs i (by simpa using hi) (by rw [hlen]; exact hw)
      simp only [evalCells, List.getElem_cons_succ]
      rw [show acc.length + (i + 1) = acc'.length + i by omega, this]

/-- **A cell's output is its function of its pins**, in a well-formed cell netlist. -/
theorem getD_signals_cell {C : CellNetlist} (hC : C.WellFormed = true) (u : BitString C.inputs)
    (x : BitString C.regs) {i : ℕ} (hi : i < C.cells.length) :
    (C.signals u x).getD (C.stable + i) false =
      C.cells[i].1.eval (pinVal (C.signals u x) C.cells[i].2) := by
  have := getD_evalCells (List.ofFn u ++ List.ofFn x) C.cells i hi
    (by simpa [WellFormed, stable] using hC)
  simpa [signals] using this

/-- A stable signal's value is the input or the state bit. -/
theorem getD_signals_stable {C : CellNetlist} (u : BitString C.inputs) (x : BitString C.regs)
    {k : ℕ} (hk : k < C.stable) :
    (C.signals u x).getD k false = (List.ofFn u ++ List.ofFn x).getD k false := by
  obtain ⟨t, ht⟩ := evalCells_eq_append (List.ofFn u ++ List.ofFn x) C.cells
  rw [signals, ht, List.getD_append _ _ _ _ (by simpa using hk)]

/-! ### Truth tables on cones -/

/-- The table of pin `k` of a cell: a stable signal reads `sw`, a cell reads the tables computed
so far `acc`, a missing pin reads `0`. -/
def operandWord (sw : ℕ → ℕ) (acc : List (ℕ × ℕ)) (args : List ℕ) (k : ℕ) : ℕ :=
  match args[k]? with
  | some a => if a < C.stable then sw a else (acc.lookup a).getD 0
  | none => 0

/-- **The tables of the cells of a cone**, in `L` lanes, from the tables `sw` of the stable
signals: each cell of the list, in order, is added with its table to `acc`. -/
def coneEval (L : ℕ) (sw : ℕ → ℕ) : List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], acc => acc
  | j :: cone, acc =>
    let c := C.cells.getD (j - C.stable) (.const false, [])
    coneEval L sw cone ((j, c.1.evalWord L (C.operandWord sw acc c.2)) :: acc)

/-- **Closure of a cone**: every element is a cell, and every pin of it is a stable signal or a
cell earlier in the list (`seen`, then the cells before it). -/
def coneClosed : List ℕ → List ℕ → Bool
  | _, [] => true
  | seen, j :: cone =>
    (decide (C.stable ≤ j) && decide (j < C.stable + C.cells.length) &&
      (C.cells.getD (j - C.stable) (.const false, [])).2.all fun a =>
        decide (a < C.stable) || seen.contains a) && coneClosed (j :: seen) cone

/-- **The truth table of signal `j`** over the variables `S`, with the valuation `c` of the other
stable signals, from the cone `cone`. -/
def truthTable (S : List ℕ) (c : ℕ → Bool) (cone : List ℕ) (j : ℕ) : ℕ :=
  if j < C.stable then Netlist.stableWord S.length S c j
  else ((C.coneEval (2 ^ S.length) (Netlist.stableWord S.length S c) cone []).lookup j).getD 0

variable {C}

/-- The inputs of lane `ℓ`: bit `ℓ` of each stable signal's word. -/
private def laneInputs (sw : ℕ → ℕ) (ℓ : ℕ) : BitString C.inputs := fun i => (sw i).testBit ℓ

/-- The state of lane `ℓ`: bit `ℓ` of each flip-flop output's word. -/
private def laneState (sw : ℕ → ℕ) (ℓ : ℕ) : BitString C.regs :=
  fun r => (sw (C.inputs + r)).testBit ℓ

private theorem getD_signals_lane_stable (sw : ℕ → ℕ) (ℓ : ℕ) {k : ℕ} (hk : k < C.stable) :
    (C.signals (laneInputs sw ℓ) (laneState sw ℓ)).getD k false = (sw k).testBit ℓ := by
  rw [getD_signals_stable _ _ hk, List.getD_ofFn_append]
  simp only [stable, regs] at hk
  split_ifs with h1 h2
  · rfl
  · simp [laneState, Nat.add_sub_cancel' (not_lt.1 h1)]
  · simp only [regs] at *; omega

/-- The invariant of `coneEval`: each signal of `seen` has a word in `acc`, whose lanes are its
values. -/
private def ConeInv (C : CellNetlist) (L : ℕ) (sw : ℕ → ℕ) (seen : List ℕ)
    (acc : List (ℕ × ℕ)) : Prop :=
  ∀ s ∈ seen, ∃ w, acc.lookup s = some w ∧ ∀ ℓ < L,
    w.testBit ℓ = (C.signals (laneInputs sw ℓ) (laneState sw ℓ)).getD s false

/-- One cell of a closed cone keeps the invariant. -/
private theorem coneInv_cons (hC : C.WellFormed = true) {L : ℕ} {sw : ℕ → ℕ} {seen : List ℕ}
    {acc : List (ℕ × ℕ)} (h : ConeInv C L sw seen acc) {j : ℕ} (hj : C.stable ≤ j)
    (hjn : j < C.stable + C.cells.length)
    (hops : ((C.cells.getD (j - C.stable) (.const false, [])).2.all fun a =>
      decide (a < C.stable) || seen.contains a) = true) :
    ConeInv C L sw (j :: seen) ((j, (C.cells.getD (j - C.stable) (.const false, [])).1.evalWord L
      (C.operandWord sw acc (C.cells.getD (j - C.stable) (.const false, [])).2)) :: acc) := by
  have hi : j - C.stable < C.cells.length := by omega
  have hg : C.cells.getD (j - C.stable) (.const false, []) = C.cells[j - C.stable] :=
    List.getD_eq_getElem _ _ hi
  intro s hs
  by_cases hsj : s = j
  · subst hsj
    refine ⟨_, by simp only [List.lookup, BEq.rfl]; rfl, fun ℓ hℓ => ?_⟩
    have hval := getD_signals_cell hC (laneInputs sw ℓ) (laneState sw ℓ) hi
    rw [Nat.add_sub_cancel' hj] at hval
    rw [BoolExpr.testBit_evalWord hℓ, hval, hg]
    congr 1
    funext k
    simp only [operandWord, pinVal, hg] at hops ⊢
    rcases ha : C.cells[s - C.stable].2[k]? with _ | a
    · simp
    · have hmem := List.all_eq_true.1 hops a (List.mem_of_getElem? ha)
      simp only
      split_ifs with hab
      · exact (getD_signals_lane_stable sw ℓ hab).symm
      · simp only [hab, decide_false, Bool.false_or, List.contains_iff_mem] at hmem
        obtain ⟨w, hw, hwb⟩ := h a hmem
        rw [hw, Option.getD_some, hwb ℓ hℓ]
  · obtain ⟨w, hw, hwb⟩ := h s ((List.mem_cons.1 hs).resolve_left hsj)
    have hb : (s == j) = false := by simpa using hsj
    exact ⟨w, by simp only [List.lookup, hb, hw], hwb⟩

private theorem testBit_coneEval (hC : C.WellFormed = true) {L : ℕ} (sw : ℕ → ℕ) :
    ∀ (cone seen : List ℕ) (acc : List (ℕ × ℕ)), C.coneClosed seen cone = true →
      ConeInv C L sw seen acc → ConeInv C L sw (seen ++ cone) (C.coneEval L sw cone acc)
  | [], _, _, _, h => by simpa [coneEval] using h
  | j :: cone, seen, acc, hc, h => by
    simp only [coneClosed, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hj, hjn⟩, hops⟩, hrest⟩ := hc
    have := testBit_coneEval hC sw cone (j :: seen) _ hrest (coneInv_cons hC h hj hjn hops)
    intro s hs
    exact this s (by simp only [List.mem_append, List.mem_cons] at hs ⊢; tauto)

/-- **The truth table of a cell signal**: for a well-formed cell netlist and a closed cone, bit
`a` of the table of a stable signal or of a cell of the cone is the signal's value in the cycle
whose stable signals are `stableAssign S c a`. -/
theorem testBit_truthTable (hC : C.WellFormed = true) (S : List ℕ) (c : ℕ → Bool)
    {cone : List ℕ} (hc : C.coneClosed [] cone = true) {j : ℕ}
    (hj : j < C.stable ∨ j ∈ cone) {a : ℕ} (ha : a < 2 ^ S.length) :
    (C.truthTable S c cone j).testBit a =
      (C.signals (fun i : Fin C.inputs => Netlist.stableAssign S c a i)
        (fun r : Fin C.regs => Netlist.stableAssign S c a (C.inputs + r))).getD j false := by
  have hU : laneInputs (C := C) (Netlist.stableWord S.length S c) a =
      fun i : Fin C.inputs => Netlist.stableAssign S c a i := by
    funext i; exact Netlist.testBit_stableWord S c _ ha
  have hX : laneState (C := C) (Netlist.stableWord S.length S c) a =
      fun r : Fin C.regs => Netlist.stableAssign S c a (C.inputs + r) := by
    funext r; exact Netlist.testBit_stableWord S c _ ha
  rw [← hU, ← hX]
  unfold truthTable
  split_ifs with hs
  · exact (getD_signals_lane_stable _ a hs).symm
  · obtain ⟨w, hw, hwb⟩ := testBit_coneEval hC (L := 2 ^ S.length)
      (Netlist.stableWord S.length S c) cone [] [] hc (by simp [ConeInv]) j
      (by simpa [hs] using hj)
    rw [hw, Option.getD_some, hwb a ha]

/-- **Equal truth tables give equal signals**: if a signal `j` of a cell netlist and a signal `k`
of a gate netlist have the same table over variables `S` and `S'` of the same length, then in
every cycle in which the stable signals of `S` and `S'` agree position by position (and the
others follow `c` and `c'`), the two signals have the same value. -/
theorem getD_signals_eq_of_truthTable_eq (hC : C.WellFormed = true) {N : Netlist}
    (hN : N.WellFormed = true) {S S' : List ℕ} (hS : S.length = S'.length) (c c' : ℕ → Bool)
    {cone cone' : List ℕ} (hc : C.coneClosed [] cone = true) (hc' : N.coneClosed [] cone' = true)
    {j k : ℕ} (hj : j < C.stable ∨ j ∈ cone) (hk : k < N.inputs + N.regs ∨ k ∈ cone')
    (h : C.truthTable S c cone j = N.truthTable S' c' cone' k) {a : ℕ} (ha : a < 2 ^ S.length) :
    (C.signals (fun i : Fin C.inputs => Netlist.stableAssign S c a i)
        (fun r : Fin C.regs => Netlist.stableAssign S c a (C.inputs + r))).getD j false =
      (N.signals (fun i : Fin N.inputs => Netlist.stableAssign S' c' a i)
        (fun r : Fin N.regs => Netlist.stableAssign S' c' a (N.inputs + r))).getD k false := by
  rw [← testBit_truthTable hC S c hc hj ha, h,
    Netlist.testBit_truthTable hN S' c' hc' hk (hS ▸ ha)]

/-! ### Example: a multiplexer cell against three gates -/

/-- `mux2`: output `A0` if `S = 0`, else `A1`; pins `A0 A1 S` are variables `0 1 2`. -/
private def mux2 : BoolExpr := .xor (.var 0) (.and (.var 2) (.xor (.var 0) (.var 1)))

/-- One multiplexer cell on the inputs `0 1 2` (signal `3`). -/
private def muxCells : CellNetlist := ⟨3, [], [(mux2, [0, 1, 2])]⟩

/-- The same multiplexer from gates: `(A0 ∧ ¬S) ∨ (A1 ∧ S)` (signal `6`). -/
private def muxGates : Netlist :=
  ⟨3, [], [(.not, [2]), (.and, [0, 3]), (.and, [1, 2]), (.or, [4, 5])]⟩

private example : muxCells.WellFormed = true ∧ muxCells.coneClosed [] [3] = true ∧
    muxGates.coneClosed [] [3, 4, 5, 6] = true ∧
    muxCells.truthTable [0, 1, 2] (fun _ => false) [3] 3 =
      muxGates.truthTable [0, 1, 2] (fun _ => false) [3, 4, 5, 6] 6 := by
  decide +kernel

/-- With the select pin swapped (`A1` if `S = 0`), the tables differ. -/
private example :
    (CellNetlist.mk 3 [] [(mux2, [1, 0, 2])]).truthTable [0, 1, 2] (fun _ => false) [3] 3 ≠
      muxGates.truthTable [0, 1, 2] (fun _ => false) [3, 4, 5, 6] 6 := by
  decide +kernel

end CellNetlist

end Cslib.Digital
