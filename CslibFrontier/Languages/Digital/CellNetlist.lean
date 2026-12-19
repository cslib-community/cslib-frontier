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
* `Cslib.Digital.CellNetlist.getD_signals_eq_of_coneCheck`,
  `Cslib.Digital.CellNetlist.getD_signals_eq_of_coneCheckAt`: a checked certificate
  (`Cslib.Digital.CellNetlist.ConeCert`, `Cslib.Digital.CellNetlist.coneCheck`, case by case
  `Cslib.Digital.CellNetlist.coneCheckAt`) gives equal signals for all values of the stable
  signals. The certificate splits a wide cone over a few
  variables fixed case by case, so that each table stays small; tables do not depend on the
  valuation of the signals the cone does not read (`Cslib.Digital.CellNetlist.truthTable_congr`,
  `Cslib.Digital.Netlist.truthTable_congr`).
-/

@[expose] public section

namespace Cslib.Digital

namespace Netlist

/-- Changing the valuation of a signal that is a variable, or not changing it, keeps its
table. -/
theorem stableWord_congr {n : ℕ} {S : List ℕ} {c c' : ℕ → Bool} {k : ℕ}
    (h : k ∈ S ∨ c k = c' k) : stableWord n S c k = stableWord n S c' k := by
  unfold stableWord
  rcases hk : S.idxOf? k with _ | p
  · rcases h with h | h
    · exact absurd (List.idxOf?_eq_none_iff.1 hk) (not_not.2 h)
    · simp only [h]
  · rfl

/-- The number whose bit `p` is `v` at the `p`-th element of the list. -/
def encodeBits (v : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | x :: L => (if v x then 1 else 0) + 2 * encodeBits v L

theorem encodeBits_lt (v : ℕ → Bool) : ∀ L : List ℕ, encodeBits v L < 2 ^ L.length
  | [] => by simp [encodeBits]
  | x :: L => by
    have := encodeBits_lt v L
    simp only [encodeBits, List.length_cons, Nat.pow_succ]
    split <;> omega

theorem testBit_encodeBits (v : ℕ → Bool) :
    ∀ (L : List ℕ) (p : ℕ) (hp : p < L.length), (encodeBits v L).testBit p = v L[p]
  | [], _, hp => absurd hp (by simp)
  | x :: L, 0, _ => by
    simp only [encodeBits, Nat.testBit_zero, List.getElem_cons_zero]
    cases v x <;> simp
  | x :: L, p + 1, hp => by
    simp only [encodeBits, Nat.testBit_succ, List.getElem_cons_succ]
    rw [show ((if v x = true then 1 else 0) + 2 * encodeBits v L) / 2 = encodeBits v L by
      split <;> omega]
    exact testBit_encodeBits v L p (by simpa using hp)

/-- The assignment `encodeBits v S` of the variables `S` gives them the values of `v`. -/
theorem stableAssign_encodeBits (S : List ℕ) (c v : ℕ → Bool) (k : ℕ) :
    stableAssign S c (encodeBits v S) k = if k ∈ S then v k else c k := by
  unfold stableAssign
  rcases hk : S.idxOf? k with _ | p
  · simp [List.idxOf?_eq_none_iff.1 hk]
  · obtain ⟨hp, hx, -⟩ := List.idxOf?_eq_some_iff.1 hk
    simp only [testBit_encodeBits v S p hp, hx]
    split_ifs with h
    · rfl
    · exact absurd (hx ▸ List.getElem_mem hp) h

/-- An assignment of the variables `T` does not depend on the valuation on `T`. -/
theorem stableAssign_congr {T : List ℕ} {c c' : ℕ → Bool} {a k : ℕ} (hk : k ∈ T) :
    stableAssign T c a k = stableAssign T c' a k := by
  unfold stableAssign
  rcases h : T.idxOf? k with _ | p
  · exact absurd hk (List.idxOf?_eq_none_iff.1 h)
  · rfl

variable (N : Netlist) in
/-- The signal `j` and the gates of `cone` read only stable signals of `L` (and gates). -/
def readsIn (L cone : List ℕ) (j : ℕ) : Bool :=
  (decide (N.inputs + N.regs ≤ j) || L.contains j) &&
    cone.all fun g => (N.gates.getD (g - (N.inputs + N.regs)) (.not, [])).2.all fun a =>
      decide (N.inputs + N.regs ≤ a) || L.contains a

private theorem coneEval_congr {N : Netlist} {L : ℕ} {sw sw' : ℕ → ℕ} :
    ∀ (cone : List ℕ) (acc : List (ℕ × ℕ)),
      (∀ g ∈ cone, ∀ a ∈ (N.gates.getD (g - (N.inputs + N.regs)) (.not, [])).2,
        a < N.inputs + N.regs → sw a = sw' a) →
      N.coneEval L sw cone acc = N.coneEval L sw' cone acc
  | [], _, _ => rfl
  | g :: cone, acc, h => by
    have hop : N.operandWord sw acc (N.gates.getD (g - (N.inputs + N.regs)) (.not, [])).2 =
        N.operandWord sw' acc (N.gates.getD (g - (N.inputs + N.regs)) (.not, [])).2 := by
      funext k
      unfold operandWord
      rcases hk : (N.gates.getD (g - (N.inputs + N.regs)) (.not, [])).2[k]? with _ | a
      · rfl
      · simp only
        split_ifs with ha
        · exact h g (by simp) a (List.mem_of_getElem? hk) ha
        · rfl
    simp only [coneEval]
    rw [hop]
    exact coneEval_congr cone _ fun g' hg' => h g' (by simp [hg'])

/-- The gate version of `Cslib.Digital.CellNetlist.truthTable_congr`. -/
theorem truthTable_congr {N : Netlist} {S T : List ℕ} {c c' : ℕ → Bool} {cone : List ℕ} {j : ℕ}
    (hr : N.readsIn (S ++ T) cone j = true) (hc : ∀ k ∈ T, c k = c' k) :
    N.truthTable S c cone j = N.truthTable S c' cone j := by
  simp only [readsIn, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem, List.all_eq_true] at hr
  obtain ⟨hj, hcone⟩ := hr
  have hw : ∀ k, (N.inputs + N.regs ≤ k ∨ k ∈ S ++ T) → k < N.inputs + N.regs →
      stableWord S.length S c k = stableWord S.length S c' k := by
    intro k hk hlt
    rcases hk with hk | hk
    · omega
    · rcases List.mem_append.1 hk with hS | hT
      · exact stableWord_congr (.inl hS)
      · exact stableWord_congr (.inr (hc k hT))
  unfold truthTable
  split_ifs with hs
  · exact hw j hj hs
  · rw [coneEval_congr cone [] fun g hg a ha hlt => hw a (hcone g hg a ha) hlt]

end Netlist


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

/-! ### Cones that read few stable signals -/

variable (C) in
/-- The signal `j` and the cells of `cone` read only stable signals of `L` (and cells). -/
def readsIn (L cone : List ℕ) (j : ℕ) : Bool :=
  (decide (C.stable ≤ j) || L.contains j) &&
    cone.all fun g => (C.cells.getD (g - C.stable) (.const false, [])).2.all fun a =>
      decide (C.stable ≤ a) || L.contains a

private theorem coneEval_congr {L : ℕ} {sw sw' : ℕ → ℕ} :
    ∀ (cone : List ℕ) (acc : List (ℕ × ℕ)),
      (∀ g ∈ cone, ∀ a ∈ (C.cells.getD (g - C.stable) (.const false, [])).2, a < C.stable →
        sw a = sw' a) →
      C.coneEval L sw cone acc = C.coneEval L sw' cone acc
  | [], _, _ => rfl
  | g :: cone, acc, h => by
    have hop : C.operandWord sw acc (C.cells.getD (g - C.stable) (.const false, [])).2 =
        C.operandWord sw' acc (C.cells.getD (g - C.stable) (.const false, [])).2 := by
      funext k
      unfold operandWord
      rcases hk : (C.cells.getD (g - C.stable) (.const false, [])).2[k]? with _ | a
      · rfl
      · simp only
        split_ifs with ha
        · exact h g (by simp) a (List.mem_of_getElem? hk) ha
        · rfl
    simp only [coneEval]
    rw [hop]
    exact coneEval_congr cone _ fun g' hg' => h g' (by simp [hg'])

/-- **The table depends on the valuation only off the variables**: if the cone reads only
stable signals of `S ++ T`, and `c` and `c'` agree on `T`, the tables are equal. -/
theorem truthTable_congr {S T : List ℕ} {c c' : ℕ → Bool} {cone : List ℕ} {j : ℕ}
    (hr : C.readsIn (S ++ T) cone j = true) (hc : ∀ k ∈ T, c k = c' k) :
    C.truthTable S c cone j = C.truthTable S c' cone j := by
  simp only [readsIn, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem, List.all_eq_true] at hr
  obtain ⟨hj, hcone⟩ := hr
  have hw : ∀ k, (C.stable ≤ k ∨ k ∈ S ++ T) → k < C.stable →
      Netlist.stableWord S.length S c k = Netlist.stableWord S.length S c' k := by
    intro k hk hlt
    rcases hk with hk | hk
    · omega
    · rcases List.mem_append.1 hk with hS | hT
      · exact Netlist.stableWord_congr (.inl hS)
      · exact Netlist.stableWord_congr (.inr (hc k hT))
  unfold truthTable
  split_ifs with hs
  · exact hw j hj hs
  · rw [coneEval_congr cone [] fun g hg a ha hlt => hw a (hcone g hg a ha) hlt]

end CellNetlist

namespace CellNetlist

variable {C : CellNetlist}

/-! ### Certificates of equivalence, split over a few variables -/

/-- A certificate that the cell signal `cell` (on the cone `cellCone`) and the gate signal `gate`
(on `gateCone`) are equal: their tables over the variables `vars` are equal for every assignment
of the variables `split`, and both cones read only stable signals of `vars ++ split`. Splitting
keeps each table at `2 ^ vars.length` bits. -/
structure ConeCert where
  /-- The variables of the tables. -/
  vars : List ℕ
  /-- The variables fixed case by case. -/
  split : List ℕ
  /-- The cone of the cell signal. -/
  cellCone : List ℕ
  /-- The cone of the gate signal. -/
  gateCone : List ℕ
  /-- The cell signal. -/
  cell : ℕ
  /-- The gate signal. -/
  gate : ℕ
  deriving DecidableEq, Repr

variable (C) in
/-- **The check of one case of a certificate**: closed cones containing the two signals, reads
within `vars ++ split`, and equal tables when the variables `split` take the values of the bits
of `hi`. -/
def coneCheckAt (N : Netlist) (z : ConeCert) (hi : ℕ) : Bool :=
  C.coneClosed [] z.cellCone && N.coneClosed [] z.gateCone &&
    (decide (z.cell < C.stable) || z.cellCone.contains z.cell) &&
    (decide (z.gate < N.inputs + N.regs) || z.gateCone.contains z.gate) &&
    C.readsIn (z.vars ++ z.split) z.cellCone z.cell &&
    N.readsIn (z.vars ++ z.split) z.gateCone z.gate &&
    C.truthTable z.vars (Netlist.stableAssign z.split (fun _ => false) hi) z.cellCone z.cell ==
      N.truthTable z.vars (Netlist.stableAssign z.split (fun _ => false) hi) z.gateCone z.gate

variable (C) in
/-- **The check of a certificate**: every one of its `2 ^ split.length` cases. -/
def coneCheck (N : Netlist) (z : ConeCert) : Bool :=
  (List.range (2 ^ z.split.length)).all (C.coneCheckAt N z)

theorem coneCheck_iff {N : Netlist} {z : ConeCert} :
    C.coneCheck N z = true ↔ ∀ hi < 2 ^ z.split.length, C.coneCheckAt N z hi = true := by
  simp [coneCheck, List.all_eq_true, List.mem_range]

/-- **Checked cases give equal signals in every cycle**: if every case of a certificate checks,
then for all values `v` of the stable signals (input `i` is `v i`, flip-flop `r` is
`v (inputs + r)` in each netlist), the cell signal and the gate signal are equal. The cases can
be checked one by one, in separate declarations. -/
theorem getD_signals_eq_of_coneCheckAt (hC : C.WellFormed = true) {N : Netlist}
    (hN : N.WellFormed = true) {z : ConeCert}
    (h : ∀ hi < 2 ^ z.split.length, C.coneCheckAt N z hi = true) (v : ℕ → Bool) :
    (C.signals (fun i : Fin C.inputs => v i) (fun r : Fin C.regs => v (C.inputs + r))).getD
        z.cell false =
      (N.signals (fun i : Fin N.inputs => v i) (fun r : Fin N.regs => v (N.inputs + r))).getD
        z.gate false := by
  set hi := Netlist.encodeBits v z.split
  have hhi : hi < 2 ^ z.split.length := Netlist.encodeBits_lt v _
  have h' := h hi hhi
  simp only [coneCheckAt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem, beq_iff_eq] at h'
  obtain ⟨⟨⟨⟨⟨⟨hcC, hcN⟩, hjC⟩, hjN⟩, hrC⟩, hrN⟩, htab⟩ := h'
  set lo := Netlist.encodeBits v z.vars
  set c := Netlist.stableAssign z.split v hi
  set c0 := Netlist.stableAssign z.split (fun _ => false) hi
  have key : Netlist.stableAssign z.vars c lo = v := by
    funext k
    rw [Netlist.stableAssign_encodeBits]
    split_ifs
    · rfl
    · change Netlist.stableAssign z.split v (Netlist.encodeBits v z.split) k = v k
      rw [Netlist.stableAssign_encodeBits]
      split_ifs <;> rfl
  have hlo : lo < 2 ^ z.vars.length := Netlist.encodeBits_lt v _
  have hcc : ∀ k ∈ z.split, c k = c0 k := fun k hk => Netlist.stableAssign_congr hk
  have eC := testBit_truthTable hC z.vars c hcC hjC hlo
  have eN := Netlist.testBit_truthTable hN z.vars c hcN hjN hlo
  rw [key] at eC eN
  rw [← eC, ← eN, truthTable_congr hrC hcc, Netlist.truthTable_congr hrN hcc, htab]

/-- **A checked certificate gives equal signals in every cycle** (all cases at once). -/
theorem getD_signals_eq_of_coneCheck (hC : C.WellFormed = true) {N : Netlist}
    (hN : N.WellFormed = true) {z : ConeCert} (h : C.coneCheck N z = true) (v : ℕ → Bool) :
    (C.signals (fun i : Fin C.inputs => v i) (fun r : Fin C.regs => v (C.inputs + r))).getD
        z.cell false =
      (N.signals (fun i : Fin N.inputs => v i) (fun r : Fin N.regs => v (N.inputs + r))).getD
        z.gate false :=
  getD_signals_eq_of_coneCheckAt hC hN (coneCheck_iff.1 h) v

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

/-- Splitting: the multiplexer's tables over `A0 A1` are equal in both cases of `S`. -/
private example : muxCells.coneCheck muxGates ⟨[0, 1], [2], [3], [3, 4, 5, 6], 3, 6⟩ = true := by
  decide +kernel

end CellNetlist

end Cslib.Digital
