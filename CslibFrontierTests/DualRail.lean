/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Control.Except
meta import CslibFrontier.Languages.Digital.DualRail
import CslibFrontier.Languages.Digital.DualRailLeakage
import CslibFrontier.Languages.Digital.NetlistText
meta import CslibFrontier.Languages.Digital.NetlistText

/-! # Tests for dual-rail precharge logic

* **A WDDL half adder** (`halfAdderText`), read from netlist text: the sum `a ⊕ b` and the carry
  `a ∧ b` of two dual-rail inputs, from `AND`/`OR` compound gates only (the `XOR` is
  `(a && !b) || (!a && b)`, with the inversions as swapped rails). It is a WDDL netlist with `6`
  pairs (`halfAdder_isWDDL`), its true rails compute the half adder (`halfAdder_function`), and
  on every input exactly `6` wires rise per cycle (`halfAdder_rises`). With load capacitances in
  `[9/10, 11/10]` and `V = 1`, the evaluation energy changes by at most `6 * (1/5)` between any
  two inputs (`halfAdder_energy`).
* **A differential register** (`accText`): `r ← a ∧ r`, with dual-rail flip-flops. It is a WDDL
  netlist, every state of a run with valid inputs is valid, and `3` wires rise in every cycle of
  every such run.
* **A single-rail `XOR`** (`xorText`), the negative example: precharged to `0`, the input `0 0`
  makes no wire rise and the input `1 0` makes two rise, so its transition count depends on the
  data. It is not positive, so it is not WDDL with any pairs.
* **Pin order** (`compoundPins`): a compound gate `AND(a, b)`, `OR(a', b')` is WDDL with the
  operands of the `OR` gate in either order, `(a', b')` or `(b', a')`.
* **Linear-time WDDL checker**: executable `#guard` checks exercise `DualRailNetlist.isWDDL` across
  valid and invalid edge cases (empty, duplicate/missing/out-of-range rails, bad flip-flop, LUT4
  and compound pairs) as well as a 502-gate (`508`-signal) WDDL chain and near-valid negative
  mutations.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DualRail

open Cslib Cslib.Digital Cslib.Digital.Text

/-- The rail pairs of a parsed netlist, given by the names of their nets. -/
def pairsOf (P : ParsedNetlist) (names : List (String × String)) : List RailPair :=
  names.map fun n => ⟨P.netNames.idxOf n.1.toList, P.netNames.idxOf n.2.toList⟩

/-- Two Boolean values as dual-rail inputs `(t, f)`. -/
def encode (a b : Bool) : BitString 4 := ![a, !a, b, !b]

/-! ### A WDDL half adder -/

/-- A WDDL half adder: `s = a ⊕ b` and `c = a ∧ b`, each signal `v` on rails `v_t`, `v_f`. -/
def halfAdderText : String := ".title WDDL half adder
.input a_t
.input a_f
.input b_t
.input b_f
* p = a and not b
P_T and p_t a_t b_f
P_F or p_f a_f b_t
* q = not a and b
Q_T and q_t a_f b_t
Q_F or q_f a_t b_f
* s = p or q
S_T or s_t p_t q_t
S_F and s_f p_f q_f
* c = a and b
C_T and c_t a_t b_t
C_F or c_f a_f b_f
.end
"

/-- The netlist that `halfAdderText` describes: signals `0` to `3` are the input rails and `4` to
`11` the gate outputs `p_t, p_f, q_t, q_f, s_t, s_f, c_t, c_f`. -/
abbrev halfAdderParsed : ParsedNetlist where
  netlist := { inputs := 4, next := [],
               gates := [(.and, [0, 3]), (.or, [1, 2]), (.and, [1, 2]), (.or, [0, 3]),
                 (.or, [4, 6]), (.and, [5, 7]), (.and, [0, 2]), (.or, [1, 3])] }
  inputNames := ["a_t".toList, "a_f".toList, "b_t".toList, "b_f".toList]
  regInsts := []
  regNames := []
  gateInsts := ["P_T".toList, "P_F".toList, "Q_T".toList, "Q_F".toList, "S_T".toList,
    "S_F".toList, "C_T".toList, "C_F".toList]
  gateNames := ["p_t".toList, "p_f".toList, "q_t".toList, "q_f".toList, "s_t".toList,
    "s_f".toList, "c_t".toList, "c_f".toList]

/-- **The reading of the text.** -/
theorem halfAdderText_parse : parse halfAdderText = .ok halfAdderParsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- The half adder with its rail pairs, named in the text. -/
abbrev halfAdder : DualRailNetlist where
  netlist := halfAdderParsed.netlist
  pairs := pairsOf halfAdderParsed
    [("a_t", "a_f"), ("b_t", "b_f"), ("p_t", "p_f"), ("q_t", "q_f"), ("s_t", "s_f"),
      ("c_t", "c_f")]

/-- **The half adder is a WDDL netlist.** -/
theorem halfAdder_isWDDL : halfAdder.isWDDL = true := by decide +kernel

/-- The true rails compute the half adder: `s_t = a ⊕ b` and `c_t = a ∧ b`. -/
theorem halfAdder_function (a b : Bool) :
    (halfAdder.netlist.signals (encode a b) ![]).getD 8 false = (a ^^ b) ∧
      (halfAdder.netlist.signals (encode a b) ![]).getD 10 false = (a && b) := by
  cases a <;> cases b <;> decide +kernel

/-- Encoded inputs are valid dual-rail inputs. -/
theorem halfAdder_inputsValid (a b : Bool) : halfAdder.InputsValid (encode a b) := by
  unfold DualRailNetlist.InputsValid
  cases a <;> cases b <;> decide +kernel

/-- The half adder has no flip-flops, so its state is valid. -/
theorem halfAdder_stateValid : halfAdder.StateValid ![] := by
  unfold DualRailNetlist.StateValid
  decide +kernel

/-- **Exactly `6` wires rise per cycle**, one per pair, on every input. -/
theorem halfAdder_rises (a b : Bool) :
    (risingWires halfAdder.netlist.signalCount halfAdder.netlist.precharge
      (halfAdder.netlist.signals (encode a b) ![])).card = 6 :=
  DualRailNetlist.card_risingWires halfAdder_isWDDL (halfAdder_inputsValid a b)
    halfAdder_stateValid

/-- **The data-dependent energy**: with load capacitances in `[9/10, 11/10]` and `V = 1`, the
evaluation energy changes by at most `6 * (1/5)` between any two inputs. -/
theorem halfAdder_energy (C : ℕ → ℚ) (hC : ∀ w, 9 / 10 ≤ C w ∧ C w ≤ 11 / 10) (a b a' b' : Bool) :
    |switchingEnergy C 1 halfAdder.netlist.signalCount halfAdder.netlist.precharge
        (halfAdder.netlist.signals (encode a b) ![]) -
      switchingEnergy C 1 halfAdder.netlist.signalCount halfAdder.netlist.precharge
        (halfAdder.netlist.signals (encode a' b') ![])| ≤ 6 * (1 / 5) := by
  have h := DualRailNetlist.abs_sub_switchingEnergy_le halfAdder_isWDDL
    (halfAdder_inputsValid a b) halfAdder_stateValid (halfAdder_inputsValid a' b')
    halfAdder_stateValid (fun w _ => hC w) 1
  refine h.trans_eq ?_
  rw [show halfAdder.pairs.length = 6 from rfl]
  norm_num

/-- `switchingEnergy` requires only a `Semiring`, so it can be evaluated over `ℕ` (here with unit
capacitances and `V = 2`). -/
theorem halfAdder_energy_nat (a b : Bool) :
    switchingEnergy (fun _ => (1 : ℕ)) 2 halfAdder.netlist.signalCount
        halfAdder.netlist.precharge (halfAdder.netlist.signals (encode a b) ![]) = 24 := by
  rw [switchingEnergy, DualRailNetlist.sum_risingWires halfAdder_isWDDL
    (halfAdder_inputsValid a b) halfAdder_stateValid]
  simp only [ite_self, List.map_const', List.sum_const_nat]
  rw [show halfAdder.pairs.length = 6 from rfl]
  norm_num

/-! ### A differential register -/

/-- A differential register `r ← a ∧ r`: the rails `r_t`, `r_f` are flip-flops whose inputs are
the rails `n_t`, `n_f` of the compound gate `n = a ∧ r`. -/
def accText : String := ".title differential register r <- a and r
.input a_t
.input a_f
R_T dff r_t n_t
R_F dff r_f n_f
N_T and n_t a_t r_t
N_F or n_f a_f r_f
.end
"

/-- The netlist that `accText` describes: signals `0, 1` are `a_t, a_f`, `2, 3` are
`r_t, r_f` and `4, 5` are `n_t, n_f`. -/
abbrev accParsed : ParsedNetlist where
  netlist := { inputs := 2, next := [4, 5], gates := [(.and, [0, 2]), (.or, [1, 3])] }
  inputNames := ["a_t".toList, "a_f".toList]
  regInsts := ["R_T".toList, "R_F".toList]
  regNames := ["r_t".toList, "r_f".toList]
  gateInsts := ["N_T".toList, "N_F".toList]
  gateNames := ["n_t".toList, "n_f".toList]

/-- **The reading of the text.** -/
theorem accText_parse : parse accText = .ok accParsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- The register with its rail pairs. -/
abbrev acc : DualRailNetlist where
  netlist := accParsed.netlist
  pairs := pairsOf accParsed [("a_t", "a_f"), ("r_t", "r_f"), ("n_t", "n_f")]

/-- **The register is a WDDL netlist.** -/
theorem acc_isWDDL : acc.isWDDL = true := by decide +kernel

/-- A dual-rail value on two wires. -/
def rail (a : Bool) : BitString 2 := ![a, !a]

/-- Dual-rail inputs are valid. -/
theorem acc_inputsValid (a : Bool) : acc.InputsValid (rail a) := by
  unfold DualRailNetlist.InputsValid
  cases a <;> decide +kernel

/-- A dual-rail state is valid. -/
theorem acc_stateValid (r : Bool) : acc.StateValid (rail r) := by
  unfold DualRailNetlist.StateValid
  cases r <;> decide +kernel

/-- The state after the cycles with inputs `as`, from the state `x`. -/
def run (as : List Bool) (x : BitString 2) : BitString 2 :=
  as.foldl (fun x a => acc.netlist.step (rail a) x) x

/-- **The registers switch between valid states**: every state of a run with valid inputs, from
a valid state, is valid, by `Cslib.Digital.DualRailNetlist.stateValid_step`. -/
theorem acc_stateValid_run (as : List Bool) :
    ∀ x, acc.StateValid x → acc.StateValid (run as x) := by
  induction as with
  | nil => exact fun _ hx => hx
  | cons a as ih =>
    exact fun x hx => ih _ (DualRailNetlist.stateValid_step acc_isWDDL (acc_inputsValid a) hx)

/-- **Every cycle of every run** with valid inputs, from a valid state, raises exactly `3`
wires. -/
theorem acc_rises (as : List Bool) (r a : Bool) :
    (risingWires acc.netlist.signalCount acc.netlist.precharge
      (acc.netlist.signals (rail a) (run as (rail r)))).card = 3 :=
  DualRailNetlist.card_risingWires acc_isWDDL (acc_inputsValid a)
    (acc_stateValid_run as _ (acc_stateValid r))

/-- The run from state `r = 1` with inputs `1, 1, 0` ends in state `r = 0`. -/
theorem acc_run : run [true, true, false] (rail true) = rail false := by
  decide +kernel

/-! ### A single-rail XOR: data-dependent switching -/

/-- A single-rail `XOR` gate. -/
def xorText : String := ".title single-rail XOR
.input a
.input b
U1 xor y a b
.end
"

/-- The netlist that `xorText` describes. -/
abbrev xorParsed : ParsedNetlist where
  netlist := { inputs := 2, next := [], gates := [(.xor, [0, 1])] }
  inputNames := ["a".toList, "b".toList]
  regInsts := []
  regNames := []
  gateInsts := ["U1".toList]
  gateNames := ["y".toList]

/-- **The reading of the text.** -/
theorem xorText_parse : parse xorText = .ok xorParsed :=
  Except.toOption_eq_some_iff.mp (by decide +kernel)

/-- **The transition count depends on the data**: precharged to `0`, the input `0 0` raises no
wire and the input `1 0` raises two (`a` and `y`). -/
theorem xor_rises :
    (risingWires xorParsed.netlist.signalCount xorParsed.netlist.precharge
        (xorParsed.netlist.signals ![false, false] ![])).card = 0 ∧
      (risingWires xorParsed.netlist.signalCount xorParsed.netlist.precharge
        (xorParsed.netlist.signals ![true, false] ![])).card = 2 := by
  decide +kernel

/-- The single-rail `XOR` is not positive, so it is WDDL with no choice of pairs. -/
theorem xor_not_isWDDL (pairs : List RailPair) :
    (⟨xorParsed.netlist, pairs⟩ : DualRailNetlist).isWDDL = false := by
  simp [DualRailNetlist.isWDDL, show xorParsed.netlist.isPositive = false by decide +kernel]

/-! ### Pin order -/

/-- A compound gate on the input pairs `(0, 1)` and `(2, 3)`: `AND(0, 2)` on the true rail and
`OR(1, 3)`, or `OR(3, 1)` with the operands swapped, on the false rail. -/
def compoundPins (swap : Bool) : DualRailNetlist where
  netlist :=
    { inputs := 4, next := [], gates := [(.and, [0, 2]), (.or, if swap then [3, 1] else [1, 3])] }
  pairs := [⟨0, 1⟩, ⟨2, 3⟩, ⟨4, 5⟩]

/-- **The checker does not depend on the order of interchangeable pins.** -/
theorem compoundPins_isWDDL (swap : Bool) : (compoundPins swap).isWDDL = true := by
  cases swap <;> decide +kernel

/-! ### Executable edge-case and scaling checks for `DualRailNetlist.isWDDL` -/

/-- A valid WDDL chain with `4` inputs, `2` differential registers, and `2 * n` compound gates
(followed by one LUT4 XOR pair), yielding `6 + 2 * (n + 1)` signals and `3 + (n + 1)` rail pairs.
-/
private def bigWddlChain (n : ℕ) : DualRailNetlist :=
  let compoundGates : List (Op × List ℕ) :=
    (List.range n).flatMap fun k =>
      let aT := if k == 0 then 0 else 4 + 2 * k
      let aF := aT + 1
      let bT := 2
      let bF := 3
      if k % 2 == 0 then
        [(.and, [aT, bT]), (.or, [bF, aF])]
      else
        [(.or, [aT, bF]), (.and, [aF, bT])]
  let prevT := if n == 0 then 0 else 4 + 2 * n
  let prevF := prevT + 1
  let lutGates : List (Op × List ℕ) :=
    [(.lut4 0xEAC0#16, [3, 2, prevF, prevT]), (.lut4 0xFCA8#16, [3, 2, prevF, prevT])]
  let lastT := 6 + 2 * n
  let lastF := lastT + 1
  { netlist := { inputs := 4, next := [lastT, lastF], gates := compoundGates ++ lutGates }
    pairs := (List.range (4 + n)).map fun k => ⟨2 * k, 2 * k + 1⟩ }

-- Edge-case checks for `DualRailNetlist.isWDDL` (empty, duplicate/self/missing/out-of-range rails,
-- bad flip-flops, compound gates, LUT4 pairs, non-positive and non-well-formed netlists).
set_option linter.hashCommand false in
#guard
  let emptyDR : DualRailNetlist := ⟨⟨0, [], []⟩, []⟩
  let missingPairs : DualRailNetlist := ⟨⟨2, [], []⟩, []⟩
  let selfPair : DualRailNetlist := ⟨⟨2, [], []⟩, [⟨0, 0⟩]⟩
  let dupRail : DualRailNetlist := ⟨⟨4, [], []⟩, [⟨0, 1⟩, ⟨1, 2⟩]⟩
  let missingRail : DualRailNetlist := ⟨⟨4, [], []⟩, [⟨0, 1⟩]⟩
  let outOfRange : DualRailNetlist := ⟨⟨2, [], []⟩, [⟨0, 2⟩]⟩
  let extraPair : DualRailNetlist := ⟨⟨2, [], []⟩, [⟨0, 1⟩, ⟨2, 3⟩]⟩
  let badFF : DualRailNetlist :=
    ⟨⟨2, [0, 0], []⟩, [⟨0, 1⟩, ⟨2, 3⟩]⟩
  let badCompound : DualRailNetlist :=
    ⟨⟨4, [], [(.and, [0, 2]), (.and, [1, 3])]⟩, [⟨0, 1⟩, ⟨2, 3⟩, ⟨4, 5⟩]⟩
  let goodLut : DualRailNetlist :=
    ⟨⟨4, [6, 7], [(.lut4 0xEAC0#16, [3, 2, 1, 0]), (.lut4 0xFCA8#16, [3, 2, 1, 0])]⟩,
      [⟨0, 1⟩, ⟨2, 3⟩, ⟨4, 5⟩, ⟨6, 7⟩]⟩
  let badLut : DualRailNetlist :=
    ⟨⟨4, [6, 7], [(.lut4 0xEAC0#16, [3, 2, 1, 0]), (.lut4 0xEAC0#16, [3, 2, 1, 0])]⟩,
      [⟨0, 1⟩, ⟨2, 3⟩, ⟨4, 5⟩, ⟨6, 7⟩]⟩
  let nonPos : DualRailNetlist := ⟨xorParsed.netlist, [⟨0, 1⟩]⟩
  let nonWF : DualRailNetlist :=
    ⟨⟨4, [], [(.and, [0, 5]), (.or, [1, 3])]⟩, [⟨0, 1⟩, ⟨2, 3⟩, ⟨4, 5⟩]⟩
  emptyDR.isWDDL && !missingPairs.isWDDL && !selfPair.isWDDL && !dupRail.isWDDL &&
    !missingRail.isWDDL && !outOfRange.isWDDL && !extraPair.isWDDL && !badFF.isWDDL &&
    !badCompound.isWDDL && goodLut.isWDDL && !badLut.isWDDL && !nonPos.isWDDL && !nonWF.isWDDL &&
    halfAdder.isWDDL && acc.isWDDL && (compoundPins false).isWDDL && (compoundPins true).isWDDL

-- Scaling regression: 250 compound pairs + 1 LUT4 pair (`502` gates, `508` signals, `254` pairs)
-- plus near-valid negative mutations at the tail gate, tail rail pair, and register feedback.
set_option linter.hashCommand false in
#guard
  let big := bigWddlChain 250
  let badTailGate : DualRailNetlist :=
    { big with netlist := { big.netlist with
        gates := big.netlist.gates.dropLast ++ [(.lut4 0xEAC0#16, [3, 2, 505, 504])] } }
  let badTailPair : DualRailNetlist :=
    { big with pairs := big.pairs.dropLast ++ [⟨506, 0⟩] }
  let badRegNext : DualRailNetlist :=
    { big with netlist := { big.netlist with next := [506, 506] } }
  big.netlist.gates.length == 502 &&
    big.netlist.signalCount == 508 &&
    big.isWDDL &&
    !badTailGate.isWDDL &&
    !badTailPair.isWDDL &&
    !badRegNext.isWDDL

end CslibFrontierTests.DualRail
