/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Computability.Circuit.Boolean.AffineDisperser4n.RefuterSizes
public meta import CslibFrontier.Computability.Circuit.Boolean.AffineDisperser4n.RefuterSizes

/-!
# Tests for the deterministic `4n - 9d` refuter
-/

set_option linter.hashCommand false

public section

namespace CslibFrontierTests.AffineDisperser4nRefuter

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.AffineDisperserCore
open Cslib.Circuits.Boolean.AffineDisperser4n
open Cslib.Circuits.Boolean.SemiCircuit

/-- A `0`-gate circuit on `100` bits. -/
def proj100Circuit : Circuit (fullSignature 2 Bool) 100 1 :=
  ⟨Program.empty, fun _ => Wire.input ⟨0, by decide⟩⟩

#guard (chooseStep? (initialState proj100Circuit)).isNone

/-- There exists a genuine `11`-affine disperser on `100` bits on which `refute` produces a
disagreeing input against `proj100Circuit`. -/
theorem exists_disperser_refute_disagrees :
    ∃ f : BitString 100 → Bool, IsAffineDisperser f 11 ∧
      proj100Circuit.eval fullInterpretation (@refute 100 11 proj100Circuit f) 0 ≠
        f (@refute 100 11 proj100Circuit f) := by
  obtain ⟨f, hf⟩ := exists_isAffineDisperser (n := 100) (d := 11) (by norm_num)
  exact ⟨f, hf, refute_correct proj100Circuit f hf (by decide)⟩

/-- Append `k` unary negation gates to a `1`-output circuit (`size` grows by `k`, while
`binaryB2Cost` stays `0` when the base circuit has cost `0`). -/
def addNotGates {n : ℕ} : ℕ → Circuit (fullSignature 2 Bool) n 1 →
    Circuit (fullSignature 2 Bool) n 1
  | 0, C => C
  | k + 1, C =>
    let C' := addNotGates k C
    ⟨C'.program.gate ⟨FullOp.fn fun xs => !xs 0, fun _ => C'.outputs 0⟩,
      fun _ => Wire.gate (Fin.last C'.size)⟩

private theorem addNotGates_size {n : ℕ} (k : ℕ) (C : Circuit (fullSignature 2 Bool) n 1) :
    (addNotGates k C).size = C.size + k := by
  induction k with
  | zero => simp [addNotGates]
  | succ k ih => change (addNotGates k C).size + 1 = _; omega

private theorem addNotGates_cost {n : ℕ} (k : ℕ) (C : Circuit (fullSignature 2 Bool) n 1) :
    (addNotGates k C).program.cost binaryB2Cost = C.program.cost binaryB2Cost := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((addNotGates k C).program.gate _).cost binaryB2Cost = _
    rw [Program.cost_gate, ih]
    rfl

#guard (addNotGates 10 proj100Circuit).size == 10
#guard (addNotGates 10 proj100Circuit).program.cost binaryB2Cost == 0
#guard (chooseStep? (initialState (addNotGates 10 proj100Circuit))).isNone

/-- `refute_correct_of_cost_lt` certifies `refute` on `addNotGates 302 proj100Circuit`, whose total
size is `302` (`302 + 9 * 11 = 401 > 4 * 100`, exceeding the `size` threshold) while its binary
gate cost is `0` (`0 + 9 * 11 = 99 < 4 * 100`). -/
theorem exists_disperser_bloated_refute_disagrees :
    let C := addNotGates 302 proj100Circuit
    C.size = 302 ∧ C.program.cost binaryB2Cost = 0 ∧
      ∃ f : BitString 100 → Bool, IsAffineDisperser f 11 ∧
        C.eval fullInterpretation (@refute 100 11 C f) 0 ≠ f (@refute 100 11 C f) := by
  intro C
  have hsize : C.size = 302 := addNotGates_size 302 proj100Circuit
  have hcost : C.program.cost binaryB2Cost = 0 := addNotGates_cost 302 proj100Circuit
  obtain ⟨f, hf⟩ := exists_isAffineDisperser (n := 100) (d := 11) (by norm_num)
  exact ⟨hsize, hcost, f, hf, refute_correct_of_cost_lt C f hf (by rw [hcost]; decide)⟩

/-- A nonterminal circuit on `3` bits with one XOR gate. -/
def xor3Circuit : Circuit (fullSignature 2 Bool) 3 1 :=
  ⟨Program.gate Program.empty
    ⟨FullOp.fn fun xs => xs 0 ^^ xs 1,
      fun i => if _ : i.val = 0 then Wire.input ⟨0, by decide⟩ else Wire.input ⟨1, by decide⟩⟩,
    fun _ => Wire.gate ⟨0, by decide⟩⟩

#guard (chooseStep? (initialState xor3Circuit)).isSome

/-! `refuterRun` counts the steps of the loop `refute` runs: none from the terminal
`proj100Circuit`, at least one from the nonterminal `xor3Circuit`. -/

#guard (refuterRun (initialState proj100Circuit) (refuterMeasure (initialState proj100Circuit))
  0).2 == 0
#guard 1 ≤ (refuterRun (initialState xor3Circuit) (refuterMeasure (initialState xor3Circuit))
  0).2
#guard (refuterRun (initialState xor3Circuit) (refuterMeasure (initialState xor3Circuit))
  0).2 ≤ refuterMeasure (initialState xor3Circuit)

/-- Opposite-bias paired Case 5a state (`pairs = {(0, false, 1, false), (2, true, 3, false)}`,
`gate 4 = x₀ ∧ x₂`, `gate 5 = x₁ ∧ x₃`, `gate 6 = gate 4 ∧ gate 5`): `chooseStep?` selects
`.andOnPair 4 0` and `applyStep` deletes all three gates (`4`, `6`, `5`) in one step (`Δs = -3`). -/
def oppAndOnPairCircuit : Circuit (fullSignature 2 Bool) 4 1 :=
  let p0 : Program (fullSignature 2 Bool) 4 0 := Program.empty
  let p1 := p0.gate ⟨FullOp.fn fun xs => xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨0, by decide⟩ else Wire.input ⟨2, by decide⟩⟩
  let p2 := p1.gate ⟨FullOp.fn fun xs => xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨1, by decide⟩ else Wire.input ⟨3, by decide⟩⟩
  let p3 := p2.gate ⟨FullOp.fn fun xs => xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.gate ⟨0, by decide⟩ else Wire.gate ⟨1, by decide⟩⟩
  ⟨p3, fun _ => Wire.gate ⟨2, by decide⟩⟩

def oppAndOnPairState : State 4 :=
  ((initialState oppAndOnPairCircuit).addPair ⟨0, false, 1, false⟩).addPair ⟨2, true, 3, false⟩

#guard (chooseStep? oppAndOnPairState).isSome
#guard oppAndOnPairState.s == 3
#guard (applyStep oppAndOnPairState (.andOnPair 4 0)).s == 0

/-- Circuit `x₀ ∧ x₂` on `4` bits used as the base circuit for testing the terminal `u = G`
(`findAndOnPair`) branch of `chooseStep?` and `findCounterexample`. -/
def terminalAndOnPairCircuit : Circuit (fullSignature 2 Bool) 4 1 :=
  ⟨Program.gate Program.empty
    ⟨FullOp.fn fun xs => xs 0 && xs 1,
      fun i => if _ : i.val = 0 then Wire.input ⟨0, by decide⟩ else Wire.input ⟨2, by decide⟩⟩,
    fun _ => Wire.gate ⟨0, by decide⟩⟩

/-- State where `findD1`–`findPairInSystem` and `findMovable` are all `none`, `findAndOnPair`
returns `some (6, 0)`, and `S.out.arg = .node 6` (`u = G`), exercising the terminal `u = G`
branch of `chooseStep?` (`none`) and `findCounterexample` (`some x` with `x₀ = false, x₁ = false`
and `x₂ = true`). -/
def terminalAndOnPairState : State 4 :=
  { params := {0, 1, 2, 3}
    aux := ∅
    gates := {4, 5, 6}
    gate := fun j =>
      if j = 4 then ⟨(· && ·), .node 1, .node 5⟩
      else if j = 5 then ⟨(· && ·), .node 4, .node 2⟩
      else ⟨(· && ·), .node 0, .node 2⟩
    eqns := ∅
    eqn := fun _ => ⟨∅, false⟩
    out := ⟨.node 6, false⟩
    pairs := {⟨0, false, 1, false⟩}
    phi := fun val i => val i.val }

#guard (findD1 terminalAndOnPairState).isNone
#guard (findD2 terminalAndOnPairState).isNone
#guard (findMovable terminalAndOnPairState).isNone
#guard (findDegeneratePair terminalAndOnPairState).isNone
#guard (findPartnersShareChild terminalAndOnPairState).isNone
#guard (findPairInSystem terminalAndOnPairState).isNone
#guard findAndOnPair terminalAndOnPairState == some (6, 0)
#guard (chooseStep? terminalAndOnPairState).isNone
#guard
  match findCounterexample terminalAndOnPairCircuit (fun x => x ⟨2, by decide⟩) 1
      terminalAndOnPairState with
  | some x => terminalAndOnPairCircuit.eval fullInterpretation x 0 != x ⟨2, by decide⟩
  | none => false

/-! The final search tries the `2^d` candidates of the terminal state in order: here `2^1`, and
one of them is a disagreement. The search returns the first such candidate. -/

#guard (candidates 1 terminalAndOnPairState).length == 2
#guard (candidates 1 terminalAndOnPairState).any fun x =>
  terminalAndOnPairCircuit.eval fullInterpretation x 0 != x ⟨2, by decide⟩
#guard (candidates 3 terminalAndOnPairState).length == 8
#guard findCounterexample terminalAndOnPairCircuit (fun x => x ⟨2, by decide⟩) 1
    terminalAndOnPairState ==
  (candidates 1 terminalAndOnPairState).find? fun x =>
    terminalAndOnPairCircuit.eval fullInterpretation x 0 != x ⟨2, by decide⟩

/-! `refuteSearch` is the search of `refute` with the failure case visible. From the terminal
`proj100Circuit` the run takes no step; from `xor3Circuit` it takes at least one. In both cases
the search returns a disagreement when a candidate is one, and `none` against the function the
circuit computes. -/

#guard
  match refuteSearch proj100Circuit (fun x => !x ⟨0, by decide⟩) 0 with
  | some x => proj100Circuit.eval fullInterpretation x 0 != !x ⟨0, by decide⟩
  | none => false
#guard (refuteSearch proj100Circuit (fun x => x ⟨0, by decide⟩) 2).isNone
#guard
  match refuteSearch xor3Circuit (fun x => !(x ⟨0, by decide⟩ ^^ x ⟨1, by decide⟩)) 1 with
  | some x =>
    xor3Circuit.eval fullInterpretation x 0 != !(x ⟨0, by decide⟩ ^^ x ⟨1, by decide⟩)
  | none => false
#guard (refuteSearch xor3Circuit (fun x => x ⟨0, by decide⟩ ^^ x ⟨1, by decide⟩) 2).isNone
#guard List.ofFn (@refute 3 1 xor3Circuit fun x => !(x ⟨0, by decide⟩ ^^ x ⟨1, by decide⟩)) ==
  List.ofFn ((refuteSearch xor3Circuit (fun x => !(x ⟨0, by decide⟩ ^^ x ⟨1, by decide⟩)) 1).getD
    fun _ => false)

/-- Against a genuine `11`-affine disperser on `100` bits, `refuteSearch` returns a point, and
the point is a disagreement. -/
theorem exists_disperser_refuteSearch_disagrees :
    ∃ f : BitString 100 → Bool, IsAffineDisperser f 11 ∧
      ∃ x, refuteSearch proj100Circuit f 11 = some x ∧
        proj100Circuit.eval fullInterpretation x 0 ≠ f x := by
  obtain ⟨f, hf⟩ := exists_isAffineDisperser (n := 100) (d := 11) (by norm_num)
  obtain ⟨x, hx⟩ :=
    Option.isSome_iff_exists.1 (refuteSearch_isSome proj100Circuit f hf (by decide))
  exact ⟨f, hf, x, hx, refuteSearch_spec hx⟩

/-- Module client: when the search finds a point, `refute` returns it. -/
example {n d : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) (f : BitString n → Bool)
    {x : BitString n} (hx : refuteSearch C f d = some x) : @refute n d C f = x := by
  rw [refute, hx, Option.getD_some]

/-- Module client: the search finds a point under the cost hypothesis. -/
example {n d : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) {f : BitString n → Bool}
    (hf : IsAffineDisperser f d) (hC : C.program.cost binaryB2Cost + 9 * d < 4 * n) :
    ∃ x, refuteSearch C f d = some x ∧ C.eval fullInterpretation x 0 ≠ f x := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (refuteSearch_isSome_of_cost_lt C f hf hC)
  exact ⟨x, hx, refuteSearch_spec hx⟩

/-! The run as iterates of `loopStep`: the first state of `xor3Circuit` chooses a step and its
fresh equation name is below `5 n + 7 C.size`; the iterate after `refuterMeasure` steps chooses
none, and searching it gives the result of `refuteSearch`. -/

#guard (chooseStep? (loopStep^[0] (initialState xor3Circuit))).isSome
#guard (loopStep^[0] (initialState xor3Circuit)).freshEqn < 5 * 3 + 7 * xor3Circuit.size
#guard (chooseStep? (loopStep^[refuterMeasure (initialState xor3Circuit)]
  (initialState xor3Circuit))).isNone
#guard
  (refuteSearch xor3Circuit (fun x => !(x ⟨0, by decide⟩ ^^ x ⟨1, by decide⟩)) 1).map List.ofFn ==
    (findCounterexample xor3Circuit (fun x => !(x ⟨0, by decide⟩ ^^ x ⟨1, by decide⟩)) 1
      (loopStep^[refuterMeasure (initialState xor3Circuit)] (initialState xor3Circuit))).map
      List.ofFn
#guard (chooseStep? (loopStep^[0] (initialState proj100Circuit))).isNone

/-! After one step of the run of `xor3Circuit` a step is still chosen: the measure has dropped by
at least one, an equation name has been used, and the fresh one is below `5 n + 7 C.size`. The
run ends after the second step. -/

#guard (chooseStep? (loopStep^[1] (initialState xor3Circuit))).isSome
#guard refuterMeasure (loopStep^[1] (initialState xor3Circuit)) + 1 ≤
  refuterMeasure (initialState xor3Circuit)
#guard (loopStep^[1] (initialState xor3Circuit)).freshEqn == 1
#guard (loopStep^[1] (initialState xor3Circuit)).freshEqn < 5 * 3 + 7 * xor3Circuit.size
#guard (chooseStep? (loopStep^[2] (initialState xor3Circuit))).isNone
#guard refuterMeasure (loopStep^[2] (initialState xor3Circuit)) + 2 ≤
  refuterMeasure (initialState xor3Circuit)

example {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) {k : ℕ}
    (hk : chooseStep? (loopStep^[k] (initialState C)) = none) :
    refuteSearch C (fun _ => false) 0 =
      findCounterexample C (fun _ => false) 0 (loopStep^[k] (initialState C)) := by
  rw [refuteSearch,
    refuterLoop_eq_iterate_of_terminal (S := initialState C) (valid_iterate C 0).1 hk le_rfl]

example {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) {k : ℕ} {c : StepChoice}
    (hc : chooseStep? (loopStep^[k] (initialState C)) = some c) :
    (loopStep^[k] (initialState C)).freshEqn < 5 * n + 7 * C.size :=
  freshEqn_iterate_lt C hc

/-! `allAssignments d` lists the assignments in the order of their binary expansions, most
significant bit first. -/

#guard allAssignments 0 == [[]]
#guard allAssignments 2 == [[false, false], [false, true], [true, false], [true, true]]
#guard (List.range 8).all fun i => (List.range 3).all fun j =>
  ((allAssignments 3).getD i []).getD j false == i.testBit (3 - 1 - j)

example : ((allAssignments 3).getD 5 []).getD 0 false = true := by
  rw [getD_allAssignments (by decide) 0 (by decide)]
  decide

example : (allAssignments 5).length = 32 := length_allAssignments 5

end CslibFrontierTests.AffineDisperser4nRefuter
