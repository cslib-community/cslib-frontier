/-
Copyright (c) 2026 Michael Amir, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.BinaryCost
public import CslibFrontier.Computability.Circuit.Boolean.NonconstantCost
import CslibFrontier.Computability.Circuit.Simulation

/-!
# Counting the negation gates of De Morgan circuits

`Boolean.notCost` charges one for each unary `NOT` gate and zero for binary `AND`/`OR` gates and
constants, complementing `Boolean.binaryCost` and `Boolean.nonconstantCost`.

## Main definitions

* `Cslib.Circuits.Boolean.notCost`: one for `NOT`, zero for `AND`, `OR`, and constants.
* `Cslib.Circuits.Circuit.notCount`: number of `.not` gates in a De Morgan Boolean circuit.

## Main results

* `Cslib.Circuits.Boolean.binaryCost_add_notCost`: `binaryCost op + notCost op =
  nonconstantCost op`.
* `Cslib.Circuits.Program.cost_notCost_le`: the negation count is at most the gate count.
* `Cslib.Circuits.Program.cost_binaryCost_add_notCost`: binary gates plus negation gates equal
  nonconstant gates.
* `Cslib.Circuits.Program.cost_notCost_le_cost_nonconstantCost`,
  `Cslib.Circuits.Program.cost_notCost_eq_zero_of_cost_binaryCost_eq`,
  `Cslib.Circuits.Circuit.notCount_le_size`,
  `Cslib.Circuits.Circuit.notCount_le_cost_nonconstantCost`: size, nonconstant-cost, and
  pure-binary bounds for negation counts.
-/

public section

namespace Cslib.Circuits

namespace Boolean

/-- Charge one for `NOT` and zero for `AND`, `OR`, and constants. -/
@[expose] def notCost : Op → ℕ
  | .not => 1
  | .const _ | .and | .or => 0

/-- Negation gates have `notCost` equal to `1`. -/
@[simp] theorem notCost_not : notCost .not = 1 := rfl

/-- Conjunction gates have `notCost` equal to `0`. -/
@[simp] theorem notCost_and : notCost .and = 0 := rfl

/-- Disjunction gates have `notCost` equal to `0`. -/
@[simp] theorem notCost_or : notCost .or = 0 := rfl

/-- Constant gates have `notCost` equal to `0`. -/
@[simp] theorem notCost_const (b : Bool) : notCost (.const b) = 0 := rfl

/-- Every De Morgan operation has `notCost` at most `1`. -/
theorem notCost_le_one (op : Op) : notCost op ≤ 1 := by
  cases op <;> simp

/-- Binary gates and negation gates partition the nonconstant De Morgan operations. -/
theorem binaryCost_add_notCost (op : Op) : binaryCost op + notCost op = nonconstantCost op := by
  cases op <;> rfl

end Boolean

/-- The negation count of a De Morgan program is at most its gate count. -/
theorem Program.cost_notCost_le {n g : ℕ} (p : Program Boolean.signature n g) :
    p.cost Boolean.notCost ≤ g := by
  simpa only [Program.cost_const, one_mul] using p.cost_mono Boolean.notCost_le_one

/-- Binary gates plus negation gates equal the nonconstant gates of a De Morgan program. -/
theorem Program.cost_binaryCost_add_notCost {n g : ℕ} (p : Program Boolean.signature n g) :
    p.cost Boolean.binaryCost + p.cost Boolean.notCost = p.cost Boolean.nonconstantCost := by
  induction p with
  | empty => simp only [Program.cost_empty, Nat.add_zero]
  | gate p line ih =>
    simp only [Program.cost_gate]
    have h := Boolean.binaryCost_add_notCost line.op
    omega

/-- The negation count of a De Morgan program is at most its nonconstant gate count. -/
theorem Program.cost_notCost_le_cost_nonconstantCost {n g : ℕ}
    (p : Program Boolean.signature n g) :
    p.cost Boolean.notCost ≤ p.cost Boolean.nonconstantCost := by
  have h := p.cost_binaryCost_add_notCost
  omega

/-- Every pure-binary De Morgan program (`p.cost Boolean.binaryCost = g`) has zero negation
gates. -/
theorem Program.cost_notCost_eq_zero_of_cost_binaryCost_eq {n g : ℕ}
    {p : Program Boolean.signature n g} (hp : p.cost Boolean.binaryCost = g) :
    p.cost Boolean.notCost = 0 := by
  have h1 := p.cost_binaryCost_add_notCost
  have h2 := Program.cost_nonconstantCost_le p
  omega

/-- Number of `.not` gates in a De Morgan Boolean circuit. -/
@[expose] def Circuit.notCount {n m : ℕ} (c : Circuit Boolean.signature n m) : ℕ :=
  c.program.cost Boolean.notCost

/-- The number of `.not` gates in a De Morgan circuit is at most its gate size. -/
theorem Circuit.notCount_le_size {n m : ℕ} (c : Circuit Boolean.signature n m) :
    c.notCount ≤ c.size :=
  Program.cost_notCost_le c.program

/-- The number of `.not` gates in a De Morgan circuit is at most its nonconstant gate count. -/
theorem Circuit.notCount_le_cost_nonconstantCost {n m : ℕ} (c : Circuit Boolean.signature n m) :
    c.notCount ≤ c.program.cost Boolean.nonconstantCost :=
  Program.cost_notCost_le_cost_nonconstantCost c.program

end Cslib.Circuits
