/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.BinaryCost
public import CslibFrontier.Computability.Circuit.MapOp
public import Mathlib.Data.Fintype.Basic

/-!
# Monotone circuits

The monotone basis has the Boolean constants, binary conjunction and binary disjunction: the De
Morgan basis (`Cslib.Circuits.Boolean.signature`) without negation. Each of its operations is
monotone (`interpretation_mono`), and so is every function computed by a monotone circuit. The
depth of monotone formulas charges AND and OR gates and lets constants be free (`binaryCost`), as
for De Morgan formulas, and the monotone basis maps into the De Morgan basis (`toDeMorgan`)
keeping meanings and these costs (`binaryCost_toDeMorgan`).

## Main definitions

* `Cslib.Circuits.Monotone.Op`, `Cslib.Circuits.Monotone.signature`,
  `Cslib.Circuits.Monotone.interpretation`.
* `Cslib.Circuits.Monotone.binaryCost`: the cost function charging one for each AND and OR gate.
* `Cslib.Circuits.Monotone.andCost`: the cost function charging only AND gates.
* `Cslib.Circuits.Monotone.orCost`: the cost function charging only OR gates.
* `Cslib.Circuits.Monotone.toDeMorgan`: the monotone basis inside the De Morgan basis.

## Main results

* `Cslib.Circuits.Monotone.arity_le_two`: the monotone basis has fan-in at most two.
* `Cslib.Circuits.Monotone.interpretation_mono`: the operations are monotone.
* `Cslib.Circuits.Monotone.Program.trace_mono`, `Cslib.Circuits.Monotone.Circuit.eval_mono`:
  wire traces and circuit outputs are monotone in the input vector.
* `Cslib.Circuits.Monotone.Program.cost_andCost_add_cost_orCost`,
  `Cslib.Circuits.Monotone.Circuit.cost_binaryCost_le_size`: AND/OR cost partition and size bound.

## References

* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Chapter 9][Jukna2012]
-/

@[expose] public section

namespace Cslib.Circuits.Monotone

/-- Operations of the monotone basis. -/
inductive Op where
  /-- A Boolean constant. -/
  | const (b : Bool)
  /-- Binary conjunction. -/
  | and
  /-- Binary disjunction. -/
  | or
  deriving DecidableEq

/-- Finite enumeration of the monotone basis operations `Op`. -/
instance : Fintype Op :=
  ⟨{.const false, .const true, .and, .or}, fun op => by rcases op with (_ | _) | _ | _ <;> simp⟩

/-- The monotone signature: constants, binary conjunction and binary disjunction. -/
abbrev signature : Signature where
  Op := Op
  Arity
    | .const _ => 0
    | .and | .or => 2

/-- The monotone basis has fan-in at most two. -/
theorem arity_le_two (op : Op) : signature.Arity op ≤ 2 := by
  cases op <;> simp

/-- The Boolean interpretation of the monotone basis. -/
def interpretation : Interpretation signature Bool
  | .const b, _ => b
  | .and, x => x 0 && x 1
  | .or, x => x 0 || x 1

/-- Under `interpretation`, `.const b` evaluates to `b`. -/
@[simp] theorem interpretation_const (b : Bool) (x : Fin 0 → Bool) :
    interpretation (.const b) x = b := rfl

/-- Under `interpretation`, `.and` evaluates to `x 0 && x 1`. -/
@[simp] theorem interpretation_and (x : Fin 2 → Bool) : interpretation .and x = (x 0 && x 1) :=
  rfl

/-- Under `interpretation`, `.or` evaluates to `x 0 || x 1`. -/
@[simp] theorem interpretation_or (x : Fin 2 → Bool) : interpretation .or x = (x 0 || x 1) :=
  rfl

/-- The operations of the monotone basis are monotone. -/
theorem interpretation_mono (op : Op) {x y : Fin (signature.Arity op) → Bool}
    (h : ∀ i, x i ≤ y i) : interpretation op x ≤ interpretation op y := by
  cases op with
  | const b => exact Bool.le_refl b
  | and | or =>
    have h0 := h 0
    have h1 := h 1
    revert h0 h1
    simp only [interpretation]
    cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> decide

/-- The cost function charging one for each AND and OR gate and nothing for constants, the
monotone counterpart of `Boolean.binaryCost` (`binaryCost_toDeMorgan`). -/
def binaryCost : Op → ℕ
  | .and | .or => 1
  | .const _ => 0

/-- An AND gate costs one level. -/
@[simp] theorem binaryCost_and : binaryCost .and = 1 :=
  rfl

/-- An OR gate costs one level. -/
@[simp] theorem binaryCost_or : binaryCost .or = 1 :=
  rfl

/-- Constants are free. -/
@[simp] theorem binaryCost_const (b : Bool) : binaryCost (.const b) = 0 :=
  rfl

/-- Count AND gates, with constants and OR gates free. -/
def andCost : Op → ℕ
  | .and => 1
  | _ => 0

/-- An AND gate has `andCost` equal to `1`. -/
@[simp] theorem andCost_and : andCost .and = 1 := rfl

/-- An OR gate has `andCost` equal to `0`. -/
@[simp] theorem andCost_or : andCost .or = 0 := rfl

/-- A constant gate has `andCost` equal to `0`. -/
@[simp] theorem andCost_const (b : Bool) : andCost (.const b) = 0 := rfl

/-- Count OR gates, with constants and AND gates free. -/
def orCost : Op → ℕ
  | .or => 1
  | _ => 0

/-- An OR gate has `orCost` equal to `1`. -/
@[simp] theorem orCost_or : orCost .or = 1 := rfl

/-- An AND gate has `orCost` equal to `0`. -/
@[simp] theorem orCost_and : orCost .and = 0 := rfl

/-- A constant gate has `orCost` equal to `0`. -/
@[simp] theorem orCost_const (b : Bool) : orCost (.const b) = 0 := rfl

/-- `andCost` and `orCost` partition `binaryCost`. -/
theorem andCost_add_orCost (op : Op) : andCost op + orCost op = binaryCost op := by
  cases op <;> rfl

/-- Every operation in the monotone basis has `binaryCost` at most `1`. -/
theorem binaryCost_le_one (op : Op) : binaryCost op ≤ 1 := by
  cases op <;> simp [binaryCost]

/-- For any monotone program, `andCost` plus `orCost` equals `binaryCost`. -/
theorem Program.cost_andCost_add_cost_orCost {n g : ℕ} (P : Program signature n g) :
    P.cost andCost + P.cost orCost = P.cost binaryCost := by
  rw [Program.cost_eq_sum, Program.cost_eq_sum, Program.cost_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => andCost_add_orCost (P.lines k).op

/-- Every monotone program has `binaryCost` at most its gate count. -/
theorem Program.cost_binaryCost_le {n g : ℕ} (P : Program signature n g) :
    P.cost binaryCost ≤ g := by
  simpa using P.cost_le_mul binaryCost_le_one

/-- For any monotone circuit, `andCost` plus `orCost` equals `binaryCost`. -/
theorem Circuit.cost_andCost_add_cost_orCost {n o : ℕ} (C : Circuit signature n o) :
    C.program.cost andCost + C.program.cost orCost = C.program.cost binaryCost :=
  Program.cost_andCost_add_cost_orCost C.program

/-- Every monotone circuit has `binaryCost` at most its size. -/
theorem Circuit.cost_binaryCost_le_size {n o : ℕ} (C : Circuit signature n o) :
    C.program.cost binaryCost ≤ C.size :=
  Program.cost_binaryCost_le C.program

/-- Every wire trace of a monotone program is monotone in the Boolean input vector. -/
theorem Program.trace_mono {n g : ℕ} (P : Program signature n g) {x y : Fin n → Bool}
    (h : x ≤ y) (w : Wire n g) :
    P.trace interpretation x w ≤ P.trace interpretation y w :=
  P.trace_rel (· ≤ ·) h (fun _ _ _ hab => interpretation_mono _ hab) w

/-- Every output of a monotone circuit is monotone in the Boolean input vector. -/
theorem Circuit.eval_mono {n o : ℕ} (C : Circuit signature n o) :
    Monotone (C.eval interpretation) :=
  fun _ _ h out => Program.trace_mono C.program h (C.outputs out)

/-! ### The monotone basis inside the De Morgan basis -/

/-- The monotone basis is the De Morgan basis without negation. -/
def toDeMorgan : signature.Hom Boolean.signature where
  toFun
    | .const b => .const b
    | .and => .and
    | .or => .or
  arity_eq op := by cases op <;> rfl

/-- `toDeMorgan` maps `.const b` to `.const b`. -/
@[simp] theorem toDeMorgan_const (b : Bool) : toDeMorgan (.const b) = .const b :=
  rfl

/-- `toDeMorgan` maps `.and` to `.and`. -/
@[simp] theorem toDeMorgan_and : toDeMorgan .and = .and :=
  rfl

/-- `toDeMorgan` maps `.or` to `.or`. -/
@[simp] theorem toDeMorgan_or : toDeMorgan .or = .or :=
  rfl

/-- The monotone operations mean what their De Morgan images mean. -/
instance : toDeMorgan.Preserves interpretation Boolean.interpretation :=
  ⟨fun op _ => by cases op <;> rfl⟩

/-- The De Morgan image of an operation costs what it costs in the monotone basis. -/
@[simp] theorem binaryCost_toDeMorgan (op : Op) :
    Boolean.binaryCost (toDeMorgan op) = binaryCost op := by
  cases op <;> rfl

/-- The monotone operations embed injectively into the De Morgan basis. -/
theorem toDeMorgan_injective : Function.Injective toDeMorgan := by
  intro a b h
  rcases a with (_ | _) | _ | _ <;> rcases b with (_ | _) | _ | _ <;> first | rfl | cases h


end Cslib.Circuits.Monotone
