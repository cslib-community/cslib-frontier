/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InPlace
import Mathlib.Data.List.GetD

/-!
# The layout of encoded formulas

A formula is encoded (`Cslib.Complexity.encCNF`) by three levels of framed lists: the clauses,
their literals, and the binary digits of each variable followed by the polarity. Unfolding the
frames gives a flat layout (`Cslib.Complexity.TwoSAT.encCNF_eq_flatMap`): each clause is the
bits of its literals followed by `false` (`Cslib.Complexity.TwoSAT.clauseBits`), and a literal
`(v, b)` is a group of eight bits for each binary digit `d` of `v`, seven markers `true` followed
by `d`, then the ten bits `[true, true, true, false, true, true, true, b, true, false]`
(`Cslib.Complexity.TwoSAT.literalBits`).

## Main definitions

* `Cslib.Complexity.TwoSAT.literalBits`, `Cslib.Complexity.TwoSAT.clauseBits`: the flat layout.

## Main results

* `Cslib.Complexity.TwoSAT.encCNF_eq_flatMap`: the flat layout of an encoded formula.
-/

@[expose] public section

namespace Cslib.Complexity

namespace TwoSAT

open Cslib.Logic.PL Turing.MultiTapeTM

/-- The bits of a literal `(v, b)` in an encoded formula: the binary digits of `v`, each after
seven markers, then the end of the digits, the polarity and the end of the literal. -/
def literalBits (v : ℕ) (b : Bool) : List Bool :=
  (v.bits.flatMap fun y => List.replicate 7 true ++ [y]) ++
    [true, true, true, false, true, true, true, b, true, false]

/-- The bits of a clause in an encoded formula: its literals, then `false`. -/
def clauseBits (c : Clause ℕ) : List Bool := c.flatMap (fun l => literalBits l.1 l.2) ++ [false]

private theorem doubled_doubled_doubled (l : List Bool) :
    doubled (doubled (doubled l)) = l.flatMap fun y => List.replicate 7 true ++ [y] := by
  induction l with
  | nil => rfl
  | cons y l ih => simp [ih, List.replicate_succ]

private theorem doubled_flatMap {α : Type} (l : List α) (f : α → List Bool) :
    doubled (l.flatMap f) = l.flatMap fun a => doubled (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- The frame of a clause is its bits. -/
private theorem delimit_encClause (c : Clause ℕ) :
    delimit (encList (encProd encNat encBool) c) = clauseBits c := by
  rw [delimit_eq_doubled, clauseBits]
  congr 1
  change doubled (c.flatMap fun l => delimit (encProd encNat encBool l)) = _
  rw [doubled_flatMap]
  congr 1 with l : 1
  simp [delimit_eq_doubled, doubled_doubled_doubled, literalBits]

/-- **The flat layout of an encoded formula.** -/
theorem encCNF_eq_flatMap (φ : CNF ℕ) : encCNF φ = φ.flatMap clauseBits := by
  change φ.flatMap (fun c => delimit (encList (encProd encNat encBool) c)) = _
  simp only [delimit_encClause]

/-- Overwriting a register with its own value changes nothing. -/
theorem set_getD_self {regs : List ℕ} {i : ℕ} (hi : i < regs.length) :
    regs.set i (regs.getD i 0) = regs := by
  rw [List.getD_eq_getElem _ _ hi, List.set_getElem_self]

end TwoSAT

end Cslib.Complexity
