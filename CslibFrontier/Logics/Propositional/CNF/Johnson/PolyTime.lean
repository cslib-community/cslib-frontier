/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.Johnson
public import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Johnson's algorithm runs in polynomial time

Johnson's algorithm (`Cslib.Logic.PL.johnson`) is polynomial-time for any encoding of the
variables, with literals encoded by `encProd` and clauses and formulas by `encList`
(`Cslib.Logic.PL.computableInPolyTime_johnson`). Removing repeated literals, setting a variable
and computing the weight are polynomial-time, the weight in binary from the bound `L` in unary.
The algorithm is a fold over the distinct variables whose step reads the input formula; setting a
variable does not lengthen the encoded formula (`Cslib.Logic.PL.CNF.length_encList_restrict_le`)
and each round adds one variable to the output, so the state stays polynomially bounded. The
weights have `O(L)` bits, and comparing them is polynomial-time.

## Main results

* `Cslib.Logic.PL.Clause.computableInPolyTime_eraseDupLits`,
  `Cslib.Logic.PL.CNF.computableInPolyTime_eraseDupLits`: removing repeated literals.
* `Cslib.Logic.PL.CNF.computableInPolyTime_restrict`: setting a variable.
* `Cslib.Logic.PL.CNF.computableInPolyTime_johnsonWeight`: Johnson's weight.
* `Cslib.Logic.PL.computableInPolyTime_johnson`: Johnson's algorithm.

## References

* [D. S. Johnson, *Approximation algorithms for combinatorial problems*][Johnson1974]
-/

public section

namespace Cslib.Logic.PL

open Turing.MultiTapeTM ComputableInPolyTime

variable {V : Type} [DecidableEq V] (enc : V ↪ List Bool)

/-- Removing repeated literals from a clause is polynomial-time. -/
theorem Clause.computableInPolyTime_eraseDupLits :
    ComputableInPolyTime (Clause.eraseDupLits (V := V))
      (encClause enc) (encClause enc) := by
  unfold Clause.eraseDupLits
  fun_prop

/-- Removing repeated literals from every clause is polynomial-time. -/
theorem CNF.computableInPolyTime_eraseDupLits :
    ComputableInPolyTime (CNF.eraseDupLits (V := V))
      (encCNFOver enc) (encCNFOver enc) := by
  have := Clause.computableInPolyTime_eraseDupLits enc
  unfold CNF.eraseDupLits
  fun_prop

/-- Setting a variable is polynomial-time. -/
theorem CNF.computableInPolyTime_restrict :
    ComputableInPolyTime (fun p : (V × Bool) × CNF V => p.2.restrict p.1.1 p.1.2)
      (encProd (encProd enc encBool) (encCNFOver enc)) (encCNFOver enc) := by
  unfold CNF.restrict
  fun_prop

omit [DecidableEq V] in
/-- Johnson's weight, in binary, is polynomial-time in a unary bound `L` and the formula. -/
theorem CNF.computableInPolyTime_johnsonWeight :
    ComputableInPolyTime (fun p : ℕ × CNF V => p.2.johnsonWeight p.1)
      (encProd encUnary (encCNFOver enc)) encNat := by
  unfold CNF.johnsonWeight
  fun_prop

/-- Setting a variable does not lengthen the encoding of a formula. -/
theorem CNF.length_encList_restrict_le (v : V) (b : Bool) (ψ : CNF V) :
    (encCNFOver enc (ψ.restrict v b)).length ≤ (encCNFOver enc ψ).length :=
  (length_encList_map_le _ _ fun _ _ =>
    length_encList_sublist _ List.filter_sublist).trans
    (length_encList_sublist _ List.filter_sublist)

/-- Setting a computed variable to a computed value in a computed formula is polynomial-time. -/
@[local fun_prop]
theorem CNF.computableInPolyTime_restrict' {α : Type} {input : α ↪ List Bool} {v : α → V}
    {b : α → Bool} {ψ : α → CNF V} (hv : ComputableInPolyTime v input enc)
    (hb : ComputableInPolyTime b input encBool)
    (hψ : ComputableInPolyTime ψ input (encCNFOver enc)) :
    ComputableInPolyTime (fun a => (ψ a).restrict (v a) (b a)) input
      (encCNFOver enc) := by
  have _ := CNF.computableInPolyTime_restrict enc
  polytime

omit [DecidableEq V] in
/-- Johnson's weight of a computed formula with a computed unary bound is polynomial-time. -/
@[local fun_prop]
theorem CNF.computableInPolyTime_johnsonWeight' {α : Type} {input : α ↪ List Bool}
    {L : α → ℕ} {ψ : α → CNF V} (hL : ComputableInPolyTime L input encUnary)
    (hψ : ComputableInPolyTime ψ input (encCNFOver enc)) :
    ComputableInPolyTime (fun a => (ψ a).johnsonWeight (L a)) input encNat :=
  (CNF.computableInPolyTime_johnsonWeight enc).comp (hL.prod hψ)

/-- **Johnson's algorithm is polynomial-time**, for any encoding of the variables. -/
theorem computableInPolyTime_johnson :
    ComputableInPolyTime (johnson (V := V))
      (encCNFOver enc) (encList enc) := by
  have hlist := CNF.computableInPolyTime_distinctVars enc
  have _ := CNF.computableInPolyTime_eraseDupLits enc
  exact (snd _ _).comp <| foldlWithInput_of_bounded_growth
    (encA := enc) (encB := encProd (encCNFOver enc) (encList enc))
    (list := fun φ : CNF V => φ.distinctVars)
    (step := fun (φ : CNF V) (s : CNF V × List V) (v : V) =>
      if (s.1.restrict v true).johnsonWeight φ.vars.length ≤
          (s.1.restrict v false).johnsonWeight φ.vars.length then
        (s.1.restrict v true, v :: s.2) else (s.1.restrict v false, s.2))
    (by polytime) ⟨hlist, by polytime, inferInstance, inferInstance⟩
    (growth := fun φ => 2 * (encList enc φ.distinctVars).length + 1)
    ⟨by growth_poly, fun φ s v hv => by
      have := SizedListEncoding.length_elem_le (encA := enc) (encL := encList enc) _ v hv
      have := CNF.length_encList_restrict_le enc v true s.1
      have := CNF.length_encList_restrict_le enc v false s.1
      split <;> enc_len⟩

end Cslib.Logic.PL
