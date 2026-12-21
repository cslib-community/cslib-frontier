/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Logics.Propositional.CNF.Encoding

/-!
# Succinct 3-CNF reductions with a polynomial-time clause function

A succinct reduction of a problem `H` to 3-SAT describes, for each input `x`, a formula with
`2 ^ addressBits x` clauses of three literals over the variables below `2 ^ variableBits x`, by a
clause function computed in polynomial time from `x` and a clause index
(`Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction`). Every problem in
nondeterministic time `O(2 ^ n)` has one with `addressBits x` and `variableBits x` at most
`|x| + 5 log (|x| + 2) + slack`, constructed in
`CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Reduction`. That is a step toward
[Williams2014], Fact 3.1, not Fact 3.1 itself: no circuit is output, and the size and slack bounds
depend on the problem. The full circuit-output form with a problem-independent universal constant
is proved on top of it in
`CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.CircuitFact31`
(`Cslib.Complexity.CookLevin.Quasilinear.exists_circuitSuccinctReduction`).

Fact 3.1 says that there is a constant `c > 0` such that for every `L ∈ NTIME[2 ^ n]` there is a
reduction from `L` to SUCCINCT 3SAT which on an input `x` of length `n` runs in time polynomial
in `n` and produces a circuit `C_x` with at most `n + c log n` inputs and of size `c n ^ c + c`,
such that `x ∈ L` exactly when the formula of size `2 ^ n poly(n)` that `C_x` encodes is
satisfiable. The structure differs from it in two ways.

* The formula is given by a clause function of `(x, i)` computed in polynomial time, not by a
  circuit `C_x` that a reduction outputs. Its running time is a polynomial that may depend on
  `H`, whereas Fact 3.1 bounds the size of `C_x` by `c n ^ c + c` with `c` independent of `L`.
* The numbers of bits have the fixed coefficient `5` for `log`, chosen before the problem as `c`
  is in Fact 3.1, but also an additive `slack` that depends on `H`, which Fact 3.1 does not have.

## Main definitions

* `Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction`: a succinct 3-CNF reduction with
  a polynomial-time clause function.
* `Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction.formula`: its formula for an
  input.

## References

* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014], Fact 3.1 (p. 8 of the
  version of July 31, 2012).
-/

public section

namespace Cslib.Complexity.CookLevin.Quasilinear

open Turing Turing.MultiTapeTM Cslib.Logic.PL

/-- A succinct 3-CNF reduction of `H` whose clause function runs in polynomial time: on `x`, the
formula has `2 ^ addressBits x` clauses, clause `i` is `clause (x, i)`, with three literals over the
variables below `2 ^ variableBits x`, and both numbers of bits are at most
`|x| + 5 log (|x| + 2) + slack`, where only the additive `slack` depends on `H`. -/
structure PolySuccinctReduction (H : Set (List Bool)) where
  /-- the number of bits of a clause index -/
  addressBits : List Bool → ℕ
  /-- the number of bits of a variable -/
  variableBits : List Bool → ℕ
  /-- the clause function -/
  clause : List Bool × ℕ → Clause ℕ
  /-- the additive slack of the numbers of bits -/
  slack : ℕ
  addressBits_polyTime : ComputableInPolyTime addressBits encBits encUnary
  variableBits_polyTime : ComputableInPolyTime variableBits encBits encUnary
  clause_polyTime : ComputableInPolyTime clause (encProd encBits encNat) (encClause encNat)
  length_clause : ∀ x i, (clause (x, i)).length = 3
  clause_lt : ∀ x i, ∀ l ∈ clause (x, i), l.1 < 2 ^ variableBits x
  addressBits_le : ∀ x, addressBits x ≤ x.length + 5 * Nat.log 2 (x.length + 2) + slack
  variableBits_le : ∀ x, variableBits x ≤ x.length + 5 * Nat.log 2 (x.length + 2) + slack
  mem_iff : ∀ x, x ∈ H ↔
    CNF.Satisfiable ((List.range (2 ^ addressBits x)).map fun i => clause (x, i))

end Cslib.Complexity.CookLevin.Quasilinear

namespace Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction

open Cslib.Logic.PL

variable {H : Set (List Bool)} (R : PolySuccinctReduction H)

/-- The formula of an instance: its `2 ^ addressBits x` clauses. -/
@[expose] def formula (x : List Bool) : CNF ℕ :=
  (List.range (2 ^ R.addressBits x)).map fun i => R.clause (x, i)

/-- The number of bits of a clause index is at most `|x| + c log (|x| + 2) + c` for the single
constant `c = 5 + slack`. -/
theorem addressBits_le_mul (x : List Bool) :
    R.addressBits x ≤
      x.length + (5 + R.slack) * Nat.log 2 (x.length + 2) + (5 + R.slack) := by
  have := R.addressBits_le x
  have h : 5 * Nat.log 2 (x.length + 2) ≤ (5 + R.slack) * Nat.log 2 (x.length + 2) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

end Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction
