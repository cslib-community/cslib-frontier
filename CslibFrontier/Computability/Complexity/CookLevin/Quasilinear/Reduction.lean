/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Succinct
public import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Formula
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.PolyTime
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Satisfiable
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Polynomial-time succinct 3-SAT clause functions for nondeterministic exponential time

Every problem decided in nondeterministic time `O(2 ^ n)` has a succinct quasilinear reduction to
3-SAT with a polynomial-time clause function
(`Cslib.Complexity.CookLevin.Quasilinear.exists_polySuccinctReduction`): on an input `x` of
length `n`, a formula with `2 ^ a` clauses of three literals over `2 ^ r` variables, where
`a, r ≤ n + 5 log (n + 2) + c` (only `c` depends on the problem), whose `i`-th clause is computed
from `x` and `i` in polynomial time (`PolySuccinctReduction`), is satisfiable exactly when `x` is
in the problem.

This is a step toward [Williams2014], Fact 3.1, not Fact 3.1 itself. Fact 3.1 gives a
polynomial-time reduction that outputs a circuit `C_x` of size `c n ^ c + c` with at most
`n + c log n` inputs, with `c` fixed before the problem. Here no circuit is output, the clause
function's polynomial depends on the problem, and the bounds on `a` and `r` have an additive
constant `c` that depends on the problem (see the `PolySuccinctReduction` docstring). The
circuit-output form with problem-independent bounds remains open under #889.

The formula is that of a layout (`Cslib.Complexity.CookLevin.Quasilinear.Layout.formula`), for a
machine that has first been made to sweep its input
(`Turing.MultiTapeNTM.DecidableInTime.exists_sweepsInput`): it is satisfiable exactly when all
constraints can be met (`Layout.satisfiable_formula_iff`), which is when the machine accepts
(`Layout.sat_iff_accepts`). The same for any time bound is
`Cslib.Complexity.CookLevin.Quasilinear.exists_local_cnf_of_mem_NTIME`.

## Main results

* `Cslib.Complexity.CookLevin.Quasilinear.exists_polySuccinctReduction`.

## References

* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014], Fact 3.1 (p. 8 of the
  version of July 31, 2012).
-/

namespace Cslib.Complexity.CookLevin.Quasilinear

open Turing Turing.MultiTapeTM

/-- **Every problem in nondeterministic time `O(2 ^ n)` has a quasilinear succinct reduction to
3-SAT with a polynomial-time clause function**, a step toward [Williams2014], Fact 3.1. Fact 3.1
outputs a circuit whose size and input bounds have a constant fixed before the problem; here no
circuit is output, and the polynomial of the clause function and the additive `slack` of the
numbers of bits depend on `H` (see `PolySuccinctReduction`). The circuit-output form remains
open under #889. -/
public theorem exists_polySuccinctReduction {H : Set (List Bool)}
    (hH : H ∈ Complexity.NTIME encBits fun n => 2 ^ n) : Nonempty (PolySuccinctReduction H) := by
  obtain ⟨c₁, c₂, hH⟩ := hH
  obtain ⟨k, State, hfin, ntm, hs, hdec⟩ := hH.exists_sweepsInput
  let _ : Fintype State := Fintype.ofFinite State
  set κ := c₁ + c₂ + 2 with hκ
  set D := machineData ntm with hD
  obtain ⟨c, hc⟩ := Layout.exists_addressBits_le k (stWidth State) κ D.pairs.length
  obtain ⟨c', hc'⟩ := Layout.exists_variableBits_le k (stWidth State) κ D.pairs.length
  have hfits : ∀ n, D.Fits (layoutOf k State (n + κ)) := fun n => machineData_fits ntm (n + κ)
  have htime : ∀ n, 2 * n + 2 + (c₁ * 2 ^ n + c₂) < (layoutOf k State (n + κ)).N := by
    intro n
    change _ < 2 ^ (n + κ + 1)
    have h1 : κ < 2 ^ (κ + 1) := (Nat.lt_succ_self κ).trans Nat.lt_two_pow_self
    have h2 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    have h3 : c₂ ≤ c₂ * 2 ^ n := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have h4 : 2 * n + 2 + (c₁ * 2 ^ n + c₂) ≤ κ * 2 ^ n := by
      rw [hκ, Nat.add_mul, Nat.add_mul]
      omega
    calc 2 * n + 2 + (c₁ * 2 ^ n + c₂) ≤ κ * 2 ^ n := h4
      _ < 2 ^ (κ + 1) * 2 ^ n := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
      _ = 2 ^ (n + κ + 1) := by rw [← Nat.pow_add]; congr 1; omega
  have hlen : ComputableInPolyTime (fun x : List Bool => x.length + κ) encBits encUnary := by
    fun_prop
  exact ⟨{
    addressBits := fun x => (layoutOf k State (x.length + κ)).addressBits D.pairs.length
    variableBits := fun x => (layoutOf k State (x.length + κ)).variableBits D.pairs.length
    clause := fun p => (layoutOf k State (p.1.length + κ)).clauseAt D (p.1[·]?) p.2
    slack := c + c'
    addressBits_polyTime :=
      Layout.computableInPolyTime_addressBits k (stWidth State) D.pairs.length hlen
    variableBits_polyTime :=
      Layout.computableInPolyTime_variableBits k (stWidth State) D.pairs.length hlen
    clause_polyTime := Layout.computableInPolyTime_clauseAt k (stWidth State) D
      (κ := fun x => x.length + κ) hlen
    length_clause := fun x i => Layout.length_clauseAt _ _ _ i
    clause_lt := fun x i l hl => Layout.lt_of_mem_clauseAt _ _ _ (hfits _) hl
    addressBits_le := fun x => (hc x.length).trans (by omega)
    variableBits_le := fun x => (hc' x.length).trans (by omega)
    mem_iff := fun x => by
      obtain ⟨hrun, hmem⟩ := hdec x
      rw [hmem]
      change ntm.Accepts x ↔
        (Layout.formula (layoutOf k State (x.length + κ)) D (x[·]?)).Satisfiable
      rw [Layout.satisfiable_formula_iff _ _ _ (hfits _)]
      exact (Layout.sat_iff_accepts hs hrun (htime x.length)).symm }⟩

end Cslib.Complexity.CookLevin.Quasilinear
