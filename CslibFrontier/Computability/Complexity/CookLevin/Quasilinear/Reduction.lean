/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Satisfiable
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Clause
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Structure
public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Succinct
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.PolyTime
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Size
public import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Foundations.Data.List.GetD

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

The formula is that of `Cslib.Complexity.CookLevin.Quasilinear.Layout`: its clauses are the
clauses of the gates of all constraints, numbered by `Layout.clauseAt`, and it is satisfiable
exactly when all constraints can be met, which is when the machine accepts
(`Layout.sat_iff_accepts`).

## Main results

* `Cslib.Complexity.CookLevin.Quasilinear.exists_polySuccinctReduction`.

## References

* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014], Fact 3.1 (p. 8 of the
  version of July 31, 2012).
-/

namespace Cslib.Complexity.CookLevin.Quasilinear

open Turing Turing.MultiTapeTM Cslib.Logic.PL

namespace Layout

variable (Λ : Layout) (D : MachineData) (x : List Bool)

/-- The formula of a layout: its first `2 ^ addressBits` clauses. -/
private def formula : CNF ℕ := (List.range (2 ^ Λ.addressBits D.pairs.length)).map (Λ.clauseAt D x)

/-- Every clause of a gate has three literals. -/
private theorem length_clause (g : Gate) (s : ℕ) : (g.clause s).length = 3 := by
  unfold Gate.clause
  split_ifs <;> rfl

/-- Every clause of the formula has three literals. -/
private theorem length_clauseAt (i : ℕ) : (Λ.clauseAt D x i).length = 3 := by
  unfold clauseAt
  split_ifs
  · exact length_clause _ _
  · rfl

/-- The tautology is satisfied by every assignment. -/
private theorem eval_tautClause (σ : ℕ → Bool) : Clause.eval σ tautClause = true := by
  cases h : σ 0 <;> simp [tautClause, Clause.eval, Literal.eval, h]

/-- A constraint has at most `G` gates. -/
private theorem length_famGates_le (hD : D.Fits Λ) (fam : Family) (inst : ℕ) :
    (Λ.famGates D x fam inst).length ≤ Λ.G D.pairs.length := by
  unfold famGates G
  rw [List.length_append]
  have := Λ.length_famDefs_le D x hD fam inst
  have := Λ.length_famCons_le D x fam inst
  omega

/-- Clause `((fam · MAXI + inst) · G + j) · 4 + s` is slot `s` of gate `j` of a constraint. -/
private theorem clauseAt_index (hD : D.Fits Λ) {fam : Family} {inst j s : ℕ}
    (hinst : inst < Λ.count fam) (hj : j < (Λ.famGates D x fam inst).length) (hs : s < 4) :
    Λ.clauseAt D x (((fam.index * Λ.MAXI + inst) * Λ.G D.pairs.length + j) * 4 + s) =
      ((Λ.famGates D x fam inst).getD j default).clause s := by
  have hjG : j < Λ.G D.pairs.length := lt_of_lt_of_le hj (Λ.length_famGates_le D x hD _ _)
  have hM := Λ.count_le_MAXI fam
  have h4 := And.intro
      (Nat.mul_add_div_of_lt ((fam.index * Λ.MAXI + inst) * Λ.G D.pairs.length + j) hs)
      (Nat.mul_add_mod_of_lt (a := (fam.index * Λ.MAXI + inst) * Λ.G D.pairs.length + j) hs)
  have hG := And.intro (Nat.mul_add_div_of_lt (fam.index * Λ.MAXI + inst) hjG)
      (Nat.mul_add_mod_of_lt (a := fam.index * Λ.MAXI + inst) hjG)
  have hI := And.intro (Nat.mul_add_div_of_lt fam.index (show inst < Λ.MAXI by omega))
      (Nat.mul_add_mod_of_lt (a := fam.index) (show inst < Λ.MAXI by omega))
  unfold clauseAt
  rw [h4.1, h4.2, hG.1, hG.2, hI.1, hI.2, countAt_index, famGatesAt_index,
    ite_eq_left ⟨hinst, hj⟩]

/-- The number of the clause of slot `s` of gate `j` of a constraint is in range. -/
private theorem index_lt {fam : Family} {inst j s : ℕ}
    (hinst : inst < Λ.count fam) (hj : j < Λ.G D.pairs.length) (hs : s < 4) :
    ((fam.index * Λ.MAXI + inst) * Λ.G D.pairs.length + j) * 4 + s <
      2 ^ Λ.addressBits D.pairs.length := by
  have hM := Λ.count_le_MAXI fam
  have h1 : fam.index * Λ.MAXI + inst < 9 * Λ.MAXI :=
    (congrArg (· + inst) (Nat.mul_comm _ _)).trans_lt
      (Nat.mul_add_lt_mul_of_lt_of_lt fam.index_lt (by omega))
  have h2 : (fam.index * Λ.MAXI + inst) * Λ.G D.pairs.length + j <
      9 * Λ.MAXI * Λ.G D.pairs.length :=
    (congrArg (· + j) (Nat.mul_comm _ _)).trans_lt (Nat.mul_add_lt_mul_of_lt_of_lt h1 hj)
  have h3 := Nat.mul_add_lt_mul_of_lt_of_lt h2 hs
  have h4 := Λ.le_two_pow_addressBits D.pairs.length
  have : 9 * Λ.MAXI * Λ.G D.pairs.length * 4 = 36 * Λ.MAXI * Λ.G D.pairs.length := by ring
  omega

/-- **The formula is satisfiable exactly when all constraints can be met.** -/
private theorem satisfiable_formula_iff (hD : D.Fits Λ) :
    (Λ.formula D x).Satisfiable ↔ ∃ σ : ℕ → Bool, Λ.Sat D x σ := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, fun fam inst hinst g hg => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    rw [← Gate.forall_clause_iff]
    intro s hs
    rw [formula, CNF.eval_map_eq_true_iff] at hσ
    have := hσ _ (List.mem_range.2 (Λ.index_lt D hinst
      (lt_of_lt_of_le hj (Λ.length_famGates_le D x hD _ _)) hs))
    rwa [Λ.clauseAt_index D x hD hinst hj hs, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.getD_some] at this
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    rw [formula, CNF.eval_map_eq_true_iff]
    intro i _
    unfold clauseAt
    split_ifs with hc
    · obtain ⟨hinst, hj⟩ := hc
      obtain ⟨fam, hfam⟩ := Family.exists_index_eq (Λ.lt_nine_of_lt_countAt hinst)
      rw [← hfam, countAt_index] at hinst
      rw [← hfam, famGatesAt_index] at hj ⊢
      have hg := hσ _ _ hinst _ (List.getD_mem default hj)
      exact (Gate.forall_clause_iff σ _).2 hg _ (Nat.mod_lt _ (by omega))
    · exact eval_tautClause σ

/-- The variables of the clauses of a gate are among its output and arguments. -/
private theorem fst_mem_clause {g : Gate} {s : ℕ} {l : ℕ × Bool} (hl : l ∈ g.clause s) :
    l.1 = g.out ∨ l.1 = g.a ∨ l.1 = g.b ∨ l.1 = g.c := by
  unfold Gate.clause at hl
  dsimp only at hl
  split_ifs at hl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    rcases hl with rfl | rfl | rfl <;> simp

/-- The variables of the formula are below `2 ^ variableBits`. -/
private theorem lt_of_mem_clauseAt (hD : D.Fits Λ) {i : ℕ} {l : ℕ × Bool}
    (hl : l ∈ Λ.clauseAt D x i) : l.1 < 2 ^ Λ.variableBits D.pairs.length := by
  have hbound := Λ.lt_two_pow_variableBits D.pairs.length
  unfold clauseAt at hl
  split_ifs at hl with hc
  · obtain ⟨hinst, hj⟩ := hc
    obtain ⟨fam, hfam⟩ := Family.exists_index_eq (Λ.lt_nine_of_lt_countAt hinst)
    rw [← hfam, countAt_index] at hinst
    rw [← hfam, famGatesAt_index] at hj hl
    have hv := Λ.vars_famGates_lt D x hD hinst (List.getD_mem default hj)
    generalize (Λ.famGates D x fam (i / 4 / Λ.G D.pairs.length % Λ.MAXI)).getD
      (i / 4 % Λ.G D.pairs.length) default = g at hv hl
    rcases fst_mem_clause hl with h | h | h | h <;> rw [h] <;> omega
  · simp only [tautClause, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> dsimp only <;> omega

end Layout

/-- **Every problem in nondeterministic time `O(2 ^ n)` has a quasilinear succinct reduction to
3-SAT with a polynomial-time clause function**, a step toward [Williams2014], Fact 3.1. Fact 3.1
outputs a circuit whose size and input bounds have a constant fixed before the problem; here no
circuit is output, and the polynomial of the clause function and the additive `slack` of the
numbers of bits depend on `H` (see `PolySuccinctReduction`). The circuit-output form remains
open under #889. -/
public theorem exists_polySuccinctReduction {H : Set (List Bool)}
    (hH : H ∈ Complexity.NTIME encBits fun n => 2 ^ n) : Nonempty (PolySuccinctReduction H) := by
  obtain ⟨c₁, c₂, k, State, hfin, ntm, hdec⟩ := hH
  let _ : Fintype State := Fintype.ofFinite State
  set κ := c₁ + c₂ with hκ
  set D := machineData ntm with hD
  obtain ⟨c, hc⟩ := Layout.exists_addressBits_le k (stWidth State) κ D.pairs.length
  obtain ⟨c', hc'⟩ := Layout.exists_variableBits_le k (stWidth State) κ D.pairs.length
  have hfits : ∀ n, D.Fits (layoutOf k State κ n) := fun n => machineData_fits ntm κ n
  have htime : ∀ n, c₁ * 2 ^ n + c₂ < (layoutOf k State κ n).N := by
    intro n
    change c₁ * 2 ^ n + c₂ < 2 ^ (n + κ + 1)
    have h1 : κ + 2 ≤ 2 ^ (κ + 1) := by
      have := Nat.lt_two_pow_self (n := κ + 1)
      omega
    have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
    have : 2 ^ n * (κ + 2) ≤ 2 ^ n * 2 ^ (κ + 1) := Nat.mul_le_mul_left _ h1
    rw [Nat.pow_succ] at this
    nlinarith
  exact ⟨{
    addressBits := fun x => (layoutOf k State κ x.length).addressBits D.pairs.length
    variableBits := fun x => (layoutOf k State κ x.length).variableBits D.pairs.length
    clause := fun p => (layoutOf k State κ p.1.length).clauseAt D p.1 p.2
    slack := c + c'
    addressBits_polyTime :=
      Layout.computableInPolyTime_addressBits k (stWidth State) κ D.pairs.length
    variableBits_polyTime :=
      Layout.computableInPolyTime_variableBits k (stWidth State) κ D.pairs.length
    clause_polyTime := Layout.computableInPolyTime_clauseAt k (stWidth State) κ D
    length_clause := fun x i => Layout.length_clauseAt _ _ _ i
    clause_lt := fun x i l hl => Layout.lt_of_mem_clauseAt _ _ _ (hfits _) hl
    addressBits_le := fun x => (hc x.length).trans (by omega)
    variableBits_le := fun x => (hc' x.length).trans (by omega)
    mem_iff := fun x => by
      obtain ⟨hrun, hmem⟩ := hdec x
      rw [hmem]
      change ntm.Accepts x ↔ (Layout.formula (layoutOf k State κ x.length) D x).Satisfiable
      rw [Layout.satisfiable_formula_iff _ _ _ (hfits _)]
      exact (Layout.sat_iff_accepts hrun (htime x.length)).symm }⟩

end Cslib.Complexity.CookLevin.Quasilinear
