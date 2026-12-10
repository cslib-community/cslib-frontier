/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Reduction.LogSpaceTruthTable
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Closure
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Complement
import CslibFrontier.Computability.Complexity.Classes.LogSpace.ReachabilityClosure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Tactic.LogSpace

/-!
# Closure of `NL` under logspace disjunctive and conjunctive truth-table reductions

This module proves that `NL` is closed under logspace disjunctive (`LogSpaceDTTReducible`) and
conjunctive (`LogSpaceCTTReducible`) truth-table reductions, by reducing disjunctive queries to
polynomial-domain reachability (`Cslib.Complexity.reflTransGen_mem_NL`).

For a disjunctive reduction from `A` to `B ∈ NL` with query count `r` and query generator `q`, we
define a directed graph on `{0, …, r a + 1}` with source `0`, sink `1`, an unconditional edge
`0 → i + 2` for every query index `i < r a`, and an edge `i + 2 → 1` precisely when `q (a, i) ∈ B`.
The edge predicate lies in `NL` by `L_subset_NL`, `LogSpaceReducible.mem_NL`, `inter_mem_NL`, and
`union_mem_NL`, and `1` is reachable from `0` if and only if some `i < r a` satisfies
`q (a, i) ∈ B`; `reflTransGen_mem_NL` then places `A` in `NL`.

Closure under conjunctive reductions follows immediately by De Morgan duality
(`logSpaceDTTReducible_iff_logSpaceCTTReducible_compl`) and the Immerman–Szelepcsényi theorem
(`compl_mem_NL`).

## Main results

* `Cslib.Complexity.LogSpaceDTTReducible.mem_NL`: `NL` is closed under logspace disjunctive
  truth-table reductions.
* `Cslib.Complexity.LogSpaceCTTReducible.mem_NL`: `NL` is closed under logspace conjunctive
  truth-table reductions.

## References

* [R. E. Ladner, N. A. Lynch, A. L. Selman, *A comparison of polynomial time
  reducibilities*][LadnerLynchSelman1975]
* [M. Sipser, *Introduction to the Theory of Computation*, Sections 8.5 and 8.6][Sipser2013]
* [N. Immerman, *Nondeterministic Space Is Closed under Complementation*][Immerman1988]
* [R. Szelepcsényi, *The Method of Forcing for Nondeterministic Automata*][Szelepcsenyi1987]
-/

public section

namespace Cslib.Complexity

open _root_.Turing.MultiTapeTM

variable {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}

/-- **`NL` is closed under logspace disjunctive truth-table reductions**: a polynomial-length
disjunction of logspace-generated queries to `B ∈ NL` reduces to polynomial-domain reachability
(`reflTransGen_mem_NL`) from `0` to `1` through query vertices `2, …, r a + 1`. -/
theorem LogSpaceDTTReducible.mem_NL (h : LogSpaceDTTReducible encA encB A B) (hB : B ∈ NL encB) :
    A ∈ NL encA := by
  obtain ⟨r, q, ⟨hr, hq⟩, hA⟩ := h
  let encE := encProd encA (encProd encUnary encUnary)
  have hE₁ : {p : α × ℕ × ℕ | p.2.1 = 0 ∧ 2 ≤ p.2.2} ∈ NL encE :=
    L_subset_NL ⟨fun p => decide (p.2.1 = 0) && decide (2 ≤ p.2.2), by logspace, fun _ => by simp⟩
  have hE₂ : {p : α × ℕ × ℕ | 2 ≤ p.2.1 ∧ p.2.2 = 1} ∈ NL encE :=
    L_subset_NL ⟨fun p => decide (2 ≤ p.2.1) && decide (p.2.2 = 1), by logspace, fun _ => by simp⟩
  have hE₃ : {p : α × ℕ × ℕ | q (p.1, p.2.1 - 2) ∈ B} ∈ NL encE :=
    LogSpaceReducible.mem_NL ⟨fun p => q (p.1, p.2.1 - 2), by logspace, fun _ => Iff.rfl⟩ hB
  have hreach := reflTransGen_mem_NL (N := fun a => r a + 2) (s := fun _ => 0) (t := fun _ => 1)
    (by logspace) (.const 0) (.const 1) (union_mem_NL hE₁ (inter_mem_NL hE₂ hE₃))
  convert hreach using 1
  ext a
  rw [hA a]
  refine ⟨fun ⟨i, hi, hqi⟩ => ⟨by omega, by omega, ?_⟩, fun ⟨_, _, hpath⟩ => ?_⟩
  · exact (Relation.ReflTransGen.single (b := i + 2)
        ⟨by omega, by omega, .inl ⟨rfl, Nat.le_add_left 2 i⟩⟩).tail
      ⟨by omega, by omega, .inr ⟨⟨Nat.le_add_left 2 i, rfl⟩,
        by simpa only [Set.mem_ofPred_eq, Nat.add_sub_cancel] using hqi⟩⟩
  · rcases Relation.ReflTransGen.cases_tail hpath with h01 | ⟨y, _, hyN, _, hmem⟩
    · omega
    · simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq] at hmem
      rcases hmem with ⟨_, h1⟩ | ⟨⟨hy2, _⟩, hqB⟩
      · omega
      · exact ⟨y - 2, by omega, hqB⟩

/-- **`NL` is closed under logspace conjunctive truth-table reductions**, by De Morgan duality
with `LogSpaceDTTReducible.mem_NL` and the Immerman–Szelepcsényi theorem (`compl_mem_NL`). -/
theorem LogSpaceCTTReducible.mem_NL (h : LogSpaceCTTReducible encA encB A B) (hB : B ∈ NL encB) :
    A ∈ NL encA := by
  have hdtt : LogSpaceDTTReducible encA encB Aᶜ Bᶜ :=
    logSpaceDTTReducible_iff_logSpaceCTTReducible_compl.mpr (by rwa [compl_compl, compl_compl])
  exact compl_mem_NL_iff.mp (hdtt.mem_NL (compl_mem_NL hB))

end Cslib.Complexity
