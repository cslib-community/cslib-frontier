/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Problems.StronglyConnected
import CslibFrontier.Computability.Complexity.Classes.LogSpace.TruthTableClosure
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.UnaryHeader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.LogSpace

/-!
# Strong connectivity in nondeterministic logarithmic space

A digraph `G` on `n` vertices is strongly connected iff every ordered pair `(p / n, p % n)` with
`p < n * n` has a directed path in `G` (for `n = 0`, the `0` queries hold vacuously). This gives a
logspace conjunctive truth-table reduction from `Cslib.Complexity.StronglyConnected` (on
`Cslib.Complexity.encDigraph`) to `Cslib.Complexity.STCON` (on `Cslib.Complexity.encSTCON`).
Combining it with `Cslib.Complexity.LogSpaceCTTReducible.mem_NL` and
`Cslib.Complexity.STCON.mem_NL` yields a halting nondeterministic logarithmic-space decider for
`StronglyConnected`.

## Main results

* `Cslib.Complexity.StronglyConnected.exists_decidesInLogSpace`: one nondeterministic machine
  decides `StronglyConnected` in logarithmic space, every branch halting.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Exercise 4.4][AroraBarak09]
* [M. Sipser, *Introduction to the Theory of Computation*, Example 8.19][Sipser2013]
-/

public section

namespace Cslib.Complexity.StronglyConnected

open _root_.Turing.MultiTapeTM

/-- Fallback single-vertex instance for out-of-range query indices (including `G.n = 0`). -/
private def dummySTCON : STCONInstance where
  n := 1
  adj _ _ := false
  s := 0
  t := 0

/-- The `p`-th reachability query on `G`: asks whether `p / G.n` reaches `p % G.n` in `G`. -/
private def pairQuery (G : DigraphInstance) (p : ℕ) : STCONInstance :=
  if hp : p < G.n * G.n then
    { n := G.n
      adj := G.adj
      s := ⟨p / G.n, Nat.div_lt_of_lt_mul hp⟩
      t := ⟨p % G.n, Nat.mod_lt p (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hp)⟩ }
  else
    dummySTCON

private theorem logSpaceCTTReducible_STCON :
    LogSpaceCTTReducible encDigraph encSTCON StronglyConnected STCON := by
  have hraw : ComputableInLogSpace DigraphInstance.encode encDigraph encBits := .of_eq fun _ => rfl
  obtain ⟨hn, hmat⟩ := computableInLogSpace_splitUnary hraw fun _ => rfl
  have hq : ComputableInLogSpace (fun x : DigraphInstance × ℕ => pairQuery x.1 x.2)
      (encProd encDigraph encUnary) encSTCON := by
    have hnp := hn.comp' (.fst encDigraph encUnary)
    have hmatp := hmat.comp' (.fst encDigraph encUnary)
    have hword : ComputableInLogSpace (fun x : DigraphInstance × ℕ =>
        if x.2 < x.1.n * x.1.n then
          List.replicate x.1.n true ++ ([false] ++
            (List.replicate (x.2 / x.1.n) true ++ ([false] ++
              (List.replicate (x.2 % x.1.n) true ++ ([false] ++ adjacencyMatrix x.1.adj)))))
        else dummySTCON.encode) (encProd encDigraph encUnary) encBits := by logspace
    refine hword.congr fun ⟨G, p⟩ => ?_
    by_cases hlt : p < G.n * G.n <;>
      simp [pairQuery, hlt, STCONInstance.encode, STCONInstance.matrix]
  refine ⟨fun G => G.n * G.n, fun x => pairQuery x.1 x.2, ⟨hn.unaryMul hn, hq⟩, fun G => ?_⟩
  constructor
  · intro hG p hp
    simp only [pairQuery, hp, ↓reduceDIte, mem_STCON]
    exact hG _ _
  · intro hall a b
    have hp : a.val * G.n + b.val < G.n * G.n := by
      rw [Nat.mul_comm]
      exact Nat.mul_add_lt_mul_of_lt_of_lt a.isLt b.isLt
    have h := hall (a.val * G.n + b.val) hp
    simp only [pairQuery, hp, ↓reduceDIte, mem_STCON] at h
    have hdiv : (a.val * G.n + b.val) / G.n = a.val := Nat.mul_add_div_fin a.val b
    have hmod : (a.val * G.n + b.val) % G.n = b.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
    have hs : (⟨(a.val * G.n + b.val) / G.n, Nat.div_lt_of_lt_mul hp⟩ : Fin G.n) = a :=
      Fin.ext hdiv
    have ht : (⟨(a.val * G.n + b.val) % G.n,
        Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hp)⟩ : Fin G.n) = b :=
      Fin.ext hmod
    rw [hs, ht] at h
    exact h

/-- **Strong connectivity in nondeterministic logarithmic space**: one finite-state
nondeterministic machine decides `StronglyConnected` on the encoding `encDigraph` within space
`c * (Nat.log2 n + 1)` on encodings of length `n`, every branch halting. -/
theorem exists_decidesInLogSpace :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (ntm : _root_.Turing.MultiTapeNTM k Bool State)
      (c : ℕ), ntm.DecidesInSpace encDigraph StronglyConnected
        fun G => c * (Nat.log2 (encDigraph G).length + 1) :=
  logSpaceCTTReducible_STCON.mem_NL STCON.mem_NL

end Cslib.Complexity.StronglyConnected
