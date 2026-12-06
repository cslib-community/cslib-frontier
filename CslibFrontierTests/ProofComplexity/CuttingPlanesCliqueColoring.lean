/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

import CslibFrontier.Logics.Propositional.CuttingPlanes.CliqueColoring
import CslibFrontier.Logics.Propositional.CuttingPlanes.Resolution

/-!
# Tests: cutting planes lower bounds for clique–colouring formulas

The clique–colouring formula with `k > r` is unsatisfiable (`CNF.not_satisfiable_cliqueColoring`),
so cutting planes refute its inequalities
(`CuttingPlanes.exists_refutableInSize_iff_not_satisfiable`). A refutation is a finite list of
inequalities, so its coefficients are bounded by some `M`. The
tests apply the monotone interpolation theorem and the lower bound to such refutations, which exist
for every `n`, so their hypotheses are satisfiable:

* on two vertices with a clique of size `2` and `1` colour, the refutation gives a monotone circuit
  separating the graphs with an edge from the `1`-colourable graphs;
* for `n ≥ 2 ^ 40` and `⌊√n⌋ < k ≤ ⌊√n⌋ + 2`, a refutation of `Clique_{n,k} ∧ Color_{n,k-1}` with
  coefficient bound `M` obeys the explicit bound;
* the asymptotic form of Corollary 7.3(2) applies to a refutation of
  `Clique_{n,⌈√n⌉+1} ∧ Color_{n,⌈√n⌉}` at every `n ≥ n₀` (the formula's variable types are indexed
  by `⌈√n⌉`, so the statement is about that formula, not a stand-in);
* at `n = 5`, the value `k = ⌈√5⌉ + 1 = 4` of the source is in the range `2 < k ≤ 4` of the
  theorems (`CuttingPlanes.ceil_sqrt_succ_mem`).
-/

namespace CslibFrontierTests.ProofComplexity.CuttingPlanesCliqueColoring

open Cslib Cslib.Circuits Cslib.Circuits.Clique Cslib.BitString.Graph Cslib.Logic.PL

/-- A finite list of inequalities has a common bound on the absolute values of its coefficients. -/
private theorem exists_abs_coeff_le {V : Type*} (ls : List (Ineq V)) :
    ∃ M : ℕ, ∀ I ∈ ls, ∀ w, |I.coeff w| ≤ M := by
  induction ls with
  | nil => exact ⟨0, by simp⟩
  | cons J ls ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨M + ∑ w ∈ J.coeff.support, (J.coeff w).natAbs, fun I hI w => ?_⟩
    rcases List.mem_cons.1 hI with rfl | hI
    · by_cases hw : w ∈ I.coeff.support
      · have h := Finset.single_le_sum (f := fun w => (I.coeff w).natAbs)
          (fun _ _ => Nat.zero_le _) hw
        rw [Int.abs_eq_natAbs]
        exact_mod_cast h.trans (Nat.le_add_left _ _)
      · rw [Finsupp.notMem_support_iff.1 hw, abs_zero]
        positivity
    · exact (hM I hI w).trans (by exact_mod_cast Nat.le_add_right _ _)

/-- **Monotone interpolation on a small instance.** A cutting planes refutation of the
clique–colouring formula on two vertices, with a clique of size `2` and `1` colour, gives a monotone
circuit that is true on the graph with the edge and false on the graph without it. The size
parameter `t` covers both of the bounds of the theorem. -/
example : ∃ (ls : List (Ineq (Fin (edgeCount 2) ⊕ (Fin 2 × Fin 2 ⊕ Fin 2 × Fin 1)))) (t : ℕ)
    (C : Circuit Monotone.signature (edgeCount 2) 1),
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
        Separates 2 1 fun x => C.eval Monotone.interpretation x 0 := by
  obtain ⟨s, ls, hls, hc, -⟩ := CuttingPlanes.exists_refutableInSize_iff_not_satisfiable.2
    (CNF.not_satisfiable_cliqueColoring (n := 2) (k := 2) (r := 1) (by norm_num))
  obtain ⟨M, hM⟩ := exists_abs_coeff_le ls
  obtain ⟨C, hsize, hC⟩ := hls.exists_separates_cliqueColoring hc hM
    (t := (Nat.clog 2 (2 * M * (2 * 2) + 1) + 1) +
      Nat.clog 2 (edgeCount 2) * (Nat.clog 2 (2 * M * edgeCount 2 + 1) + 1))
    (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  exact ⟨ls, _, C, hsize, hC⟩

/-- **The explicit bound applies to every refutation.** For `n ≥ 2 ^ 40` and
`⌊√n⌋ < k ≤ ⌊√n⌋ + 2`, the formula has a refutation, and with `M` its largest coefficient the
refutation obeys the bound. -/
example {n k : ℕ} (hn : 2 ^ 40 ≤ n) (hk : n.sqrt < k) (hk' : k ≤ n.sqrt + 2) :
    ∃ ls : List (Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin (k - 1)))),
      CuttingPlanes.IsProof (CNF.cliqueColoring n k (k - 1)).toIneqs ls ∧ Ineq.contra ∈ ls ∧
      ∃ M : ℕ, (∀ I ∈ ls, ∀ w, |I.coeff w| ≤ M) ∧
        2 ^ (n.sqrt.sqrt / 2) < 2 ^ (4 * (Nat.clog 2 (edgeCount n) *
          (Nat.clog 2 (2 * M * edgeCount n + 1) + 1)) + 2) * ls.length := by
  obtain ⟨s, ls, hls, hc, -⟩ := CuttingPlanes.exists_refutableInSize_iff_not_satisfiable.2
    (CNF.not_satisfiable_cliqueColoring (n := n) (k := k) (r := k - 1) (by omega))
  obtain ⟨M, hM⟩ := exists_abs_coeff_le ls
  exact ⟨ls, hls, hc, M, hM, hls.two_pow_lt_mul_length_of_sqrt_lt hn hk hk' hc hM⟩

/-- **Corollary 7.3(2) applies to every refutation.** For every `n ≥ n₀` the formula
`Clique_{n,⌈√n⌉+1} ∧ Color_{n,⌈√n⌉}` has a cutting planes refutation, and with `M` its largest
coefficient, at least `1`, the first bound holds for it. -/
example : ∃ c n₀ : ℕ, 0 < c ∧ ∀ n, n₀ ≤ n →
    ∃ ls : List (Ineq (Fin (edgeCount n) ⊕
        (Fin (⌈Real.sqrt n⌉₊ + 1) × Fin n ⊕ Fin n × Fin ⌈Real.sqrt n⌉₊))),
      CuttingPlanes.IsProof (CNF.cliqueColoring n (⌈Real.sqrt n⌉₊ + 1) ⌈Real.sqrt n⌉₊).toIneqs
        ls ∧ Ineq.contra ∈ ls ∧
      ∃ M : ℕ, 1 ≤ M ∧ (∀ I ∈ ls, ∀ w, |I.coeff w| ≤ M) ∧
        2 ^ (n.sqrt.sqrt / c) ≤ M ^ (c * Nat.log 2 n) * ls.length := by
  obtain ⟨c, n₀, hc, h⟩ := CuttingPlanes.IsProof.exists_two_pow_le_pow_mul_length_ceil_sqrt
  refine ⟨c, n₀, hc, fun n hn => ?_⟩
  have hk : ⌈Real.sqrt n⌉₊ < ⌈Real.sqrt n⌉₊ + 1 := Nat.lt_succ_self _
  obtain ⟨s, ls, hls, hcon, -⟩ := CuttingPlanes.exists_refutableInSize_iff_not_satisfiable.2
    (CNF.not_satisfiable_cliqueColoring (n := n) (k := ⌈Real.sqrt n⌉₊ + 1)
      (r := ⌈Real.sqrt n⌉₊) hk)
  obtain ⟨M₀, hM₀⟩ := exists_abs_coeff_le ls
  have hM : ∀ I ∈ ls, ∀ w, |I.coeff w| ≤ (max M₀ 1 : ℕ) := fun I hI w =>
    (hM₀ I hI w).trans (by exact_mod_cast le_max_left M₀ 1)
  exact ⟨ls, hls, hcon, max M₀ 1, le_max_right _ _, hM,
    (h n hn hls hcon hM).1 (le_max_right _ _)⟩

/-- At `n = 5`, which is not a square, `⌈√5⌉ = 3` and `⌊√5⌋ = 2`, so Krajíček's `k = ⌈√n⌉ + 1 = 4`
is the largest `k` in the range `2 < k ≤ 4` of the bound: the range of the theorem contains the
source's value of `k`. -/
example : (5 : ℕ).sqrt < ⌈Real.sqrt ((5 : ℕ) : ℝ)⌉₊ + 1 ∧
    ⌈Real.sqrt ((5 : ℕ) : ℝ)⌉₊ + 1 ≤ (5 : ℕ).sqrt + 2 :=
  CuttingPlanes.ceil_sqrt_succ_mem 5

end CslibFrontierTests.ProofComplexity.CuttingPlanesCliqueColoring
