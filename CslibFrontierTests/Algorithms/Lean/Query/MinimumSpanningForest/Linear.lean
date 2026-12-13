/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.Boruvka
import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.Ties
import Mathlib.Tactic.FinCases

/-!
# Tests: minimum spanning forests with a linear number of comparisons

Algorithm 2 (`Cslib.Query.linearMsf`) on a multigraph with a self-loop, a pair of parallel edges, a
triangle and a second component, with concrete distinct weights; and Theorem 4.1
(`Cslib.Query.exists_msf_program_countQueries_le`) instantiated on it; and the tie-breaking
variant `Cslib.Query.linearMsfTies` on the same multigraph with all weights equal.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Algorithms.Query.MinimumSpanningForest.Linear

open Cslib Query Multigraph Finset

/-- Edge `0` is a self-loop at `0`; edges `1` and `2` are parallel edges joining `0` and `1`;
edge `3` joins `1` and `2`, and edge `4` joins `0` and `2`; edge `5` joins `3` and `4`, a second
component. The weight of edge `i` is `i`, so the self-loop is the lightest edge. -/
private def multi : Fin 6 → Sym2 (Fin 5)
  | 0 => s(0, 0)
  | 1 => s(0, 1)
  | 2 => s(0, 1)
  | 3 => s(1, 2)
  | 4 => s(0, 2)
  | 5 => s(3, 4)

private abbrev weight : Fin 6 → ℕ := Fin.val

/-- The lightest edge leaving the vertex set `P` is in the minimum spanning forest. -/
private theorem mem_msf_of_cut {W : Type} [LinearOrder W] (w : Fin 6 → W)
    (P : Finset (Fin 5)) (e : Fin 6)
    (hcut : e ∈ edgeCut multi P) (hmin : ∀ f ∈ edgeCut multi P, w e ≤ w f) :
    e ∈ msf multi w univ := by
  refine mem_msf_of_mem_edgeCut (P := (P : Set (Fin 5))) w (mem_univ _) ?_ ?_ <;>
    rw [← coe_edgeCut_eq_toGraph_edgeCut]
  · exact hcut
  · exact fun f _ hf => hmin f hf

/-- Any edge-weight function ordering `1 < 2`, `1 < 4`, `3 < 4` and minimizing `1, 3, 5` on cuts
`{0}, {2}, {3}` yields `{1, 3, 5}` as the minimum spanning forest of `multi`. -/
private theorem msf_multi_of_order {W : Type} [LinearOrder W] (w : Fin 6 → W)
    (h12 : w 1 < w 2) (h14 : w 1 < w 4) (h34 : w 3 < w 4)
    (hc1 : ∀ f ∈ edgeCut multi {0}, w 1 ≤ w f) (hc3 : ∀ f ∈ edgeCut multi {2}, w 3 ≤ w f)
    (hc5 : ∀ f ∈ edgeCut multi {3}, w 5 ≤ w f) :
    msf multi w univ = {1, 3, 5} := by
  have h01 : Joins multi {f | f ∈ (univ : Finset (Fin 6)) ∧ w f < w 2} 0 1 := by
    refine Joins.of_mem (e := 1) ?_ rfl
    exact ⟨mem_univ _, h12⟩
  have h02 : Joins multi {f | f ∈ (univ : Finset (Fin 6)) ∧ w f < w 4} 0 2 := by
    refine (Joins.of_mem (ends := multi) (e := 1) ?_ rfl).trans (Joins.of_mem (e := 3) ?_ rfl)
    · exact ⟨mem_univ _, h14⟩
    · exact ⟨mem_univ _, h34⟩
  ext e
  fin_cases e
  · simpa using notMem_msf_of_isDiag (S := univ) w (e := (0 : Fin 6)) (by decide)
  · simpa using mem_msf_of_cut w {0} 1 (by decide) hc1
  · simpa using notMem_msf_of_joins (ends := multi) (S := univ) (e := 2) w
      (by rintro f ⟨hf, -⟩; exact hf) (by rintro f ⟨-, hf⟩; exact hf) rfl h01
  · simpa using mem_msf_of_cut w {2} 3 (by decide) hc3
  · simpa using notMem_msf_of_joins (ends := multi) (S := univ) (e := 4) w
      (by rintro f ⟨hf, -⟩; exact hf) (by rintro f ⟨-, hf⟩; exact hf) rfl h02
  · simpa using mem_msf_of_cut w {3} 5 (by decide) hc5

/-- The minimum spanning forest drops the self-loop, the heavier parallel edge and the heaviest
edge of the triangle, and keeps the edge of the second component. -/
private theorem msf_multi : msf multi weight univ = {1, 3, 5} :=
  msf_multi_of_order weight (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Algorithm 2, run against the comparison oracle of the weights, returns the minimum spanning
forest `{1, 3, 5}`. -/
example : (linearMsf linearMsfSteps multi univ).eval (LEQuery.keyOracle weight) = {1, 3, 5} := by
  rw [eval_linearMsf _ Fin.val_injective, msf_multi]

/-- **Theorem 4.1 on the instance**: some comparison program computes the minimum spanning forest
of the multigraph for every assignment of distinct weights, with at most `6 C` comparisons; for
the weights above it returns `{1, 3, 5}`. -/
example : ∃ C : ℕ, ∃ p : FreeM (LEQuery (Fin 6)) (Finset (Fin 6)),
    p.eval (LEQuery.keyOracle weight) = {1, 3, 5} ∧
      p.countQueries (LEQuery.keyOracle weight) ≤ C * 6 := by
  obtain ⟨C, hC⟩ := exists_msf_program_countQueries_le
  obtain ⟨p, hp⟩ := hC multi univ
  obtain ⟨heval, hcount⟩ := hp weight Fin.val_injective
  exact ⟨C, p, heval.trans msf_multi, by simpa using hcount⟩

/-- On the empty edge set, Algorithm 2 makes no comparison: the Borůvka steps have nothing to
scan, and no edge remains. -/
example : (linearMsf linearMsfSteps multi ∅).countQueries (LEQuery.keyOracle weight) = 0 := by
  obtain ⟨D, hD⟩ := countQueries_linearMsf_le
  have := hD multi ∅ weight Fin.val_injective
  simp only [card_empty, Nat.cast_zero, mul_zero] at this
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast this)

/-! ### Borůvka steps on self-loops and empty edge sets -/

/-- A self-loop is never selected: on the self-loop alone, a Borůvka step selects nothing. -/
example : (boruvkaStep multi {0}).eval (LEQuery.keyOracle weight) = ∅ := by
  refine subset_empty.1 fun e he => ?_
  have hmsf := boruvkaStep_subset_msf multi {0} weight he
  have he0 : e = 0 := mem_singleton.1 (msf_subset weight hmsf)
  subst he0
  exact absurd hmsf (notMem_msf_of_isDiag weight (by decide))

/-- On the empty edge set a Borůvka step makes zero comparisons against every oracle. -/
example (oracle : {ι : Type} → LEQuery (Fin 6) ι → ι) :
    (boruvkaStep multi ∅).countQueries oracle = 0 :=
  Nat.le_zero.1 (countQueries_boruvkaStep_le multi ∅ oracle)

/-! ### Tied weights -/

/-- All weights equal: ties are broken by edge index. -/
private def flat : Fin 6 → ℕ := fun _ => 0

/-- The tie-broken weights `e ↦ (0, e)` order the edges by index. -/
private def flatKey : Fin 6 → Lex (ℕ × Fin 6) := fun e => toLex (flat e, e)

/-- With all weights equal, `linearMsfTies` keeps one of the two parallel edges and drops the
self-loop and an edge of the triangle: the minimum spanning forest for the tie-broken weights. -/
example : (linearMsfTies multi univ).eval (LEQuery.keyOracle flat) = {1, 3, 5} := by
  rw [eval_linearMsfTies]
  exact msf_multi_of_order flatKey (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

end CslibFrontierTests.Algorithms.Query.MinimumSpanningForest.Linear
