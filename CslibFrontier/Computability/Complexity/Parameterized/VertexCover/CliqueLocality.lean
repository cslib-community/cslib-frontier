/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.VertexCover.Locality
import CslibFrontier.Foundations.Analysis.Asymptotics.PowerAbsorption
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# `(n − k)`-Clique in a local AC⁰ class

For graphs on `n` vertices given by their `m = n.choose 2` edge bits and `k = (log n) ^ C`,
`(n − k)`-Clique has AC⁰ circuits of size `m ^ (1 + ε_d)` with `ε_d → 0` in the depth `d`, with a
single oracle gate of fan-in `O((log n) ^ (4 C))`: this is the upper half of the locality barrier
for the frontier of this problem
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Proposition 50 (E1O), p. 70:33] (ITCS 2020
numbering). As in the source's proof, a graph has a clique of `n − k` vertices exactly when its
complement has a vertex cover of `k` vertices, so the circuits are those of
`Cslib.Complexity.VertexCover.localAC0Class_edgeWords` on the negated edge bits.

## Main definitions

* `Cslib.Complexity.VertexCover.largeCliqueWords`: `(n − k)`-Clique on edge words.

## Main results

* `Cslib.Complexity.VertexCover.mem_largeCliqueWords_iff`: general membership equivalence off
  triangular lengths.
* `Cslib.Complexity.VertexCover.ofFn_mem_largeCliqueWords_iff`: membership of an edge word.
* `Cslib.Complexity.VertexCover.localAC0Class_largeCliqueWords`: `(n − (Nat.log 2 n) ^ C)`-Clique is
  in `[1, (log₂ n) ^ (4 C), 1]–AC⁰_d[m ^ (1 + o(1))]` for every `d ≥ 48 C + 22`.

## References

* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, R. Santhanam, *Beyond Natural
  Proofs: Hardness Magnification and Locality*][ChenHiraharaOliveiraPichRajgopalSanthanam2020]
-/

public section

namespace Cslib.Complexity.VertexCover

open Filter Finset Cslib.Circuits.Boolean Cslib.BitString.Graph

/-- **`(n − k)`-Clique on edge words**: the words whose bitwise negation, the edge word of the
complement graph, is in `k`-Vertex-Cover. By `ofFn_mem_largeCliqueWords_iff`, a word of edge bits
of a graph on `n` vertices belongs to it exactly when the graph has a clique of at least `n − k n`
vertices. -/
@[expose] def largeCliqueWords (k : ℕ → ℕ) : Language Bool :=
  ({w | w.map (!·) ∈ edgeWords k} : Set (List Bool))

/-- General membership characterization of `largeCliqueWords`, holding at arbitrary (including
non-triangular) word lengths. -/
@[simp] theorem mem_largeCliqueWords_iff (k : ℕ → ℕ) (w : List Bool) :
    w ∈ largeCliqueWords k ↔ w.map (!·) ∈ edgeWords k :=
  Iff.rfl

private theorem exists_isClique_iff_exists_isVertexCover_compl {n : ℕ} (G : SimpleGraph (Fin n))
    (κ : ℕ) : (∃ T : Finset (Fin n), n - κ ≤ #T ∧ G.IsClique T) ↔
      ∃ S : Finset (Fin n), #S ≤ κ ∧ Gᶜ.IsVertexCover S := by
  constructor
  · rintro ⟨T, hT, h⟩
    refine ⟨Tᶜ, by rw [card_compl, Fintype.card_fin]; omega, ?_⟩
    rw [coe_compl, SimpleGraph.isVertexCover_compl, SimpleGraph.isIndepSet_compl]
    exact h
  · rintro ⟨S, hS, h⟩
    refine ⟨Sᶜ, by rw [card_compl, Fintype.card_fin]; omega, ?_⟩
    rwa [← SimpleGraph.isIndepSet_compl, ← SimpleGraph.isVertexCover_compl, coe_compl, compl_compl]

/-- The word of a graph on `n` vertices is in `(n − k)`-Clique exactly when the graph has a clique
of at least `n − k n` vertices. -/
theorem ofFn_mem_largeCliqueWords_iff (k : ℕ → ℕ) {n : ℕ} (x : BitString (edgeCount n)) :
    List.ofFn x ∈ largeCliqueWords k ↔
      ∃ T : Finset (Fin n), n - k n ≤ T.card ∧ (BitString.Graph.graph x).IsClique T := by
  change (List.ofFn x).map (!·) ∈ edgeWords k ↔ _
  rw [List.map_ofFn]
  refine (ofFn_mem_edgeWords_iff k fun i => !x i).trans ?_
  rw [graph_not]
  exact (exists_isClique_iff_exists_isVertexCover_compl _ _).symm

/-- **Proposition 50 (E1O)**
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Section 5.1.5, p. 70:33]. For natural `C`,
`k = (Nat.log 2 n) ^ C`, and every depth `d ≥ 48 C + 22`, `(n − k)`-Clique on
`m = n.choose 2` edge bits is in the local AC⁰ class with at most one oracle gate, of fan-in at
most `(Nat.log 2 n) ^ (4 C)`, where `n` is
recovered from `m` as `√(2 m) + 1`, and at most `m ^ (1 + o(1))` gates. The source's bound
`m ^ (1 + ε_d)` with `ε_d → 0` holds here with one size bound for all these depths. The depth counts
every gate, negations included. The circuits are nonuniform, and no complexity bound on the oracle
is claimed. -/
theorem localAC0Class_largeCliqueWords {C d : ℕ} (hd : 48 * C + 22 ≤ d) :
    ∃ S : ℕ → ℕ, (∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, (S m : ℝ) ≤ (m : ℝ) ^ (1 + ε)) ∧
      LocalAC0Class d (fun _ => 1) (fun m => Nat.log 2 (Nat.sqrt (2 * m) + 1) ^ (4 * C))
        (fun _ => 1) S (largeCliqueWords fun n => Nat.log 2 n ^ C)
        (largeCliqueWords fun n => Nat.log 2 n ^ C)ᶜ := by
  obtain ⟨S, hS, h⟩ := localAC0Class_edgeWords (C := C)
  refine ⟨fun m => S m + m, fun ε hε => ?_,
    h.preimage_map_not.mono_depth (show 48 * C + 21 + 1 ≤ d by omega)⟩
  filter_upwards [hS _ (half_pos hε), eventually_gt_atTop 0,
    Cslib.eventually_mul_rpow_le_rpow (show 1 + ε / 2 < 1 + ε by linarith) 2]
    with m hm hm0 hdom
  have hle : (m : ℝ) ≤ (m : ℝ) ^ (1 + ε / 2) := by
    conv_lhs => rw [← Real.rpow_one m]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm0) (by linarith)
  rw [Nat.cast_add]
  linarith

end Cslib.Complexity.VertexCover
