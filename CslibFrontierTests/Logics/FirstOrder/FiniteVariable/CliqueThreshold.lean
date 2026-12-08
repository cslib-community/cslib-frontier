/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.CliqueThreshold
import Mathlib.Tactic.FinCases

/-!
# Tests for `Cslib.Logic.FO.FiniteVariable.CliqueThreshold`

Strict-`module` client checks exercising:

1. `ZqCfiVert` and `zqCfiGraph` adjacency, fiber independence, and exact `k`-clique counts at
   `(k, q) = (2, 2), (3, 2), (3, 3)` (yielding `1`, `2`, `3`, and `0`).
2. `bijPebbleWinsForever_zqCfiGraph` with concrete vertex assignments at `(k, q) = (3, 3)` and
   `(2, 1)`, and `exists_infinitaryCounting_equiv_cliqueCount_mod` (one-sided `(k - 1)`-pebble /
   `C^{k-1}_{∞ω}` lower bound) at `(k, m) = (2, 2)` and `(3, 3)` applied to closed
   `InfinitaryCountingFormula` sentences (`hasEdgeInfinitary`, `evenCardInfinitary`).
3. `ModTwoQuant` semantics on concrete finite complete graphs (`oddNonIsolatedSentence`: an odd
   number of vertices have at least one neighbor) and unordered `FO + MOD_2` undefinability of
   `k`-clique count parity (`exists_foModTwo_equiv_odd_even_cliqueCount`) at `k = 2` and `k = 3`.
-/

public section

open FirstOrder Language Structure Finset Cslib.Logic.FO Cslib.Logic.FO.FiniteVariable

namespace CslibFrontierTests.Logics.FirstOrder.FiniteVariable.CliqueThreshold

/-! ### 1. Concrete `ℤ_q`-CFI vertices, adjacency, and exact clique counts -/

/-- All-zero vertex over base coordinate `u` in `ZqCfiVert k q 0`. -/
def zeroVert (k q : ℕ) (u : Fin k) : ZqCfiVert k q 0 :=
  ⟨u, ⟨0, by simp only [Pi.zero_apply, Finset.sum_const_zero]⟩⟩

/-- Concrete vertex over base coordinate `0` in `ZqCfiVert 3 3 (Pi.single 0 1)`. -/
def singleVert3 : ZqCfiVert 3 3 (Pi.single 0 1) :=
  ⟨0, ⟨Pi.single ⟨1, by decide⟩ 1, by
    rw [Fintype.sum_eq_single (⟨1, by decide⟩ : {w : Fin 3 // w ≠ 0})
      (fun x hx => by simp only [Pi.single_eq_of_ne hx]),
      Pi.single_eq_same, Pi.single_eq_same]⟩⟩

/-- In `zqCfiGraph 3 3 0`, `zeroVert 3 3 0` and `zeroVert 3 3 1` are adjacent, while
`zeroVert 3 3 0` is not adjacent to itself. -/
theorem zqCfiGraph_adj_witness :
    (zqCfiGraph 3 3 0).Adj (zeroVert 3 3 0) (zeroVert 3 3 1) ∧
      ¬ (zqCfiGraph 3 3 0).Adj (zeroVert 3 3 0) (zeroVert 3 3 0) :=
  ⟨⟨by decide, by simp only [Pi.zero_apply, add_zero]⟩, (zqCfiGraph 3 3 0).loopless.irrefl _⟩

open Classical in
/-- Exact `2`-clique count at `k = 2, q = 2`: `2 ^ 0 = 1` vs `0`, and `3`-clique counts at
`(k, q) = (3, 3)` (`3` vs `0`) and `(3, 2)` (`2` vs `0`). -/
theorem zqCfiGraph_clique_counts :
    #((zqCfiGraph 2 2 0).cliqueFinset 2) = 1 ∧
      #((zqCfiGraph 2 2 (Pi.single 0 1)).cliqueFinset 2) = 0 ∧
      #((zqCfiGraph 3 3 0).cliqueFinset 3) = 3 ∧
      #((zqCfiGraph 3 3 (Pi.single 0 1)).cliqueFinset 3) = 0 ∧
      #((zqCfiGraph 3 2 0).cliqueFinset 3) = 2 ∧
      #((zqCfiGraph 3 2 (Pi.single 0 1)).cliqueFinset 3) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_cliqueFinset_zqCfiGraph_zero (k := 2) (q := 2) le_rfl]
    decide
  · exact card_cliqueFinset_zqCfiGraph_eq_zero (k := 2) (q := 2) (by decide)
  · simpa only [Nat.reduceSub, Nat.choose_self, pow_one] using
      card_cliqueFinset_zqCfiGraph_zero (k := 3) (q := 3) (by omega)
  · exact card_cliqueFinset_zqCfiGraph_eq_zero (k := 3) (q := 3) (by decide)
  · simpa only [Nat.reduceSub, Nat.choose_self, pow_one] using
      card_cliqueFinset_zqCfiGraph_zero (k := 3) (q := 2) (by omega)
  · exact card_cliqueFinset_zqCfiGraph_eq_zero (k := 3) (q := 2) (by decide)

/-! ### 2. Pebble game and `C^{k-1}_{∞ω}` sentence transfer -/

/-- Concrete `2`-pebble bijective equivalence at `(k, q) = (3, 3)` and boundary `1`-pebble
equivalence at `(k, q) = (2, 1)` without a `2 ≤ q` premise. -/
theorem zqCfiGraph_pebble_witnesses :
    @BijPebbleWinsForever Language.graph _ _
      (zqCfiGraph 3 3 0).structure (zqCfiGraph 3 3 (Pi.single 0 1)).structure 2 ∅
      (fun _ => zeroVert 3 3 0) (fun _ => singleVert3) ∧
    @BijPebbleWinsForever Language.graph _ _
      (zqCfiGraph 2 1 0).structure (zqCfiGraph 2 1 (Pi.single 0 1)).structure 1 ∅
      (fun _ => zeroVert 2 1 0)
      (fun _ => ⟨0, ⟨0, Subsingleton.elim _ _⟩⟩) :=
  ⟨bijPebbleWinsForever_zqCfiGraph (k := 3) (q := 3) (by omega) 0 _ _,
   bijPebbleWinsForever_zqCfiGraph (k := 2) (q := 1) le_rfl 0 _ _⟩

/-- Closed `C^2_{∞ω}` sentence asserting that the graph has at least one edge:
`∃^{≥ 1} x₀ ∃^{≥ 1} x₁ E(x₀, x₁)`. -/
def hasEdgeInfinitary : InfinitaryCountingFormula.{0, 0, 0} Language.graph 2 :=
  InfinitaryCountingFormula.atLeast 1 0
    (InfinitaryCountingFormula.atLeast 1 1 (.rel adj ![0, 1]))

/-- `hasEdgeInfinitary` is a closed sentence (`freeVars = ∅`). -/
theorem freeVars_hasEdgeInfinitary : hasEdgeInfinitary.freeVars = ∅ := by
  ext i
  simp only [hasEdgeInfinitary, InfinitaryCountingFormula.freeVars_atLeast,
    InfinitaryGenFormula.freeVars_rel, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_range,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨⟨t, rfl⟩, h1⟩, h0⟩
  fin_cases t
  · exact h0 rfl
  · exact h1 rfl

open Classical in
/-- Concrete `C^2_{∞ω}` witness at `k = 3, m = 3` (`#K₃ = 4 ≡ 1 (mod 3)` vs `0`) transferring
`hasEdgeInfinitary`, and `C^1_{∞ω}` witness at `k = 2, m = 2` (`#K₂ = 1` vs `0`) transferring
`evenCardInfinitary`. -/
theorem infinitaryCounting_sentence_transfer :
    (∃ (n : ℕ) (hn : 0 < n) (G₀ G₁ : SimpleGraph (Fin n)),
      #(G₀.cliqueFinset 3) = 4 ∧
      #(G₀.cliqueFinset 3) % 3 = 1 ∧
      #(G₁.cliqueFinset 3) = 0 ∧
      ((letI := G₀.structure; hasEdgeInfinitary.Realize (fun _ => (⟨0, hn⟩ : Fin n))) ↔
       (letI := G₁.structure; hasEdgeInfinitary.Realize (fun _ => (⟨0, hn⟩ : Fin n))))) ∧
    (∃ (n : ℕ) (hn : 0 < n) (G₀ G₁ : SimpleGraph (Fin n)),
      #(G₀.cliqueFinset 2) = 1 ∧
      #(G₀.cliqueFinset 2) % 2 = 1 ∧
      #(G₁.cliqueFinset 2) = 0 ∧
      ((letI := G₀.structure;
          (evenCardInfinitary Language.graph : InfinitaryCountingFormula.{0, 0, 0} Language.graph 1)
            |>.Realize (fun _ => (⟨0, hn⟩ : Fin n))) ↔
       (letI := G₁.structure;
          (evenCardInfinitary Language.graph : InfinitaryCountingFormula.{0, 0, 0} Language.graph 1)
            |>.Realize (fun _ => (⟨0, hn⟩ : Fin n))))) := by
  constructor
  · obtain ⟨n, hn, G₀, G₁, h0, hmod, h1, _, hsent⟩ :=
      exists_infinitaryCounting_equiv_cliqueCount_mod.{0} (k := 3) (m := 3) (by omega) (by omega)
    exact ⟨n, hn, G₀, G₁, h0, hmod, h1, hsent hasEdgeInfinitary freeVars_hasEdgeInfinitary⟩
  · obtain ⟨n, hn, G₀, G₁, h0, hmod, h1, _, hsent⟩ :=
      exists_infinitaryCounting_equiv_cliqueCount_mod.{0} (k := 2) (m := 2) le_rfl le_rfl
    exact ⟨n, hn, G₀, G₁, h0, hmod, h1,
      hsent (evenCardInfinitary Language.graph) (freeVars_evenCardInfinitary Language.graph)⟩

/-! ### 3. Unordered `FO + MOD_2` sentence and `k`-clique count parity undefinability tests -/

/-- Closed `FO + MOD_2` sentence asserting that an odd number of vertices have at least one
neighbor: `Q_{MOD_2} x₀ (∃ x₁ E(x₀, x₁))`. -/
def oddNonIsolatedSentence : GenFormula ModTwoQuant Language.graph 2 :=
  .quant .modTwo 0 (.ex 1 (.rel adj ![0, 1]))

/-- `oddNonIsolatedSentence` is a closed sentence (`freeVars = ∅`). -/
theorem freeVars_oddNonIsolatedSentence : oddNonIsolatedSentence.freeVars = ∅ := by
  ext i
  simp only [oddNonIsolatedSentence, GenFormula.freeVars_quant, GenFormula.freeVars_ex,
    GenFormula.freeVars_rel, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_and]
  intro h0 h1 ⟨t, ht⟩
  fin_cases t
  · exact h0 ht.symm
  · exact h1 ht.symm

private theorem realize_oddNonIsolatedSentence_top {n : ℕ} (hn : 2 ≤ n) :
    (letI := (⊤ : SimpleGraph (Fin n)).structure;
      oddNonIsolatedSentence.Realize (fun _ => (⟨0, by omega⟩ : Fin n))) ↔ Odd n := by
  let _ := (⊤ : SimpleGraph (Fin n)).structure
  simp only [oddNonIsolatedSentence, GenFormula.realize_quant, GenFormula.realize_ex,
    GenFormula.realize_rel]
  change Odd (Nat.card {c : Fin n // ∃ d : Fin n, (⊤ : SimpleGraph (Fin n)).Adj c d}) ↔ Odd n
  have hcard : Nat.card {c : Fin n // ∃ d : Fin n, (⊤ : SimpleGraph (Fin n)).Adj c d} = n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hall : ∀ c : Fin n, ∃ d : Fin n, (⊤ : SimpleGraph (Fin n)).Adj c d := fun c => by
      by_cases hc : c.val = 0
      · refine ⟨⟨1, by omega⟩, ?_⟩
        intro h
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega
      · refine ⟨⟨0, by omega⟩, ?_⟩
        intro h
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega
    simp only [Finset.filter_true_of_mem (fun c _ => hall c), Finset.card_univ, Fintype.card_fin]
  rw [hcard]

/-- `oddNonIsolatedSentence` holds on `K₃` and fails on `K₂`. -/
theorem oddNonIsolatedSentence_top_witness :
    (letI := (⊤ : SimpleGraph (Fin 3)).structure;
      oddNonIsolatedSentence.Realize (fun _ => (0 : Fin 3))) ∧
    ¬ (letI := (⊤ : SimpleGraph (Fin 2)).structure;
      oddNonIsolatedSentence.Realize (fun _ => (0 : Fin 2))) :=
  ⟨(realize_oddNonIsolatedSentence_top (n := 3) (by omega)).2 ⟨1, rfl⟩,
    fun h => by
      have hodd := (realize_oddNonIsolatedSentence_top (n := 2) le_rfl).1 h
      exact (by decide : ¬ Odd 2) hodd⟩

open Classical in
/-- Concrete unordered `FO + MOD_2` `k`-clique count parity (`#K_k mod 2`) undefinability
instantiations at `k = 2` and `k = 3` on `oddNonIsolatedSentence`. -/
theorem foModTwo_clique_parity_witnesses :
    (∃ (n : ℕ) (hn : 0 < n) (G H : SimpleGraph (Fin n)),
      Odd #(G.cliqueFinset 2) ∧ Even #(H.cliqueFinset 2) ∧
      ((letI := G.structure; oddNonIsolatedSentence.Realize (fun _ => (⟨0, hn⟩ : Fin n))) ↔
       (letI := H.structure; oddNonIsolatedSentence.Realize (fun _ => (⟨0, hn⟩ : Fin n))))) ∧
    (∃ (n : ℕ) (hn : 0 < n) (G H : SimpleGraph (Fin n)),
      Odd #(G.cliqueFinset 3) ∧ Even #(H.cliqueFinset 3) ∧
      ((letI := G.structure; oddNonIsolatedSentence.Realize (fun _ => (⟨0, hn⟩ : Fin n))) ↔
       (letI := H.structure; oddNonIsolatedSentence.Realize (fun _ => (⟨0, hn⟩ : Fin n))))) :=
  ⟨exists_foModTwo_equiv_odd_even_cliqueCount (k := 2) le_rfl oddNonIsolatedSentence,
   exists_foModTwo_equiv_odd_even_cliqueCount (k := 3) (by omega) oddNonIsolatedSentence⟩

end CslibFrontierTests.Logics.FirstOrder.FiniteVariable.CliqueThreshold
