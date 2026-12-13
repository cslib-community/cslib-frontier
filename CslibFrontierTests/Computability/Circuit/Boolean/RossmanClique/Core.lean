/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.GateStep
import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.RandomGraph
import Mathlib.Tactic.NormNum

/-!
# Core tests for Rossman (2008) clique lower bound building blocks

Concrete finite edge-set witnesses covering `Density` (`Small` boundary and threshold potential),
`RandomGraph` (`clique_toBitString_iff` negative witness), `Spread` (`reduceDNF`, `posBranch`,
`diffExpandToPairDNF`), and `GateStep` (`approxAndRaw`, `restrictRawPairDNF`, and nontrivial
`< 1` planted-clique tail bounds).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.Core

open Finset Cslib.BitString.Graph Cslib.Combinatorics.BernoulliSubset Cslib.Circuits
  Cslib.Circuits.Boolean.RossmanClique

private def e01_4 : Edge 4 := edge (by decide : (0 : Fin 4) ≠ 1)
private def e12_4 : Edge 4 := edge (by decide : (1 : Fin 4) ≠ 2)
private def e01_5 : Edge 5 := edge (by decide : (0 : Fin 5) ≠ 1)
private def e12_5 : Edge 5 := edge (by decide : (1 : Fin 5) ≠ 2)

/-! ### Density, `Small` boundary, and empty-graph non-clique witness -/

example :
    ¬ Cslib.Circuits.Boolean.RossmanClique.Small 5 ({e01_5, e12_5} : Finset (Edge 5)) ∧
    ((4 : ℝ) + 1) / 4 ≤ potential 4 ({e01_4} : Finset (Edge 4)) ∧
    clique 4 3 (toBitString (∅ : Finset (Edge 4))) ≠ true := by
  refine ⟨?_, ?_, ?_⟩
  · have hcard : (verts ({e01_5, e12_5} : Finset (Edge 5))).card = 3 := by
      rw [show ({e01_5, e12_5} : Finset (Edge 5)) = {e01_5} ∪ {e12_5} from rfl, verts_union,
        verts_singleton, verts_singleton]
      decide
    rw [Cslib.Circuits.Boolean.RossmanClique.Small, hcard]; decide
  · have hns : ¬ Cslib.Circuits.Boolean.RossmanClique.Small 4 ({e01_4} : Finset (Edge 4)) := by
      rw [Cslib.Circuits.Boolean.RossmanClique.Small, card_verts_singleton]; decide
    exact potential_singleton_ge_of_not_small (by decide) e01_4 hns
  · intro h
    obtain ⟨X, hX, hsub⟩ := (clique_toBitString_iff (∅ : Finset (Edge 4))).mp h
    have hce : (cliqueEdges X).card = 3 := by
      rw [card_cliqueEdges, (mem_powersetCard.mp hX).2]; decide
    have hle := card_le_card hsub
    simp only [card_empty, hce] at hle
    omega

/-! ### Spread DNFs, `reduceDNF`, `posBranch`, and `diffExpandToPairDNF` -/

example :
    (reduceDNF ({e01_4} : Finset (Edge 4)) ({{e01_4, e12_4}} : PosDNF 4)).eval {e01_4, e12_4} ∧
    IsSpread (1 / 4 : ℝ) ((1 / 4 : ℝ) * ((2 : ℝ) ^ (2 * 2 * 1 + 1)) ^ 2)
      (posBranch 2 [({{e01_4}} : PosDNF 4), {{e12_4}}]).accept ∧
    (diffExpandToPairDNF 1 ({{e01_4}} : PosDNF 4) PairDNF.empty ∅).WellFormed
      (univ : Finset (Edge 4)) (1 / 4 : ℝ)
      ((1 / 4 : ℝ) * ((2 : ℝ) ^ (2 * (1 + 1 * 1) + 2)) ^ (1 + 1)) (max (1 + 1 * 1) 1) := by
  have hs01 : IsSpread (1 / 4 : ℝ) (1 / 4 : ℝ) ({{e01_4}} : PosDNF 4) :=
    isSpread_singleton (by norm_num) (by norm_num) (le_refl _) {e01_4}
  refine ⟨?_, ?_, ?_⟩
  · rw [reduceDNF_eval_iff (E := {e01_4}) (G := {e01_4, e12_4}) (by simp)]
    · exact ⟨{e01_4, e12_4}, by simp, Subset.rfl⟩
    · intro A hA hsub
      simp only [mem_singleton] at hA; subst hA
      have he : e12_4 ∈ ({e01_4} : Finset (Edge 4)) := hsub (by simp)
      simp only [mem_singleton] at he
      have : (2 : Fin 4) ∈ verts ({e12_4} : Finset (Edge 4)) := by simp [e12_4, verts_singleton]
      rw [he] at this; simp [e01_4, verts_singleton] at this
  · refine posBranch_isSpread (s := 2) (r := 1) (p := 1 / 4) (γ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) ?_
    intro D hD
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl
    · exact ⟨hs01, fun A hA => by simp only [mem_singleton] at hA; subst hA; simp⟩
    · exact ⟨isSpread_singleton (by norm_num) (by norm_num) (le_refl _) {e12_4},
        fun A hA => by simp only [mem_singleton] at hA; subst hA; simp⟩
  · refine PairDNF.wellFormed_diffExpandToPairDNF (by norm_num) (by norm_num) (by norm_num) ?_
      hs01 (PairDNF.wellFormed_empty univ (by norm_num) 1)
    intro A hA
    simp only [mem_singleton] at hA; subst hA
    exact ⟨singleton_nonempty _, by simp, subset_univ _⟩

/-! ### `approxAndRaw` and `restrictRawPairDNF` on edge-literal bodies -/

example :
    RawPairDNF.WellFormed (cliqueEdges (univ : Finset (Fin 4))) (1 / 64)
      (((2 : ℝ) ^ (2 * (2 * (1 * 1 + 1 * ((1 + 1) * 1 + 1))) + 2) *
          (1 + cleanSpreadBound ((1 + 1) * 1) ((1 : ℝ) + 1))) ^ 1 *
        ((2 : ℝ) ^ (1 * 1 + 1 * ((1 + 1) * 1 + 1)) *
          (1 + (1 / 64 : ℝ) * ((2 : ℝ) ^ (2 * 1 * 1 + 1)) ^ 1)))
      (cleanSpreadBound ((1 + 1) * 1) ((1 : ℝ) + 1))
      (1 * 1 + 1 * ((1 + 1) * 1 + 1))
      (approxAndRaw (cliqueEdges (univ : Finset (Fin 4))) (1 / 64) 1 1 1 (fun _ => 1)
        [SignedPairDNF.edgeLit e01_4]) ∧
    (restrictRawPairDNF (univ : Finset (Fin 4)) ∅ 1
      (SignedPairDNF.edgeLit e01_4).body).body.WellFormed
      (cliqueEdges (univ : Finset (Fin 4))) (1 / 64)
      ((1 / 8 : ℝ) * ((2 : ℝ) ^ (2 * 1 * 1 + 1)) ^ 1 *
        ((2 : ℝ) ^ (2 * ((1 + 1) * (1 * 1)) + 2)) ^ (1 + 1))
      ((1 + 1) * (1 * 1)) := by
  have hlit : (SignedPairDNF.edgeLit e01_4).body.WellFormed
      (cliqueEdges (univ : Finset (Fin 4))) (1 / 64) (1 / 64) 1 := by
    refine ⟨fun A hA => ?_, isSpread_singleton (by norm_num) (by norm_num) le_rfl {e01_4},
      fun _ _ => ⟨fun _ h => absurd h (notMem_empty _), isSpread_empty (by norm_num),
        fun _ h => absurd h (notMem_empty _)⟩⟩
    obtain rfl := mem_singleton.mp hA
    exact ⟨singleton_nonempty e01_4, by simp, by simp⟩
  constructor
  · refine approxAndRaw_wellFormed (p := 1 / 64) (γ := 1 / 64) (τ := 1) (s := 1) (r := 1)
      (thresh := fun _ => 1) (children := [SignedPairDNF.edgeLit e01_4])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl (fun _ _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ => by norm_num)
      (fun S hS => by rcases List.mem_singleton.mp hS with rfl; exact hlit) (by norm_num)
  · have hraw : RawPairDNF.WellFormed (cliqueEdges (univ : Finset (Fin 4))) (1 / 64) (1 / 64)
        (1 / 64) 1 (SignedPairDNF.edgeLit e01_4).body :=
      ⟨fun A hA => by obtain rfl := mem_singleton.mp hA; exact ⟨by simp, by simp⟩,
        isSpread_singleton (by norm_num) (by norm_num) le_rfl {e01_4},
        fun _ _ => ⟨fun _ h => absurd h (notMem_empty _), isSpread_empty (by norm_num),
          fun _ h => absurd h (notMem_empty _)⟩⟩
    have hsh : ShrinkGoodFor (univ : Finset (Fin 4)) ∅ (1 / 64) (1 / 8)
        (SignedPairDNF.edgeLit e01_4).body := by
      refine ⟨?_, fun A _ => ?_⟩
      · have hdom : restrictPosDNF (univ : Finset (Fin 4)) ∅
            (SignedPairDNF.edgeLit e01_4).body.dom = {{e01_4}} := by
          ext B
          simp only [restrictPosDNF, SignedPairDNF.edgeLit, mem_image, mem_filter, mem_singleton]
          constructor
          · rintro ⟨A, ⟨rfl, _⟩, rfl⟩
            ext e; simp
          · rintro rfl
            refine ⟨{e01_4}, ⟨rfl, fun _ he => by simp at he⟩, by ext e; simp⟩
        rw [hdom]
        exact isSpread_singleton (by norm_num) (by norm_num) (by norm_num) {e01_4}
      · have hemp : restrictPosDNF (univ : Finset (Fin 4)) ∅
            ((SignedPairDNF.edgeLit e01_4).body.neg A) = ∅ := by
          simp [restrictPosDNF, SignedPairDNF.edgeLit]
        rw [hemp]
        exact isSpread_empty (by norm_num)
    exact restrictRawPairDNF_wellFormed (U := univ) (U' := univ) (G_step := ∅)
      (by norm_num) (by norm_num) le_rfl (by norm_num) hraw hsh

/-! ### Nontrivial (`< 1`) planted-clique tail bounds -/

example :
    let e01_433 : Edge 433 := edge (show (0 : Fin 433) ≠ 1 by decide)
    let e01_21 : Edge 21 := edge (show (0 : Fin 21) ≠ 1 by decide)
    bernExpect (cliqueEdges (univ : Finset (Fin 433))) ((433 : ℝ) ^ (-cliqueAlpha 3)) (fun G =>
      sliceProb (univ : Finset (Fin 433)) 3 fun X =>
        ({({e01_433} : Finset (Edge 433))} : PosDNF 433).eval (G ∪ cliqueEdges X)) < 1 ∧
    bernExpect (cliqueEdges (univ : Finset (Fin 21))) ((21 : ℝ) ^ (-cliqueAlpha 3)) (fun G =>
      sliceProb (univ : Finset (Fin 21)) 3 fun X =>
        ∃ F ∈ ({({e01_21} : Finset (Edge 21))} : PosDNF 21),
          F ⊆ G ∪ cliqueEdges X ∧ (1 : ℝ) ≤ potential 3 (F ∩ cliqueEdges X)) < 1 := by
  intro e01_433 e01_21
  have hα : -cliqueAlpha 3 = -1 := by unfold cliqueAlpha; norm_num
  constructor
  · calc bernExpect (cliqueEdges (univ : Finset (Fin 433))) ((433 : ℝ) ^ (-cliqueAlpha 3))
            (fun G => sliceProb (univ : Finset (Fin 433)) 3 fun X =>
              ({({e01_433} : Finset (Edge 433))} : PosDNF 433).eval (G ∪ cliqueEdges X))
        ≤ (2 : ℝ) ^ 1 * (2 * (3 : ℝ)) ^ 3 * (433 : ℝ) ^ ((0 : ℝ) * (3 : ℝ)) *
            weightSum ((433 : ℝ) ^ (-cliqueAlpha 3))
              ({({e01_433} : Finset (Edge 433))} : PosDNF 433) :=
          bernExpect_plant_posDNF_eval_le (U := univ) (k := 3) (R := 1) (β := 0)
            (by omega) (by omega) le_rfl (by simp) (by simp; norm_num) (by simp)
      _ < 1 := by
          have h0 : (0 : ℝ) * (3 : ℝ) = 0 := by norm_num
          simp only [weightSum, sum_singleton, card_singleton, pow_one, h0, Real.rpow_zero,
            hα, Real.rpow_neg_one]
          norm_num
  · calc bernExpect (cliqueEdges (univ : Finset (Fin 21))) ((21 : ℝ) ^ (-cliqueAlpha 3)) (fun G =>
            sliceProb (univ : Finset (Fin 21)) 3 fun X =>
              ∃ F ∈ ({({e01_21} : Finset (Edge 21))} : PosDNF 21),
                F ⊆ G ∪ cliqueEdges X ∧ (1 : ℝ) ≤ potential 3 (F ∩ cliqueEdges X))
        ≤ (2 : ℝ) ^ 1 * (2 * (3 : ℝ)) ^ 3 * (21 : ℝ) ^ ((0 : ℝ) * (3 : ℝ) - 1) *
            weightSum ((21 : ℝ) ^ (-cliqueAlpha 3))
              ({({e01_21} : Finset (Edge 21))} : PosDNF 21) :=
          bernExpect_plant_highPotential_le (U := univ) (k := 3) (R := 1) (β := 0) (Φ₀ := 1)
            (by omega) (by omega) le_rfl (by simp) (by simp; norm_num) (by simp)
      _ < 1 := by
          have h1 : (0 : ℝ) * (3 : ℝ) - 1 = -1 := by norm_num
          simp only [weightSum, sum_singleton, card_singleton, pow_one, h1, hα, Real.rpow_neg_one]
          norm_num

end CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.Core
