/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.GateStep
import Mathlib.Tactic.NormNum

/-!
# Tests for `RossmanClique.CleanDiff` and `RossmanClique.GateStep`

Plain-`import` client tests exercising the residual cleanup tree (`cleanDiff`), single-gate raw
combination (`approxAndRaw`), vertex-subsampling restriction (`restrictRawPairDNF`), probabilistic
tail wrappers, concrete non-vacuity witnesses, and `#guard_msgs in #print axioms` standard-3 checks.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.GateStep

open Finset Cslib.BitString.Graph Cslib.Combinatorics.BernoulliSubset
  Cslib.Circuits.Boolean.RossmanClique

/-! ### 1. Concrete non-vacuity witnesses -/

-- Base case `s = 0` of `cleanDiffAux` on concrete `n = 4`.
example : (cleanDiffAux (n := 4) ∅ (1 / 2) (1 / 2) 1 (fun _ => 2) [] 0 ∅).trunc = {∅} := by
  simp [cleanDiffAux_zero]

-- Polynomial subset counting bound on `Fin 4` edges.
example (V : Finset (Edge 4)) :
    (V.powerset.filter fun A => A.card ≤ 2).card ≤ (V.card + 1) ^ 2 :=
  card_filter_card_le_pow V 2

-- Concrete unplanted `PosDNF` union bound on empty `PosDNF` and singleton edge.
example (U : Finset (Fin 4)) :
    bernProb (cliqueEdges U) (1 / 2 : ℝ) (fun G => (∅ : PosDNF 4).eval G) ≤
      weightSum (1 / 2 : ℝ) (∅ : PosDNF 4) :=
  bernProb_posDNF_eval_le (by norm_num) (by norm_num) (fun _ h => absurd h (notMem_empty _))

example :
    let e01 : Edge 4 := edge (show (0 : Fin 4) ≠ 1 by decide)
    bernProb (cliqueEdges (univ : Finset (Fin 4))) (1 / 2 : ℝ)
        (fun G => ({({e01} : Finset (Edge 4))} : PosDNF 4).eval G) ≤
      weightSum (1 / 2 : ℝ) ({({e01} : Finset (Edge 4))} : PosDNF 4) :=
  bernProb_posDNF_eval_le (by norm_num) (by norm_num) (by simp)

-- Concrete `approxAndRaw` well-formedness on the empty child list (`n = 4`).
example :
    RawPairDNF.WellFormed (cliqueEdges (univ : Finset (Fin 4))) (1 / 4)
      (((2 : ℝ) ^ (2 * (2 * (1 * 1 + 1 * ((1 + 1) * 1 + 1))) + 2) *
          (1 + cleanSpreadBound ((1 + 1) * 1) ((1 : ℝ) + 1))) ^ 1 *
        ((2 : ℝ) ^ (1 * 1 + 1 * ((1 + 1) * 1 + 1)) *
          (1 + (1 / 1024 : ℝ) * ((2 : ℝ) ^ (2 * 1 * 1 + 1)) ^ 1)))
      (cleanSpreadBound ((1 + 1) * 1) ((1 : ℝ) + 1))
      (1 * 1 + 1 * ((1 + 1) * 1 + 1))
      (approxAndRaw (cliqueEdges (univ : Finset (Fin 4))) (1 / 4) (1 / 4) 1 1 (fun _ => 1) []) := by
  refine approxAndRaw_wellFormed (p := 1 / 4) (γ := 1 / 1024) (τ := 1 / 4) (s := 1) (r := 1)
    (thresh := fun _ => 1) (children := [])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl (fun _ _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ => by norm_num)
    (fun _ h => by cases h) ?_
  norm_num

-- Concrete `restrictRawPairDNF` well-formedness on `PairDNF.empty` (`n = 4`).
example (U' : Finset (Fin 4)) (G_step : Finset (Edge 4)) :
    (restrictRawPairDNF U' G_step 1 PairDNF.empty).body.WellFormed (cliqueEdges U') (1 / 4)
      ((1 / 64 : ℝ) * ((2 : ℝ) ^ (2 * 1 * 1 + 1)) ^ 1 *
        ((2 : ℝ) ^ (2 * ((1 + 1) * (1 * 1)) + 2)) ^ (1 + 1))
      ((1 + 1) * (1 * 1)) := by
  have hraw : RawPairDNF.WellFormed (cliqueEdges (univ : Finset (Fin 4))) (1 / 4) 0 0 1
      PairDNF.empty :=
    ⟨fun _ h => absurd h (notMem_empty _), isSpread_empty le_rfl,
      fun _ h => absurd h (notMem_empty _)⟩
  have hsh : ShrinkGoodFor U' G_step (1 / 4) (1 / 64) PairDNF.empty := by
    refine ⟨?_, fun _ h => absurd h (notMem_empty _)⟩
    have hemp : restrictPosDNF U' G_step (PairDNF.empty (n := 4)).dom = ∅ := by
      simp [restrictPosDNF, PairDNF.empty]
    rw [hemp]
    exact isSpread_empty (by norm_num)
  exact restrictRawPairDNF_wellFormed (by norm_num) (by norm_num) le_rfl
    (by norm_num) hraw hsh

-- Non-empty concrete witness for `approxAndRaw_wellFormed` on `[SignedPairDNF.edgeLit e01]`.
example :
    let e01 : Edge 4 := edge (show (0 : Fin 4) ≠ 1 by decide)
    RawPairDNF.WellFormed (cliqueEdges (univ : Finset (Fin 4))) (1 / 64)
      (((2 : ℝ) ^ (2 * (2 * (1 * 1 + 1 * ((1 + 1) * 1 + 1))) + 2) *
          (1 + cleanSpreadBound ((1 + 1) * 1) ((1 : ℝ) + 1))) ^ 1 *
        ((2 : ℝ) ^ (1 * 1 + 1 * ((1 + 1) * 1 + 1)) *
          (1 + (1 / 64 : ℝ) * ((2 : ℝ) ^ (2 * 1 * 1 + 1)) ^ 1)))
      (cleanSpreadBound ((1 + 1) * 1) ((1 : ℝ) + 1))
      (1 * 1 + 1 * ((1 + 1) * 1 + 1))
      (approxAndRaw (cliqueEdges (univ : Finset (Fin 4))) (1 / 64) 1 1 1 (fun _ => 1)
        [SignedPairDNF.edgeLit e01]) := by
  intro e01
  have hlit : (SignedPairDNF.edgeLit e01).body.WellFormed
      (cliqueEdges (univ : Finset (Fin 4))) (1 / 64) (1 / 64) 1 := by
    refine ⟨?_, isSpread_singleton (by norm_num) (by norm_num) le_rfl {e01}, ?_⟩
    · intro A hA
      obtain rfl := mem_singleton.mp hA
      exact ⟨singleton_nonempty e01, by simp, by simp⟩
    · intro A _
      exact ⟨fun _ h => absurd h (notMem_empty _), isSpread_empty (by norm_num),
        fun _ h => absurd h (notMem_empty _)⟩
  refine approxAndRaw_wellFormed (p := 1 / 64) (γ := 1 / 64) (τ := 1) (s := 1) (r := 1)
    (thresh := fun _ => 1) (children := [SignedPairDNF.edgeLit e01])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl (fun _ _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ => by norm_num)
    (fun S hS => by rcases List.mem_singleton.mp hS with rfl; exact hlit) ?_
  norm_num

-- Non-empty concrete witness for `restrictRawPairDNF_wellFormed` on an edge-literal body.
example :
    let e01 : Edge 4 := edge (show (0 : Fin 4) ≠ 1 by decide)
    (restrictRawPairDNF (univ : Finset (Fin 4)) ∅ 1
      (SignedPairDNF.edgeLit e01).body).body.WellFormed
      (cliqueEdges (univ : Finset (Fin 4))) (1 / 64)
      ((1 / 8 : ℝ) * ((2 : ℝ) ^ (2 * 1 * 1 + 1)) ^ 1 *
        ((2 : ℝ) ^ (2 * ((1 + 1) * (1 * 1)) + 2)) ^ (1 + 1))
      ((1 + 1) * (1 * 1)) := by
  intro e01
  have hraw : RawPairDNF.WellFormed (cliqueEdges (univ : Finset (Fin 4))) (1 / 64) (1 / 64) (1 / 64)
      1 (SignedPairDNF.edgeLit e01).body := by
    refine ⟨?_, isSpread_singleton (by norm_num) (by norm_num) le_rfl {e01}, ?_⟩
    · intro A hA
      obtain rfl := mem_singleton.mp hA
      exact ⟨by simp, by simp⟩
    · intro A _
      exact ⟨fun _ h => absurd h (notMem_empty _), isSpread_empty (by norm_num),
        fun _ h => absurd h (notMem_empty _)⟩
  have hsh : ShrinkGoodFor (univ : Finset (Fin 4)) ∅ (1 / 64) (1 / 8)
      (SignedPairDNF.edgeLit e01).body := by
    refine ⟨?_, fun A _ => ?_⟩
    · have hdom : restrictPosDNF (univ : Finset (Fin 4)) ∅
          (SignedPairDNF.edgeLit e01).body.dom = {{e01}} := by
        ext B
        simp only [restrictPosDNF, SignedPairDNF.edgeLit, mem_image, mem_filter, mem_singleton]
        constructor
        · rintro ⟨A, ⟨rfl, _⟩, rfl⟩
          ext e; simp
        · rintro rfl
          refine ⟨{e01}, ⟨rfl, ?_⟩, by ext e; simp⟩
          intro e he
          simp at he
      rw [hdom]
      exact isSpread_singleton (by norm_num) (by norm_num) (by norm_num) {e01}
    · have hemp : restrictPosDNF (univ : Finset (Fin 4)) ∅
          ((SignedPairDNF.edgeLit e01).body.neg A) = ∅ := by
        simp [restrictPosDNF, SignedPairDNF.edgeLit]
      rw [hemp]
      exact isSpread_empty (by norm_num)
  exact restrictRawPairDNF_wellFormed (U := univ) (U' := univ) (G_step := ∅)
    (by norm_num) (by norm_num) le_rfl (by norm_num) hraw hsh

-- Non-trivial (`RHS < 1`) concrete witnesses for `bernExpect_plant_posDNF_eval_le` (`n = 433`,
-- `RHS = 432 / 433 < 1`) and `bernExpect_plant_highPotential_le` (`n = 21`, `RHS = 432 / 441 < 1`)
-- on a singleton edge DNF (`k = 3, R = 1, β = 0, U = univ`).
example :
    let e01_433 : Edge 433 := edge (show (0 : Fin 433) ≠ 1 by decide)
    bernExpect (cliqueEdges (univ : Finset (Fin 433))) ((433 : ℝ) ^ (-cliqueAlpha 3)) (fun G =>
      sliceProb (univ : Finset (Fin 433)) 3 fun X =>
        ({({e01_433} : Finset (Edge 433))} : PosDNF 433).eval (G ∪ cliqueEdges X)) < 1 := by
  intro e01_433
  calc bernExpect (cliqueEdges (univ : Finset (Fin 433))) ((433 : ℝ) ^ (-cliqueAlpha 3)) (fun G =>
          sliceProb (univ : Finset (Fin 433)) 3 fun X =>
            ({({e01_433} : Finset (Edge 433))} : PosDNF 433).eval (G ∪ cliqueEdges X))
      ≤ (2 : ℝ) ^ 1 * (2 * (3 : ℝ)) ^ 3 * (433 : ℝ) ^ ((0 : ℝ) * (3 : ℝ)) *
          weightSum ((433 : ℝ) ^ (-cliqueAlpha 3))
            ({({e01_433} : Finset (Edge 433))} : PosDNF 433) :=
        bernExpect_plant_posDNF_eval_le (U := univ) (k := 3) (R := 1) (β := 0)
          (by omega) (by omega) le_rfl (by simp) (by simp; norm_num) (by simp)
    _ < 1 := by
        have h0 : (0 : ℝ) * (3 : ℝ) = 0 := by norm_num
        have hα : -cliqueAlpha 3 = -1 := by unfold cliqueAlpha; norm_num
        simp only [weightSum, sum_singleton, card_singleton, pow_one, h0, Real.rpow_zero,
          hα, Real.rpow_neg_one]
        norm_num

example :
    let e01_21 : Edge 21 := edge (show (0 : Fin 21) ≠ 1 by decide)
    bernExpect (cliqueEdges (univ : Finset (Fin 21))) ((21 : ℝ) ^ (-cliqueAlpha 3)) (fun G =>
      sliceProb (univ : Finset (Fin 21)) 3 fun X =>
        ∃ F ∈ ({({e01_21} : Finset (Edge 21))} : PosDNF 21),
          F ⊆ G ∪ cliqueEdges X ∧ (1 : ℝ) ≤ potential 3 (F ∩ cliqueEdges X)) < 1 := by
  intro e01_21
  calc bernExpect (cliqueEdges (univ : Finset (Fin 21))) ((21 : ℝ) ^ (-cliqueAlpha 3)) (fun G =>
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
        have hα : -cliqueAlpha 3 = -1 := by unfold cliqueAlpha; norm_num
        simp only [weightSum, sum_singleton, card_singleton, pow_one, h1, hα, Real.rpow_neg_one]
        norm_num

-- Concrete `restrictRawPairDNF` evaluation on `PairDNF.empty` (`false` on every graph).
example (U' : Finset (Fin 4)) (G_step G_in_X : Finset (Edge 4))
    (hGin : G_in_X ⊆ cliqueEdges U') (hdisj : Disjoint G_step (cliqueEdges U')) :
    (restrictRawPairDNF U' G_step 1 PairDNF.empty).eval G_in_X =
      decide (PairDNF.empty.eval (G_step ∪ G_in_X)) := by
  refine restrictRawPairDNF_eval_eq hGin hdisj ?_ ?_ ?_
  · intro A' hA'
    simp [restrictPosDom, restrictSurv, PairDNF.empty] at hA'
  · intro hz
    exact absurd (by simp [restrictZeroA, restrictSurv, PairDNF.empty]) hz
  · intro hz
    exact absurd (by simp [restrictZeroA, restrictSurv, PairDNF.empty]) hz

/-! ### 2. Standard-3 axiom audits -/

/--
info: 'Cslib.Circuits.Boolean.RossmanClique.posBranch_shifted_exists_high_potential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms posBranch_shifted_exists_high_potential

/--
info: 'Cslib.Circuits.Boolean.RossmanClique.greedyClean_smallOn_or_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms greedyClean_smallOn_or_singleton

/--
info: 'Cslib.Circuits.Boolean.RossmanClique.cleanDiffAux_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cleanDiffAux_sound

/--
info: 'Cslib.Circuits.Boolean.RossmanClique.cleanDiffAux_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cleanDiffAux_complete

/--
info: 'Cslib.Circuits.Boolean.RossmanClique.cleanDiffAux_trunc_weight_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cleanDiffAux_trunc_weight_le

/--
info: 'Cslib.Circuits.Boolean.RossmanClique.cleanDiffAux_nodes_weight_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cleanDiffAux_nodes_weight_le

/--
info: 'Cslib.Circuits.Boolean.RossmanClique.cleanDiffAux_sum_sdiff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cleanDiffAux_sum_sdiff_le

/--
info: 'Cslib.Circuits.Boolean.RossmanClique.cleanDiffAux_exists_high_potential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cleanDiffAux_exists_high_potential

/--
info: 'Cslib.Circuits.Boolean.RossmanClique.bernProb_cleanBatch_not_goodOn_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bernProb_cleanBatch_not_goodOn_le

/--
info: 'Cslib.Circuits.Boolean.RossmanClique.bernExpect_not_isSpread_restrictPosDNF_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bernExpect_not_isSpread_restrictPosDNF_le

/--
info: 'Cslib.Circuits.Boolean.RossmanClique.bernExpect_plant_posDNF_eval_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bernExpect_plant_posDNF_eval_le

/--
info: 'Cslib.Circuits.Boolean.RossmanClique.bernExpect_plant_highPotential_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bernExpect_plant_highPotential_le

/--
info: 'Cslib.Circuits.Boolean.RossmanClique.approxAndRaw_wellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms approxAndRaw_wellFormed

/--
info: 'Cslib.Circuits.Boolean.RossmanClique.approxAndRaw_eval_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms approxAndRaw_eval_iff

/--
info: 'Cslib.Circuits.Boolean.RossmanClique.approxAndRaw_smallOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms approxAndRaw_smallOn

/--
info: 'Cslib.Circuits.Boolean.RossmanClique.approxAndRawOut_weights_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms approxAndRawOut_weights_le

/--
info: 'Cslib.Circuits.Boolean.RossmanClique.restrictRawPairDNF_wellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms restrictRawPairDNF_wellFormed

/--
info: 'Cslib.Circuits.Boolean.RossmanClique.restrictRawPairDNF_eval_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms restrictRawPairDNF_eval_eq

/--
info: 'Cslib.Circuits.Boolean.RossmanClique.restrictRawPairDNF_smallOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms restrictRawPairDNF_smallOn

/--
info: 'Cslib.Circuits.Boolean.RossmanClique.restrictRawPairDNF_weights_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms restrictRawPairDNF_weights_le

/--
info: 'Cslib.Circuits.Boolean.RossmanClique.restrictRawSigned_eval_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms restrictRawSigned_eval_eq

/--
info: 'Cslib.Circuits.Boolean.RossmanClique.bernProb_uniform_petal_le_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bernProb_uniform_petal_le_half

/--
info: 'Cslib.Circuits.Boolean.RossmanClique.potential_ge_of_small_union_or_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms potential_ge_of_small_union_or_singleton

/--
info: 'Cslib.Combinatorics.BernoulliSubset.sliceProb_exists_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sliceProb_exists_le

end CslibFrontierTests.Computability.Circuit.Boolean.RossmanClique.GateStep
