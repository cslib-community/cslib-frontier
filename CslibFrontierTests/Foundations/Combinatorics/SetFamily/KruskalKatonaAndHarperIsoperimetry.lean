/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.SetFamily.KruskalKatonaAndHarperIsoperimetry

/-!
# Checked Witnesses and Axiom Guards for `KruskalKatonaAndHarperIsoperimetry`

Ordinary-`import` client tests exercising all 34 computable public declarations of
`CslibFrontier.Foundations.Combinatorics.SetFamily.KruskalKatonaAndHarperIsoperimetry` with
top-level `assert_not_exists Real` and `assert_not_exists Complex`:

1. LYM factorial inequality and exact equality `iff`, plus Sperner even/odd equality `iff` across
   `n = 0, 1, 3, 4` (including mixed-layer strict inequality);
2. Colex binary-code equivalence, canonical `k`-binomial cascades (`binomCascade 3 11 = [5, 2]`,
   `cascadeShadow 3 11 = 12`), exact shadows of `colexInitSeg`, Kruskal–Katona `1`-step and
   iterated shadow bounds, Lovász's bound (including `x < k` nonempty branch), and positive/negative
   `f`-vector witnesses for fixed-`n` and unbounded ground sets using Mathlib's `IsLowerSet`;
3. Harper–Lindsey–Bernstein–Hart edge isoperimetry, handshake, `natPopcount` sum, and strict
   `k`-subcube boundary gap on `Fin 4 → Bool`;
4. Harper's simplicial-order vertex isoperimetry (including the sharp `n = 4, m = 8` witness
   `(cubeClosedBall 1 (harperVertexSeg 4 8)).card = 14`), radius-`d` vertex isoperimetry, and exact
   Hamming-ball attainment;
5. Exhaustive `#guard_msgs (whitespace := lax) in #print axioms` across all 34 public declarations.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.Combinatorics.SetFamily.KruskalKatonaAndHarperIsoperimetry

open Cslib.Combinatorics.KruskalKatonaAndHarper
open scoped FinsetFamily

/-! ### 1. LYM Inequality, LYM Equality, and Sperner Even/Odd Equality -/

example :
    let 𝒜 : Finset (Finset (Fin 3)) := {{0}, {1, 2}}
    IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin 3))) ∧
      (∑ A ∈ 𝒜, A.card.factorial * (3 - A.card).factorial) ≤ (3 : ℕ).factorial ∧
      (∑ A ∈ 𝒜, A.card.factorial * (3 - A.card).factorial) = 4 ∧
      ¬ (∃ k : ℕ, k ≤ 3 ∧ 𝒜 = (Finset.univ : Finset (Fin 3)).powersetCard k) ∧
      ¬ (𝒜 = (Finset.univ : Finset (Fin 3)).powersetCard (3 / 2) ∨
        (3 % 2 = 1 ∧ 𝒜 = (Finset.univ : Finset (Fin 3)).powersetCard (3 / 2 + 1))) := by
  have hanti : IsAntichain (· ⊆ ·) (({{0}, {1, 2}} : Finset (Finset (Fin 3))) :
      Set (Finset (Fin 3))) := by
    intro A hA B hB hne hsub
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact hne rfl
    · exact absurd hsub (by decide)
    · exact absurd hsub (by decide)
    · exact hne rfl
  refine ⟨hanti, lym_factorial_sum_le hanti, by decide, ?_, ?_⟩
  · intro hk
    have heq := (lym_factorial_sum_eq_iff hanti).mpr hk
    exact absurd heq (by decide)
  · intro hsp
    have heq := (sperner_antichain_card_eq_iff hanti).mpr hsp
    exact absurd heq (by decide)

example :
    let 𝒜 : Finset (Finset (Fin 4)) := (Finset.univ : Finset (Fin 4)).powersetCard 2
    ((∑ A ∈ 𝒜, A.card.factorial * (4 - A.card).factorial = (4 : ℕ).factorial) ↔
      ∃ k : ℕ, k ≤ 4 ∧ 𝒜 = (Finset.univ : Finset (Fin 4)).powersetCard k) ∧
      (∃ k : ℕ, k ≤ 4 ∧ 𝒜 = (Finset.univ : Finset (Fin 4)).powersetCard k) ∧
      (𝒜.card = Nat.choose 4 (4 / 2) ↔
        𝒜 = (Finset.univ : Finset (Fin 4)).powersetCard (4 / 2) ∨
          (4 % 2 = 1 ∧ 𝒜 = (Finset.univ : Finset (Fin 4)).powersetCard (4 / 2 + 1))) ∧
      𝒜 = (Finset.univ : Finset (Fin 4)).powersetCard (4 / 2) := by
  have hanti : IsAntichain (· ⊆ ·) (((Finset.univ : Finset (Fin 4)).powersetCard 2 :
      Finset (Finset (Fin 4))) : Set (Finset (Fin 4))) := by
    intro A hA B hB hne hsub
    have hAc := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hA)).right
    have hBc := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hB)).right
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  refine ⟨lym_factorial_sum_eq_iff hanti, (lym_factorial_sum_eq_iff hanti).mp (by decide),
    sperner_antichain_card_eq_iff hanti, ?_⟩
  rcases (sperner_antichain_card_eq_iff hanti).mp (by decide) with h | ⟨hodd, _⟩
  · exact h
  · exact absurd hodd (by decide)

example :
    let 𝒜 : Finset (Finset (Fin 3)) := (Finset.univ : Finset (Fin 3)).powersetCard 2
    (𝒜.card = Nat.choose 3 (3 / 2) ↔
      𝒜 = (Finset.univ : Finset (Fin 3)).powersetCard (3 / 2) ∨
        (3 % 2 = 1 ∧ 𝒜 = (Finset.univ : Finset (Fin 3)).powersetCard (3 / 2 + 1))) ∧
      𝒜.card = Nat.choose 3 (3 / 2) ∧
      (3 % 2 = 1 ∧ 𝒜 = (Finset.univ : Finset (Fin 3)).powersetCard (3 / 2 + 1)) := by
  have hanti : IsAntichain (· ⊆ ·) (((Finset.univ : Finset (Fin 3)).powersetCard 2 :
      Finset (Finset (Fin 3))) : Set (Finset (Fin 3))) := by
    intro A hA B hB hne hsub
    have hAc := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hA)).right
    have hBc := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hB)).right
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  refine ⟨sperner_antichain_card_eq_iff hanti,
    (sperner_antichain_card_eq_iff hanti).mpr (Or.inr ⟨by decide, rfl⟩), ?_⟩
  rcases (sperner_antichain_card_eq_iff hanti).mp (by decide) with h | h
  · exact absurd h (by decide)
  · exact h

/-! ### 2. Colex Segments, Cascades, Kruskal–Katona, Lovász, and `f`-Vectors -/

example :
    let A : Finset (Fin 5) := {0, 2, 3}
    let B : Finset (Fin 5) := {1, 2, 3}
    (toColex A < toColex B ↔ (∑ i ∈ A, 2 ^ i.val) < ∑ i ∈ B, 2 ^ i.val) ∧
      toColex A < toColex B ∧
      (colexInitSeg 5 3 7).card = 7 ∧
      binomCascade 3 11 = [5, 2] ∧
      IsBinomCascade 3 11 [5, 2] ∧
      ((binomCascade 3 11 ≠ []) ↔ 1 ≤ 11) ∧
      (∀ as : List ℕ, IsBinomCascade 3 11 as → as = [5, 2]) ∧
      cascadeShadow 3 11 = 12 ∧
      cascadeIterShadow 3 2 11 = 6 := by
  have hcas : binomCascade 3 11 = [5, 2] := by decide
  have hcol := toColex_lt_iff_sum_two_pow_lt_and_card_colexInitSeg 5 3 7
  have huniq := existsUnique_isBinomCascade (k := 3) (by decide) 11
  refine ⟨hcol.left {0, 2, 3} {1, 2, 3},
    (hcol.left {0, 2, 3} {1, 2, 3}).mpr (by decide),
    hcol.right.trans (by decide), hcas, hcas ▸ huniq.left, huniq.right.left,
    fun as has => (huniq.right.right as has).trans hcas, by decide, by decide⟩

example :
    ∂ (colexInitSeg 5 3 7) = colexInitSeg 5 2 (cascadeShadow 3 7) ∧
      (∂ (colexInitSeg 5 3 7)).card = cascadeShadow 3 7 ∧
      ∂^[2] (colexInitSeg 5 3 7) = colexInitSeg 5 1 (cascadeIterShadow 3 2 7) ∧
      (∂^[2] (colexInitSeg 5 3 7)).card = cascadeIterShadow 3 2 7 ∧
      cascadeShadow 3 7 = 9 ∧ cascadeIterShadow 3 2 7 = 5 := by
  have h := shadow_colexInitSeg_eq (n := 5) (k := 3) (m := 7) (by decide) (by decide)
  have h2 := h.right.right 2 (by decide) (by decide)
  exact ⟨h.left, h.right.left, h2.left, h2.right, by decide, by decide⟩

example :
    let 𝒜 : Finset (Finset (Fin 4)) := {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}}
    (∂ (colexInitSeg 4 3 𝒜.card)).card ≤ (∂ 𝒜).card ∧
      cascadeShadow 3 𝒜.card ≤ (∂ 𝒜).card ∧
      (∂^[2] (colexInitSeg 4 3 𝒜.card)).card ≤ (∂^[2] 𝒜).card ∧
      cascadeIterShadow 3 2 𝒜.card ≤ (∂^[2] 𝒜).card ∧
      Nat.choose 3 (3 - 2) ≤ (∂^[2] 𝒜).card ∧
      Nat.choose 2 (3 - 2) ≤ (∂^[2] 𝒜).card := by
  have hsub : ({{0, 1, 2}, {0, 1, 3}, {0, 2, 3}} : Finset (Finset (Fin 4))) ⊆
      (Finset.univ : Finset (Fin 4)).powersetCard 3 := by decide
  have hkk1 := kruskal_katona_shadow (by decide) hsub
  have hkk2 := kruskal_katona_shadow_iterate (s := 2) (by decide) (by decide) hsub
  exact ⟨hkk1.left, hkk1.right, hkk2.left, hkk2.right,
    lovasz_choose_le_shadow_iterate (n := 4) (k := 3) (s := 2) (x := 3)
      (by decide) (by decide) hsub (by decide) (Or.inl (by decide)),
    lovasz_choose_le_shadow_iterate (n := 4) (k := 3) (s := 2) (x := 2)
      (by decide) (by decide) hsub (by decide) (Or.inr (by decide))⟩

example :
    let fPos : Fin 5 → ℕ := fun k => ([1, 4, 5, 2, 0][k.val]'(by simp [k.isLt]))
    let fNeg : Fin 4 → ℕ := fun k => ([1, 3, 2, 1][k.val]'(by simp [k.isLt]))
    IsLowerSet (({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 3))) : Set (Finset (Fin 3))) ∧
    (∃ Δ : Finset (Finset (Fin 4)),
      IsLowerSet (Δ : Set (Finset (Fin 4))) ∧
        ∀ k : Fin 5, (Δ.filter fun A => A.card = k.val).card = fPos k) ∧
    (¬ ∃ Δ : Finset (Finset (Fin 3)),
      IsLowerSet (Δ : Set (Finset (Fin 3))) ∧
        ∀ k : Fin 4, (Δ.filter fun A => A.card = k.val).card = fNeg k) ∧
    (∃ (n : ℕ) (Δ : Finset (Finset (Fin n))),
      IsLowerSet (Δ : Set (Finset (Fin n))) ∧
        ∀ k : Fin 5, (Δ.filter fun A => A.card = k.val).card = fPos k) ∧
    (¬ ∃ (n : ℕ) (Δ : Finset (Finset (Fin n))),
      IsLowerSet (Δ : Set (Finset (Fin n))) ∧
        ∀ k : Fin 4, (Δ.filter fun A => A.card = k.val).card = fNeg k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B hBA hA
    have hmem : ∀ X ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 3))),
        ∀ Y ∈ X.powerset, Y ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 3))) := by decide
    exact Finset.mem_coe.mpr
      (hmem A (Finset.mem_coe.mp hA) B (Finset.mem_powerset.mpr hBA))
  · exact (kruskal_katona_fVector_fin_iff 4 _).mpr ⟨by decide, by decide⟩
  · intro h
    have hcond := (kruskal_katona_fVector_fin_iff 3 _).mp h
    have h2 : cascadeShadow 3 1 ≤ 2 := hcond.right ⟨2, by decide⟩
    exact absurd h2 (by decide)
  · exact (kruskal_katona_fVector_exists_iff 4 _).mpr ⟨by decide, by decide⟩
  · intro h
    have hcond := (kruskal_katona_fVector_exists_iff 3 _).mp h
    have h2 : cascadeShadow 3 1 ≤ 2 := hcond.right ⟨2, by decide⟩
    exact absurd h2 (by decide)

/-! ### 3. Harper–Lindsey–Bernstein–Hart Discrete Hypercube Edge Isoperimetry -/

-- Non-optimal 5-vertex subset of `Fin 4 → Bool` (0 internal edges, edge boundary 20 vs optimal 10).
example :
    let v0 : Fin 4 → Bool := fun _ => false
    let v1 : Fin 4 → Bool := fun _ => true
    let v2 : Fin 4 → Bool := fun i => decide (i.val < 2)
    let v3 : Fin 4 → Bool := fun i => decide (2 ≤ i.val)
    let v4 : Fin 4 → Bool := fun i => decide (i.val % 2 = 0)
    let S : Finset (Fin 4 → Bool) := {v0, v1, v2, v3, v4}
    2 * cubeInternalEdges S + cubeEdgeBoundary S = 4 * S.card ∧
      (binaryCubeSeg 4 5).card = 5 ∧
      cubeInternalEdges (binaryCubeSeg 4 5) = ∑ i ∈ Finset.range 5, natPopcount i ∧
      cubeInternalEdges S ≤ cubeInternalEdges (binaryCubeSeg 4 S.card) ∧
      cubeInternalEdges (binaryCubeSeg 4 S.card) = ∑ i ∈ Finset.range S.card, natPopcount i ∧
      cubeEdgeBoundary (binaryCubeSeg 4 S.card) ≤ cubeEdgeBoundary S ∧
      cubeEdgeBoundary (binaryCubeSeg 4 S.card) < cubeEdgeBoundary S ∧
      2 * cubeInternalEdges S ≤ 3 * S.card ∧
      (4 - 3) * S.card ≤ cubeEdgeBoundary S ∧
      (4 - 3) * S.card < cubeEdgeBoundary S ∧
      (binaryCubeSeg 4 (2 ^ 3)).card = 2 ^ 3 ∧
      cubeEdgeBoundary (binaryCubeSeg 4 (2 ^ 3)) = (4 - 3) * 2 ^ 3 := by
  let v0 : Fin 4 → Bool := fun _ => false
  let v1 : Fin 4 → Bool := fun _ => true
  let v2 : Fin 4 → Bool := fun i => decide (i.val < 2)
  let v3 : Fin 4 → Bool := fun i => decide (2 ≤ i.val)
  let v4 : Fin 4 → Bool := fun i => decide (i.val % 2 = 0)
  let S : Finset (Fin 4 → Bool) := {v0, v1, v2, v3, v4}
  have h1 := cubeEdge_handshake_and_binaryCubeSeg 4 S
  have h1_5 := h1.right 5 (by decide)
  have h2 := harper_cube_edge_isoperimetry S
  have h3 := harper_subcube_edgeBoundary_bound (n := 4) (k := 3) (by decide)
  have h3S := h3.left S (by decide)
  exact ⟨h1.left, h1_5.left, h1_5.right, h2.left, h2.right.left, h2.right.right, by decide,
    h3S.left, h3S.right.left, h3S.right.right (by decide) (by decide),
    h3.right.left, h3.right.right⟩

example :
    flipCubeBit (fun _ : Fin 3 => false) 1 1 = true ∧ natPopcount 7 = 3 := by
  decide

/-! ### 4. Harper's Discrete Hypercube Vertex Isoperimetry -/

example :
    HarperLT (fun _ : Fin 4 => false) (fun i : Fin 4 => decide (i = 0)) ∧
      cubeWeight (fun i : Fin 4 => decide (i.val < 2)) = 2 ∧
      cubeHammingDist (fun _ : Fin 4 => false) (fun i : Fin 4 => decide (i.val < 2)) = 2 ∧
      (harperVertexSeg 4 8).card = 8 ∧
      cubeClosedBall 1 (harperVertexSeg 4 8) =
        harperVertexSeg 4 (cubeClosedBall 1 (harperVertexSeg 4 8)).card ∧
      (cubeClosedBall 1 (harperVertexSeg 4 8)).card = 14 := by
  have hf := harperVertexSeg_card_and_ball1_formula 4
  have h8 : (∑ j ∈ Finset.range 2, Nat.choose 4 j) + 3 = 8 := by decide
  have h14 := hf.right.right 2 3 (by decide) (by decide) (by decide)
  rw [h8] at h14
  exact ⟨by decide, by decide, by decide, (hf.left 8).trans (by decide),
    hf.right.left 8, h14.trans (by decide)⟩

example :
    let S : Finset (Fin 3 → Bool) := binaryCubeSeg 3 4
    (cubeClosedBall 1 (harperVertexSeg 3 S.card)).card ≤ (cubeClosedBall 1 S).card ∧
      (cubeClosedBall 1 (harperVertexSeg 3 S.card)).card < (cubeClosedBall 1 S).card ∧
      (cubeClosedBall 2 (harperVertexSeg 3 S.card)).card ≤ (cubeClosedBall 2 S).card ∧
      hammingBall 3 1 = harperVertexSeg 3 (hammingBall 3 1).card ∧
      (cubeClosedBall 1 (hammingBall 3 1)).card = 7 ∧
      (cubeClosedBall 2 (hammingBall 3 1)).card = 8 ∧
      (∑ j ∈ Finset.range (min 3 (1 + 2) + 1), Nat.choose 3 j) ≤ (cubeClosedBall 2 S).card := by
  have hh := harper_cubeClosedBall_and_hammingBall 3 2 1
  exact ⟨harper_cube_vertex_isoperimetry _, by decide, hh.left _, hh.right.left,
    hh.right.right.left.trans (by decide), hh.right.right.right.left.trans (by decide),
    hh.right.right.right.right _ (by decide)⟩

/-! ### 5. Exhaustive Standard-Axiom Guards (`#print axioms`) on All 34 Public Declarations -/

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.lym_factorial_sum_le'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.lym_factorial_sum_le

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.lym_factorial_sum_eq_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.lym_factorial_sum_eq_iff

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.sperner_antichain_card_eq_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.sperner_antichain_card_eq_iff

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.colexInitSeg'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.colexInitSeg

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.IsBinomCascade'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.IsBinomCascade

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.binomCascade'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.binomCascade

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.cascadeShadow'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.cascadeShadow

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.cascadeIterShadow'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.cascadeIterShadow

/-- info:
  'Cslib.Combinatorics.KruskalKatonaAndHarper.toColex_lt_iff_sum_two_pow_lt_and_card_colexInitSeg'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  Cslib.Combinatorics.KruskalKatonaAndHarper.toColex_lt_iff_sum_two_pow_lt_and_card_colexInitSeg

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.existsUnique_isBinomCascade'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.existsUnique_isBinomCascade

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.shadow_colexInitSeg_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.shadow_colexInitSeg_eq

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.kruskal_katona_shadow'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.kruskal_katona_shadow

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.kruskal_katona_shadow_iterate'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.kruskal_katona_shadow_iterate

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.lovasz_choose_le_shadow_iterate'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.lovasz_choose_le_shadow_iterate

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.kruskal_katona_fVector_fin_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.kruskal_katona_fVector_fin_iff

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.kruskal_katona_fVector_exists_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.kruskal_katona_fVector_exists_iff

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.flipCubeBit'
  does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.flipCubeBit

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.cubeInternalEdges'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.cubeInternalEdges

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.cubeEdgeBoundary'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.cubeEdgeBoundary

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.natPopcount'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.natPopcount

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.binaryCubeSeg'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.binaryCubeSeg

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.cubeEdge_handshake_and_binaryCubeSeg'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.cubeEdge_handshake_and_binaryCubeSeg

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.harper_cube_edge_isoperimetry'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.harper_cube_edge_isoperimetry

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.harper_subcube_edgeBoundary_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.harper_subcube_edgeBoundary_bound

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.cubeWeight'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.cubeWeight

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.cubeHammingDist'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.cubeHammingDist

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.cubeClosedBall'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.cubeClosedBall

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.hammingBall'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.hammingBall

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.HarperLT'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.HarperLT

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.instDecidableRelHarperLT'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.instDecidableRelHarperLT

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.harperVertexSeg'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.harperVertexSeg

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.harperVertexSeg_card_and_ball1_formula'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.harperVertexSeg_card_and_ball1_formula

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.harper_cube_vertex_isoperimetry'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.harper_cube_vertex_isoperimetry

/-- info: 'Cslib.Combinatorics.KruskalKatonaAndHarper.harper_cubeClosedBall_and_hammingBall'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.KruskalKatonaAndHarper.harper_cubeClosedBall_and_hammingBall

end CslibFrontierTests.Foundations.Combinatorics.SetFamily.KruskalKatonaAndHarperIsoperimetry
