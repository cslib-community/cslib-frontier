/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.CoarseProfile
public import CslibFrontier.DataStructure.SplayTree.Geometry.SevenMarker
public import CslibFrontier.Foundations.Combinatorics.PermutationPattern.MarcusTardos
import CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotBundleCounting
import CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotDiscardCounting
import CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotShortRays
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rightward multiscale grid contraction step

This module combines occupied-source losses, early-empty losses, short-ray marker estimates,
pair thinning, and interval-bundle charging to prove `rightwardGridStep_of_avoidsPermutation`:
every admissible coarse rightward family on a pattern-avoiding weakly visible history obeys
`RightwardGridStep X G (gridStepConstant s) (s * 7 - 1)`.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.gridStepConstant`: uniform coefficient depending only on
  the avoided permutation size `s`.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.rightwardGridStep_of_avoidsPermutation`:
  single-direction `RightwardGridStep` contraction bound for pattern-avoiding weakly visible
  histories.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

open Cslib.PermutationPattern

/-- Uniform grid-step coefficient for marker and boundary errors of an `s`-pattern. -/
@[expose] def gridStepConstant (s : ℕ) : ℕ :=
  (1 + 2 * markerPieceConstant s) * (5 + 16 * (1 + permutationLinearConstant s)) +
    7 * markerPieceConstant s * permutationLinearConstant s +
    7 * markerPieceConstant s + 2 * (1 + permutationLinearConstant s)

private theorem combine_occ_and_M_bounds
    (C P : ℝ) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (occ M e' N b d k L U : ℝ)
    (hU : U = k * e' + N / k + b * k ^ 2 * L + b * d / k)
    (hk : 0 < k) (hN : 0 ≤ N) (hE' : 0 ≤ e') (hb : 0 ≤ b) (hd : 0 ≤ d) (hL : 0 ≤ L)
    (hbig : 1 ≤ k * k * L)
    (hocc : occ ≤ C * (3 * P * b + N / k + 2 * P * b * (k * k * L)))
    (hM : M ≤ k * e' + 4 * (N / k) + (16 * (1 + P)) * (b * d / k)) :
    b ≤ U ∧ N / k ≤ U ∧ b * k ^ 2 * L ≤ U ∧
      M ≤ (5 + 16 * (1 + P)) * U ∧ occ ≤ (5 * C * P + C) * U := by
  have hk0 := hk.le
  have hterm1 : 0 ≤ k * e' := mul_nonneg hk0 hE'
  have hterm2 : 0 ≤ N / k := div_nonneg hN hk0
  have hterm3 : 0 ≤ b * k ^ 2 * L := mul_nonneg (mul_nonneg hb (sq_nonneg k)) hL
  have hterm4 : 0 ≤ b * d / k := div_nonneg (mul_nonneg hb hd) hk0
  have h1 : k * e' ≤ U := by rw [hU]; linarith
  have h2 : N / k ≤ U := by rw [hU]; linarith
  have h3 : b * k ^ 2 * L ≤ U := by rw [hU]; linarith
  have h4 : b * d / k ≤ U := by rw [hU]; linarith
  have hbu : b ≤ U := (show b ≤ b * k ^ 2 * L by
    nlinarith only [mul_le_mul_of_nonneg_left hbig hb]).trans h3
  have hm : M ≤ (5 + 16 * (1 + P)) * U := by
    have hboundary : 0 ≤ 16 * (1 + P) := by positivity
    calc
      M ≤ _ := hM
      _ ≤ U + 4 * U + (16 * (1 + P)) * U := add_le_add
        (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num)))
        (mul_le_mul_of_nonneg_left h4 hboundary)
      _ = _ := by ring
  have hAo : occ ≤ (5 * C * P + C) * U := by
    have hCP : 0 ≤ 2 * P := by positivity
    have hCP' : 0 ≤ 3 * P := by positivity
    calc
      occ ≤ _ := hocc
      _ = C * ((3 * P) * b + N / k + (2 * P) * (b * k ^ 2 * L)) := by ring
      _ ≤ C * ((3 * P) * U + U + (2 * P) * U) := mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hbu hCP') h2)
          (mul_le_mul_of_nonneg_left h3 hCP)) hC
      _ = _ := by ring
  exact ⟨hbu, h2, h3, hm, hAo⟩

private theorem combine_grid_step_bounds
    (C P : ℝ) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (e e' occ early late M N b d k L : ℝ)
    (hN : 0 ≤ N) (hE' : 0 ≤ e') (hb : 0 ≤ b) (hd : 0 ≤ d) (hk : 0 < k) (hL : 0 ≤ L)
    (hbig : 1 ≤ k * k * L)
    (hsplit : e ≤ occ + early + late)
    (hocc : occ ≤ C * (3 * P * b + N / k + 2 * P * b * (k * k * L)))
    (hearly : early ≤ 2 * (1 + P) * b)
    (hlate : late ≤ M + 2 * C * (M + N / k + 2 * b * (k * k * L)))
    (hM : M ≤ k * e' + 4 * (N / k) + (16 * (1 + P)) * (b * d / k)) :
    e ≤ ((1 + 2 * C) * (5 + 16 * (1 + P)) + 7 * C * P + 7 * C + 2 * (1 + P)) *
      (k * e' + N / k + b * k ^ 2 * L + b * d / k) := by
  let A := 1 + 2 * C
  let U := k * e' + N / k + b * k ^ 2 * L + b * d / k
  obtain ⟨hbu, h2, h3, hm, hAo⟩ :=
    combine_occ_and_M_bounds C P hC hP occ M e' N b d k L U rfl hk hN hE' hb hd hL hbig hocc hM
  have hl : late ≤ (A * (5 + 16 * (1 + P)) + 6 * C) * U := calc
    late ≤ _ := hlate
    _ = A * M + (2 * C) * (N / k) + (4 * C) * (b * k ^ 2 * L) := by dsimp [A]; ring
    _ ≤ A * ((5 + 16 * (1 + P)) * U) + (2 * C) * U + (4 * C) * U := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hm (by dsimp [A]; positivity))
        (mul_le_mul_of_nonneg_left h2 (by positivity)))
      (mul_le_mul_of_nonneg_left h3 (by positivity))
    _ = _ := by ring
  have hu : 0 ≤ U := le_trans hb hbu
  calc
    e ≤ _ := hsplit
    _ ≤ (5 * C * P + C) * U + (2 * (1 + P)) * U + (A * (5 + 16 * (1 + P)) + 6 * C) * U :=
      add_le_add (add_le_add hAo (hearly.trans (mul_le_mul_of_nonneg_left hbu (by positivity)))) hl
    _ = (A * (5 + 16 * (1 + P)) + 5 * C * P + 7 * C + 2 * (1 + P)) * U := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [A]; nlinarith only [mul_nonneg hC hP]) hu

private theorem exists_thin_lateEmpty_bound {n s : ℕ}
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G) (hlen : X.length = n)
    (π : Equiv.Perm (Fin s)) (havoid : AvoidsPermutation π (initialGrid X))
    {D d k : ℕ} [NeZero d] (hk : 2 ≤ k) (hfactor : d ≤ X.length ⌈/⌉ D)
    {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E) :
    ∃ E' ⊆ E, IsCoarseRightwardFamily X (D * d) G E' ∧
      (((lateEmptyParentRepresentatives X G D d E).image
          (childVertexParentKey X G D d)).card : ℝ) ≤
        k * E'.card + 4 * ((G.card : ℝ) / k) +
          (16 * (1 + (permutationLinearConstant s : ℝ))) *
            (((X.length ⌈/⌉ D : ℕ) : ℝ) * d / k) := by
  have hd : 0 < d := NeZero.pos d
  let L := lateEmptyParentRepresentatives X G D d E
  have hLsub : L ⊆ E := Finset.filter_subset _ _
  have hL := hE.mono hLsub
  let label := childVertexParentKey X G D d
  obtain ⟨F, hFL', hFinj, hFimg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (↑L : Set (Point n)) (L.image label) fun _ hb => Finset.mem_image.mp hb
  have hFL : F ⊆ L := fun _ hp => hFL' hp
  have hFcard : F.card = (L.image label).card :=
    (Finset.card_image_of_injOn hFinj).symm.trans (congrArg Finset.card hFimg)
  have hF := hL.mono hFL
  obtain ⟨E', hE'F, hE', hpair⟩ := exists_coarseParentFamily_card_bound hG hF
    { source_empty := fun _ hp => (Finset.mem_filter.mp (hFL hp)).2.1
      receipt_after := fun _ hp => (Finset.mem_filter.mp (hFL hp)).2.2
      key_band_inj := fun _ hp _ hq hv hb => hFinj hp hq (Prod.ext hv hb) } k hk
  refine ⟨E', hE'F.trans (hFL.trans hLsub), hE', ?_⟩
  let B := X.length ⌈/⌉ D
  let P := permutationLinearConstant s
  let M := (L.image (childVertexParentKey X G D d)).card
  have hV := card_image_sourceVertex_le hF.subset_strictlyVisible (Nat.mul_pos hE.width_pos hd)
  have hO := card_uniformOccupied_le (D := D * d) (Nat.mul_pos hE.width_pos hd) havoid
  have hO' : (uniformOccupied X (D * d)).card ≤ P * (X.length ⌈/⌉ (D * d)) := by
    simpa only [hlen, max_self] using hO
  have hB := Nat.mul_ceilDiv_mul_le_two_mul_ceilDiv (m := X.length) hE.width_pos hd hfactor
  have hboundary :
      2 * ((F.image (sourceVertex X (D * d) G)).card * (d * d)) ≤ 4 * (1 + P) * B * d := calc
    _ ≤ 2 * ((X.length ⌈/⌉ (D * d) + P * (X.length ⌈/⌉ (D * d))) * (d * d)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hV.trans (Nat.add_le_add_left hO' _)))
    _ = 2 * (1 + P) * (d * (X.length ⌈/⌉ (D * d))) * d := by ring
    _ ≤ 2 * (1 + P) * (2 * B) * d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hB)
    _ = _ := by ring
  have hpairN : k * M ≤ k * k * E'.card + 4 * (G.card + 4 * (1 + P) * B * d) := by
    change F.card = M at hFcard
    rw [← hFcard]
    exact hpair.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left hboundary _)) _)
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hreal : (k : ℝ) * (M : ℝ) ≤ (k : ℝ) * k * E'.card +
      4 * ((G.card : ℝ) + 4 * (1 + (P : ℝ)) * (B : ℝ) * d) := by exact_mod_cast hpairN
  refine le_of_mul_le_mul_right ?_ hkR
  calc
    (M : ℝ) * k ≤ (k : ℝ) * k * E'.card +
        4 * ((G.card : ℝ) + 4 * (1 + (P : ℝ)) * (B : ℝ) * d) := by
      simpa only [mul_comm (M : ℝ) (k : ℝ)] using hreal
    _ = _ := by field_simp; ring

/-- A pattern-avoiding weakly visible history satisfies the single-direction `RightwardGridStep`
multiscale contraction inequality with coefficient `gridStepConstant s`. -/
theorem rightwardGridStep_of_avoidsPermutation {n s : ℕ}
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G) (hlen : X.length = n)
    (π : Equiv.Perm (Fin s)) (havoid : AvoidsPermutation π (initialGrid X)) :
    RightwardGridStep X G (gridStepConstant s) (s * 7 - 1) := by
  classical
  intro D d k _ hd hfactor hk E hE
  have : NeZero d := ⟨by omega⟩
  have hk0 : 0 < k := by omega
  obtain ⟨E', hE'sub, hE', hM⟩ := exists_thin_lateEmpty_bound hG hlen π havoid hk hfactor hE
  refine ⟨E', hE'sub, hE', ?_⟩
  let L := lateEmptyParentRepresentatives X G D d E
  let B := X.length ⌈/⌉ D
  let P := permutationLinearConstant s
  let C := markerPieceConstant s
  let N := G.card
  let M := (L.image (childVertexParentKey X G D d)).card
  let J := Multiscale.logFactor (s * 7 - 1) d
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  have hdiv : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / k :=
    (le_div_iff₀ hkR).mpr (by exact_mod_cast Nat.div_mul_le_self N k)
  have hoccR : ((occupiedParentSourceRepresentatives X G D d E).card : ℝ) ≤
      C * (3 * P * B + (N : ℝ) / k + 2 * P * B * (k * k * J)) := by
    have hocc := card_occupiedParentSourceRepresentatives_le hG hlen π havoid hk0 hfactor hE
    have hocc' : ((occupiedParentSourceRepresentatives X G D d E).card : ℝ) ≤
        (C : ℝ) * (3 * P * B + ((N / k : ℕ) : ℝ) + 2 * P * B * (k * k * J)) := by
      exact_mod_cast hocc
    exact hocc'.trans (by gcongr)
  have hlateR : (L.card : ℝ) ≤ (M : ℝ) + 2 * C * (M + (N : ℝ) / k + 2 * B * (k * k * J)) := by
    have hLsub : L ⊆ E := Finset.filter_subset _ _
    have hlate :=
      card_representatives_le_pair_count hG hlen π havoid hk0 hfactor (hE.mono hLsub)
    have hlate' : (L.card : ℝ) ≤ (M : ℝ) + 2 * C *
        (M + ((N / k : ℕ) : ℝ) + 2 * B * (k * k * J)) := by exact_mod_cast hlate
    exact hlate'.trans (by gcongr)
  have hbig : (1 : ℝ) ≤ (k : ℝ) * k * J := by
    have hJ : 1 ≤ J := Nat.one_le_pow _ _ (by omega)
    have hk1 : 1 ≤ k := by omega
    exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul hk1 hk1) hJ
  have hsplit := card_le_occupied_add_early_add_late X G D d hE
  have hearly := card_earlyEmptyParentRepresentatives_le hlen π havoid hfactor hE
  simpa only [gridStepConstant, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
    combine_grid_step_bounds (C : ℝ) (P : ℝ) (by positivity) (by positivity)
      (E.card : ℝ) (E'.card : ℝ) ((occupiedParentSourceRepresentatives X G D d E).card : ℝ)
      ((earlyEmptyParentRepresentatives X G D d E).card : ℝ) (L.card : ℝ) (M : ℝ) (N : ℝ)
      (B : ℝ) (d : ℝ) (k : ℝ) (J : ℝ) (by positivity) (by positivity) (by positivity)
      (by positivity) hkR (by positivity) hbig (by exact_mod_cast hsplit) hoccR
      (by exact_mod_cast hearly) hlateR hM

end Cslib.DataStructure.SplayTree.Geometry
