/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.PRG.RegularWidth4INW.DyadicSpine
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.Perm.Basic
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.List.FoldlIdx
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Self-contained all-width permutation ROBP INW theorem

A representation-theory-free proof that the classical binary Impagliazzo–Nisan–Wigderson (INW)
generator fools every ordered **permutation** read-once branching program of arbitrary width
`W ≥ 2` and length `n ≤ 2 ^ r` to error `|A| (W - |A|) C_perm(W) λ` whenever the tower spectral
expansion satisfies `λ ≤ λ_perm(W)`, completely independent of `n`:

1. **Gap-cut orbit contraction (`normSq_sub_conjVec_ge_of_orbitProj_eq_zero`)**:
   Conjugating a sequence of `m` permutation ROBP blocks by cumulative all-zeros base permutations
   `τ_j`, every vector `v₀` orthogonal to the orbit subspace `V_{Orb(G)}` of the generated group
   `G` satisfies `‖v₀‖₂² - ‖v̂_m‖₂² ≥ (1 / (8 W³)) ‖v₀‖₂²` whenever each block's generator
   transition matrix approximates the uniform transition matrix within `η = 1 / (16 W⁴)`
   entrywise.
2. **Orbit co-rank double induction (`sum_sqrt_normSq_drop_le`)**:
   Lexicographic induction on `(k, m)` where `k = W - |Orb(G)|` is the orbit co-rank bounds the
   total `ℓ²`-drop square-root sum `∑_j √(‖v_{j-1}‖₂² - ‖v_j‖₂²) ≤ K_W(k) ‖v₀ - P_{Orb(G)} v₀‖₂`.
3. **Closure of `SR(W, Perm_W, r, C_perm(W))` (`spineReplacement_perm`) and all-width fooling
   (`inw_fools_permutation_robp`)**:
   Combining the orbit co-rank bound with Vector EML closes `SpineReplacement` by induction on `r`,
   yielding error `≤ |A| (W - |A|) C_perm(W) λ` for all ordered width-`W` permutation ROBPs.

## Main definitions

* `Cslib.Crypto.PRG.RegularWidth4INW.permBeta`, `Cslib.Crypto.PRG.RegularWidth4INW.permK`,
  `Cslib.Crypto.PRG.RegularWidth4INW.permConst`,
  `Cslib.Crypto.PRG.RegularWidth4INW.permLambdaMax`: explicit width-`W` contraction constants.
* `Cslib.Crypto.PRG.RegularWidth4INW.PermBlock`: modular permutation ROBP block with an arbitrary
  finite bit-string sampler (reused by both the all-width permutation bound and the width-4
  `D_4`/odd-run proofs).

## Main results

* `Cslib.Crypto.PRG.RegularWidth4INW.PermBlock.sum_sqrt_normSq_drop_le`: orbit co-rank bound for
  any sequence of `PermBlock W`s.
* `Cslib.Crypto.PRG.RegularWidth4INW.spineReplacement_perm`: closure of `SpineReplacement` for
  permutation ROBPs of any width `W ≥ 2`.
* `Cslib.Crypto.PRG.RegularWidth4INW.inw_fools_permutation_robp`: all-width binary INW fooling for
  ordered permutation ROBPs.

## References

* [R. Impagliazzo, N. Nisan, A. Wigderson, *Pseudorandomness for network
  algorithms*][ImpagliazzoNisanWigderson1994]
* [M. Koucký, P. Nimbhorkar, P. Pudlák, *Pseudorandom Generators for Group Products*][KNP2011]
-/

public section

namespace Cslib.Crypto.PRG.RegularWidth4INW

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Crypto.PRG.INW Cslib.RotationMap Finset
open scoped BigOperators

/-! ### Explicit width-`W` permutation contraction constants -/

/-- Contraction factor `β_W = √(1 - 1 / (8 W³))`. -/
@[expose] noncomputable def permBeta (W : ℕ) : ℝ :=
  Real.sqrt (1 - 1 / (8 * (W : ℝ) ^ 3))

/-- Recursive orbit co-rank constant `K_W(0) = 0`, `K_W(k + 1) = (K_W(k) + 1) / (1 - β_W)`. -/
@[expose] noncomputable def permK (W : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (permK W k + 1) / (1 - permBeta W)

/-- Width-`W` permutation INW constant `C_perm(W) = (√W / 2) * K_W(W - 1)`. -/
@[expose] noncomputable def permConst (W : ℕ) : ℝ :=
  Real.sqrt W / 2 * permK W (W - 1)

/-- Width-`W` spectral threshold `λ_perm(W) = 1 / (16 W⁴ (W - 1) C_perm(W))`. -/
@[expose] noncomputable def permLambdaMax (W : ℕ) : ℝ :=
  1 / (16 * (W : ℝ) ^ 4 * ((W : ℝ) - 1) * permConst W)

private theorem inv_eight_cube_lt_one {W : ℕ} (hW : 2 ≤ W) :
    1 / (8 * (W : ℝ) ^ 3) < 1 := by
  have hW' : (2 : ℝ) ≤ W := by exact_mod_cast hW
  have h8 : (64 : ℝ) ≤ 8 * (W : ℝ) ^ 3 := by
    have hcube : (2 : ℝ) ^ 3 ≤ (W : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hW' 3
    linarith
  rw [div_lt_one (by positivity)]; linarith

theorem permBeta_pos {W : ℕ} (hW : 2 ≤ W) : 0 < permBeta W := by
  unfold permBeta
  exact Real.sqrt_pos.mpr (sub_pos.mpr (inv_eight_cube_lt_one hW))

theorem permBeta_lt_one {W : ℕ} (hW : 2 ≤ W) : permBeta W < 1 := by
  unfold permBeta
  rw [Real.sqrt_lt' (by norm_num)]
  have hW' : (0 : ℝ) < 8 * (W : ℝ) ^ 3 := by positivity
  have hpos : 0 < 1 / (8 * (W : ℝ) ^ 3) := by positivity
  linarith

theorem one_sub_permBeta_pos {W : ℕ} (hW : 2 ≤ W) : 0 < 1 - permBeta W :=
  sub_pos.mpr (permBeta_lt_one hW)

theorem one_sub_permBeta_ge {W : ℕ} (hW : 2 ≤ W) :
    1 / (16 * (W : ℝ) ^ 3) ≤ 1 - permBeta W := by
  have h0 : 0 ≤ 1 - 1 / (8 * (W : ℝ) ^ 3) := by linarith [inv_eight_cube_lt_one hW]
  have hsq : permBeta W ^ 2 = 1 - 1 / (8 * (W : ℝ) ^ 3) := Real.sq_sqrt h0
  have hprod : (1 - permBeta W) * (1 + permBeta W) = 1 / (8 * (W : ℝ) ^ 3) := by
    nlinarith [hsq]
  have hlt2 : 1 + permBeta W ≤ 2 := by linarith [permBeta_lt_one hW]
  have hpos : 0 < 1 + permBeta W := by linarith [permBeta_pos hW]
  have h1 : 1 / (16 * (W : ℝ) ^ 3) * (1 + permBeta W) ≤ 1 / (8 * (W : ℝ) ^ 3) := by
    calc 1 / (16 * (W : ℝ) ^ 3) * (1 + permBeta W)
        ≤ 1 / (16 * (W : ℝ) ^ 3) * 2 := mul_le_mul_of_nonneg_left hlt2 (by positivity)
      _ = 1 / (8 * (W : ℝ) ^ 3) := by field_simp; ring
  nlinarith

theorem permK_nonneg {W : ℕ} (hW : 2 ≤ W) (k : ℕ) : 0 ≤ permK W k := by
  induction k with
  | zero => simp [permK]
  | succ k ih =>
    rw [permK]
    exact div_nonneg (by linarith) (one_sub_permBeta_pos hW).le

theorem permK_pos {W : ℕ} (hW : 2 ≤ W) {k : ℕ} (hk : 1 ≤ k) : 0 < permK W k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [permK]
  exact div_pos (by linarith [permK_nonneg hW m]) (one_sub_permBeta_pos hW)

theorem permK_mono {W : ℕ} (hW : 2 ≤ W) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    permK W k₁ ≤ permK W k₂ := by
  induction k₂ with
  | zero =>
    have : k₁ = 0 := by omega
    subst this; exact le_rfl
  | succ k ih =>
    rcases hk.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have h1 := ih (by omega)
      have hpos := one_sub_permBeta_pos hW
      have hlt1 : 1 - permBeta W < 1 := by linarith [permBeta_pos hW]
      have hstep : permK W k ≤ permK W (k + 1) := by
        rw [permK, le_div_iff₀ hpos]
        have hnn := permK_nonneg hW k
        nlinarith
      exact h1.trans hstep

theorem permK_succ_eq {W : ℕ} (hW : 2 ≤ W) (k : ℕ) :
    permK W k + 1 + permBeta W * permK W (k + 1) = permK W (k + 1) := by
  have hpos : 1 - permBeta W ≠ 0 := (one_sub_permBeta_pos hW).ne'
  have hdef : permK W (k + 1) = (permK W k + 1) / (1 - permBeta W) := rfl
  have hmul : permK W (k + 1) * (1 - permBeta W) = permK W k + 1 := by
    rw [hdef, div_mul_cancel₀ _ hpos]
  linarith

theorem permK_add_one_le_pow {W : ℕ} (hW : 2 ≤ W) (k : ℕ) :
    permK W k + 1 ≤ (16 * (W : ℝ) ^ 3 + 1) ^ k := by
  induction k with
  | zero => simp [permK]
  | succ k ih =>
    have hpos := one_sub_permBeta_pos hW
    have hinv : 1 / (1 - permBeta W) ≤ 16 * (W : ℝ) ^ 3 := by
      rw [div_le_iff₀ hpos]
      have hge := one_sub_permBeta_ge hW
      have h16 : (0 : ℝ) < 16 * (W : ℝ) ^ 3 := by positivity
      have := mul_le_mul_of_nonneg_left hge h16.le
      have hcan : (16 * (W : ℝ) ^ 3) * (1 / (16 * (W : ℝ) ^ 3)) = 1 := by field_simp
      linarith
    have hstep : permK W (k + 1) + 1 ≤ (16 * (W : ℝ) ^ 3 + 1) * (permK W k + 1) := by
      have hnn : 0 ≤ permK W k + 1 := by linarith [permK_nonneg hW k]
      have hdiv : permK W (k + 1) = (permK W k + 1) * (1 / (1 - permBeta W)) := by
        rw [permK, one_div, div_eq_mul_inv]
      have hmul := mul_le_mul_of_nonneg_left hinv hnn
      rw [hdiv]
      linarith [permK_nonneg hW k]
    rw [pow_succ']
    exact hstep.trans (mul_le_mul_of_nonneg_left ih (by positivity))

theorem permBeta_mono {W₁ W₂ : ℕ} (hW₁ : 2 ≤ W₁) (hW : W₁ ≤ W₂) :
    permBeta W₁ ≤ permBeta W₂ := by
  unfold permBeta
  apply Real.sqrt_le_sqrt
  have h1 : (W₁ : ℝ) ≤ W₂ := by exact_mod_cast hW
  have hpos : (0 : ℝ) < W₁ := by positivity
  have hpow : (8 : ℝ) * (W₁ : ℝ) ^ 3 ≤ 8 * (W₂ : ℝ) ^ 3 := by gcongr
  have hdiv : 1 / (8 * (W₂ : ℝ) ^ 3) ≤ 1 / (8 * (W₁ : ℝ) ^ 3) :=
    one_div_le_one_div_of_le (by positivity) hpow
  linarith

theorem permK_mono_width {W₁ W₂ : ℕ} (hW₁ : 2 ≤ W₁) (hW : W₁ ≤ W₂) (k : ℕ) :
    permK W₁ k ≤ permK W₂ k := by
  induction k with
  | zero => simp [permK]
  | succ k ih =>
    have hW₂ : 2 ≤ W₂ := hW₁.trans hW
    rw [permK, permK]
    have hden : 1 - permBeta W₂ ≤ 1 - permBeta W₁ := by linarith [permBeta_mono hW₁ hW]
    exact div_le_div₀ (by linarith [permK_nonneg hW₂ k]) (by linarith)
      (one_sub_permBeta_pos hW₂) hden

theorem permConst_pos {W : ℕ} (hW : 2 ≤ W) : 0 < permConst W := by
  unfold permConst
  have h1 : 0 < Real.sqrt W := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < permK W (W - 1) := permK_pos hW (by omega)
  positivity

theorem permConst_mono {W₁ W₂ : ℕ} (hW₁ : 2 ≤ W₁) (hW : W₁ ≤ W₂) :
    permConst W₁ ≤ permConst W₂ := by
  have hW₂ : 2 ≤ W₂ := hW₁.trans hW
  unfold permConst
  have hsq : Real.sqrt W₁ ≤ Real.sqrt W₂ := Real.sqrt_le_sqrt (by exact_mod_cast hW)
  have hk : permK W₁ (W₁ - 1) ≤ permK W₂ (W₂ - 1) :=
    (permK_mono_width hW₁ hW (W₁ - 1)).trans (permK_mono hW₂ (by omega))
  have hnn1 : 0 ≤ Real.sqrt W₁ / 2 := by positivity
  have hnn2 : 0 ≤ permK W₂ (W₂ - 1) := permK_nonneg hW₂ _
  nlinarith

theorem permLambdaMax_pos {W : ℕ} (hW : 2 ≤ W) : 0 < permLambdaMax W := by
  unfold permLambdaMax
  have hC := permConst_pos hW
  have : (0 : ℝ) < (W : ℝ) - 1 := by cast_linarith
  positivity

/-! ### Elementary orbit partitions and projections on `Fin W` -/

section Orbits

variable {W : ℕ}

/-- The orbit of `u` under a permutation subgroup `H ≤ S_W`. -/
@[expose] noncomputable def orbitFinset (H : Subgroup (Equiv.Perm (Fin W))) (u : Fin W) :
    Finset (Fin W) :=
  open Classical in
  univ.filter fun z => ∃ g ∈ H, g u = z

private theorem mem_orbitFinset {H : Subgroup (Equiv.Perm (Fin W))} {u z : Fin W} :
    z ∈ orbitFinset H u ↔ ∃ g ∈ H, g u = z := by
  classical
  simp [orbitFinset]

private theorem mem_orbitFinset_self (H : Subgroup (Equiv.Perm (Fin W))) (u : Fin W) :
    u ∈ orbitFinset H u :=
  mem_orbitFinset.mpr ⟨1, H.one_mem, rfl⟩

private theorem orbitFinset_eq_of_mem {H : Subgroup (Equiv.Perm (Fin W))} {u z : Fin W}
    (hz : z ∈ orbitFinset H u) : orbitFinset H z = orbitFinset H u := by
  obtain ⟨g, hg, rfl⟩ := mem_orbitFinset.mp hz
  ext y
  simp only [mem_orbitFinset]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h * g, H.mul_mem hh hg, rfl⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h * g⁻¹, H.mul_mem hh (H.inv_mem hg), by simp⟩

private theorem orbitFinset_subset_of_le {H₁ H₂ : Subgroup (Equiv.Perm (Fin W))} (hle : H₁ ≤ H₂)
    (u : Fin W) : orbitFinset H₁ u ⊆ orbitFinset H₂ u := fun _ hz => by
  obtain ⟨g, hg, rfl⟩ := mem_orbitFinset.mp hz
  exact mem_orbitFinset.mpr ⟨g, hle hg, rfl⟩

private theorem orbitFinset_disjoint_or_eq (H : Subgroup (Equiv.Perm (Fin W))) (u v : Fin W) :
    Disjoint (orbitFinset H u) (orbitFinset H v) ∨ orbitFinset H u = orbitFinset H v := by
  by_cases h : ∃ z, z ∈ orbitFinset H u ∧ z ∈ orbitFinset H v
  · obtain ⟨z, hzu, hzv⟩ := h
    right
    rw [← orbitFinset_eq_of_mem hzu, orbitFinset_eq_of_mem hzv]
  · left
    rw [Finset.disjoint_left]
    intro z hzu hzv
    exact h ⟨z, hzu, hzv⟩

/-- Number of orbits of `H ≤ S_W` on `Fin W`. -/
@[expose] noncomputable def numOrbits (H : Subgroup (Equiv.Perm (Fin W))) : ℕ :=
  open Classical in
  #(univ.image (orbitFinset H))

/-- Orbit co-rank `W - |Orb(H)|`. -/
@[expose] noncomputable def orbitCoRank (H : Subgroup (Equiv.Perm (Fin W))) : ℕ :=
  W - numOrbits H

private theorem numOrbits_le (H : Subgroup (Equiv.Perm (Fin W))) : numOrbits H ≤ W := by
  classical
  exact (Finset.card_image_le).trans (by simp)

private theorem numOrbits_pos (hW : 0 < W) (H : Subgroup (Equiv.Perm (Fin W))) :
    0 < numOrbits H := by
  classical
  have hne : (univ : Finset (Fin W)).Nonempty := ⟨⟨0, hW⟩, mem_univ _⟩
  exact Finset.card_pos.mpr (hne.image (orbitFinset H))

private theorem orbitCoRank_le (hW : 1 ≤ W) (H : Subgroup (Equiv.Perm (Fin W))) :
    orbitCoRank H ≤ W - 1 := by
  have := numOrbits_pos (by omega : 0 < W) H
  unfold orbitCoRank
  omega

private noncomputable def orbitMergeMap (H₂ : Subgroup (Equiv.Perm (Fin W))) :
    Finset (Fin W) → Finset (Fin W) :=
  fun O => if h : O.Nonempty then orbitFinset H₂ h.choose else ∅

private theorem orbitMergeMap_apply {H₁ H₂ : Subgroup (Equiv.Perm (Fin W))} (hle : H₁ ≤ H₂)
    (u : Fin W) : orbitMergeMap H₂ (orbitFinset H₁ u) = orbitFinset H₂ u := by
  have hne : (orbitFinset H₁ u).Nonempty := ⟨u, mem_orbitFinset_self H₁ u⟩
  simp only [orbitMergeMap, dite_eq_left hne]
  exact orbitFinset_eq_of_mem (orbitFinset_subset_of_le hle u hne.choose_spec)

private theorem image_orbitFinset_subset_merge {H₁ H₂ : Subgroup (Equiv.Perm (Fin W))}
    (hle : H₁ ≤ H₂) :
    univ.image (orbitFinset H₂) ⊆ (univ.image (orbitFinset H₁)).image (orbitMergeMap H₂) := by
  intro O₂ hO₂
  obtain ⟨u, _, rfl⟩ := mem_image.mp hO₂
  exact mem_image.mpr ⟨orbitFinset H₁ u, mem_image_of_mem _ (mem_univ u), orbitMergeMap_apply hle u⟩

private theorem numOrbits_anti {H₁ H₂ : Subgroup (Equiv.Perm (Fin W))} (hle : H₁ ≤ H₂) :
    numOrbits H₂ ≤ numOrbits H₁ := by
  unfold numOrbits
  exact (Finset.card_le_card (image_orbitFinset_subset_merge hle)).trans Finset.card_image_le

private theorem orbitFinset_eq_of_le_of_numOrbits_eq {H₁ H₂ : Subgroup (Equiv.Perm (Fin W))}
    (hle : H₁ ≤ H₂) (hcard : numOrbits H₁ = numOrbits H₂) (u : Fin W) :
    orbitFinset H₁ u = orbitFinset H₂ u := by
  have hsub := image_orbitFinset_subset_merge hle
  have hcard_eq : #((univ.image (orbitFinset H₁)).image (orbitMergeMap H₂)) =
      #(univ.image (orbitFinset H₁)) := by
    have h1 := Finset.card_le_card hsub
    have h2 : #((univ.image (orbitFinset H₁)).image (orbitMergeMap H₂)) ≤
        #(univ.image (orbitFinset H₁)) := Finset.card_image_le
    unfold numOrbits at hcard
    omega
  have hinj : Set.InjOn (orbitMergeMap H₂) (univ.image (orbitFinset H₁) : Set (Finset (Fin W))) :=
    Finset.injOn_of_card_image_eq hcard_eq
  refine Finset.Subset.antisymm (orbitFinset_subset_of_le hle u) fun z hz => ?_
  have hf_same : orbitMergeMap H₂ (orbitFinset H₁ z) = orbitMergeMap H₂ (orbitFinset H₁ u) := by
    rw [orbitMergeMap_apply hle z, orbitMergeMap_apply hle u, orbitFinset_eq_of_mem hz]
  have heq : orbitFinset H₁ z = orbitFinset H₁ u :=
    hinj (mem_image_of_mem _ (mem_univ z)) (mem_image_of_mem _ (mem_univ u)) hf_same
  rw [← heq]
  exact mem_orbitFinset_self H₁ z

private theorem numOrbits_bot : numOrbits (⊥ : Subgroup (Equiv.Perm (Fin W))) = W := by
  unfold numOrbits
  have horb (u : Fin W) : orbitFinset (⊥ : Subgroup (Equiv.Perm (Fin W))) u = {u} := by
    ext z; simp [mem_orbitFinset, Subgroup.mem_bot, eq_comm]
  have himg : univ.image (orbitFinset (⊥ : Subgroup (Equiv.Perm (Fin W)))) =
      univ.image (fun u : Fin W => ({u} : Finset (Fin W))) :=
    image_congr fun u _ => horb u
  rw [himg, Finset.card_image_of_injective _ Finset.singleton_injective, card_univ,
    Fintype.card_fin]

private theorem orbitCoRank_eq_zero_imp {H : Subgroup (Equiv.Perm (Fin W))}
    (h0 : orbitCoRank H = 0) {g : Equiv.Perm (Fin W)} (hg : g ∈ H) : g = 1 := by
  have hnum : numOrbits H = W := by
    have hle := numOrbits_le H
    unfold orbitCoRank at h0
    omega
  have heq := orbitFinset_eq_of_le_of_numOrbits_eq (bot_le : (⊥ : Subgroup _) ≤ H)
    (by rw [numOrbits_bot, hnum])
  refine Equiv.ext fun u => ?_
  have hmem : g u ∈ orbitFinset H u := mem_orbitFinset.mpr ⟨g, hg, rfl⟩
  rw [← heq u] at hmem
  obtain ⟨k, hk, hku⟩ := mem_orbitFinset.mp hmem
  rw [Subgroup.mem_bot] at hk
  subst hk
  simpa only [Equiv.Perm.coe_one, id_eq] using hku.symm

/-- Orthogonal projection onto the subspace `V_{Orb(H)}` of functions constant on each orbit. -/
@[expose] noncomputable def orbitProj (H : Subgroup (Equiv.Perm (Fin W))) (v : Fin W → ℝ) :
    Fin W → ℝ :=
  fun u => (∑ z ∈ orbitFinset H u, v z) / #(orbitFinset H u)

private theorem orbitProj_eq_of_mem {H : Subgroup (Equiv.Perm (Fin W))} (v : Fin W → ℝ)
    {u z : Fin W} (hz : z ∈ orbitFinset H u) : orbitProj H v z = orbitProj H v u := by
  simp only [orbitProj, orbitFinset_eq_of_mem hz]

private theorem sum_orbit_sub_orbitProj (H : Subgroup (Equiv.Perm (Fin W))) (v : Fin W → ℝ)
    (u : Fin W) : ∑ z ∈ orbitFinset H u, (v z - orbitProj H v z) = 0 := by
  have hconst : ∑ z ∈ orbitFinset H u, orbitProj H v z = ∑ z ∈ orbitFinset H u, v z := by
    calc ∑ z ∈ orbitFinset H u, orbitProj H v z
        = ∑ _z ∈ orbitFinset H u, orbitProj H v u :=
          sum_congr rfl fun z hz => orbitProj_eq_of_mem v hz
      _ = (#(orbitFinset H u) : ℝ) * ((∑ z ∈ orbitFinset H u, v z) / #(orbitFinset H u)) := by
          rw [sum_const, nsmul_eq_mul, orbitProj]
      _ = ∑ z ∈ orbitFinset H u, v z := by
          have hpos : (#(orbitFinset H u) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨u, mem_orbitFinset_self H u⟩)
          field_simp
  rw [sum_sub_distrib, hconst, sub_self]

private theorem sum_eq_sum_orbits (H : Subgroup (Equiv.Perm (Fin W))) (f : Fin W → ℝ) :
    ∑ u : Fin W, f u = ∑ O ∈ (by classical exact univ.image (orbitFinset H)), ∑ z ∈ O, f z := by
  classical
  have hbi : (univ.image (orbitFinset H)).biUnion id = (univ : Finset (Fin W)) := by
    ext u
    simp only [mem_biUnion, mem_image, mem_univ, true_and, id_eq, iff_true]
    exact ⟨orbitFinset H u, ⟨u, rfl⟩, mem_orbitFinset_self H u⟩
  have hdisj : Set.PairwiseDisjoint (univ.image (orbitFinset H) : Set (Finset (Fin W))) id := by
    intro O₁ hO₁ O₂ hO₂ hne
    obtain ⟨u₁, _, rfl⟩ := mem_image.mp hO₁
    obtain ⟨u₂, _, rfl⟩ := mem_image.mp hO₂
    rcases orbitFinset_disjoint_or_eq H u₁ u₂ with hd | heq
    · exact hd
    · exact absurd heq hne
  conv_lhs => rw [← hbi]
  exact Finset.sum_biUnion hdisj

private theorem sum_orbitProj_mul_sub (H : Subgroup (Equiv.Perm (Fin W))) (v : Fin W → ℝ) :
    ∑ u : Fin W, (v u - orbitProj H v u) * orbitProj H v u = 0 := by
  classical
  rw [sum_eq_sum_orbits H]
  refine sum_eq_zero fun O hO => ?_
  obtain ⟨u, _, rfl⟩ := mem_image.mp hO
  calc ∑ z ∈ orbitFinset H u, (v z - orbitProj H v z) * orbitProj H v z
      = ∑ z ∈ orbitFinset H u, (v z - orbitProj H v z) * orbitProj H v u :=
        sum_congr rfl fun z hz => by rw [orbitProj_eq_of_mem v hz]
    _ = (∑ z ∈ orbitFinset H u, (v z - orbitProj H v z)) * orbitProj H v u := (sum_mul ..).symm
    _ = 0 := by rw [sum_orbit_sub_orbitProj, zero_mul]

private theorem normSq_eq_sub_orbitProj_add (H : Subgroup (Equiv.Perm (Fin W))) (v : Fin W → ℝ) :
    ∑ u : Fin W, v u ^ 2 =
      ∑ u : Fin W, (v u - orbitProj H v u) ^ 2 + ∑ u : Fin W, orbitProj H v u ^ 2 := by
  have hpt (u : Fin W) :
      v u ^ 2 = (v u - orbitProj H v u) ^ 2 + orbitProj H v u ^ 2 +
        2 * ((v u - orbitProj H v u) * orbitProj H v u) := by ring
  simp_rw [hpt, sum_add_distrib, ← mul_sum, sum_orbitProj_mul_sub, mul_zero, add_zero]

private theorem normSq_sub_orbitProj_le (H : Subgroup (Equiv.Perm (Fin W))) (v : Fin W → ℝ) :
    ∑ u : Fin W, (v u - orbitProj H v u) ^ 2 ≤ ∑ u : Fin W, v u ^ 2 := by
  have hnn : 0 ≤ ∑ u : Fin W, orbitProj H v u ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith [normSq_eq_sub_orbitProj_add H v]

private theorem orbitProj_eq_zero_of_sub (H : Subgroup (Equiv.Perm (Fin W))) (v : Fin W → ℝ) :
    orbitProj H (fun u => v u - orbitProj H v u) = 0 := by
  funext u
  change (∑ z ∈ orbitFinset H u, (v z - orbitProj H v z)) / #(orbitFinset H u) = 0
  rw [sum_orbit_sub_orbitProj, zero_div]

/-- Permutation transition matrix `(1[g u = v])`. -/
@[expose] def permMat (g : Equiv.Perm (Fin W)) (u v : Fin W) : ℝ :=
  if g u = v then 1 else 0

private theorem vecMulMat_permMat (v : Fin W → ℝ) (g : Equiv.Perm (Fin W)) (z : Fin W) :
    vecMulMat v (permMat g) z = v (g.symm z) := by
  simp only [vecMulMat, permMat]
  rw [Finset.sum_eq_single (g.symm z)]
  · simp
  · intro u _ hu
    have hne : g u ≠ z := fun h => hu (by rw [← h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (mem_univ _) h

private theorem normSq_vecMulMat_permMat (v : Fin W → ℝ) (g : Equiv.Perm (Fin W)) :
    ∑ z : Fin W, vecMulMat v (permMat g) z ^ 2 = ∑ z : Fin W, v z ^ 2 := by
  simp_rw [vecMulMat_permMat]
  exact Equiv.sum_comp g.symm fun z => v z ^ 2

private theorem normSq_vecMulMat_expect_perm_le {S : Type*} [Fintype S] [Nonempty S]
    (v : Fin W → ℝ) (gs : S → Equiv.Perm (Fin W)) :
    let P : Fin W → Fin W → ℝ := fun u z => 𝔼 s : S, permMat (gs s) u z
    ∑ z : Fin W, vecMulMat v P z ^ 2 ≤ ∑ z : Fin W, v z ^ 2 := by
  intro P
  have hrow (z : Fin W) : vecMulMat v P z = 𝔼 s : S, vecMulMat v (permMat (gs s)) z := by
    simp only [vecMulMat, P, ← mul_expect, expect_sum_comm]
  simp_rw [hrow]
  have hjensen (z : Fin W) :
      (𝔼 s : S, vecMulMat v (permMat (gs s)) z) ^ 2 ≤
        𝔼 s : S, vecMulMat v (permMat (gs s)) z ^ 2 := by
    have hcs := expect_mul_sq_le_sq_mul_sq (univ : Finset S)
      (fun s => vecMulMat v (permMat (gs s)) z) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Fintype.expect_const] at hcs
    linarith
  calc ∑ z : Fin W, (𝔼 s : S, vecMulMat v (permMat (gs s)) z) ^ 2
      ≤ ∑ z : Fin W, 𝔼 s : S, vecMulMat v (permMat (gs s)) z ^ 2 :=
        sum_le_sum fun z _ => hjensen z
    _ = 𝔼 s : S, ∑ z : Fin W, vecMulMat v (permMat (gs s)) z ^ 2 := (expect_sum_comm ..).symm
    _ = 𝔼 _s : S, ∑ z : Fin W, v z ^ 2 :=
        expect_congr rfl fun s _ => normSq_vecMulMat_permMat v (gs s)
    _ = ∑ z : Fin W, v z ^ 2 := Fintype.expect_const _

private theorem orbitProj_vecMulMat_expect_perm {S : Type*} [Fintype S] [Nonempty S]
    {H : Subgroup (Equiv.Perm (Fin W))} (v : Fin W → ℝ) (gs : S → Equiv.Perm (Fin W))
    (hgs : ∀ s, gs s ∈ H) :
    let P : Fin W → Fin W → ℝ := fun u z => 𝔼 s : S, permMat (gs s) u z
    orbitProj H (vecMulMat v P) = orbitProj H v ∧ vecMulMat (orbitProj H v) P = orbitProj H v := by
  intro P
  have hrow (w : Fin W → ℝ) (z : Fin W) :
      vecMulMat w P z = 𝔼 s : S, w ((gs s).symm z) := by
    simp only [vecMulMat, P]
    simp_rw [mul_expect]
    rw [← expect_sum_comm]
    exact expect_congr rfl fun s _ => vecMulMat_permMat w (gs s) z
  constructor
  · funext u
    simp only [orbitProj]
    congr 1
    simp_rw [hrow v]
    rw [← expect_sum_comm]
    have hinv (s : S) : ∑ z ∈ orbitFinset H u, v ((gs s).symm z) = ∑ z ∈ orbitFinset H u, v z := by
      refine Finset.sum_bij (fun z _ => (gs s).symm z) ?_ ?_ ?_ ?_
      · intro z hz
        obtain ⟨k, hk, rfl⟩ := mem_orbitFinset.mp hz
        exact mem_orbitFinset.mpr ⟨(gs s)⁻¹ * k, H.mul_mem (H.inv_mem (hgs s)) hk, rfl⟩
      · intro a _ b _ hab; exact (gs s).symm.injective hab
      · intro y hy
        refine ⟨gs s y, ?_, by simp⟩
        obtain ⟨k, hk, rfl⟩ := mem_orbitFinset.mp hy
        exact mem_orbitFinset.mpr ⟨gs s * k, H.mul_mem (hgs s) hk, rfl⟩
      · intro _ _; rfl
    exact (expect_congr rfl fun s _ => hinv s).trans (Fintype.expect_const _)
  · funext z
    rw [hrow (orbitProj H v)]
    have hconst (s : S) : orbitProj H v ((gs s).symm z) = orbitProj H v z :=
      orbitProj_eq_of_mem v (mem_orbitFinset.mpr ⟨(gs s)⁻¹, H.inv_mem (hgs s), rfl⟩)
    exact (expect_congr rfl fun s _ => hconst s).trans (Fintype.expect_const _)

end Orbits

/-! ### Modular `PermBlock` and gap-cut orbit contraction -/

/-- A permutation ROBP block of width `W` paired with an arbitrary finite bit-string sampler.
Used uniformly for the all-width permutation bound, pure-permutation runs, lifted `D_4`
even-subspace runs, and forward odd/even class runs. -/
structure PermBlock (W : ℕ) where
  /-- Number of internal permutation layers. -/
  len : ℕ
  /-- Internal permutation transition at each layer and bit. -/
  layer : Fin len → Bool → Equiv.Perm (Fin W)
  /-- Sample space generating inputs to this block. -/
  Seed : Type
  /-- Finiteness of `Seed`. -/
  [instFintypeSeed : Fintype Seed]
  /-- Nonemptiness of `Seed`. -/
  [instNonemptySeed : Nonempty Seed]
  /-- Input bit-string sampler. -/
  sample : Seed → BitString len

attribute [instance] PermBlock.instFintypeSeed PermBlock.instNonemptySeed

namespace PermBlock

variable {W : ℕ}

/-- Forward permutation computed by block `B` on bit string `x`. -/
@[expose] def evalPerm (B : PermBlock W) (x : BitString B.len) : Equiv.Perm (Fin W) :=
  Fin.foldl B.len (fun σ i => B.layer i (x i) * σ) 1

/-- All-zeros base permutation `σ = M_B(0^{len})`. -/
@[expose] def basePerm (B : PermBlock W) : Equiv.Perm (Fin W) :=
  B.evalPerm (fun _ => false)

/-- Generator transition matrix `M̃_B(u, v) = 𝔼_s 1[B.evalPerm (B.sample s) u = v]`. -/
@[expose] noncomputable def genMat (B : PermBlock W) (u v : Fin W) : ℝ :=
  𝔼 s : B.Seed, if B.evalPerm (B.sample s) u = v then 1 else 0

/-- Uniform transition matrix `M̄_B(u, v) = 𝔼_x 1[B.evalPerm x u = v]`. -/
@[expose] noncomputable def unifMat (B : PermBlock W) (u v : Fin W) : ℝ :=
  𝔼 x : BitString B.len, if B.evalPerm x u = v then 1 else 0

theorem genMat_eq_expect_permMat (B : PermBlock W) (u v : Fin W) :
    B.genMat u v = 𝔼 s : B.Seed, permMat (B.evalPerm (B.sample s)) u v := rfl

theorem unifMat_eq_expect_permMat (B : PermBlock W) (u v : Fin W) :
    B.unifMat u v = 𝔼 x : BitString B.len, permMat (B.evalPerm x) u v := rfl

/-- Cumulative all-zeros base permutation `τ_j = σ_{j-1} * ... * σ_0`. -/
@[expose] def cumBase {m : ℕ} (B : Fin m → PermBlock W) : (j : ℕ) → j ≤ m → Equiv.Perm (Fin W)
  | 0, _ => 1
  | j + 1, hj => (B ⟨j, hj⟩).basePerm * cumBase B j (Nat.le_of_lt hj)

/-- Conjugated permutation `τ_{j+1}⁻¹ * M_{L_j}(x) * τ_j` (equals `1` on `x = 0`). -/
@[expose] def conjPerm {m : ℕ} (B : Fin m → PermBlock W) (j : Fin m)
    (x : BitString (B j).len) : Equiv.Perm (Fin W) :=
  (cumBase B (j.val + 1) j.isLt).symm * (B j).evalPerm x * cumBase B j.val (Nat.le_of_lt j.isLt)

/-- Subgroup generated by all conjugated permutations across blocks `0, ..., m - 1`. -/
@[expose] def blockSubgroup {m : ℕ} (B : Fin m → PermBlock W) : Subgroup (Equiv.Perm (Fin W)) :=
  Subgroup.closure {g | ∃ (j : Fin m) (x : BitString (B j).len), g = conjPerm B j x}

/-- Evolution `v_j = v₀ M̃_0 ⋯ M̃_{j-1}` along a sequence of `m` permutation blocks. -/
@[expose] noncomputable def evolVec {m : ℕ} (B : Fin m → PermBlock W) (v₀ : Fin W → ℝ) :
    (j : ℕ) → j ≤ m → Fin W → ℝ
  | 0, _ => v₀
  | j + 1, hj => vecMulMat (evolVec B v₀ j (Nat.le_of_lt hj)) (B ⟨j, hj⟩).genMat

/-- Conjugated evolution `v̂_j(u) = v_j(τ_j u)`. -/
private noncomputable def conjVec {m : ℕ} (B : Fin m → PermBlock W) (v₀ : Fin W → ℝ)
    (j : ℕ) (hj : j ≤ m) : Fin W → ℝ :=
  fun u => evolVec B v₀ j hj (cumBase B j hj u)

private theorem normSq_conjVec {m : ℕ} (B : Fin m → PermBlock W) (v₀ : Fin W → ℝ)
    (j : ℕ) (hj : j ≤ m) :
    ∑ u : Fin W, conjVec B v₀ j hj u ^ 2 = ∑ u : Fin W, evolVec B v₀ j hj u ^ 2 :=
  Equiv.sum_comp (cumBase B j hj) fun u => evolVec B v₀ j hj u ^ 2

private theorem conjVec_zero {m : ℕ} (B : Fin m → PermBlock W) (v₀ : Fin W → ℝ) :
    conjVec B v₀ 0 (Nat.zero_le m) = v₀ := rfl

private theorem conjVec_succ {m : ℕ} (B : Fin m → PermBlock W) (v₀ : Fin W → ℝ)
    (j : Fin m) :
    conjVec B v₀ (j.val + 1) j.isLt =
      vecMulMat (conjVec B v₀ j.val (Nat.le_of_lt j.isLt))
        (fun u z => 𝔼 s : (B j).Seed, permMat (conjPerm B j ((B j).sample s)) u z) := by
  funext z
  simp only [conjVec, evolVec, vecMulMat, genMat]
  rw [← Equiv.sum_comp (cumBase B j.val (Nat.le_of_lt j.isLt))]
  refine sum_congr rfl fun u _ => ?_
  congr 1
  refine expect_congr rfl fun s _ => ?_
  dsimp only [permMat, conjPerm]
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  exact if_congr
    ⟨fun h => by rw [h, Equiv.symm_apply_apply],
      fun h => by rw [← h, Equiv.apply_symm_apply]⟩ rfl rfl

private theorem normSq_evolVec_anti {m : ℕ} (B : Fin m → PermBlock W) (v₀ : Fin W → ℝ)
    (j : Fin m) :
    ∑ u : Fin W, evolVec B v₀ (j.val + 1) j.isLt u ^ 2 ≤
      ∑ u : Fin W, evolVec B v₀ j.val (Nat.le_of_lt j.isLt) u ^ 2 := by
  exact normSq_vecMulMat_expect_perm_le _ fun s => (B j).evalPerm ((B j).sample s)

private theorem normSq_conjVec_anti_le {m : ℕ} (B : Fin m → PermBlock W) (v₀ : Fin W → ℝ)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) :
    ∑ u : Fin W, conjVec B v₀ j hj u ^ 2 ≤ ∑ u : Fin W, conjVec B v₀ i (hij.trans hj) u ^ 2 := by
  rw [normSq_conjVec, normSq_conjVec]
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; exact le_rfl
  | succ j ih =>
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (normSq_evolVec_anti B v₀ ⟨j, hj⟩).trans (ih (by omega) (by omega))

/-- Internal cumulative bit-0 bases inside a single block `B` starting from `τ`. -/
private def innerBase (B : PermBlock W) (τ : Equiv.Perm (Fin W)) :
    (t : ℕ) → t ≤ B.len → Equiv.Perm (Fin W)
  | 0, _ => τ
  | t + 1, ht => B.layer ⟨t, ht⟩ false * innerBase B τ t (Nat.le_of_lt ht)

private theorem innerBase_eq_evalPerm_mul (B : PermBlock W) (τ : Equiv.Perm (Fin W)) :
    ∀ (t : ℕ) (ht : t ≤ B.len),
      innerBase B τ t ht =
        Fin.foldl t (fun σ i => B.layer ⟨i.val, by omega⟩ false * σ) 1 * τ
  | 0, _ => by simp [innerBase]
  | t + 1, ht => by
    rw [innerBase, innerBase_eq_evalPerm_mul B τ t (Nat.le_of_lt ht), Fin.foldl_succ_last,
      ← mul_assoc]
    rfl

private theorem innerBase_end (B : PermBlock W) (τ : Equiv.Perm (Fin W)) :
    innerBase B τ B.len le_rfl = B.basePerm * τ := by
  rw [innerBase_eq_evalPerm_mul B τ B.len le_rfl]
  rfl

/-- Internal conjugated bit-1 permutation `π_t = γ_{t+1}⁻¹ * δ_{t,1} * γ_t`. -/
private def innerPi (B : PermBlock W) (τ : Equiv.Perm (Fin W)) (t : Fin B.len) :
    Equiv.Perm (Fin W) :=
  (innerBase B τ (t.val + 1) t.isLt).symm * B.layer t true *
    innerBase B τ t.val (Nat.le_of_lt t.isLt)

/-- Telescoping factorization: `γ_t⁻¹ * prefix(x, t) * τ = ∏_{s < t} π_s^{x_s}`. -/
private theorem inner_telescope (B : PermBlock W) (τ : Equiv.Perm (Fin W)) (x : BitString B.len) :
    ∀ (t : ℕ) (ht : t ≤ B.len),
      (innerBase B τ t ht).symm *
          Fin.foldl t (fun σ i => B.layer ⟨i.val, by omega⟩ (x ⟨i.val, by omega⟩) * σ) 1 * τ =
        Fin.foldl t (fun σ i =>
          (if x ⟨i.val, by omega⟩ then innerPi B τ ⟨i.val, by omega⟩ else 1) * σ) 1
  | 0, _ => by ext u; simp [innerBase]
  | t + 1, ht => by
    have ih := inner_telescope B τ x t (Nat.le_of_lt ht)
    simp only [Fin.foldl_succ_last, Fin.val_castSucc, Fin.val_last]
    rw [← ih]
    set γt := innerBase B τ t (Nat.le_of_lt ht)
    set γt1 := innerBase B τ (t + 1) ht
    set F := Fin.foldl t (fun σ i => B.layer ⟨i.val, by omega⟩ (x ⟨i.val, by omega⟩) * σ) 1
    have hstep : γt1.symm * B.layer ⟨t, ht⟩ (x ⟨t, ht⟩) * γt =
        if x ⟨t, ht⟩ then innerPi B τ ⟨t, ht⟩ else 1 := by
      cases hx : x ⟨t, ht⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        change (B.layer ⟨t, ht⟩ false * γt).symm * B.layer ⟨t, ht⟩ false * γt = 1
        refine Equiv.ext fun u => ?_
        change ((B.layer ⟨t, ht⟩ false * γt).symm (B.layer ⟨t, ht⟩ false (γt u))) = u
        rw [← Equiv.Perm.mul_apply (B.layer ⟨t, ht⟩ false) γt u, Equiv.symm_apply_apply]
      · simp only [↓reduceIte, innerPi, γt, γt1]
    have hcancel : (γt1.symm * B.layer ⟨t, ht⟩ (x ⟨t, ht⟩) * γt) * (γt.symm * F * τ) =
        γt1.symm * (B.layer ⟨t, ht⟩ (x ⟨t, ht⟩) * F) * τ := by
      refine Equiv.ext fun u => ?_
      simp [Equiv.Perm.mul_apply]
    rw [← hstep, hcancel]

private theorem innerPi_eq_conjPerm {m : ℕ} (B : Fin m → PermBlock W) (j : Fin m)
    (t : Fin (B j).len) :
    innerPi (B j) (cumBase B j.val (Nat.le_of_lt j.isLt)) t =
      conjPerm B j (fun i => decide (i = t)) := by
  set τ := cumBase B j.val (Nat.le_of_lt j.isLt)
  have htel := inner_telescope (B j) τ (fun i => decide (i = t)) (B j).len le_rfl
  have hend : innerBase (B j) τ (B j).len le_rfl = cumBase B (j.val + 1) j.isLt :=
    innerBase_end (B j) τ
  rw [hend] at htel
  have hfold : ∀ (k : ℕ) (hk : k ≤ (B j).len),
      Fin.foldl k (fun σ i =>
        (if decide ((⟨i.val, by omega⟩ : Fin (B j).len) = t)
          then innerPi (B j) τ ⟨i.val, by omega⟩ else 1) * σ) 1 =
      if t.val < k then innerPi (B j) τ t else 1 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      simp only [Fin.foldl_succ_last, Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_lt hk)]
      by_cases htk : t.val < k
      · have hne : (⟨k, hk⟩ : Fin (B j).len) ≠ t := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        have hlt : t.val < k + 1 := by omega
        simp [hne, htk, hlt]
      · by_cases heq : t.val = k
        · have hfeq : (⟨k, hk⟩ : Fin (B j).len) = t := Fin.ext heq.symm
          have hlt : t.val < k + 1 := by omega
          simp [hfeq, htk, hlt]
        · have hne : (⟨k, hk⟩ : Fin (B j).len) ≠ t := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          have hnot : ¬ t.val < k + 1 := by omega
          simp [hne, htk, hnot]
  simp only [hfold (B j).len le_rfl, t.isLt, ↓reduceIte] at htel
  exact htel.symm

/-- Recursive uniform internal walk `w_0 = v`, `w_{t+1}(z) = (w_t(z) + w_t(π_t⁻¹ z)) / 2`. -/
private noncomputable def innerWalk (B : PermBlock W) (τ : Equiv.Perm (Fin W)) (v : Fin W → ℝ) :
    (t : ℕ) → t ≤ B.len → Fin W → ℝ
  | 0, _ => v
  | t + 1, ht => fun z =>
      (innerWalk B τ v t (Nat.le_of_lt ht) z +
        innerWalk B τ v t (Nat.le_of_lt ht) ((innerPi B τ ⟨t, ht⟩).symm z)) / 2

private theorem innerWalk_eq_expect (B : PermBlock W) (τ : Equiv.Perm (Fin W)) (v : Fin W → ℝ) :
    ∀ (t : ℕ) (ht : t ≤ B.len) (z : Fin W),
      innerWalk B τ v t ht z =
        𝔼 x : BitString t,
          v ((Fin.foldl t (fun σ i =>
            (if x i then innerPi B τ ⟨i.val, by omega⟩ else 1) * σ) 1).symm z)
  | 0, _, z => by simp [innerWalk]; rfl
  | t + 1, ht, z => by
    let e : BitString t × Bool ≃ BitString (t + 1) :=
      { toFun := fun p i => if h : i.val < t then p.1 ⟨i.val, h⟩ else p.2
        invFun := fun y => (fun i => y ⟨i.val, by omega⟩, y ⟨t, Nat.lt_succ_self t⟩)
        left_inv := fun ⟨x, b⟩ => by
          refine Prod.ext (funext fun i => ?_) ?_
          · dsimp only
            rw [dite_eq_left i.isLt]
          · dsimp only
            rw [dite_eq_right (lt_irrefl t)]
        right_inv := fun y => by
          funext i; dsimp only
          split_ifs with h
          · rfl
          · congr 1; exact Fin.ext (by have := i.isLt; dsimp only; omega) }
    rw [innerWalk]
    dsimp only
    rw [innerWalk_eq_expect B τ v t (Nat.le_of_lt ht) z,
      innerWalk_eq_expect B τ v t (Nat.le_of_lt ht) ((innerPi B τ ⟨t, ht⟩).symm z)]
    rw [← Fintype.expect_equiv e
      (fun p => v ((Fin.foldl (t + 1) (fun σ i =>
        (if e p i then innerPi B τ ⟨i.val, by omega⟩ else 1) * σ) 1).symm z)) _ (fun _ => rfl),
      Fintype.expect_prod_type]
    have hsplit (x : BitString t) :
        (𝔼 b : Bool, v ((Fin.foldl (t + 1) (fun σ i =>
          (if e (x, b) i then innerPi B τ ⟨i.val, by omega⟩ else 1) * σ) 1).symm z)) =
        (v ((Fin.foldl t (fun σ i =>
            (if x i then innerPi B τ ⟨i.val, by omega⟩ else 1) * σ) 1).symm z) +
          v ((Fin.foldl t (fun σ i =>
            (if x i then innerPi B τ ⟨i.val, by omega⟩ else 1) * σ) 1).symm
              ((innerPi B τ ⟨t, ht⟩).symm z))) / 2 := by
      have hcast (b : Bool) :
          Fin.foldl (t + 1) (fun σ i =>
            (if e (x, b) i then innerPi B τ ⟨i.val, by omega⟩ else 1) * σ) 1 =
          (if b then innerPi B τ ⟨t, ht⟩ else 1) *
            Fin.foldl t (fun σ i => (if x i then innerPi B τ ⟨i.val, by omega⟩ else 1) * σ) 1 := by
        rw [Fin.foldl_succ_last]
        have hlast : e (x, b) (Fin.last t) = b := by
          simp only [e, Equiv.coe_fn_mk, Fin.val_last, lt_irrefl, ↓reduceDIte]
        have hinit (i : Fin t) : e (x, b) i.castSucc = x i := by
          simp only [e, Equiv.coe_fn_mk, Fin.val_castSucc, i.isLt, ↓reduceDIte]
        simp only [hlast, hinit, Fin.val_castSucc, Fin.val_last]
      rw [Fintype.expect_bool]
      congr 1; congr 1
      · rw [hcast false]
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      · rw [hcast true]
        simp only [↓reduceIte]
        congr 1
    simp_rw [hsplit]
    rw [← expect_add_distrib, ← expect_div]

private theorem innerWalk_end_eq_unif {m : ℕ} (B : Fin m → PermBlock W) (j : Fin m)
    (v : Fin W → ℝ) :
    innerWalk (B j) (cumBase B j.val (Nat.le_of_lt j.isLt)) v (B j).len le_rfl =
      vecMulMat v (fun u z => 𝔼 x : BitString (B j).len, permMat (conjPerm B j x) u z) := by
  funext z
  set τ := cumBase B j.val (Nat.le_of_lt j.isLt)
  rw [innerWalk_eq_expect (B j) τ v (B j).len le_rfl z]
  simp only [vecMulMat]
  simp_rw [mul_expect]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  change _ = vecMulMat v (permMat (conjPerm B j x)) z
  rw [vecMulMat_permMat]
  have htel := inner_telescope (B j) τ x (B j).len le_rfl
  rw [innerBase_end] at htel
  have heq : conjPerm B j x =
      Fin.foldl (B j).len (fun σ i => (if x i then innerPi (B j) τ i else 1) * σ) 1 := htel
  rw [heq]

private theorem innerWalk_normSq_drop (B : PermBlock W) (τ : Equiv.Perm (Fin W)) (v : Fin W → ℝ)
    (t : Fin B.len) :
    (∑ z : Fin W, innerWalk B τ v t.val (Nat.le_of_lt t.isLt) z ^ 2) -
      (∑ z : Fin W, innerWalk B τ v (t.val + 1) t.isLt z ^ 2) =
    (1 / 4 : ℝ) * ∑ z : Fin W,
      (innerWalk B τ v t.val (Nat.le_of_lt t.isLt) z -
        innerWalk B τ v t.val (Nat.le_of_lt t.isLt) ((innerPi B τ t).symm z)) ^ 2 := by
  set w := innerWalk B τ v t.val (Nat.le_of_lt t.isLt)
  set π := innerPi B τ t
  have hsym : ∑ z : Fin W, w (π.symm z) ^ 2 = ∑ z : Fin W, w z ^ 2 :=
    Equiv.sum_comp π.symm fun z => w z ^ 2
  have hhalf : ∑ z : Fin W, w z ^ 2 = (1 / 2 : ℝ) * ∑ z : Fin W, (w z ^ 2 + w (π.symm z) ^ 2) := by
    rw [sum_add_distrib, hsym]; ring
  rw [hhalf]
  have hnext (z : Fin W) :
      innerWalk B τ v (t.val + 1) t.isLt z ^ 2 = ((w z + w (π.symm z)) / 2) ^ 2 := rfl
  simp_rw [hnext]
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => by ring

private theorem exists_monotone_gap {W k : ℕ} (hk2 : 2 ≤ k) (hk_le : k ≤ W)
    {a : Fin k → ℝ} (ha_span : 1 / Real.sqrt W ≤ a ⟨k - 1, by omega⟩ - a ⟨0, by omega⟩) :
    ∃ i : Fin (k - 1),
      1 / ((W : ℝ) * Real.sqrt W) ≤ a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩ := by
  by_contra hall; push Not at hall
  have htel : a ⟨k - 1, by omega⟩ - a ⟨0, by omega⟩ =
      ∑ i : Fin (k - 1), (a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩) := by
    let b : ℕ → ℝ := fun r => if h : r < k then a ⟨r, h⟩ else 0
    have hb : ∑ i : Fin (k - 1), (a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩) =
        ∑ r ∈ range (k - 1), (b (r + 1) - b r) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun i _ => by
        simp only [b, show i.val + 1 < k by omega, show i.val < k by omega, ↓reduceDIte]
    rw [hb, Finset.sum_range_sub]; simp only [b, show k - 1 < k by omega, show 0 < k by omega,
      ↓reduceDIte]
  have hlt := Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, mem_univ _⟩ fun i _ => hall i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  have hk_cast : ((k - 1 : ℕ) : ℝ) ≤ W := by exact_mod_cast (by omega : k - 1 ≤ W)
  have hWpos : (0 : ℝ) < W := by exact_mod_cast (by omega : 0 < W)
  have hWne : (W : ℝ) ≠ 0 := hWpos.ne'
  have hbound : ((k - 1 : ℕ) : ℝ) * (1 / ((W : ℝ) * Real.sqrt W)) ≤ 1 / Real.sqrt W :=
    (mul_le_mul_of_nonneg_right hk_cast (by positivity)).trans_eq (by field_simp)
  linarith

private theorem exists_abs_ge_inv_sqrt_of_normSq_eq_one {W : ℕ} (hW : 2 ≤ W)
    {v : Fin W → ℝ} (hv_norm : ∑ u : Fin W, v u ^ 2 = 1) :
    ∃ u₀ : Fin W, 1 / Real.sqrt W ≤ |v u₀| := by
  by_contra hall
  push Not at hall
  have hsq (u : Fin W) : v u ^ 2 < 1 / (W : ℝ) := by
    have h1 := hall u
    have h2 : v u ^ 2 < (1 / Real.sqrt W) ^ 2 := by
      nlinarith [abs_nonneg (v u), sq_abs (v u), show (0 : ℝ) < 1 / Real.sqrt W by positivity]
    rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at h2
  have hsum := Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, mem_univ _⟩ fun u _ => hsq u
  have hWpos : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hv_norm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one_div_cancel hWpos] at hsum
  exact lt_irrefl 1 hsum

private theorem exists_orbit_gap_cut {W : ℕ} (hW : 2 ≤ W)
    (G : Subgroup (Equiv.Perm (Fin W))) (v : Fin W → ℝ)
    (hv_norm : ∑ u : Fin W, v u ^ 2 = 1) (hv_orth : orbitProj G v = 0) :
    ∃ (u₀ : Fin W) (μ g : ℝ),
      1 / (2 * (W : ℝ) * Real.sqrt W) ≤ g ∧
      1 / (4 * (W : ℝ) ^ 3) ≤ g ^ 2 ∧
      let O := orbitFinset G u₀
      let A := O.filter fun z => μ + g ≤ v z
      let Bset := O.filter fun z => v z ≤ μ - g
      A.Nonempty ∧ Bset.Nonempty ∧ (∀ z ∈ O, z ∈ A ∨ z ∈ Bset) ∧ Disjoint A Bset := by
  obtain ⟨u₀, hu₀⟩ := exists_abs_ge_inv_sqrt_of_normSq_eq_one hW hv_norm
  let O := orbitFinset G u₀
  have hO_ne : O.Nonempty := ⟨u₀, mem_orbitFinset_self G u₀⟩
  have hO_sum : ∑ z ∈ O, v z = 0 := by
    have h0 := congrFun hv_orth u₀
    simp only [orbitProj, Pi.zero_apply, div_eq_zero_iff] at h0
    exact h0.resolve_right (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hO_ne))
  let k := #O
  have hk_pos : 0 < k := Finset.card_pos.mpr hO_ne
  have hk_le : k ≤ W := (Finset.card_le_univ O).trans (by simp)
  let eO : Fin k ≃ {z : Fin W // z ∈ O} := (Fintype.equivFinOfCardEq (Fintype.card_coe O)).symm
  let fO : Fin k → ℝ := fun i => v (eO i).val
  let σO := Tuple.sort fO
  let a : Fin k → ℝ := fO ∘ σO
  have ha_mono : Monotone a := Tuple.monotone_sort fO
  have hsum_a : ∑ i : Fin k, a i = 0 := by
    change ∑ i : Fin k, fO (σO i) = 0
    rw [Equiv.sum_comp σO fO, Equiv.sum_comp eO fun z => v z.val, Finset.sum_coe_sort O v, hO_sum]
  have ha_min_le0 : a ⟨0, hk_pos⟩ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hgt : 0 < ∑ i : Fin k, a i := Finset.sum_pos (fun i _ =>
      hpos.trans_le (ha_mono (Fin.mk_le_mk.mpr (Nat.zero_le _)))) ⟨⟨0, hk_pos⟩, mem_univ _⟩
    linarith
  have ha_max_ge0 : 0 ≤ a ⟨k - 1, by omega⟩ := by
    by_contra hneg
    push Not at hneg
    have hlt : ∑ i : Fin k, a i < 0 := Finset.sum_neg (fun i _ =>
      (ha_mono (Fin.mk_le_mk.mpr (by have := i.isLt; omega))).trans_lt hneg)
      ⟨⟨k - 1, by omega⟩, mem_univ _⟩
    linarith
  have ha_span : 1 / Real.sqrt W ≤ a ⟨k - 1, by omega⟩ - a ⟨0, hk_pos⟩ := by
    let i₀ : Fin k := σO.symm (eO.symm ⟨u₀, mem_orbitFinset_self G u₀⟩)
    have hi₀ : a i₀ = v u₀ := by simp only [a, Function.comp_apply, Equiv.apply_symm_apply, fO, i₀]
    have hlo := ha_mono (show (⟨0, hk_pos⟩ : Fin k) ≤ i₀ from Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hhi := ha_mono (show i₀ ≤ ⟨k - 1, by omega⟩ from
      Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i₀.isLt))
    rcases le_total 0 (v u₀) with hge | hle
    · rw [abs_of_nonneg hge] at hu₀
      linarith
    · rw [abs_of_nonpos hle] at hu₀
      linarith
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt
    have hsame : (⟨k - 1, by omega⟩ : Fin k) = ⟨0, hk_pos⟩ := Fin.ext (by dsimp only; omega)
    rw [hsame, sub_self] at ha_span
    linarith [show (0 : ℝ) < 1 / Real.sqrt W by positivity]
  obtain ⟨iGap, hiGap⟩ := exists_monotone_gap hk_ge2 hk_le ha_span
  let μ := (a ⟨iGap.val, by omega⟩ + a ⟨iGap.val + 1, by omega⟩) / 2
  let g := (a ⟨iGap.val + 1, by omega⟩ - a ⟨iGap.val, by omega⟩) / 2
  have hg_ge : 1 / (2 * (W : ℝ) * Real.sqrt W) ≤ g := by
    have : 1 / (2 * (W : ℝ) * Real.sqrt W) = (1 / ((W : ℝ) * Real.sqrt W)) / 2 := by ring
    dsimp only [g]
    linarith
  have hg_sq : 1 / (4 * (W : ℝ) ^ 3) ≤ g ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hg_ge 2
    have h2 : (1 / (2 * (W : ℝ) * Real.sqrt W)) ^ 2 = 1 / (4 * (W : ℝ) ^ 3) := by
      rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    exact h2 ▸ h1
  refine ⟨u₀, μ, g, hg_ge, hg_sq, ?_, ?_, ?_, ?_⟩
  · exact ⟨(eO (σO ⟨iGap.val + 1, by omega⟩)).val, mem_filter.mpr ⟨(eO _).property, by
      change μ + g ≤ a ⟨iGap.val + 1, by omega⟩
      dsimp only [μ, g]
      linarith⟩⟩
  · exact ⟨(eO (σO ⟨iGap.val, by omega⟩)).val, mem_filter.mpr ⟨(eO _).property, by
      change a ⟨iGap.val, by omega⟩ ≤ μ - g
      dsimp only [μ, g]
      linarith⟩⟩
  · intro z hz
    let idx : Fin k := σO.symm (eO.symm ⟨z, hz⟩)
    have hval : v z = a idx := by
      simp only [a, Function.comp_apply, Equiv.apply_symm_apply, fO, idx]
    by_cases hle : idx.val ≤ iGap.val
    · right
      refine mem_filter.mpr ⟨hz, ?_⟩
      have := ha_mono (show idx ≤ ⟨iGap.val, by omega⟩ from Fin.mk_le_mk.mpr hle)
      dsimp only [μ, g]
      linarith
    · left
      refine mem_filter.mpr ⟨hz, ?_⟩
      have := ha_mono (show ⟨iGap.val + 1, by omega⟩ ≤ idx from
        Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (Nat.lt_of_not_ge hle)))
      dsimp only [μ, g]
      linarith
  · rw [Finset.disjoint_left]
    intro z hzA hzB
    have hgpos : 0 < g := lt_of_lt_of_le (by positivity) hg_ge
    linarith [(mem_filter.mp hzA).2, (mem_filter.mp hzB).2]

private theorem perm_preserves_orbit_cut {W : ℕ} {G : Subgroup (Equiv.Perm (Fin W))}
    {u₀ : Fin W} {A Bset : Finset (Fin W)}
    (hBsub : Bset ⊆ orbitFinset G u₀)
    (hO_part : ∀ z ∈ orbitFinset G u₀, z ∈ A ∨ z ∈ Bset) (hAB_disj : Disjoint A Bset)
    {p : Equiv.Perm (Fin W)} (hp : p ∈ G) (hpresA : ∀ z ∈ A, p z ∈ A) :
    (∀ z ∈ Bset, p z ∈ Bset) ∧ (∀ z ∈ A, p.symm z ∈ A) := by
  have hmapA : A.image p = A :=
    Finset.eq_of_subset_of_card_le (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy; exact hpresA z hz)
      (by rw [Finset.card_image_of_injective _ p.injective])
  have hinvA : ∀ z ∈ A, p.symm z ∈ A := fun z hz => by
    rw [← hmapA] at hz
    obtain ⟨y, hy, hyz⟩ := mem_image.mp hz
    rw [← hyz, Equiv.symm_apply_apply]; exact hy
  refine ⟨fun z hz => ?_, hinvA⟩
  have hpzO : p z ∈ orbitFinset G u₀ := by
    obtain ⟨k, hk, rfl⟩ := mem_orbitFinset.mp (hBsub hz)
    exact mem_orbitFinset.mpr ⟨p * k, G.mul_mem hp hk, rfl⟩
  rcases hO_part (p z) hpzO with hpA | hpB
  · have := hinvA (p z) hpA
    rw [Equiv.symm_apply_apply] at this
    exact absurd hz (Finset.disjoint_left.mp hAB_disj this)
  · exact hpB

private theorem exists_crossing_block {W m : ℕ} (B : Fin m → PermBlock W)
    {u₀ : Fin W} {A Bset : Finset (Fin W)}
    (hAsub : A ⊆ orbitFinset (blockSubgroup B) u₀)
    (hBsub : Bset ⊆ orbitFinset (blockSubgroup B) u₀)
    (hA_ne : A.Nonempty) (hB_ne : Bset.Nonempty) (hAB_disj : Disjoint A Bset) :
    ∃ j : Fin m, ∃ x : BitString (B j).len, ∃ z ∈ A, conjPerm B j x z ∉ A := by
  by_contra hno; push Not at hno
  let StabA : Subgroup (Equiv.Perm (Fin W)) :=
    { carrier := {p | ∀ z ∈ A, p z ∈ A}
      mul_mem' := fun ha hb z hz => ha _ (hb z hz)
      one_mem' := fun _ hz => hz
      inv_mem' := fun {p} hp z hz => by
        have hmap : A.image p = A :=
          Finset.eq_of_subset_of_card_le (fun y hy => by
            obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact hp x hx)
            (by rw [Finset.card_image_of_injective _ p.injective])
        rw [← hmap] at hz; obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
        simpa only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] using hy }
  have hG_le : blockSubgroup B ≤ StabA := (Subgroup.closure_le _).mpr fun p hp => by
    obtain ⟨j, x, rfl⟩ := hp; exact hno j x
  obtain ⟨zA, hzA⟩ := hA_ne; obtain ⟨zB, hzB⟩ := hB_ne
  have hzB_in : zB ∈ orbitFinset (blockSubgroup B) zA :=
    (orbitFinset_eq_of_mem (hAsub hzA)).symm ▸ hBsub hzB
  obtain ⟨p, hp, rfl⟩ := mem_orbitFinset.mp hzB_in
  exact Finset.disjoint_left.mp hAB_disj (hG_le hp zA hzA) hzB

private theorem conjVec_sep_before_cross {W m : ℕ} (B : Fin m → PermBlock W)
    {u₀ : Fin W} {μ g : ℝ} {A Bset : Finset (Fin W)} {v : Fin W → ℝ}
    (hBsub : Bset ⊆ orbitFinset (blockSubgroup B) u₀)
    (hO_part : ∀ z ∈ orbitFinset (blockSubgroup B) u₀, z ∈ A ∨ z ∈ Bset)
    (hAB_disj : Disjoint A Bset)
    (hvA : ∀ z ∈ A, μ + g ≤ v z) (hvB : ∀ z ∈ Bset, v z ≤ μ - g)
    {jStarNat : ℕ} (hjStar_lt : jStarNat < m)
    (hpre_pres : ∀ (j : Fin m), j.val < jStarNat →
      ∀ (x : BitString (B j).len) (z : Fin W), z ∈ A → conjPerm B j x z ∈ A) :
    ∀ (j : ℕ) (hj : j ≤ jStarNat),
      (∀ z ∈ A, μ + g ≤ conjVec B v j (hj.trans (Nat.le_of_lt hjStar_lt)) z) ∧
      (∀ z ∈ Bset, conjVec B v j (hj.trans (Nat.le_of_lt hjStar_lt)) z ≤ μ - g)
  | 0, _ => ⟨hvA, hvB⟩
  | j + 1, hj => by
    obtain ⟨ihA, ihB⟩ := conjVec_sep_before_cross B hBsub hO_part hAB_disj hvA hvB
      hjStar_lt hpre_pres j (Nat.le_of_lt hj)
    have hj_lt : j < m := by omega
    have hrow (z : Fin W) :
        conjVec B v (j + 1) (hj.trans (Nat.le_of_lt hjStar_lt)) z =
          𝔼 s : (B ⟨j, hj_lt⟩).Seed,
            conjVec B v j (Nat.le_of_lt (hj.trans (Nat.le_of_lt hjStar_lt)))
              ((conjPerm B ⟨j, hj_lt⟩ ((B ⟨j, hj_lt⟩).sample s)).symm z) := by
      rw [conjVec_succ B v ⟨j, hj_lt⟩]; simp only [vecMulMat]; simp_rw [mul_expect]
      rw [← expect_sum_comm]
      exact expect_congr rfl fun s _ => vecMulMat_permMat _ _ z
    constructor
    · intro z hz; rw [hrow z]
      have hle : (𝔼 _s : (B ⟨j, hj_lt⟩).Seed, (μ + g)) ≤
          𝔼 s : (B ⟨j, hj_lt⟩).Seed,
            conjVec B v j (Nat.le_of_lt (hj.trans (Nat.le_of_lt hjStar_lt)))
              ((conjPerm B ⟨j, hj_lt⟩ ((B ⟨j, hj_lt⟩).sample s)).symm z) :=
        expect_le_expect fun s _ => ihA _ <|
          (perm_preserves_orbit_cut hBsub hO_part hAB_disj
            (Subgroup.subset_closure ⟨⟨j, hj_lt⟩, (B ⟨j, hj_lt⟩).sample s, rfl⟩)
            (hpre_pres ⟨j, hj_lt⟩ hj ((B ⟨j, hj_lt⟩).sample s))).2 z hz
      rwa [Fintype.expect_const] at hle
    · intro z hz; rw [hrow z]
      have hle : (𝔼 s : (B ⟨j, hj_lt⟩).Seed,
            conjVec B v j (Nat.le_of_lt (hj.trans (Nat.le_of_lt hjStar_lt)))
              ((conjPerm B ⟨j, hj_lt⟩ ((B ⟨j, hj_lt⟩).sample s)).symm z)) ≤
          𝔼 _s : (B ⟨j, hj_lt⟩).Seed, (μ - g) :=
        expect_le_expect fun s _ => by
          let p := conjPerm B ⟨j, hj_lt⟩ ((B ⟨j, hj_lt⟩).sample s)
          have hpG : p ∈ blockSubgroup B :=
            Subgroup.subset_closure ⟨⟨j, hj_lt⟩, (B ⟨j, hj_lt⟩).sample s, rfl⟩
          have hp := perm_preserves_orbit_cut hBsub hO_part hAB_disj hpG
            (hpre_pres ⟨j, hj_lt⟩ hj ((B ⟨j, hj_lt⟩).sample s))
          have hsymm_G : p.symm ∈ blockSubgroup B := (blockSubgroup B).inv_mem hpG
          exact ihB _ ((perm_preserves_orbit_cut hBsub hO_part hAB_disj hsymm_G hp.2).1 z hz)
      rwa [Fintype.expect_const] at hle

private theorem exists_innerPi_crossing {W m : ℕ} (B : Fin m → PermBlock W)
    {A : Finset (Fin W)} (jStar : Fin m) (xCross : BitString (B jStar).len) (zCross : Fin W)
    (hzCrossA : zCross ∈ A) (hcross_notA : conjPerm B jStar xCross zCross ∉ A) :
    ∃ t : ℕ, ∃ ht : t < (B jStar).len,
      ∃ z ∈ A, innerPi (B jStar) (cumBase B jStar.val (Nat.le_of_lt jStar.isLt)) ⟨t, ht⟩ z ∉ A := by
  set τ := cumBase B jStar.val (Nat.le_of_lt jStar.isLt)
  by_contra hno
  push Not at hno
  have htel := inner_telescope (B jStar) τ xCross (B jStar).len le_rfl
  rw [innerBase_end] at htel
  have hfold : ∀ (k : ℕ) (hk : k ≤ (B jStar).len) (z : Fin W), z ∈ A →
      Fin.foldl k (fun σ i =>
        (if xCross ⟨i.val, by omega⟩ then innerPi (B jStar) τ ⟨i.val, by omega⟩ else 1) * σ) 1 z
        ∈ A := by
    intro k
    induction k with
    | zero =>
      intro _ z hz
      exact hz
    | succ k ih =>
      intro hk z hz
      rw [Fin.foldl_succ_last, Equiv.Perm.mul_apply]
      have hprev := ih (Nat.le_of_lt hk) z hz
      split_ifs
      · exact hno k hk _ hprev
      · exact hprev
  have hconj_eq : conjPerm B jStar xCross =
      Fin.foldl (B jStar).len
        (fun σ i => (if xCross i then innerPi (B jStar) τ i else 1) * σ) 1 := htel
  have hmem := hfold (B jStar).len le_rfl zCross hzCrossA
  rw [← hconj_eq] at hmem
  exact hcross_notA hmem

private theorem innerWalk_normSq_telescope {W : ℕ} (B : PermBlock W) (τ : Equiv.Perm (Fin W))
    (vPre : Fin W → ℝ) :
    (∑ z : Fin W, vPre z ^ 2) -
      (∑ z : Fin W, innerWalk B τ vPre B.len le_rfl z ^ 2) =
    ∑ t : Fin B.len,
      ((∑ z : Fin W, innerWalk B τ vPre t.val (Nat.le_of_lt t.isLt) z ^ 2) -
       (∑ z : Fin W, innerWalk B τ vPre (t.val + 1) t.isLt z ^ 2)) := by
  let f : ℕ → ℝ := fun k =>
    if h : k ≤ B.len then ∑ z : Fin W, innerWalk B τ vPre k h z ^ 2 else 0
  have h1 : ∑ t : Fin B.len,
      ((∑ z : Fin W, innerWalk B τ vPre t.val (Nat.le_of_lt t.isLt) z ^ 2) -
       (∑ z : Fin W, innerWalk B τ vPre (t.val + 1) t.isLt z ^ 2)) =
      ∑ k ∈ range B.len, (f k - f (k + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun t _ => by
      simp only [f, Nat.le_of_lt t.isLt, Nat.succ_le_of_lt t.isLt, ↓reduceDIte]
  rw [h1, Finset.sum_range_sub']
  simp only [f, Nat.zero_le, le_rfl, ↓reduceDIte, innerWalk]

private theorem innerWalk_drop_ge_sq_of_crossing {W m : ℕ} (B : Fin m → PermBlock W)
    {u₀ : Fin W} {μ g : ℝ} (hg_nn : 0 ≤ g) {A Bset : Finset (Fin W)}
    (hAsub : A ⊆ orbitFinset (blockSubgroup B) u₀)
    (hBsub : Bset ⊆ orbitFinset (blockSubgroup B) u₀)
    (hO_part : ∀ z ∈ orbitFinset (blockSubgroup B) u₀, z ∈ A ∨ z ∈ Bset)
    (hAB_disj : Disjoint A Bset)
    (jStar : Fin m) (xCross : BitString (B jStar).len) (zCross : Fin W)
    (hzCrossA : zCross ∈ A) (hcross_notA : conjPerm B jStar xCross zCross ∉ A)
    (vPre : Fin W → ℝ) (hsepA : ∀ z ∈ A, μ + g ≤ vPre z) (hsepB : ∀ z ∈ Bset, vPre z ≤ μ - g) :
    g ^ 2 ≤ (∑ z : Fin W, vPre z ^ 2) -
      (∑ z : Fin W, innerWalk (B jStar) (cumBase B jStar.val (Nat.le_of_lt jStar.isLt))
        vPre (B jStar).len le_rfl z ^ 2) := by
  classical
  set τ := cumBase B jStar.val (Nat.le_of_lt jStar.isLt)
  have hex_inner := exists_innerPi_crossing B jStar xCross zCross hzCrossA hcross_notA
  let tStarNat := Nat.find hex_inner
  obtain ⟨htStar_lt, uCross, huCrossA, huCross_notA⟩ := Nat.find_spec hex_inner
  let tStar : Fin (B jStar).len := ⟨tStarNat, htStar_lt⟩
  have hinner_pre (t : Fin (B jStar).len) (ht : t.val < tStarNat) (z : Fin W) (hz : z ∈ A) :
      innerPi (B jStar) τ t z ∈ A := by
    by_contra hnot
    exact Nat.find_min hex_inner ht ⟨t.isLt, z, hz, hnot⟩
  have hinner_inG (t : Fin (B jStar).len) : innerPi (B jStar) τ t ∈ blockSubgroup B := by
    rw [innerPi_eq_conjPerm B jStar t]
    exact Subgroup.subset_closure ⟨jStar, _, rfl⟩
  have hwalk_sep : ∀ (t : ℕ) (ht : t ≤ tStarNat),
      (∀ z ∈ A, μ + g ≤ innerWalk (B jStar) τ vPre t (ht.trans (Nat.le_of_lt htStar_lt)) z) ∧
      (∀ z ∈ Bset, innerWalk (B jStar) τ vPre t (ht.trans (Nat.le_of_lt htStar_lt)) z ≤ μ - g) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨hsepA, hsepB⟩
    | succ t ih =>
      intro ht
      obtain ⟨ihA, ihB⟩ := ih (Nat.le_of_lt ht)
      have ht_lt : t < (B jStar).len := by omega
      have hpres := perm_preserves_orbit_cut hBsub hO_part hAB_disj (hinner_inG ⟨t, ht_lt⟩)
        (hinner_pre ⟨t, ht_lt⟩ ht)
      have hsymm_G : (innerPi (B jStar) τ ⟨t, ht_lt⟩).symm ∈ blockSubgroup B :=
        (blockSubgroup B).inv_mem (hinner_inG ⟨t, ht_lt⟩)
      have hsymm_B : ∀ z ∈ Bset, (innerPi (B jStar) τ ⟨t, ht_lt⟩).symm z ∈ Bset :=
        (perm_preserves_orbit_cut hBsub hO_part hAB_disj hsymm_G hpres.2).1
      refine ⟨fun z hz => ?_, fun z hz => ?_⟩
      · rw [innerWalk]
        linarith [ihA z hz, ihA _ (hpres.2 z hz)]
      · rw [innerWalk]
        linarith [ihB z hz, ihB _ (hsymm_B z hz)]
  obtain ⟨hwA, hwB⟩ := hwalk_sep tStarNat le_rfl
  have huCross_B : innerPi (B jStar) τ tStar uCross ∈ Bset := by
    obtain ⟨k, hk, rfl⟩ := mem_orbitFinset.mp (hAsub huCrossA)
    have hmemO : innerPi (B jStar) τ tStar (k u₀) ∈ orbitFinset (blockSubgroup B) u₀ :=
      mem_orbitFinset.mpr
        ⟨innerPi (B jStar) τ tStar * k, (blockSubgroup B).mul_mem (hinner_inG tStar) hk, rfl⟩
    exact (hO_part _ hmemO).resolve_left huCross_notA
  have hstep_nn (t : Fin (B jStar).len) :
      0 ≤ (∑ z : Fin W, innerWalk (B jStar) τ vPre t.val (Nat.le_of_lt t.isLt) z ^ 2) -
        (∑ z : Fin W, innerWalk (B jStar) τ vPre (t.val + 1) t.isLt z ^ 2) := by
    rw [innerWalk_normSq_drop]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)
  rw [innerWalk_normSq_telescope]
  have hge_single := Finset.single_le_sum (fun t _ => hstep_nn t) (mem_univ tStar)
  rw [innerWalk_normSq_drop] at hge_single
  set u' := innerPi (B jStar) τ tStar uCross
  have hsingle_z := Finset.single_le_sum
    (f := fun z : Fin W => (innerWalk (B jStar) τ vPre tStarNat (Nat.le_of_lt htStar_lt) z -
      innerWalk (B jStar) τ vPre tStarNat (Nat.le_of_lt htStar_lt)
        ((innerPi (B jStar) τ tStar).symm z)) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ u')
  rw [Equiv.symm_apply_apply] at hsingle_z
  have hdiff := hwA uCross huCrossA
  have hdiffB := hwB u' huCross_B
  nlinarith

private theorem expect_permMat_conjPerm {W m : ℕ} (B : Fin m → PermBlock W) (j : Fin m)
    {ι : Type} [Fintype ι] (f : ι → BitString (B j).len) (u z : Fin W) :
    (𝔼 i : ι, permMat (conjPerm B j (f i)) u z) =
      𝔼 i : ι, permMat ((B j).evalPerm (f i))
        (cumBase B j.val (Nat.le_of_lt j.isLt) u) (cumBase B (j.val + 1) j.isLt z) := by
  refine expect_congr rfl fun i _ => ?_
  dsimp only [permMat, conjPerm]
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  exact if_congr
    ⟨fun h => by rw [← h, Equiv.apply_symm_apply],
      fun h => by rw [h, Equiv.symm_apply_apply]⟩ rfl rfl

private theorem normSq_vecMulMat_sub_le_of_entrywise {W : ℕ} (hW : 2 ≤ W)
    {vPre : Fin W → ℝ} {Phat Pbar : Fin W → Fin W → ℝ}
    (hvPre_le1 : ∑ z : Fin W, vPre z ^ 2 ≤ 1)
    (hvGen_le : ∑ z : Fin W, vecMulMat vPre Phat z ^ 2 ≤ 1)
    (hvUnif_le : ∑ z : Fin W, vecMulMat vPre Pbar z ^ 2 ≤ 1)
    (hP_diff : ∀ u z, |Phat u z - Pbar u z| ≤ 1 / (16 * (W : ℝ) ^ 4)) :
    (∑ z : Fin W, vecMulMat vPre Phat z ^ 2) - (∑ z : Fin W, vecMulMat vPre Pbar z ^ 2) ≤
      1 / (8 * (W : ℝ) ^ 3) := by
  set vGen := vecMulMat vPre Phat
  set vUnif := vecMulMat vPre Pbar
  have hdiff_normSq :
      ∑ z : Fin W, (vGen z - vUnif z) ^ 2 ≤ ((W : ℝ) * (1 / (16 * (W : ℝ) ^ 4))) ^ 2 := by
    have hcoord (z : Fin W) :
        (vGen z - vUnif z) ^ 2 ≤ (W : ℝ) * (1 / (16 * (W : ℝ) ^ 4)) ^ 2 := by
      have hsub : vGen z - vUnif z = ∑ u : Fin W, vPre u * (Phat u z - Pbar u z) := by
        simp only [vGen, vUnif, vecMulMat, ← sum_sub_distrib, mul_sub]
      rw [hsub]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin W))
        vPre (fun u => Phat u z - Pbar u z)
      have hmat : ∑ u : Fin W, (Phat u z - Pbar u z) ^ 2 ≤
          (W : ℝ) * (1 / (16 * (W : ℝ) ^ 4)) ^ 2 := by
        calc ∑ u : Fin W, (Phat u z - Pbar u z) ^ 2
            ≤ ∑ _u : Fin W, (1 / (16 * (W : ℝ) ^ 4)) ^ 2 :=
              sum_le_sum fun u _ => by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hP_diff u z) 2
          _ = (W : ℝ) * (1 / (16 * (W : ℝ) ^ 4)) ^ 2 := by
              rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact hcs.trans (mul_le_mul hvPre_le1 hmat (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one)
        |>.trans_eq (one_mul _)
    exact (sum_le_sum fun z _ => hcoord z).trans_eq
      (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  have hident : (∑ z : Fin W, vGen z ^ 2) - (∑ z : Fin W, vUnif z ^ 2) =
      ∑ z : Fin W, (vGen z + vUnif z) * (vGen z - vUnif z) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [hident]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin W))
    (fun z => vGen z + vUnif z) (fun z => vGen z - vUnif z)
  have hsum_sq : ∑ z : Fin W, (vGen z + vUnif z) ^ 2 ≤ 4 := by
    calc ∑ z : Fin W, (vGen z + vUnif z) ^ 2
        ≤ ∑ z : Fin W, (2 * vGen z ^ 2 + 2 * vUnif z ^ 2) :=
          sum_le_sum fun z _ => by nlinarith [sq_nonneg (vGen z - vUnif z)]
      _ = 2 * ∑ z : Fin W, vGen z ^ 2 + 2 * ∑ z : Fin W, vUnif z ^ 2 := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ 4 := by linarith
  have h1 : 4 * ((W : ℝ) * (1 / (16 * (W : ℝ) ^ 4))) ^ 2 = (1 / (8 * (W : ℝ) ^ 3)) ^ 2 := by
    have hWne : (W : ℝ) ≠ 0 := by positivity
    field_simp; ring
  have hrhs_sq : (∑ z : Fin W, (vGen z + vUnif z) * (vGen z - vUnif z)) ^ 2 ≤
      (1 / (8 * (W : ℝ) ^ 3)) ^ 2 :=
    h1 ▸ hcs.trans
      (mul_le_mul hsum_sq hdiff_normSq (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hrhs_sq (by positivity))

private theorem evolVec_div_scale {W m : ℕ} (B : Fin m → PermBlock W)
    (v₀ : Fin W → ℝ) (scale : ℝ) :
    ∀ (j : ℕ) (hj : j ≤ m) (u : Fin W),
      evolVec B (fun z => v₀ z / scale) j hj u = evolVec B v₀ j hj u / scale := by
  intro j
  induction j with
  | zero =>
    intro _ _
    rfl
  | succ j ih =>
    intro hj u
    simp only [evolVec, vecMulMat, ih (Nat.le_of_lt hj), div_mul_eq_mul_div, ← sum_div]

/-- **Gap-Cut Orbit Contraction**: if `v₀` has zero sum on every orbit of `G = blockSubgroup B`
and every block approximates uniform within `1 / (16 W⁴)` entrywise, then
`‖v₀‖₂² - ‖v̂_m‖₂² ≥ (1 / (8 W³)) ‖v₀‖₂²`. -/
private theorem normSq_sub_conjVec_ge_of_orbitProj_eq_zero {W m : ℕ} (hW : 2 ≤ W)
    (B : Fin m → PermBlock W)
    (heta : ∀ (j : Fin m) (u v : Fin W),
      |(B j).genMat u v - (B j).unifMat u v| ≤ 1 / (16 * (W : ℝ) ^ 4))
    (v₀ : Fin W → ℝ) (horth : orbitProj (blockSubgroup B) v₀ = 0) :
    (1 / (8 * (W : ℝ) ^ 3)) * (∑ u : Fin W, v₀ u ^ 2) ≤
      (∑ u : Fin W, v₀ u ^ 2) - (∑ u : Fin W, conjVec B v₀ m le_rfl u ^ 2) := by
  set S2 := ∑ u : Fin W, v₀ u ^ 2
  have hS2_nn : 0 ≤ S2 := sum_nonneg fun _ _ => sq_nonneg _
  rcases hS2_nn.eq_or_lt with hS0 | hSpos
  · have hconj0 (u : Fin W) : conjVec B v₀ m le_rfl u = 0 := by
      have hle := normSq_conjVec_anti_le B v₀ (Nat.zero_le m) le_rfl
      rw [conjVec_zero] at hle
      have hs := single_le_sum (f := fun z : Fin W => conjVec B v₀ m le_rfl z ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ u)
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    simp [← hS0, hconj0]
  let scale := Real.sqrt S2
  let v : Fin W → ℝ := fun u => v₀ u / scale
  have hv_norm : ∑ u : Fin W, v u ^ 2 = 1 := by
    simp only [v, scale, div_pow, ← sum_div, Real.sq_sqrt hS2_nn]
    exact div_self hSpos.ne'
  have hv_orth : orbitProj (blockSubgroup B) v = 0 := by
    funext u
    have h0 := congrFun horth u
    simp only [orbitProj, Pi.zero_apply, div_eq_zero_iff] at h0 ⊢
    exact h0.imp (fun h => by simp only [v, ← sum_div, h, zero_div]) id
  have hscale_conj : ∑ u : Fin W, conjVec B v m le_rfl u ^ 2 =
      (∑ u : Fin W, conjVec B v₀ m le_rfl u ^ 2) / S2 := by
    rw [normSq_conjVec, normSq_conjVec]
    dsimp only [v]
    simp_rw [evolVec_div_scale B v₀ scale m le_rfl, div_pow, ← sum_div]
    dsimp only [scale]
    rw [Real.sq_sqrt hS2_nn]
  suffices hunit : 1 / (8 * (W : ℝ) ^ 3) ≤ 1 - ∑ u : Fin W, conjVec B v m le_rfl u ^ 2 by
    rw [hscale_conj] at hunit
    have hmul := mul_le_mul_of_nonneg_right hunit hSpos.le
    rwa [sub_mul, one_mul, div_mul_cancel₀ _ hSpos.ne'] at hmul
  obtain ⟨u₀, μ, g, hg_ge, hg_sq, hA_ne, hB_ne, hO_part, hAB_disj⟩ :=
    exists_orbit_gap_cut hW (blockSubgroup B) v hv_norm hv_orth
  let O := orbitFinset (blockSubgroup B) u₀
  let A := O.filter fun z => μ + g ≤ v z
  let Bset := O.filter fun z => v z ≤ μ - g
  have hex_nat : ∃ j : ℕ, ∃ hj : j < m, ∃ x : BitString (B ⟨j, hj⟩).len,
      ∃ z ∈ A, conjPerm B ⟨j, hj⟩ x z ∉ A := by
    obtain ⟨j, x, z, hz, hnot⟩ :=
      exists_crossing_block B (filter_subset _ O) (filter_subset _ O) hA_ne hB_ne hAB_disj
    exact ⟨j.val, j.isLt, x, z, hz, hnot⟩
  classical
  let jStarNat := Nat.find hex_nat
  obtain ⟨hjStar_lt, xCross, zCross, hzCrossA, hcross_notA⟩ := Nat.find_spec hex_nat
  let jStar : Fin m := ⟨jStarNat, hjStar_lt⟩
  have hpre_pres (j : Fin m) (hj : j.val < jStarNat) (x : BitString (B j).len) (z : Fin W)
      (hz : z ∈ A) : conjPerm B j x z ∈ A := by
    by_contra hnot
    exact Nat.find_min hex_nat hj ⟨j.isLt, x, z, hz, hnot⟩
  obtain ⟨hsepA, hsepB⟩ := conjVec_sep_before_cross B (filter_subset _ O) hO_part hAB_disj
    (fun z hz => (mem_filter.mp hz).2) (fun z hz => (mem_filter.mp hz).2)
    hjStar_lt hpre_pres jStarNat le_rfl
  set vPre := conjVec B v jStarNat (Nat.le_of_lt hjStar_lt)
  have hwalk_drop := innerWalk_drop_ge_sq_of_crossing B
    (le_trans (by positivity) hg_ge) (filter_subset _ O) (filter_subset _ O) hO_part hAB_disj
    jStar xCross zCross hzCrossA hcross_notA vPre hsepA hsepB
  set Phat : Fin W → Fin W → ℝ :=
    fun u z => 𝔼 s : (B jStar).Seed, permMat (conjPerm B jStar ((B jStar).sample s)) u z
  set Pbar : Fin W → Fin W → ℝ :=
    fun u z => 𝔼 x : BitString (B jStar).len, permMat (conjPerm B jStar x) u z
  have hvPre_le1 : ∑ z : Fin W, vPre z ^ 2 ≤ 1 := by
    simpa only [conjVec_zero, hv_norm] using
      normSq_conjVec_anti_le B v (Nat.zero_le jStarNat) (Nat.le_of_lt hjStar_lt)
  have hvGen_eq : conjVec B v (jStarNat + 1) hjStar_lt = vecMulMat vPre Phat :=
    conjVec_succ B v jStar
  have hvUnif_eq : innerWalk (B jStar) (cumBase B jStarNat (Nat.le_of_lt hjStar_lt))
      vPre (B jStar).len le_rfl = vecMulMat vPre Pbar :=
    innerWalk_end_eq_unif B jStar vPre
  have hvGen_le : ∑ z : Fin W, vecMulMat vPre Phat z ^ 2 ≤ 1 :=
    hvGen_eq ▸ (normSq_conjVec_anti_le B v (Nat.zero_le _) hjStar_lt).trans
      (by rw [conjVec_zero, hv_norm])
  have hvUnif_le : ∑ z : Fin W, vecMulMat vPre Pbar z ^ 2 ≤ 1 := by
    rw [← hvUnif_eq]
    linarith [hwalk_drop, sq_nonneg g]
  have hP_diff (u z : Fin W) : |Phat u z - Pbar u z| ≤ 1 / (16 * (W : ℝ) ^ 4) := by
    dsimp only [Phat, Pbar]
    rw [expect_permMat_conjPerm B jStar (B jStar).sample u z,
      expect_permMat_conjPerm B jStar (fun x => x) u z]
    exact heta jStar _ _
  have hpert := normSq_vecMulMat_sub_le_of_entrywise hW hvPre_le1 hvGen_le hvUnif_le hP_diff
  have hmono_end := normSq_conjVec_anti_le B v hjStar_lt le_rfl
  rw [hvGen_eq] at hmono_end
  rw [hvUnif_eq] at hwalk_drop
  have hcomb : 1 / (8 * (W : ℝ) ^ 3) = 1 / (4 * (W : ℝ) ^ 3) - 1 / (8 * (W : ℝ) ^ 3) := by ring
  linarith [hg_sq.trans hwalk_drop, hpert, hmono_end, hvPre_le1, hcomb]

/-! ### Double induction on orbit co-rank `(k, m)` -/

/-- Helper: restrict a block sequence `B : Fin m → PermBlock W` to slice `[a, a + len)`. -/
private def sliceBlocks {m : ℕ} (B : Fin m → PermBlock W) (a len : ℕ) (h : a + len ≤ m) :
    Fin len → PermBlock W :=
  fun i => B ⟨a + i.val, by omega⟩

private theorem evolVec_sliceBlocks {m : ℕ} (B : Fin m → PermBlock W) (v₀ : Fin W → ℝ)
    (a len : ℕ) (h : a + len ≤ m) :
    ∀ (t : ℕ) (ht : t ≤ len),
      evolVec (sliceBlocks B a len h) (evolVec B v₀ a (by omega)) t ht =
        evolVec B v₀ (a + t) (by omega)
  | 0, _ => rfl
  | t + 1, ht => by
    simp only [evolVec, sliceBlocks]
    rw [evolVec_sliceBlocks B v₀ a len h t (Nat.le_of_lt ht)]
    rfl

private theorem evolVec_sliceBlocks_zero {m : ℕ} (B : Fin m → PermBlock W) (v₀ : Fin W → ℝ)
    (len : ℕ) (h : 0 + len ≤ m) :
    ∀ (t : ℕ) (ht : t ≤ len),
      evolVec (sliceBlocks B 0 len h) v₀ t ht = evolVec B v₀ t (by omega)
  | 0, _ => rfl
  | t + 1, ht => by
    simp only [evolVec, sliceBlocks, zero_add]
    rw [evolVec_sliceBlocks_zero B v₀ len h t (Nat.le_of_lt ht)]

private theorem cumBase_sliceBlocks {m : ℕ} (B : Fin m → PermBlock W)
    (a len : ℕ) (h : a + len ≤ m) :
    ∀ (t : ℕ) (ht : t ≤ len),
      cumBase (sliceBlocks B a len h) t ht * cumBase B a (by omega) =
        cumBase B (a + t) (by omega)
  | 0, _ => by simp [cumBase]
  | t + 1, ht => by
    simp only [cumBase, sliceBlocks, mul_assoc]
    rw [cumBase_sliceBlocks B a len h t (Nat.le_of_lt ht)]
    rfl

private theorem conjPerm_sliceBlocks {m : ℕ} (B : Fin m → PermBlock W)
    (a len : ℕ) (h : a + len ≤ m) (i : Fin len) (x : BitString (B ⟨a + i.val, by omega⟩).len) :
    conjPerm (sliceBlocks B a len h) i x =
      cumBase B a (by omega) * conjPerm B ⟨a + i.val, by omega⟩ x *
        (cumBase B a (by omega)).symm := by
  set τa := cumBase B a (by omega)
  have h1 := cumBase_sliceBlocks B a len h i.val (Nat.le_of_lt i.isLt)
  have h2 := cumBase_sliceBlocks B a len h (i.val + 1) i.isLt
  have h1' : cumBase (sliceBlocks B a len h) i.val (Nat.le_of_lt i.isLt) =
      cumBase B (a + i.val) (by omega) * τa.symm := by
    have := congrArg (· * τa.symm) h1
    refine Equiv.ext fun u => ?_
    have hu := Equiv.Perm.congr_fun this u
    simpa only [τa, Equiv.Perm.mul_apply, Equiv.apply_symm_apply] using hu
  have h2' : (cumBase (sliceBlocks B a len h) (i.val + 1) i.isLt).symm =
      τa * (cumBase B (a + i.val + 1) (by omega)).symm := by
    have h2_eq : cumBase (sliceBlocks B a len h) (i.val + 1) i.isLt =
        cumBase B (a + i.val + 1) (by omega) * τa.symm := by
      have := congrArg (· * τa.symm) h2
      refine Equiv.ext fun u => ?_
      have hu := Equiv.Perm.congr_fun this u
      simpa only [τa, Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Nat.add_assoc] using hu
    rw [h2_eq]
    refine Equiv.ext fun u => ?_
    change ((cumBase B (a + i.val + 1) (by omega) * τa.symm)⁻¹) u =
      (τa * (cumBase B (a + i.val + 1) (by omega)).symm) u
    rw [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    rfl
  simp only [conjPerm, h1', h2', sliceBlocks, mul_assoc]

private theorem numOrbits_conj (H : Subgroup (Equiv.Perm (Fin W))) (τ : Equiv.Perm (Fin W)) :
    numOrbits (H.map (MulAut.conj τ).toMonoidHom) = numOrbits H := by
  classical
  unfold numOrbits
  let H' := H.map (MulAut.conj τ).toMonoidHom
  have horb (u : Fin W) : orbitFinset H' (τ u) = (orbitFinset H u).image τ := by
    ext y
    simp only [mem_orbitFinset, mem_image]
    constructor
    · rintro ⟨g', hg', rfl⟩
      obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hg'
      refine ⟨g u, ⟨g, hg, rfl⟩, ?_⟩
      simp [MulAut.conj_apply]
    · rintro ⟨z, ⟨g, hg, rfl⟩, rfl⟩
      refine ⟨MulAut.conj τ g, Subgroup.mem_map.mpr ⟨g, hg, rfl⟩, ?_⟩
      simp [MulAut.conj_apply]
  have himg : univ.image (orbitFinset H') =
      (univ.image (orbitFinset H)).image (fun O => O.image τ) := by
    ext O'
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨orbitFinset H (τ.symm v), ⟨τ.symm v, rfl⟩, ?_⟩
      rw [← horb (τ.symm v), Equiv.apply_symm_apply]
    · rintro ⟨O, ⟨u, rfl⟩, rfl⟩
      exact ⟨τ u, horb u⟩
  rw [himg, Finset.card_image_of_injective]
  intro O₁ O₂ h
  dsimp only at h
  ext u
  have hmem : τ u ∈ O₁.image τ ↔ τ u ∈ O₂.image τ := by rw [h]
  simp only [mem_image] at hmem
  constructor
  · intro hu
    obtain ⟨y, hy, hyu⟩ := hmem.mp ⟨u, hu, rfl⟩
    exact τ.injective hyu ▸ hy
  · intro hu
    obtain ⟨y, hy, hyu⟩ := hmem.mpr ⟨u, hu, rfl⟩
    exact τ.injective hyu ▸ hy

private theorem orbitCoRank_sliceBlocks_le {m : ℕ} (B : Fin m → PermBlock W)
    (a len : ℕ) (h : a + len ≤ m) :
    orbitCoRank (blockSubgroup (sliceBlocks B a len h)) ≤ orbitCoRank (blockSubgroup B) := by
  set τa := cumBase B a (by omega)
  have hsub : blockSubgroup (sliceBlocks B a len h) ≤
      (blockSubgroup B).map (MulAut.conj τa).toMonoidHom := by
    refine (Subgroup.closure_le _).mpr fun g hg => ?_
    obtain ⟨i, x, rfl⟩ := hg
    rw [conjPerm_sliceBlocks B a len h i x]
    exact Subgroup.mem_map.mpr
      ⟨conjPerm B ⟨a + i.val, by omega⟩ x,
        Subgroup.subset_closure ⟨⟨a + i.val, by omega⟩, x, rfl⟩, by
        refine Equiv.ext fun u => ?_
        simp [τa, MulAut.conj_apply, Equiv.Perm.mul_apply]⟩
  have hnum : numOrbits (blockSubgroup B) ≤ numOrbits (blockSubgroup (sliceBlocks B a len h)) :=
    (numOrbits_conj (blockSubgroup B) τa).symm.trans_le (numOrbits_anti hsub)
  unfold orbitCoRank
  omega

private theorem evolVec_normSq_drop_eq_sub_orbitProj {W m : ℕ} (B : Fin m → PermBlock W)
    (v₀ : Fin W → ℝ) (j : Fin m) :
    let w₀ := fun u => v₀ u - orbitProj (blockSubgroup B) v₀ u
    (∑ u : Fin W, evolVec B v₀ j.val (Nat.le_of_lt j.isLt) u ^ 2) -
      (∑ u : Fin W, evolVec B v₀ (j.val + 1) j.isLt u ^ 2) =
    (∑ u : Fin W, evolVec B w₀ j.val (Nat.le_of_lt j.isLt) u ^ 2) -
      (∑ u : Fin W, evolVec B w₀ (j.val + 1) j.isLt u ^ 2) := by
  set G := blockSubgroup B
  intro w₀
  have hw_shift : ∀ (t : ℕ) (ht : t ≤ m) (u : Fin W),
      conjVec B v₀ t ht u = conjVec B w₀ t ht u + orbitProj G v₀ u := by
    intro t
    induction t with
    | zero =>
      intro _ u
      simp only [conjVec_zero, w₀]
      ring
    | succ t iht =>
      intro ht u
      set Pj : Fin W → Fin W → ℝ := fun x z => 𝔼 s : (B ⟨t, ht⟩).Seed,
        permMat (conjPerm B ⟨t, ht⟩ ((B ⟨t, ht⟩).sample s)) x z
      have hfix : vecMulMat (orbitProj G v₀) Pj = orbitProj G v₀ :=
        (orbitProj_vecMulMat_expect_perm (H := G) v₀
          (fun s => conjPerm B ⟨t, ht⟩ ((B ⟨t, ht⟩).sample s)) fun s =>
            Subgroup.subset_closure ⟨⟨t, ht⟩, _, rfl⟩).2
      rw [conjVec_succ B v₀ ⟨t, ht⟩, conjVec_succ B w₀ ⟨t, ht⟩]
      have hlin : vecMulMat (conjVec B v₀ t (Nat.le_of_lt ht)) Pj u =
          vecMulMat (conjVec B w₀ t (Nat.le_of_lt ht)) Pj u + vecMulMat (orbitProj G v₀) Pj u := by
        simp only [vecMulMat, iht (Nat.le_of_lt ht), add_mul, sum_add_distrib]
      rw [hlin, hfix]
  have hw_orth_all : ∀ (t : ℕ) (ht : t ≤ m), orbitProj G (conjVec B w₀ t ht) = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      exact orbitProj_eq_zero_of_sub G v₀
    | succ t iht =>
      intro ht
      rw [conjVec_succ B w₀ ⟨t, ht⟩]
      rw [(orbitProj_vecMulMat_expect_perm (H := G) _
        (fun s => conjPerm B ⟨t, ht⟩ ((B ⟨t, ht⟩).sample s)) fun s =>
          Subgroup.subset_closure ⟨⟨t, ht⟩, _, rfl⟩).1]
      exact iht (Nat.le_of_lt ht)
  have hnorm (t : ℕ) (ht : t ≤ m) :
      ∑ u : Fin W, evolVec B v₀ t ht u ^ 2 =
        ∑ u : Fin W, evolVec B w₀ t ht u ^ 2 + ∑ u : Fin W, orbitProj G v₀ u ^ 2 := by
    rw [← normSq_conjVec B v₀ t ht, ← normSq_conjVec B w₀ t ht]
    have hpt (u : Fin W) : conjVec B v₀ t ht u ^ 2 =
        conjVec B w₀ t ht u ^ 2 + orbitProj G v₀ u ^ 2 +
          2 * (conjVec B w₀ t ht u * orbitProj G v₀ u) := by
      rw [hw_shift t ht u]
      ring
    simp_rw [hpt, sum_add_distrib, ← mul_sum]
    have hcross : ∑ u : Fin W, conjVec B w₀ t ht u * orbitProj G v₀ u = 0 := by
      classical
      rw [sum_eq_sum_orbits G]
      refine sum_eq_zero fun O hO => ?_
      obtain ⟨u, _, rfl⟩ := mem_image.mp hO
      calc ∑ z ∈ orbitFinset G u, conjVec B w₀ t ht z * orbitProj G v₀ z
          = (∑ z ∈ orbitFinset G u, conjVec B w₀ t ht z) * orbitProj G v₀ u := by
            rw [sum_mul]
            exact sum_congr rfl fun z hz => by rw [orbitProj_eq_of_mem v₀ hz]
        _ = 0 := by
            have h0 := congrFun (hw_orth_all t ht) u
            simp only [orbitProj, Pi.zero_apply, div_eq_zero_iff] at h0
            rw [h0.resolve_right (Nat.cast_ne_zero.mpr
              (Finset.card_ne_zero.mpr ⟨u, mem_orbitFinset_self G u⟩)), zero_mul]
    rw [hcross, mul_zero, add_zero]
  rw [hnorm j.val (Nat.le_of_lt j.isLt), hnorm (j.val + 1) j.isLt]
  ring

private theorem sum_sqrt_normSq_drop_split {W m : ℕ} (B : Fin m → PermBlock W)
    (w₀ : Fin W → ℝ) {tStar : ℕ} (htStar_pos : 1 ≤ tStar) (htStar_le : tStar ≤ m) :
    let p := tStar - 1
    have hp_lt : p < m := by omega
    (∑ j : Fin m,
      Real.sqrt ((∑ u : Fin W, evolVec B w₀ j.val (Nat.le_of_lt j.isLt) u ^ 2) -
        (∑ u : Fin W, evolVec B w₀ (j.val + 1) j.isLt u ^ 2))) =
    (∑ j : Fin p,
      Real.sqrt ((∑ u : Fin W, evolVec (sliceBlocks B 0 p (by omega)) w₀ j.val
          (Nat.le_of_lt j.isLt) u ^ 2) -
        (∑ u : Fin W, evolVec (sliceBlocks B 0 p (by omega)) w₀
          (j.val + 1) j.isLt u ^ 2))) +
    Real.sqrt ((∑ u : Fin W, evolVec B w₀ p (Nat.le_of_lt hp_lt) u ^ 2) -
      (∑ u : Fin W, evolVec B w₀ (p + 1) hp_lt u ^ 2)) +
    (∑ j : Fin (m - tStar),
      Real.sqrt ((∑ u : Fin W, evolVec (sliceBlocks B tStar (m - tStar) (by omega))
          (evolVec B w₀ tStar htStar_le) j.val (Nat.le_of_lt j.isLt) u ^ 2) -
        (∑ u : Fin W, evolVec (sliceBlocks B tStar (m - tStar) (by omega))
          (evolVec B w₀ tStar htStar_le) (j.val + 1) j.isLt u ^ 2))) := by
  intro p hp_lt
  have hm_eq : m = (p + 1) + (m - tStar) := by omega
  let g : ℕ → ℝ := fun r =>
    if h : r < m then
      Real.sqrt ((∑ u : Fin W, evolVec B w₀ r (Nat.le_of_lt h) u ^ 2) -
        (∑ u : Fin W, evolVec B w₀ (r + 1) h u ^ 2))
    else 0
  have hL : ∑ j : Fin m,
      Real.sqrt ((∑ u : Fin W, evolVec B w₀ j.val (Nat.le_of_lt j.isLt) u ^ 2) -
        (∑ u : Fin W, evolVec B w₀ (j.val + 1) j.isLt u ^ 2)) =
      ∑ r ∈ range m, g r := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun j _ => by simp only [g, j.isLt, ↓reduceDIte]
  rw [hL, congrArg (fun n => ∑ r ∈ range n, g r) hm_eq, Finset.sum_range_add,
    Finset.sum_range_succ]
  congr 1
  · congr 1
    · rw [← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun j _ => ?_
      simp only [g, show j.val < m by omega, ↓reduceDIte]
      rw [evolVec_sliceBlocks_zero B w₀ p (by omega) j.val (Nat.le_of_lt j.isLt),
        evolVec_sliceBlocks_zero B w₀ p (by omega) (j.val + 1) j.isLt]
    · simp only [g, hp_lt, ↓reduceDIte]
  · rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    have hjlt : p + 1 + j.val < m := by omega
    simp only [g, hjlt, ↓reduceDIte]
    rw [evolVec_sliceBlocks B w₀ tStar (m - tStar) (by omega) j.val (Nat.le_of_lt j.isLt),
      evolVec_sliceBlocks B w₀ tStar (m - tStar) (by omega) (j.val + 1) j.isLt]
    have heq0 : evolVec B w₀ (p + 1 + j.val) (Nat.le_of_lt hjlt) =
        evolVec B w₀ (tStar + j.val) (by omega) := by congr 1; omega
    have heq1 : evolVec B w₀ (p + 1 + j.val + 1) hjlt =
        evolVec B w₀ (tStar + (j.val + 1)) (by omega) := by congr 1; omega
    rw [heq0, heq1]

private theorem norm_evolVec_contraction_of_prefix_rank {W m : ℕ} (hW : 2 ≤ W)
    (B : Fin m → PermBlock W)
    (heta : ∀ (j : Fin m) (u v : Fin W),
      |(B j).genMat u v - (B j).unifMat u v| ≤ 1 / (16 * (W : ℝ) ^ 4))
    (w₀ : Fin W → ℝ) (hw_orth : orbitProj (blockSubgroup B) w₀ = 0)
    {tStar : ℕ} (htStar_le : tStar ≤ m)
    (hrank_eq : orbitCoRank (blockSubgroup (sliceBlocks B 0 tStar (by omega))) =
      orbitCoRank (blockSubgroup B)) :
    Real.sqrt (∑ u : Fin W, evolVec B w₀ tStar htStar_le u ^ 2) ≤
      permBeta W * Real.sqrt (∑ u : Fin W, w₀ u ^ 2) := by
  let Bpre := sliceBlocks B 0 tStar (by omega)
  have hBpre_le : blockSubgroup Bpre ≤ blockSubgroup B := by
    refine (Subgroup.closure_le _).mpr fun g hg => ?_
    obtain ⟨i, x, rfl⟩ := hg
    have hcp' : conjPerm Bpre i x = conjPerm B ⟨0 + i.val, by omega⟩ x := by
      rw [conjPerm_sliceBlocks B 0 tStar (by omega) i x]
      exact Equiv.ext fun _ => rfl
    rw [hcp']; exact Subgroup.subset_closure ⟨⟨0 + i.val, by omega⟩, x, rfl⟩
  have hnum_eq : numOrbits (blockSubgroup Bpre) = numOrbits (blockSubgroup B) := by
    have h1 := numOrbits_le (blockSubgroup Bpre)
    have h2 := numOrbits_le (blockSubgroup B)
    have hcr : W - numOrbits (blockSubgroup Bpre) = W - numOrbits (blockSubgroup B) := hrank_eq
    omega
  have horth_pre : orbitProj (blockSubgroup Bpre) w₀ = 0 := by
    funext u
    simpa only [orbitProj, orbitFinset_eq_of_le_of_numOrbits_eq hBpre_le hnum_eq u] using
      congrFun hw_orth u
  have hsub41 := normSq_sub_conjVec_ge_of_orbitProj_eq_zero hW Bpre
    (fun j => heta ⟨0 + j.val, by omega⟩) w₀ horth_pre
  rw [normSq_conjVec, evolVec_sliceBlocks_zero B w₀ tStar (by omega) tStar le_rfl] at hsub41
  have hle_sq : ∑ u : Fin W, evolVec B w₀ tStar htStar_le u ^ 2 ≤
      (1 - 1 / (8 * (W : ℝ) ^ 3)) * ∑ u : Fin W, w₀ u ^ 2 := by linarith
  calc Real.sqrt (∑ u : Fin W, evolVec B w₀ tStar htStar_le u ^ 2)
      ≤ Real.sqrt ((1 - 1 / (8 * (W : ℝ) ^ 3)) * ∑ u : Fin W, w₀ u ^ 2) :=
        Real.sqrt_le_sqrt hle_sq
    _ = permBeta W * Real.sqrt (∑ u : Fin W, w₀ u ^ 2) := by
        rw [Real.sqrt_mul (by linarith [inv_eight_cube_lt_one hW])]; rfl

/-- **Double Induction on Orbit Co-Rank `k = W - |Orb(G)|`**:
for any `m` permutation ROBP blocks of width `W ≥ 2` with entrywise error `≤ 1 / (16 W⁴)`,
`∑ j, √(‖v_j‖₂² - ‖v_{j+1}‖₂²) ≤ K_W(k) · ‖v₀ - P_{Orb(G)} v₀‖₂`. -/
theorem sum_sqrt_normSq_drop_le {W : ℕ} (hW : 2 ≤ W) :
    ∀ (k m : ℕ) (B : Fin m → PermBlock W),
      (∀ (j : Fin m) (u v : Fin W),
        |(B j).genMat u v - (B j).unifMat u v| ≤ 1 / (16 * (W : ℝ) ^ 4)) →
      orbitCoRank (blockSubgroup B) ≤ k →
      ∀ (v₀ : Fin W → ℝ),
        ∑ j : Fin m,
            Real.sqrt ((∑ u : Fin W, evolVec B v₀ j.val (Nat.le_of_lt j.isLt) u ^ 2) -
              (∑ u : Fin W, evolVec B v₀ (j.val + 1) j.isLt u ^ 2)) ≤
          permK W k * Real.sqrt (∑ u : Fin W, (v₀ u - orbitProj (blockSubgroup B) v₀ u) ^ 2) := by
  intro k
  induction k with
  | zero =>
    intro m B _ hrank v₀
    have h0 : orbitCoRank (blockSubgroup B) = 0 := Nat.eq_zero_of_le_zero hrank
    have htriv (j : Fin m) :
        (∑ u : Fin W, evolVec B v₀ j.val (Nat.le_of_lt j.isLt) u ^ 2) -
          (∑ u : Fin W, evolVec B v₀ (j.val + 1) j.isLt u ^ 2) = 0 := by
      rw [← normSq_conjVec B v₀ j.val (Nat.le_of_lt j.isLt),
        ← normSq_conjVec B v₀ (j.val + 1) j.isLt, conjVec_succ]
      have hall1 (s : (B j).Seed) : conjPerm B j ((B j).sample s) = 1 :=
        orbitCoRank_eq_zero_imp h0 (Subgroup.subset_closure ⟨j, _, rfl⟩)
      have hmat : (fun u z => 𝔼 s : (B j).Seed, permMat (conjPerm B j ((B j).sample s)) u z) =
          permMat (1 : Equiv.Perm (Fin W)) := by funext u z; simp_rw [hall1, Fintype.expect_const]
      rw [hmat, normSq_vecMulMat_permMat, sub_self]
    simp_rw [htriv, Real.sqrt_zero, sum_const_zero, permK, zero_mul, le_refl]
  | succ k ih_k =>
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih_m =>
      intro B heta hrank v₀
      by_cases hle_k : orbitCoRank (blockSubgroup B) ≤ k
      · exact (ih_k m B heta hle_k v₀).trans
          (mul_le_mul_of_nonneg_right (permK_mono hW (Nat.le_succ k)) (Real.sqrt_nonneg _))
      · have hrank_eq : orbitCoRank (blockSubgroup B) = k + 1 := by omega
        set G := blockSubgroup B
        let w₀ : Fin W → ℝ := fun u => v₀ u - orbitProj G v₀ u
        simp_rw [evolVec_normSq_drop_eq_sub_orbitProj B v₀]
        classical
        have hex_t : ∃ t : ℕ, ∃ ht : t ≤ m,
            orbitCoRank (blockSubgroup (sliceBlocks B 0 t (by omega))) = k + 1 :=
          ⟨m, le_rfl, by
            have hsame : sliceBlocks B 0 m (by omega) = B := by
              funext i; simp only [sliceBlocks, zero_add]
            rw [hsame, hrank_eq]⟩
        let tStar := Nat.find hex_t
        obtain ⟨htStar_le, htStar_rank⟩ := Nat.find_spec hex_t
        have htStar_pos : 1 ≤ tStar := by
          by_contra h0
          have hbot : blockSubgroup (sliceBlocks B 0 tStar (by omega)) = ⊥ :=
            le_antisymm ((Subgroup.closure_le _).mpr fun _ ⟨i, _, _⟩ => absurd i.isLt (by omega))
              bot_le
          have hcr0 : orbitCoRank (blockSubgroup (sliceBlocks B 0 tStar (by omega))) = 0 := by
            rw [hbot, orbitCoRank, numOrbits_bot, Nat.sub_self]
          have hcr1 : orbitCoRank (blockSubgroup (sliceBlocks B 0 tStar (by omega))) = k + 1 :=
            htStar_rank
          omega
        let p := tStar - 1
        have hp_lt : p < m := by omega
        have hp_rank : orbitCoRank (blockSubgroup (sliceBlocks B 0 p (by omega))) ≤ k := by
          have hle := (orbitCoRank_sliceBlocks_le B 0 p (by omega)).trans hrank
          have hne : orbitCoRank (blockSubgroup (sliceBlocks B 0 p (by omega))) ≠ k + 1 := fun h =>
            Nat.find_min hex_t (by omega : p < tStar) ⟨by omega, h⟩
          omega
        have hpart1 := (ih_k p (sliceBlocks B 0 p (by omega)) (fun j => heta ⟨0 + j.val, by omega⟩)
          hp_rank w₀).trans (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (normSq_sub_orbitProj_le _ w₀)) (permK_nonneg hW k))
        have hpart2 : Real.sqrt ((∑ u : Fin W, evolVec B w₀ p (Nat.le_of_lt hp_lt) u ^ 2) -
              (∑ u : Fin W, evolVec B w₀ (p + 1) hp_lt u ^ 2)) ≤
              Real.sqrt (∑ u : Fin W, w₀ u ^ 2) := by
          apply Real.sqrt_le_sqrt
          have hnn : 0 ≤ ∑ u : Fin W, evolVec B w₀ (p + 1) hp_lt u ^ 2 :=
            sum_nonneg fun _ _ => sq_nonneg _
          have hle := normSq_conjVec_anti_le B w₀ (Nat.zero_le p) (Nat.le_of_lt hp_lt)
          rw [conjVec_zero, normSq_conjVec] at hle; linarith
        have hcontr := norm_evolVec_contraction_of_prefix_rank hW B heta w₀
          (orbitProj_eq_zero_of_sub G v₀) htStar_le (htStar_rank.trans hrank_eq.symm)
        have hpart3 := ((ih_m (m - tStar) (by omega) (sliceBlocks B tStar (m - tStar) (by omega))
          (fun j => heta ⟨tStar + j.val, by omega⟩)
          ((orbitCoRank_sliceBlocks_le B tStar (m - tStar) (by omega)).trans hrank)
          (evolVec B w₀ tStar htStar_le)).trans (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (normSq_sub_orbitProj_le _ _)) (permK_nonneg hW (k + 1)))).trans
          (mul_le_mul_of_nonneg_left hcontr (permK_nonneg hW (k + 1)))
        rw [sum_sqrt_normSq_drop_split B w₀ htStar_pos htStar_le]
        have hclose := permK_succ_eq hW k
        calc _ ≤ permK W k * Real.sqrt (∑ u : Fin W, w₀ u ^ 2) +
                Real.sqrt (∑ u : Fin W, w₀ u ^ 2) +
                permBeta W * permK W (k + 1) * Real.sqrt (∑ u : Fin W, w₀ u ^ 2) := by
              linarith [hpart1, hpart2, hpart3]
          _ = (permK W k + 1 + permBeta W * permK W (k + 1)) *
                Real.sqrt (∑ u : Fin W, w₀ u ^ 2) := by ring
          _ = permK W (k + 1) * Real.sqrt (∑ u : Fin W, w₀ u ^ 2) := by rw [hclose]

/-- Unprojected corollary of orbit co-rank induction: for any `v₀ : Fin W → ℝ`,
`∑_j √(‖v_j‖₂² - ‖v_{j+1}‖₂²) ≤ K_W(W - 1) · ‖v₀‖₂`. -/
theorem sum_sqrt_normSq_drop_le_of_width {W m : ℕ} (hW : 2 ≤ W) (B : Fin m → PermBlock W)
    (heta : ∀ (j : Fin m) (u v : Fin W),
      |(B j).genMat u v - (B j).unifMat u v| ≤ 1 / (16 * (W : ℝ) ^ 4))
    (v₀ : Fin W → ℝ) :
    ∑ j : Fin m,
        Real.sqrt ((∑ u : Fin W, evolVec B v₀ j.val (Nat.le_of_lt j.isLt) u ^ 2) -
          (∑ u : Fin W, evolVec B v₀ (j.val + 1) j.isLt u ^ 2)) ≤
      permK W (W - 1) * Real.sqrt (∑ u : Fin W, v₀ u ^ 2) := by
  have h1 := sum_sqrt_normSq_drop_le hW (W - 1) m B heta
    (orbitCoRank_le (by omega : 1 ≤ W) _) v₀
  exact h1.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (normSq_sub_orbitProj_le _ v₀)) (permK_nonneg hW (W - 1)))

/-- Centered corollary of orbit co-rank induction: since every orbit is contained in `univ`,
subtracting any constant vector `c · 1` does not change `v₀ - orbitProj G v₀`, so
`∑_j √(‖v_j‖₂² - ‖v_{j+1}‖₂²) ≤ K_W(W - 1) · ‖v₀ - c · 1‖₂`. -/
theorem sum_sqrt_normSq_drop_le_sub_const {W m : ℕ} (hW : 2 ≤ W) (B : Fin m → PermBlock W)
    (heta : ∀ (j : Fin m) (u v : Fin W),
      |(B j).genMat u v - (B j).unifMat u v| ≤ 1 / (16 * (W : ℝ) ^ 4))
    (v₀ : Fin W → ℝ) (c : ℝ) :
    ∑ j : Fin m,
        Real.sqrt ((∑ u : Fin W, evolVec B v₀ j.val (Nat.le_of_lt j.isLt) u ^ 2) -
          (∑ u : Fin W, evolVec B v₀ (j.val + 1) j.isLt u ^ 2)) ≤
      permK W (W - 1) * Real.sqrt (∑ u : Fin W, (v₀ u - c) ^ 2) := by
  have h1 := sum_sqrt_normSq_drop_le hW (W - 1) m B heta
    (orbitCoRank_le (by omega : 1 ≤ W) _) v₀
  have hsub : ∀ u : Fin W, v₀ u - orbitProj (blockSubgroup B) v₀ u =
      (v₀ u - c) - orbitProj (blockSubgroup B) (fun z => v₀ z - c) u := by
    intro u
    have hc : orbitProj (blockSubgroup B) (fun z => v₀ z - c) u =
        orbitProj (blockSubgroup B) v₀ u - c := by
      simp only [orbitProj, sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div]
      have hpos : (#(orbitFinset (blockSubgroup B) u) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨u, mem_orbitFinset_self _ u⟩)
      rw [mul_div_cancel_left₀ c hpos]
    rw [hc]; ring
  have hle : ∑ u : Fin W, (v₀ u - orbitProj (blockSubgroup B) v₀ u) ^ 2 ≤
      ∑ u : Fin W, (v₀ u - c) ^ 2 := by
    simp_rw [hsub]
    exact normSq_sub_orbitProj_le _ (fun z => v₀ z - c)
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (permK_nonneg hW (W - 1)))

end PermBlock

/-! ### Spine replacement closure and all-width permutation ROBP INW theorem -/

/-- Build a `PermBlock W` from a permutation ROBP `P` on slice `[start, start + 2^q)` with a
level-`q` INW subtower sampler. -/
private noncomputable def permBlockOfSlice {X Vq : Type} [Fintype Vq] [Nonempty Vq]
    (bit : X → Bool) {q L W : ℕ} (Tq : Tower X q Vq)
    (P : ReadOnceProgram L (Fin W) Bool) (hP : P.IsPermutation) (start : ℕ) : PermBlock W where
  len := 2 ^ q
  layer t b := Equiv.ofBijective (fun u => P.stepAt (start + t.val) u b) (by
    dsimp only [ReadOnceProgram.stepAt]
    split_ifs with h
    · exact hP ⟨start + t.val, h⟩ b
    · exact Function.bijective_id)
  Seed := Vq
  sample := projBlocks bit Tq

private theorem permBlockOfSlice_evalPerm {X Vq : Type} [Fintype Vq] [Nonempty Vq]
    (bit : X → Bool) {q L W : ℕ} (Tq : Tower X q Vq)
    (P : ReadOnceProgram L (Fin W) Bool) (hP : P.IsPermutation) (start : ℕ)
    (y : BitString (2 ^ q)) (u : Fin W) :
    (permBlockOfSlice bit Tq P hP start).evalPerm y u = Regular.detRun P.stepAt start y u := by
  have haux : ∀ (k : ℕ) (hk : k ≤ 2 ^ q) (u : Fin W),
      Fin.foldl k (fun σ i => (permBlockOfSlice bit Tq P hP start).layer
          ⟨i.val, by dsimp only [permBlockOfSlice]; omega⟩
          (y ⟨i.val, by omega⟩) * σ) 1 u =
        Regular.detRun P.stepAt start (sliceBits y 0 k) u := by
    intro k
    induction k with
    | zero => intro _ u; simp
    | succ k ih =>
      intro hk u
      simp only [Fin.foldl_succ_last, Fin.val_castSucc, Fin.val_last]
      rw [Equiv.Perm.mul_apply, ih (Nat.le_of_lt hk) u]
      have hsnoc : List.ofFn (sliceBits y 0 (k + 1)) =
          List.ofFn (sliceBits y 0 k) ++ [y ⟨k, hk⟩] := by
        refine List.ext_getElem (by simp) fun i hi _ => ?_
        simp only [List.length_ofFn] at hi
        by_cases hik : i < k
        · rw [List.getElem_append_left (by simp [hik]), List.getElem_ofFn, List.getElem_ofFn]
          simp only [sliceBits, zero_add, show i < 2 ^ q by omega, ↓reduceDIte]
        · have heq : i = k := by omega
          subst heq
          rw [List.getElem_append_right (by simp), List.getElem_singleton, List.getElem_ofFn]
          simp only [sliceBits, zero_add]
          rw [dite_eq_left (show i < 2 ^ q by omega)]
      rw [Regular.detRun_eq_foldlIdx, Regular.detRun_eq_foldlIdx, hsnoc, List.foldlIdx_append,
        List.length_ofFn, List.foldlIdx_cons, List.foldlIdx_nil]
      rfl
  have hslice : sliceBits y 0 (2 ^ q) = y := by
    funext i; simp only [sliceBits, zero_add, i.isLt, ↓reduceDIte]
  have h := haux (2 ^ q) le_rfl u
  rw [hslice] at h
  exact h

private theorem spineReplacement_perm_step_pointwise {W r : ℕ}
    {X V : Type} [Fintype X] [Nonempty X] [Fintype V]
    {bit : X → Bool} (hbit : IsBalancedBit bit)
    (T : Tower X r V) (P : ReadOnceProgram (2 ^ r) (Fin W) Bool)
    {mStar mHi : ℕ} (sp : DyadicSpine r mStar mHi) (v₀ : Fin W) (S₀ : Finset (Fin W))
    (h : BitString (2 ^ r) → ℝ) (j : Fin sp.len) (x : BitString (2 ^ r)) :
    let μ := spineDist bit hbit T P sp v₀
    let step := towerStepAt T (sp.exp j) (sp.exp_lt j)
    let Mgen := genBlockMat bit step.prev P (sp.pref j.val)
    let gR_raw : BitString (2 ^ r) → Fin W → ℝ := fun x z =>
      h x * centeredInd (preimage P (sp.pref (j.val + 1)) mStar x S₀) z
    (∑ u : Fin W, μ j.val u *
      (if stateRun P (sp.pref j.val) mStar u x ∈ S₀ then (1 : ℝ) else 0)) * h x -
    (∑ u : Fin W, μ (j.val + 1) u *
      (if stateRun P (sp.pref (j.val + 1)) mStar u x ∈ S₀ then 1 else 0)) * h x =
    ∑ z : Fin W,
      (∑ a : Fin W, μ j.val a *
        ((if Regular.detRun P.stepAt (sp.pref j.val)
            (sliceBits x (sp.pref j.val) (2 ^ sp.exp j)) a = z
            then (1 : ℝ) else 0) - Mgen a z)) *
      gR_raw x z := by
  intro μ step Mgen gR_raw
  set Sj := preimage P (sp.pref (j.val + 1)) mStar x S₀
  have hstep_run (a : Fin W) : stateRun P (sp.pref j.val) (sp.pref (j.val + 1)) a x =
      Regular.detRun P.stepAt (sp.pref j.val)
        (sliceBits x (sp.pref j.val) (2 ^ sp.exp j)) a := by
    unfold stateRun
    generalize hlen : sp.pref (j.val + 1) - sp.pref j.val = d
    rw [sp.pref_succ j, Nat.add_sub_cancel_left] at hlen
    subst hlen
    rfl
  have hsum_zero : ∑ z : Fin W, (∑ a : Fin W, μ j.val a *
      ((if Regular.detRun P.stepAt (sp.pref j.val)
          (sliceBits x (sp.pref j.val) (2 ^ sp.exp j)) a = z
          then (1 : ℝ) else 0) - Mgen a z)) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun a _ => ?_
    rw [← mul_sum, sum_sub_distrib]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte]
    have hMrow : ∑ z : Fin W, Mgen a z = 1 := by
      simp only [Mgen, genBlockMat, ← expect_sum_comm, sum_ite_eq, mem_univ, ↓reduceIte,
        Fintype.expect_const]
    rw [hMrow, sub_self, mul_zero]
  let dvec (z : Fin W) : ℝ := ∑ a : Fin W, μ j.val a *
    ((if Regular.detRun P.stepAt (sp.pref j.val)
        (sliceBits x (sp.pref j.val) (2 ^ sp.exp j)) a = z
        then (1 : ℝ) else 0) - Mgen a z)
  have hcenter : ∑ z : Fin W, dvec z * gR_raw x z =
      (∑ z : Fin W, dvec z * indVec Sj z) * h x := by
    have hpt (z : Fin W) : dvec z * gR_raw x z =
        dvec z * indVec Sj z * h x - dvec z * (h x * ((#Sj : ℝ) / W)) := by
      dsimp only [gR_raw, centeredInd]
      ring
    simp_rw [hpt]
    rw [sum_sub_distrib, ← sum_mul, ← sum_mul, hsum_zero, zero_mul, sub_zero]
  change _ = ∑ z : Fin W, dvec z * gR_raw x z
  rw [hcenter, ← sub_mul]
  congr 1
  have hLterm : ∑ a : Fin W, μ j.val a *
      (if stateRun P (sp.pref j.val) mStar a x ∈ S₀ then (1 : ℝ) else 0) =
      ∑ z : Fin W, (∑ a : Fin W, μ j.val a *
        (if Regular.detRun P.stepAt (sp.pref j.val)
            (sliceBits x (sp.pref j.val) (2 ^ sp.exp j)) a = z
          then (1 : ℝ) else 0)) * indVec Sj z := by
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [stateRun_trans P (sp.pref_mono (Nat.le_succ _) j.isLt) (sp.pref_le_mStar j.isLt),
      hstep_run a, Finset.sum_eq_single (Regular.detRun P.stepAt (sp.pref j.val)
        (sliceBits x (sp.pref j.val) (2 ^ sp.exp j)) a)]
    · simp [indVec, Sj, mem_preimage]
    · intro z _ hz
      simp [Ne.symm hz]
    · intro hz
      exact absurd (mem_univ _) hz
  have hRterm : ∑ z : Fin W, μ (j.val + 1) z *
      (if stateRun P (sp.pref (j.val + 1)) mStar z x ∈ S₀ then (1 : ℝ) else 0) =
      ∑ z : Fin W, (∑ a : Fin W, μ j.val a * Mgen a z) * indVec Sj z :=
    sum_congr rfl fun z _ => by
      simp only [μ, spineDist, j.isLt, ↓reduceDIte, vecMulMat, Mgen, step, indVec, Sj,
        mem_preimage]
  rw [hLterm, hRterm, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [← sub_mul, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

private theorem spineReplacement_perm_step_rew {W r : ℕ}
    {X V : Type} [Fintype X] [Nonempty X] [Fintype V]
    {bit : X → Bool} (hbit : IsBalancedBit bit)
    (T : Tower X r V) (P : ReadOnceProgram (2 ^ r) (Fin W) Bool)
    {mStar mHi : ℕ} (hm1 : mStar < mHi) (hm2 : mHi ≤ 2 ^ r)
    (sp : DyadicSpine r mStar mHi) (v₀ : Fin W) (S₀ : Finset (Fin W))
    (h : BitString (2 ^ r) → ℝ) (hdep : DependsOnInterval mStar mHi h) (j : Fin sp.len) :
    let μ := spineDist bit hbit T P sp v₀
    let step := towerStepAt T (sp.exp j) (sp.exp_lt j)
    let Mgen := genBlockMat bit step.prev P (sp.pref j.val)
    let F : step.V → Fin W → ℝ := fun u z => ∑ a : Fin W, μ j.val a *
      ((if Regular.detRun P.stepAt (sp.pref j.val) (projBlocks bit step.prev u) a = z
          then (1 : ℝ) else 0) - Mgen a z)
    let gR_raw : BitString (2 ^ r) → Fin W → ℝ := fun x z =>
      h x * centeredInd (preimage P (sp.pref (j.val + 1)) mStar x S₀) z
    let H : step.V → Fin W → ℝ := fun u z =>
      gR_raw (embedBits (2 ^ r) (sp.pref (j.val + 1)) (2 ^ sp.exp j)
        (projBlocks bit step.prev u)) z
    (𝔼 v : V, (∑ u : Fin W, μ j.val u *
        (if stateRun P (sp.pref j.val) mStar u (projBlocks bit T v) ∈ S₀ then (1 : ℝ) else 0)) *
        h (projBlocks bit T v)) -
      (𝔼 v : V, (∑ u : Fin W, μ (j.val + 1) u *
        (if stateRun P (sp.pref (j.val + 1)) mStar u (projBlocks bit T v) ∈ S₀ then 1 else 0)) *
        h (projBlocks bit T v)) =
      𝔼 u : step.V, 𝔼 e : step.D, ∑ z : Fin W, F u z * H (step.rotMap.neighbor u e) z := by
  intro μ step Mgen F gR_raw H
  have hgR_dep : DependsOnInterval (sp.pref (j.val + 1)) mHi gR_raw := by
    intro x y hxy
    funext z
    have hh := hdep x y fun i hlo hhi => hxy i ((sp.pref_le_mStar j.isLt).trans hlo) hhi
    have hpre : preimage P (sp.pref (j.val + 1)) mStar x S₀ =
        preimage P (sp.pref (j.val + 1)) mStar y S₀ := by
      ext u
      simp only [mem_preimage]
      have hst : stateRun P (sp.pref (j.val + 1)) mStar u x =
          stateRun P (sp.pref (j.val + 1)) mStar u y :=
        dependsOnInterval_stateRun P (sp.pref (j.val + 1)) mStar u x y fun i hlo hhi =>
          hxy i hlo (hhi.trans hm1)
      rw [hst]
    simp only [gR_raw, hh, hpre]
  have h1 : (𝔼 v : V, (∑ u : Fin W, μ j.val u *
        (if stateRun P (sp.pref j.val) mStar u (projBlocks bit T v) ∈ S₀ then (1 : ℝ) else 0)) *
        h (projBlocks bit T v)) -
      (𝔼 v : V, (∑ u : Fin W, μ (j.val + 1) u *
        (if stateRun P (sp.pref (j.val + 1)) mStar u (projBlocks bit T v) ∈ S₀ then 1 else 0)) *
        h (projBlocks bit T v)) =
      𝔼 v : V, ∑ z : Fin W,
      (∑ a : Fin W, μ j.val a *
        ((if Regular.detRun P.stepAt (sp.pref j.val)
            (sliceBits (projBlocks bit T v) (sp.pref j.val) (2 ^ sp.exp j)) a = z
            then (1 : ℝ) else 0) - Mgen a z)) *
      gR_raw (embedBits (2 ^ r) (sp.pref (j.val + 1)) (2 ^ sp.exp j)
        (sliceBits (projBlocks bit T v) (sp.pref (j.val + 1)) (2 ^ sp.exp j))) z := by
    rw [← expect_sub_distrib]
    refine expect_congr rfl fun v _ => ?_
    set x := projBlocks bit T v
    simp_rw [(congrFun (dependsOnInterval_eq_comp_slice hgR_dep (sp.mHi_le_sibling j) x) _).symm]
    exact spineReplacement_perm_step_pointwise hbit T P sp v₀ S₀ h j x
  rw [h1, expect_sum_comm]
  have hstep_sum (z : Fin W) :
      (𝔼 v : V,
        (∑ a : Fin W, μ j.val a *
          ((if Regular.detRun P.stepAt (sp.pref j.val)
              (sliceBits (projBlocks bit T v) (sp.pref j.val) (2 ^ sp.exp j)) a = z
              then (1 : ℝ) else 0) - Mgen a z)) *
        gR_raw (embedBits (2 ^ r) (sp.pref (j.val + 1)) (2 ^ sp.exp j)
          (sliceBits (projBlocks bit T v) (sp.pref (j.val + 1)) (2 ^ sp.exp j))) z) =
      𝔼 u : step.V, 𝔼 e : step.D, F u z * H (step.rotMap.neighbor u e) z :=
    expect_spine_sibling_eq hbit T (hm1.trans_le hm2) sp j
      (fun y => ∑ a : Fin W, μ j.val a *
        ((if Regular.detRun P.stepAt (sp.pref j.val) y a = z then (1 : ℝ) else 0) - Mgen a z))
      (fun y => gR_raw (embedBits (2 ^ r) (sp.pref (j.val + 1)) (2 ^ sp.exp j) y) z)
  simp_rw [hstep_sum]
  rw [← expect_sum_comm]
  exact expect_congr rfl fun _ _ => (expect_sum_comm ..).symm

private theorem spineReplacement_perm_step_bound {W r : ℕ} (hW : 2 ≤ W) {lam : ℝ} (hlam0 : 0 ≤ lam)
    {X V : Type} [Fintype X] [Fintype V]
    {bit : X → Bool} (hbit : IsBalancedBit bit)
    (T : Tower X r V) (hT : T.AllSpectralLe lam)
    (P : ReadOnceProgram (2 ^ r) (Fin W) Bool) (hP : P.IsPermutation)
    {mStar mHi : ℕ} (hm1 : mStar < mHi) (hm2 : mHi ≤ 2 ^ r)
    (sp : DyadicSpine r mStar mHi) (v₀ : Fin W) (S₀ : Finset (Fin W))
    (h : BitString (2 ^ r) → ℝ) (hdep : DependsOnInterval mStar mHi h)
    (hbdd : ∀ x, |h x| ≤ 1) (j : Fin sp.len) :
    let μ := spineDist bit hbit T P sp v₀
    |(𝔼 v : V, (∑ u : Fin W, μ j.val u *
        (if stateRun P (sp.pref j.val) mStar u (projBlocks bit T v) ∈ S₀ then (1 : ℝ) else 0)) *
        h (projBlocks bit T v)) -
      (𝔼 v : V, (∑ u : Fin W, μ (j.val + 1) u *
        (if stateRun P (sp.pref (j.val + 1)) mStar u (projBlocks bit T v) ∈ S₀ then 1 else 0)) *
        h (projBlocks bit T v))| ≤
      lam * (Real.sqrt W / 2) *
        Real.sqrt ((∑ u : Fin W, μ j.val u ^ 2) - (∑ u : Fin W, μ (j.val + 1) u ^ 2)) := by
  have : Nonempty X := hbit.nonempty
  intro μ
  let step := towerStepAt T (sp.exp j) (sp.exp_lt j)
  have hspec := towerStepAt_allSpectralLe T hT (sp.exp j) (sp.exp_lt j)
  let Mgen := genBlockMat bit step.prev P (sp.pref j.val)
  let Bblock := permBlockOfSlice bit step.prev P hP (sp.pref j.val)
  let F : step.V → Fin W → ℝ := fun u z => ∑ a : Fin W, μ j.val a *
    ((if Regular.detRun P.stepAt (sp.pref j.val) (projBlocks bit step.prev u) a = z
        then (1 : ℝ) else 0) - Mgen a z)
  let gR_raw : BitString (2 ^ r) → Fin W → ℝ := fun x z =>
    h x * centeredInd (preimage P (sp.pref (j.val + 1)) mStar x S₀) z
  let H : step.V → Fin W → ℝ := fun u z =>
    gR_raw (embedBits (2 ^ r) (sp.pref (j.val + 1)) (2 ^ sp.exp j) (projBlocks bit step.prev u)) z
  have hF0 (z : Fin W) : 𝔼 u : step.V, F u z = 0 := by
    simp only [F, expect_sum_comm, ← mul_expect, expect_sub_distrib, Fintype.expect_const]
    exact sum_eq_zero fun a _ => by simp [Mgen, genBlockMat]
  have hF_normSq : 𝔼 u : step.V, ∑ z : Fin W, F u z ^ 2 =
      (∑ z : Fin W, μ j.val z ^ 2) - (∑ z : Fin W, μ (j.val + 1) z ^ 2) := by
    have hF_split (u : step.V) (z : Fin W) : F u z =
        vecMulMat (μ j.val) (permMat (Bblock.evalPerm (projBlocks bit step.prev u))) z -
          μ (j.val + 1) z := by
      simp only [F, vecMulMat, permMat, mul_sub, sum_sub_distrib, μ, spineDist, j.isLt,
        ↓reduceDIte, Mgen, step, Bblock]
      congr 1; exact sum_congr rfl fun a _ => by rw [permBlockOfSlice_evalPerm]
    simp_rw [hF_split]
    have hexp_pt (u : step.V) :
        ∑ z : Fin W, (vecMulMat (μ j.val)
            (permMat (Bblock.evalPerm (projBlocks bit step.prev u))) z - μ (j.val + 1) z) ^ 2 =
        ∑ z : Fin W, μ j.val z ^ 2 -
          2 * ∑ z : Fin W, vecMulMat (μ j.val)
            (permMat (Bblock.evalPerm (projBlocks bit step.prev u))) z * μ (j.val + 1) z +
          ∑ z : Fin W, μ (j.val + 1) z ^ 2 := by
      have h1 (z : Fin W) :
          (vecMulMat (μ j.val)
            (permMat (Bblock.evalPerm (projBlocks bit step.prev u))) z - μ (j.val + 1) z) ^ 2 =
          vecMulMat (μ j.val) (permMat (Bblock.evalPerm (projBlocks bit step.prev u))) z ^ 2 -
          2 * (vecMulMat (μ j.val)
            (permMat (Bblock.evalPerm (projBlocks bit step.prev u))) z * μ (j.val + 1) z) +
          μ (j.val + 1) z ^ 2 := by ring
      simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, normSq_vecMulMat_permMat]
    simp_rw [hexp_pt]
    rw [expect_add_distrib, expect_sub_distrib, Fintype.expect_const, Fintype.expect_const,
      ← mul_expect, expect_sum_comm]
    have hmean (z : Fin W) : 𝔼 u : step.V, vecMulMat (μ j.val)
        (permMat (Bblock.evalPerm (projBlocks bit step.prev u))) z * μ (j.val + 1) z =
        μ (j.val + 1) z ^ 2 := by
      rw [← expect_mul, sq]; congr 1
      simp only [vecMulMat, permMat, expect_sum_comm, ← mul_expect, μ, spineDist, j.isLt,
        ↓reduceDIte, genBlockMat, Bblock, step]
      refine sum_congr rfl fun a _ => congrArg _ (expect_congr rfl fun u _ => ?_)
      rw [permBlockOfSlice_evalPerm]
    simp_rw [hmean]; ring
  have hH_normSq : 𝔼 u : step.V, ∑ z : Fin W, H u z ^ 2 ≤ (W : ℝ) / 4 := by
    refine (expect_le_expect fun u _ => ?_).trans_eq (Fintype.expect_const _)
    set y := embedBits (2 ^ r) (sp.pref (j.val + 1)) (2 ^ sp.exp j) (projBlocks bit step.prev u)
    have hsq : ∑ z : Fin W, H u z ^ 2 =
        h y ^ 2 * ∑ z : Fin W, centeredInd (preimage P (sp.pref (j.val + 1)) mStar y S₀) z ^ 2 := by
      simp only [H, gR_raw, y, mul_pow, ← mul_sum]
    rw [hsq]
    have hh1 : h y ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hbdd y, abs_nonneg (h y)]
    exact (mul_le_mul hh1 (sum_sq_centeredInd_le (by omega) _)
      (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [spineReplacement_perm_step_rew hbit T P hm1 hm2 sp v₀ S₀ h hdep j]
  have heml := abs_expect_inner_neighbor_le step.rotMap F H hF0
  rw [hF_normSq] at heml
  have hsqH : Real.sqrt (𝔼 u : step.V, ∑ z : Fin W, H u z ^ 2) ≤ Real.sqrt W / 2 :=
    (Real.sqrt_le_sqrt hH_normSq).trans_eq (by
      rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)])
  calc |𝔼 u : step.V, 𝔼 e : step.D, ∑ z : Fin W, F u z * H (step.rotMap.neighbor u e) z|
      ≤ step.rotMap.spectralExpansion *
          Real.sqrt ((∑ z : Fin W, μ j.val z ^ 2) - (∑ z : Fin W, μ (j.val + 1) z ^ 2)) *
          Real.sqrt (𝔼 u : step.V, ∑ z : Fin W, H u z ^ 2) := heml
    _ ≤ lam *
          Real.sqrt ((∑ z : Fin W, μ j.val z ^ 2) - (∑ z : Fin W, μ (j.val + 1) z ^ 2)) *
          (Real.sqrt W / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hspec.2 (Real.sqrt_nonneg _))
          hsqH (Real.sqrt_nonneg _) (mul_nonneg hlam0 (Real.sqrt_nonneg _))
    _ = lam * (Real.sqrt W / 2) *
          Real.sqrt ((∑ z : Fin W, μ j.val z ^ 2) - (∑ z : Fin W, μ (j.val + 1) z ^ 2)) := by
        ring

private theorem spineReplacement_perm_heta {W r : ℕ} (hW : 2 ≤ W) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam_le : lam ≤ permLambdaMax W)
    (ih : ∀ q < r, SpineReplacement W ReadOnceProgram.IsPermutation q lam (permConst W))
    {X V : Type} [Fintype X] [Nonempty X]
    {bit : X → Bool} (hbit : IsBalancedBit bit)
    (T : Tower X r V) (hT : T.AllSpectralLe lam)
    (P : ReadOnceProgram (2 ^ r) (Fin W) Bool) (hP : P.IsPermutation)
    {mStar mHi : ℕ} (sp : DyadicSpine r mStar mHi) (j : Fin sp.len) (u v : Fin W) :
    let Bblock := permBlockOfSlice bit (towerStepAt T (sp.exp j) (sp.exp_lt j)).prev
      P hP (sp.pref j.val)
    |Bblock.genMat u v - Bblock.unifMat u v| ≤ 1 / (16 * (W : ℝ) ^ 4) := by
  intro Bblock
  have hspec := towerStepAt_allSpectralLe T hT (sp.exp j) (sp.exp_lt j)
  have hentry := abs_genBlockMat_sub_unifBlockMat_le
    (ClassPred := ReadOnceProgram.IsPermutation)
    (fun h => h.isRegular) (fun a h => padProgram_isPermutation h a)
    (fun st len s0 acc h => sliceProgram_isPermutation h st len s0 acc)
    hlam0 (permConst_pos hW).le (ih (sp.exp j) (sp.exp_lt j))
    hbit (towerStepAt T (sp.exp j) (sp.exp_lt j)).prev hspec.1 P hP (sp.pref j.val) u v
  have heq1 : Bblock.genMat u v =
      genBlockMat bit (towerStepAt T (sp.exp j) (sp.exp_lt j)).prev P (sp.pref j.val) u v := by
    simp only [PermBlock.genMat, genBlockMat, Bblock]
    refine expect_congr rfl fun s _ => ?_
    have hev := permBlockOfSlice_evalPerm bit (towerStepAt T (sp.exp j) (sp.exp_lt j)).prev P hP
      (sp.pref j.val) (projBlocks bit (towerStepAt T (sp.exp j) (sp.exp_lt j)).prev s) u
    change (if (permBlockOfSlice bit (towerStepAt T (sp.exp j) (sp.exp_lt j)).prev P hP
        (sp.pref j.val)).evalPerm
        (projBlocks bit (towerStepAt T (sp.exp j) (sp.exp_lt j)).prev s) u = v
      then (1 : ℝ) else 0) = _
    rw [hev]
  have heq2 : Bblock.unifMat u v = unifBlockMat P (sp.pref j.val) (2 ^ sp.exp j) u v := by
    simp only [PermBlock.unifMat, unifBlockMat, Bblock]
    refine expect_congr rfl fun y _ => ?_
    have hev := permBlockOfSlice_evalPerm bit (towerStepAt T (sp.exp j) (sp.exp_lt j)).prev P hP
      (sp.pref j.val) y u
    change (if (permBlockOfSlice bit (towerStepAt T (sp.exp j) (sp.exp_lt j)).prev P hP
        (sp.pref j.val)).evalPerm y u = v then (1 : ℝ) else 0) = _
    rw [hev]
  rw [heq1, heq2]
  have hW1 : (0 : ℝ) < (W : ℝ) - 1 := by cast_linarith
  have hC := permConst_pos hW
  have hWpos : (W : ℝ) ≠ 0 := by positivity
  refine hentry.trans ((mul_le_mul_of_nonneg_left hlam_le (by positivity)).trans_eq ?_)
  unfold permLambdaMax; field_simp

/-- **Spine replacement closure for permutation ROBPs (`SR(W, Perm_W, r, C_perm(W))`)**: for every
width `W ≥ 2`, every `r : ℕ`, and every `0 ≤ lam ≤ permLambdaMax W`, the spine replacement property
holds for all permutation ROBPs of width `W` with constant `permConst W`. -/
theorem spineReplacement_perm {W : ℕ} (hW : 2 ≤ W) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam_le : lam ≤ permLambdaMax W) :
    ∀ r : ℕ, SpineReplacement W ReadOnceProgram.IsPermutation r lam (permConst W) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro X V _ _ _ bit hbit T hT P hP mStar mHi hm0 hm1 hm2 v₀ S₀ h hdep hbdd
    have : Nonempty X := hbit.nonempty
    dsimp only
    set sp := mkDyadicSpine r mStar mHi hm1 hm2
    set μ := spineDist bit hbit T P sp v₀
    let E : ℕ → ℝ := fun j =>
      𝔼 v : V, (∑ u : Fin W, μ j u *
        (if stateRun P (sp.pref j) mStar u (projBlocks bit T v) ∈ S₀ then (1 : ℝ) else 0)) *
        h (projBlocks bit T v)
    have hE0 : E 0 =
        𝔼 v : V, (if stateRun P 0 mStar v₀ (projBlocks bit T v) ∈ S₀ then (1 : ℝ) else 0) *
          h (projBlocks bit T v) := by
      refine expect_congr rfl fun v _ => congrArg (· * _) ?_
      simp only [μ, spineDist, sp.pref_zero]
      rw [Finset.sum_eq_single v₀]
      · simp
      · intro u _ hu; simp [hu]
      · intro hv; exact absurd (mem_univ v₀) hv
    simp_rw [sub_mul]
    rw [expect_sub_distrib, ← hE0]
    change |E 0 - E sp.len| ≤ permConst W * lam
    let Bseq : Fin sp.len → PermBlock W := fun j =>
      permBlockOfSlice bit (towerStepAt T (sp.exp j) (sp.exp_lt j)).prev P hP (sp.pref j.val)
    have hμ_eq_evol : ∀ (j : ℕ) (hj : j ≤ sp.len),
        μ j = PermBlock.evolVec Bseq (fun u => if u = v₀ then 1 else 0) j hj := by
      intro j; induction j with
      | zero => intro _; rfl
      | succ j ihj =>
        intro hj; funext z
        have hjlt : j < sp.len := Nat.lt_of_succ_le hj
        simp only [μ, spineDist, hjlt, ↓reduceDIte, PermBlock.evolVec, vecMulMat]
        rw [show spineDist bit hbit T P sp v₀ j = _ from ihj (Nat.le_of_lt hj)]
        refine sum_congr rfl fun u _ => congrArg _ ?_
        simp only [genBlockMat, PermBlock.genMat, Bseq]
        refine expect_congr rfl fun s _ => ?_
        have hev := permBlockOfSlice_evalPerm bit
          (towerStepAt T (sp.exp ⟨j, hjlt⟩) (sp.exp_lt ⟨j, hjlt⟩)).prev P hP (sp.pref j)
          (projBlocks bit (towerStepAt T (sp.exp ⟨j, hjlt⟩) (sp.exp_lt ⟨j, hjlt⟩)).prev s) u
        change (if Regular.detRun P.stepAt (sp.pref j) _ u = z then (1 : ℝ) else 0) =
          if (permBlockOfSlice bit (towerStepAt T (sp.exp ⟨j, hjlt⟩) (sp.exp_lt ⟨j, hjlt⟩)).prev
            P hP (sp.pref j)).evalPerm
            (projBlocks bit (towerStepAt T (sp.exp ⟨j, hjlt⟩) (sp.exp_lt ⟨j, hjlt⟩)).prev s) u = z
          then 1 else 0
        rw [hev]
    have htel_E : E 0 - E sp.len = ∑ j : Fin sp.len, (E j.val - E (j.val + 1)) := by
      rw [Fin.sum_univ_eq_sum_range (f := fun k => E k - E (k + 1))]
      exact (Finset.sum_range_sub' E sp.len).symm
    have hnorm_e0 : ∑ u : Fin W, ((if u = v₀ then (1 : ℝ) else 0) - 1 / W) ^ 2 ≤ 1 := by
      have hpt (u : Fin W) : ((if u = v₀ then (1 : ℝ) else 0) - 1 / W) ^ 2 =
          (if u = v₀ then 1 else 0) - 2 / W * (if u = v₀ then 1 else 0) + (1 / W) ^ 2 := by
        split_ifs <;> ring
      simp only [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ,
        ↓reduceIte, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hWpos : (0 : ℝ) < W := by positivity
      have hcalc : (1 : ℝ) - 2 / W * 1 + W * (1 / W) ^ 2 = 1 - 1 / W := by field_simp; ring
      linarith [hcalc, show (0 : ℝ) < 1 / W by positivity]
    have hsub42 := PermBlock.sum_sqrt_normSq_drop_le_sub_const hW Bseq
      (spineReplacement_perm_heta hW hlam0 hlam_le ih hbit T hT P hP sp)
      (fun u => if u = v₀ then 1 else 0) (1 / W)
    have hsub42' :
        ∑ j : Fin sp.len,
          Real.sqrt ((∑ u : Fin W, μ j.val u ^ 2) - (∑ u : Fin W, μ (j.val + 1) u ^ 2)) ≤
        permK W (W - 1) := by
      have hcongr :
          ∑ j : Fin sp.len,
            Real.sqrt ((∑ u : Fin W, μ j.val u ^ 2) - (∑ u : Fin W, μ (j.val + 1) u ^ 2)) =
          ∑ j : Fin sp.len,
            Real.sqrt ((∑ u : Fin W, PermBlock.evolVec Bseq (fun u => if u = v₀ then 1 else 0)
                j.val (Nat.le_of_lt j.isLt) u ^ 2) -
              (∑ u : Fin W, PermBlock.evolVec Bseq (fun u => if u = v₀ then 1 else 0)
                (j.val + 1) j.isLt u ^ 2)) :=
        sum_congr rfl fun j _ => by
          rw [hμ_eq_evol j.val (Nat.le_of_lt j.isLt), hμ_eq_evol (j.val + 1) j.isLt]
      rw [hcongr]
      exact hsub42.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnorm_e0)
        (permK_nonneg hW (W - 1))).trans_eq (by rw [Real.sqrt_one, mul_one]))
    rw [htel_E]
    calc |∑ j : Fin sp.len, (E j.val - E (j.val + 1))|
        ≤ ∑ j : Fin sp.len, |E j.val - E (j.val + 1)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin sp.len, lam * (Real.sqrt W / 2) *
            Real.sqrt ((∑ u : Fin W, μ j.val u ^ 2) - (∑ u : Fin W, μ (j.val + 1) u ^ 2)) :=
          sum_le_sum fun j _ =>
            spineReplacement_perm_step_bound hW hlam0 hbit T hT P hP hm1 hm2 sp v₀ S₀ h hdep hbdd j
      _ = lam * (Real.sqrt W / 2) *
            ∑ j : Fin sp.len,
              Real.sqrt ((∑ u : Fin W, μ j.val u ^ 2) - (∑ u : Fin W, μ (j.val + 1) u ^ 2)) :=
          (mul_sum ..).symm
      _ ≤ lam * (Real.sqrt W / 2) * permK W (W - 1) :=
          mul_le_mul_of_nonneg_left hsub42' (by positivity)
      _ = permConst W * lam := by unfold permConst; ring

/-- **Self-Contained All-Width Permutation ROBP INW Bound**:
for every width `W ≥ 2`, every `r : ℕ`, every `0 ≤ lam ≤ permLambdaMax W`, every balanced
projection `bit : X → Bool`, every `r`-level binary INW tower `T : Tower X r V` with
`T.AllSpectralLe lam`, every ordered permutation ROBP `P : ReadOnceProgram n (Fin W) Bool` of
length `n ≤ 2 ^ r`, every subinterval `[a, a + n) ⊆ [0, 2 ^ r)`, and every initial distribution
`μ₀ ∈ Δ(Fin W)`,
`|Pr_{G_r}[P = 1] - Pr_U[P = 1]| ≤ |A| (W - |A|) C_perm(W) lam`. -/
theorem inw_fools_permutation_robp {W r : ℕ} (hW : 2 ≤ W) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam_le : lam ≤ permLambdaMax W)
    {X V : Type} [Fintype X] [Fintype V] [Nonempty V]
    {bit : X → Bool} (hbit : IsBalancedBit bit)
    (T : Tower X r V) (hT : T.AllSpectralLe lam)
    {n : ℕ} (P : ReadOnceProgram n (Fin W) Bool) (hP : P.IsPermutation)
    (a : ℕ) (ha : a + n ≤ 2 ^ r)
    (μ₀ : Fin W → ℝ) (hμ0 : ∀ u, 0 ≤ μ₀ u) (hμ1 : ∑ u, μ₀ u = 1) :
    let A := univ.filter fun v : Fin W => P.accept v = true
    |(𝔼 v : V, ∑ u : Fin W, μ₀ u *
          (if P.accept (Regular.detRun P.stepAt 0 (sliceBits (projBlocks bit T v) a n) u)
            then (1 : ℝ) else 0)) -
      (𝔼 x : BitString n, ∑ u : Fin W, μ₀ u *
          (if P.accept (Regular.detRun P.stepAt 0 x u) then (1 : ℝ) else 0))| ≤
      (#A : ℝ) * ((W : ℝ) - #A) * permConst W * lam :=
  abs_expect_eval_sub_le_of_spineReplacement
    (ClassPred := ReadOnceProgram.IsPermutation)
    (fun h => h.isRegular) (fun a h => padProgram_isPermutation h a)
    hlam0 (permConst_pos hW).le (spineReplacement_perm hW hlam0 hlam_le r)
    hbit T hT P hP a ha μ₀ hμ0 hμ1

/-- **All-Width Permutation ROBP INW Bound (`INW.Tower Bool` density form)**: for
`T : INW.Tower Bool r V` and a permutation ROBP `P : ReadOnceProgram (2 ^ r) (Fin W) Bool`,
`|dens {v | P.eval (T.blocks v)} - dens {x | P.eval x}| ≤ |A| (W - |A|) C_perm(W) lam`. -/
theorem inw_fools_permutation_robp_bool {W r : ℕ} (hW : 2 ≤ W) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam_le : lam ≤ permLambdaMax W)
    {V : Type} [Fintype V] [Nonempty V]
    (T : Tower Bool r V) (hT : T.AllSpectralLe lam)
    (P : ReadOnceProgram (2 ^ r) (Fin W) Bool) (hP : P.IsPermutation) :
    let A := univ.filter fun v : Fin W => P.accept v = true
    |(dens {v : V | P.eval (T.blocks v) = true} : ℝ) -
        dens {x : BitString (2 ^ r) | P.eval x = true}| ≤
      (#A : ℝ) * ((W : ℝ) - #A) * permConst W * lam := by
  have h := inw_fools_permutation_robp hW hlam0 hlam_le isBalancedBit_id T hT P hP 0 (by simp)
    (fun u => if u = P.start then 1 else 0) (fun _ => by split_ifs <;> norm_num) (by simp)
  have hslice (y : BitString (2 ^ r)) : sliceBits y 0 (2 ^ r) = y := by
    funext i; simp only [sliceBits, zero_add, i.isLt, ↓reduceDIte]
  have hsum (f : Fin W → ℝ) :
      ∑ u : Fin W, (if u = P.start then (1 : ℝ) else 0) * f u = f P.start := by
    rw [Finset.sum_eq_single P.start]
    · simp
    · intro u _ hu; simp [hu]
    · intro hp; exact absurd (mem_univ _) hp
  dsimp only at h ⊢
  simp_rw [hsum, hslice, projBlocks_id, Regular.detRun_stepAt_eq_finalState] at h
  rw [← Fintype.expect_boole, ← Fintype.expect_boole]
  exact h

end Cslib.Crypto.PRG.RegularWidth4INW
