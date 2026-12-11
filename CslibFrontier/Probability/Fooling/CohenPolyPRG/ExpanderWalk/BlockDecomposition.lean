/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Expander.Walk
public import CslibFrontier.Probability.Fooling
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Expander-Walk Bias and Balanced Block Decomposition

This module sets up the vertex-label random walk distribution `expanderWalkDist` on `BitString n`
and proves the spectral block decomposition of its Fourier biases:

1. **Exact character bias:** for any subset `S ⊆ Fin n`, `bias (expanderWalkDist G val n) S`
   equals the expectation of the iterated walk-operator chain along `sort S`.
2. **Centered contraction (`abs_centeredBlockBias_le`):** replacing every walk-operator power
   `G.walk ^ g` with its centered part `centeredWalkPow G g f v = (G.walk ^ g) f v - 𝔼 u, f u`
   yields a centered block bias bounded in magnitude by
   `G.spectralExpansion ^ (l.getLast _ - l.head _)`.
3. **Balanced block decomposition (`bias_expanderWalkDist_eq_sum_validDecomps`):** when `val` is
   balanced (`𝔼 v, signVal (val v) = 0`), splitting every gap via `G.walk ^ g = J + E ^ g`
   annihilates every singleton block, expanding `bias (expanderWalkDist G val n) S` as a sum over
   all partitions of `sort S` into contiguous blocks of length at least `2` (`validDecomps`).

## Main definitions

* `Cslib.Probability.CohenPolyPRG.expanderWalkBits`,
  `Cslib.Probability.CohenPolyPRG.expanderWalkDist`: length-`(n - 1)` vertex-label random walk on
  a rotation map `G` as a distribution on `BitString n`.
* `Cslib.Probability.CohenPolyPRG.centeredBlockBias`,
  `Cslib.Probability.CohenPolyPRG.validDecomps`: centered block bias and contiguous block
  partitions of size at least `2`.

## Main results

* `Cslib.Probability.CohenPolyPRG.abs_centeredBlockBias_le`: `λ`-power contraction bound for a
  single centered block.
* `Cslib.Probability.CohenPolyPRG.centeredBlockBias_map_add`: shift invariance of
  `centeredBlockBias`.
* `Cslib.Probability.CohenPolyPRG.validDecomps_nodup`,
  `Cslib.Probability.CohenPolyPRG.mem_validDecomps_iff`: duplicate-freeness and membership
  characterization of `validDecomps`.
* `Cslib.Probability.CohenPolyPRG.bias_expanderWalkDist_eq_sum_validDecomps`: balanced-label
  Fourier bias expansion into products of centered block biases over `validDecomps`.

## Implementation notes

Intermediate walk-chain machinery (`walkChain`, `walkProdFrom`, `centeredWalkPow`, `centeredChain`,
`properSplits`, `splitsGeTwo`) stays `private` inside this module; downstream sub-modules consume
only the shift-invariant `centeredBlockBias` bound and the balanced `validDecomps` expansion.
Prefix splits of length at least `2` are specified via the `Prop`-valued structure `IsSplitGeTwo`
so termination and uniqueness arguments access named fields instead of nested projections.

## References

* [G. Cohen, *Fooling Low-Degree Polynomials: PRGs with Optimal Dependence on Input Length and
  Expander Walks*, ECCC TR26-243][Cohen2026PolyPRG]
* [G. Cohen, N. Peri, A. Ta-Shma, *Expander Random Walks: A Fourier-Analytic Approach*,
  STOC 2021][CohenPeriTaShma2021]
-/

public section

namespace Cslib.Probability.CohenPolyPRG

open Finset Cslib.BitString Cslib.RotationMap
open scoped BigOperators

/-! ### 1. Expander random walk distribution on `BitString n` -/

/-- The `n`-bit string of vertex labels visited by a length-`(n - 1)` walk on `G`. -/
@[expose] def expanderWalkBits {V D : Type*} (G : RotationMap V D) (val : V → Bool) (n : ℕ)
    (w : V × (Fin (n - 1) → D)) : BitString n :=
  fun i => val (G.walkAt w i)

/-- The distribution on `BitString n` obtained by taking a uniformly random length-`(n - 1)` walk
on `G` from a uniformly random starting vertex and reading vertex labels via `val`. -/
@[expose] noncomputable def expanderWalkDist {V D : Type*} [Fintype V] [Nonempty V]
    [Fintype D] [Nonempty D] (G : RotationMap V D) (val : V → Bool) (n : ℕ) : PMF (BitString n) :=
  (PMF.uniformOfFintype (V × (Fin (n - 1) → D))).map (expanderWalkBits G val n)

/-! ### 2. Shifted sorted-set helpers -/

private theorem sort_image_add (S : Finset ℕ) (a : ℕ) :
    (S.image (· + a)).sort (· ≤ ·) = (S.sort (· ≤ ·)).map (· + a) := by
  let f : ℕ ↪ ℕ := ⟨(· + a), add_left_injective a⟩
  simpa [f, Finset.map_eq_image] using
    (Finset.map_sort f S (· ≤ ·) (· ≤ ·) (fun _ _ _ _ => by simp [f])).symm

private theorem image_sub_min'_image_add {S : Finset ℕ} (hne : S.Nonempty) :
    (S.image (· - S.min' hne)).image (· + S.min' hne) = S := by
  ext x
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    simpa only [Nat.sub_add_cancel (min'_le S y hy)] using hy
  · intro hx
    exact ⟨x - S.min' hne, ⟨x, hx, rfl⟩, Nat.sub_add_cancel (min'_le S x hx)⟩

/-! ### 3. Walk-operator formula for Fourier biases of an expander walk -/

section WalkChain

variable {V D : Type*} [Fintype D]

/-- Iterated walk-operator chain evaluated along a sorted list of visit times. -/
private noncomputable def walkChain (G : RotationMap V D) (σ : V → ℝ) :
    List ℕ → (V → ℝ)
  | [] => fun _ => 1
  | [_] => σ
  | i :: j :: rest => fun v => σ v * (G.walk ^ (j - i)) (walkChain G σ (j :: rest)) v

private theorem walkChain_map_add (G : RotationMap V D) (σ : V → ℝ) (a : ℕ) :
    ∀ l : List ℕ, walkChain G σ (l.map (· + a)) = walkChain G σ l
  | [] => rfl
  | [_] => rfl
  | i :: j :: rest => by
    simp only [List.map_cons, walkChain, Nat.add_sub_add_right]
    have ih := walkChain_map_add G σ a (j :: rest)
    simp only [List.map_cons] at ih
    rw [ih]

private noncomputable def walkProdFrom (G : RotationMap V D) (σ : V → ℝ) (t : ℕ)
    (S : Finset ℕ) (v : V) : ℝ :=
  𝔼 k : Fin t → D, ∏ i ∈ S, σ (G.walkAt (v, k) i)

private theorem walkProdFrom_succ (G : RotationMap V D) (σ : V → ℝ) (t : ℕ)
    (S : Finset ℕ) (v : V) :
    walkProdFrom G σ (t + 1) S v =
      (if 0 ∈ S then σ v else 1) *
        G.walk (walkProdFrom G σ t ((S.erase 0).image (· - 1))) v := by
  have hinj : Set.InjOn (· - 1) (S.erase 0 : Set ℕ) := fun x hx y hy hxy =>
    Nat.pred_inj (Nat.pos_of_ne_zero (mem_erase.1 hx).1)
      (Nat.pos_of_ne_zero (mem_erase.1 hy).1) hxy
  -- Factor the time-`0` label out of the product and shift positive times by `1`.
  have hprod (a : D) (k : Fin t → D) :
      (∏ i ∈ S, σ (G.walkAt (v, Fin.cons a k) i)) =
        (if 0 ∈ S then σ v else 1) *
          ∏ j ∈ (S.erase 0).image (· - 1), σ (G.walkAt (G.neighbor v a, k) j) := by
    rw [prod_image fun x hx y hy h => hinj hx hy h]
    have hshift (x : ℕ) (hx : x ∈ S.erase 0) :
        G.walkAt (v, Fin.cons a k) x = G.walkAt (G.neighbor v a, k) (x - 1) := by
      have hx0 : x ≠ 0 := (mem_erase.1 hx).1
      obtain ⟨j, rfl⟩ : ∃ j, x = j + 1 := ⟨x - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      exact G.walkAt_cons_succ v a k j
    have herase : (∏ x ∈ S.erase 0, σ (G.walkAt (v, Fin.cons a k) x)) =
        ∏ x ∈ S.erase 0, σ (G.walkAt (G.neighbor v a, k) (x - 1)) :=
      prod_congr rfl fun x hx => by rw [hshift x hx]
    by_cases h0 : 0 ∈ S
    · rw [ite_eq_left h0, ← mul_prod_erase S _ h0, G.walkAt_zero, herase]
    · rw [ite_eq_right h0, one_mul]
      rw [erase_eq_of_notMem h0] at herase ⊢
      exact herase
  dsimp only [walkProdFrom]
  rw [Fin.expect_univ_cons]
  simp_rw [hprod, ← mul_expect]
  rw [G.walk_apply]
  rfl

private theorem walkProdFrom_image_add (G : RotationMap V D) (σ : V → ℝ) :
    ∀ (d t : ℕ) (S : Finset ℕ),
      walkProdFrom G σ (t + d) (S.image (· + d)) = (G.walk ^ d) (walkProdFrom G σ t S)
  | 0, t, S => by
    funext v
    simp
  | d + 1, t, S => by
    funext v
    have h0 : 0 ∉ S.image (· + (d + 1)) := by simp
    have hshift : ((S.image (· + (d + 1))).erase 0).image (· - 1) = S.image (· + d) := by
      ext y
      simp only [erase_eq_of_notMem h0, mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, by omega⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x + (d + 1), ⟨x, hx, rfl⟩, by omega⟩
    rw [← add_assoc, walkProdFrom_succ, ite_eq_right h0, one_mul,
      hshift, walkProdFrom_image_add G σ d t S, pow_succ', mul_apply_eq_comp]

end WalkChain

section WalkBias

variable {V D : Type*} [Fintype D] [Nonempty D]

private theorem walkProdFrom_empty (G : RotationMap V D) (σ : V → ℝ) (t : ℕ) (v : V) :
    walkProdFrom G σ t ∅ v = 1 := by
  simp [walkProdFrom]

private theorem walkProdFrom_singleton_zero (G : RotationMap V D) (σ : V → ℝ) (t : ℕ) (v : V) :
    walkProdFrom G σ t {0} v = σ v := by
  simp [walkProdFrom]

private theorem walkProdFrom_eq_walkChain_of_zero_mem (G : RotationMap V D) (σ : V → ℝ) :
    ∀ (k : ℕ) (t : ℕ) (S : Finset ℕ), #S = k → 0 ∈ S → (∀ i ∈ S, i ≤ t) →
      walkProdFrom G σ t S = walkChain G σ (S.sort (· ≤ ·)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro t S hcard h0 hle
    by_cases hrest : (S.erase 0).Nonempty
    · -- Peel off the smallest positive visit time `g` and recurse on the shifted suffix `S₂`.
      set g : ℕ := (S.erase 0).min' hrest
      have hg_mem : g ∈ S.erase 0 := min'_mem _ hrest
      have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (mem_erase.1 hg_mem).1
      have hg_le_t : g ≤ t := hle g (mem_of_mem_erase hg_mem)
      let S₂ : Finset ℕ := (S.erase 0).image (· - g)
      have hS₂_zero : 0 ∈ S₂ := mem_image.2 ⟨g, hg_mem, Nat.sub_self g⟩
      have hS₂_le : ∀ j ∈ S₂, j ≤ t - g := fun j hj => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hj
        exact Nat.sub_le_sub_right (hle x (mem_of_mem_erase hx)) g
      have hS_erase_eq : S.erase 0 = S₂.image (· + g) := (image_sub_min'_image_add hrest).symm
      have hS₂_card : #S₂ < k := lt_of_le_of_lt card_image_le <| by
        rw [card_erase_of_mem h0, hcard]
        exact Nat.sub_lt (hcard ▸ card_pos.2 ⟨0, h0⟩) Nat.one_pos
      have hrec := ih #S₂ hS₂_card (t - g) S₂ rfl hS₂_zero hS₂_le
      have hshift_erase : ((S.erase 0).image (· - 1)) = S₂.image (· + (g - 1)) := by
        rw [hS_erase_eq]
        ext y
        simp only [mem_image]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨x, hx, by omega⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x + g, ⟨x, hx, rfl⟩, by omega⟩
      -- Align the sorted list of `S` with the head `0` followed by `g`-shifted `S₂`.
      have hsort_S : S.sort (· ≤ ·) = 0 :: (S₂.sort (· ≤ ·)).map (· + g) := by
        rw [← insert_erase h0, Finset.sort_insert (· ≤ ·) (fun _ _ => Nat.zero_le _)
          (notMem_erase 0 S), hS_erase_eq, sort_image_add]
      have hsort_S₂ : S₂.sort (· ≤ ·) = 0 :: (S₂.erase 0).sort (· ≤ ·) := by
        conv_lhs => rw [← insert_erase hS₂_zero]
        exact Finset.sort_insert (· ≤ ·) (fun _ _ => Nat.zero_le _) (notMem_erase 0 S₂)
      set rest' : List ℕ := (S₂.erase 0).sort (· ≤ ·)
      funext v
      have ht_split : t = (t - g) + (g - 1) + 1 := by omega
      conv_lhs => rw [ht_split]
      rw [walkProdFrom_succ, ite_eq_left h0, hshift_erase, walkProdFrom_image_add, hrec,
        ← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel hg_pos]
      rw [hsort_S, hsort_S₂, List.map_cons, zero_add, walkChain, Nat.sub_zero]
      have hmap : walkChain G σ (g :: rest'.map (· + g)) = walkChain G σ (0 :: rest') := by
        simpa only [List.map_cons, zero_add] using walkChain_map_add G σ g (0 :: rest')
      rw [hmap]
    · rw [not_nonempty_iff_eq_empty] at hrest
      have hS0 : S = {0} := by rw [← insert_erase h0, hrest, insert_empty_eq]
      subst hS0
      funext v
      simp [walkProdFrom_singleton_zero, walkChain]

private theorem bias_expanderWalkDist_eq_expect_walkChain [Fintype V] [Nonempty V]
    (G : RotationMap V D) (val : V → Bool) (n : ℕ) (S : Finset (Fin n)) :
    bias (expanderWalkDist G val n) S =
      𝔼 v : V, walkChain G (fun u => signVal (val u))
        ((S.map ⟨Fin.val, Fin.val_injective⟩).sort (· ≤ ·)) v := by
  let σ : V → ℝ := fun u => signVal (val u)
  let S' : Finset ℕ := S.map ⟨Fin.val, Fin.val_injective⟩
  -- Express the bias as the expectation over start vertices of `walkProdFrom`.
  have hbias : bias (expanderWalkDist G val n) S = 𝔼 v : V, walkProdFrom G σ (n - 1) S' v := by
    rw [expanderWalkDist, bias_uniformOfFintype_map, Fintype.expect_prod_type]
    refine expect_congr rfl fun v _ => ?_
    dsimp only [walkProdFrom]
    refine expect_congr rfl fun k _ => ?_
    rw [chi_eq_prod_signVal, prod_map]
    rfl
  rw [hbias]
  change 𝔼 v : V, walkProdFrom G σ (n - 1) S' v = 𝔼 v : V, walkChain G σ (S'.sort (· ≤ ·)) v
  by_cases hne : S'.Nonempty
  · -- Shift `S'` down by its minimum visit time `i₀` and absorb the leading `i₀` steps by
    -- stationarity of the uniform distribution on `V`.
    set i₀ : ℕ := S'.min' hne
    have hi₀_mem : i₀ ∈ S' := min'_mem S' hne
    have hle_n : ∀ i ∈ S', i ≤ n - 1 := fun i hi => by
      obtain ⟨j, _, rfl⟩ := mem_map.1 hi
      exact Nat.le_sub_one_of_lt j.isLt
    let S₀ : Finset ℕ := S'.image (· - i₀)
    have hS₀_zero : 0 ∈ S₀ := mem_image.2 ⟨i₀, hi₀_mem, Nat.sub_self i₀⟩
    have hS₀_le : ∀ j ∈ S₀, j ≤ (n - 1) - i₀ := fun j hj => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hj
      exact Nat.sub_le_sub_right (hle_n x hx) i₀
    have hS'_eq : S' = S₀.image (· + i₀) := (image_sub_min'_image_add hne).symm
    have hi₀_le : i₀ ≤ n - 1 := hle_n i₀ hi₀_mem
    have ht_eq : n - 1 = (n - 1 - i₀) + i₀ := by omega
    rw [hS'_eq]
    conv_lhs => rw [ht_eq]
    rw [walkProdFrom_image_add,
      walkProdFrom_eq_walkChain_of_zero_mem G σ #S₀ (n - 1 - i₀) S₀ rfl hS₀_zero hS₀_le,
      G.expect_walk_pow, sort_image_add, walkChain_map_add]
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp [walkProdFrom_empty, walkChain]

end WalkBias

/-! ### 4. Centered walk operator and `L²` contraction -/

section CenteredWalk

variable {V D : Type*} [Fintype V] [Fintype D]

private noncomputable def centeredWalkPow (G : RotationMap V D) (g : ℕ) (f : V → ℝ) : V → ℝ :=
  fun v => (G.walk ^ g) f v - 𝔼 u, f u

private theorem centeredWalkPow_add (G : RotationMap V D) (g : ℕ) (f₁ f₂ : V → ℝ) :
    centeredWalkPow G g (fun v => f₁ v + f₂ v) =
      fun v => centeredWalkPow G g f₁ v + centeredWalkPow G g f₂ v := by
  funext v
  change (G.walk ^ g) (f₁ + f₂) v - 𝔼 u, (f₁ u + f₂ u) = _
  rw [map_add, Pi.add_apply, expect_add_distrib]
  dsimp only [centeredWalkPow]
  ring

private theorem centeredWalkPow_smul (G : RotationMap V D) (g : ℕ) (c : ℝ) (f : V → ℝ) :
    centeredWalkPow G g (fun v => c * f v) = fun v => c * centeredWalkPow G g f v := by
  funext v
  change (G.walk ^ g) (c • f) v - 𝔼 u, c * f u = _
  rw [map_smul, Pi.smul_apply, smul_eq_mul, ← mul_expect]
  dsimp only [centeredWalkPow]
  ring

/-- Centered walk chain along a list of visit times (using the centered walk operator at every
gap). -/
private noncomputable def centeredChain (G : RotationMap V D) (σ : V → ℝ) :
    List ℕ → (V → ℝ)
  | [] => fun _ => 1
  | [_] => σ
  | i :: j :: rest => fun v => σ v * centeredWalkPow G (j - i) (centeredChain G σ (j :: rest)) v

private theorem centeredChain_map_add (G : RotationMap V D) (σ : V → ℝ) (a : ℕ) :
    ∀ l : List ℕ, centeredChain G σ (l.map (· + a)) = centeredChain G σ l
  | [] => rfl
  | [_] => rfl
  | i :: j :: rest => by
    simp only [List.map_cons, centeredChain, Nat.add_sub_add_right]
    have ih := centeredChain_map_add G σ a (j :: rest)
    simp only [List.map_cons] at ih
    rw [ih]

/-- Centered block bias `𝔼 v, centeredChain G σ l v`. -/
noncomputable def centeredBlockBias (G : RotationMap V D) (σ : V → ℝ)
    (l : List ℕ) : ℝ :=
  𝔼 v : V, centeredChain G σ l v

/-- Shifting every visit time in a block by a constant `a` leaves `centeredBlockBias` unchanged. -/
theorem centeredBlockBias_map_add (G : RotationMap V D) (σ : V → ℝ) (a : ℕ) (l : List ℕ) :
    centeredBlockBias G σ (l.map (· + a)) = centeredBlockBias G σ l := by
  simp only [centeredBlockBias, centeredChain_map_add]

end CenteredWalk

section CenteredContraction

variable {V D : Type*} [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]

private theorem expect_centeredWalkPow_sq_le (G : RotationMap V D) (g : ℕ) (f : V → ℝ) :
    𝔼 v : V, centeredWalkPow G g f v ^ 2 ≤ G.spectralExpansion ^ (2 * g) * 𝔼 v : V, f v ^ 2 := by
  refine (G.expect_walk_pow_sub_expect_sq_le g f).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg G.spectralExpansion_nonneg _)
  have hvar : 𝔼 v : V, (f v - 𝔼 u, f u) ^ 2 = 𝔼 v : V, f v ^ 2 - (𝔼 v : V, f v) ^ 2 := by
    have hpt (v : V) : (f v - 𝔼 u, f u) ^ 2 = f v ^ 2 - 2 * (𝔼 u, f u) * f v + (𝔼 u, f u) ^ 2 := by
      ring
    simp_rw [hpt, expect_add_distrib, expect_sub_distrib, ← mul_expect,
      expect_const (univ_nonempty : (univ : Finset V).Nonempty)]
    ring
  rw [hvar]
  linarith [sq_nonneg (𝔼 v : V, f v)]

private theorem expect_centeredChain_sq_le (G : RotationMap V D) {σ : V → ℝ}
    (hσ1 : ∀ v, σ v ^ 2 = 1) :
    ∀ (l : List ℕ), l.Pairwise (· < ·) → ∀ (hne : l ≠ []),
      𝔼 v : V, centeredChain G σ l v ^ 2 ≤
        G.spectralExpansion ^ (2 * (l.getLast hne - l.head hne))
  | [], _, hne => absurd rfl hne
  | [_], _, _ => by
    simp [centeredChain, hσ1]
  | i :: j :: rest, hl, _ => by
    have hlt : i < j := (List.pairwise_cons.1 hl).1 j (List.mem_cons_self ..)
    have htail : (j :: rest).Pairwise (· < ·) := (List.pairwise_cons.1 hl).2
    have hle_last : j ≤ (j :: rest).getLast (List.cons_ne_nil j rest) := by
      cases rest with
      | nil => simp
      | cons k rs =>
        have hmem : (j :: k :: rs).getLast (List.cons_ne_nil j (k :: rs)) ∈ k :: rs := by
          rw [List.getLast_cons (List.cons_ne_nil k rs)]
          exact List.getLast_mem (List.cons_ne_nil k rs)
        exact ((List.pairwise_cons.1 htail).1 _ hmem).le
    have hih := expect_centeredChain_sq_le G hσ1 (j :: rest) htail (List.cons_ne_nil j rest)
    have hpt (v : V) : centeredChain G σ (i :: j :: rest) v ^ 2 =
        centeredWalkPow G (j - i) (centeredChain G σ (j :: rest)) v ^ 2 := by
      simp only [centeredChain, mul_pow, hσ1, one_mul]
    simp_rw [hpt]
    refine (expect_centeredWalkPow_sq_le G (j - i) _).trans ?_
    refine (mul_le_mul_of_nonneg_left hih (pow_nonneg G.spectralExpansion_nonneg _)).trans_eq ?_
    rw [← pow_add]
    congr 1
    simp only [List.getLast_cons (List.cons_ne_nil j rest), List.head_cons]
    omega

/-- Spectral contraction bound on a single centered block bias. -/
theorem abs_centeredBlockBias_le (G : RotationMap V D) {σ : V → ℝ}
    (hσ1 : ∀ v, σ v ^ 2 = 1) {l : List ℕ} (hl : l.Pairwise (· < ·)) (hne : l ≠ []) :
    |centeredBlockBias G σ l| ≤ G.spectralExpansion ^ (l.getLast hne - l.head hne) := by
  have hsq : |centeredBlockBias G σ l| ^ 2 ≤
      (G.spectralExpansion ^ (l.getLast hne - l.head hne)) ^ 2 := by
    rw [sq_abs]
    refine (Finset.sq_expect_le_expect_sq univ (centeredChain G σ l)).trans ?_
    rw [← pow_mul, mul_comm _ 2]
    exact expect_centeredChain_sq_le G hσ1 l hl hne
  exact (abs_le_of_sq_le_sq' hsq (pow_nonneg G.spectralExpansion_nonneg _)).2

end CenteredContraction

/-! ### 5. Balanced block decomposition -/

/-- All nonempty prefix/suffix splits `(p, s)` of `l` with `p ≠ []` and `s ≠ []`. -/
private def properSplits {α : Type*} : List α → List (List α × List α)
  | [] => []
  | [_] => []
  | a :: b :: rest =>
    ([a], b :: rest) :: (properSplits (b :: rest)).map fun ps => (a :: ps.1, ps.2)

/-- Specification of a prefix/suffix split `(p, s)` of `l` whose prefix has length at least `2`. -/
private structure IsSplitGeTwo {α : Type*} (l p s : List α) : Prop where
  /-- The prefix has at least two elements. -/
  two_le_length : 2 ≤ p.length
  /-- Concatenating prefix and suffix recovers `l`. -/
  append_eq : p ++ s = l
  /-- The suffix is strictly shorter than `l`. -/
  length_snd_lt : s.length < l.length

/-- All splits `(p, s)` of `l` where `p` has length at least `2` (`s` may be empty). -/
private def splitsGeTwo {α : Type*} : List α → List (List α × List α)
  | [] => []
  | [_] => []
  | a :: b :: rest =>
    ([a, b], rest) :: (splitsGeTwo (b :: rest)).map fun ps => (a :: ps.1, ps.2)

private theorem splitsGeTwo_spec {α : Type*} :
    ∀ l : List α, ∀ ps ∈ splitsGeTwo l, IsSplitGeTwo l ps.1 ps.2
  | [] => fun _ h => by
    simp [splitsGeTwo] at h
  | [_] => fun _ h => by
    simp [splitsGeTwo] at h
  | a :: b :: rest => fun ps hps => by
    simp only [splitsGeTwo, List.mem_cons, List.mem_map] at hps
    rcases hps with rfl | ⟨qs, hqs, rfl⟩
    · exact ⟨le_rfl, rfl, by simp⟩
    · have hspec := splitsGeTwo_spec (b :: rest) qs hqs
      refine ⟨?_, ?_, ?_⟩
      · have hlen := hspec.two_le_length
        simp only [List.length_cons]
        omega
      · simp [hspec.append_eq]
      · have hlt := hspec.length_snd_lt
        simp only [List.length_cons] at hlt ⊢
        omega

private theorem properSplits_map_snoc_eq_splitsGeTwo {α : Type*} :
    ∀ (xs : List α) (a x : α),
      (properSplits (x :: xs)).map (fun ps => (a :: ps.1, ps.2)) ++ [(a :: x :: xs, [])] =
        splitsGeTwo (a :: x :: xs)
  | [], a, x => by simp [properSplits, splitsGeTwo]
  | y :: ys, a, x => by
    rw [properSplits, splitsGeTwo]
    simp only [List.map_cons, List.cons_append]
    congr 1
    rw [← properSplits_map_snoc_eq_splitsGeTwo ys x y, List.map_append]
    rfl

private theorem splitsGeTwo_nodup {α : Type*} : ∀ l : List α, (splitsGeTwo l).Nodup
  | [] => by simp [splitsGeTwo]
  | [_] => by simp [splitsGeTwo]
  | a :: b :: rest => by
    rw [splitsGeTwo, List.nodup_cons]
    refine ⟨?_, (splitsGeTwo_nodup (b :: rest)).map fun _ _ h =>
      Prod.ext (List.cons.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2⟩
    simp only [List.mem_map, not_exists, not_and]
    intro ps hps heq
    have hlen := (splitsGeTwo_spec (b :: rest) ps hps).two_le_length
    have h1 := congrArg (fun p => p.1.length) heq
    simp at h1
    omega

private theorem mem_splitsGeTwo_of_append {α : Type*} :
    ∀ (u p s : List α), 2 ≤ p.length → p ++ s = u → (p, s) ∈ splitsGeTwo u
  | [], p, _, hp, hcat => by cases p <;> simp at hp hcat
  | [_], p, s, hp, hcat => by
    have := congrArg List.length hcat
    simp at this
    omega
  | x :: y :: ys, p, s, hp, hcat => by
    cases p with
    | nil => simp at hp
    | cons p0 ps0 =>
      cases ps0 with
      | nil => simp at hp
      | cons p1 ps1 =>
        obtain ⟨rfl, hrest⟩ := List.cons.inj hcat
        cases ps1 with
        | nil =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj hrest
          exact List.mem_cons_self ..
        | cons p2 ps2 =>
          exact List.mem_cons_of_mem _ (List.mem_map.2
            ⟨(p1 :: p2 :: ps2, s), mem_splitsGeTwo_of_append _ _ _ (by simp) hrest, rfl⟩)

/-- All partitions of `l` into contiguous nonempty blocks each of length at least `2`. -/
def validDecomps : List ℕ → List (List (List ℕ))
  | [] => [[]]
  | [_] => []
  | a :: b :: rest =>
    (splitsGeTwo (a :: b :: rest)).attach.flatMap fun x =>
      (validDecomps x.val.2).map fun ds => x.val.1 :: ds
termination_by l => l.length
decreasing_by
  exact (splitsGeTwo_spec (a :: b :: rest) x.val x.property).length_snd_lt

/-- The list of valid length-`≥ 2` block decompositions of `l` has no duplicates. -/
theorem validDecomps_nodup (l : List ℕ) : (validDecomps l).Nodup := by
  induction hn : l.length using Nat.strongRecOn generalizing l with
  | ind m ih =>
    cases l with
    | nil =>
      rw [validDecomps]
      simp
    | cons a rest =>
      cases rest with
      | nil =>
        rw [validDecomps]
        simp
      | cons b rs =>
        rw [validDecomps, List.nodup_flatMap]
        refine ⟨?_, ?_⟩
        · rintro ⟨ps, hps⟩ _
          have hlt : ps.2.length < m :=
            hn ▸ (splitsGeTwo_spec (a :: b :: rs) ps hps).length_snd_lt
          exact (ih ps.2.length hlt ps.2 rfl).map fun _ _ h => (List.cons.inj h).2
        · refine (splitsGeTwo_nodup (a :: b :: rs)).attach.imp_of_mem ?_
          rintro ⟨p1, hp1⟩ ⟨p2, hp2⟩ _ _ hne
          dsimp only [Function.onFun]
          rw [List.disjoint_left]
          intro ds h1 h2
          obtain ⟨_, _, rfl⟩ := List.mem_map.1 h1
          obtain ⟨_, _, h12⟩ := List.mem_map.1 h2
          have hp1_eq : p1.1 = p2.1 := (List.cons.inj h12).1.symm
          have hcat1 := (splitsGeTwo_spec (a :: b :: rs) p1 hp1).append_eq
          have hcat2 := (splitsGeTwo_spec (a :: b :: rs) p2 hp2).append_eq
          rw [hp1_eq] at hcat1
          exact hne (Subtype.ext (Prod.ext hp1_eq
            (List.append_cancel_left (hcat1.trans hcat2.symm))))

/-- A list of blocks belongs to `validDecomps l` iff it flattens to `l` and every block has length
at least `2`. -/
theorem mem_validDecomps_iff (l : List ℕ) (ds : List (List ℕ)) :
    ds ∈ validDecomps l ↔ ds.flatten = l ∧ ∀ blk ∈ ds, 2 ≤ blk.length := by
  induction hn : l.length using Nat.strongRecOn generalizing l ds with
  | ind m ih =>
    cases l with
    | nil =>
      rw [validDecomps, List.mem_singleton]
      constructor
      · intro h
        subst h
        simp
      · rintro ⟨hfl, hlen⟩
        cases ds with
        | nil => rfl
        | cons b bs =>
          have := hlen b (List.mem_cons_self ..)
          have h0 : b.length ≤ (b :: bs).flatten.length := by simp
          rw [hfl, List.length_nil] at h0
          omega
    | cons a rest =>
      cases rest with
      | nil =>
        rw [validDecomps]
        simp only [List.not_mem_nil, false_iff]
        rintro ⟨hfl, hlen⟩
        cases ds with
        | nil => simp at hfl
        | cons b bs =>
          have := hlen b (List.mem_cons_self ..)
          have h0 : b.length ≤ (b :: bs).flatten.length := by simp
          rw [hfl, List.length_singleton] at h0
          omega
      | cons b rs =>
        rw [validDecomps, List.mem_flatMap]
        constructor
        · rintro ⟨⟨ps, hps⟩, _, hds⟩
          obtain ⟨ds', hds', rfl⟩ := List.mem_map.1 hds
          have hspec := splitsGeTwo_spec (a :: b :: rs) ps hps
          have hih := (ih ps.2.length (hn ▸ hspec.length_snd_lt) ps.2 ds' rfl).1 hds'
          refine ⟨by simp [hih.1, hspec.append_eq], fun blk hblk => ?_⟩
          rcases List.mem_cons.1 hblk with rfl | hblk'
          · exact hspec.two_le_length
          · exact hih.2 blk hblk'
        · rintro ⟨hfl, hlen⟩
          cases ds with
          | nil => simp at hfl
          | cons blk tl =>
            have hmem_sp := mem_splitsGeTwo_of_append (a :: b :: rs) blk tl.flatten
              (hlen blk (List.mem_cons_self ..)) (by simpa using hfl)
            have hlt : tl.flatten.length < m :=
              hn ▸ (splitsGeTwo_spec (a :: b :: rs) (blk, tl.flatten) hmem_sp).length_snd_lt
            exact ⟨⟨(blk, tl.flatten), hmem_sp⟩, List.mem_attach _ _,
              List.mem_map.2 ⟨tl, (ih _ hlt _ tl rfl).2
                ⟨rfl, fun c hc => hlen c (List.mem_cons_of_mem blk hc)⟩, rfl⟩⟩

section BalancedDecomp

variable {V D : Type*} [Fintype V] [Fintype D]

private theorem walkChain_eq_centeredChain_add_properSplits (G : RotationMap V D) (σ : V → ℝ) :
    ∀ l : List ℕ, ∀ v : V,
      walkChain G σ l v =
        centeredChain G σ l v +
          ((properSplits l).map fun ps =>
            (𝔼 u : V, walkChain G σ ps.2 u) * centeredChain G σ ps.1 v).sum
  | [], v => by simp [walkChain, centeredChain, properSplits]
  | [_], v => by simp [walkChain, centeredChain, properSplits]
  | i :: j :: rest, v => by
    -- Expand `G.walk ^ (j - i)` into its mean projection plus `centeredWalkPow`, then apply IH.
    have ih : walkChain G σ (j :: rest) = fun u =>
        centeredChain G σ (j :: rest) u +
          ((properSplits (j :: rest)).map fun ps =>
            (𝔼 w : V, walkChain G σ ps.2 w) * centeredChain G σ ps.1 u).sum :=
      funext (walkChain_eq_centeredChain_add_properSplits G σ (j :: rest))
    have hsplit : (G.walk ^ (j - i)) (walkChain G σ (j :: rest)) v =
        (𝔼 u : V, walkChain G σ (j :: rest) u) +
          centeredWalkPow G (j - i) (walkChain G σ (j :: rest)) v := by
      dsimp only [centeredWalkPow]
      ring
    -- Push `centeredWalkPow G (j - i)` linearly through the split sum.
    have hlin : ∀ (L : List (List ℕ × List ℕ)),
        centeredWalkPow G (j - i) (fun u =>
            (L.map fun ps => (𝔼 w : V, walkChain G σ ps.2 w) * centeredChain G σ ps.1 u).sum) v =
          (L.map fun ps =>
            (𝔼 w : V, walkChain G σ ps.2 w) *
              centeredWalkPow G (j - i) (centeredChain G σ ps.1) v).sum := by
      intro L
      induction L with
      | nil =>
        change (G.walk ^ (j - i)) (0 : V → ℝ) v - 𝔼 _ : V, (0 : ℝ) = 0
        simp
      | cons ps tl ihL =>
        simp only [List.map_cons, List.sum_cons]
        rw [centeredWalkPow_add, centeredWalkPow_smul]
        dsimp only
        rw [ihL]
    -- Re-attach the leading vertex `i` onto every prefix starting at `j`.
    have hhead : ∀ (L : List (List ℕ × List ℕ)),
        (∀ ps ∈ L, ps.1 ≠ [] ∧ ps.1.head? = some j) →
        (L.map fun ps =>
          (𝔼 w : V, walkChain G σ ps.2 w) *
            (σ v * centeredWalkPow G (j - i) (centeredChain G σ ps.1) v)).sum =
        ((L.map fun ps => (i :: ps.1, ps.2)).map fun ps =>
          (𝔼 w : V, walkChain G σ ps.2 w) * centeredChain G σ ps.1 v).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons ps tl ihL =>
        obtain ⟨hne, hhd⟩ := hL ps (List.mem_cons_self ..)
        cases hps1 : ps.1 with
        | nil => exact absurd hps1 hne
        | cons x xs =>
          rw [hps1, List.head?_cons, Option.some.injEq] at hhd
          subst hhd
          simp only [List.map_cons, List.sum_cons]
          rw [hps1, centeredChain, ihL fun q hq => hL q (List.mem_cons_of_mem ps hq)]
    have hps_head : ∀ ps ∈ properSplits (j :: rest), ps.1 ≠ [] ∧ ps.1.head? = some j := by
      cases rest with
      | nil =>
        intro ps hps
        simp [properSplits] at hps
      | cons y ys =>
        intro ps hps
        simp only [properSplits, List.mem_cons, List.mem_map] at hps
        rcases hps with rfl | ⟨_, _, rfl⟩ <;> simp
    dsimp only [walkChain]
    rw [hsplit]
    conv_lhs =>
      arg 2
      arg 2
      rw [ih]
    rw [centeredWalkPow_add]
    dsimp only
    rw [hlin, mul_add, mul_add]
    have hmul_sum :
        σ v * ((properSplits (j :: rest)).map fun ps =>
            (𝔼 w : V, walkChain G σ ps.2 w) *
              centeredWalkPow G (j - i) (centeredChain G σ ps.1) v).sum =
        ((properSplits (j :: rest)).map fun ps =>
            (𝔼 w : V, walkChain G σ ps.2 w) *
              (σ v * centeredWalkPow G (j - i) (centeredChain G σ ps.1) v)).sum := by
      rw [← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun ps _ => ?_
      ring
    rw [hmul_sum, hhead _ hps_head]
    simp only [properSplits, List.map_cons, List.sum_cons, centeredChain, List.map_map,
      Function.comp_def]
    ring

private theorem expect_walkChain_eq_sum_splitsGeTwo [Nonempty V]
    (G : RotationMap V D) {σ : V → ℝ} (hbal : 𝔼 v : V, σ v = 0) :
    ∀ l : List ℕ, 2 ≤ l.length →
      𝔼 v : V, walkChain G σ l v =
        ((splitsGeTwo l).map fun ps =>
          centeredBlockBias G σ ps.1 * 𝔼 u : V, walkChain G σ ps.2 u).sum := by
  intro l hl
  cases l with
  | nil => simp at hl
  | cons a rest =>
    cases rest with
    | nil => simp at hl
    | cons b rs =>
      have hpt := walkChain_eq_centeredChain_add_properSplits G σ (a :: b :: rs)
      have hexp_sum (L : List (List ℕ × List ℕ)) :
          (𝔼 v : V, (L.map fun ps =>
              (𝔼 u : V, walkChain G σ ps.2 u) * centeredChain G σ ps.1 v).sum) =
            (L.map fun ps =>
              (𝔼 u : V, walkChain G σ ps.2 u) * centeredBlockBias G σ ps.1).sum := by
        induction L with
        | nil => simp
        | cons ps tl ih =>
          simp only [List.map_cons, List.sum_cons, expect_add_distrib, ← mul_expect,
            centeredBlockBias, ih]
      -- Combine the full-block term with the length-`≥ 2` proper splits; balancedness drops `[a]`.
      have h1 := properSplits_map_snoc_eq_splitsGeTwo rs a b
      have hsum_eq :
          ((splitsGeTwo (a :: b :: rs)).map fun ps =>
              centeredBlockBias G σ ps.1 * 𝔼 u : V, walkChain G σ ps.2 u).sum =
          (((properSplits (b :: rs)).map fun ps => (a :: ps.1, ps.2)).map fun ps =>
              centeredBlockBias G σ ps.1 * 𝔼 u : V, walkChain G σ ps.2 u).sum +
            centeredBlockBias G σ (a :: b :: rs) := by
        rw [← h1, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        simp [walkChain]
      simp_rw [hpt]
      rw [expect_add_distrib, hexp_sum, hsum_eq]
      rw [properSplits, List.map_cons, List.sum_cons]
      have hsingleton : (𝔼 u : V, walkChain G σ (b :: rs) u) * centeredBlockBias G σ [a] = 0 := by
        simp [centeredBlockBias, centeredChain, hbal]
      rw [hsingleton, zero_add, List.map_map, List.map_map]
      simp only [Function.comp_def]
      have hcomm :
          ((properSplits (b :: rs)).map fun ps =>
              (𝔼 u : V, walkChain G σ ps.2 u) * centeredBlockBias G σ (a :: ps.1)).sum =
          ((properSplits (b :: rs)).map fun ps =>
              centeredBlockBias G σ (a :: ps.1) * 𝔼 u : V, walkChain G σ ps.2 u).sum := by
        congr 1
        refine List.map_congr_left fun ps _ => ?_
        ring
      change centeredBlockBias G σ (a :: b :: rs) + _ = _ + centeredBlockBias G σ (a :: b :: rs)
      rw [hcomm]
      ring

private theorem expect_walkChain_eq_sum_validDecomps [Nonempty V]
    (G : RotationMap V D) {σ : V → ℝ} (hbal : 𝔼 v : V, σ v = 0) :
    ∀ l : List ℕ,
      𝔼 v : V, walkChain G σ l v =
        ((validDecomps l).map fun ds => (ds.map (centeredBlockBias G σ)).prod).sum := by
  intro l
  induction hn : l.length using Nat.strongRecOn generalizing l with
  | ind m ih =>
    cases l with
    | nil =>
      rw [validDecomps]
      simp [walkChain]
    | cons a rest =>
      cases rest with
      | nil =>
        rw [validDecomps]
        simp [walkChain, hbal]
      | cons b rs =>
        rw [expect_walkChain_eq_sum_splitsGeTwo G hbal (a :: b :: rs) (by simp)]
        conv_rhs => rw [validDecomps]
        rw [List.map_flatMap, List.flatMap, List.sum_flatten, List.map_map]
        conv_lhs =>
          rw [← List.attach_map_subtype_val (splitsGeTwo (a :: b :: rs)), List.map_map]
        congr 1
        apply List.map_congr_left
        rintro ⟨ps, hps⟩ _
        dsimp only [Function.comp_def]
        have hlt : ps.2.length < m :=
          hn ▸ (splitsGeTwo_spec (a :: b :: rs) ps hps).length_snd_lt
        rw [ih ps.2.length hlt ps.2 rfl]
        simp only [List.map_map, Function.comp_def, List.map_cons, List.prod_cons]
        exact (List.sum_map_mul_left (validDecomps ps.2)
          (fun ds => (ds.map (centeredBlockBias G σ)).prod) (centeredBlockBias G σ ps.1)).symm

/-- Balanced-label Fourier bias expansion: when `val` is balanced (`𝔼 v, signVal (val v) = 0`),
`bias (expanderWalkDist G val n) S` equals the sum over all valid length-`≥ 2` contiguous block
decompositions of `sort S` of the product of their centered block biases. -/
theorem bias_expanderWalkDist_eq_sum_validDecomps [Nonempty V] [Nonempty D]
    (G : RotationMap V D) (val : V → Bool) (hbal : 𝔼 v : V, signVal (val v) = 0)
    (n : ℕ) (S : Finset (Fin n)) :
    bias (expanderWalkDist G val n) S =
      ((validDecomps ((S.map ⟨Fin.val, Fin.val_injective⟩).sort (· ≤ ·))).map fun ds =>
        (ds.map (centeredBlockBias G (fun u => signVal (val u)))).prod).sum := by
  rw [bias_expanderWalkDist_eq_expect_walkChain, expect_walkChain_eq_sum_validDecomps G hbal]

end BalancedDecomp

end Cslib.Probability.CohenPolyPRG
