/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Expander.ShearTranslation
public import CslibFrontier.Foundations.Combinatorics.Expander.Walk
public import CslibFrontier.Probability.Fooling
public import CslibFrontier.Probability.Fooling.CohenPolyPRG.FourierCancellation
import CslibFrontier.Foundations.Combinatorics.Expander.Mixing
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expander Random Walks Fool Low-Degree `𝔽₂`-Polynomials

This module proves the expander-walk fooling theorem for low-degree `𝔽₂`-polynomials (a
clean-room formalization after the public ECCC abstract of Gil Cohen [Cohen2026PolyPRG], ECCC
`TR26-243`). The abstract of [Cohen2026PolyPRG] states `O(d² λ)`; the bound proved here is
`256 * d * λ` (implying `256 * d^2 * λ` for `d ≥ 1`), completely independent of the walk length
`n`. Note that any 1-bit-per-step walk `expanderWalkDist G val n` with `|D| ≥ 2` consumes
`log₂ |V| + (n - 1) * log₂ |D| ≥ n` seed bits, so this is a pseudorandom-walk theorem against
degree-`≤ d` tests ([CohenPeriTaShma2021]) and never achieves seed length `< n`:

> For every `D`-regular multigraph `G : RotationMap V D` (`[Nonempty V] [Nonempty D]`) with
> spectral expansion `G.spectralExpansion ≤ λ` and every balanced vertex labeling `val : V → Bool`
> (`𝔼 v, signVal (val v) = 0`), the length-`(n - 1)` random walk `expanderWalkDist G val n` on
> `BitString n` fools every degree-`≤ d` `ZMod 2`-polynomial `p` within error `256 * d * λ`
> (`expanderWalk_fools_lowDegree_polySign`, `expanderWalk_fools_lowDegree_polySign_sq`,
> `expanderWalk_fools_lowDegree_bitVal`).

## Proof overview

1. **Exact character bias via walk operator (`bias_expanderWalkDist_eq_expect_walkChain`):**
   For any nonempty subset `S ⊆ Fin n`, `bias (expanderWalkDist G val n) S` equals
   `𝔼 v, walkChain G σ (sort S) v`, where `σ v = signVal (val v)`.
2. **Block decomposition via `G.walk ^ g = J + E ^ g` (`expect_walkChain_eq_sum_validDecomps`):**
   Decomposing every power `G.walk ^ g` into its constant mean projection `J` and centered operator
   `centeredWalkPow G g` (`L²` contraction `≤ λ ^ g`), balancedness `𝔼 v, σ v = 0` kills every
   split leaving a singleton block, expressing `bias (expanderWalkDist G val n) S` as a sum over
   partitions of `S` into strictly ordered blocks `S₁ < S₂ < ⋯ < S_r` of sizes `≥ 2`, where each
   block `S_t = a_t + Δ_t` contributes `|centeredBlockBias G σ Δ_t| ≤ λ ^ (blockSpan Δ_t)`.
3. **Coin-event disjoint-interval decoupling + involutive linear change of variables:**
   For i.i.d. uniform coins `b : BitString n`, the run-start events
   `E(a, L) ↔ a + L < n ∧ b a = true ∧ ∀ j ∈ [1, L], b (a + j) = false` occur simultaneously for
   any strictly separated intervals `[a₁, a₁ + L₁] < ⋯ < [a_r, a_r + L_r]` with exact probability
   `2 ^ (-∑ (L_t + 1))`, and for every fixed `b` force the maximal intervals `J_a` (`a ∈ A(b)`) to
   be pairwise disjoint. On each `J_a`, the `2 ^ (L + 1)`-rescaled block weights have `ℓ₁`-norm at
   most `∑_{L ≥ 1} 2 ^ (L + 1) · 2 ^ (L - 1) · λ ^ L ≤ 4 λ / (1 - 4 λ) ≤ 8 λ`. Averaging over
   choices of one block `Δ_a ⊆ J_a` per `a ∈ A(b)` and applying the involutive `ZMod 2`-linear
   bijection `Φ_Δ` (`x_a ↦ ⊕_{u ∈ Δ_a} x_{a + u}`) reduces the `r`-block sum to the signed
   level-`r` Fourier sum of `p ∘ Φ_Δ`, bounded by `(8 d) ^ r` via
   `abs_sum_level_fourierCoeff_polySign_le`. Summing `(64 d λ) ^ r` over `r ≥ 1` gives `≤ 128 d λ`.
4. **Non-vacuity instance (`shearTranslationWalk_fools_lowDegree`):**
   Instantiating `expanderWalk_fools_lowDegree_polySign` with powered lazy shear-translation graphs
   `(shearTranslation 2).lazy.pow t` on `4` vertices (`degree 16 ^ t`, `t ≥ 39812` for `d ≥ 1` and
   `ε < 2`, i.e. `≥ 159248` seed bits per output bit; dominated on `4` vertices by `K₄` with
   self-loops) witnesses that the general theorem's hypotheses are jointly satisfiable for every
   `d`, `n`, and `ε > 0`.

## Main definitions

* `Cslib.Probability.CohenPolyPRG.expanderWalkBits`,
  `Cslib.Probability.CohenPolyPRG.expanderWalkDist`: length-`(n - 1)` vertex-label random walk on
  a rotation map `G` as a distribution on `BitString n`.
* `Cslib.Probability.CohenPolyPRG.shearTranslationBalancedLabel`: balanced labeling on
  `ZMod 2 × ZMod 2`.

## Main results

* `Cslib.Probability.CohenPolyPRG.expanderWalk_fools_lowDegree_polySign`,
  `Cslib.Probability.CohenPolyPRG.expanderWalk_fools_lowDegree_polySign_sq`,
  `Cslib.Probability.CohenPolyPRG.expanderWalk_fools_lowDegree_bitVal`: balanced-label
  `λ`-spectral expander walks fool degree-`≤ d` `ZMod 2`-polynomials within `256 * d * λ` (and
  `256 * d^2 * λ`), independently of walk length `n`.
* `Cslib.Probability.CohenPolyPRG.shearTranslationWalk_fools_lowDegree`: 4-vertex non-vacuity
  instance on `(shearTranslation 2).lazy.pow t` witnessing joint satisfiability of the general
  theorem's hypotheses.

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

/-! ### 2. Non-dependent block helpers -/

/-- Maximum offset `Δ.sup id` of a finite set of offsets `Δ : Finset ℕ` (`0` when `Δ = ∅`). -/
private def blockSpan (Δ : Finset ℕ) : ℕ :=
  Δ.sup id

private theorem le_blockSpan {Δ : Finset ℕ} {u : ℕ} (hu : u ∈ Δ) : u ≤ blockSpan Δ :=
  Finset.le_sup (f := id) hu

private theorem blockSpan_mem {Δ : Finset ℕ} (hne : Δ.Nonempty) : blockSpan Δ ∈ Δ := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup Δ hne id
  rw [blockSpan, hmax]
  exact hm

/-- Non-dependent shift of an offset set `Δ : Finset ℕ` by `a : Fin n` inside `Fin n`. -/
private def shiftBlock {n : ℕ} (a : Fin n) (Δ : Finset ℕ) : Finset (Fin n) :=
  univ.filter fun i : Fin n => a.val ≤ i.val ∧ i.val - a.val ∈ Δ

private theorem mem_shiftBlock {n : ℕ} (a : Fin n) (Δ : Finset ℕ) (i : Fin n) :
    i ∈ shiftBlock a Δ ↔ a.val ≤ i.val ∧ i.val - a.val ∈ Δ := by
  simp [shiftBlock]

private theorem list_eq_of_perm_of_sorted_nat {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂)
    (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·)) : l₁ = l₂ :=
  hp.eq_of_pairwise (fun _ _ _ _ h12 h21 => le_antisymm h12 h21) h₁ h₂

private theorem sort_image_add (S : Finset ℕ) (a : ℕ) :
    (S.image (· + a)).sort (· ≤ ·) = (S.sort (· ≤ ·)).map (· + a) := by
  refine list_eq_of_perm_of_sorted_nat ?_ (Finset.pairwise_sort _ _) ?_
  · have hnodup : ((S.sort (· ≤ ·)).map (· + a)).Nodup :=
      (S.sort_nodup (· ≤ ·)).map fun _ _ h => by omega
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnodup).2 fun x => ?_
    simp only [Finset.mem_sort, mem_image, List.mem_map]
  · exact (S.pairwise_sort (· ≤ ·)).map (· + a) fun _ _ h => by omega

private theorem sort_insert_zero {S : Finset ℕ} (h0 : 0 ∉ S) :
    (insert 0 S).sort (· ≤ ·) = 0 :: S.sort (· ≤ ·) := by
  refine list_eq_of_perm_of_sorted_nat ?_ (Finset.pairwise_sort _ _) ?_
  · have hnodup : (0 :: S.sort (· ≤ ·)).Nodup :=
      List.nodup_cons.2 ⟨by simpa only [Finset.mem_sort] using h0, Finset.sort_nodup _ _⟩
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnodup).2 fun x => ?_
    simp only [Finset.mem_sort, mem_insert, List.mem_cons]
  · exact List.pairwise_cons.2 ⟨fun y _ => Nat.zero_le y, Finset.pairwise_sort _ _⟩

private theorem expect_prod_type {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    (𝔼 p : α × β, f p) = 𝔼 a : α, 𝔼 b : β, f (a, b) := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, ← sum_div, div_div]
  rw [mul_comm (Fintype.card α : ℝ)]

/-! ### 3. Walk-operator formula for Fourier biases of an expander walk -/

/-- Iterated walk-operator chain evaluated along a sorted list of visit times. -/
private noncomputable def walkChain {V D : Type*} [Fintype D] (G : RotationMap V D) (σ : V → ℝ) :
    List ℕ → (V → ℝ)
  | [] => fun _ => 1
  | [_] => σ
  | i :: j :: rest => fun v => σ v * (G.walk ^ (j - i)) (walkChain G σ (j :: rest)) v

private theorem walkChain_map_add {V D : Type*} [Fintype D] (G : RotationMap V D) (σ : V → ℝ)
    (a : ℕ) : ∀ l : List ℕ, walkChain G σ (l.map (· + a)) = walkChain G σ l
  | [] => rfl
  | [_] => rfl
  | i :: j :: rest => by
    simp only [List.map_cons, walkChain, Nat.add_sub_add_right]
    have ih := walkChain_map_add G σ a (j :: rest)
    simp only [List.map_cons] at ih
    rw [ih]

private noncomputable def walkProdFrom {V D : Type*} [Fintype D] (G : RotationMap V D)
    (σ : V → ℝ) (t : ℕ) (S : Finset ℕ) (v : V) : ℝ :=
  𝔼 k : Fin t → D, ∏ i ∈ S, σ (G.walkAt (v, k) i)

private theorem walkProdFrom_empty {V D : Type*} [Fintype D] [Nonempty D]
    (G : RotationMap V D) (σ : V → ℝ) (t : ℕ) (v : V) :
    walkProdFrom G σ t ∅ v = 1 := by
  simp [walkProdFrom]

private theorem walkProdFrom_singleton_zero {V D : Type*} [Fintype D] [Nonempty D]
    (G : RotationMap V D) (σ : V → ℝ) (t : ℕ) (v : V) :
    walkProdFrom G σ t {0} v = σ v := by
  simp [walkProdFrom]

private theorem walkProdFrom_succ {V D : Type*} [Fintype D]
    (G : RotationMap V D) (σ : V → ℝ) (t : ℕ) (S : Finset ℕ) (v : V) :
    walkProdFrom G σ (t + 1) S v =
      (if 0 ∈ S then σ v else 1) *
        G.walk (walkProdFrom G σ t ((S.erase 0).image (· - 1))) v := by
  let e : (D × (Fin t → D)) ≃ (Fin (t + 1) → D) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun k => (k 0, Fin.tail k)
      left_inv := fun ⟨a, k⟩ => by simp
      right_inv := fun k => Fin.cons_self_tail k }
  have hprod (a : D) (k : Fin t → D) :
      (∏ i ∈ S, σ (G.walkAt (v, Fin.cons a k) i)) =
        (if 0 ∈ S then σ v else 1) *
          ∏ j ∈ (S.erase 0).image (· - 1), σ (G.walkAt (G.neighbor v a, k) j) := by
    have hinj : Set.InjOn (· - 1) (S.erase 0 : Set ℕ) := by
      intro x hx y hy hxy
      have hx0 : x ≠ 0 := (mem_erase.1 hx).1
      have hy0 : y ≠ 0 := (mem_erase.1 hy).1
      have hxy' : x - 1 = y - 1 := hxy
      omega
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
  rw [← Fintype.expect_equiv e (fun p : D × (Fin t → D) =>
        ∏ i ∈ S, σ (G.walkAt (v, Fin.cons p.1 p.2) i))
      (fun k : Fin (t + 1) → D => ∏ i ∈ S, σ (G.walkAt (v, k) i)) (fun _ => rfl)]
  simp_rw [hprod]
  rw [← mul_expect, expect_prod_type, G.walk_apply]
  rfl

private theorem walkProdFrom_image_add {V D : Type*} [Fintype D]
    (G : RotationMap V D) (σ : V → ℝ) :
    ∀ (d t : ℕ) (S : Finset ℕ),
      walkProdFrom G σ (t + d) (S.image (· + d)) = (G.walk ^ d) (walkProdFrom G σ t S)
  | 0, t, S => by
    funext v
    simp
  | d + 1, t, S => by
    funext v
    have h0 : 0 ∉ S.image (· + (d + 1)) := by
      simp only [mem_image, not_exists, not_and]
      intro x _; omega
    have hshift : ((S.image (· + (d + 1))).erase 0).image (· - 1) = S.image (· + d) := by
      ext y
      simp only [erase_eq_of_notMem h0, mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, by omega⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x + (d + 1), ⟨x, hx, rfl⟩, by omega⟩
    rw [show t + (d + 1) = (t + d) + 1 by omega, walkProdFrom_succ, ite_eq_right h0, one_mul,
      hshift, walkProdFrom_image_add G σ d t S, pow_succ', mul_apply_eq_comp]

private theorem walkProdFrom_eq_walkChain_of_zero_mem {V D : Type*} [Fintype D] [Nonempty D]
    (G : RotationMap V D) (σ : V → ℝ) :
    ∀ (k : ℕ) (t : ℕ) (S : Finset ℕ), #S = k → 0 ∈ S → (∀ i ∈ S, i ≤ t) →
      walkProdFrom G σ t S = walkChain G σ (S.sort (· ≤ ·)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro t S hcard h0 hle
    by_cases hrest : (S.erase 0).Nonempty
    · set g : ℕ := (S.erase 0).min' hrest
      have hg_mem : g ∈ S.erase 0 := min'_mem _ hrest
      have hg_pos : 1 ≤ g := by
        have : g ≠ 0 := (mem_erase.1 hg_mem).1
        omega
      have hg_le_t : g ≤ t := hle g (mem_of_mem_erase hg_mem)
      let S₂ : Finset ℕ := (S.erase 0).image (· - g)
      have hS₂_zero : 0 ∈ S₂ := mem_image.2 ⟨g, hg_mem, Nat.sub_self g⟩
      have hS₂_le : ∀ j ∈ S₂, j ≤ t - g := by
        intro j hj
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hj
        have hxt := hle x (mem_of_mem_erase hx)
        omega
      have hS_erase_eq : S.erase 0 = S₂.image (· + g) := by
        ext x
        simp only [S₂, mem_image]
        constructor
        · intro hx
          have hgx : g ≤ x := min'_le _ x hx
          exact ⟨x - g, ⟨x, hx, rfl⟩, Nat.sub_add_cancel hgx⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          have hgy : g ≤ y := min'_le _ y hy
          simpa only [Nat.sub_add_cancel hgy] using hy
      have hS₂_card : #S₂ < k := by
        have h1 : #S₂ ≤ #(S.erase 0) := card_image_le
        have h2 : #(S.erase 0) = k - 1 := by rw [card_erase_of_mem h0, hcard]
        have hk1 : 1 ≤ k := hcard ▸ card_pos.2 ⟨0, h0⟩
        omega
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
      have hsort_S : S.sort (· ≤ ·) = 0 :: (S₂.sort (· ≤ ·)).map (· + g) := by
        rw [← insert_erase h0, sort_insert_zero (notMem_erase 0 S), hS_erase_eq, sort_image_add]
      have hsort_S₂ : ∃ rest', S₂.sort (· ≤ ·) = 0 :: rest' := by
        refine ⟨(S₂.erase 0).sort (· ≤ ·), ?_⟩
        conv_lhs => rw [← insert_erase hS₂_zero]
        exact sort_insert_zero (notMem_erase 0 S₂)
      obtain ⟨rest', hrest'⟩ := hsort_S₂
      funext v
      have ht_split : t = (t - g) + (g - 1) + 1 := by omega
      conv_lhs => rw [ht_split]
      rw [walkProdFrom_succ, ite_eq_left h0, hshift_erase, walkProdFrom_image_add, hrec,
        ← mul_apply_eq_comp, ← pow_succ', show (g - 1) + 1 = g by omega]
      rw [hsort_S, hrest', List.map_cons, zero_add, walkChain, Nat.sub_zero]
      have hmap : walkChain G σ (g :: rest'.map (· + g)) = walkChain G σ (0 :: rest') := by
        have := walkChain_map_add G σ g (0 :: rest')
        simpa only [List.map_cons, zero_add] using this
      rw [hmap]
    · rw [not_nonempty_iff_eq_empty] at hrest
      have hS0 : S = {0} := by rw [← insert_erase h0, hrest, insert_empty_eq]
      subst hS0
      funext v
      simp [walkProdFrom_singleton_zero, walkChain]

private theorem bias_expanderWalkDist_eq_expect_walkChain {V D : Type*} [Fintype V] [Nonempty V]
    [Fintype D] [Nonempty D] (G : RotationMap V D) (val : V → Bool) (n : ℕ) (S : Finset (Fin n)) :
    bias (expanderWalkDist G val n) S =
      𝔼 v : V, walkChain G (fun u => signVal (val u))
        ((S.map ⟨Fin.val, Fin.val_injective⟩).sort (· ≤ ·)) v := by
  let σ : V → ℝ := fun u => signVal (val u)
  let S' : Finset ℕ := S.map ⟨Fin.val, Fin.val_injective⟩
  have hbias : bias (expanderWalkDist G val n) S = 𝔼 v : V, walkProdFrom G σ (n - 1) S' v := by
    rw [expanderWalkDist, bias_uniformOfFintype_map, expect_prod_type]
    refine expect_congr rfl fun v _ => ?_
    dsimp only [walkProdFrom]
    refine expect_congr rfl fun k _ => ?_
    rw [chi_eq_prod_signVal, prod_map]
    rfl
  rw [hbias]
  change 𝔼 v : V, walkProdFrom G σ (n - 1) S' v = 𝔼 v : V, walkChain G σ (S'.sort (· ≤ ·)) v
  by_cases hne : S'.Nonempty
  · set i₀ : ℕ := S'.min' hne
    have hi₀_mem : i₀ ∈ S' := min'_mem S' hne
    have hle_n : ∀ i ∈ S', i ≤ n - 1 := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := mem_map.1 hi
      change j.val ≤ n - 1
      have := j.isLt; omega
    let S₀ : Finset ℕ := S'.image (· - i₀)
    have hS₀_zero : 0 ∈ S₀ := mem_image.2 ⟨i₀, hi₀_mem, Nat.sub_self i₀⟩
    have hS₀_le : ∀ j ∈ S₀, j ≤ (n - 1) - i₀ := by
      intro j hj
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hj
      have := hle_n x hx; omega
    have hS'_eq : S' = S₀.image (· + i₀) := by
      ext x
      simp only [S₀, mem_image]
      constructor
      · intro hx
        have hle := min'_le S' x hx
        exact ⟨x - i₀, ⟨x, hx, rfl⟩, Nat.sub_add_cancel hle⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        have hle := min'_le S' y hy
        rwa [Nat.sub_add_cancel hle]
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

/-! ### 4. Centered walk operator and block decomposition -/

private noncomputable def centeredWalkPow {V D : Type*} [Fintype V] [Fintype D]
    (G : RotationMap V D) (g : ℕ) (f : V → ℝ) : V → ℝ :=
  fun v => (G.walk ^ g) f v - 𝔼 u, f u

private theorem centeredWalkPow_add {V D : Type*} [Fintype V] [Fintype D]
    (G : RotationMap V D) (g : ℕ) (f₁ f₂ : V → ℝ) :
    centeredWalkPow G g (fun v => f₁ v + f₂ v) =
      fun v => centeredWalkPow G g f₁ v + centeredWalkPow G g f₂ v := by
  funext v
  change (G.walk ^ g) (f₁ + f₂) v - 𝔼 u, (f₁ u + f₂ u) = _
  rw [map_add, Pi.add_apply, expect_add_distrib]
  dsimp only [centeredWalkPow]
  ring

private theorem centeredWalkPow_smul {V D : Type*} [Fintype V] [Fintype D]
    (G : RotationMap V D) (g : ℕ) (c : ℝ) (f : V → ℝ) :
    centeredWalkPow G g (fun v => c * f v) = fun v => c * centeredWalkPow G g f v := by
  funext v
  change (G.walk ^ g) (c • f) v - 𝔼 u, c * f u = _
  rw [map_smul, Pi.smul_apply, smul_eq_mul, ← mul_expect]
  dsimp only [centeredWalkPow]
  ring

private theorem expect_centeredWalkPow_sq_le {V D : Type*} [Fintype V] [Nonempty V]
    [Fintype D] [Nonempty D] (G : RotationMap V D) (g : ℕ) (f : V → ℝ) :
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

/-- Centered walk chain along a list of visit times (using `centeredWalkPow` at every gap). -/
private noncomputable def centeredChain {V D : Type*} [Fintype V] [Fintype D]
    (G : RotationMap V D) (σ : V → ℝ) : List ℕ → (V → ℝ)
  | [] => fun _ => 1
  | [_] => σ
  | i :: j :: rest => fun v => σ v * centeredWalkPow G (j - i) (centeredChain G σ (j :: rest)) v

private theorem centeredChain_map_add {V D : Type*} [Fintype V] [Fintype D]
    (G : RotationMap V D) (σ : V → ℝ) (a : ℕ) :
    ∀ l : List ℕ, centeredChain G σ (l.map (· + a)) = centeredChain G σ l
  | [] => rfl
  | [_] => rfl
  | i :: j :: rest => by
    simp only [List.map_cons, centeredChain, Nat.add_sub_add_right]
    have ih := centeredChain_map_add G σ a (j :: rest)
    simp only [List.map_cons] at ih
    rw [ih]

private theorem expect_centeredChain_sq_le {V D : Type*} [Fintype V] [Nonempty V]
    [Fintype D] [Nonempty D] (G : RotationMap V D) {σ : V → ℝ}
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

/-- Centered block bias `𝔼 v, centeredChain G σ l v`. -/
private noncomputable def centeredBlockBias {V D : Type*} [Fintype V] [Fintype D]
    (G : RotationMap V D) (σ : V → ℝ) (l : List ℕ) : ℝ :=
  𝔼 v : V, centeredChain G σ l v

private theorem abs_centeredBlockBias_le {V D : Type*} [Fintype V] [Nonempty V]
    [Fintype D] [Nonempty D] (G : RotationMap V D) {σ : V → ℝ}
    (hσ1 : ∀ v, σ v ^ 2 = 1) {l : List ℕ} (hl : l.Pairwise (· < ·)) (hne : l ≠ []) :
    |centeredBlockBias G σ l| ≤ G.spectralExpansion ^ (l.getLast hne - l.head hne) := by
  have hsq : |centeredBlockBias G σ l| ^ 2 ≤
      (G.spectralExpansion ^ (l.getLast hne - l.head hne)) ^ 2 := by
    rw [sq_abs]
    have hcs := expect_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ => (1 : ℝ))
      (centeredChain G σ l)
    simp only [one_mul, one_pow, expect_const (univ_nonempty : (univ : Finset V).Nonempty)] at hcs
    refine hcs.trans ?_
    rw [← pow_mul, mul_comm _ 2]
    exact expect_centeredChain_sq_le G hσ1 l hl hne
  exact (abs_le_of_sq_le_sq' hsq (pow_nonneg G.spectralExpansion_nonneg _)).2

/-- All nonempty prefix/suffix splits `(p, s)` of `l` with `p ≠ []` and `s ≠ []`. -/
private def properSplits {α : Type*} : List α → List (List α × List α)
  | [] => []
  | [_] => []
  | a :: b :: rest =>
    ([a], b :: rest) :: (properSplits (b :: rest)).map fun ps => (a :: ps.1, ps.2)

private theorem walkChain_eq_centeredChain_add_properSplits {V D : Type*} [Fintype V] [Fintype D]
    (G : RotationMap V D) (σ : V → ℝ) :
    ∀ l : List ℕ, ∀ v : V,
      walkChain G σ l v =
        centeredChain G σ l v +
          ((properSplits l).map fun ps =>
            (𝔼 u : V, walkChain G σ ps.2 u) * centeredChain G σ ps.1 v).sum
  | [], v => by simp [walkChain, centeredChain, properSplits]
  | [_], v => by simp [walkChain, centeredChain, properSplits]
  | i :: j :: rest, v => by
    have ih : walkChain G σ (j :: rest) = fun u =>
        centeredChain G σ (j :: rest) u +
          ((properSplits (j :: rest)).map fun ps =>
            (𝔼 w : V, walkChain G σ ps.2 w) * centeredChain G σ ps.1 u).sum :=
      funext (walkChain_eq_centeredChain_add_properSplits G σ (j :: rest))
    have hsplit : (G.walk ^ (j - i)) (walkChain G σ (j :: rest)) v =
        (𝔼 u : V, walkChain G σ (j :: rest) u) +
          centeredWalkPow G (j - i) (walkChain G σ (j :: rest)) v := by
      dsimp only [centeredWalkPow]; ring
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
    have hps_head : ∀ (m : List ℕ) (x : ℕ), ∀ ps ∈ properSplits (x :: m),
        ps.1 ≠ [] ∧ ps.1.head? = some x := by
      intro m
      induction m with
      | nil => intro x ps hps; simp [properSplits] at hps
      | cons y ys _ =>
        intro x ps hps
        simp only [properSplits, List.mem_cons, List.mem_map] at hps
        rcases hps with rfl | ⟨qs, hqs, rfl⟩ <;> simp
    dsimp only [walkChain]
    rw [hsplit]
    conv_lhs => arg 2; arg 2; rw [ih]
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
      induction properSplits (j :: rest) with
      | nil => simp
      | cons ps tl ihs => simp only [List.map_cons, List.sum_cons, mul_add, ihs]; ring
    rw [hmul_sum, hhead _ (hps_head rest j)]
    simp only [properSplits, List.map_cons, List.sum_cons, centeredChain, List.map_map,
      Function.comp_def]
    ring

/-- All splits `(p, s)` of `l` where `p` has length at least `2` (`s` may be empty). -/
private def splitsGeTwo {α : Type*} : List α → List (List α × List α)
  | [] => []
  | [_] => []
  | a :: b :: rest =>
    ([a, b], rest) :: (splitsGeTwo (b :: rest)).map fun ps => (a :: ps.1, ps.2)

private theorem splitsGeTwo_spec {α : Type*} :
    ∀ l : List α, ∀ ps ∈ splitsGeTwo l,
      2 ≤ ps.1.length ∧ ps.1 ++ ps.2 = l ∧ ps.2.length < l.length
  | [] => by intro _ h; simp [splitsGeTwo] at h
  | [_] => by intro _ h; simp [splitsGeTwo] at h
  | a :: b :: rest => by
    intro ps hps
    simp only [splitsGeTwo, List.mem_cons, List.mem_map] at hps
    rcases hps with rfl | ⟨qs, hqs, rfl⟩
    · simp
    · obtain ⟨h1, h2, h3⟩ := splitsGeTwo_spec (b :: rest) qs hqs
      refine ⟨by simp; omega, by simp [h2], by simp at h3 ⊢; omega⟩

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
    have hlen := (splitsGeTwo_spec (b :: rest) ps hps).1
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
private def validDecomps : List ℕ → List (List (List ℕ))
  | [] => [[]]
  | [_] => []
  | a :: b :: rest =>
    (splitsGeTwo (a :: b :: rest)).attach.flatMap fun x =>
      (validDecomps x.val.2).map fun ds => x.val.1 :: ds
termination_by l => l.length
decreasing_by
  exact (splitsGeTwo_spec (a :: b :: rest) x.val x.property).2.2

private theorem validDecomps_nodup (l : List ℕ) : (validDecomps l).Nodup := by
  induction hn : l.length using Nat.strongRecOn generalizing l with
  | ind m ih =>
    cases l with
    | nil => rw [validDecomps]; simp
    | cons a rest =>
      cases rest with
      | nil => rw [validDecomps]; simp
      | cons b rs =>
        rw [validDecomps, List.nodup_flatMap]
        refine ⟨?_, ?_⟩
        · rintro ⟨ps, hps⟩ _
          have hlt : ps.2.length < m := hn ▸ (splitsGeTwo_spec (a :: b :: rs) ps hps).2.2
          exact (ih ps.2.length hlt ps.2 rfl).map fun _ _ h => (List.cons.inj h).2
        · refine (splitsGeTwo_nodup (a :: b :: rs)).attach.imp_of_mem ?_
          rintro ⟨p1, hp1⟩ ⟨p2, hp2⟩ _ _ hne
          dsimp only [Function.onFun]
          rw [List.disjoint_left]
          intro ds h1 h2
          obtain ⟨_, _, rfl⟩ := List.mem_map.1 h1
          obtain ⟨_, _, h12⟩ := List.mem_map.1 h2
          have hp1_eq : p1.1 = p2.1 := (List.cons.inj h12).1.symm
          have hcat1 := (splitsGeTwo_spec (a :: b :: rs) p1 hp1).2.1
          have hcat2 := (splitsGeTwo_spec (a :: b :: rs) p2 hp2).2.1
          rw [hp1_eq] at hcat1
          exact hne (Subtype.ext (Prod.ext hp1_eq
            (List.append_cancel_left (hcat1.trans hcat2.symm))))

private theorem mem_validDecomps_iff (l : List ℕ) (ds : List (List ℕ)) :
    ds ∈ validDecomps l ↔ ds.flatten = l ∧ ∀ blk ∈ ds, 2 ≤ blk.length := by
  induction hn : l.length using Nat.strongRecOn generalizing l ds with
  | ind m ih =>
    cases l with
    | nil =>
      rw [validDecomps, List.mem_singleton]
      refine ⟨fun h => by subst h; simp, fun ⟨hfl, hlen⟩ => ?_⟩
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
          obtain ⟨h1, h2, h3⟩ := splitsGeTwo_spec (a :: b :: rs) ps hps
          have hih := (ih ps.2.length (hn ▸ h3) ps.2 ds' rfl).1 hds'
          refine ⟨by simp [hih.1, h2], fun blk hblk => ?_⟩
          rcases List.mem_cons.1 hblk with rfl | hblk'
          · exact h1
          · exact hih.2 blk hblk'
        · rintro ⟨hfl, hlen⟩
          cases ds with
          | nil => simp at hfl
          | cons blk tl =>
            have hmem_sp := mem_splitsGeTwo_of_append (a :: b :: rs) blk tl.flatten
              (hlen blk (List.mem_cons_self ..)) (by simpa using hfl)
            have hlt : tl.flatten.length < m :=
              hn ▸ (splitsGeTwo_spec (a :: b :: rs) (blk, tl.flatten) hmem_sp).2.2
            exact ⟨⟨(blk, tl.flatten), hmem_sp⟩, List.mem_attach _ _,
              List.mem_map.2 ⟨tl, (ih _ hlt _ tl rfl).2
                ⟨rfl, fun c hc => hlen c (List.mem_cons_of_mem blk hc)⟩, rfl⟩⟩

private theorem expect_walkChain_eq_sum_splitsGeTwo {V D : Type*} [Fintype V] [Nonempty V]
    [Fintype D] (G : RotationMap V D) {σ : V → ℝ} (hbal : 𝔼 v : V, σ v = 0) :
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
      simp only [properSplits, List.map_cons, List.sum_cons, centeredBlockBias, centeredChain,
        hbal, mul_zero, zero_add, List.map_map, Function.comp_def]
      have hcomm :
          ((properSplits (b :: rs)).map fun ps =>
              (𝔼 u : V, walkChain G σ ps.2 u) * 𝔼 v : V, centeredChain G σ (a :: ps.1) v).sum =
          ((properSplits (b :: rs)).map fun ps =>
              (𝔼 v : V, centeredChain G σ (a :: ps.1) v) * 𝔼 u : V, walkChain G σ ps.2 u).sum := by
        congr 1; apply List.map_congr_left; intro ps _; ring
      rw [hcomm]
      ring

private theorem list_sum_flatMap {α : Type*} (L : List α) (f : α → List ℝ) :
    (L.flatMap f).sum = (L.map fun x => (f x).sum).sum := by
  induction L with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem expect_walkChain_eq_sum_validDecomps {V D : Type*} [Fintype V] [Nonempty V]
    [Fintype D] (G : RotationMap V D) {σ : V → ℝ} (hbal : 𝔼 v : V, σ v = 0) :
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
        rw [List.map_flatMap, list_sum_flatMap]
        conv_lhs =>
          rw [← List.attach_map_subtype_val (splitsGeTwo (a :: b :: rs)), List.map_map]
        congr 1
        apply List.map_congr_left
        rintro ⟨ps, hps⟩ _
        dsimp only [Function.comp_def]
        have hlt : ps.2.length < m := by
          rw [← hn]
          exact (splitsGeTwo_spec (a :: b :: rs) ps hps).2.2
        rw [ih ps.2.length hlt ps.2 rfl]
        simp only [List.map_map, Function.comp_def, List.map_cons, List.prod_cons]
        have hmul_list : ∀ (c : ℝ) (L : List (List (List ℕ))),
            c * (L.map fun ds => (ds.map (centeredBlockBias G σ)).prod).sum =
              (L.map fun ds => c * (ds.map (centeredBlockBias G σ)).prod).sum := by
          intro c L
          induction L with
          | nil => simp
          | cons d tl ihd => simp [mul_add, ihd]
        exact hmul_list (centeredBlockBias G σ ps.1) (validDecomps ps.2)

/-! ### 5. Coin-event disjoint-interval decoupling -/

/-- Non-dependent run-start coin event `E(b, a, L)`: `a + L < n`, `b a = true`, and
`b (a + j) = false` for every `1 ≤ j ≤ L`. -/
private def coinEvent {n : ℕ} (b : BitString n) (a L : ℕ) : Prop :=
  a + L < n ∧ (∀ h : a < n, b ⟨a, h⟩ = true) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ L → ∀ h : a + j < n, b ⟨a + j, h⟩ = false)

private instance {n : ℕ} (b : BitString n) (a L : ℕ) : Decidable (coinEvent b a L) := by
  have heq : coinEvent b a L ↔
      a + L < n ∧ (∀ i : Fin n, i.val = a → b i = true) ∧
        (∀ i : Fin n, a < i.val → i.val ≤ a + L → b i = false) := by
    constructor
    · rintro ⟨hlt, ht, hf⟩
      refine ⟨hlt, fun i hi => by subst hi; exact ht i.isLt, fun i h1 h2 => ?_⟩
      have hidx : (⟨a + (i.val - a), by omega⟩ : Fin n) = i :=
        Fin.ext (by dsimp only; omega)
      rw [← hidx]
      exact hf (i.val - a) (by omega) (by omega) (by omega)
    · rintro ⟨hlt, ht, hf⟩
      exact ⟨hlt, fun h => ht ⟨a, h⟩ rfl,
        fun j h1 h2 h => hf ⟨a + j, h⟩ (by dsimp only; omega) (by dsimp only; omega)⟩
  exact decidable_of_iff' _ heq

/-- Two coin events with `a₁ < a₂` force strictly separated intervals `a₁ + L₁ < a₂`, since
`b (a₁ + j) = false` on `[a₁ + 1, a₁ + L₁]` whereas `b a₂ = true`. -/
private theorem coinEvent_add_lt_of_lt {n : ℕ} {b : BitString n} {a₁ L₁ a₂ L₂ : ℕ}
    (h1 : coinEvent b a₁ L₁) (h2 : coinEvent b a₂ L₂) (hlt : a₁ < a₂) :
    a₁ + L₁ < a₂ := by
  have h1n := h1.1
  have h2n := h2.1
  by_contra hge
  have hf := h1.2.2 (a₂ - a₁) (by omega) (by omega) (by omega)
  have hidx : (⟨a₁ + (a₂ - a₁), by omega⟩ : Fin n) = ⟨a₂, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hidx, h2.2.1 (by omega)] at hf
  exact Bool.noConfusion hf

/-- For any finite list of strictly separated intervals `[a_t, a_t + L_t] ⊆ Fin n`, the coin
events `coinEvent b a_t L_t` hold simultaneously with exact probability `2 ^ (-∑ (L_t + 1))`. -/
private theorem expect_prod_coinEvent {n : ℕ} :
    ∀ (I : List (ℕ × ℕ)),
      (∀ p ∈ I, p.1 + p.2 < n) →
      (I.Pairwise fun p q => p.1 + p.2 < q.1) →
      (𝔼 b : BitString n, (I.map fun p => if coinEvent b p.1 p.2 then (1 : ℝ) else 0).prod) =
        (1 / 2 : ℝ) ^ (I.map fun p => p.2 + 1).sum := by
  intro I hbound hsep
  let K : Finset (Fin n) := univ.filter fun i : Fin n => ∃ p ∈ I, p.1 ≤ i.val ∧ i.val ≤ p.1 + p.2
  let tgt : Fin n → Bool := fun i => decide (∃ p ∈ I, p.1 = i.val)
  have hno_start (p : ℕ × ℕ) (hpI : p ∈ I) (m : ℕ) (h1 : p.1 < m) (h2 : m ≤ p.1 + p.2) :
      ¬ ∃ q ∈ I, q.1 = m := by
    rintro ⟨q, hqI, rfl⟩
    obtain ⟨ip, hip, rfl⟩ := List.mem_iff_getElem.1 hpI
    obtain ⟨iq, hiq, rfl⟩ := List.mem_iff_getElem.1 hqI
    have hpw := List.pairwise_iff_getElem.1 hsep
    rcases lt_trichotomy ip iq with hlt | rfl | hgt
    · exact absurd (hpw ip iq hip hiq hlt) (by omega)
    · exact lt_irrefl _ h1
    · exact absurd (hpw iq ip hiq hip hgt) (by omega)
  have hiff (b : BitString n) : (∀ p ∈ I, coinEvent b p.1 p.2) ↔ ∀ i ∈ K, b i = tgt i := by
    refine ⟨fun h i hi => ?_, fun h p hpI => ?_⟩
    · obtain ⟨p, hpI, hp1, hp2⟩ := (mem_filter.1 hi).2
      obtain ⟨hpn, htrue, hfalse⟩ := h p hpI
      by_cases heq : p.1 = i.val
      · rw [show i = ⟨p.1, by omega⟩ from Fin.ext heq.symm, htrue (by omega)]
        exact (decide_eq_true ⟨p, hpI, rfl⟩).symm
      · have hi_eq : i = ⟨p.1 + (i.val - p.1), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hi_eq, hfalse (i.val - p.1) (by omega) (by omega) (by omega), ← hi_eq]
        exact (decide_eq_false (hno_start p hpI i.val (by omega) hp2)).symm
    · have hpn := hbound p hpI
      refine ⟨hpn, fun hlt => ?_, fun j hj1 hj2 hlt => ?_⟩
      · rw [h _ (mem_filter.2 ⟨mem_univ _, p, hpI, le_rfl, Nat.le_add_right _ _⟩)]
        exact decide_eq_true ⟨p, hpI, rfl⟩
      · rw [h _ (mem_filter.2 ⟨mem_univ _, p, hpI, Nat.le_add_right _ _, by dsimp only; omega⟩)]
        exact decide_eq_false (hno_start p hpI (p.1 + j) (by omega) (by omega))
  have hprod_eq (b : BitString n) :
      (I.map fun p => if coinEvent b p.1 p.2 then (1 : ℝ) else 0).prod =
        if ∀ i ∈ K, b i = tgt i then 1 else 0 := by
    by_cases h : ∀ p ∈ I, coinEvent b p.1 p.2
    · rw [ite_eq_left ((hiff b).1 h)]
      exact List.prod_eq_one fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        exact ite_eq_left (h p hp)
    · rw [ite_eq_right (fun hk => h ((hiff b).2 hk))]
      push Not at h
      obtain ⟨p, hp, hnp⟩ := h
      exact List.prod_eq_zero (List.mem_map.2 ⟨p, hp, ite_eq_right hnp⟩)
  have hK_card : #K = (I.map fun p => p.2 + 1).sum := by
    clear hiff hprod_eq hno_start tgt
    induction I with
    | nil => simp [K]
    | cons p tl ih =>
      have hsep_p : ∀ q ∈ tl, p.1 + p.2 < q.1 := (List.pairwise_cons.1 hsep).1
      let Kp : Finset (Fin n) := univ.filter fun i : Fin n => p.1 ≤ i.val ∧ i.val ≤ p.1 + p.2
      let Ktl : Finset (Fin n) :=
        univ.filter fun i : Fin n => ∃ q ∈ tl, q.1 ≤ i.val ∧ i.val ≤ q.1 + q.2
      have hKu : K = Kp ∪ Ktl := by
        ext i
        simp only [K, Kp, Ktl, mem_union, mem_filter, mem_univ, true_and, List.mem_cons]
        aesop
      have hdisj : Disjoint Kp Ktl := disjoint_left.2 fun i h1 h2 => by
        obtain ⟨q, hq, h2a, _⟩ := (mem_filter.1 h2).2
        have := (mem_filter.1 h1).2.2
        have := hsep_p q hq
        omega
      have hKp_card : #Kp = p.2 + 1 := by
        have hpn := hbound p (List.mem_cons_self ..)
        rw [← card_range (p.2 + 1)]
        refine card_bij (fun i _ => i.val - p.1)
          (fun i hi => mem_range.2
            (Nat.lt_succ_of_le (Nat.sub_le_of_le_add ((add_comm p.1 p.2) ▸ (mem_filter.1 hi).2.2))))
          (fun i₁ hi₁ i₂ hi₂ h => Fin.ext (by
            have h1a := (mem_filter.1 hi₁).2.1
            have h2a := (mem_filter.1 hi₂).2.1
            omega))
          (fun j hj => ⟨⟨p.1 + j, by have := mem_range.1 hj; omega⟩,
            mem_filter.2 ⟨mem_univ _, Nat.le_add_right _ _,
              by dsimp only; have := mem_range.1 hj; omega⟩, Nat.add_sub_cancel_left _ _⟩)
      rw [hKu, card_union_of_disjoint hdisj, hKp_card,
        ih (fun q hq => hbound q (List.mem_cons_of_mem p hq)) (List.pairwise_cons.1 hsep).2,
        List.map_cons, List.sum_cons]
  simp_rw [hprod_eq]
  rw [Fintype.expect_eq_sum_div_card, sum_boole]
  have hcount : #{b : BitString n | ∀ i ∈ K, b i = tgt i} = 2 ^ (n - #K) := by
    have hfilt : (univ.filter fun b : BitString n => ∀ i ∈ K, b i = tgt i) =
        Fintype.piFinset fun i : Fin n => if i ∈ K then {tgt i} else univ := by
      ext b
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      exact forall_congr' fun i => by by_cases hi : i ∈ K <;> simp [hi]
    have hcard_not : #(univ.filter (· ∉ K)) = n - #K := by
      have hadd := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (p := (· ∈ K))
      rw [filter_mem_eq_inter, univ_inter, card_univ, Fintype.card_fin] at hadd
      omega
    rw [hfilt, Fintype.card_piFinset]
    simp only [apply_ite Finset.card, card_singleton, card_univ, Fintype.card_bool, prod_ite,
      prod_const, one_pow, one_mul, hcard_not]
  have hKle : #K ≤ n := (card_le_univ K).trans_eq (Fintype.card_fin n)
  rw [hcount, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, one_div_pow, ← hK_card,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, div_eq_iff (by positivity),
    show (2 : ℝ) ^ n = (2 : ℝ) ^ (n - #K) * (2 : ℝ) ^ #K by rw [← pow_add, Nat.sub_add_cancel hKle]]
  field_simp

/-- Number of subsets `Δ ⊆ Finset.range (L + 1)` containing `0` and `L` (`L ≥ 1`) is
`2 ^ (L - 1)`. -/
private theorem card_blocks_of_span (L : ℕ) (hL : 1 ≤ L) :
    #{Δ ∈ (range (L + 1)).powerset | 0 ∈ Δ ∧ L ∈ Δ} = 2 ^ (L - 1) := by
  let mid : Finset ℕ := Ico 1 L
  have hmid_card : #mid = L - 1 := by simp [mid]
  have hbij : #{Δ ∈ (range (L + 1)).powerset | 0 ∈ Δ ∧ L ∈ Δ} = #(mid.powerset) := by
    refine card_nbij' (fun Δ => Δ ∩ mid) (fun T => insert 0 (insert L T)) ?_ ?_ ?_ ?_
    · intro Δ _
      exact mem_coe.2 (mem_powerset.2 inter_subset_right)
    · intro T hT
      have hTm : T ⊆ mid := mem_powerset.1 (mem_coe.1 hT)
      refine mem_coe.2 (mem_filter.2 ⟨mem_powerset.2 fun x hx => ?_, mem_insert_self ..,
        mem_insert_of_mem (mem_insert_self ..)⟩)
      simp only [mem_insert] at hx
      rcases hx with rfl | rfl | hxT
      · exact mem_range.2 (by omega)
      · exact mem_range.2 (by omega)
      · have := mem_Ico.1 (hTm hxT)
        exact mem_range.2 (by omega)
    · intro Δ hΔ
      obtain ⟨hsub, h0, hL'⟩ := mem_filter.1 (mem_coe.1 hΔ)
      have hsub' := mem_powerset.1 hsub
      ext x
      simp only [mem_insert, mem_inter, mid, mem_Ico]
      constructor
      · rintro (rfl | rfl | ⟨hx, _⟩)
        · exact h0
        · exact hL'
        · exact hx
      · intro hx
        have hlt := mem_range.1 (hsub' hx)
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · by_cases hxL : x = L
          · exact Or.inr (Or.inl hxL)
          · exact Or.inr (Or.inr ⟨hx, by omega, by omega⟩)
    · intro T hT
      have hTm : T ⊆ mid := mem_powerset.1 (mem_coe.1 hT)
      ext x
      simp only [mem_inter, mem_insert, mid, mem_Ico]
      constructor
      · rintro ⟨rfl | rfl | hxT, h1, h2⟩
        · omega
        · omega
        · exact hxT
      · intro hxT
        exact ⟨Or.inr (Or.inr hxT), mem_Ico.1 (hTm hxT)⟩
  rw [hbij, card_powerset, hmid_card]

private theorem sum_Icc_one_pow_le_div {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ j ∈ Icc 1 n, q ^ j ≤ q / (1 - q) := by
  rw [show Icc 1 n = Ico 1 (n + 1) by ext; simp]
  simpa only [pow_one] using geom_sum_Ico_le_of_lt_one (m := 1) (n := n + 1) hq0 hq1

/-- Sum of `2 ^ (blockSpan Δ + 1) * |centeredBlockBias G σ (sort Δ)|` over all valid blocks `Δ`
starting at `a` with `coinEvent b a.1 (blockSpan Δ)` is at most `4 * lam / (1 - 4 * lam)`. -/
private theorem sum_abs_rescaled_blocks_le {V D : Type*} [Fintype V] [Nonempty V]
    [Fintype D] [Nonempty D] (G : RotationMap V D) {σ : V → ℝ}
    (hσ1 : ∀ v, σ v ^ 2 = 1) {lam : ℝ} (hlam : G.spectralExpansion ≤ lam) (hlam4 : 4 * lam < 1)
    {n : ℕ} (b : BitString n) (a : Fin n) :
    ∑ Δ ∈ (range n).powerset.filter (fun Δ =>
        0 ∈ Δ ∧ 2 ≤ #Δ ∧ coinEvent b a.val (blockSpan Δ)),
      (2 : ℝ) ^ (blockSpan Δ + 1) * |centeredBlockBias G σ (Δ.sort (· ≤ ·))| ≤
      4 * lam / (1 - 4 * lam) := by
  have hlam0 : 0 ≤ lam := G.spectralExpansion_nonneg.trans hlam
  set C := (range n).powerset.filter fun Δ =>
    0 ∈ Δ ∧ 2 ≤ #Δ ∧ coinEvent b a.val (blockSpan Δ)
  have hmaps : ∀ Δ ∈ C, blockSpan Δ ∈ Icc 1 n := by
    intro Δ hΔ
    obtain ⟨hsub, h0, h2, _⟩ := mem_filter.1 hΔ
    refine mem_Icc.2 ⟨?_, (mem_range.1 (mem_powerset.1 hsub (blockSpan_mem ⟨0, h0⟩))).le⟩
    by_contra hlt1
    have hsub0 : Δ ⊆ {0} := fun x hx =>
      mem_singleton.2 (Nat.le_zero.1 ((le_blockSpan hx).trans_eq (by omega)))
    have := (card_le_card hsub0).trans_eq (card_singleton 0)
    omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc ∑ L ∈ Icc 1 n, ∑ Δ ∈ C.filter (fun Δ => blockSpan Δ = L),
          (2 : ℝ) ^ (blockSpan Δ + 1) * |centeredBlockBias G σ (Δ.sort (· ≤ ·))|
      ≤ ∑ L ∈ Icc 1 n, (4 * lam) ^ L := by
        refine sum_le_sum fun L hL => ?_
        have hL1 : 1 ≤ L := (mem_Icc.1 hL).1
        have hsub_L : C.filter (fun Δ => blockSpan Δ = L) ⊆
            (range (L + 1)).powerset.filter fun Δ => 0 ∈ Δ ∧ L ∈ Δ := by
          intro Δ hΔ
          obtain ⟨hΔC, hmaxL⟩ := mem_filter.1 hΔ
          obtain ⟨_, h0, _, _⟩ := mem_filter.1 hΔC
          exact mem_filter.2 ⟨mem_powerset.2 fun x hx =>
            mem_range.2 (Nat.lt_succ_of_le ((le_blockSpan hx).trans_eq hmaxL)),
            h0, hmaxL ▸ blockSpan_mem ⟨0, h0⟩⟩
        have hterm (Δ : Finset ℕ) (hΔ : Δ ∈ C.filter (fun Δ => blockSpan Δ = L)) :
            (2 : ℝ) ^ (blockSpan Δ + 1) * |centeredBlockBias G σ (Δ.sort (· ≤ ·))| ≤
              (2 : ℝ) ^ (L + 1) * lam ^ L := by
          obtain ⟨hΔC, hmaxL⟩ := mem_filter.1 hΔ
          obtain ⟨_, h0, _, _⟩ := mem_filter.1 hΔC
          have hsort_ne : Δ.sort (· ≤ ·) ≠ [] := by
            intro h
            have h0len := congrArg List.length h
            rw [Finset.length_sort, List.length_nil] at h0len
            exact (Finset.ne_empty_iff_nonempty.2 ⟨0, h0⟩) (card_eq_zero.1 h0len)
          have hpw : (Δ.sort (· ≤ ·)).Pairwise (· < ·) :=
            List.Pairwise.imp_of_mem (fun {_ _} _ _ hxy => lt_of_le_of_ne hxy.1 hxy.2)
              ((Δ.pairwise_sort (· ≤ ·)).and (Δ.sort_nodup (· ≤ ·)))
          have hhead : (Δ.sort (· ≤ ·)).head hsort_ne = 0 := by
            have h0m : 0 ∈ Δ.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).2 h0
            revert hsort_ne hpw h0m
            cases Δ.sort (· ≤ ·) with
            | nil => intro h; exact absurd rfl h
            | cons x xs =>
              intro _ hpw h0m
              simp only [List.head_cons]
              rcases List.mem_cons.1 h0m with rfl | hxs
              · rfl
              · have := (List.pairwise_cons.1 hpw).1 0 hxs
                omega
          have hlast : (Δ.sort (· ≤ ·)).getLast hsort_ne = L := by
            have hleL : (Δ.sort (· ≤ ·)).getLast hsort_ne ≤ L :=
              (le_blockSpan ((Finset.mem_sort (· ≤ ·)).1
                (List.getLast_mem hsort_ne))).trans_eq hmaxL
            obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.1
              ((Finset.mem_sort (· ≤ ·)).2 (hmaxL ▸ blockSpan_mem ⟨0, h0⟩))
            rw [List.getLast_eq_getElem] at hleL ⊢
            have hLge : L ≤ (Δ.sort (· ≤ ·))[(Δ.sort (· ≤ ·)).length - 1]'(by
                have := List.length_pos_of_ne_nil hsort_ne; omega) := by
              by_cases hieq : i = (Δ.sort (· ≤ ·)).length - 1
              · subst hieq
                exact hi_eq.ge
              · exact hi_eq ▸ (List.pairwise_iff_getElem.1 hpw i _ hi (by omega) (by omega)).le
            omega
          have hbias := abs_centeredBlockBias_le G hσ1 hpw hsort_ne
          rw [hlast, hhead, Nat.sub_zero] at hbias
          rw [hmaxL]
          exact mul_le_mul_of_nonneg_left
            (hbias.trans (pow_le_pow_left₀ G.spectralExpansion_nonneg hlam L)) (by positivity)
        calc _ ≤ (#(C.filter (fun Δ => blockSpan Δ = L)) : ℝ) *
                ((2 : ℝ) ^ (L + 1) * lam ^ L) := by
              rw [← nsmul_eq_mul, ← sum_const]
              exact sum_le_sum hterm
          _ ≤ (2 : ℝ) ^ (L - 1) * ((2 : ℝ) ^ (L + 1) * lam ^ L) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hc := (card_le_card hsub_L).trans_eq (card_blocks_of_span L hL1)
              exact_mod_cast hc
          _ = (4 * lam) ^ L := by
              rw [mul_pow, ← mul_assoc, ← pow_add, show L - 1 + (L + 1) = 2 * L by omega, pow_mul]
              norm_num
    _ ≤ 4 * lam / (1 - 4 * lam) := sum_Icc_one_pow_le_div (by positivity) hlam4 n

/-- Involutive linear-change-of-variables bound: for pairwise disjoint blocks `row a` (`a ∈ A`)
containing `a` and disjoint from `A \ {a}`, and weights `|w a| ≤ α`, summing
`(∏ a ∈ T, w a) * fourierCoeff (polySign p) (T.biUnion row)` over `T ∈ A.powersetCard r` is at
most `(8 * d * α) ^ r`. -/
private theorem abs_sum_powersetCard_biUnion_fourierCoeff_le {n d : ℕ}
    {p : BitString n → ZMod 2} (hp : p ∈ lowDegree (ZMod 2) (Fin n) d)
    (A : Finset (Fin n)) (row : Fin n → Finset (Fin n))
    (hself : ∀ a ∈ A, a ∈ row a) (hrest : ∀ a ∈ A, ∀ j ∈ row a, j ≠ a → j ∉ A)
    (hdisj : Set.PairwiseDisjoint (A : Set (Fin n)) row)
    (w : Fin n → ℝ) {α : ℝ} (hα : 0 < α) (hw : ∀ a ∈ A, |w a| ≤ α) (r : ℕ) :
    |∑ T ∈ A.powersetCard r,
        (∏ a ∈ T, w a) * fourierCoeff (polySign p) (T.biUnion row)| ≤
      (8 * (d : ℝ) * α) ^ r := by
  let rowFull (a : Fin n) : Finset (Fin n) := if a ∈ A then row a else {a}
  let Φ (x : BitString n) (a : Fin n) : Bool := parityOn (rowFull a) x
  have hΦ_inv (x : BitString n) : Φ (Φ x) = x := by
    funext a
    by_cases ha : a ∈ A
    · have ha_mem : a ∈ rowFull a := by simp [rowFull, ha, hself a ha]
      have hfix : ∀ j ∈ (rowFull a).erase a, Φ x j = x j := fun j hj => by
        have hjA : j ∉ A := hrest a ha j (by simpa [rowFull, ha] using mem_of_mem_erase hj)
          (mem_erase.1 hj).1
        simp [Φ, rowFull, hjA, parityOn_singleton]
      simp only [Φ]
      rw [parityOn_eq_xor_erase ha_mem, parityOn_congr hfix, parityOn_eq_xor_erase ha_mem]
      cases x a <;> cases parityOn ((rowFull a).erase a) x <;> rfl
    · simp [Φ, rowFull, ha, parityOn_singleton]
  have hdeg_Φ : (fun x : BitString n => p (Φ x)) ∈ lowDegree (ZMod 2) (Fin n) d := by
    simpa only [Bool.false_xor] using comp_affine_mem_lowDegree rowFull (fun _ => false) hp
  have hfc_eq (T : Finset (Fin n)) (hTA : T ⊆ A) :
      fourierCoeff (polySign p) (T.biUnion row) = fourierCoeff (polySign fun x => p (Φ x)) T := by
    have hchi (x : BitString n) : chi ℝ (T.biUnion row) x = chi ℝ T (Φ x) := by
      rw [chi_eq_prod_signVal, prod_biUnion (hdisj.subset hTA), chi_eq_prod_signVal]
      refine prod_congr rfl fun a ha => ?_
      simp only [Φ, rowFull, hTA ha, ↓reduceIte, ← chi_eq_prod_signVal, chi_eq_signVal_parityOn]
    rw [fourierCoeff, fourierCoeff]
    simp_rw [hchi]
    exact (Fintype.expect_equiv ⟨Φ, Φ, hΦ_inv, hΦ_inv⟩
      (fun x => polySign (fun y => p (Φ y)) x * chi ℝ T x)
      (fun y => polySign p y * chi ℝ T (Φ y)) fun x => by simp [polySign, hΦ_inv]).symm
  let v (a : Fin n) : ℝ := if a ∈ A then w a / α else 0
  have hv_le (a : Fin n) : |v a| ≤ 1 := by
    dsimp only [v]
    split_ifs with ha
    · rw [abs_div, abs_of_pos hα, div_le_one hα]
      exact hw a ha
    · simp
  have hrew :
      (∑ T ∈ A.powersetCard r, (∏ a ∈ T, w a) * fourierCoeff (polySign p) (T.biUnion row)) =
        α ^ r * ∑ T : Finset (Fin n) with #T = r,
          fourierCoeff (polySign fun x => p (Φ x)) T * ∏ a ∈ T, v a := by
    rw [mul_sum]
    have hsub_eq :
        (∑ T : Finset (Fin n) with #T = r,
            α ^ r * (fourierCoeff (polySign fun x => p (Φ x)) T * ∏ a ∈ T, v a)) =
          ∑ T ∈ A.powersetCard r,
            α ^ r * (fourierCoeff (polySign fun x => p (Φ x)) T * ∏ a ∈ T, v a) := by
      symm
      refine sum_subset (fun T hT => mem_filter.2 ⟨mem_univ _, (mem_powersetCard.1 hT).2⟩)
        fun T hT hnot => ?_
      have hnotSub : ¬ T ⊆ A := fun hsub => hnot (mem_powersetCard.2 ⟨hsub, (mem_filter.1 hT).2⟩)
      obtain ⟨a₀, ha₀T, ha₀A⟩ := Finset.not_subset.1 hnotSub
      rw [prod_eq_zero ha₀T (by simp [v, ha₀A]), mul_zero, mul_zero]
    rw [hsub_eq]
    refine sum_congr rfl fun T hT => ?_
    obtain ⟨hTA, hTr⟩ := mem_powersetCard.1 hT
    have hprod_v : α ^ r * ∏ a ∈ T, v a = ∏ a ∈ T, w a := by
      rw [← hTr, ← prod_const, ← prod_mul_distrib]
      refine prod_congr rfl fun a ha => ?_
      simp only [v, hTA ha, ↓reduceIte]
      exact mul_div_cancel₀ _ hα.ne'
    rw [hfc_eq T hTA, ← hprod_v]
    ring
  rw [hrew, abs_mul, abs_of_pos (pow_pos hα r)]
  calc α ^ r * |∑ T : Finset (Fin n) with #T = r,
          fourierCoeff (polySign fun x => p (Φ x)) T * ∏ a ∈ T, v a|
      ≤ α ^ r * (8 * (d : ℝ)) ^ r :=
        mul_le_mul_of_nonneg_left (abs_sum_level_fourierCoeff_polySign_le hdeg_Φ v hv_le)
          (pow_nonneg hα.le r)
    _ = (8 * (d : ℝ) * α) ^ r := by rw [← mul_pow]; congr 1; ring

/-- Convex-combination decoupling for a multilinear product sum over coordinatewise block choices:
rewrites the weighted sum over `T` (`#T = r`) and `choice ∈ piFinset (if a ∈ T then C a else {∅})`
as an expectation over full assignments `full ∈ piFinset C'` with normalized weights `μ a`. -/
private theorem sum_powersetCard_piFinset_eq_avg_piFinset {n : ℕ}
    (C : Fin n → Finset (Finset ℕ)) (coeff : Fin n → Finset ℕ → ℝ)
    (F : Finset (Fin n) → (Fin n → Finset ℕ) → ℝ)
    (hF : ∀ T f g, (∀ a ∈ T, f a = g a) → F T f = F T g) (r : ℕ) :
    let αOf : Fin n → ℝ := fun a => ∑ Δ ∈ C a, |coeff a Δ|
    let A : Finset (Fin n) := univ.filter fun a => 0 < αOf a
    let C' : Fin n → Finset (Finset ℕ) := fun a => if a ∈ A then C a else {∅}
    let μ : Fin n → Finset ℕ → ℝ := fun a Δ =>
      if a ∈ A then |coeff a Δ| / αOf a else if Δ = ∅ then 1 else 0
    (∑ T ∈ (univ : Finset (Fin n)).powersetCard r,
      ∑ choice ∈ Fintype.piFinset (fun a : Fin n => if a ∈ T then C a else {∅}),
        (∏ a ∈ T, coeff a (choice a)) * F T choice) =
    ∑ full ∈ Fintype.piFinset C', (∏ a : Fin n, μ a (full a)) *
      ∑ T ∈ A.powersetCard r,
        (∏ a ∈ T, αOf a * (if coeff a (full a) < 0 then -1 else 1)) * F T full := by
  intro αOf A C' μ
  have hzero_of_notA (a : Fin n) (ha : a ∉ A) (Δ : Finset ℕ) (hΔ : Δ ∈ C a) : coeff a Δ = 0 := by
    have h0 : αOf a = 0 := le_antisymm (by simpa [A] using ha) (sum_nonneg fun _ _ => abs_nonneg _)
    exact abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 h0 Δ hΔ)
  have hμ_sum (a : Fin n) : ∑ Δ ∈ C' a, μ a Δ = 1 := by
    dsimp only [C', μ]
    by_cases ha : a ∈ A
    · have hpos : 0 < αOf a := (mem_filter.1 ha).2
      simp only [ha, ↓reduceIte, ← sum_div]
      exact div_self hpos.ne'
    · simp [ha]
  simp_rw [mul_sum]
  rw [sum_comm]
  have hdrop :
      (∑ T ∈ (univ : Finset (Fin n)).powersetCard r,
        ∑ choice ∈ Fintype.piFinset (fun a : Fin n => if a ∈ T then C a else {∅}),
          (∏ a ∈ T, coeff a (choice a)) * F T choice) =
      ∑ T ∈ A.powersetCard r,
        ∑ choice ∈ Fintype.piFinset (fun a : Fin n => if a ∈ T then C a else {∅}),
          (∏ a ∈ T, coeff a (choice a)) * F T choice := by
    symm
    refine sum_subset (fun T hT => mem_powersetCard.2 ⟨subset_univ _, (mem_powersetCard.1 hT).2⟩)
      fun T hT hnot => sum_eq_zero fun choice hch => ?_
    obtain ⟨a₀, ha₀T, ha₀A⟩ := Finset.not_subset.1 fun hsub =>
      hnot (mem_powersetCard.2 ⟨hsub, (mem_powersetCard.1 hT).2⟩)
    have hΔ : choice a₀ ∈ C a₀ := by simpa [ha₀T] using Fintype.mem_piFinset.1 hch a₀
    rw [prod_eq_zero ha₀T (hzero_of_notA a₀ ha₀A _ hΔ), zero_mul]
  rw [hdrop]
  refine sum_congr rfl fun T hT => ?_
  have hTA : T ⊆ A := (mem_powersetCard.1 hT).1
  let restrictT (full : Fin n → Finset ℕ) (a : Fin n) : Finset ℕ := if a ∈ T then full a else ∅
  have hmaps_T : ∀ full ∈ Fintype.piFinset C',
      restrictT full ∈ Fintype.piFinset (fun a : Fin n => if a ∈ T then C a else {∅}) :=
    fun full hfull => Fintype.mem_piFinset.2 fun a => by
      by_cases haT : a ∈ T
      · simpa [restrictT, haT, C', hTA haT] using Fintype.mem_piFinset.1 hfull a
      · simp [restrictT, haT]
  symm
  rw [← sum_fiberwise_of_maps_to hmaps_T]
  refine sum_congr rfl fun choice hch => ?_
  have hfib_term (full : Fin n → Finset ℕ)
      (hf : full ∈ (Fintype.piFinset C').filter fun f => restrictT f = choice) :
      (∏ a : Fin n, μ a (full a)) *
          ((∏ a ∈ T, αOf a * (if coeff a (full a) < 0 then -1 else 1)) * F T full) =
        (∏ a ∈ Tᶜ, μ a (full a)) * ((∏ a ∈ T, coeff a (choice a)) * F T choice) := by
    have hfull_eq (a : Fin n) (ha : a ∈ T) : full a = choice a := by
      simpa [restrictT, ha] using congrFun (mem_filter.1 hf).2 a
    rw [hF T full choice hfull_eq,
      show (∏ a : Fin n, μ a (full a)) = (∏ a ∈ T, μ a (full a)) * ∏ a ∈ Tᶜ, μ a (full a) by
        rw [← prod_union disjoint_compl_right, union_compl]]
    have hT_prod : (∏ a ∈ T, μ a (full a)) *
        (∏ a ∈ T, αOf a * (if coeff a (full a) < 0 then -1 else 1)) =
        ∏ a ∈ T, coeff a (choice a) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun a ha => ?_
      have hpos : 0 < αOf a := (mem_filter.1 (hTA ha)).2
      rw [hfull_eq a ha]
      simp only [μ, hTA ha, ↓reduceIte]
      rw [div_mul_eq_mul_div, mul_comm (|coeff a (choice a)|), mul_assoc,
        mul_div_cancel_left₀ _ hpos.ne']
      split_ifs with hlt
      · rw [abs_of_neg hlt]; ring
      · rw [abs_of_nonneg (not_lt.1 hlt), one_mul]
    rw [← hT_prod]
    ring
  rw [sum_congr rfl hfib_term, ← sum_mul]
  have hfib_eq : (Fintype.piFinset C').filter (fun f => restrictT f = choice) =
      Fintype.piFinset (fun a : Fin n => if a ∈ T then {choice a} else C' a) := by
    ext f
    simp only [mem_filter, Fintype.mem_piFinset]
    refine ⟨fun ⟨hf, hr⟩ a => by
        by_cases haT : a ∈ T
        · simpa [restrictT, haT] using congrFun hr a
        · simpa [haT] using hf a,
      fun hf => ⟨fun a => by
        by_cases haT : a ∈ T
        · have h1 : f a = choice a := by simpa [haT] using hf a
          simpa [h1, haT, C', hTA haT] using Fintype.mem_piFinset.1 hch a
        · simpa [haT] using hf a,
      funext fun a => by
        by_cases haT : a ∈ T
        · simpa [restrictT, haT] using hf a
        · have hc : choice a = ∅ := by simpa [haT] using Fintype.mem_piFinset.1 hch a
          simp [restrictT, haT, hc]⟩⟩
  rw [hfib_eq, show (∑ full ∈ Fintype.piFinset
      (fun a : Fin n => if a ∈ T then {choice a} else C' a), ∏ a ∈ Tᶜ, μ a (full a)) = 1 by
    let g (a : Fin n) (Δ : Finset ℕ) : ℝ := if a ∈ T then 1 else μ a Δ
    have hprod_g (f : Fin n → Finset ℕ) : (∏ a ∈ Tᶜ, μ a (f a)) = ∏ a : Fin n, g a (f a) := by
      have hT1 : ∏ a ∈ T, g a (f a) = 1 := prod_eq_one fun a ha => by simp [g, ha]
      conv_rhs => rw [← union_compl T, prod_union disjoint_compl_right, hT1, one_mul]
      exact prod_congr rfl fun a ha => by simp [g, mem_compl.1 ha]
    simp_rw [hprod_g]
    rw [← prod_univ_sum]
    exact prod_eq_one fun a _ => by by_cases haT : a ∈ T <;> simp [g, haT, hμ_sum a], one_mul]

/-- Multilinear convex-combination bound for fixed coins `b : BitString n`: for every `r ≥ 1`,
summing products of `coeff a (choice a)` over `T` (`#T = r`) and `choice a ∈ C a` with
`∑ Δ ∈ C a, |coeff a Δ| ≤ α` is bounded by `(8 * d * α) ^ r` via the involutive `ZMod 2`-linear
change of variables `Φ_Δ` and `abs_sum_level_fourierCoeff_polySign_le`. -/
private theorem abs_sum_blocks_fixed_coins_le {n d : ℕ} {p : BitString n → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) (Fin n) d) (b : BitString n)
    (C : Fin n → Finset (Finset ℕ))
    (hC : ∀ a : Fin n, ∀ Δ ∈ C a, 0 ∈ Δ ∧ coinEvent b a.val (blockSpan Δ))
    (coeff : Fin n → Finset ℕ → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hα_le : ∀ a : Fin n, ∑ Δ ∈ C a, |coeff a Δ| ≤ α) (r : ℕ) (hr : 1 ≤ r) :
    |∑ T ∈ (univ : Finset (Fin n)).powersetCard r,
        ∑ choice ∈ Fintype.piFinset (fun a : Fin n => if a ∈ T then C a else {∅}),
          (∏ a ∈ T, coeff a (choice a)) *
            fourierCoeff (polySign p) (T.biUnion fun a => shiftBlock a (choice a))| ≤
      (8 * (d : ℝ) * α) ^ r := by
  set αOf : Fin n → ℝ := fun a => ∑ Δ ∈ C a, |coeff a Δ|
  set A : Finset (Fin n) := univ.filter fun a => 0 < αOf a
  rcases hα.eq_or_lt with rfl | hα_pos
  · have hsum0 : (∑ T ∈ (univ : Finset (Fin n)).powersetCard r,
        ∑ choice ∈ Fintype.piFinset (fun a : Fin n => if a ∈ T then C a else {∅}),
          (∏ a ∈ T, coeff a (choice a)) *
            fourierCoeff (polySign p) (T.biUnion fun a => shiftBlock a (choice a))) = 0 := by
      refine sum_eq_zero fun T hT => sum_eq_zero fun choice hch => ?_
      obtain ⟨a₀, ha₀⟩ : T.Nonempty := card_pos.1 (by rw [(mem_powersetCard.1 hT).2]; omega)
      have h0 : αOf a₀ = 0 := le_antisymm (hα_le a₀) (sum_nonneg fun _ _ => abs_nonneg _)
      have hΔ : choice a₀ ∈ C a₀ := by simpa [ha₀] using Fintype.mem_piFinset.1 hch a₀
      have hc0 : coeff a₀ (choice a₀) = 0 :=
        abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 h0 _ hΔ)
      rw [prod_eq_zero ha₀ hc0, zero_mul]
    rw [hsum0, abs_zero]
    positivity
  let C' (a : Fin n) : Finset (Finset ℕ) := if a ∈ A then C a else {∅}
  let μ (a : Fin n) (Δ : Finset ℕ) : ℝ :=
    if a ∈ A then |coeff a Δ| / αOf a else if Δ = ∅ then 1 else 0
  have hμ_nn (a : Fin n) (Δ : Finset ℕ) : 0 ≤ μ a Δ := by
    dsimp only [μ]
    split_ifs with h
    · have := (mem_filter.1 h).2; positivity
    · norm_num
    · norm_num
  have hμ_prod_sum : ∑ full ∈ Fintype.piFinset C', ∏ a : Fin n, μ a (full a) = 1 := by
    rw [← prod_univ_sum]
    refine prod_eq_one fun a _ => ?_
    dsimp only [C', μ]
    by_cases ha : a ∈ A
    · have hpos : 0 < αOf a := (mem_filter.1 ha).2
      simp only [ha, ↓reduceIte, ← sum_div]
      exact div_self hpos.ne'
    · simp [ha]
  have hblk_disj (a₁ a₂ : Fin n) (Δ₁ Δ₂ : Finset ℕ) (h₁ : Δ₁ ∈ C a₁) (h₂ : Δ₂ ∈ C a₂)
      (hne : a₁ ≠ a₂) : Disjoint (shiftBlock a₁ Δ₁) (shiftBlock a₂ Δ₂) :=
    disjoint_left.2 fun i hi₁ hi₂ => by
      obtain ⟨h1a, h1m⟩ := (mem_shiftBlock a₁ Δ₁ i).1 hi₁
      obtain ⟨h2a, h2m⟩ := (mem_shiftBlock a₂ Δ₂ i).1 hi₂
      have hu1 := le_blockSpan h1m
      have hu2 := le_blockSpan h2m
      rcases lt_trichotomy a₁.val a₂.val with hlt | heq | hgt
      · have := coinEvent_add_lt_of_lt (hC a₁ Δ₁ h₁).2 (hC a₂ Δ₂ h₂).2 hlt; omega
      · exact hne (Fin.ext heq)
      · have := coinEvent_add_lt_of_lt (hC a₂ Δ₂ h₂).2 (hC a₁ Δ₁ h₁).2 hgt; omega
  have hfull_bound (full : Fin n → Finset ℕ) (hfull : full ∈ Fintype.piFinset C') :
      |∑ T ∈ A.powersetCard r,
          (∏ a ∈ T, αOf a * (if coeff a (full a) < 0 then -1 else 1)) *
            fourierCoeff (polySign p) (T.biUnion fun a => shiftBlock a (full a))| ≤
        (8 * (d : ℝ) * α) ^ r := by
    have hmemC (a : Fin n) (ha : a ∈ A) : full a ∈ C a := by
      simpa [C', ha] using Fintype.mem_piFinset.1 hfull a
    refine abs_sum_powersetCard_biUnion_fourierCoeff_le hp A (fun a => shiftBlock a (full a))
      (fun a ha => (mem_shiftBlock a (full a) a).2 ⟨le_rfl, by simpa using (hC a _ (hmemC a ha)).1⟩)
      (fun a ha j hj hja hjA => disjoint_left.1
        (hblk_disj a j _ _ (hmemC a ha) (hmemC j hjA) hja.symm) hj
        ((mem_shiftBlock j (full j) j).2 ⟨le_rfl, by simpa using (hC j _ (hmemC j hjA)).1⟩))
      (fun a₁ ha₁ a₂ ha₂ hne => hblk_disj a₁ a₂ _ _ (hmemC a₁ ha₁) (hmemC a₂ ha₂) hne)
      (fun a => αOf a * (if coeff a (full a) < 0 then -1 else 1)) hα_pos (fun a _ => ?_) r
    have hsgn1 : |(if coeff a (full a) < 0 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
    rw [abs_mul, hsgn1, mul_one, abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)]
    exact hα_le a
  rw [sum_powersetCard_piFinset_eq_avg_piFinset C coeff
    (fun T ch => fourierCoeff (polySign p) (T.biUnion fun a => shiftBlock a (ch a)))
    (fun T f g hfg => congrArg _ (biUnion_congr rfl fun a ha => by rw [hfg a ha])) r]
  calc |∑ full ∈ Fintype.piFinset C', (∏ a : Fin n, μ a (full a)) * _|
      ≤ ∑ full ∈ Fintype.piFinset C', |(∏ a : Fin n, μ a (full a)) * _| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ full ∈ Fintype.piFinset C', (∏ a : Fin n, μ a (full a)) * (8 * (d : ℝ) * α) ^ r := by
        refine sum_le_sum fun full hfull => ?_
        have hnn : 0 ≤ ∏ a : Fin n, μ a (full a) := prod_nonneg fun a _ => hμ_nn a (full a)
        rw [abs_mul, abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left (hfull_bound full hfull) hnn
    _ = (8 * (d : ℝ) * α) ^ r := by rw [← sum_mul, hμ_prod_sum, one_mul]

/-! ### 6. Block-decomposition bijection and main expander-walk fooling theorems -/

/-- Strictly ordered, pairwise separated non-empty block choices `(T, choice)` in `Fin n` with
block sizes at least `2`. -/
private def validBlockSigma (n : ℕ) : Finset (Σ _T : Finset (Fin n), Fin n → Finset ℕ) :=
  (univ.erase (∅ : Finset (Fin n))).sigma fun T =>
    (Fintype.piFinset fun a : Fin n =>
      if a ∈ T then (range n).powerset.filter fun Δ => 0 ∈ Δ ∧ 2 ≤ #Δ else {∅}).filter
      fun choice =>
        (∀ a ∈ T, a.val + blockSpan (choice a) < n) ∧
        ((T.sort (· ≤ ·)).Pairwise fun a₁ a₂ => a₁.val + blockSpan (choice a₁) < a₂.val)

private def blockToList {n : ℕ} (a : Fin n) (Δ : Finset ℕ) : List ℕ :=
  (Δ.sort (· ≤ ·)).map (· + a.val)

private def toDecomp {n : ℕ} (T : Finset (Fin n)) (choice : Fin n → Finset ℕ) : List (List ℕ) :=
  (T.sort (· ≤ ·)).map fun a => blockToList a (choice a)

/-- Coin-event decoupling identity: averaging the `2 ^ (blockSpan + 1)`-rescaled coin-filtered
block sum over `b : BitString n` recovers the exact sum over `validBlockSigma n`. -/
private theorem expect_coinEvent_blocks_eq_sum_validBlockSigma {n : ℕ}
    (w : Fin n → Finset ℕ → ℝ) (f : Finset (Fin n) → ℝ) :
    (𝔼 b : BitString n, ∑ r ∈ Icc 1 n,
      ∑ T ∈ (univ : Finset (Fin n)).powersetCard r,
        ∑ choice ∈ Fintype.piFinset (fun a : Fin n =>
            if a ∈ T then (range n).powerset.filter fun Δ =>
              0 ∈ Δ ∧ 2 ≤ #Δ ∧ coinEvent b a.val (blockSpan Δ) else {∅}),
          (∏ a ∈ T, (2 : ℝ) ^ (blockSpan (choice a) + 1) * w a (choice a)) *
            f (T.biUnion fun a => shiftBlock a (choice a))) =
    ∑ x ∈ validBlockSigma n,
      (∏ a ∈ x.1, w a (x.2 a)) * f (x.1.biUnion fun a => shiftBlock a (x.2 a)) := by
  let C (b : BitString n) (a : Fin n) : Finset (Finset ℕ) :=
    (range n).powerset.filter fun Δ => 0 ∈ Δ ∧ 2 ≤ #Δ ∧ coinEvent b a.val (blockSpan Δ)
  let coeff (a : Fin n) (Δ : Finset ℕ) : ℝ := (2 : ℝ) ^ (blockSpan Δ + 1) * w a Δ
  have hcomb (b : BitString n) :
      (∑ r ∈ Icc 1 n, ∑ T ∈ (univ : Finset (Fin n)).powersetCard r,
        ∑ choice ∈ Fintype.piFinset (fun a : Fin n => if a ∈ T then C b a else {∅}),
          (∏ a ∈ T, coeff a (choice a)) * f (T.biUnion fun a => shiftBlock a (choice a))) =
      ∑ x ∈ validBlockSigma n,
        ((x.1.sort (· ≤ ·)).map fun a =>
            if coinEvent b a.val (blockSpan (x.2 a)) then (1 : ℝ) else 0).prod *
          ((∏ a ∈ x.1, coeff a (x.2 a)) * f (x.1.biUnion fun a => shiftBlock a (x.2 a))) := by
    rw [validBlockSigma, sum_sigma]
    have hpart_T : univ.erase (∅ : Finset (Fin n)) =
        (Icc 1 n).biUnion fun r => (univ : Finset (Fin n)).powersetCard r := by
      ext T
      simp only [mem_erase, mem_univ, and_true, mem_biUnion, mem_Icc, mem_powersetCard,
        subset_univ, true_and]
      exact ⟨fun hne => ⟨#T, ⟨card_pos.2 (ne_empty_iff_nonempty.1 hne),
          (card_le_univ T).trans_eq (Fintype.card_fin n)⟩, rfl⟩,
        fun ⟨r, ⟨hr1, _⟩, hcard⟩ => (card_pos.1 (by omega)).ne_empty⟩
    have hdisj_T : Set.PairwiseDisjoint (Icc 1 n : Set ℕ) fun r =>
        (univ : Finset (Fin n)).powersetCard r := fun _ _ _ _ hne =>
      disjoint_left.2 fun _ h1 h2 =>
        hne ((mem_powersetCard.1 h1).2.symm.trans (mem_powersetCard.1 h2).2)
    rw [hpart_T, sum_biUnion hdisj_T]
    refine sum_congr rfl fun r _ => sum_congr rfl fun T _ => ?_
    have hsub : Fintype.piFinset (fun a : Fin n => if a ∈ T then C b a else {∅}) ⊆
        (Fintype.piFinset fun a : Fin n =>
          if a ∈ T then (range n).powerset.filter fun Δ => 0 ∈ Δ ∧ 2 ≤ #Δ else {∅}).filter
          fun choice => (∀ a ∈ T, a.val + blockSpan (choice a) < n) ∧
            ((T.sort (· ≤ ·)).Pairwise fun a₁ a₂ => a₁.val + blockSpan (choice a₁) < a₂.val) := by
      intro choice hch
      have ha_coin (a : Fin n) (ha : a ∈ T) : coinEvent b a.val (blockSpan (choice a)) := by
        have hmem := Fintype.mem_piFinset.1 hch a
        simp only [ha, ↓reduceIte, C, mem_filter] at hmem
        exact hmem.2.2.2
      refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun a => ?_, fun a ha => (ha_coin a ha).1,
        List.Pairwise.imp_of_mem (fun {a₁ a₂} h1 h2 hlt =>
          coinEvent_add_lt_of_lt (ha_coin a₁ ((Finset.mem_sort _).1 h1))
            (ha_coin a₂ ((Finset.mem_sort _).1 h2)) hlt)
          (show (T.sort (· ≤ ·)).Pairwise (· < ·) from
            List.Pairwise.imp_of_mem (fun {_ _} _ _ h => lt_of_le_of_ne h.1 h.2)
              ((T.pairwise_sort (· ≤ ·)).and (T.sort_nodup (· ≤ ·))))⟩
      have ha := Fintype.mem_piFinset.1 hch a
      by_cases haT : a ∈ T
      · simp only [haT, ↓reduceIte, C, mem_filter] at ha ⊢
        exact ⟨ha.1, ha.2.1, ha.2.2.1⟩
      · simpa [haT] using ha
    symm
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun choice hch => ?_
      rw [List.prod_eq_one fun x hx => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        have haC := Fintype.mem_piFinset.1 hch a
        simp only [(Finset.mem_sort (· ≤ ·)).1 ha, ↓reduceIte, C, mem_filter] at haC
        simp [haC.2.2.2], one_mul]
    · intro choice hch hnot
      have hfail : ∃ a ∈ T, ¬ coinEvent b a.val (blockSpan (choice a)) := by_contra fun hall => by
        push Not at hall
        refine hnot (Fintype.mem_piFinset.2 fun a => ?_)
        have ha := Fintype.mem_piFinset.1 (mem_filter.1 hch).1 a
        by_cases haT : a ∈ T
        · simp only [haT, ↓reduceIte, C, mem_filter] at ha ⊢
          exact ⟨ha.1, ha.2.1, ha.2.2, hall a haT⟩
        · simpa [haT] using ha
      obtain ⟨a₀, ha₀T, hnotc⟩ := hfail
      rw [List.prod_eq_zero (List.mem_map.2
        ⟨a₀, (Finset.mem_sort (· ≤ ·)).2 ha₀T, by simp [hnotc]⟩), zero_mul]
  refine (expect_congr rfl fun b _ => hcomb b).trans ?_
  rw [expect_sum_comm]
  refine sum_congr rfl fun x hx => ?_
  simp_rw [mul_comm _ ((∏ a ∈ x.1, coeff a (x.2 a)) * _), ← mul_expect]
  rw [mul_comm]
  obtain ⟨_, hbd, hpw⟩ := mem_filter.1 (mem_sigma.1 hx).2
  let I : List (ℕ × ℕ) := (x.1.sort (· ≤ ·)).map fun a => (a.val, blockSpan (x.2 a))
  have hexp := expect_prod_coinEvent I
    (fun q hq => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
      exact hbd a ((Finset.mem_sort _).1 ha))
    (List.Pairwise.map _ (fun _ _ h => h) hpw)
  rw [show (𝔼 b : BitString n, ((x.1.sort (· ≤ ·)).map fun a =>
        if coinEvent b a.val (blockSpan (x.2 a)) then (1 : ℝ) else 0).prod) =
      (1 / 2 : ℝ) ^ (I.map fun q => q.2 + 1).sum by
    simpa [I, List.map_map, Function.comp_def] using hexp, ← mul_assoc]
  congr 1
  have hsum_I : (I.map fun q => q.2 + 1).sum = ∑ a ∈ x.1, (blockSpan (x.2 a) + 1) := by
    simp only [I, List.map_map, Function.comp_def]
    rw [← List.sum_toFinset _ (x.1.sort_nodup (· ≤ ·)),
      show (x.1.sort (· ≤ ·)).toFinset = x.1 from
        Finset.ext fun a => List.mem_toFinset.trans (Finset.mem_sort _)]
  rw [hsum_I, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  dsimp only [coeff]
  rw [← mul_assoc, one_div_pow, one_div, inv_mul_cancel₀ (by positivity), one_mul]

private theorem toDecomp_mem_validDecomps {n : ℕ}
    {x : Σ _T : Finset (Fin n), Fin n → Finset ℕ} (hx : x ∈ validBlockSigma n) :
    toDecomp x.1 x.2 ∈ validDecomps
      (((x.1.biUnion fun a => shiftBlock a (x.2 a)).map ⟨Fin.val, Fin.val_injective⟩).sort
        (· ≤ ·)) := by
  obtain ⟨hpi, hbd, hpw⟩ := mem_filter.1 (mem_sigma.1 hx).2
  rw [mem_validDecomps_iff]
  refine ⟨?_, fun blk hblk => ?_⟩
  · have hfl_sorted : (toDecomp x.1 x.2).flatten.Pairwise (· < ·) := by
      dsimp only [toDecomp]
      rw [List.pairwise_flatten]
      refine ⟨fun blk hblk => ?_, List.Pairwise.map _ (fun a₁ a₂ h12 u hu v hv => ?_) hpw⟩
      · obtain ⟨a, _, rfl⟩ := List.mem_map.1 hblk
        have hpw' := ((x.2 a).pairwise_sort (· ≤ ·)).and ((x.2 a).sort_nodup (· ≤ ·))
        exact (List.Pairwise.imp_of_mem (fun {_ _} _ _ h => lt_of_le_of_ne h.1 h.2) hpw').map
          (· + a.val) fun _ _ h => by omega
      · obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu
        obtain ⟨v', _, rfl⟩ := List.mem_map.1 hv
        have := le_blockSpan ((Finset.mem_sort (· ≤ ·)).1 hu')
        omega
    refine list_eq_of_perm_of_sorted_nat ?_ (hfl_sorted.imp fun h => le_of_lt h)
      (Finset.pairwise_sort _ _)
    refine (List.perm_ext_iff_of_nodup (hfl_sorted.imp fun h => ne_of_lt h)
      (Finset.sort_nodup _ _)).2 fun m => ?_
    rw [List.mem_flatten, Finset.mem_sort]
    dsimp only [toDecomp, blockToList]
    simp only [List.mem_map, Finset.mem_sort, mem_map, Function.Embedding.coeFn_mk,
      mem_biUnion, mem_shiftBlock]
    constructor
    · rintro ⟨_, ⟨a, haT, rfl⟩, hm⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm
      rw [Finset.mem_sort] at hu
      have hlt' : a.val + u < n :=
        lt_of_le_of_lt (Nat.add_le_add_left (le_blockSpan hu) a.val) (hbd a haT)
      exact ⟨⟨a.val + u, hlt'⟩, ⟨a, haT, Nat.le_add_right _ _, by simpa using hu⟩,
        by simp [add_comm]⟩
    · rintro ⟨i, ⟨a, haT, hia, him⟩, rfl⟩
      exact ⟨_, ⟨a, haT, rfl⟩,
        List.mem_map.2 ⟨i.val - a.val, (Finset.mem_sort (· ≤ ·)).2 him, by omega⟩⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hblk
    have ha2 := Fintype.mem_piFinset.1 hpi a
    simp only [(Finset.mem_sort (· ≤ ·)).1 ha, ↓reduceIte, mem_filter] at ha2
    simpa [blockToList] using ha2.2.2

private theorem toDecomp_injOn {n : ℕ} :
    Set.InjOn (fun x : Σ _T : Finset (Fin n), Fin n → Finset ℕ => toDecomp x.1 x.2)
      (validBlockSigma n : Set (Σ _T : Finset (Fin n), Fin n → Finset ℕ)) := by
  intro x hx y hy hxy
  dsimp only at hxy
  have hhead_blk (z : Σ _T : Finset (Fin n), Fin n → Finset ℕ) (hz : z ∈ validBlockSigma n)
      (a : Fin n) (ha : a ∈ z.1) : (blockToList a (z.2 a)).head? = some a.val := by
    have h0 : 0 ∈ z.2 a := by
      have := Fintype.mem_piFinset.1 (mem_filter.1 (mem_sigma.1 hz).2).1 a
      simp only [ha, ↓reduceIte, mem_filter] at this
      exact this.2.1
    have hsort : (z.2 a).sort (· ≤ ·) = 0 :: ((z.2 a).erase 0).sort (· ≤ ·) := by
      conv_lhs => rw [← insert_erase h0]
      exact sort_insert_zero (notMem_erase 0 _)
    simp [blockToList, hsort]
  have hT_eq : x.1 = y.1 := by
    have hmap_head (z : Σ _T : Finset (Fin n), Fin n → Finset ℕ) (hz : z ∈ validBlockSigma n) :
        (toDecomp z.1 z.2).map List.head? = (z.1.sort (· ≤ ·)).map fun a => some a.val := by
      simp only [toDecomp, List.map_map, Function.comp_def]
      exact List.map_congr_left fun a ha => hhead_blk z hz a ((Finset.mem_sort (· ≤ ·)).1 ha)
    have hheads := (hmap_head x hx).symm.trans (congrArg (List.map List.head?) hxy |>.trans
      (hmap_head y hy))
    ext a
    have hmem_iff (Z : Finset (Fin n)) :
        a ∈ Z ↔ some a.val ∈ (Z.sort (· ≤ ·)).map (fun b => some b.val) := by
      simp only [List.mem_map, Option.some.injEq, Finset.mem_sort]
      exact ⟨fun ha => ⟨a, ha, rfl⟩, fun ⟨b, hb, hba⟩ => Fin.ext hba ▸ hb⟩
    rw [hmem_iff x.1, hheads, ← hmem_iff y.1]
  rcases x with ⟨Tx, chx⟩
  rcases y with ⟨Ty, chy⟩
  dsimp only at hT_eq
  subst hT_eq
  congr 1
  funext a
  by_cases ha : a ∈ Tx
  · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 ((Finset.mem_sort (· ≤ ·)).2 ha)
    have hsort_eq : blockToList a (chx a) = blockToList a (chy a) := by
      have hxy_idx := congrArg (fun L => L[idx]?) hxy
      simp only [toDecomp, List.getElem?_map, List.getElem?_eq_getElem hidx, hget,
        Option.map_some, Option.some.injEq] at hxy_idx
      exact hxy_idx
    ext u
    have h1 (ch : Fin n → Finset ℕ) : u ∈ ch a ↔ u + a.val ∈ blockToList a (ch a) := by
      simp only [blockToList, List.mem_map, Finset.mem_sort]
      exact ⟨fun h => ⟨u, h, rfl⟩, fun ⟨v, hv, hvu⟩ => (by omega : v = u) ▸ hv⟩
    rw [h1 chx, hsort_eq, ← h1 chy]
  · have h1 := Fintype.mem_piFinset.1 (mem_filter.1 (mem_sigma.1 hx).2).1 a
    have h2 := Fintype.mem_piFinset.1 (mem_filter.1 (mem_sigma.1 hy).2).1 a
    simp only [ha, ↓reduceIte, mem_singleton] at h1 h2
    rw [h1, h2]

/-- Properties of normalizing a strictly increasing block `blk` of length `≥ 2` in `[0, n)` by
subtracting its head `a`: `blockToList` recovers `blk`, the normalized set `Δ` lies in
`(range n).powerset` with `0 ∈ Δ` and `2 ≤ #Δ`, and its `blockSpan` is realized by some `y ∈ blk`
with `a.val ≤ y`. -/
private theorem block_shift_spec {n : ℕ} {blk : List ℕ} (hne : blk ≠ [])
    (hsorted : blk.Pairwise (· < ·)) (hlen : 2 ≤ blk.length) (hlt : ∀ x ∈ blk, x < n)
    (a : Fin n) (ha : a.val = blk.head hne) :
    let Δ : Finset ℕ := blk.toFinset.image (· - a.val)
    blockToList a Δ = blk ∧
      Δ ∈ ((range n).powerset.filter fun Δ => 0 ∈ Δ ∧ 2 ≤ #Δ) ∧
      ∃ y ∈ blk, a.val ≤ y ∧ blockSpan Δ = y - a.val := by
  intro Δ
  have hhead_le : ∀ x ∈ blk, a.val ≤ x := fun x hx => by
    cases blk with
    | nil => exact absurd rfl hne
    | cons h0 tl =>
      exact (List.mem_cons.1 hx).elim (fun h => ha.le.trans_eq h.symm)
        (fun htl => ha ▸ ((List.pairwise_cons.1 hsorted).1 x htl).le)
  have h0mem : 0 ∈ Δ := mem_image.2 ⟨a.val, List.mem_toFinset.2 (ha ▸ List.head_mem hne),
    Nat.sub_self _⟩
  refine ⟨?_, mem_filter.2 ⟨mem_powerset.2 fun u hu => ?_, h0mem, ?_⟩, ?_⟩
  · refine list_eq_of_perm_of_sorted_nat ?_
      ((Finset.pairwise_sort _ (· ≤ ·)).map _ fun _ _ h => by omega)
      (hsorted.imp fun h => le_of_lt h)
    have hnd : (blockToList a Δ).Nodup := (Finset.sort_nodup _ _).map fun _ _ h => by omega
    refine (List.perm_ext_iff_of_nodup hnd (hsorted.imp fun h => ne_of_lt h)).2 fun x => ?_
    simp only [blockToList, Δ, List.mem_map, Finset.mem_sort, mem_image, List.mem_toFinset]
    refine ⟨?_, fun hx => ⟨x - a.val, ⟨x, hx, rfl⟩, Nat.sub_add_cancel (hhead_le x hx)⟩⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, hyx⟩
    rw [Nat.sub_add_cancel (hhead_le y hy)] at hyx
    exact hyx ▸ hy
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 hu
    have := hlt y (List.mem_toFinset.1 hy)
    exact mem_range.2 (by omega)
  · have hinj : Set.InjOn (· - a.val) (blk.toFinset : Set ℕ) := fun x hx y hy hxy => by
      dsimp only at hxy
      have := hhead_le x (List.mem_toFinset.1 hx)
      have := hhead_le y (List.mem_toFinset.1 hy)
      omega
    rw [card_image_of_injOn hinj, List.toFinset_card_of_nodup (hsorted.imp fun h => ne_of_lt h)]
    exact hlen
  · obtain ⟨y, hy, hy_eq⟩ := mem_image.1 (blockSpan_mem ⟨0, h0mem⟩)
    exact ⟨y, List.mem_toFinset.1 hy, hhead_le y (List.mem_toFinset.1 hy), hy_eq.symm⟩

private theorem exists_validBlockSigma_toDecomp {n : ℕ} {S : Finset (Fin n)} (hSne : S ≠ ∅)
    {ds : List (List ℕ)}
    (hds : ds ∈ validDecomps ((S.map ⟨Fin.val, Fin.val_injective⟩).sort (· ≤ ·))) :
    ∃ x ∈ validBlockSigma n,
      (x.1.biUnion fun a => shiftBlock a (x.2 a)) = S ∧ toDecomp x.1 x.2 = ds := by
  let S_nat : Finset ℕ := S.map ⟨Fin.val, Fin.val_injective⟩
  obtain ⟨hfl, hlen⟩ := (mem_validDecomps_iff _ ds).1 hds
  have hfl_pw : ds.flatten.Pairwise (· < ·) := hfl ▸
    List.Pairwise.imp_of_mem (fun {_ _} _ _ h => lt_of_le_of_ne h.1 h.2)
      ((S_nat.pairwise_sort (· ≤ ·)).and (S_nat.sort_nodup (· ≤ ·)))
  have hpw_rel := List.pairwise_iff_getElem.1 (List.pairwise_flatten.1 hfl_pw).2
  have hblk_ne (blk : List ℕ) (hb : blk ∈ ds) : blk ≠ [] :=
    List.ne_nil_of_length_pos (by have := hlen blk hb; omega)
  have hblk_lt_n (blk : List ℕ) (hb : blk ∈ ds) (x : ℕ) (hx : x ∈ blk) : x < n := by
    obtain ⟨i, _, hix⟩ := mem_map.1 ((Finset.mem_sort (· ≤ ·)).1
      (hfl ▸ List.mem_flatten.2 ⟨blk, hb, hx⟩))
    exact hix ▸ i.isLt
  let mkHead (blk : List ℕ) (hb : blk ∈ ds) : Fin n :=
    ⟨blk.head (hblk_ne blk hb), hblk_lt_n blk hb _ (List.head_mem _)⟩
  let headsList : List (Fin n) := ds.attach.map fun ⟨blk, hb⟩ => mkHead blk hb
  have hheads_pw : headsList.Pairwise (· < ·) := List.pairwise_iff_getElem.2 fun i j hi hj hij => by
    simp only [headsList, List.length_map, List.length_attach, List.getElem_map,
      List.getElem_attach, mkHead] at hi hj ⊢
    exact hpw_rel i j hi hj hij _ (List.head_mem _) _ (List.head_mem _)
  let T : Finset (Fin n) := headsList.toFinset
  have hT_sort : T.sort (· ≤ ·) = headsList :=
    ((List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (hheads_pw.imp fun h => ne_of_lt h)).2
      fun a => by simp [T, Finset.mem_sort]).eq_of_pairwise (fun _ _ _ _ => le_antisymm)
      (Finset.pairwise_sort _ _) (hheads_pw.imp fun h => le_of_lt h)
  let choice (a : Fin n) : Finset ℕ :=
    if h : ∃ blk ∈ ds, blk.head? = some a.val then h.choose.toFinset.image (· - a.val) else ∅
  have hchoice_eq (blk : List ℕ) (hb : blk ∈ ds) :
      choice (mkHead blk hb) = blk.toFinset.image (· - (mkHead blk hb).val) := by
    have hex : ∃ b' ∈ ds, b'.head? = some (blk.head (hblk_ne blk hb)) :=
      ⟨blk, hb, List.head?_eq_some_head _⟩
    have huniq : hex.choose = blk := by
      obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.1 hex.choose_spec.1
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.1 hb
      have hhd : hex.choose.head (hblk_ne _ hex.choose_spec.1) = blk.head (hblk_ne blk hb) := by
        simpa [List.head?_eq_some_head (hblk_ne _ hex.choose_spec.1)] using hex.choose_spec.2
      have hlt_ne (a b : ℕ) (ha : a < ds.length) (hb' : b < ds.length) (h : a < b) :
          ds[a].head (hblk_ne _ (List.getElem_mem ha)) ≠
            ds[b].head (hblk_ne _ (List.getElem_mem hb')) :=
        ne_of_lt (hpw_rel a b ha hb' h _ (List.head_mem _) _ (List.head_mem _))
      have hij : i = j := by_contra fun h => (lt_or_gt_of_ne h).elim
        (fun hlt => hlt_ne i j hi hj hlt (by simp only [hi_eq, hj_eq, hhd]))
        (fun hgt => hlt_ne j i hj hi hgt (by simp only [hi_eq, hj_eq, hhd]))
      exact hi_eq.symm.trans (hij ▸ hj_eq)
    simp only [choice, mkHead, hex, ↓reduceDIte, huniq]
  have hspec (blk : List ℕ) (hb : blk ∈ ds) :=
    block_shift_spec (hblk_ne blk hb) ((List.pairwise_flatten.1 hfl_pw).1 blk hb) (hlen blk hb)
      (hblk_lt_n blk hb) (mkHead blk hb) rfl
  have htoDecomp : toDecomp T choice = ds := by
    simp only [toDecomp, hT_sort, headsList, List.map_map, Function.comp_def]
    rw [List.map_congr_left (g := Subtype.val)
        (fun p _ => (hchoice_eq p.val p.property).symm ▸ (hspec p.val p.property).1),
      List.attach_map_subtype_val]
  have hT_ne : T ≠ ∅ := fun h0 => hSne <| Finset.map_eq_empty.1 <| card_eq_zero.1 <| by
    have hds0 : ds = [] := List.eq_nil_of_length_eq_zero <| by
      simpa [headsList] using
        congrArg List.length (by simpa [h0] using hT_sort.symm : headsList = [])
    have hlen0 := congrArg List.length (by simpa [hds0] using hfl.symm : S_nat.sort (· ≤ ·) = [])
    simpa only [Finset.length_sort, List.length_nil] using hlen0
  refine ⟨⟨T, choice⟩, mem_sigma.2 ⟨mem_erase.2 ⟨hT_ne, mem_univ _⟩, mem_filter.2 ⟨?_, ?_, ?_⟩⟩, ?_,
    htoDecomp⟩
  · refine Fintype.mem_piFinset.2 fun a => ?_
    by_cases haT : a ∈ T
    · obtain ⟨⟨blk, hb⟩, _, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 haT)
      simp only [haT, ↓reduceIte, hchoice_eq blk hb]
      exact (hspec blk hb).2.1
    · have hnot : ¬ ∃ blk ∈ ds, blk.head? = some a.val := fun ⟨blk, hb, hhd⟩ => haT <|
        List.mem_toFinset.2 <| List.mem_map.2 ⟨⟨blk, hb⟩, List.mem_attach _ _, Fin.ext <| by
          simpa [mkHead, List.head?_eq_some_head (hblk_ne blk hb)] using hhd⟩
      simp [haT, choice, hnot]
  · intro a haT
    obtain ⟨⟨blk, hb⟩, _, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 haT)
    obtain ⟨y, hy, hle, hsp⟩ := (hspec blk hb).2.2
    have := hblk_lt_n blk hb y hy
    simp only [hchoice_eq blk hb, hsp]
    omega
  · rw [hT_sort, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [headsList, List.length_map, List.length_attach, List.getElem_map,
      List.getElem_attach] at hi hj ⊢
    obtain ⟨y, hy, hle, hsp⟩ := (hspec ds[i] (List.getElem_mem hi)).2.2
    have := hpw_rel i j hi hj hij y hy _ (List.head_mem (hblk_ne _ (List.getElem_mem hj)))
    simp only [hchoice_eq ds[i] (List.getElem_mem hi), hsp, mkHead] at hle ⊢
    omega
  · ext i
    rw [show i ∈ S ↔ i.val ∈ (toDecomp T choice).flatten by
        rw [htoDecomp, hfl, Finset.mem_sort]
        simp only [mem_map, Function.Embedding.coeFn_mk]
        exact ⟨fun hi => ⟨i, hi, rfl⟩, fun ⟨j, hj, hji⟩ => Fin.ext hji ▸ hj⟩,
      List.mem_flatten]
    simp only [toDecomp, blockToList, List.mem_map, Finset.mem_sort, mem_biUnion, mem_shiftBlock]
    exact ⟨fun ⟨a, haT, hia, him⟩ => ⟨_, ⟨a, haT, rfl⟩,
        List.mem_map.2 ⟨i.val - a.val, (Finset.mem_sort (· ≤ ·)).2 him, by omega⟩⟩,
      fun ⟨_, ⟨a, haT, rfl⟩, hm⟩ =>
        (List.mem_map.1 hm).elim fun u hu => ⟨a, haT, by omega,
          by simpa [show i.val - a.val = u by omega] using (Finset.mem_sort (· ≤ ·)).1 hu.1⟩⟩

private theorem sum_validDecomps_eq_sum_validBlockSigma {V D : Type*} [Fintype V]
    [Fintype D] (G : RotationMap V D) (σ : V → ℝ) {n : ℕ} (f : Finset (Fin n) → ℝ) :
    (∑ S ∈ univ.erase (∅ : Finset (Fin n)), f S *
        ((validDecomps ((S.map ⟨Fin.val, Fin.val_injective⟩).sort (· ≤ ·))).map fun ds =>
          (ds.map (centeredBlockBias G σ)).prod).sum) =
      ∑ x ∈ validBlockSigma n,
        (∏ a ∈ x.1, centeredBlockBias G σ ((x.2 a).sort (· ≤ ·))) *
          f (x.1.biUnion fun a => shiftBlock a (x.2 a)) := by
  let targetS (x : Σ _T : Finset (Fin n), Fin n → Finset ℕ) : Finset (Fin n) :=
    x.1.biUnion fun a => shiftBlock a (x.2 a)
  have hmaps_S : ∀ x ∈ validBlockSigma n, targetS x ∈ univ.erase (∅ : Finset (Fin n)) := by
    intro x hx
    obtain ⟨hT, hch⟩ := mem_sigma.1 hx
    obtain ⟨a₀, ha₀⟩ := ne_empty_iff_nonempty.1 (mem_erase.1 hT).1
    have h0 : 0 ∈ x.2 a₀ := by
      have := Fintype.mem_piFinset.1 (mem_filter.1 hch).1 a₀
      simp only [ha₀, ↓reduceIte, mem_filter] at this
      exact this.2.1
    exact mem_erase.2 ⟨(ne_empty_iff_nonempty.2 ⟨a₀,
      mem_biUnion.2 ⟨a₀, ha₀, (mem_shiftBlock a₀ (x.2 a₀) a₀).2 ⟨le_rfl, by simpa using h0⟩⟩⟩),
      mem_univ _⟩
  symm
  rw [← sum_fiberwise_of_maps_to hmaps_S]
  refine sum_congr rfl fun S hS => ?_
  rw [← List.sum_toFinset _ (validDecomps_nodup _), mul_sum]
  refine sum_nbij (fun x => toDecomp x.1 x.2) (fun x hx => ?_)
    (toDecomp_injOn.mono fun _ hx => (mem_filter.1 hx).1)
    (fun ds hds => ?_) (fun x hx => ?_)
  · obtain ⟨hxV, hxS⟩ := mem_filter.1 hx
    exact List.mem_toFinset.2 (hxS ▸ toDecomp_mem_validDecomps hxV)
  · obtain ⟨x, hxV, hxS, hxd⟩ :=
      exists_validBlockSigma_toDecomp (mem_erase.1 hS).1 (List.mem_toFinset.1 (mem_coe.1 hds))
    exact ⟨x, mem_coe.2 (mem_filter.2 ⟨hxV, hxS⟩), hxd⟩
  · rw [← (mem_filter.1 hx).2, mul_comm]
    congr 1
    simp only [toDecomp, blockToList, List.map_map, Function.comp_def]
    rw [← List.prod_toFinset _ (x.1.sort_nodup (· ≤ ·)),
      show (x.1.sort (· ≤ ·)).toFinset = x.1 by ext a; simp]
    exact prod_congr rfl fun a _ => by simp [centeredBlockBias, centeredChain_map_add]

/-- **Expander random walks fool low-degree `𝔽₂`-polynomials** (after [Cohen2026PolyPRG]; the
abstract of [Cohen2026PolyPRG] states `O(d ^ 2 * λ)` and the bound proved here is `256 * d * λ`):
for every `D`-regular multigraph `G : RotationMap V D` (`[Nonempty V] [Nonempty D]`) with
`G.spectralExpansion ≤ λ` and balanced vertex labeling `val : V → Bool`
(`𝔼 v, signVal (val v) = 0`), the length-`(n - 1)` random walk `expanderWalkDist G val n` fools
every degree-`≤ d` `ZMod 2`-polynomial `p` within error `256 * d * λ`, completely independent of the
walk length `n`. (Note that any 1-bit-per-step walk with `|D| ≥ 2` uses at least `n` seed bits.) -/
theorem expanderWalk_fools_lowDegree_polySign {V D : Type*} [Fintype V] [Nonempty V]
    [Fintype D] [Nonempty D] (G : RotationMap V D) {lam : ℝ} (hG : G.spectralExpansion ≤ lam)
    (val : V → Bool) (hbal : 𝔼 v : V, signVal (val v) = 0)
    {n d : ℕ} {p : BitString n → ZMod 2} (hp : p ∈ lowDegree (ZMod 2) (Fin n) d) :
    Fools (expanderWalkDist G val n) (256 * (d : ℝ) * lam) (polySign p) := by
  have hlam0 : 0 ≤ lam := G.spectralExpansion_nonneg.trans hG
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hp0 : p ∈ Submodule.span (ZMod 2) {(1 : BitString n → ZMod 2)} := by
      have hset : monomial (ZMod 2) '' {S : Finset (Fin n) | #S ≤ 0} = {1} := by
        ext f
        simp [monomial_empty]
      simpa [lowDegree, hset] using hp
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hp0
    have hpc : p = fun _ => c := funext fun x => by simpa using (congrFun hc x).symm
    subst hpc
    rw [Fools]
    have h1 : (∑ x : BitString n, (expanderWalkDist G val n x).toReal * polySign (fun _ => c) x) =
        (-1 : ℝ) ^ c.val := by
      simp only [polySign, ← sum_mul, Probability.PMF.sum_toReal, one_mul]
    rw [h1, show (𝔼 x : BitString n, polySign (fun _ => c) x) = (-1 : ℝ) ^ c.val by simp [polySign],
      sub_self, abs_zero]
    positivity
  by_cases hlarge : (1 / 128 : ℝ) < (d : ℝ) * lam
  · rw [Fools]
    have h1 : |∑ x : BitString n, (expanderWalkDist G val n x).toReal * polySign p x| ≤ 1 := by
      calc |∑ x : BitString n, (expanderWalkDist G val n x).toReal * polySign p x|
          ≤ ∑ x : BitString n, |(expanderWalkDist G val n x).toReal * polySign p x| :=
            abs_sum_le_sum_abs _ _
        _ = ∑ x : BitString n, (expanderWalkDist G val n x).toReal :=
            sum_congr rfl fun x _ => by
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_polySign, mul_one]
        _ = 1 := Probability.PMF.sum_toReal _
    have h2 : |𝔼 x : BitString n, polySign p x| ≤ 1 :=
      (abs_expect_le _ _).trans_eq <|
        (expect_congr rfl fun x _ => abs_polySign p x).trans (expect_const univ_nonempty 1)
    linarith [abs_sub (∑ x : BitString n, (expanderWalkDist G val n x).toReal * polySign p x)
      (𝔼 x : BitString n, polySign p x)]
  push Not at hlarge
  have hlam_small : 4 * lam ≤ 1 / 32 := by cast_nlinarith only [hd_pos, hlarge, hlam0]
  have hlam4 : 4 * lam < 1 := by linarith
  set α : ℝ := 4 * lam / (1 - 4 * lam)
  have hα0 : 0 ≤ α := div_nonneg (by positivity) (by linarith)
  have hα_le : α ≤ 8 * lam := (div_le_iff₀ (by linarith)).2 (by nlinarith)
  have h8dα : 8 * (d : ℝ) * α ≤ 1 / 2 := by nlinarith
  rw [Fools, sum_mul_eq_sum_fourierCoeff_mul_bias, ← add_sum_erase _ _ (mem_univ ∅), bias_empty,
    mul_one, fourierCoeff_empty, add_sub_cancel_left]
  let σ (v : V) : ℝ := signVal (val v)
  have hσ1 (v : V) : σ v ^ 2 = 1 := by dsimp only [σ]; cases val v <;> simp [signVal]
  simp_rw [bias_expanderWalkDist_eq_expect_walkChain, expect_walkChain_eq_sum_validDecomps G hbal]
  rw [sum_validDecomps_eq_sum_validBlockSigma G σ (fourierCoeff (polySign p)),
    ← expect_coinEvent_blocks_eq_sum_validBlockSigma
      (fun _ Δ => centeredBlockBias G σ (Δ.sort (· ≤ ·))) (fourierCoeff (polySign p))]
  refine (abs_expect_le _ _).trans ?_
  refine (expect_le_expect fun b _ => ?_).trans_eq
    (expect_const (univ_nonempty : (univ : Finset (BitString n)).Nonempty) (256 * (d : ℝ) * lam))
  let C (a : Fin n) : Finset (Finset ℕ) :=
    (range n).powerset.filter fun Δ => 0 ∈ Δ ∧ 2 ≤ #Δ ∧ coinEvent b a.val (blockSpan Δ)
  let coeff (_ : Fin n) (Δ : Finset ℕ) : ℝ :=
    (2 : ℝ) ^ (blockSpan Δ + 1) * centeredBlockBias G σ (Δ.sort (· ≤ ·))
  have hcoeff_sum (a : Fin n) : ∑ Δ ∈ C a, |coeff a Δ| ≤ α := by
    have hpt (Δ : Finset ℕ) (_ : Δ ∈ C a) :
        |coeff a Δ| = (2 : ℝ) ^ (blockSpan Δ + 1) * |centeredBlockBias G σ (Δ.sort (· ≤ ·))| := by
      simp only [coeff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ _)]
    rw [sum_congr rfl hpt]
    exact sum_abs_rescaled_blocks_le G hσ1 hG hlam4 b a
  calc |∑ r ∈ Icc 1 n, ∑ T ∈ (univ : Finset (Fin n)).powersetCard r,
          ∑ choice ∈ Fintype.piFinset (fun a : Fin n => if a ∈ T then C a else {∅}),
            (∏ a ∈ T, coeff a (choice a)) *
              fourierCoeff (polySign p) (T.biUnion fun a => shiftBlock a (choice a))|
      ≤ ∑ r ∈ Icc 1 n, |∑ T ∈ (univ : Finset (Fin n)).powersetCard r,
          ∑ choice ∈ Fintype.piFinset (fun a : Fin n => if a ∈ T then C a else {∅}),
            (∏ a ∈ T, coeff a (choice a)) *
              fourierCoeff (polySign p) (T.biUnion fun a => shiftBlock a (choice a))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Icc 1 n, (8 * (d : ℝ) * α) ^ r := sum_le_sum fun r hr =>
        abs_sum_blocks_fixed_coins_le hp b C
          (fun a Δ hΔ => ⟨(mem_filter.1 hΔ).2.1, (mem_filter.1 hΔ).2.2.2⟩)
          coeff hα0 hcoeff_sum r (mem_Icc.1 hr).1
    _ ≤ 2 * (8 * (d : ℝ) * α) :=
        (sum_Icc_one_pow_le_div (by positivity) (by linarith) n).trans
          ((div_le_iff₀ (by linarith)).2 (by nlinarith [show 0 ≤ 8 * (d : ℝ) * α by positivity]))
    _ ≤ 256 * (d : ℝ) * lam := by nlinarith

/-- **`O(d ^ 2 * λ)` form of the expander-walk fooling theorem** ([Cohen2026PolyPRG]):
direct corollary of `expanderWalk_fools_lowDegree_polySign` for `1 ≤ d`. -/
theorem expanderWalk_fools_lowDegree_polySign_sq {V D : Type*} [Fintype V] [Nonempty V]
    [Fintype D] [Nonempty D] (G : RotationMap V D) {lam : ℝ} (hG : G.spectralExpansion ≤ lam)
    (val : V → Bool) (hbal : 𝔼 v : V, signVal (val v) = 0)
    {n d : ℕ} (hd : 1 ≤ d) {p : BitString n → ZMod 2} (hp : p ∈ lowDegree (ZMod 2) (Fin n) d) :
    Fools (expanderWalkDist G val n) (256 * (d : ℝ) ^ 2 * lam) (polySign p) := by
  have hlam0 : 0 ≤ lam := G.spectralExpansion_nonneg.trans hG
  have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by cast_nlinarith only [hd]
  refine (expanderWalk_fools_lowDegree_polySign G hG val hbal hp).mono ?_
  nlinarith

/-- **`{0, 1}`-valued acceptance probability form of expander-walk fooling**:
for every `p ∈ lowDegree (ZMod 2) (Fin n) d`, `expanderWalkDist G val n` fools
`fun x => bitVal ℝ (decide (p x = 1))` within `128 * d * lam`. -/
theorem expanderWalk_fools_lowDegree_bitVal {V D : Type*} [Fintype V] [Nonempty V]
    [Fintype D] [Nonempty D] (G : RotationMap V D) {lam : ℝ} (hG : G.spectralExpansion ≤ lam)
    (val : V → Bool) (hbal : 𝔼 v : V, signVal (val v) = 0)
    {n d : ℕ} {p : BitString n → ZMod 2} (hp : p ∈ lowDegree (ZMod 2) (Fin n) d) :
    Fools (expanderWalkDist G val n) (128 * (d : ℝ) * lam)
      (fun x => bitVal ℝ (decide (p x = 1))) := by
  have h := expanderWalk_fools_lowDegree_polySign G hG val hbal hp
  rw [Fools] at h ⊢
  have hrel (x : BitString n) :
      bitVal ℝ (decide (p x = 1)) = (1 - polySign p x) / 2 := by
    have hlt : (p x).val < 2 := ZMod.val_lt (p x)
    rcases (by omega : (p x).val = 0 ∨ (p x).val = 1) with h0 | h1
    · have hp0 : p x = 0 := ZMod.val_injective 2 (by simpa using h0)
      simp [polySign, bitVal, hp0]
    · have hp1 : p x = 1 := ZMod.val_injective 2 (by simpa [ZMod.val_one] using h1)
      simp only [polySign, bitVal, hp1, decide_true, ↓reduceIte, ZMod.val_one]
      norm_num
  simp_rw [hrel]
  have hsum : (∑ x : BitString n, (expanderWalkDist G val n x).toReal * ((1 - polySign p x) / 2)) =
      (1 - ∑ x : BitString n, (expanderWalkDist G val n x).toReal * polySign p x) / 2 := by
    simp_rw [← mul_div_assoc, ← sum_div, mul_sub, mul_one, sum_sub_distrib,
      Probability.PMF.sum_toReal]
  have hexp : (𝔼 x : BitString n, (1 - polySign p x) / 2) =
      (1 - 𝔼 x : BitString n, polySign p x) / 2 := by
    simp_rw [div_eq_inv_mul, ← mul_expect, expect_sub_distrib,
      expect_const (univ_nonempty : (univ : Finset (BitString n)).Nonempty)]
  rw [hsum, hexp, show (1 - ∑ x, (expanderWalkDist G val n x).toReal * polySign p x) / 2 -
      (1 - 𝔼 x, polySign p x) / 2 =
      -(∑ x, (expanderWalkDist G val n x).toReal * polySign p x - 𝔼 x, polySign p x) / 2 by ring,
    abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num]
  linarith

/-! ### 7. Explicit balanced-label expander instantiation (`shearTranslation`) -/

/-- Balanced vertex labeling on `ZMod 2 × ZMod 2` for `(shearTranslation 2).lazy.pow t`. -/
@[expose] def shearTranslationBalancedLabel (v : ZMod 2 × ZMod 2) : Bool :=
  decide (v.1 = 1)

theorem expect_signVal_shearTranslationBalancedLabel :
    𝔼 v : ZMod 2 × ZMod 2, signVal (shearTranslationBalancedLabel v) = 0 := by
  rw [Fintype.expect_eq_sum_div_card]
  have hsum : (∑ v : ZMod 2 × ZMod 2, signVal (shearTranslationBalancedLabel v)) = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [shearTranslationBalancedLabel, signVal]
    rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide]
    simp only [sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    norm_num
  rw [hsum, zero_div]

/-- **Non-vacuity instance for `expanderWalk_fools_lowDegree_polySign`**: for every degree `d`,
walk length `n`, and target error `ε > 0`, powering the `4`-vertex lazy shear-translation graph
`(shearTranslation 2).lazy` by `t = ⌈8192 * log (256 * d / ε + 1)⌉` satisfies the hypotheses of
`expanderWalk_fools_lowDegree_polySign` with error `≤ ε` (`t` independent of `n`). Because this
powered `4`-vertex graph has degree `16 ^ t` (`4 * t` seed bits per output bit, `t ≥ 39812` for
`d ≥ 1` and `ε < 2`; dominated on `4` vertices by `K₄` with self-loops) and any 1-bit-per-step walk
with `|D| ≥ 2` uses at least `n` seed bits, this theorem serves only as a concrete
hypothesis-satisfiability witness rather than a seed-saving PRG. -/
theorem shearTranslationWalk_fools_lowDegree (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let t : ℕ := Nat.ceil (8192 * Real.log (256 * (d : ℝ) / ε + 1))
    ∀ (n : ℕ) (p : BitString n → ZMod 2), p ∈ lowDegree (ZMod 2) (Fin n) d →
      Fools (expanderWalkDist ((shearTranslation 2).lazy.pow t) shearTranslationBalancedLabel n)
        ε (polySign p) := by
  intro t n p hp
  have hlam_base : (shearTranslation 2).lazy.spectralExpansion ≤ 1 - 1 / 8192 :=
    spectralExpansion_lazy_shearTranslation_le 2
  have hlam_pow : ((shearTranslation 2).lazy.pow t).spectralExpansion ≤ (1 - 1 / 8192) ^ t :=
    (spectralExpansion_pow_le _ t).trans
      (pow_le_pow_left₀ (shearTranslation 2).lazy.spectralExpansion_nonneg hlam_base t)
  refine (expanderWalk_fools_lowDegree_polySign _ hlam_pow shearTranslationBalancedLabel
    expect_signVal_shearTranslationBalancedLabel hp).mono ?_
  have hexp_base : (1 - 1 / 8192 : ℝ) ≤ Real.exp (-(1 / 8192 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 8192 : ℝ))]
  have hpow_exp : (1 - 1 / 8192 : ℝ) ^ t ≤ Real.exp (-(t : ℝ) / 8192) := by
    calc (1 - 1 / 8192 : ℝ) ^ t
        ≤ (Real.exp (-(1 / 8192 : ℝ))) ^ t :=
          pow_le_pow_left₀ (by norm_num) hexp_base t
      _ = Real.exp (-(t : ℝ) / 8192) := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have ht_ge : 8192 * Real.log (256 * (d : ℝ) / ε + 1) ≤ (t : ℝ) := Nat.le_ceil _
  have harg_pos : 0 < 256 * (d : ℝ) / ε + 1 := by positivity
  have hexp_le : Real.exp (-(t : ℝ) / 8192) ≤ (256 * (d : ℝ) / ε + 1)⁻¹ := by
    rw [← Real.exp_log harg_pos, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by linarith)
  calc 256 * (d : ℝ) * (1 - 1 / 8192) ^ t
      ≤ 256 * (d : ℝ) * (256 * (d : ℝ) / ε + 1)⁻¹ :=
        mul_le_mul_of_nonneg_left (hpow_exp.trans hexp_le) (by positivity)
    _ = 256 * (d : ℝ) / (256 * (d : ℝ) / ε + 1) := (div_eq_mul_inv _ _).symm
    _ ≤ ε := by
        rw [div_le_iff₀ harg_pos]
        have : ε * (256 * (d : ℝ) / ε + 1) = 256 * (d : ℝ) + ε := by
          field_simp [hε.ne']
        linarith

end Cslib.Probability.CohenPolyPRG
