/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Defs
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear 2-Query Weak Locally Decodable Code Lower Bound and Hypercube Isoperimetry

This module establishes the weighted edge-isoperimetric inequality on the Boolean hypercube,
proves the exponential blocklength lower bound `2 ^ (δ * k) ≤ n` for linear 2-query weak locally
decodable codes over `ZMod 2`, and provides general combinatorial helpers for bounded-degree
matchings and balanced cuts.

## Provenance

The combinatorial lower bound `2 ^ (δ * k) ≤ n` under the average matching-size premise
(`IsLinearWeakLDC`) is Lemma 3.3 of Goldreich, Karloff, Schulman, and Trevisan (2002/2006), whose
§3.3 already uses multiplicities and sums of minima across hypercube edges. The formal proof here
bounds that weighted edge sum by a real-weight Boolean-hypercube entropy / edge-isoperimetric
inequality (`weighted_hypercube_edge_isoperimetric`). By contrast, Ben-Aroya, Regev, and de Wolf
(2008, §6) prove the general (not necessarily linear) 2-query LDC bound via matrix
hypercontractivity.

## Main definitions

* `Cslib.Code.IsUniformHypergraph`: `q`-uniformity predicate for a finite hypergraph.
* `Cslib.Code.IsHypergraphMatching`: pairwise-disjointness predicate for a hypergraph.
* `Cslib.Code.IsLinearWeakLDC`: linear `(q, δ)`-weak locally decodable code over `ZMod 2`.

## Main results

* `Cslib.Code.exists_matching_of_maxDeg_le`: every simple graph of maximum vertex degree
  at most `Δ` contains a matching of size at least `|E| / (2 * Δ)`.
* `Cslib.Code.exists_balanced_cut_ge`: every symmetric real weight matrix on `Fin k`
  admits a balanced cut `L ⊆ Fin k` (`k / 2 ≤ L.card`) capturing at least `1 / 4` of the total
  off-diagonal weight.
* `Cslib.Code.weighted_hypercube_edge_isoperimetric`: weighted edge-isoperimetric
  inequality on `(Fin k → ZMod 2)` for arbitrary nonnegative real vertex weights.
* `Cslib.Code.linear_two_wldc_lower_bound`: every linear `(2, δ)`-weak locally decodable
  code over `ZMod 2` (`n ≥ 1`, `δ ≥ 0`) satisfies `2 ^ (δ * k) ≤ n`.
* `Cslib.Code.linear_wldc_disjoint_edges`: distinct message coordinates of a linear weak
  locally decodable code cannot share a decoding hyperedge.
-/

public section

namespace Cslib.Code

open Finset
open scoped BigOperators

section HypergraphDefinitions

/-- A finite hypergraph `H` is `q`-uniform if every hyperedge in `H` has cardinality `q`. -/
def IsUniformHypergraph {α : Type*} (q : ℕ) (H : Finset (Finset α)) : Prop :=
  ∀ e ∈ H, e.card = q

/-- A finite hypergraph `H` is a matching if its distinct hyperedges are pairwise disjoint. -/
def IsHypergraphMatching {α : Type*} (H : Finset (Finset α)) : Prop :=
  Set.Pairwise (H : Set (Finset α)) Disjoint

/-- Two hyperedges in a matching that share a vertex must be equal. -/
theorem IsHypergraphMatching.eq_of_mem_mem {α : Type*} {H : Finset (Finset α)}
    (hM : IsHypergraphMatching H) {e₁ e₂ : Finset α} (h₁ : e₁ ∈ H) (h₂ : e₂ ∈ H)
    {v : α} (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) : e₁ = e₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (hM h₁ h₂ hne) hv₁ hv₂

/-- A linear map `C : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)` is a linear `(q, δ)`-weak
locally decodable code if there exist `q`-uniform matchings `H i` on `Fin n` with total size at
least `δ * n * k` such that every hyperedge `e ∈ H i` linearly decodes message bit `i`. -/
def IsLinearWeakLDC {k n : ℕ} (C : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (q : ℕ) (δ : ℝ) : Prop :=
  ∃ H : Fin k → Finset (Finset (Fin n)),
    (∀ i, IsUniformHypergraph q (H i)) ∧
    (∀ i, IsHypergraphMatching (H i)) ∧
    δ * (n : ℝ) * (k : ℝ) ≤ (∑ i : Fin k, (H i).card : ℝ) ∧
    ∀ i : Fin k, ∀ e ∈ H i, ∀ b : Fin k → ZMod 2, ∑ v ∈ e, C b v = b i

end HypergraphDefinitions

section CombinatorialHelpers

/-- Every `2`-uniform hypergraph (simple graph) `E` with maximum vertex degree at most `Δ`
contains a matching `M ⊆ E` with `E.card ≤ 2 * Δ * M.card`. -/
theorem exists_matching_of_maxDeg_le {α : Type*} [DecidableEq α]
    (E : Finset (Finset α)) (hu : IsUniformHypergraph 2 E) {Δ : ℕ}
    (hdeg : ∀ v : α, (E.filter (v ∈ ·)).card ≤ Δ) :
    ∃ M ⊆ E, IsHypergraphMatching M ∧ E.card ≤ 2 * Δ * M.card := by
  classical
  let matchings : Finset (Finset (Finset α)) := E.powerset.filter IsHypergraphMatching
  have hne : matchings.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun _ h => absurd h (Finset.notMem_empty _)⟩⟩
  obtain ⟨M, hMmem, hMmax⟩ := matchings.exists_max_image Finset.card hne
  obtain ⟨hMsub, hMmatch⟩ := Finset.mem_filter.mp hMmem
  rw [Finset.mem_powerset] at hMsub
  refine ⟨M, hMsub, hMmatch, ?_⟩
  have hcov : E ⊆ M.biUnion fun m => m.biUnion fun v => E.filter (v ∈ ·) := by
    intro e he
    by_contra hnot
    have hdisj_all : ∀ m ∈ M, Disjoint e m := by
      intro m hm
      rw [Finset.disjoint_left]
      intro v hve hvm
      exact hnot (Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_biUnion.mpr ⟨v, hvm,
        Finset.mem_filter.mpr ⟨he, hve⟩⟩⟩)
    have henot : e ∉ M := by
      intro heM
      have hd := hdisj_all e heM
      rw [disjoint_self, Finset.bot_eq_empty] at hd
      have hc := hu e he
      rw [hd, Finset.card_empty] at hc
      omega
    have hins_match : IsHypergraphMatching (insert e M) := by
      intro a ha b hb hne_ab
      rcases Finset.mem_insert.mp ha with rfl | haM <;>
        rcases Finset.mem_insert.mp hb with rfl | hbM
      · exact absurd rfl hne_ab
      · exact hdisj_all b hbM
      · exact (hdisj_all a haM).symm
      · exact hMmatch haM hbM hne_ab
    have hins_mem : insert e M ∈ matchings := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset he hMsub), hins_match⟩
    have hle := hMmax (insert e M) hins_mem
    rw [Finset.card_insert_of_notMem henot] at hle
    omega
  calc E.card
      ≤ (M.biUnion fun m => m.biUnion fun v => E.filter (v ∈ ·)).card := Finset.card_le_card hcov
    _ ≤ ∑ m ∈ M, (m.biUnion fun v => E.filter (v ∈ ·)).card := Finset.card_biUnion_le
    _ ≤ ∑ m ∈ M, ∑ v ∈ m, (E.filter (v ∈ ·)).card :=
        Finset.sum_le_sum fun m _ => Finset.card_biUnion_le
    _ ≤ ∑ m ∈ M, ∑ _v ∈ m, Δ :=
        Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun v _ => hdeg v
    _ = ∑ m ∈ M, 2 * Δ := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.sum_const, smul_eq_mul, hu m (hMsub hm)]
    _ = 2 * Δ * M.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- For any symmetric real weight matrix `W : Fin k → Fin k → ℝ`, there exists a cut
`L ⊆ Fin k` with `k / 2 ≤ L.card` capturing at least `1 / 4` of the total off-diagonal weight. -/
theorem exists_balanced_cut_ge {k : ℕ} (W : Fin k → Fin k → ℝ)
    (hWsym : ∀ i j, W i j = W j i) :
    ∃ L : Finset (Fin k),
      k / 2 ≤ L.card ∧
      (1 / 4 : ℝ) * (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, W i j) ≤
        ∑ i ∈ L, ∑ j ∈ Finset.univ \ L, W i j := by
  let f (L : Finset (Fin k)) : ℝ := ∑ i ∈ L, ∑ j ∈ Finset.univ \ L, W i j
  have hfsym (L : Finset (Fin k)) : f (Finset.univ \ L) = f L := by
    dsimp only [f]
    have hcompl : Finset.univ \ (Finset.univ \ L) = L := by ext i; simp
    rw [hcompl, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hWsym j i
  have hind (i j : Fin k) (hij : i ≠ j) :
      (𝔼 L : Finset (Fin k), if i ∈ L ∧ j ∉ L then (1 : ℝ) else 0) = 1 / 4 := by
    let e : Finset (Fin k) ≃ (Fin k → Bool) :=
      { toFun := fun L t => decide (t ∈ L)
        invFun := fun g => Finset.univ.filter (fun t => g t = true)
        left_inv := fun L => by ext t; simp
        right_inv := fun g => by funext t; simp }
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, ← Equiv.sum_comp e.symm]
    have hcard : (Fintype.card (Finset (Fin k)) : ℝ) = (Fintype.card (Fin k → Bool) : ℝ) := by
      exact_mod_cast Fintype.card_congr e
    rw [hcard]
    have hcond (g : Fin k → Bool) :
        (if i ∈ e.symm g ∧ j ∉ e.symm g then (1 : ℝ) else 0) =
        (if g i = true then (1 : ℝ) else 0) * (if g j = false then (1 : ℝ) else 0) := by
      simp only [e, Equiv.coe_fn_symm_mk, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.not_eq_true]
      split_ifs <;> simp_all
    simp_rw [hcond]
    let S : Finset (Fin k) := {i, j}
    let e2 : (Fin k → Bool) ≃ (Bool × Bool) × ({t : Fin k // t ∉ S} → Bool) :=
      { toFun := fun g => ((g i, g j), fun t => g t.val)
        invFun := fun p t =>
          if ht : t = i then p.1.1 else if ht2 : t = j then p.1.2
          else p.2 ⟨t, by simp [S, ht, ht2]⟩
        left_inv := fun g => by
          funext t
          by_cases h1 : t = i
          · subst h1; simp
          · by_cases h2 : t = j
            · subst h2; simp [h1]
            · simp [h1, h2]
        right_inv := fun p => by
          rcases p with ⟨⟨a, b⟩, g⟩
          refine Prod.ext (Prod.ext (by simp) (by simp [hij.symm])) ?_
          funext ⟨t, ht⟩
          have h1 : t ≠ i := fun h => ht (by simp [S, h])
          have h2 : t ≠ j := fun h => ht (by simp [S, h])
          simp [h1, h2] }
    rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hval (a b : Bool) (g : {t : Fin k // t ∉ S} → Bool) :
        (if e2.symm ((a, b), g) i = true then (1 : ℝ) else 0) *
        (if e2.symm ((a, b), g) j = false then (1 : ℝ) else 0) =
        (if a = true then (1 : ℝ) else 0) * (if b = false then (1 : ℝ) else 0) := by
      simp [e2, hij.symm]
    simp_rw [hval, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, mul_zero, add_zero,
      zero_add, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcardS : S.card = 2 := Finset.card_pair hij
    have hcard_compl : Fintype.card {t : Fin k // t ∉ S} = k - 2 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hcardS]
    have hk2 : 2 ≤ k := by
      have : S.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ S
      simpa [hcardS] using this
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hcard_compl, Nat.cast_pow,
      Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 2) * 4 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel hk2]
    rw [hpow]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k - 2) := by positivity
    field_simp [hpos.ne']
  have hexp :
      (𝔼 L : Finset (Fin k), f L) =
        (1 / 4 : ℝ) * (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, W i j) := by
    have hf_eq (L : Finset (Fin k)) :
        f L = ∑ i : Fin k, ∑ j : Fin k, W i j * (if i ∈ L ∧ j ∉ L then (1 : ℝ) else 0) := by
      dsimp only [f]
      have hrhs :
          (∑ i : Fin k, ∑ j : Fin k, W i j * (if i ∈ L ∧ j ∉ L then (1 : ℝ) else 0)) =
          ∑ i : Fin k, if i ∈ L then ∑ j : Fin k, if j ∉ L then W i j else 0 else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ L
        · simp only [hi, true_and, ↓reduceIte]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        · simp only [hi, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      rw [hrhs, ← Finset.sum_filter]
      have hL : Finset.univ.filter (fun i => i ∈ L) = L := by ext i; simp
      rw [hL]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
      have hR : Finset.univ.filter (fun j => j ∉ L) = Finset.univ \ L := by ext j; simp
      rw [hR]
    simp_rw [hf_eq]
    rw [Finset.expect_sum_comm]
    simp_rw [Finset.expect_sum_comm, ← Finset.mul_expect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hzero : (𝔼 L : Finset (Fin k), if i ∈ L ∧ i ∉ L then (1 : ℝ) else 0) = 0 := by simp
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hzero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hind i j (Finset.mem_erase.mp hj).1.symm]
    ring
  obtain ⟨L₀, -, hL₀max⟩ := (Finset.univ : Finset (Finset (Fin k))).exists_max_image f
    Finset.univ_nonempty
  have hL₀ge : (1 / 4 : ℝ) * (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, W i j) ≤ f L₀ := by
    rw [← hexp]
    exact (Finset.expect_le_expect fun L _ => hL₀max L (Finset.mem_univ L)).trans_eq
      (Finset.expect_const Finset.univ_nonempty _)
  by_cases hcard : k / 2 ≤ L₀.card
  · exact ⟨L₀, hcard, hL₀ge⟩
  · refine ⟨Finset.univ \ L₀, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    · change _ ≤ f (Finset.univ \ L₀)
      rwa [hfsym L₀]

end CombinatorialHelpers

section HypercubeIsoperimetry

/-- Elementary entropy inequality: for `a, b ≥ 0`,
`2 * min a b * log 2 + a * log a + b * log b ≤ (a + b) * log (a + b)`. -/
private theorem two_mul_min_mul_log_two_add_mul_log_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * min a b * Real.log 2 + a * Real.log a + b * Real.log b ≤ (a + b) * Real.log (a + b) := by
  have hsym : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      2 * x * Real.log 2 + x * Real.log x + y * Real.log y ≤ (x + y) * Real.log (x + y) := by
    intro x y hx hxy
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · simp
    have hs : 0 < x + y := by linarith
    set t : ℝ := x / (x + y)
    have ht_pos : 0 < t := div_pos hxpos hs
    have ht_le : t ≤ 1 / 2 := by
      dsimp only [t]
      rw [div_le_iff₀ hs]
      linarith
    have h1mt : 1 - t = y / (x + y) := by
      dsimp only [t]
      field_simp [hs.ne']
      ring
    have hconv1 : t * Real.log t ≤ -t * Real.log 2 := by
      have h := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
        (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
        (by linarith : (0 : ℝ) ≤ 1 - 2 * t) (by linarith : (0 : ℝ) ≤ 2 * t) (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.log_zero,
        Real.log_div one_ne_zero two_ne_zero,
        Real.log_one, zero_sub] at h
      have heq1 : 2 * t * (1 / 2 : ℝ) = t := by ring
      rw [heq1] at h
      linarith
    have hconv2 : (1 - t) * Real.log (1 - t) ≤ -t * Real.log 2 := by
      have h := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr (zero_le_one : (0 : ℝ) ≤ 1))
        (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
        (by linarith : (0 : ℝ) ≤ 1 - 2 * t) (by linarith : (0 : ℝ) ≤ 2 * t) (by ring)
      simp only [smul_eq_mul, mul_one, Real.log_one, mul_zero, zero_add,
        Real.log_div one_ne_zero two_ne_zero, zero_sub] at h
      have heq1 : (1 - 2 * t) + 2 * t * (1 / 2 : ℝ) = 1 - t := by ring
      rw [heq1] at h
      linarith
    have hsum_t : 2 * t * Real.log 2 + t * Real.log t + (1 - t) * Real.log (1 - t) ≤ 0 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_t hs.le
    rw [mul_zero] at hmul
    have hypos : 0 < y := lt_of_lt_of_le hxpos hxy
    have hlogx : Real.log t = Real.log x - Real.log (x + y) := Real.log_div hxpos.ne' hs.ne'
    have hlogy : Real.log (1 - t) = Real.log y - Real.log (x + y) := by
      rw [h1mt, Real.log_div hypos.ne' hs.ne']
    have htx : (x + y) * t = x := mul_div_cancel₀ x hs.ne'
    have hty : (x + y) * (1 - t) = y := by rw [h1mt]; exact mul_div_cancel₀ y hs.ne'
    have hexpand :
        (x + y) * (2 * t * Real.log 2 + t * Real.log t + (1 - t) * Real.log (1 - t)) =
        2 * x * Real.log 2 + x * Real.log x + y * Real.log y - (x + y) * Real.log (x + y) := by
      rw [hlogx, hlogy]
      calc (x + y) * (2 * t * Real.log 2 + t * (Real.log x - Real.log (x + y)) +
              (1 - t) * (Real.log y - Real.log (x + y)))
          = 2 * ((x + y) * t) * Real.log 2 + ((x + y) * t) * (Real.log x - Real.log (x + y)) +
              ((x + y) * (1 - t)) * (Real.log y - Real.log (x + y)) := by ring
        _ = 2 * x * Real.log 2 + x * (Real.log x - Real.log (x + y)) +
              y * (Real.log y - Real.log (x + y)) := by rw [htx, hty]
        _ = _ := by ring
    linarith
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]; exact hsym a b ha hab
  · rw [min_eq_right hba, add_comm a b]
    linarith [hsym b a hb hba]

/-- Weighted hypercube edge-isoperimetric inequality: for any nonnegative real vertex weight
function `w : (Fin k → ZMod 2) → ℝ`,
`2 * log 2 * ∑_i ∑_{x_i = 0} min(w(x), w(x ⊕ e_i)) ≤ (∑ w) log (∑ w) - ∑ w(x) log w(x)`. -/
theorem weighted_hypercube_edge_isoperimetric :
    ∀ (k : ℕ) (w : (Fin k → ZMod 2) → ℝ), (∀ x, 0 ≤ w x) →
      2 * Real.log 2 *
        (∑ i : Fin k, ∑ x ∈ Finset.univ.filter (fun x : Fin k → ZMod 2 => x i = 0),
          min (w x) (w (Function.update x i 1))) ≤
        (∑ x : Fin k → ZMod 2, w x) * Real.log (∑ x : Fin k → ZMod 2, w x) -
          ∑ x : Fin k → ZMod 2, w x * Real.log (w x) := by
  intro k
  induction k with
  | zero =>
    intro w _
    simp [Finset.univ_unique]
  | succ k ih =>
    intro w hw
    let w₀ : (Fin k → ZMod 2) → ℝ := fun y => w (Fin.cons 0 y)
    let w₁ : (Fin k → ZMod 2) → ℝ := fun y => w (Fin.cons 1 y)
    have hw₀ : ∀ y, 0 ≤ w₀ y := fun y => hw _
    have hw₁ : ∀ y, 0 ≤ w₁ y := fun y => hw _
    let eSplit : (Fin (k + 1) → ZMod 2) ≃ ZMod 2 × (Fin k → ZMod 2) :=
      { toFun := fun x => (x 0, fun j => x j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun x => by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, y⟩ => by
          refine Prod.ext (by simp) ?_
          funext j; simp }
    have hsum_zmod2 (f : ZMod 2 → ℝ) : ∑ a : ZMod 2, f a = f 0 + f 1 := by
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
        Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    have hsum_split (f : (Fin (k + 1) → ZMod 2) → ℝ) :
        ∑ x : Fin (k + 1) → ZMod 2, f x =
          (∑ y : Fin k → ZMod 2, f (Fin.cons 0 y)) + ∑ y : Fin k → ZMod 2, f (Fin.cons 1 y) := by
      rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type, hsum_zmod2]
      rfl
    have hcoord0 :
        ∑ x ∈ Finset.univ.filter (fun x : Fin (k + 1) → ZMod 2 => x 0 = 0),
          min (w x) (w (Function.update x 0 1)) =
        ∑ y : Fin k → ZMod 2, min (w₀ y) (w₁ y) := by
      rw [Finset.sum_filter, hsum_split]
      have h1 : ∑ y : Fin k → ZMod 2,
          (if (Fin.cons (α := fun _ => ZMod 2) (0 : ZMod 2) y) 0 = 0 then
            min (w (Fin.cons 0 y)) (w (Function.update (Fin.cons 0 y) 0 1)) else 0) =
          ∑ y : Fin k → ZMod 2, min (w₀ y) (w₁ y) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [Fin.cons_zero, ↓reduceIte, w₀, w₁]
        congr 2
        funext i
        refine Fin.cases ?_ ?_ i <;> simp
      have h2 : ∑ y : Fin k → ZMod 2,
          (if (Fin.cons (α := fun _ => ZMod 2) (1 : ZMod 2) y) 0 = 0 then
            min (w (Fin.cons 1 y)) (w (Function.update (Fin.cons 1 y) 0 1)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        have hne : (1 : ZMod 2) ≠ 0 := by decide
        simp [hne]
      rw [h1, h2, add_zero]
    have hcoord_succ (j : Fin k) :
        ∑ x ∈ Finset.univ.filter (fun x : Fin (k + 1) → ZMod 2 => x j.succ = 0),
          min (w x) (w (Function.update x j.succ 1)) =
        (∑ y ∈ Finset.univ.filter (fun y : Fin k → ZMod 2 => y j = 0),
          min (w₀ y) (w₀ (Function.update y j 1))) +
        (∑ y ∈ Finset.univ.filter (fun y : Fin k → ZMod 2 => y j = 0),
          min (w₁ y) (w₁ (Function.update y j 1))) := by
      rw [Finset.sum_filter, hsum_split, Finset.sum_filter, Finset.sum_filter]
      congr 1
      · refine Finset.sum_congr rfl fun y _ => ?_
        simp only [Fin.cons_succ, w₀]
        split_ifs
        · congr 2
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [(Fin.succ_ne_zero j).symm]
          · intro t; by_cases htj : t = j <;> simp [htj]
        · rfl
      · refine Finset.sum_congr rfl fun y _ => ?_
        simp only [Fin.cons_succ, w₁]
        split_ifs
        · congr 2
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [(Fin.succ_ne_zero j).symm]
          · intro t; by_cases htj : t = j <;> simp [htj]
        · rfl
    have hmin_sum : ∑ y : Fin k → ZMod 2, min (w₀ y) (w₁ y) ≤
        min (∑ y : Fin k → ZMod 2, w₀ y) (∑ y : Fin k → ZMod 2, w₁ y) :=
      le_min (Finset.sum_le_sum fun y _ => min_le_left _ _)
        (Finset.sum_le_sum fun y _ => min_le_right _ _)
    have hih0 := ih w₀ hw₀
    have hih1 := ih w₁ hw₁
    have hstep := two_mul_min_mul_log_two_add_mul_log_le
      (Finset.sum_nonneg (s := (Finset.univ : Finset (Fin k → ZMod 2))) fun y _ => hw₀ y)
      (Finset.sum_nonneg (s := (Finset.univ : Finset (Fin k → ZMod 2))) fun y _ => hw₁ y)
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rw [Fin.sum_univ_succ, hcoord0]
    simp_rw [hcoord_succ]
    rw [Finset.sum_add_distrib, mul_add, mul_add, hsum_split w,
      hsum_split (fun x => w x * Real.log (w x))]
    have h0_le : 2 * Real.log 2 * (∑ y : Fin k → ZMod 2, min (w₀ y) (w₁ y)) ≤
        2 * min (∑ y : Fin k → ZMod 2, w₀ y) (∑ y : Fin k → ZMod 2, w₁ y) * Real.log 2 := by
      have hmul := mul_le_mul_of_nonneg_left hmin_sum (by positivity : 0 ≤ 2 * Real.log 2)
      linarith
    dsimp only [w₀, w₁] at h0_le hih0 hih1 hstep ⊢
    linarith

/-- Exponential blocklength lower bound for linear 2-query weak locally decodable codes:
every linear `(2, δ)`-weak locally decodable code
`C : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)` (`n ≥ 1`, `δ ≥ 0`) satisfies
`2 ^ (δ * k) ≤ n`. -/
theorem linear_two_wldc_lower_bound {k n : ℕ}
    (C : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) {δ : ℝ}
    (hn : 1 ≤ n) (hδ : 0 ≤ δ) (hC : IsLinearWeakLDC C 2 δ) :
    (2 : ℝ) ^ (δ * (k : ℝ)) ≤ (n : ℝ) := by
  obtain ⟨H, hu, hm, htot, hdec⟩ := hC
  let col : Fin n → Fin k → ZMod 2 := fun v i => C (Pi.single i 1) v
  let wNat : (Fin k → ZMod 2) → ℕ := fun x => (Finset.univ.filter fun v : Fin n => col v = x).card
  let w : (Fin k → ZMod 2) → ℝ := fun x => (wNat x : ℝ)
  have hsum_w : ∑ x : Fin k → ZMod 2, w x = (n : ℝ) := by
    have hnat : ∑ x : Fin k → ZMod 2, wNat x = n := by
      dsimp only [wNat]
      rw [← Finset.card_biUnion]
      · have hunion : (Finset.univ.biUnion fun x : Fin k → ZMod 2 =>
            Finset.univ.filter fun v : Fin n => col v = x) = Finset.univ := by
          ext v; simp
        rw [hunion, Finset.card_univ, Fintype.card_fin]
      · intro x _ y _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro v hvx hvy
        exact hne ((Finset.mem_filter.mp hvx).2.symm.trans (Finset.mem_filter.mp hvy).2)
    dsimp only [w]
    exact_mod_cast hnat
  have hcard_Hi (i : Fin k) :
      ((H i).card : ℝ) ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin k → ZMod 2 => x i = 0),
        min (w x) (w (Function.update x i 1)) := by
    have hz1 : ∀ x y : ZMod 2, x + y = 1 → x = 0 ∨ y = 0 := by decide
    have hz0 : ∀ x y : ZMod 2, x + y = 0 → y = x := by decide
    have hedge_pair : ∀ e ∈ H i, ∃ u ∈ e, ∃ v ∈ e,
        u ≠ v ∧ e = {u, v} ∧ col u i = 0 ∧ col v = Function.update (col u) i 1 := by
      intro e he
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hu i e he)
      have hcol_sum (j : Fin k) : col a j + col b j = if j = i then 1 else 0 := by
        have h1 := hdec i {a, b} he (Pi.single j 1)
        rw [Finset.sum_pair hab] at h1
        simpa only [col, Pi.single_apply, eq_comm] using h1
      have hsum_i : col a i + col b i = 1 := by simpa using hcol_sum i
      have hcases : col a i = 0 ∨ col b i = 0 := hz1 _ _ hsum_i
      rcases hcases with ha0 | hb0
      · refine ⟨a, Finset.mem_insert_self _ _, b,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          hab, rfl, ha0, ?_⟩
        funext j
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self]; rw [ha0, zero_add] at hsum_i; exact hsum_i
        · simp only [Function.update_of_ne hji]
          have hj := hcol_sum j
          simp only [hji, ↓reduceIte] at hj
          exact hz0 _ _ hj
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), a,
          Finset.mem_insert_self _ _, hab.symm, Finset.pair_comm a b, hb0, ?_⟩
        funext j
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self]; rw [hb0, add_zero] at hsum_i; exact hsum_i
        · simp only [Function.update_of_ne hji]
          have hj := hcol_sum j
          simp only [hji, ↓reduceIte] at hj
          exact (hz0 _ _ hj).symm
    classical
    let uOf (e : Finset (Fin n)) : Fin n :=
      if h : e ∈ H i then (hedge_pair e h).choose else ⟨0, hn⟩
    let vOf (e : Finset (Fin n)) : Fin n :=
      if h : e ∈ H i then (hedge_pair e h).choose_spec.2.choose else ⟨0, hn⟩
    have huv_spec {e : Finset (Fin n)} (he : e ∈ H i) :
        uOf e ∈ e ∧ vOf e ∈ e ∧ col (uOf e) i = 0 ∧
        col (vOf e) = Function.update (col (uOf e)) i 1 := by
      simp only [uOf, vOf, he, ↓reduceDIte]
      have h1 := (hedge_pair e he).choose_spec
      have h2 := h1.2.choose_spec
      exact ⟨h1.1, h2.1, h2.2.2.2.1, h2.2.2.2.2⟩
    have hu_inj : Set.InjOn uOf (H i : Set (Finset (Fin n))) := fun e₁ h₁ e₂ h₂ hEq =>
      (hm i).eq_of_mem_mem h₁ h₂ (huv_spec h₁).1 (hEq ▸ (huv_spec h₂).1)
    have hv_inj : Set.InjOn vOf (H i : Set (Finset (Fin n))) := fun e₁ h₁ e₂ h₂ hEq =>
      (hm i).eq_of_mem_mem h₁ h₂ (huv_spec h₁).2.1 (hEq ▸ (huv_spec h₂).2.1)
    have hfib_le (x : Fin k → ZMod 2) :
        (((H i).filter fun e => col (uOf e) = x).card : ℝ) ≤
          min (w x) (w (Function.update x i 1)) := by
      refine le_min ?_ ?_
      · have hnat : ((H i).filter fun e => col (uOf e) = x).card ≤ wNat x := by
          have hsub : ((H i).filter fun e => col (uOf e) = x).image uOf ⊆
              Finset.univ.filter fun v : Fin n => col v = x := by
            intro v hv
            obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
          calc ((H i).filter fun e => col (uOf e) = x).card
              = (((H i).filter fun e => col (uOf e) = x).image uOf).card :=
                (Finset.card_image_of_injOn (hu_inj.mono (Finset.filter_subset _ _))).symm
            _ ≤ wNat x := Finset.card_le_card hsub
        dsimp only [w]
        exact_mod_cast hnat
      · have hnat : ((H i).filter fun e => col (uOf e) = x).card ≤
            wNat (Function.update x i 1) := by
          have hsub : ((H i).filter fun e => col (uOf e) = x).image vOf ⊆
              Finset.univ.filter fun v : Fin n => col v = Function.update x i 1 := by
            intro v hv
            obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
            obtain ⟨heH, hcolu⟩ := Finset.mem_filter.mp he
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [(huv_spec heH).2.2.2, hcolu]⟩
          calc ((H i).filter fun e => col (uOf e) = x).card
              = (((H i).filter fun e => col (uOf e) = x).image vOf).card :=
                (Finset.card_image_of_injOn (hv_inj.mono (Finset.filter_subset _ _))).symm
            _ ≤ wNat (Function.update x i 1) := Finset.card_le_card hsub
        dsimp only [w]
        exact_mod_cast hnat
    have hpart : (H i).card =
        ∑ x ∈ Finset.univ.filter (fun x : Fin k → ZMod 2 => x i = 0),
          ((H i).filter fun e => col (uOf e) = x).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro he; exact ⟨col (uOf e), (huv_spec he).2.2.1, he, rfl⟩
        · rintro ⟨_, _, he, _⟩; exact he
      · intro x _ y _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro e he1 he2
        exact hne ((Finset.mem_filter.mp he1).2.symm.trans (Finset.mem_filter.mp he2).2)
    rw [hpart, Nat.cast_sum]
    exact Finset.sum_le_sum fun x _ => hfib_le x
  have hiso := weighted_hypercube_edge_isoperimetric k w (fun x => Nat.cast_nonneg _)
  have hent_nn : 0 ≤ ∑ x : Fin k → ZMod 2, w x * Real.log (w x) := by
    refine Finset.sum_nonneg fun x _ => ?_
    rcases Nat.eq_zero_or_pos (wNat x) with h0 | hpos
    · simp [w, h0]
    · have h1 : (1 : ℝ) ≤ w x := by dsimp only [w]; exact_mod_cast hpos
      exact mul_nonneg (by positivity) (Real.log_nonneg h1)
  have htot_le : δ * (n : ℝ) * (k : ℝ) ≤
      ∑ i : Fin k, ∑ x ∈ Finset.univ.filter (fun x : Fin k → ZMod 2 => x i = 0),
        min (w x) (w (Function.update x i 1)) := by
    calc δ * (n : ℝ) * (k : ℝ)
        ≤ (∑ i : Fin k, (H i).card : ℝ) := htot
      _ ≤ _ := Finset.sum_le_sum fun i _ => hcard_Hi i
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2δ : 2 * Real.log 2 * (δ * (n : ℝ) * (k : ℝ)) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left htot_le (by positivity : 0 ≤ 2 * Real.log 2)
    rw [hsum_w] at hiso
    linarith
  have hδlog : δ * (k : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h1 : (n : ℝ) * (δ * (k : ℝ) * Real.log 2) ≤ (n : ℝ) * Real.log (n : ℝ) := by
      have hnn : 0 ≤ Real.log 2 * (δ * (n : ℝ) * (k : ℝ)) := by positivity
      linarith
    exact le_of_mul_le_mul_left h1 hn_pos
  rw [Real.rpow_def_of_pos two_pos, ← Real.exp_log hn_pos]
  exact Real.exp_le_exp.mpr (by linarith)

/-- In a linear weak locally decodable code over `ZMod 2`, two distinct message indices cannot
share a decoding hyperedge. -/
theorem linear_wldc_disjoint_edges {k n : ℕ}
    {C : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)}
    {H : Fin k → Finset (Finset (Fin n))}
    (hdec : ∀ i, ∀ e ∈ H i, ∀ b, ∑ v ∈ e, C b v = b i)
    {i j : Fin k} {e : Finset (Fin n)} (hi : e ∈ H i) (hj : e ∈ H j) : i = j := by
  by_contra hne
  have h1 := hdec i e hi (Pi.single i 1)
  have h2 := hdec j e hj (Pi.single i 1)
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] at h1 h2
  have h01 : (1 : ZMod 2) = 0 := h1.symm.trans h2
  exact (by decide : (1 : ZMod 2) ≠ 0) h01

end HypercubeIsoperimetry

end Cslib.Code
