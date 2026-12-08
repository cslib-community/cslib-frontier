/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.ReedMullerBias
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Exponential Bias and Correlation Concentration for Random Low-Degree `𝔽₂`-Polynomials

For any finite coordinate type `ι` of cardinality `n = Fintype.card ι`, any degree `1 ≤ r` with
`8192 * r ≤ n`, and any fixed Boolean function `h : (ι → Bool) → ZMod 2`, a uniformly random
polynomial `P ∈ lowDegree (ZMod 2) ι r` satisfies the explicit-constant bias tail bound
`Pr_P[|signBias (h + P)| ≥ 2 ^ (-n / (64 r))] ≤ 2 ^ (-(n / (64 r)) ^ r)`.
Since `signBias (h + P)` is the normalized `±1` correlation of `P` with `h`, this simultaneously
bounds low-degree correlation against any fixed target `h` and (at `h = 0`) the bias tail of a
uniformly random degree-`≤ r` polynomial over `𝔽₂`.

This is an explicit-constant variant of the linear-degree Reed–Muller bias tail estimate
[BenEliezerHodLovett2012, ECCC TR08-080, Lemma 2]. Relative to that lemma — which gives
unspecified constants `c₁(ε), c₂(ε) > 0` across `1 ≤ r ≤ (1 - ε) n` with tail exponent
`-c₂ ∑_{i ≤ r} C(n, i)` — the theorems here fix explicit constants (`8192 * r ≤ n`, threshold
`2 ^ (-n / (64 r))`) with tail exponent `-(n / (64 r)) ^ r` (matching `Θ_r(∑_{i ≤ r} C(n, i))` for
fixed `r`, while smaller than `∑_{i ≤ r} C(n, i)` by a factor exponential in `r` as `r` grows).

The proof proceeds by strong induction on `r`:
* at `r = 1`, from the Parseval affine tail bound
  `Cslib.BitString.card_lowDegree_one_add_bias_ge_le`;
* at `r ≥ 2`, by halving the degree `r = r₁ + r₂` (`r₁ = r / 2`, `r₂ = r - r₁`) across a coordinate
  split `k = k₁ + k₂` (`k₁ = k / 16`), extracting `t = ∑_{i ≤ r₁} C(m, i)` rows with linearly
  independent degree-`≤ r₁` monomial evaluation vectors via
  `Cslib.BitString.exists_linearIndependent_evalMonoVec` ([BenEliezerHodLovett2012, ECCC TR08-080,
  Lemma 4]; [Wei1991, Theorem 3]; [Wei1991, Section V, Theorem 8]), showing joint uniformity of
  those `t` degree-`≤ r₂` row polynomials via surjective `𝔽₂`-linear fiber counting, and
  union-bounding over all `t`-tuples.

## Main results

* `Cslib.BitString.card_lowDegree_add_bias_ge_div_le`: shifted exponential bias (correlation)
  concentration `Pr_P[|signBias (h + P)| ≥ 2 ^ (-n / (64 r))] ≤ 2 ^ (-(n / (64 r)) ^ r)` uniformly
  over all `h : (ι → Bool) → ZMod 2` for `1 ≤ r` and `8192 * r ≤ n`.
* `Cslib.BitString.card_lowDegree_bias_ge_div_le`: unshifted (`h = 0`) bias concentration for a
  uniformly random polynomial in `lowDegree (ZMod 2) ι r`.

## References

* [I. Ben-Eliezer, R. Hod, and S. Lovett, *Random Low-Degree Polynomials Are Hard to
  Approximate*][BenEliezerHodLovett2012]
* [V. K. Wei, *Generalized Hamming Weights for Linear Codes*][Wei1991]
-/

public section

namespace Cslib.BitString

open Finset Module

/-! ### Coordinate Splitting and Surjective Linear Fiber Counting -/

private def splitBitEquiv {k₁ k₂ k : ℕ} (hk : k₁ + k₂ = k) :
    BitString k ≃ BitString k₁ × BitString k₂ :=
  (Equiv.arrowCongr (finCongr hk.symm) (Equiv.refl Bool)).trans (Fin.appendEquiv k₁ k₂).symm

private def mergeBits {k₁ k₂ k : ℕ} (hk : k₁ + k₂ = k)
    (x₁ : BitString k₁) (x₂ : BitString k₂) : BitString k :=
  (splitBitEquiv hk).symm (x₁, x₂)

private theorem signBias_split {k₁ k₂ k : ℕ} (hk : k₁ + k₂ = k) (f : BitString k → ZMod 2) :
    signBias f =
      (∑ x₁ : BitString k₁, signBias fun x₂ : BitString k₂ => f (mergeBits hk x₁ x₂)) /
        (2 ^ k₁ : ℝ) := by
  simp only [signBias_eq_sum, Fintype.card_fin]
  rw [← sum_div, div_div, ← pow_add, add_comm k₂ k₁, hk]
  congr 1
  exact (Fintype.sum_equiv (splitBitEquiv hk) _
    (fun p => signVal (bitEquiv (f (mergeBits hk p.fst p.snd))))
    fun y => congrArg (signVal ∘ bitEquiv ∘ f) ((splitBitEquiv hk).left_inv y).symm).trans
    (Fintype.sum_prod_type _)

private theorem card_filter_row_bias_ge {k₁ k₂ k : ℕ} (hk : k₁ + k₂ = k)
    (f : BitString k → ZMod 2) {η : ℝ} (hη : 0 ≤ η) (hf : η ≤ |signBias f|) :
    (η / 2) * (2 ^ k₁ : ℝ) ≤
      (#({x₁ : BitString k₁ |
          η / 2 ≤ |signBias fun x₂ : BitString k₂ => f (mergeBits hk x₁ x₂)|} : Finset _) : ℝ) := by
  classical
  let g (x₁ : BitString k₁) : ℝ := |signBias fun x₂ : BitString k₂ => f (mergeBits hk x₁ x₂)|
  let S : Finset (BitString k₁) := {x₁ | η / 2 ≤ g x₁}
  have h2k1 : (0 : ℝ) < (2 ^ k₁ : ℝ) := by positivity
  have h1 : (2 ^ k₁ : ℝ) * η ≤ ∑ x₁ : BitString k₁, g x₁ := by
    rw [signBias_split hk f, abs_div, abs_of_pos h2k1, le_div_iff₀ h2k1, mul_comm] at hf
    exact hf.trans (abs_sum_le_sum_abs _ _)
  have hsplit : ∑ x₁ : BitString k₁, g x₁ = (∑ x₁ ∈ S, g x₁) + ∑ x₁ ∈ univ \ S, g x₁ := by
    rw [← sum_sdiff (subset_univ S), add_comm]
  have hS : ∑ x₁ ∈ S, g x₁ ≤ (#S : ℝ) :=
    (sum_le_sum fun x₁ _ => abs_signBias_le_one _).trans_eq (by simp)
  have hC : ∑ x₁ ∈ univ \ S, g x₁ ≤ (2 ^ k₁ : ℝ) * (η / 2) := by
    have hstep : ∑ x₁ ∈ univ \ S, g x₁ ≤ (#(univ \ S) : ℝ) * (η / 2) :=
      (sum_le_sum fun x₁ hx => (not_le.mp fun hm =>
        (mem_sdiff.mp hx).right (mem_filter.mpr ⟨mem_univ _, hm⟩)).le).trans_eq
        (by rw [sum_const, nsmul_eq_mul])
    have hc : (#(univ \ S) : ℝ) ≤ (2 ^ k₁ : ℝ) := by
      exact_mod_cast (card_le_univ (univ \ S)).trans_eq (by simp)
    exact hstep.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  change (η / 2) * (2 ^ k₁ : ℝ) ≤ (#S : ℝ)
  linarith

private theorem card_preimage_finset_linear_surj {U W : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype U] [DecidableEq W]
    {L : U →ₗ[ZMod 2] W} [Fintype (LinearMap.ker L)] (hsurj : Function.Surjective L)
    (T : Finset W) :
    #({u : U | L u ∈ T} : Finset U) = #T * Fintype.card (LinearMap.ker L) := by
  classical
  have hfib (w : W) : #({u : U | L u = w} : Finset U) = Fintype.card (LinearMap.ker L) := by
    obtain ⟨u₀, hu₀⟩ := hsurj w
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun u := ⟨u.val - u₀, LinearMap.mem_ker.mpr
          (by rw [map_sub, (mem_filter.mp u.property).right, hu₀, sub_self])⟩
        invFun v := ⟨v.val + u₀, mem_filter.mpr ⟨mem_univ _,
          by rw [map_add, LinearMap.mem_ker.mp v.property, zero_add, hu₀]⟩⟩
        left_inv u := Subtype.ext (sub_add_cancel u.val u₀)
        right_inv v := Subtype.ext (add_sub_cancel_right v.val u₀) }
  have hpart : ({u : U | L u ∈ T} : Finset U) = T.biUnion fun w => {u : U | L u = w} := by
    ext u
    simp
  have hdisj : Set.PairwiseDisjoint (T : Set W) fun w => ({u : U | L u = w} : Finset U) :=
    fun _ _ _ _ hne => disjoint_left.mpr fun _ h₁ h₂ =>
      hne ((mem_filter.mp h₁).right.symm.trans (mem_filter.mp h₂).right)
  rw [hpart, card_biUnion hdisj, sum_congr rfl fun w _ => hfib w, sum_const, smul_eq_mul]

/-- Surjective `ZMod 2`-linear maps onto `Fin t → V` induce the product distribution on fibers. -/
private theorem fiber_prob_linear_surj {U V : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype U] [Fintype V] [DecidableEq V]
    {t : ℕ} (L : U →ₗ[ZMod 2] (Fin t → V)) (hsurj : Function.Surjective L)
    (B : Fin t → Finset V) :
    (#({u : U | ∀ j : Fin t, L u j ∈ B j} : Finset U) : ℝ) / (Fintype.card U : ℝ) =
      ∏ j : Fin t, (#(B j) : ℝ) / (Fintype.card V : ℝ) := by
  classical
  have hU : Fintype.card U = Fintype.card V ^ t * Fintype.card (LinearMap.ker L) := by
    simpa [Fintype.card_fin] using
      card_preimage_finset_linear_surj hsurj (univ : Finset (Fin t → V))
  have hB : #({u : U | ∀ j, L u j ∈ B j} : Finset U) =
      (∏ j, #(B j)) * Fintype.card (LinearMap.ker L) := by
    simpa [Fintype.mem_piFinset, Fintype.card_piFinset] using
      card_preimage_finset_linear_surj hsurj (Fintype.piFinset B)
  have hK : (0 : ℝ) < Fintype.card (LinearMap.ker L) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  rw [hB, hU, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod,
    mul_div_mul_right _ _ hK.ne', prod_div_distrib, prod_const, card_univ, Fintype.card_fin]

/-! ### Monomial Basis Decomposition and Surjective Row Evaluation -/

private def monoMap (r k : ℕ) :
    ({T : Finset (Fin k) // #T ≤ r} → ZMod 2) →ₗ[ZMod 2] lowDegree (ZMod 2) (Fin k) r where
  toFun c := ⟨∑ T, c T • monomial (ZMod 2) T.val,
    Submodule.sum_mem _ fun T _ => Submodule.smul_mem _ _ (monomial_mem_lowDegree T.property)⟩
  map_add' _ _ := Subtype.ext <| funext fun _ => by simp [sum_add_distrib, add_smul]
  map_smul' _ _ := Subtype.ext <| funext fun _ => by simp [smul_sum, smul_smul]

private theorem monoMap_bijective (r k : ℕ) : Function.Bijective (monoMap r k) := by
  classical
  have hinj : Function.Injective (monoMap r k) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hli : LinearIndependent (ZMod 2)
        (fun T : {T : Finset (Fin k) // #T ≤ r} => monomial (ZMod 2) T.val) :=
      (linearIndependent_monomial (K := ZMod 2) (ι := Fin k)).comp Subtype.val Subtype.val_injective
    exact funext (Fintype.linearIndependent_iff.mp hli c (congrArg Subtype.val hc))
  have hcard : Fintype.card ({T : Finset (Fin k) // #T ≤ r} → ZMod 2) =
      Fintype.card (lowDegree (ZMod 2) (Fin k) r) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := lowDegree (ZMod 2) (Fin k) r),
      finrank_lowDegree, Fintype.card_fun, ZMod.card 2, Fintype.card_subtype]
  exact (Fintype.bijective_iff_injective_and_card (monoMap r k)).mpr ⟨hinj, hcard⟩

private noncomputable def monoEquiv (r k : ℕ) :
    ({T : Finset (Fin k) // #T ≤ r} → ZMod 2) ≃ₗ[ZMod 2] lowDegree (ZMod 2) (Fin k) r :=
  LinearEquiv.ofBijective (monoMap r k) (monoMap_bijective r k)

private theorem monoEquiv_apply (r k : ℕ) (c : {T : Finset (Fin k) // #T ≤ r} → ZMod 2) :
    (monoEquiv r k c).val = ∑ T, c T • monomial (ZMod 2) T.val := rfl

private def leftEmb {k₁ k₂ k : ℕ} (hk : k₁ + k₂ = k) : Fin k₁ ↪ Fin k :=
  (Fin.castAddEmb k₂).trans (finCongr hk).toEmbedding

private def rightEmb {k₁ k₂ k : ℕ} (hk : k₁ + k₂ = k) : Fin k₂ ↪ Fin k :=
  (Fin.natAddEmb k₁).trans (finCongr hk).toEmbedding

private theorem leftEmb_ne_rightEmb {k₁ k₂ k : ℕ} (hk : k₁ + k₂ = k) (i : Fin k₁) (j : Fin k₂) :
    leftEmb hk i ≠ rightEmb hk j := fun h => by
  have hv : i.val = k₁ + j.val := congrArg Fin.val h
  omega

private def pairToSet {k₁ k₂ k r₁ r₂ r : ℕ} (hk : k₁ + k₂ = k) (hr : r₁ + r₂ ≤ r)
    (T₁ : {T : Finset (Fin k₁) // #T ≤ r₁}) (T₂ : {T : Finset (Fin k₂) // #T ≤ r₂}) :
    {T : Finset (Fin k) // #T ≤ r} :=
  ⟨T₁.val.map (leftEmb hk) ∪ T₂.val.map (rightEmb hk),
    ((card_union_le _ _).trans_eq (by simp)).trans
      ((Nat.add_le_add T₁.property T₂.property).trans hr)⟩

private theorem pairToSet_injective {k₁ k₂ k r₁ r₂ r : ℕ} (hk : k₁ + k₂ = k) (hr : r₁ + r₂ ≤ r) :
    Function.Injective
      (fun p : {T : Finset (Fin k₁) // #T ≤ r₁} × {T : Finset (Fin k₂) // #T ≤ r₂} =>
        pairToSet hk hr p.fst p.snd) := by
  rintro ⟨T₁, T₂⟩ ⟨U₁, U₂⟩ heq
  have hset := congrArg Subtype.val heq
  have hL : T₁ = U₁ := Subtype.ext <| ext fun i => by
    have hm := congrArg (leftEmb hk i ∈ ·) hset
    simp only [pairToSet, mem_union, mem_map, (leftEmb hk).injective.eq_iff, exists_eq_right] at hm
    simpa [fun j => (leftEmb_ne_rightEmb hk i j).symm] using hm
  have hR : T₂ = U₂ := Subtype.ext <| ext fun j => by
    have hm := congrArg (rightEmb hk j ∈ ·) hset
    simp only [pairToSet, mem_union, mem_map, (rightEmb hk).injective.eq_iff, exists_eq_right] at hm
    simpa [fun i => leftEmb_ne_rightEmb hk i j] using hm
  exact Prod.ext hL hR

private theorem monomial_pairToSet {k₁ k₂ k r₁ r₂ r : ℕ} (hk : k₁ + k₂ = k) (hr : r₁ + r₂ ≤ r)
    (T₁ : {T : Finset (Fin k₁) // #T ≤ r₁}) (T₂ : {T : Finset (Fin k₂) // #T ≤ r₂})
    (x₁ : BitString k₁) (x₂ : BitString k₂) :
    monomial (ZMod 2) (pairToSet hk hr T₁ T₂).val (mergeBits hk x₁ x₂) =
      monomial (ZMod 2) T₁.val x₁ * monomial (ZMod 2) T₂.val x₂ := by
  have hdisj : Disjoint (T₁.val.map (leftEmb hk)) (T₂.val.map (rightEmb hk)) :=
    disjoint_left.mpr fun _ hx₁ hx₂ => by
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx₁
      obtain ⟨j, _, hj⟩ := mem_map.mp hx₂
      exact leftEmb_ne_rightEmb hk i j hj.symm
  simp only [pairToSet, monomial, prod_union hdisj, prod_map]
  congr 1
  · exact prod_congr rfl fun i _ => congrArg (bitVal (ZMod 2)) <| by
      simp [mergeBits, splitBitEquiv, leftEmb]
  · exact prod_congr rfl fun j _ => congrArg (bitVal (ZMod 2)) <| by
      simp [mergeBits, splitBitEquiv, rightEmb]

private abbrev CrossRest {k₁ k₂ k r₁ r₂ r : ℕ} (hk : k₁ + k₂ = k) (hr : r₁ + r₂ ≤ r) : Type :=
  {T : {T : Finset (Fin k) // #T ≤ r} //
    T ∉ univ.image fun p : {T : Finset (Fin k₁) // #T ≤ r₁} × {T : Finset (Fin k₂) // #T ≤ r₂} =>
      pairToSet hk hr p.fst p.snd}

private theorem crossSum_bijective {k₁ k₂ k r₁ r₂ r : ℕ} (hk : k₁ + k₂ = k) (hr : r₁ + r₂ ≤ r) :
    Function.Bijective
      (Sum.elim Subtype.val
        (fun p : {T : Finset (Fin k₁) // #T ≤ r₁} × {T : Finset (Fin k₂) // #T ≤ r₂} =>
          pairToSet hk hr p.fst p.snd) :
        CrossRest hk hr ⊕ _ → {T : Finset (Fin k) // #T ≤ r}) := by
  classical
  refine ⟨?_, fun T => ?_⟩
  · rintro (⟨T₁, h1⟩ | p₁) (⟨T₂, h2⟩ | p₂) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact False.elim (h1 (mem_image.mpr ⟨p₂, mem_univ _, h.symm⟩))
    · exact False.elim (h2 (mem_image.mpr ⟨p₁, mem_univ _, h⟩))
    · exact congrArg Sum.inr (pairToSet_injective hk hr h)
  · by_cases hT : T ∈ univ.image fun p :
        {T : Finset (Fin k₁) // #T ≤ r₁} × {T : Finset (Fin k₂) // #T ≤ r₂} =>
        pairToSet hk hr p.fst p.snd
    · obtain ⟨p, _, hp⟩ := mem_image.mp hT
      exact ⟨Sum.inr p, hp⟩
    · exact ⟨Sum.inl ⟨T, hT⟩, rfl⟩

private def crossProdToSumEquiv {k₁ k₂ k r₁ r₂ r : ℕ} (hk : k₁ + k₂ = k) (hr : r₁ + r₂ ≤ r) :
    ((CrossRest hk hr → ZMod 2) ×
      ({T : Finset (Fin k₁) // #T ≤ r₁} → {T : Finset (Fin k₂) // #T ≤ r₂} → ZMod 2)) ≃
      (CrossRest hk hr ⊕
        ({T : Finset (Fin k₁) // #T ≤ r₁} × {T : Finset (Fin k₂) // #T ≤ r₂}) → ZMod 2) where
  toFun p := Sum.elim p.fst fun q => p.snd q.fst q.snd
  invFun g := (fun T => g (Sum.inl T), fun T₁ T₂ => g (Sum.inr (T₁, T₂)))
  left_inv _ := rfl
  right_inv g := funext fun s => by cases s <;> rfl

private noncomputable def decompEquiv {k₁ k₂ k r₁ r₂ r : ℕ} (hk : k₁ + k₂ = k)
    (hr : r₁ + r₂ ≤ r) :
    ((CrossRest hk hr → ZMod 2) ×
      ({T : Finset (Fin k₁) // #T ≤ r₁} → {T : Finset (Fin k₂) // #T ≤ r₂} → ZMod 2)) ≃
      lowDegree (ZMod 2) (Fin k) r :=
  (crossProdToSumEquiv hk hr).trans
    ((Equiv.piCongrLeft' (fun _ => ZMod 2) (Equiv.ofBijective _ (crossSum_bijective hk hr))).trans
      (monoEquiv r k).toEquiv)

private theorem decompEquiv_val {k₁ k₂ k r₁ r₂ r : ℕ} (hk : k₁ + k₂ = k) (hr : r₁ + r₂ ≤ r)
    (u : CrossRest hk hr → ZMod 2)
    (A : {T : Finset (Fin k₁) // #T ≤ r₁} → {T : Finset (Fin k₂) // #T ≤ r₂} → ZMod 2) :
    (decompEquiv hk hr (u, A)).val =
      (∑ T : CrossRest hk hr, u T • monomial (ZMod 2) T.val.val) +
        ∑ T₁, ∑ T₂, A T₁ T₂ • monomial (ZMod 2) (pairToSet hk hr T₁ T₂).val := by
  classical
  let hsum := Equiv.ofBijective _ (crossSum_bijective hk hr)
  let g := Sum.elim u fun q : {T : Finset (Fin k₁) // #T ≤ r₁} ×
      {T : Finset (Fin k₂) // #T ≤ r₂} => A q.fst q.snd
  change ∑ T, Equiv.piCongrLeft' (fun _ => ZMod 2) hsum g T • monomial (ZMod 2) T.val = _
  refine (Fintype.sum_equiv hsum (fun s => g s • monomial (ZMod 2) (hsum s).val) _
    fun s => by simp [Equiv.piCongrLeft']).symm.trans ?_
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

private def polyRow {k₁ k₂ r₁ r₂ : ℕ}
    (A : {T : Finset (Fin k₁) // #T ≤ r₁} → {T : Finset (Fin k₂) // #T ≤ r₂} → ZMod 2)
    (x₁ : BitString k₁) : lowDegree (ZMod 2) (Fin k₂) r₂ :=
  ⟨∑ T₁, monomial (ZMod 2) T₁.val x₁ • ∑ T₂, A T₁ T₂ • monomial (ZMod 2) T₂.val,
    Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun T₂ _ => Submodule.smul_mem _ _ (monomial_mem_lowDegree T₂.property))⟩

private def evalRows {k₁ k₂ r₁ r₂ t : ℕ} (xs : Fin t → BitString k₁) :
    ({T : Finset (Fin k₁) // #T ≤ r₁} → {T : Finset (Fin k₂) // #T ≤ r₂} → ZMod 2) →ₗ[ZMod 2]
      (Fin t → lowDegree (ZMod 2) (Fin k₂) r₂) where
  toFun A j := polyRow A (xs j)
  map_add' _ _ := funext fun _ => Subtype.ext <| funext fun _ => by
    simp only [polyRow, Pi.add_apply, Submodule.coe_add, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, add_mul, sum_add_distrib, mul_add]
  map_smul' _ _ := funext fun _ => Subtype.ext <| funext fun _ => by
    simp only [polyRow, Pi.smul_apply, smul_eq_mul, SetLike.val_smul, Finset.sum_apply,
      RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem mulVecLin_evalMonoVec_surjective {k₁ r₁ t : ℕ} (xs : Fin t → BitString k₁)
    (hli : LinearIndependent (ZMod 2) (fun j => evalMonoVec (ZMod 2) r₁ (xs j))) :
    Function.Surjective
      (Matrix.of fun j T₁ => evalMonoVec (ZMod 2) r₁ (xs j) T₁).mulVecLin := by
  classical
  let M : Matrix (Fin t) {T : Finset (Fin k₁) // #T ≤ r₁} (ZMod 2) :=
    Matrix.of fun j T₁ => evalMonoVec (ZMod 2) r₁ (xs j) T₁
  have hcol : Set.range M.transpose.col = Set.range fun j => evalMonoVec (ZMod 2) r₁ (xs j) := by
    ext v
    simp [M, Matrix.col_def, funext_iff]
  have hrank : finrank (ZMod 2) (LinearMap.range M.mulVecLin) = t := by
    rw [Matrix.range_mulVecLin]
    have htr : M.rank = M.transpose.rank := (Matrix.rank_transpose M).symm
    change finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range M.col)) =
      finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range M.transpose.col)) at htr
    rw [htr, hcol, finrank_span_eq_card hli, Fintype.card_fin]
  rw [← LinearMap.range_eq_top]
  exact Submodule.eq_top_of_finrank_eq (by rw [hrank, Module.finrank_fin_fun])

private theorem evalRows_surjective {k₁ k₂ r₁ r₂ t : ℕ} (xs : Fin t → BitString k₁)
    (hli : LinearIndependent (ZMod 2) (fun j => evalMonoVec (ZMod 2) r₁ (xs j))) :
    Function.Surjective (evalRows (r₁ := r₁) (k₂ := k₂) (r₂ := r₂) xs) := by
  classical
  have hM := mulVecLin_evalMonoVec_surjective xs hli
  intro g
  let coeff (j : Fin t) := (monoEquiv r₂ k₂).symm (g j)
  choose v_of hv_eq using fun T₂ => hM (fun j => coeff j T₂)
  refine ⟨fun T₁ T₂ => v_of T₂ T₁, funext fun j => ?_⟩
  rw [show g j = monoEquiv r₂ k₂ (coeff j) from ((monoEquiv r₂ k₂).apply_symm_apply (g j)).symm]
  refine Subtype.ext <| funext fun x₂ => ?_
  simp only [evalRows, polyRow, LinearMap.coe_mk, AddHom.coe_mk, monoEquiv_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun T₂ _ => ?_
  have h0 : ∑ T₁, monomial (ZMod 2) T₁.val (xs j) * v_of T₂ T₁ = coeff j T₂ := by
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, evalMonoVec] using
      congrFun (hv_eq T₂) j
  calc ∑ T₁, monomial (ZMod 2) T₁.val (xs j) * (v_of T₂ T₁ * monomial (ZMod 2) T₂.val x₂)
      = (∑ T₁, monomial (ZMod 2) T₁.val (xs j) * v_of T₂ T₁) * monomial (ZMod 2) T₂.val x₂ := by
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => by ring
    _ = coeff j T₂ * monomial (ZMod 2) T₂.val x₂ := by rw [h0]

/-! ### Exponent and Parameter Inequalities for the Inductive Step -/

private theorem ratio_k₂_ge {r k r₂ k₂ : ℕ} (hr₂_pos : 1 ≤ r₂) (h3 : 3 * r₂ ≤ 2 * r)
    (hk₂ : (15 : ℝ) / 16 * k ≤ k₂) :
    (45 : ℝ) / 32 * ((k : ℝ) / (64 * (r : ℝ))) ≤ (k₂ : ℝ) / (64 * (r₂ : ℝ)) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hr_r : (r₂ : ℝ) ≤ 2 / 3 * r := by cast_linarith [h3]
  rw [le_div_iff₀ (by positivity)]
  calc (45 : ℝ) / 32 * ((k : ℝ) / (64 * r)) * (64 * r₂)
      = 45 / 32 * (k / r) * r₂ := by field_simp
    _ ≤ 45 / 32 * (k / r) * (2 / 3 * r) := by gcongr
    _ = 15 / 16 * k := by
        field_simp
        ring
    _ ≤ k₂ := hk₂

private theorem two_rpow_div_two (a : ℝ) : (2 : ℝ) ^ a / 2 = (2 : ℝ) ^ (a - 1) := by
  rw [div_eq_mul_inv, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]

private theorem pow_le_two_rpow {x a b : ℝ} {t : ℕ} (hx : 0 ≤ x) (hxa : x ≤ (2 : ℝ) ^ a)
    (hat : a * (t : ℝ) ≤ b) : x ^ t ≤ (2 : ℝ) ^ b := by
  refine (pow_le_pow_left₀ hx hxa t).trans ?_
  rw [← Real.rpow_natCast _ t, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hat

private theorem behl_thresh_ge3 {r k r₂ k₂ : ℕ} (hr₂_pos : 1 ≤ r₂) (h3 : 3 * r₂ ≤ 2 * r)
    (hk : 8192 * r ≤ k) (hk₂ : (15 : ℝ) / 16 * k ≤ k₂) :
    (2 : ℝ) ^ (-(k₂ : ℝ) / (64 * (r₂ : ℝ))) ≤ (2 : ℝ) ^ (-(k : ℝ) / (64 * (r : ℝ))) / 2 := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hkr : (8192 : ℝ) ≤ (k : ℝ) / (r : ℝ) :=
    (le_div_iff₀ hr_pos).mpr (by exact_mod_cast hk)
  have hdiv := ratio_k₂_ge hr₂_pos h3 hk₂
  have hlow : 128 ≤ (k : ℝ) / (64 * (r : ℝ)) := by
    rw [show (k : ℝ) / (64 * (r : ℝ)) = ((k : ℝ) / (r : ℝ)) / 64 by ring]
    linarith
  rw [two_rpow_div_two]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
  rw [neg_div, neg_div]
  linarith

private theorem behl_arith_r2 {k k₁ k₂ t : ℕ} (hk_ge : 16384 ≤ k)
    (hk₁_le : (k₁ : ℝ) ≤ (k : ℝ) / 16) (hk₂ : (15 : ℝ) / 16 * k ≤ k₂)
    (ht_ge : (k : ℝ) / 32 ≤ t) :
    ((2 ^ k₁ : ℝ) * (1 / (((2 : ℝ) ^ (-(k : ℝ) / (64 * ((2 : ℕ) : ℝ))) / 2) ^ 2 *
        (2 ^ k₂ : ℝ)))) ^ t ≤
      (2 : ℝ) ^ (-((k : ℝ) / (64 * ((2 : ℕ) : ℝ))) ^ 2) := by
  have hk_r : (16384 : ℝ) ≤ k := by exact_mod_cast hk_ge
  let η : ℝ := (2 : ℝ) ^ (-(k : ℝ) / (64 * ((2 : ℕ) : ℝ)))
  have hη2 : (η / 2) ^ 2 = (2 : ℝ) ^ (-(k : ℝ) / 64 - 2) := by
    have hhalf : η / 2 = (2 : ℝ) ^ (-(k : ℝ) / 128 - 1) := by
      dsimp only [η]
      rw [Nat.cast_ofNat, div_eq_mul_inv, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    rw [hhalf, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hp : (2 ^ k₁ : ℝ) * (1 / ((η / 2) ^ 2 * (2 ^ k₂ : ℝ))) ≤ (2 : ℝ) ^ (-(k : ℝ) / 2) := by
    rw [mul_one_div, ← Real.rpow_natCast 2 k₁, ← Real.rpow_natCast 2 k₂, hη2,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
  refine pow_le_two_rpow (by positivity) hp ?_
  norm_num
  nlinarith

private theorem k₁_le_half_ratio_pow {r k r₂ k₁ k₂ : ℕ} (hr₂_ge2 : 2 ≤ r₂)
    (hr₂_le : 3 * r₂ ≤ 2 * r) (hk : 8192 * r ≤ k)
    (hk₁_le : (k₁ : ℝ) ≤ (k : ℝ) / 16) (hk₂ : (15 : ℝ) / 16 * k ≤ k₂) :
    (k₁ : ℝ) ≤ (1 / 2 : ℝ) * ((k₂ : ℝ) / (64 * (r₂ : ℝ))) ^ r₂ := by
  let u : ℝ := (k₂ : ℝ) / (64 * (r₂ : ℝ))
  have hr_r : (r₂ : ℝ) ≤ 2 / 3 * r := by cast_linarith [hr₂_le]
  have hk_r : (8192 : ℝ) * r ≤ k := by exact_mod_cast hk
  have hu_ge : 180 ≤ u := by
    rw [le_div_iff₀ (by positivity)]
    calc 180 * (64 * (r₂ : ℝ)) ≤ 180 * (64 * (2 / 3 * r)) := by gcongr
      _ = 15 / 16 * (8192 * r) := by ring
      _ ≤ 15 / 16 * k := by gcongr
      _ ≤ k₂ := hk₂
  have h16r : (16 : ℝ) * r₂ ≤ u ^ (r₂ - 1) := by
    have hpow2 : (r₂ : ℝ) ≤ (2 : ℝ) ^ (r₂ - 1) := by
      have : r₂ - 1 < 2 ^ (r₂ - 1) := Nat.lt_two_pow_self
      exact_mod_cast (show r₂ ≤ 2 ^ (r₂ - 1) by omega)
    have hexp : r₂ - 1 = (r₂ - 2) + 1 := by omega
    have hmono : (2 : ℝ) ^ (r₂ - 2) ≤ (180 : ℝ) ^ (r₂ - 2) :=
      pow_le_pow_left₀ (by positivity) (by norm_num) _
    have h180 : (16 : ℝ) * (2 : ℝ) ^ (r₂ - 1) ≤ (180 : ℝ) ^ (r₂ - 1) := by
      rw [hexp, pow_succ', pow_succ']
      linarith [show (0 : ℝ) ≤ (180 : ℝ) ^ (r₂ - 2) by positivity]
    have hu_pow : (180 : ℝ) ^ (r₂ - 1) ≤ u ^ (r₂ - 1) :=
      pow_le_pow_left₀ (by positivity) hu_ge _
    nlinarith
  have hk_eq_u : (k₂ : ℝ) = 64 * (r₂ : ℝ) * u := by
    have : (0 : ℝ) < r₂ := Nat.cast_pos.mpr (by omega)
    dsimp only [u]
    field_simp
  have h2k1 : 2 * (k₁ : ℝ) ≤ 16 * (r₂ : ℝ) * u := by
    have hru : (0 : ℝ) ≤ (r₂ : ℝ) * u := by positivity
    linarith
  have hmul : 16 * (r₂ : ℝ) * u ≤ u ^ r₂ := by
    conv_rhs => rw [show r₂ = (r₂ - 1) + 1 by omega, pow_succ]
    exact mul_le_mul_of_nonneg_right h16r (by positivity)
  linarith

private theorem behl_arith_ge3 {r k r₁ r₂ k₁ k₂ m t : ℕ}
    (hr₁_pos : 1 ≤ r₁) (hr₂_ge2 : 2 ≤ r₂) (hr_sum : r₁ + r₂ = r)
    (hr₁_le : 2 * r₁ ≤ r) (hr₂_le : 3 * r₂ ≤ 2 * r)
    (hk : 8192 * r ≤ k) (hk₁_le : (k₁ : ℝ) ≤ (k : ℝ) / 16)
    (hk₂ : (15 : ℝ) / 16 * k ≤ k₂) (hm_ge : (k : ℝ) / 32 ≤ m)
    (ht_ge : ((m : ℝ) / (r₁ : ℝ)) ^ r₁ ≤ t) :
    ((2 ^ k₁ : ℝ) * (2 : ℝ) ^ (-((k₂ : ℝ) / (64 * (r₂ : ℝ))) ^ r₂)) ^ t ≤
      (2 : ℝ) ^ (-((k : ℝ) / (64 * (r : ℝ))) ^ r) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  let u : ℝ := (k₂ : ℝ) / (64 * (r₂ : ℝ))
  let w : ℝ := (k : ℝ) / (64 * (r : ℝ))
  have hk₁_half : (k₁ : ℝ) ≤ (1 / 2 : ℝ) * u ^ r₂ :=
    k₁_le_half_ratio_pow hr₂_ge2 hr₂_le hk hk₁_le hk₂
  have hbase : (2 ^ k₁ : ℝ) * (2 : ℝ) ^ (-u ^ r₂) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ) * u ^ r₂) := by
    rw [← Real.rpow_natCast 2 k₁, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
  refine pow_le_two_rpow (by positivity) hbase ?_
  have hm_div : 4 * w ≤ (m : ℝ) / (r₁ : ℝ) := by
    have hr₁_half : (r₁ : ℝ) ≤ (r : ℝ) / 2 := by cast_linarith [hr₁_le]
    rw [le_div_iff₀ (by positivity)]
    calc 4 * w * (r₁ : ℝ) = (k / (16 * r)) * (r₁ : ℝ) := by
          dsimp only [w]
          ring
      _ ≤ (k / (16 * r)) * ((r : ℝ) / 2) := by gcongr
      _ = (k : ℝ) / 32 := by
          field_simp
          ring
      _ ≤ m := hm_ge
  have hu_div : (45 / 32 : ℝ) * w ≤ u := ratio_k₂_ge (by omega) hr₂_le hk₂
  have h1 : (4 * w) ^ r₁ ≤ (t : ℝ) := (pow_le_pow_left₀ (by positivity) hm_div r₁).trans ht_ge
  have h2 : ((45 / 32 : ℝ) * w) ^ r₂ ≤ u ^ r₂ := pow_le_pow_left₀ (by positivity) hu_div r₂
  have hcoef : (1 : ℝ) ≤ (1 / 2 : ℝ) * (4 : ℝ) ^ r₁ * (45 / 32 : ℝ) ^ r₂ := by
    have hc1 : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ r₁ := pow_le_pow_right₀ (by norm_num) hr₁_pos
    have hc2 : (45 / 32 : ℝ) ^ 2 ≤ (45 / 32 : ℝ) ^ r₂ := pow_le_pow_right₀ (by norm_num) hr₂_ge2
    nlinarith
  have hcomb : w ^ r ≤ (1 / 2 : ℝ) * u ^ r₂ * (t : ℝ) :=
    calc w ^ r = w ^ r₁ * w ^ r₂ := by rw [← pow_add, hr_sum]
      _ ≤ ((1 / 2 : ℝ) * (4 : ℝ) ^ r₁ * (45 / 32 : ℝ) ^ r₂) * (w ^ r₁ * w ^ r₂) :=
          le_mul_of_one_le_left (by positivity) hcoef
      _ = (1 / 2 : ℝ) * (((45 / 32 : ℝ) * w) ^ r₂) * ((4 * w) ^ r₁) := by
          rw [mul_pow, mul_pow]
          ring
      _ ≤ (1 / 2 : ℝ) * u ^ r₂ * (t : ℝ) := by gcongr
  linarith

private theorem cross_step_params {r k : ℕ} (hr2 : 2 ≤ r) (hk : 8192 * r ≤ k) :
    let r₁ := r / 2
    let k₁ := k / 16
    let k₂ := k - k₁
    let m := k₁ - (Nat.ceil ((k : ℝ) / (64 * (r : ℝ))) + 1)
    (k₁ : ℝ) ≤ (k : ℝ) / 16 ∧
      (15 : ℝ) / 16 * k ≤ k₂ ∧
      (k : ℝ) / 32 ≤ m ∧
      (2 ^ m : ℝ) ≤ ((2 : ℝ) ^ (-(k : ℝ) / (64 * (r : ℝ))) / 2) * (2 ^ k₁ : ℝ) ∧
      ((m : ℝ) / (r₁ : ℝ)) ^ r₁ ≤ (∑ i ∈ range (r₁ + 1), m.choose i : ℕ) := by
  intro r₁ k₁ k₂ m
  let ℓ : ℕ := Nat.ceil ((k : ℝ) / (64 * (r : ℝ))) + 1
  have hℓ_ge : (k : ℝ) / (64 * (r : ℝ)) + 1 ≤ ℓ := by
    push_cast [ℓ]
    linarith [Nat.le_ceil ((k : ℝ) / (64 * (r : ℝ)))]
  have hℓ_lt : (ℓ : ℝ) < (k : ℝ) / (64 * (r : ℝ)) + 2 := by
    push_cast [ℓ]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (k : ℝ) / (64 * r) by positivity)]
  have hk₁_gt : (k : ℝ) / 16 - 1 < k₁ := by cast_linarith [show k < 16 * (k₁ + 1) by omega]
  have hk₁_le : (k₁ : ℝ) ≤ (k : ℝ) / 16 := by cast_linarith [show 16 * k₁ ≤ k by omega]
  have hk₂_ge : (15 : ℝ) / 16 * k ≤ k₂ := by
    linarith [show (k₂ : ℝ) = (k : ℝ) - k₁ from Nat.cast_sub (by omega)]
  have hkr2 : (k : ℝ) / (64 * r) ≤ (k : ℝ) / 128 := by
    gcongr
    cast_linarith [hr2]
  have hk_big : 16384 ≤ k := by omega
  have hm_eq : (m : ℝ) = (k₁ : ℝ) - ℓ :=
    Nat.cast_sub (Nat.cast_lt.mp (show (ℓ : ℝ) < k₁ by cast_linarith [hk_big])).le
  have hm_ge : (k : ℝ) / 32 ≤ m := by cast_linarith [hk_big]
  have hdense : (2 ^ m : ℝ) ≤ ((2 : ℝ) ^ (-(k : ℝ) / (64 * (r : ℝ))) / 2) * (2 ^ k₁ : ℝ) := by
    rw [two_rpow_div_two, ← Real.rpow_natCast 2 m, ← Real.rpow_natCast 2 k₁,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
    rw [neg_div]
    linarith
  have hr₁_le_m : r₁ ≤ m :=
    Nat.cast_le.mp (show (r₁ : ℝ) ≤ m by cast_linarith [hk, show 2 * r₁ ≤ r by omega])
  have ht_ge : ((m : ℝ) / (r₁ : ℝ)) ^ r₁ ≤ (∑ i ∈ range (r₁ + 1), m.choose i : ℕ) :=
    (Cslib.div_pow_le_choose hr₁_le_m).trans <| Nat.cast_le.mpr <|
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self r₁))
  exact ⟨hk₁_le, hk₂_ge, hm_ge, hdense, ht_ge⟩

/-! ### Cross-Term Union Bound and Strong Induction on Degree -/

private noncomputable def polyCross {k₁ k₂ k r₁ r₂ r : ℕ} (hk : k₁ + k₂ = k) (hr : r₁ + r₂ ≤ r)
    (A : {T : Finset (Fin k₁) // #T ≤ r₁} → {T : Finset (Fin k₂) // #T ≤ r₂} → ZMod 2) :
    BitString k → ZMod 2 :=
  ∑ T₁, ∑ T₂, A T₁ T₂ • monomial (ZMod 2) (pairToSet hk hr T₁ T₂).val

private theorem polyCross_mergeBits {k₁ k₂ k r₁ r₂ r : ℕ} (hk : k₁ + k₂ = k) (hr : r₁ + r₂ ≤ r)
    (A : {T : Finset (Fin k₁) // #T ≤ r₁} → {T : Finset (Fin k₂) // #T ≤ r₂} → ZMod 2)
    (x₁ : BitString k₁) (x₂ : BitString k₂) :
    polyCross hk hr A (mergeBits hk x₁ x₂) = (polyRow A x₁).val x₂ := by
  simp only [polyCross, polyRow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun T₁ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun T₂ _ => ?_
  rw [monomial_pairToSet]
  ring

/-- Union bound over linearly independent `t`-tuples of rows for a fixed row-bias probability bound
`p` and dense-row threshold `2 ^ m`. -/
private theorem cross_union_bound {k₁ k₂ k r₁ r₂ r m : ℕ} (hk : k₁ + k₂ = k) (hr : r₁ + r₂ ≤ r)
    (h'' : BitString k → ZMod 2) {η p : ℝ} (hη : 0 ≤ η) (hp : 0 ≤ p)
    [Fintype (lowDegree (ZMod 2) (Fin k₂) r₂)]
    (hdense : (2 ^ m : ℝ) ≤ (η / 2) * (2 ^ k₁ : ℝ))
    (hrow : ∀ g : BitString k₂ → ZMod 2,
      (#({R : lowDegree (ZMod 2) (Fin k₂) r₂ | η / 2 ≤ |signBias (g + R.val)|} : Finset _) : ℝ) /
        (Fintype.card (lowDegree (ZMod 2) (Fin k₂) r₂) : ℝ) ≤ p) :
    let U := {T : Finset (Fin k₁) // #T ≤ r₁} → {T : Finset (Fin k₂) // #T ≤ r₂} → ZMod 2
    (#({A : U | η ≤ |signBias (h'' + polyCross hk hr A)|} : Finset _) : ℝ) / (Fintype.card U : ℝ) ≤
      ((2 ^ k₁ : ℝ) * p) ^ (∑ i ∈ range (r₁ + 1), m.choose i) := by
  classical
  intro U
  let t : ℕ := ∑ i ∈ range (r₁ + 1), m.choose i
  let XS : Finset (Fin t → BitString k₁) :=
    {xs | LinearIndependent (ZMod 2) (fun j => evalMonoVec (ZMod 2) r₁ (xs j))}
  let bad (xs : Fin t → BitString k₁) (j : Fin t) : Finset (lowDegree (ZMod 2) (Fin k₂) r₂) :=
    {R | η / 2 ≤ |signBias ((fun x₂ => h'' (mergeBits hk (xs j) x₂)) + R.val)|}
  have hsub : ({A : U | η ≤ |signBias (h'' + polyCross hk hr A)|} : Finset U) ⊆
      XS.biUnion fun xs =>
        {A : U | ∀ j, evalRows (r₁ := r₁) (k₂ := k₂) (r₂ := r₂) xs A j ∈ bad xs j} := by
    intro A hA
    have hcard_r : ((2 ^ m : ℕ) : ℝ) ≤
        (#({x₁ : BitString k₁ |
          η / 2 ≤ |signBias fun x₂ => (h'' + polyCross hk hr A) (mergeBits hk x₁ x₂)|} :
          Finset _) : ℝ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hdense.trans
        (card_filter_row_bias_ge hk (h'' + polyCross hk hr A) hη (mem_filter.mp hA).right)
    have hcard : 2 ^ m ≤ _ := Nat.cast_le.mp hcard_r
    obtain ⟨xs, hxs_mem, hxs_li⟩ :=
      exists_linearIndependent_evalMonoVec (ZMod 2) r₁ m _ hcard
    refine mem_biUnion.mpr ⟨xs, mem_filter.mpr ⟨mem_univ _, hxs_li⟩,
      mem_filter.mpr ⟨mem_univ _, fun j => mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
    have hj := (mem_filter.mp (hxs_mem j)).right
    have heq : (fun x₂ => (h'' + polyCross hk hr A) (mergeBits hk (xs j) x₂)) =
        (fun x₂ => h'' (mergeBits hk (xs j) x₂)) +
          (evalRows (r₁ := r₁) (k₂ := k₂) (r₂ := r₂) xs A j).val :=
      funext fun _ => by simp [evalRows, polyCross_mergeBits]
    rwa [← heq]
  have hcnt : (#({A : U | η ≤ |signBias (h'' + polyCross hk hr A)|} : Finset U) : ℝ) ≤
      ∑ xs ∈ XS, (#({A : U |
        ∀ j, evalRows (r₁ := r₁) (k₂ := k₂) (r₂ := r₂) xs A j ∈ bad xs j} : Finset U) : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have hstep : (#({A : U | η ≤ |signBias (h'' + polyCross hk hr A)|} : Finset U) : ℝ) /
      (Fintype.card U : ℝ) ≤ ∑ _xs ∈ XS, p ^ t := by
    refine (div_le_div_of_nonneg_right hcnt (Nat.cast_nonneg _)).trans ?_
    rw [sum_div]
    refine sum_le_sum fun xs hxs => ?_
    rw [fiber_prob_linear_surj _ (evalRows_surjective xs (mem_filter.mp hxs).right) (bad xs)]
    exact (prod_le_prod₀ (fun _ _ => by positivity) fun j _ => hrow _).trans_eq (by simp)
  have hXS : (#XS : ℝ) ≤ (2 ^ k₁ : ℝ) ^ t :=
    (Nat.cast_le.mpr (card_le_univ XS)).trans_eq (by simp [Fintype.card_bool])
  refine hstep.trans ?_
  rw [sum_const, nsmul_eq_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right hXS (pow_nonneg hp t)

private theorem cross_bias_step {r k : ℕ} (hr2 : 2 ≤ r) (hk : 8192 * r ≤ k)
    (ih : ∀ r' < r, ∀ k', 1 ≤ r' → 8192 * r' ≤ k' → ∀ h' : BitString k' → ZMod 2,
      ∀ [Fintype (lowDegree (ZMod 2) (Fin k') r')],
      (#({P : lowDegree (ZMod 2) (Fin k') r' |
          (2 : ℝ) ^ (-(k' : ℝ) / (64 * (r' : ℝ))) ≤ |signBias (h' + P.val)|} : Finset _) : ℝ) /
        (Fintype.card (lowDegree (ZMod 2) (Fin k') r') : ℝ) ≤
        (2 : ℝ) ^ (-((k' : ℝ) / (64 * (r' : ℝ))) ^ r'))
    (h'' : BitString k → ZMod 2) :
    let r₁ := r / 2
    let r₂ := r - r₁
    let k₁ := k / 16
    let k₂ := k - k₁
    let U := {T : Finset (Fin k₁) // #T ≤ r₁} → {T : Finset (Fin k₂) // #T ≤ r₂} → ZMod 2
    (#({A : U | (2 : ℝ) ^ (-(k : ℝ) / (64 * (r : ℝ))) ≤
        |signBias (h'' + polyCross (show k₁ + k₂ = k by omega)
          (show r₁ + r₂ ≤ r by omega) A)|} : Finset _) : ℝ) / (Fintype.card U : ℝ) ≤
      (2 : ℝ) ^ (-((k : ℝ) / (64 * (r : ℝ))) ^ r) := by
  classical
  intro r₁ r₂ k₁ k₂ U
  have hk_sum : k₁ + k₂ = k := by omega
  have hr_sum : r₁ + r₂ = r := by omega
  let η : ℝ := (2 : ℝ) ^ (-(k : ℝ) / (64 * (r : ℝ)))
  let m : ℕ := k₁ - (Nat.ceil ((k : ℝ) / (64 * (r : ℝ))) + 1)
  obtain ⟨hk₁_le, hk₂_ge, hm_ge, hdense, ht_ge⟩ := cross_step_params hr2 hk
  have hη_pos : 0 < η := by positivity
  by_cases hr₂_1 : r₂ = 1
  · obtain rfl : r = 2 := by omega
    have hmt : (m : ℝ) ≤ (∑ i ∈ range (r₁ + 1), m.choose i : ℕ) := by simpa [r₁, m] using ht_ge
    refine (cross_union_bound hk_sum hr_sum.le h'' hη_pos.le (by positivity) hdense fun g =>
        ?_).trans (behl_arith_r2 (by omega) hk₁_le hk₂_ge (hm_ge.trans hmt))
    dsimp only [r₂, r₁]
    simpa only [Fintype.card_fin] using
      card_lowDegree_one_add_bias_ge_le g (show 0 < η / 2 by positivity)
  · refine (cross_union_bound hk_sum hr_sum.le h'' hη_pos.le (by positivity) hdense fun g =>
        ?_).trans
      (behl_arith_ge3 (by omega) (by omega) hr_sum (by omega) (by omega) hk hk₁_le hk₂_ge hm_ge
        ht_ge)
    have hk₂_ih : 8192 * r₂ ≤ k₂ := by omega
    have hth := behl_thresh_ge3 (show 1 ≤ r₂ by omega) (by omega) hk hk₂_ge
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun R hR =>
      mem_filter.mpr ⟨mem_univ _, hth.trans (mem_filter.mp hR).right⟩))
      (Nat.cast_nonneg _)).trans (ih r₂ (by omega) k₂ (by omega) hk₂_ih g)

private theorem avg_over_product_equiv {P U V : Type*} [Fintype P] [Finite U] [Fintype V]
    [Nonempty U] (e : U × V ≃ P) (pred : P → Prop) [DecidablePred pred] {B : ℝ}
    (hslice : ∀ u : U, (#({v : V | pred (e (u, v))} : Finset V) : ℝ) / (Fintype.card V : ℝ) ≤ B) :
    (#({p : P | pred p} : Finset P) : ℝ) / (Fintype.card P : ℝ) ≤ B := by
  classical
  cases nonempty_fintype U
  have hcardP : Fintype.card P = Fintype.card U * Fintype.card V := by
    rw [← Fintype.card_congr e, Fintype.card_prod]
  have hcnt :
      #({p : P | pred p} : Finset P) = ∑ u : U, #({v : V | pred (e (u, v))} : Finset V) := by
    have h1 : #({p : P | pred p} : Finset P) = #({q : U × V | pred (e q)} : Finset (U × V)) :=
      Finset.card_bij (fun p _ => e.symm p)
        (fun p hp => mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hp).right⟩)
        (fun _ _ _ _ h => e.symm.injective h)
        (fun q hq => ⟨e q, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).right⟩,
          e.symm_apply_apply q⟩)
    rw [h1, card_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => (card_filter _ _).symm
  have hU : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  rw [hcnt, hcardP, Nat.cast_sum, Nat.cast_mul, mul_comm (Fintype.card U : ℝ), ← div_div, sum_div]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun u _ => hslice u) hU.le).trans_eq ?_
  simp [mul_div_cancel_left₀ _ hU.ne']

private theorem card_lowDegree_add_bias_ge_div_le_fin (r k : ℕ) (hr : 1 ≤ r) (hk : 8192 * r ≤ k)
    (h : BitString k → ZMod 2) [Fintype (lowDegree (ZMod 2) (Fin k) r)] :
    (#({P : lowDegree (ZMod 2) (Fin k) r |
        (2 : ℝ) ^ (-(k : ℝ) / (64 * (r : ℝ))) ≤ |signBias (h + P.val)|} : Finset _) : ℝ) /
      (Fintype.card (lowDegree (ZMod 2) (Fin k) r) : ℝ) ≤
      (2 : ℝ) ^ (-((k : ℝ) / (64 * (r : ℝ))) ^ r) := by
  classical
  induction r using Nat.strong_induction_on generalizing k with
  | ind r ih =>
    by_cases hr1 : r = 1
    · subst hr1
      let η : ℝ := (2 : ℝ) ^ (-(k : ℝ) / (64 * ((1 : ℕ) : ℝ)))
      refine (card_lowDegree_one_add_bias_ge_le h (show 0 < η by positivity)).trans ?_
      have hη2 : η ^ 2 = (2 : ℝ) ^ (-(k : ℝ) / 32) := by
        simp only [η, Nat.cast_one, mul_one, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
      rw [Fintype.card_fin, hη2, ← Real.rpow_natCast 2 k,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), one_div,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
      simp only [Nat.cast_one, mul_one, pow_one]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    · have hr2 : 2 ≤ r := by omega
      have hk_sum : k / 16 + (k - k / 16) = k := by omega
      have hr_le : r / 2 + (r - r / 2) ≤ r := by omega
      refine avg_over_product_equiv (decompEquiv hk_sum hr_le) _ fun u => ?_
      refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun A hA => ?_))
        (Nat.cast_nonneg _)).trans
        (cross_bias_step hr2 hk ih (h + ∑ T, u T • monomial (ZMod 2) T.val.val))
      simpa only [mem_filter, mem_univ, true_and, decompEquiv_val, polyCross, add_assoc] using hA

/-! ### Main Theorems over Arbitrary Finite Coordinate Types -/

private def reindexLowDegreeEquiv {ι κ : Type*} (e : ι ≃ κ) (r : ℕ) :
    lowDegree (ZMod 2) κ r ≃ lowDegree (ZMod 2) ι r where
  toFun P := ⟨fun x => P.val (x ∘ e.symm),
    comp_mem_lowDegree (fun i => bitVal_mem_lowDegree (e.symm i)) P.property⟩
  invFun Q := ⟨fun y => Q.val (y ∘ e),
    comp_mem_lowDegree (fun i => bitVal_mem_lowDegree (e i)) Q.property⟩
  left_inv P := Subtype.ext <| funext fun y => congrArg P.val (funext fun _ => by simp)
  right_inv Q := Subtype.ext <| funext fun x => congrArg Q.val (funext fun _ => by simp)

/-- **Explicit-constant exponential bias and correlation concentration for random low-degree
`𝔽₂`-polynomials**: for any finite coordinate type `ι`, any degree `1 ≤ r` with
`8192 * r ≤ Fintype.card ι`, and any fixed Boolean function `h : (ι → Bool) → ZMod 2`, a uniformly
random polynomial `P ∈ lowDegree (ZMod 2) ι r` satisfies `|signBias (h + P)| ≥ 2 ^ (-|ι| / (64 r))`
with probability at most `2 ^ (-(|ι| / (64 r)) ^ r)`.

This is an explicit-constant variant of [BenEliezerHodLovett2012, ECCC TR08-080, Lemma 2], fixing
`8192 * r ≤ |ι|`, threshold `2 ^ (-|ι| / (64 r))`, and tail exponent `-(|ι| / (64 r)) ^ r` in place
of unspecified constants `c₁(ε), c₂(ε) > 0` across `1 ≤ r ≤ (1 - ε) |ι|` with tail exponent
`-c₂ ∑_{i ≤ r} C(|ι|, i)` (matching `Θ_r(∑_{i ≤ r} C(|ι|, i))` for fixed `r`, while weaker by a
factor exponential in `r` as `r` grows). -/
theorem card_lowDegree_add_bias_ge_div_le {ι : Type*} [Fintype ι]
    {r : ℕ} (hr : 1 ≤ r) (hk : 8192 * r ≤ Fintype.card ι) (h : (ι → Bool) → ZMod 2)
    [Fintype (lowDegree (ZMod 2) ι r)] :
    (#({P : lowDegree (ZMod 2) ι r |
        (2 : ℝ) ^ (-(Fintype.card ι : ℝ) / (64 * (r : ℝ))) ≤
          |signBias (h + P.val)|} : Finset _) : ℝ) /
      (Fintype.card (lowDegree (ZMod 2) ι r) : ℝ) ≤
      (2 : ℝ) ^ (-((Fintype.card ι : ℝ) / (64 * (r : ℝ))) ^ r) := by
  classical
  set k := Fintype.card ι
  let e : ι ≃ Fin k := Fintype.equivFin ι
  let pEqv := reindexLowDegreeEquiv e r
  let h' : BitString k → ZMod 2 := fun y => h (y ∘ e)
  have hbias (P : lowDegree (ZMod 2) (Fin k) r) :
      signBias (h + (pEqv P).val) = signBias (h' + P.val) := by
    simp only [signBias_eq_sum, Fintype.card_fin]
    congr 1
    exact Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl Bool)) _ _ fun x =>
      congrArg (signVal ∘ bitEquiv) <| by
        change h x + P.val (x ∘ e.symm) = h ((x ∘ e.symm) ∘ e) + P.val (x ∘ e.symm)
        congr 2
        funext i
        simp
  have hcnt : #({Q : lowDegree (ZMod 2) ι r |
        (2 : ℝ) ^ (-(k : ℝ) / (64 * (r : ℝ))) ≤ |signBias (h + Q.val)|} : Finset _) =
      #({P : lowDegree (ZMod 2) (Fin k) r |
        (2 : ℝ) ^ (-(k : ℝ) / (64 * (r : ℝ))) ≤ |signBias (h' + P.val)|} : Finset _) :=
    Finset.card_bij (fun Q _ => pEqv.symm Q)
      (fun Q hQ => mem_filter.mpr ⟨mem_univ _, by
        simpa [← hbias (pEqv.symm Q)] using (mem_filter.mp hQ).right⟩)
      (fun _ _ _ _ h => pEqv.symm.injective h)
      (fun P hP => ⟨pEqv P, mem_filter.mpr ⟨mem_univ _, by
        simpa [hbias P] using (mem_filter.mp hP).right⟩, pEqv.symm_apply_apply P⟩)
  rw [hcnt, ← Fintype.card_congr pEqv]
  exact card_lowDegree_add_bias_ge_div_le_fin r k hr hk h'

/-- **Explicit-constant exponential bias concentration for uniformly random low-degree
`𝔽₂`-polynomials**: the unshifted (`h = 0`) specialization of `card_lowDegree_add_bias_ge_div_le`
(cf. [BenEliezerHodLovett2012, ECCC TR08-080, Lemma 2], with the same explicit-constant scope
`8192 * r ≤ |ι|` and tail exponent `-(|ι| / (64 r)) ^ r`): for any finite coordinate type `ι` and
degree `1 ≤ r` with `8192 * r ≤ Fintype.card ι`, a uniformly random polynomial
`P ∈ lowDegree (ZMod 2) ι r` has `|signBias P| ≥ 2 ^ (-|ι| / (64 r))` with probability at most
`2 ^ (-(|ι| / (64 r)) ^ r)`. -/
theorem card_lowDegree_bias_ge_div_le {ι : Type*} [Fintype ι]
    {r : ℕ} (hr : 1 ≤ r) (hk : 8192 * r ≤ Fintype.card ι)
    [Fintype (lowDegree (ZMod 2) ι r)] :
    (#({P : lowDegree (ZMod 2) ι r |
        (2 : ℝ) ^ (-(Fintype.card ι : ℝ) / (64 * (r : ℝ))) ≤ |signBias P.val|} : Finset _) : ℝ) /
      (Fintype.card (lowDegree (ZMod 2) ι r) : ℝ) ≤
      (2 : ℝ) ^ (-((Fintype.card ι : ℝ) / (64 * (r : ℝ))) ^ r) := by
  simpa only [zero_add] using card_lowDegree_add_bias_ge_div_le hr hk 0

end Cslib.BitString
