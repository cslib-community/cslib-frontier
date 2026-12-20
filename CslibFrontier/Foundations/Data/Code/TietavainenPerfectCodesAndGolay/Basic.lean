/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.Krawtchouk
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Foundations for Perfect Codes, Steiner Systems, and Lloyd's Polynomial

This module defines `Real`-free Hamming weight and distance on `Fin n → α`, unrestricted
(not necessarily linear) `e`-perfect codes (`IsPerfectCode`), Steiner systems `S(t, k, v)`
(`IsSteinerSystem`), and Lloyd's polynomial `lloydPoly q n e ∈ ℚ[X]`.

It establishes the exact Hamming sphere-packing law (`card_mul_sphereVol_eq_of_isPerfectCode`),
minimum-distance characterizations of perfect codes, Steiner-system block-count identities,
and general finite-field linear-code puncturing and self-duality machinery shared by the binary
and ternary Golay code constructions.

## Main definitions

* `Cslib.Code.TietavainenGolay.codeWordWeight`, `Cslib.Code.TietavainenGolay.codeWordDist`:
  computable Hamming weight and distance on `Fin n → α` without importing `Real`.
* `Cslib.Code.TietavainenGolay.IsPerfectCode`: partition of `Fin n → α` by closed Hamming balls
  of radius `e`.
* `Cslib.Code.TietavainenGolay.IsSteinerSystem`: Steiner system `S(t, k, v)` on `Fin v`.
* `Cslib.Code.TietavainenGolay.lloydPoly`: Lloyd's polynomial
  `Ψ_e(X; n, q) = ∑_{j=0}^e K_j(X; n, q) ∈ ℚ[X]`.
* `Cslib.Code.TietavainenGolay.IsLinearPerfectCode`: bundled invariants of a linear `e`-perfect
  `[m, k, ≥ d]_p` code over `ZMod p`.
* `Cslib.Code.TietavainenGolay.punctureLin`: coordinate-puncturing linear map on `Fin (m + 1) → F`.

## Main results

* `Cslib.Code.TietavainenGolay.card_mul_sphereVol_eq_of_isPerfectCode`: exact sphere-packing
  cardinality identity for every `e`-perfect code over a finite alphabet.
* `Cslib.Code.TietavainenGolay.selfDual_of_range_injective`: self-duality criterion for an
  injective half-dimension isotropic encoding map.
* `Cslib.Code.TietavainenGolay.puncture_perfectCode_at`: puncturing an extended
  `[m + 1, k, ≥ 2e + 2]_p` linear code with exact sphere-packing parameters yields an `e`-perfect
  `[m, k, ≥ 2e + 1]_p` code.

## Implementation notes

* All definitions avoid `Real` (checked by `assert_not_exists Real`) so that sphere-packing,
  Golay, and Krawtchouk arguments remain purely combinatorial and rational-algebraic.
* `IsLinearPerfectCode` packages the finrank, minimum-weight, cardinality, and perfection
  invariants of a punctured linear code as a `Prop`-valued structure, avoiding repeated conjunction
  unpacking in the binary and ternary Golay constructions.
-/

assert_not_exists Real

public section

namespace Cslib.Code.TietavainenGolay

open Finset

universe u

/-! ### Hamming Weight, Distance, and Unrestricted Perfect Codes -/

section Metric

/-- Computable Hamming weight of a word in `Fin n → α` (zero `Real` dependency). -/
@[expose] def codeWordWeight {α : Type u} [Zero α] [DecidableEq α] {n : ℕ}
    (x : Fin n → α) : ℕ :=
  (univ.filter fun i : Fin n => x i ≠ 0).card

variable {α : Type u} [DecidableEq α] {n : ℕ}

/-- Computable Hamming distance between two words in `Fin n → α` (zero `Real` dependency). -/
@[expose] def codeWordDist (x y : Fin n → α) : ℕ :=
  (univ.filter fun i : Fin n => x i ≠ y i).card

/-- An unrestricted (not necessarily linear) finite code `C : Finset (Fin n → α)` is *`e`-perfect*
if the closed Hamming balls of radius `e` around codewords `c ∈ C` partition `Fin n → α`. -/
@[expose] def IsPerfectCode (e : ℕ) (C : Finset (Fin n → α)) : Prop :=
  ∀ z : Fin n → α, ∃! c : Fin n → α, c ∈ C ∧ codeWordDist z c ≤ e

/-- Symmetry of Hamming distance `codeWordDist`. -/
lemma codeWordDist_comm (x y : Fin n → α) :
    codeWordDist x y = codeWordDist y x := by
  simp only [codeWordDist, ne_comm]

/-- Hamming distance is bounded above by the word length `n`. -/
lemma codeWordDist_le_length (x y : Fin n → α) :
    codeWordDist x y ≤ n := by
  simpa [codeWordDist] using Finset.card_filter_le (univ : Finset (Fin n)) (fun i => x i ≠ y i)

/-- Triangle inequality for `codeWordDist`. -/
lemma codeWordDist_triangle (x y z : Fin n → α) :
    codeWordDist x z ≤ codeWordDist x y + codeWordDist y z :=
  (Finset.card_le_card fun i hi => by
    simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
    grind).trans (Finset.card_union_le _ _)

/-- The zero word has Hamming weight `0`. -/
lemma codeWordWeight_zero [Zero α] :
    codeWordWeight (0 : Fin n → α) = 0 := by
  simp [codeWordWeight]

/-- Hamming weight vanishes if and only if the word is `0`. -/
lemma codeWordWeight_eq_zero [Zero α] {x : Fin n → α} :
    codeWordWeight x = 0 ↔ x = 0 := by
  simp [codeWordWeight, funext_iff]

/-- Hamming distance to `0` equals Hamming weight. -/
lemma codeWordDist_zero [Zero α] (x : Fin n → α) :
    codeWordDist x 0 = codeWordWeight x := rfl

/-- Over an additive group, Hamming distance equals the weight of the difference. -/
lemma codeWordDist_sub [AddGroup α] (x y : Fin n → α) :
    codeWordDist x y = codeWordWeight (x - y) := by
  simp only [codeWordDist, codeWordWeight, Pi.sub_apply, sub_ne_zero]

/-- Fibers of a function `f` over distinct values in `t` are pairwise disjoint. -/
lemma pairwiseDisjoint_filter_eq {β γ : Type*} [DecidableEq γ]
    (s : Finset β) (t : Finset γ) (f : β → γ) :
    Set.PairwiseDisjoint (t : Set γ) (fun b => s.filter fun a => f a = b) :=
  fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h₁ h₂ =>
    hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)

/-- Decomposition of the Hamming sphere of radius `j` into coordinate-difference fibers. -/
lemma sphere_eq_biUnion_fibers [Fintype α] (c : Fin n → α) (j : ℕ) :
    (univ.filter fun z : Fin n → α => codeWordDist z c = j) =
      (univ.powersetCard j).biUnion fun Δ =>
        univ.filter fun z : Fin n → α => (univ.filter fun i => z i ≠ c i) = Δ := by
  ext z
  simp [codeWordDist]

/-- Equivalence between words differing from `c` on exact coordinate set `Δ` and non-`c i` choices
on `Δ`. -/
@[expose] def sphereFiberEquiv [Fintype α] (c : Fin n → α) (Δ : Finset (Fin n)) :
    {z : Fin n → α // z ∈ univ.filter fun z : Fin n → α =>
      (univ.filter fun i => z i ≠ c i) = Δ} ≃
      (∀ i : Δ, {a : α // a ≠ c i.val}) where
  toFun z i := ⟨z.val i.val, by
    have hz := (Finset.mem_filter.mp z.property).right
    have hi : i.val ∈ univ.filter (fun k => z.val k ≠ c k) := by
      rw [hz]
      exact i.property
    exact (Finset.mem_filter.mp hi).right⟩
  invFun g := ⟨fun i => if hi : i ∈ Δ then (g ⟨i, hi⟩).val else c i, by
    simp only [mem_filter, mem_univ, true_and]
    ext i
    simp only [mem_filter, mem_univ, true_and]
    by_cases hi : i ∈ Δ
    · simp [hi, (g ⟨i, hi⟩).property]
    · simp [hi]⟩
  left_inv z := by
    ext i
    have hz := (Finset.mem_filter.mp z.property).right
    by_cases hi : i ∈ Δ
    · simp [hi]
    · simp only [hi, dite_false]
      by_contra hne
      have hi_mem : i ∈ univ.filter (fun k => z.val k ≠ c k) :=
        Finset.mem_filter.mpr ⟨mem_univ i, Ne.symm hne⟩
      rw [hz] at hi_mem
      exact hi hi_mem
  right_inv g := by
    ext i
    simp [i.property]

/-- Cardinality of the closed Hamming ball of radius `e` around any center `c`. -/
private lemma card_ball_eq [Fintype α] (c : Fin n → α) (e : ℕ) :
    (univ.filter fun z : Fin n → α => codeWordDist z c ≤ e).card =
      ∑ j ∈ range (e + 1), n.choose j * (Fintype.card α - 1) ^ j := by
  rw [show (univ.filter fun z : Fin n → α => codeWordDist z c ≤ e) =
      (range (e + 1)).biUnion fun j => univ.filter fun z => codeWordDist z c = j by
    ext z
    simp, card_biUnion (pairwiseDisjoint_filter_eq _ _ _)]
  refine sum_congr rfl fun j _ => ?_
  rw [sphere_eq_biUnion_fibers c j, card_biUnion (pairwiseDisjoint_filter_eq _ _ _)]
  have hfiber : ∀ Δ ∈ (univ : Finset (Fin n)).powersetCard j,
      (univ.filter fun z : Fin n → α => (univ.filter fun i => z i ≠ c i) = Δ).card =
        (Fintype.card α - 1) ^ j := fun Δ hΔ => by
    rw [← Fintype.card_coe, Fintype.card_congr (sphereFiberEquiv c Δ), Fintype.card_pi]
    simp [Fintype.card_subtype_compl, (mem_powersetCard.mp hΔ).2]
  simp [sum_congr rfl hfiber]

/-- Exact sphere-packing cardinality law for every `e`-perfect code over a finite alphabet `α`. -/
theorem card_mul_sphereVol_eq_of_isPerfectCode {α : Type u} [Fintype α] [DecidableEq α]
    {n e : ℕ} {C : Finset (Fin n → α)} (hC : IsPerfectCode e C) :
    C.card * (∑ j ∈ range (e + 1), n.choose j * (Fintype.card α - 1) ^ j) =
      Fintype.card α ^ n := by
  have hdisj : Set.PairwiseDisjoint (C : Set (Fin n → α))
      (fun c => univ.filter fun z : Fin n → α => codeWordDist z c ≤ e) :=
    fun c₁ h₁ c₂ h₂ hne => disjoint_left.mpr fun z hz₁ hz₂ =>
      hne ((hC z).unique ⟨h₁, (mem_filter.mp hz₁).2⟩ ⟨h₂, (mem_filter.mp hz₂).2⟩)
  have huniv :
      (C.biUnion fun c => univ.filter fun z : Fin n → α => codeWordDist z c ≤ e) = univ := by
    ext z
    simpa using (hC z).exists
  have hcard := congrArg Finset.card huniv
  rw [card_biUnion hdisj, sum_congr rfl fun c _ => card_ball_eq c e] at hcard
  simpa using hcard

/-- A code with minimum pairwise distance at least `2e + 1` that meets the sphere-packing bound
with equality is `e`-perfect. -/
lemma isPerfectCode_of_minDist_of_card [Fintype α]
    {e : ℕ} {C : Finset (Fin n → α)}
    (hd : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → 2 * e + 1 ≤ codeWordDist c₁ c₂)
    (hcard : C.card * (∑ j ∈ range (e + 1), n.choose j * (Fintype.card α - 1) ^ j) =
      Fintype.card α ^ n) :
    IsPerfectCode e C := by
  have huniq : ∀ z c₁ c₂, c₁ ∈ C → codeWordDist z c₁ ≤ e →
      c₂ ∈ C → codeWordDist z c₂ ≤ e → c₁ = c₂ := fun z c₁ c₂ h₁ d₁ h₂ d₂ => by
    by_contra hne
    have := hd c₁ h₁ c₂ h₂ hne
    have := codeWordDist_triangle c₁ z c₂
    rw [codeWordDist_comm c₁ z] at this
    omega
  have hbi_eq :
      (C.biUnion fun c => univ.filter fun z : Fin n → α => codeWordDist z c ≤ e) = univ := by
    refine eq_univ_of_card _ ?_
    rw [card_biUnion fun c₁ h₁ c₂ h₂ hne => disjoint_left.mpr fun z hz₁ hz₂ =>
      hne (huniq z c₁ c₂ h₁ (mem_filter.mp hz₁).2 h₂ (mem_filter.mp hz₂).2),
      sum_congr rfl fun c _ => card_ball_eq c e]
    simpa using hcard
  intro z
  obtain ⟨c, hcC, hzc⟩ := mem_biUnion.mp (hbi_eq ▸ mem_univ z)
  exact ⟨c, ⟨hcC, (mem_filter.mp hzc).2⟩, fun c' ⟨hc'C, hzc'⟩ =>
    huniq z c' c hc'C hzc' hcC (mem_filter.mp hzc).2⟩

/-- Distinct codewords in an `e`-perfect code lie at Hamming distance at least `2e + 1`. -/
lemma minDist_of_isPerfectCode {e : ℕ}
    {C : Finset (Fin n → α)} (hC : IsPerfectCode e C)
    {c₁ c₂ : Fin n → α} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (hne : c₁ ≠ c₂) :
    2 * e + 1 ≤ codeWordDist c₁ c₂ := by
  by_contra hlt
  let D : Finset (Fin n) := univ.filter fun i => c₁ i ≠ c₂ i
  obtain ⟨S, hSD, hScard⟩ := exists_subset_card_eq (Nat.min_le_right e D.card)
  let z : Fin n → α := fun i => if i ∈ S then c₂ i else c₁ i
  have hz1 : codeWordDist z c₁ ≤ e := by
    have hsub : (univ.filter fun i => z i ≠ c₁ i) ⊆ S := fun i hi => by
      by_contra hiS
      exact (mem_filter.mp hi).2 (ite_eq_right hiS)
    exact (card_le_card hsub).trans (hScard.trans_le (Nat.min_le_left e D.card))
  have hz2 : codeWordDist z c₂ ≤ e := by
    have hsub : (univ.filter fun i => z i ≠ c₂ i) ⊆ D \ S := fun i hi => by
      have hne' : z i ≠ c₂ i := (mem_filter.mp hi).2
      have hiS : i ∉ S := fun h => hne' (ite_eq_left h)
      exact mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨mem_univ i, (ite_eq_right hiS).symm.trans_ne hne'⟩, hiS⟩
    have hle : codeWordDist z c₂ ≤ D.card - S.card :=
      (card_le_card hsub).trans_eq (card_sdiff_of_subset hSD)
    have : D.card = codeWordDist c₁ c₂ := rfl
    omega
  exact hne ((hC z).unique ⟨hc₁, hz1⟩ ⟨hc₂, hz2⟩)

end Metric

/-! ### Steiner Systems and Lloyd's Polynomial -/

/-- A *Steiner system `S(t, k, v)`* on `Fin v`: a family `ℬ` of `k`-subsets of `Fin v` such that
every `t`-subset of `Fin v` is contained in a unique block `B ∈ ℬ`. -/
@[expose] def IsSteinerSystem (t k v : ℕ) (ℬ : Finset (Finset (Fin v))) : Prop :=
  (∀ B ∈ ℬ, B.card = k) ∧
  ∀ T : Finset (Fin v), T.card = t → ∃! B : Finset (Fin v), B ∈ ℬ ∧ T ⊆ B

/-- Double-counting identity `|ℬ| * C(k, t) = C(v, t)` for any Steiner system `S(t, k, v)`. -/
private lemma card_mul_choose_of_isSteinerSystem {t k v : ℕ} {ℬ : Finset (Finset (Fin v))}
    (hS : IsSteinerSystem t k v ℬ) :
    ℬ.card * k.choose t = v.choose t := by
  have hdisj : Set.PairwiseDisjoint (ℬ : Set (Finset (Fin v))) (fun B => B.powersetCard t) :=
    fun B₁ h₁ B₂ h₂ hne => disjoint_left.mpr fun T hT₁ hT₂ => by
      rw [mem_powersetCard] at hT₁ hT₂
      exact hne ((hS.2 T hT₁.2).unique ⟨h₁, hT₁.1⟩ ⟨h₂, hT₂.1⟩)
  have hbi : ℬ.biUnion (fun B => B.powersetCard t) = (univ : Finset (Fin v)).powersetCard t := by
    ext T
    simp only [mem_biUnion, mem_powersetCard, subset_univ, true_and]
    exact ⟨fun ⟨_, _, _, hT⟩ => hT, fun hT => let ⟨B, hB, _⟩ := hS.2 T hT; ⟨B, hB.1, hB.2, hT⟩⟩
  have hcard := congrArg Finset.card hbi
  rw [card_biUnion hdisj, sum_congr rfl fun B hB => by rw [card_powersetCard, hS.1 B hB]] at hcard
  simpa using hcard

/-- Exact block count of a Steiner system `S(t, k, v)` given a witness `b * C(k, t) = C(v, t)`. -/
lemma card_of_isSteinerSystem_eq {t k v b : ℕ} {ℬ : Finset (Finset (Fin v))}
    (hS : IsSteinerSystem t k v ℬ) (hpos : 0 < k.choose t) (heq : b * k.choose t = v.choose t) :
    ℬ.card = b :=
  Nat.eq_of_mul_eq_mul_right hpos ((card_mul_choose_of_isSteinerSystem hS).trans heq.symm)

/-- Lloyd's polynomial `Ψ_e(X; n, q) = ∑_{j=0}^e K_j(X; n, q) ∈ ℚ[X]`. -/
@[expose] noncomputable def lloydPoly (q n e : ℕ) : Polynomial ℚ :=
  ∑ j ∈ range (e + 1), Polynomial.krawtchoukPoly ℚ (q : ℚ) n j

/-! ### Small Prime-Field Arithmetic and Binary Weight Identities -/

section SmallPrimeFields

/-- Weight identity for the sum of two binary words in terms of their common support. -/
lemma codeWordWeight_add_zmod2 {m : ℕ} (x y : Fin m → ZMod 2) :
    codeWordWeight (x + y) +
      2 * (univ.filter fun i : Fin m => x i ≠ 0 ∧ y i ≠ 0).card =
      codeWordWeight x + codeWordWeight y := by
  simp only [codeWordWeight, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  exact (by decide : ∀ a b : ZMod 2,
    (if a + b ≠ 0 then 1 else 0) + 2 * (if a ≠ 0 ∧ b ≠ 0 then 1 else 0) =
      (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0)) (x i) (y i)

/-- Over `ZMod 2`, Hamming distance equals the weight of the sum. -/
lemma codeWordDist_zmod2_eq_weight_add {m : ℕ} (x y : Fin m → ZMod 2) :
    codeWordDist x y = codeWordWeight (x + y) := by
  rw [codeWordDist_sub, show x - y = x + y from funext fun i =>
    (by decide : ∀ a b : ZMod 2, a - b = a + b) (x i) (y i)]

end SmallPrimeFields

/-! ### Linear-Code Self-Duality, Puncturing, and Support Steiner Systems -/

section LinearCodes

/-- An injective linear map from `Fin k → F` to `Fin (2k) → F` whose image is isotropic has
self-dual range. -/
lemma selfDual_of_range_injective {F : Type u} [Field F] {k n : ℕ}
    (f : (Fin k → F) →ₗ[F] (Fin n → F)) (hf : Function.Injective f)
    (hkn : 2 * k = n)
    (horth : ∀ a b : Fin k → F, dotProduct (f a) (f b) = 0) :
    ∀ y : Fin n → F, (∀ c ∈ LinearMap.range f, dotProduct c y = 0) ↔ y ∈ LinearMap.range f := by
  have hvec : ∀ {p q} (h : (Fin p → F) →ₗ[F] (Fin q → F)) (x : Fin p → F),
      h x = Matrix.vecMul x (Matrix.of fun r i => h (Pi.single r 1) i) := fun h x => by
    conv_lhs => rw [show x = ∑ r, x r • Pi.single r (1 : F) by
      ext i
      simp [Pi.single_apply]]
    ext i
    simp [Matrix.vecMul, dotProduct]
  obtain ⟨g, hgf⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  let A : Matrix (Fin k) (Fin n) F := Matrix.of fun r i => f (Pi.single r 1) i
  let B : Matrix (Fin n) (Fin k) F := Matrix.of fun i r => g (Pi.single i 1) r
  have hAB : A * B = 1 := by
    ext r s
    change Matrix.vecMul (f (Pi.single r 1)) B s = (1 : Matrix (Fin k) (Fin k) F) r s
    have hgf_r : g (f (Pi.single r 1)) = Pi.single r 1 := LinearMap.congr_fun hgf (Pi.single r 1)
    rw [← hvec g, hgf_r, Pi.single_apply, Matrix.one_apply]
    grind
  let check : (Fin n → F) →ₗ[F] (Fin k → F) :=
    { toFun := A.mulVec
      map_add' := A.mulVec_add
      map_smul' := fun s y => A.mulVec_smul s y }
  have hker_eq : ∀ y : Fin n → F,
      y ∈ LinearMap.ker check ↔ ∀ c ∈ LinearMap.range f, dotProduct c y = 0 := fun y =>
    ⟨fun hy _ ⟨a, ha⟩ => by
      rw [← ha, hvec f, ← Matrix.dotProduct_mulVec a A y,
        show A.mulVec y = 0 from LinearMap.mem_ker.mp hy, dotProduct_zero],
     fun hy => LinearMap.mem_ker.mpr <| funext fun r => hy _ ⟨Pi.single r 1, rfl⟩⟩
  have hsum := LinearMap.finrank_range_add_finrank_ker check
  rw [LinearMap.range_eq_top.mpr fun b => ⟨B.mulVec b, by simp [check, Matrix.mulVec_mulVec, hAB]⟩,
    finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hsum
  have hfr : Module.finrank F (LinearMap.range f) = Module.finrank F (LinearMap.ker check) := by
    rw [LinearMap.finrank_range_of_inj hf, Module.finrank_fin_fun]
    omega
  have heq : LinearMap.range f = LinearMap.ker check := Submodule.eq_of_le_of_finrank_eq
    (fun _ ⟨a, ha⟩ => (hker_eq _).mpr fun _ ⟨b, hb⟩ => ha ▸ hb ▸ horth b a) hfr
  exact fun y => by rw [← hker_eq, ← heq]

/-- Cardinality of a finite-field linear code equals `|F| ^ finrank F C`. -/
lemma card_finset_of_submodule {F : Type u} [Field F] [Fintype F] {n : ℕ}
    (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] :
    (univ.filter fun c : Fin n → F => c ∈ C).card =
      Fintype.card F ^ Module.finrank F C := by
  rw [← Fintype.card_subtype (· ∈ C), Module.card_eq_pow_finrank (K := F) (V := C)]

/-- Linear puncturing map deleting coordinate `p : Fin (m + 1)`. -/
@[expose] def punctureLin (F : Type u) [Semiring F] {m : ℕ} (p : Fin (m + 1)) :
    (Fin (m + 1) → F) →ₗ[F] (Fin m → F) where
  toFun c i := c (p.succAbove i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Puncturing a word at coordinate `p` changes its Hamming weight by `0` or `1`. -/
private lemma codeWordWeight_puncture_add_one {α : Type u} [Zero α] [DecidableEq α] {m : ℕ}
    (p : Fin (m + 1)) (c : Fin (m + 1) → α) :
    codeWordWeight c =
      codeWordWeight (fun i : Fin m => c (p.succAbove i)) + (if c p ≠ 0 then 1 else 0) := by
  simp only [codeWordWeight, card_filter]
  rw [Fin.sum_univ_succAbove _ p, add_comm]

/-- Bundled invariants of a linear `e`-perfect `[m, k, ≥ d]_p` code over `ZMod p`. -/
structure IsLinearPerfectCode (p m k d e : ℕ) [NeZero p]
    (C : Submodule (ZMod p) (Fin m → ZMod p)) : Prop where
  /-- Dimension of the linear code over `ZMod p`. -/
  finrank_eq : Module.finrank (ZMod p) C = k
  /-- Minimum nonzero Hamming weight is at least `d`. -/
  minWeight_ge : ∀ c ∈ C, c ≠ 0 → d ≤ codeWordWeight c
  /-- Exact codeword cardinality `p ^ k`. -/
  card_eq : ∀ [DecidablePred (· ∈ C)],
    (univ.filter fun x : Fin m → ZMod p => x ∈ C).card = p ^ k
  /-- The finite codeword set forms an `e`-perfect code. -/
  isPerfectCode : ∀ [DecidablePred (· ∈ C)],
    IsPerfectCode e (univ.filter fun x : Fin m → ZMod p => x ∈ C)

/-- Puncturing a linear `[m + 1, k, ≥ 2e + 2]_p` code whose punctured sphere-packing product equals
`p ^ m` produces a linear `e`-perfect `[m, k, ≥ 2e + 1]_p` code. -/
lemma puncture_perfectCode_at {p m k e : ℕ} [Fact (Nat.Prime p)]
    (C : Submodule (ZMod p) (Fin (m + 1) → ZMod p))
    (hfrC : Module.finrank (ZMod p) C = k)
    (hminC : ∀ c ∈ C, c ≠ 0 → 2 * e + 2 ≤ codeWordWeight c)
    (hvol : p ^ k * (∑ j ∈ range (e + 1), m.choose j * (p - 1) ^ j) = p ^ m)
    (pt : Fin (m + 1)) :
    IsLinearPerfectCode p m k (2 * e + 1) e (C.map (punctureLin (ZMod p) pt)) := by
  set f := punctureLin (ZMod p) pt
  have hwt : ∀ w ∈ C, w ≠ 0 → 2 * e + 1 ≤ codeWordWeight (f w) := fun w hw hne => by
    have := hminC w hw hne
    have := codeWordWeight_puncture_add_one pt w
    change codeWordWeight w = codeWordWeight (f w) + _ at this
    split_ifs at this <;> omega
  have hinj : Function.Injective (f.domRestrict C) := fun c₁ c₂ h => Subtype.ext <| by
    by_contra hne
    have := hwt _ (C.sub_mem c₁.property c₂.property) (sub_ne_zero.mpr hne)
    rw [map_sub, sub_eq_zero.mpr (show f c₁.val = f c₂.val from h), codeWordWeight_zero] at this
    omega
  have hfr : Module.finrank (ZMod p) (C.map f) = k := by
    rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj, hfrC]
  have hmin' : ∀ c ∈ C.map f, c ≠ 0 → 2 * e + 1 ≤ codeWordWeight c := by
    rintro _ ⟨w, hw, rfl⟩ hne
    exact hwt w hw fun h0 => hne (h0 ▸ map_zero f)
  have hcard : ∀ [DecidablePred (· ∈ C.map f)],
      (univ.filter fun x : Fin m → ZMod p => x ∈ C.map f).card = p ^ k := fun {_} => by
    rw [card_finset_of_submodule, hfr, ZMod.card]
  refine ⟨hfr, hmin', hcard, fun {_} =>
    isPerfectCode_of_minDist_of_card (fun c₁ h₁ c₂ h₂ hne => ?_) ?_⟩
  · rw [codeWordDist_sub]
    exact hmin' _ ((C.map f).sub_mem (mem_filter.mp h₁).2 (mem_filter.mp h₂).2)
      (sub_ne_zero.mpr hne)
  · rwa [hcard, ZMod.card]

/-- Convert an `IsLinearPerfectCode` witness into the existential perfect-code statement. -/
lemma exists_linear_perfectCode_of_at {p m k d e : ℕ} [NeZero p]
    {C : Submodule (ZMod p) (Fin m → ZMod p)}
    (h : IsLinearPerfectCode p m k d e C) :
    ∃ (C₀ : Submodule (ZMod p) (Fin m → ZMod p)) (Cfin : Finset (Fin m → ZMod p)),
      (∀ x : Fin m → ZMod p, x ∈ Cfin ↔ x ∈ C₀) ∧
      Module.finrank (ZMod p) C₀ = k ∧
      (∀ c ∈ C₀, c ≠ 0 → d ≤ codeWordWeight c) ∧
      Cfin.card = p ^ k ∧
      IsPerfectCode e Cfin := by
  classical
  exact ⟨C, univ.filter (· ∈ C), fun _ => by simp, h.finrank_eq, h.minWeight_ge,
    h.card_eq, h.isPerfectCode⟩

/-- Preimage count of a subset `T` not containing `p` under `p.succAbove`. -/
lemma card_filter_succAbove_mem {m : ℕ} (p : Fin (m + 1)) (T : Finset (Fin (m + 1)))
    (hp : p ∉ T) :
    (univ.filter fun i : Fin m => p.succAbove i ∈ T).card = T.card :=
  card_bij (fun i _ => p.succAbove i) (fun _ hi => (mem_filter.mp hi).2)
    (fun _ _ _ _ h => Fin.succAbove_right_injective h) fun q hq =>
      let ⟨i, hi⟩ := Fin.exists_succAbove_eq (show q ≠ p from fun h => hp (h ▸ hq))
      ⟨i, mem_filter.mpr ⟨mem_univ i, hi ▸ hq⟩, hi⟩

/-- Given a word `z` of weight `> e` in a punctured `e`-perfect code, extract a nonzero extended
codeword `c ∈ C` whose puncture is within distance `e` of `z`. -/
lemma exists_puncture_closest_codeword {F : Type u} [Semiring F] [Fintype F] [DecidableEq F]
    {m e : ℕ} (C : Submodule F (Fin (m + 1) → F)) (p : Fin (m + 1))
    [DecidablePred (· ∈ C.map (punctureLin F p))]
    (hperf : IsPerfectCode e (univ.filter fun x : Fin m → F => x ∈ C.map (punctureLin F p)))
    {z : Fin m → F} (he : e < codeWordWeight z) :
    ∃ c ∈ C, codeWordDist z (punctureLin F p c) ≤ e ∧ c ≠ 0 ∧
      codeWordWeight (punctureLin F p c) ≤ codeWordWeight z + e ∧
      codeWordWeight c =
        codeWordWeight (punctureLin F p c) + (if c p ≠ 0 then 1 else 0) := by
  obtain ⟨_, ⟨hc'C, hdist⟩, _⟩ := hperf z
  obtain ⟨c, hcC, rfl⟩ := (mem_filter.mp hc'C).2
  have htri := codeWordDist_triangle (punctureLin F p c) z 0
  rw [codeWordDist_zero, codeWordDist_zero, codeWordDist_comm _ z] at htri
  refine ⟨c, hcC, hdist, fun h0 => ?_, by omega, codeWordWeight_puncture_add_one p c⟩
  rw [h0, map_zero, codeWordDist_zero] at hdist
  omega

/-- Supports of weight-`k` codewords in `C` form a Steiner system `S(t, k, v)` whenever every
`t`-subset lies in the support of a weight-`k` codeword with unique support. -/
lemma isSteinerSystem_codeword_supports {α : Type u} {S : Type*} [Zero α] [Fintype α]
    [DecidableEq α] {t k v : ℕ} [SetLike S (Fin v → α)] (C : S) [DecidablePred (· ∈ C)]
    (hex : ∀ T : Finset (Fin v), T.card = t →
      ∃ c ∈ C, codeWordWeight c = k ∧ T ⊆ univ.filter fun i => c i ≠ 0)
    (huniq : ∀ T : Finset (Fin v), T.card = t → ∀ c₁ c₂ : Fin v → α,
      c₁ ∈ C → codeWordWeight c₁ = k → c₂ ∈ C → codeWordWeight c₂ = k →
      T ⊆ (univ.filter fun i => c₁ i ≠ 0) → T ⊆ (univ.filter fun i => c₂ i ≠ 0) →
      (univ.filter fun i => c₁ i ≠ 0) = (univ.filter fun i => c₂ i ≠ 0)) :
    IsSteinerSystem t k v
      ((univ.filter fun c : Fin v → α => c ∈ C ∧ codeWordWeight c = k).image
        fun c => univ.filter fun i : Fin v => c i ≠ 0) := by
  refine ⟨fun B hB => by
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hB
    exact (mem_filter.mp hc).2.2, fun T hTcard => ?_⟩
  obtain ⟨c, hcC, hwc, hTsub⟩ := hex T hTcard
  refine ⟨univ.filter fun i => c i ≠ 0,
    ⟨mem_image.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hcC, hwc⟩, rfl⟩, hTsub⟩, fun B ⟨hB, hTB⟩ => ?_⟩
  obtain ⟨c₂, hc₂, rfl⟩ := mem_image.mp hB
  exact huniq T hTcard c₂ c (mem_filter.mp hc₂).2.1 (mem_filter.mp hc₂).2.2 hcC hwc hTB hTsub

/-- Any word whose nonzero weight is at least `d` has weight `0` or `≥ d`. -/
lemma weight_zero_or_ge_of_minWeight {F : Type u} [Zero F] [DecidableEq F] {m d : ℕ}
    {c : Fin m → F} (hmin : c ≠ 0 → d ≤ codeWordWeight c) :
    codeWordWeight c = 0 ∨ d ≤ codeWordWeight c :=
  if h : c = 0 then .inl (h ▸ codeWordWeight_zero) else .inr (hmin h)

/-- A linear code contains exactly one codeword of weight `0`. -/
lemma card_submodule_weight_zero {F : Type u} [Semiring F] [Fintype F] [DecidableEq F]
    {m : ℕ} (C : Submodule F (Fin m → F)) [DecidablePred (· ∈ C)] :
    (univ.filter fun c : Fin m → F => c ∈ C ∧ codeWordWeight c = 0).card = 1 := by
  refine card_eq_one.mpr ⟨0, ?_⟩
  ext c
  simp only [mem_filter, mem_univ, true_and, mem_singleton, codeWordWeight_eq_zero]
  exact ⟨And.right, fun h => ⟨h ▸ C.zero_mem, h⟩⟩

/-- Partition of the cardinality of a code `C` by its allowed Hamming weights `ws`. -/
lemma card_filter_mem_eq_sum_weightCount {α : Type u} {S : Type*} [Zero α] [Fintype α]
    [DecidableEq α] {m : ℕ} [SetLike S (Fin m → α)] (C : S) [DecidablePred (· ∈ C)]
    (ws : Finset ℕ) (hws : ∀ c ∈ C, codeWordWeight c ∈ ws) :
    (univ.filter fun c : Fin m → α => c ∈ C).card =
      ∑ w ∈ ws, (univ.filter fun c : Fin m → α => c ∈ C ∧ codeWordWeight c = w).card := by
  rw [card_eq_sum_card_fiberwise (f := codeWordWeight) (t := ws)
    fun c hc => hws c (mem_filter.mp hc).2]
  exact sum_congr rfl fun _ _ => by rw [filter_filter]

/-- Partition of the total Hamming weight sum of a code `C` by its allowed weights `ws`. -/
lemma sum_codeWordWeight_eq_sum_mul_weightCount {α : Type u} {S : Type*} [Zero α] [Fintype α]
    [DecidableEq α] {m : ℕ} [SetLike S (Fin m → α)] (C : S) [DecidablePred (· ∈ C)]
    (ws : Finset ℕ) (hws : ∀ c ∈ C, codeWordWeight c ∈ ws) :
    ∑ c ∈ univ.filter (fun c : Fin m → α => c ∈ C), codeWordWeight c =
      ∑ w ∈ ws, (univ.filter fun c : Fin m → α => c ∈ C ∧ codeWordWeight c = w).card * w := by
  rw [← sum_fiberwise_of_maps_to (g := codeWordWeight) (t := ws)
    fun c hc => hws c (mem_filter.mp hc).2]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_congr rfl fun _ hc => (mem_filter.mp hc).2, sum_const, smul_eq_mul, filter_filter]

end LinearCodes

end Cslib.Code.TietavainenGolay
