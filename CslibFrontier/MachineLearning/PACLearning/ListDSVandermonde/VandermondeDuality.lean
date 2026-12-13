/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.PACLearning.ListDSVandermonde.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Vandermonde Zero-Marginal Duality for List-DS Dimension

Proves the Vandermonde zero-marginal vanishing theorem over any field `K` and arbitrary label
type `β`, and derives the Vandermonde-junta spanning theorem (`span_vjGen_eq_top`) that drives
both the exact non-uniform Sauer–Shelah–DS growth bound and the sharp `L`-list one-inclusion
hypergraph excess bound.

## Main definitions

- `activeEmbed C`: canonical injection of `activeLabels C` into `ℚ`.
- `vjGen C ψ A σ t`: degree-`(≤ d, < L)` Vandermonde-junta generator on `C → K`.

## Main results

- `zero_vandermonde_marginals_eq_zero` (**Theorem 1**): over any field `K`, if
  `HasListDSDimLe L d (↑C)` (`L ≥ 1`) and `ψ : β → K` is injective on `activeLabels C`, then any
  weight `w : C → K` whose degree-`(≤ d, < L)` Vandermonde-junta marginals vanish must satisfy
  `w = 0`.
- `span_vjGen_eq_top`: the degree-`(≤ d, < L)` Vandermonde-junta generators span `C → K`.
- `vandermonde_span_of_inj`: finite Vandermonde polynomial interpolation over any field `K`.
-/

public section

open Finset BigOperators

namespace Cslib.MachineLearning.PACLearning

private theorem det_vandermonde_ne_zero {K : Type*} [Field K] {r : ℕ}
    (v : Fin r → K) (hv : Function.Injective v) :
    (Matrix.vandermonde v).det ≠ 0 := by
  rw [Matrix.det_vandermonde]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  rw [Finset.mem_Ioi] at hj
  exact sub_ne_zero.mpr fun h => (ne_of_gt hj) (hv h)

private theorem vandermonde_zero_of_moments_zero {K : Type*} [Field K]
    {m L : ℕ} (hm : m ≤ L) (v : Fin m → K) (hv : Function.Injective v)
    (w : Fin m → K) (hw : ∀ s : Fin L, ∑ k : Fin m, (v k) ^ (s : ℕ) * w k = 0) :
    ∀ k : Fin m, w k = 0 := by
  have hdet : (Matrix.vandermonde v).det ≠ 0 := det_vandermonde_ne_zero v hv
  have hmul : (Matrix.transpose (Matrix.vandermonde v)).mulVec w = 0 := by
    ext s
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    exact hw ⟨s.val, lt_of_lt_of_le s.isLt hm⟩
  have hdetT : (Matrix.transpose (Matrix.vandermonde v)).det ≠ 0 := by
    simpa only [Matrix.det_transpose] using hdet
  let M := Matrix.transpose (Matrix.vandermonde v)
  have hw0 : w = 0 := by
    calc w = (1 : Matrix (Fin m) (Fin m) K).mulVec w := (Matrix.one_mulVec w).symm
      _ = (M⁻¹ * M).mulVec w := by
          rw [Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdetT)]
      _ = M⁻¹.mulVec (M.mulVec w) := (Matrix.mulVec_mulVec w M⁻¹ M).symm
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  intro k
  simpa only [Pi.zero_apply] using congrFun hw0 k

/-- Vandermonde interpolation: for `r` pairwise distinct nodes `v : Fin r → K` in any field `K`,
every target vector `g : Fin r → K` is realized by a degree-`< r` polynomial in `v`. -/
theorem vandermonde_span_of_inj {K : Type*} [Field K] {r : ℕ}
    (v : Fin r → K) (hv : Function.Injective v) (g : Fin r → K) :
    ∃ a : Fin r → K, ∀ k : Fin r, ∑ s : Fin r, a s * (v k) ^ (s : ℕ) = g k := by
  have hdet : (Matrix.vandermonde v).det ≠ 0 := det_vandermonde_ne_zero v hv
  let M := Matrix.vandermonde v
  let a : Fin r → K := M⁻¹.mulVec g
  refine ⟨a, fun k => ?_⟩
  have hmul : M.mulVec a = g := by
    dsimp only [a]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hk := congrFun hmul k
  simpa only [M, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, mul_comm] using hk

private theorem filter_eq_on_univ_eq_singleton {ι β : Type*} [Fintype ι] [DecidableEq β]
    {C : Finset (ι → β)} {c : ι → β} (hcC : c ∈ C) :
    C.filter (fun c' => ∀ a : (Finset.univ : Finset ι), c' a.val = c a.val) = {c} := by
  ext c'
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · intro ⟨_, h⟩
    funext i
    exact h ⟨i, Finset.mem_univ i⟩
  · rintro rfl
    exact ⟨hcC, fun _ => rfl⟩

private theorem projected_vandermonde_marginals_zero {K ι β : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] [DecidableEq β] {L d : ℕ} (C : Finset (ι → β)) (ψ : β → K)
    (w : (ι → β) → K)
    (hzero : ∀ (A : Finset ι), A.card ≤ d → ∀ (σ : A → β) (t : ι → Fin L),
      ∑ c ∈ C.filter (fun c => ∀ a : A, c a.val = σ a),
        w c * ∏ j ∈ Aᶜ, (ψ (c j)) ^ (t j : ℕ) = 0)
    (i : ι) (s : Fin L) [DecidableEq ({j : ι // j ≠ i} → β)]
    (A' : Finset {j : ι // j ≠ i}) (hA' : A'.card ≤ d)
    (σ' : A' → β) (t' : {j : ι // j ≠ i} → Fin L) :
    let C' := C.image (dropCoord i)
    let w' : ({j : ι // j ≠ i} → β) → K := fun u' =>
      if u' ∈ C' then ∑ c ∈ C.filter (fun c => dropCoord i c = u'), w c * (ψ (c i)) ^ (s : ℕ)
      else 0
    ∑ u' ∈ C'.filter (fun u' => ∀ a : A', u' a.val = σ' a),
      w' u' * ∏ j ∈ A'ᶜ, (ψ (u' j)) ^ (t' j : ℕ) = 0 := by
  classical
  intro C' w'
  let ι' := {j : ι // j ≠ i}
  let emb : ι' ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let A : Finset ι := A'.map emb
  have hAcard : A.card ≤ d := by simpa only [A, Finset.card_map] using hA'
  have hiA : i ∉ A := fun hi => by
    rcases Finset.mem_map.mp hi with ⟨x, _, hx⟩; exact x.property hx
  let σ : A → β := fun a =>
    σ' ⟨⟨a.val, fun h => hiA (h ▸ a.property)⟩, by
      rcases Finset.mem_map.mp a.property with ⟨x, hx, hxa⟩
      have : (⟨a.val, fun h => hiA (h ▸ a.property)⟩ : ι') = x := Subtype.ext hxa.symm
      simpa only [this] using hx⟩
  let t : ι → Fin L := fun j => if h : j = i then s else t' ⟨j, h⟩
  have hstep1 :
      ∑ u' ∈ C'.filter (fun u' => ∀ a : A', u' a.val = σ' a),
        w' u' * ∏ j ∈ A'ᶜ, (ψ (u' j)) ^ (t' j : ℕ) =
      ∑ u' ∈ C'.filter (fun u' => ∀ a : A', u' a.val = σ' a),
        ∑ c ∈ C.filter (fun c => dropCoord i c = u'), w c * ∏ j ∈ Aᶜ, (ψ (c j)) ^ (t j : ℕ) := by
    refine Finset.sum_congr rfl fun u' hu' => ?_
    simp only [w', (Finset.mem_filter.mp hu').1, ↓reduceIte, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcu : dropCoord i c = u' := (Finset.mem_filter.mp hc).2
    rw [mul_assoc]; congr 1
    rw [← Finset.mul_prod_erase Aᶜ (fun j => (ψ (c j)) ^ (t j : ℕ)) (Finset.mem_compl.mpr hiA),
      show t i = s by simp only [t, ↓reduceDIte]]
    congr 1
    refine Finset.prod_bij (fun (j : ι') _ => j.val)
      (fun j hj => Finset.mem_erase.mpr ⟨j.property, Finset.mem_compl.mpr fun hjA => by
        rcases Finset.mem_map.mp hjA with ⟨x, hx, hxj⟩
        exact (Finset.mem_compl.mp hj) ((Subtype.ext hxj.symm : j = x) ▸ hx)⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun j hj => by
        rcases Finset.mem_erase.mp hj with ⟨hji, hjAc⟩
        exact ⟨⟨j, hji⟩, Finset.mem_compl.mpr fun hjA' =>
          (Finset.mem_compl.mp hjAc) (Finset.mem_map.mpr ⟨⟨j, hji⟩, hjA', rfl⟩), rfl⟩)
      fun j _ => by
        have hcj : c j.val = u' j := by simpa only [dropCoord] using congrFun hcu j
        simp only [t, j.property, ↓reduceDIte, Subtype.coe_eta, hcj]
  rw [hstep1, ← Finset.sum_biUnion]
  · convert hzero A hAcard σ t using 2
    ext c
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨u', ⟨_, hu'σ⟩, hcC, rfl⟩
      refine ⟨hcC, fun a => ?_⟩
      have ha' : (⟨a.val, fun h => hiA (h ▸ a.property)⟩ : ι') ∈ A' := by
        rcases Finset.mem_map.mp a.property with ⟨x, hx, hxa⟩
        have : (⟨a.val, fun h => hiA (h ▸ a.property)⟩ : ι') = x := Subtype.ext hxa.symm
        simpa only [this] using hx
      simpa only [dropCoord, σ] using hu'σ ⟨⟨a.val, fun h => hiA (h ▸ a.property)⟩, ha'⟩
    · intro ⟨hcC, hcσ⟩
      refine ⟨dropCoord i c, ⟨Finset.mem_image_of_mem _ hcC, fun a => ?_⟩, hcC, rfl⟩
      simpa only [dropCoord, σ] using hcσ ⟨a.val.val, Finset.mem_map.mpr ⟨a.val, a.property, rfl⟩⟩
  · intro _ _ _ _ hne
    exact Finset.disjoint_left.mpr fun _ hc₁ hc₂ =>
      hne ((Finset.mem_filter.mp hc₁).2.symm.trans (Finset.mem_filter.mp hc₂).2)

private theorem support_isListPseudoCube_of_zero_fiber_moments {K ι β : Type*} [Field K]
    [DecidableEq K] [Fintype ι] [DecidableEq ι] [DecidableEq β] {L : ℕ} (C : Finset (ι → β))
    (ψ : β → K) (hψ : Set.InjOn ψ (activeLabels C : Set β)) (w : (ι → β) → K)
    (hmom : ∀ (i : ι) (s : Fin L) (u : {j : ι // j ≠ i} → β),
      u ∈ C.image (dropCoord i) →
      ∑ c ∈ C.filter (fun c => dropCoord i c = u), w c * (ψ (c i)) ^ (s : ℕ) = 0)
    (hPne : (C.filter fun c => w c ≠ 0).Nonempty) :
    IsListPseudoCube L (C.filter fun c => w c ≠ 0) := by
  classical
  let P := C.filter fun c => w c ≠ 0
  refine ⟨hPne, fun f hfP i => ?_⟩
  let F : Finset (ι → β) := P.filter fun g => ∀ j, j ≠ i → g j = f j
  refine ⟨F, Finset.filter_subset _ _, ?_, fun g hg => (Finset.mem_filter.mp hg).2⟩
  by_contra hlt
  have hle : F.card ≤ L := by omega
  let eF : Fin F.card ≃ F := F.equivFin.symm
  let v : Fin F.card → K := fun r => ψ ((eF r).val i)
  let wF : Fin F.card → K := fun r => w (eF r).val
  have hv_inj : Function.Injective v := fun r₁ r₂ hEq => by
    have hmem : ∀ r, (eF r).val i ∈ activeLabels C := fun r =>
      Finset.mem_biUnion.mpr ⟨(eF r).val,
        (Finset.mem_filter.mp (Finset.mem_filter.mp (eF r).property).1).1,
        Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
    have hβ : (eF r₁).val i = (eF r₂).val i := hψ (hmem r₁) (hmem r₂) hEq
    exact eF.injective (Subtype.ext (funext fun j => by
      by_cases hji : j = i
      · subst hji; exact hβ
      · exact ((Finset.mem_filter.mp (eF r₁).property).2 j hji).trans
          ((Finset.mem_filter.mp (eF r₂).property).2 j hji).symm))
  have hF_mom : ∀ s : Fin L, ∑ r : Fin F.card, (v r) ^ (s : ℕ) * wF r = 0 := fun s => by
    have h0 := hmom i s (dropCoord i f) (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hfP).1)
    rw [← h0]
    trans ∑ c ∈ F, w c * (ψ (c i)) ^ (s : ℕ)
    · rw [← Finset.sum_attach F (fun c => w c * (ψ (c i)) ^ (s : ℕ))]
      exact Fintype.sum_equiv eF _ _ fun r => by simp only [v, wF, mul_comm]
    · refine Finset.sum_subset (fun g hg => ?_) fun g hg hgnF => ?_
      · rcases Finset.mem_filter.mp hg with ⟨hgP, hgeq⟩
        exact Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hgP).1, funext fun j => hgeq j.val j.property⟩
      · rcases Finset.mem_filter.mp hg with ⟨hgC, hgd⟩
        have hwg0 : w g = 0 := by
          by_contra hnz
          exact hgnF (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hgC, hnz⟩, fun j hj => by
            simpa only [dropCoord] using congrFun hgd ⟨j, hj⟩⟩)
        simp only [hwg0, zero_mul]
  have hfF : f ∈ F := Finset.mem_filter.mpr ⟨hfP, fun _ _ => rfl⟩
  have hwf0 : w f = 0 := by
    simpa only [wF, Equiv.apply_symm_apply] using
      vandermonde_zero_of_moments_zero hle v hv_inj wF hF_mom (eF.symm ⟨f, hfF⟩)
  exact (Finset.mem_filter.mp hfP).2 hwf0

private theorem zero_vandermonde_marginals_aux {K : Type*} [Field K] {β : Type*} [DecidableEq β]
    {L d : ℕ} (hL : 1 ≤ L) :
    ∀ n : ℕ, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
      ∀ (C : Finset (ι → β)), HasListDSDimLe L d (↑C : ConceptClass ι β) →
      ∀ (ψ : β → K), Set.InjOn ψ (activeLabels C : Set β) →
      ∀ (w : (ι → β) → K), (∀ c, c ∉ C → w c = 0) →
      (∀ (A : Finset ι), A.card ≤ d → ∀ (σ : A → β) (t : ι → Fin L),
        ∑ c ∈ C.filter (fun c => ∀ a : A, c a.val = σ a),
          w c * ∏ j ∈ Aᶜ, (ψ (c j)) ^ (t j : ℕ) = 0) →
      ∀ c ∈ C, w c = 0 := by
  intro n
  induction n with
  | zero =>
    intro ι _ _ hcard C _ _ _ w _ hzero c hcC
    have hA : (Finset.univ : Finset ι).card ≤ d := by
      simp only [Finset.card_univ, hcard, Nat.zero_le]
    have hspec := hzero Finset.univ hA (fun a => c a.val) (fun _ => ⟨0, hL⟩)
    rw [filter_eq_on_univ_eq_singleton hcC, Finset.sum_singleton] at hspec
    simpa only [Finset.compl_univ, Finset.prod_empty, mul_one] using hspec
  | succ m ih =>
    intro ι _ _ hcard C hC ψ hψ w _ hzero
    by_cases hmd : m + 1 ≤ d
    · intro c hcC
      have hspec := hzero Finset.univ (by simpa only [Finset.card_univ, hcard] using hmd)
        (fun a => c a.val) (fun _ => ⟨0, hL⟩)
      rw [filter_eq_on_univ_eq_singleton hcC, Finset.sum_singleton] at hspec
      simpa only [Finset.compl_univ, Finset.prod_empty, mul_one] using hspec
    · classical
      have hmom : ∀ (i : ι) (s : Fin L) (u : {j : ι // j ≠ i} → β),
          u ∈ C.image (dropCoord i) →
          ∑ c ∈ C.filter (fun c => dropCoord i c = u), w c * (ψ (c i)) ^ (s : ℕ) = 0 := by
        intro i s u hu
        have hcard' : Fintype.card {j : ι // j ≠ i} = m := by
          have h1 := Fintype.card_subtype_compl (fun j : ι => j = i)
          have h2 : Fintype.card {j : ι // j = i} = 1 := Fintype.card_unique
          change Fintype.card {j : ι // ¬ j = i} = m; omega
        let C' := C.image (dropCoord i)
        let w' : ({j : ι // j ≠ i} → β) → K := fun u' =>
          if u' ∈ C' then ∑ c ∈ C.filter (fun c => dropCoord i c = u'), w c * (ψ (c i)) ^ (s : ℕ)
          else 0
        have hall := ih hcard' C' (hasListDSDimLe_image_dropCoord hC i) ψ
          (hψ.mono (Finset.coe_subset.mpr (activeLabels_image_dropCoord_subset C i)))
          w' (fun u' hu' => by simp only [w', hu', ↓reduceIte])
          (fun A' hA' σ' t' => projected_vandermonde_marginals_zero C ψ w hzero i s A' hA' σ' t')
          u hu
        dsimp only [w'] at hall
        split_ifs at hall with hcond
        · exact hall
        · exact absurd hu hcond
      intro c₀ hc₀C
      by_contra hwc₀
      have hPcube := support_isListPseudoCube_of_zero_fiber_moments C ψ hψ w hmom
        ⟨c₀, Finset.mem_filter.mpr ⟨hc₀C, hwc₀⟩⟩
      have hle := hC Finset.univ
        (listDSShatters_univ_of_isListPseudoCube (Finset.filter_subset _ C) hPcube)
      rw [Finset.card_univ, hcard] at hle
      exact hmd hle

/-- **Theorem 1 (Vandermonde Zero-Marginal Vanishing Theorem):** Over any field `K` and arbitrary
label type `β`, if `C : Finset (ι → β)` satisfies `HasListDSDimLe L d (↑C)` (`L ≥ 1`) and
`ψ : β → K` is injective on `activeLabels C`, then any weight `w : C → K` whose
degree-`(≤ d, < L)` Vandermonde-junta marginals all vanish must satisfy `w = 0`. -/
theorem zero_vandermonde_marginals_eq_zero {K : Type*} [Field K] {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {L d : ℕ} (hL : 1 ≤ L) {C : Finset (ι → β)} (hC : HasListDSDimLe L d (↑C : ConceptClass ι β))
    (ψ : β → K) (hψ : Set.InjOn ψ (activeLabels C : Set β))
    (w : C → K)
    (hw : ∀ (A : Finset ι), A.card ≤ d → ∀ (σ : A → β) (t : ι → Fin L),
      ∑ c : C, (if ∀ a : A, c.val a.val = σ a then
        w c * ∏ j ∈ Aᶜ, (ψ (c.val j)) ^ (t j : ℕ) else 0) = 0) :
    w = 0 := by
  classical
  let wExt : (ι → β) → K := fun c => if h : c ∈ C then w ⟨c, h⟩ else 0
  have h0 : ∀ c ∈ C, wExt c = 0 :=
    zero_vandermonde_marginals_aux hL (Fintype.card ι) rfl C hC ψ hψ wExt
      (fun c hc => by simp only [wExt, hc, ↓reduceDIte])
      (fun A hA σ t => by
        have hspec := hw A hA σ t
        rw [← hspec, Finset.sum_coe_sort_eq_attach, ← Finset.sum_filter]
        refine Finset.sum_bij (fun c hc => ⟨c, (Finset.mem_filter.mp hc).1⟩) ?_ ?_ ?_ ?_
        · intro c hc
          exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hc).2⟩
        · intro c₁ _ c₂ _ h; exact congrArg Subtype.val h
        · intro ⟨c, hcC⟩ hc
          exact ⟨c, Finset.mem_filter.mpr ⟨hcC, (Finset.mem_filter.mp hc).2⟩, rfl⟩
        · intro c hc
          have hcC : c ∈ C := (Finset.mem_filter.mp hc).1
          simp only [wExt, hcC, ↓reduceDIte])
  ext ⟨c, hcC⟩
  simpa only [wExt, hcC, ↓reduceDIte, Pi.zero_apply] using h0 c hcC

/-- Canonical injection of the finite active label set `activeLabels C` into `ℚ`. -/
noncomputable def activeEmbed {ι β : Type*} [Fintype ι] [DecidableEq β]
    (C : Finset (ι → β)) (y : β) : ℚ :=
  open Classical in
  if h : y ∈ activeLabels C then ((activeLabels C).equivFin ⟨y, h⟩ : ℕ) else 0

/-- `activeEmbed C` is injective on `activeLabels C`. -/
theorem activeEmbed_injOn {ι β : Type*} [Fintype ι] [DecidableEq β]
    (C : Finset (ι → β)) : Set.InjOn (activeEmbed C) (activeLabels C : Set β) := by
  classical
  intro y₁ hy₁ y₂ hy₂ hEq
  have hy₁' : y₁ ∈ activeLabels C := hy₁
  have hy₂' : y₂ ∈ activeLabels C := hy₂
  simp only [activeEmbed, hy₁', hy₂', ↓reduceDIte, Nat.cast_inj, Fin.val_inj] at hEq
  exact congrArg Subtype.val ((activeLabels C).equivFin.injective hEq)

/-- Degree-`(≤ d, < L)` Vandermonde-junta generator on `C → K`: indicator of `c|_A = σ`
multiplied by coordinate monomials `∏_{j ∉ A} ψ(c j)^{t j}`. -/
@[expose] noncomputable def vjGen {K : Type*} [Field K] {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq β] {L : ℕ} (C : Finset (ι → β)) (ψ : β → K)
    (A : Finset ι) (σ : A → β) (t : ι → Fin L) : C → K :=
  fun c => if ∀ a : A, c.val a.val = σ a then ∏ j ∈ Aᶜ, (ψ (c.val j)) ^ (t j : ℕ) else 0

private theorem exists_nonzero_functional_vanishing {K : Type*} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] {M : Submodule K V} (hM : M ≠ ⊤) :
    ∃ φ : V →ₗ[K] K, (∀ x ∈ M, φ x = 0) ∧ φ ≠ 0 := by
  classical
  have hnt : Nontrivial (V ⧸ M) := Submodule.Quotient.nontrivial_iff.mpr hM
  let b := Module.Basis.ofVectorSpace K (V ⧸ M)
  have hne : Nonempty (Module.Basis.ofVectorSpaceIndex K (V ⧸ M)) := by
    by_contra hempty
    have : IsEmpty (Module.Basis.ofVectorSpaceIndex K (V ⧸ M)) := not_nonempty_iff.mp hempty
    obtain ⟨x, y, hxy⟩ := hnt
    exact hxy (b.repr.injective (Subsingleton.elim _ _))
  obtain ⟨idx⟩ := hne
  refine ⟨(b.coord idx).comp M.mkQ, fun x hx => ?_, ?_⟩
  · simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [(Submodule.Quotient.mk_eq_zero M).mpr hx, map_zero]
  · intro hzero
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective M (b idx)
    have h1 : ((b.coord idx).comp M.mkQ) x = 1 := by
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, hx, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_eq_same]
    rw [hzero] at h1
    simp only [LinearMap.zero_apply, zero_ne_one] at h1

/-- **Vandermonde-Junta Spanning Theorem:** Under `HasListDSDimLe L d (↑C)` (`L ≥ 1`) and
`Set.InjOn ψ (activeLabels C)`, the degree-`(≤ d, < L)` Vandermonde-junta generators span
the entire function space `C → K`. -/
theorem span_vjGen_eq_top {K : Type*} [Field K] {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {L d : ℕ} (hL : 1 ≤ L) {C : Finset (ι → β)} (hC : HasListDSDimLe L d (↑C : ConceptClass ι β))
    (ψ : β → K) (hψ : Set.InjOn ψ (activeLabels C : Set β)) :
    Submodule.span K {f : C → K | ∃ (A : Finset ι) (_ : A.card ≤ d) (σ : A → β) (t : ι → Fin L),
      f = vjGen C ψ A σ t} = ⊤ := by
  classical
  set S : Set (C → K) := {f : C → K | ∃ (A : Finset ι) (_ : A.card ≤ d) (σ : A → β)
    (t : ι → Fin L), f = vjGen C ψ A σ t}
  by_contra hM
  obtain ⟨φ, hφM, hφne⟩ := exists_nonzero_functional_vanishing hM
  let w : C → K := fun c => φ (Pi.single c 1)
  have hφ_eq : ∀ f : C → K, φ f = ∑ c : C, w c * f c := by
    intro f
    have hf : f = ∑ c : C, f c • Pi.single c (1 : K) := by
      ext c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    conv_lhs => rw [hf]
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hw0 : w = 0 := zero_vandermonde_marginals_eq_zero hL hC ψ hψ w fun A hA σ t => by
    have hmem : vjGen C ψ A σ t ∈ Submodule.span K S := Submodule.subset_span ⟨A, hA, σ, t, rfl⟩
    have hvan := hφM _ hmem
    rw [hφ_eq] at hvan
    trans ∑ c : C, w c * vjGen C ψ A σ t c
    · refine Finset.sum_congr rfl fun c _ => ?_
      dsimp only [vjGen]
      split_ifs
      · rfl
      · simp only [mul_zero]
    · exact hvan
  apply hφne
  apply LinearMap.ext
  intro f
  rw [hφ_eq, hw0]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, LinearMap.zero_apply]

end Cslib.MachineLearning.PACLearning
