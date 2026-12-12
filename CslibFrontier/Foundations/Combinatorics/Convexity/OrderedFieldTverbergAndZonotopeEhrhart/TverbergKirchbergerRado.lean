/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Convexity.OrderedFieldTverbergAndZonotopeEhrhart.WolfeGramProjection

import CslibFrontier.Foundations.Data.Finset.SumAveraging
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Radon
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ordered-Field Wolfe, Kirchberger, Colorful Carathéodory, Tverberg, and Rado Theorems

Purely algebraic, zero-`Real` (`assert_not_exists Real`) proofs of five classical theorems of
discrete convex geometry over every linearly ordered field `K`
(`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`):

1. Wolfe's (1976) minimum squared-distance simplex theorem (`exists_simplex_min_sqDist`),
2. Kirchberger's (1903) strict hyperplane separation theorem (`kirchberger_separation`),
3. Bárány's (1982) Colorful Carathéodory theorem (`colorful_caratheodory`),
4. Tverberg's theorem (1966/1981) for all `r ≥ 1` and `d ≥ 0` via Sarkaria's tensor-product
   reduction and Bárány–Onn's colorful Carathéodory argument (`tverberg_partition`), paired with a
   strictly injective `(r - 1)(d + 1)` sharpness counterexample
   (`exists_injective_no_tverberg_partition`), and
5. Rado's (1946) centerpoint theorem (`exists_rado_centerpoint`).

## Main results

* `Cslib.Combinatorics.OrderedFieldConvexity.exists_simplex_min_sqDist`: Wolfe's rational
  minimum squared-distance simplex theorem over every ordered field `K`.
* `Cslib.Combinatorics.OrderedFieldConvexity.kirchberger_separation`: Kirchberger's strict
  hyperplane separation theorem over every ordered field `K`.
* `Cslib.Combinatorics.OrderedFieldConvexity.colorful_caratheodory`: Bárány's Colorful
  Carathéodory theorem over every ordered field `K`.
* `Cslib.Combinatorics.OrderedFieldConvexity.tverberg_partition`: Tverberg's theorem for every
  `r ≥ 1` and `d ≥ 0` over every ordered field `K`.
* `Cslib.Combinatorics.OrderedFieldConvexity.exists_injective_no_tverberg_partition`: strictly
  injective `(r - 1)(d + 1)` sharpness counterexample for all `d, r ≥ 1`.
* `Cslib.Combinatorics.OrderedFieldConvexity.exists_rado_centerpoint`: Rado's centerpoint theorem
  with exact threshold `(n + d) / (d + 1)`.

## Implementation notes

The five primary headline theorems share this single defining module so that the results registry
entry `ordered-field-tverberg-barany-rado-kirchberger` records a single defining module. Heavy
Gram-matrix projection and hyperplane-separation primitives live in `WolfeGramProjection`.

## References

* P. Kirchberger, *Über Tschebyschefsche Annäherungsmethoden*, Math. Ann. 57:509–540, 1903
  [Kirchberger1903].
* E. Helly, *Über Mengen konvexer Körper mit gemeinschaftlichen Punkten*, Jahresber. DMV
  32:175–176, 1923.
* R. Rado, *A theorem on general measure*, J. London Math. Soc. 21:291–300, 1946 [Rado1946].
* H. Tverberg, *A generalization of Radon's theorem*, J. London Math. Soc. 41:123–128, 1966
  [Tverberg1966]; H. Tverberg, *A generalization of Radon's theorem II*, Bull. Austral. Math. Soc.
  24(3):321–325, 1981 [Tverberg1981].
* P. Wolfe, *Finding the nearest point in a polytope*, Math. Programming 11:128–149, 1976
  [Wolfe1976].
* I. Bárány, *A generalization of Carathéodory's theorem*, Discrete Math. 40:141–152, 1982
  [Barany1982].
* K. S. Sarkaria, *Tverberg's theorem via number fields*, Israel J. Math. 79:317–320, 1992
  [Sarkaria1992].
* I. Bárány and S. Onn, *Colourful linear programming and its relatives*, Math. Oper. Res.
  22:550–567, 1997 [BaranyOnn1997].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.OrderedFieldConvexity

open Finset

universe u

section OrderedFieldHeadlines

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {d : ℕ}

/-! ### Shared Ordered-Field Convex-Combination Helpers -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Translating a convex combination by a constant vector `p` distributes over the weights. -/
private theorem sum_smul_sub_const {ι : Type*} {s : Finset ι} {w : ι → K} {v : ι → Fin d → K}
    (hsum : ∑ i ∈ s, w i = 1) (p : Fin d → K) :
    (∑ i ∈ s, w i • (v i - p)) = (∑ i ∈ s, w i • v i) - p := by
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]

/-- Strict convexity monotonicity: if `c < f i` on all of `s`, then `c < ∑ w i * f i` for any
probability weight vector `w` on `s`. -/
private theorem lt_sum_mul_of_forall_lt {ι : Type*} {s : Finset ι} {w f : ι → K} {c : K}
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hgt : ∀ i ∈ s, c < f i) :
    c < ∑ i ∈ s, w i * f i := by
  have hpos_ex : ∃ i ∈ s, 0 < w i := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i ∈ s, w i = 0 :=
      Finset.sum_eq_zero fun i hi => le_antisymm (hall i hi) (hw_nn i hi)
    exact zero_ne_one (h0.symm.trans hw_sum)
  calc c = ∑ i ∈ s, w i * c := by rw [← Finset.sum_mul, hw_sum, one_mul]
    _ < ∑ i ∈ s, w i * f i := by
        refine Finset.sum_lt_sum (fun i hi =>
          mul_le_mul_of_nonneg_left (hgt i hi).le (hw_nn i hi)) ?_
        obtain ⟨i₀, hi₀, hw₀⟩ := hpos_ex
        exact ⟨i₀, hi₀, mul_lt_mul_of_pos_left (hgt i₀ hi₀) hw₀⟩

/-- Every point of `convexHull K S` in `K^d` is a convex combination of `d + 1` points of `S`. -/
private theorem caratheodory_fin_of_mem_convexHull {S : Set (Fin d → K)} {x : Fin d → K}
    (hx : x ∈ convexHull K S) :
    ∃ (p : Fin (d + 1) → Fin d → K) (w : Fin (d + 1) → K),
      (∀ i, p i ∈ S) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ x = ∑ i, w i • p i := by
  obtain ⟨ι, _, z, w, hz_range, h_aff, hw_pos, hw_sum, hw_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hx
  have hcard_le : Fintype.card ι ≤ d + 1 := by
    calc Fintype.card ι
        ≤ Module.finrank K (vectorSpan K (Set.range z)) + 1 := h_aff.card_le_finrank_succ
      _ ≤ Module.finrank K (Fin d → K) + 1 :=
          Nat.add_le_add_right (Submodule.finrank_le _) 1
      _ = d + 1 := by rw [Module.finrank_fin_fun]
  have hcard_pos : 0 < Fintype.card ι := by
    by_contra h0
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    simp at hw_sum
  -- Pad the affine-independent family of size `|ι| ≤ d + 1` to `Fin (d + 1)` with zero weights.
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let pPad : Fin (d + 1) → Fin d → K := fun i =>
    if h : i.val < Fintype.card ι then z (e ⟨i.val, h⟩) else z (e ⟨0, hcard_pos⟩)
  let wPad : Fin (d + 1) → K := fun i =>
    if h : i.val < Fintype.card ι then w (e ⟨i.val, h⟩) else 0
  refine ⟨pPad, wPad, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [pPad]
    split_ifs <;> exact hz_range (Set.mem_range_self _)
  · intro i
    dsimp only [wPad]
    split_ifs
    · exact (hw_pos _).le
    · exact le_rfl
  · rw [← hw_sum, ← e.sum_comp w]
    refine (Finset.sum_of_injOn (fun j : Fin (Fintype.card ι) => Fin.castLE hcard_le j)
      (fun _ _ _ _ h => Fin.castLE_injective hcard_le h)
      (fun _ _ => Finset.mem_univ _)
      (fun i _ hi => ?_)
      (fun j _ => by simp [wPad, j.isLt])).symm
    have hnot : ¬ i.val < Fintype.card ι :=
      fun hlt => hi ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simp [wPad, hnot]
  · rw [← hw_eq, ← e.sum_comp (fun a => w a • z a)]
    refine Finset.sum_of_injOn (fun j : Fin (Fintype.card ι) => Fin.castLE hcard_le j)
      (fun _ _ _ _ h => Fin.castLE_injective hcard_le h)
      (fun _ _ => Finset.mem_univ _)
      (fun i _ hi => ?_)
      (fun j _ => by simp [wPad, pPad, j.isLt])
    have hnot : ¬ i.val < Fintype.card ι :=
      fun hlt => hi ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    dsimp only [wPad, pPad]
    rw [dite_eq_right hnot, zero_smul]

/-! ### Wolfe's Theorem and Kirchberger's Separation Theorem -/

/-- Wolfe's (1976) rational Gram-matrix minimum squared-distance simplex theorem over every
linearly ordered field `K`. -/
theorem exists_simplex_min_sqDist {k : ℕ} (hk : 1 ≤ k)
    (v : Fin k → Fin d → K) (p : Fin d → K) :
    ∃ (q : Fin d → K), InIndexedHull v univ q ∧
      (∀ i : Fin k, dotProduct (q - p) (q - p) ≤ dotProduct (q - p) (v i - p)) ∧
      ∀ y : Fin d → K, InIndexedHull v univ y →
        dotProduct (q - p) (q - p) ≤ dotProduct (y - p) (y - p) := by
  let v' : Fin k → Fin d → K := fun i => v i - p
  obtain ⟨q', ⟨w, hw_nn, hw_sum, hq'_eq⟩, hvar⟩ := exists_simplex_min_sqDist_origin hk v'
  let q : Fin d → K := q' + p
  have hqp : q - p = q' := add_sub_cancel_right q' p
  have hq_hull : InIndexedHull v univ q := by
    refine ⟨w, hw_nn, hw_sum, ?_⟩
    have htrans := sum_smul_sub_const hw_sum p (v := v)
    change q' = ∑ i : Fin k, w i • (v i - p) at hq'_eq
    dsimp only [q]
    rw [hq'_eq, htrans, sub_add_cancel]
  refine ⟨q, hq_hull, fun i => ?_, ?_⟩
  · rw [hqp]
    exact hvar i
  · intro y ⟨wy, hwy_nn, hwy_sum, hy_eq⟩
    rw [hqp]
    have hyp : y - p = ∑ i : Fin k, wy i • v' i := by
      rw [hy_eq]
      exact (sum_smul_sub_const hwy_sum p (v := v)).symm
    have hdot_ge : sqNorm q' ≤ dotProduct q' (y - p) := by
      rw [hyp, dotProduct_sum]
      calc sqNorm q' = ∑ i : Fin k, wy i * sqNorm q' := by
            rw [← Finset.sum_mul, hwy_sum, one_mul]
        _ ≤ ∑ i : Fin k, wy i * dotProduct q' (v' i) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hvar i)
              (hwy_nn i (Finset.mem_univ i))
        _ = ∑ i : Fin k, dotProduct q' (wy i • v' i) :=
            Finset.sum_congr rfl fun i _ => by rw [dotProduct_smul, smul_eq_mul]
    have hsq_exp : sqNorm (y - p) =
        sqNorm q' + 2 * (dotProduct q' (y - p) - sqNorm q') + sqNorm ((y - p) - q') := by
      sum_ring [sqNorm, dotProduct, Pi.sub_apply]
    have hnn : 0 ≤ sqNorm ((y - p) - q') := by
      unfold sqNorm dotProduct
      exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
    change sqNorm q' ≤ sqNorm (y - p)
    linarith

/-- Rescaling a strict separating hyperplane `(a, γ)` for `(A ∩ T, B ∩ T)` to a unit-margin
point in the dual Helly halfspaces `{v : K^{d+1} | ⟨a', x⟩ + 1 ≤ γ'}` / `{γ' + 1 ≤ ⟨a', y⟩}`. -/
private theorem kirchberger_dual_witness {n : ℕ} {A B : Finset (Fin d → K)}
    (e : Fin n ≃ ↥(A ∪ B)) {S : Finset (Fin n)} (hSne : S.Nonempty)
    (hsep : StrictlySeparated (A ∩ S.image fun i => (e i).val) (B ∩ S.image fun i => (e i).val)) :
    ∃ v : Fin (d + 1) → K, ∀ i ∈ S,
      if (e i).val ∈ A then
        dotProduct (fun j : Fin d => v j.castSucc) (e i).val + 1 ≤ v (Fin.last d)
      else
        v (Fin.last d) + 1 ≤ dotProduct (fun j : Fin d => v j.castSucc) (e i).val := by
  let T : Finset (Fin d → K) := S.image fun i => (e i).val
  obtain ⟨a, γ, hAsep, hBsep⟩ := hsep
  let gaps : Finset K := S.image fun i =>
    if (e i).val ∈ A then γ - dotProduct a (e i).val else dotProduct a (e i).val - γ
  obtain ⟨δ, hδ_mem, hδ_min⟩ := Finset.exists_min_image gaps id (hSne.image _)
  have hδ_pos : 0 < δ := by
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hδ_mem
    have hiT : (e i).val ∈ T := Finset.mem_image_of_mem _ hiS
    split_ifs with hiA
    · exact sub_pos.mpr (hAsep _ (Finset.mem_inter.mpr ⟨hiA, hiT⟩))
    · have hiB : (e i).val ∈ B := (Finset.mem_union.mp (e i).property).resolve_left hiA
      exact sub_pos.mpr (hBsep _ (Finset.mem_inter.mpr ⟨hiB, hiT⟩))
  let v : Fin (d + 1) → K := Fin.snoc (δ⁻¹ • a) (δ⁻¹ * γ)
  refine ⟨v, fun i hiS => ?_⟩
  have hle_gap : δ ≤ if (e i).val ∈ A then γ - dotProduct a (e i).val
      else dotProduct a (e i).val - γ := hδ_min _ (Finset.mem_image_of_mem _ hiS)
  have hdot_v : dotProduct (fun j : Fin d => v j.castSucc) (e i).val =
      δ⁻¹ * dotProduct a (e i).val := by
    have hvcast : (fun j : Fin d => v j.castSucc) = δ⁻¹ • a := by
      funext j
      simp [v, Fin.snoc_castSucc]
    rw [hvcast, smul_dotProduct, smul_eq_mul]
  have hvlast : v (Fin.last d) = δ⁻¹ * γ := Fin.snoc_last _ _
  split_ifs at hle_gap ⊢
  · rw [hdot_v, hvlast]
    have hmul : δ⁻¹ * δ ≤ δ⁻¹ * (γ - dotProduct a (e i).val) :=
      mul_le_mul_of_nonneg_left hle_gap (inv_nonneg.mpr hδ_pos.le)
    rw [inv_mul_cancel₀ hδ_pos.ne', mul_sub] at hmul
    linarith
  · rw [hdot_v, hvlast]
    have hmul : δ⁻¹ * δ ≤ δ⁻¹ * (dotProduct a (e i).val - γ) :=
      mul_le_mul_of_nonneg_left hle_gap (inv_nonneg.mpr hδ_pos.le)
    rw [inv_mul_cancel₀ hδ_pos.ne', mul_sub] at hmul
    linarith

/-- Kirchberger's (1903) Strict Hyperplane Separation Theorem over every linearly ordered field. -/
theorem kirchberger_separation (A B : Finset (Fin d → K)) :
    (Disjoint (convexHull K (A : Set (Fin d → K))) (convexHull K (B : Set (Fin d → K))) ↔
      StrictlySeparated A B) ∧
    (StrictlySeparated A B ↔
      ∀ S ⊆ A ∪ B, S.card ≤ d + 2 → StrictlySeparated (A ∩ S) (B ∩ S)) := by
  refine ⟨strictlySeparated_iff_disjoint_hull A B, ⟨?_, ?_⟩⟩
  · rintro ⟨a, γ, hA, hB⟩ S _ _
    exact ⟨a, γ, fun x hx => hA x (Finset.mem_inter.mp hx).left,
      fun y hy => hB y (Finset.mem_inter.mp hy).left⟩
  · intro hsub
    by_cases hAB_le : (A ∪ B).card ≤ d + 2
    · have h := hsub (A ∪ B) (Finset.Subset.refl _) hAB_le
      have h1 : A ∩ (A ∪ B) = A := Finset.inter_eq_left.mpr Finset.subset_union_left
      have h2 : B ∩ (A ∪ B) = B := Finset.inter_eq_left.mpr Finset.subset_union_right
      rwa [h1, h2] at h
    · -- First deduce `A` and `B` are disjoint from singleton separation.
      have hAdisjB : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB => by
        obtain ⟨a, γ, h1, h2⟩ := hsub {x} (Finset.singleton_subset_iff.mpr
          (Finset.mem_union_left B hxA)) (by simp)
        have hlt := h1 x (Finset.mem_inter.mpr ⟨hxA, Finset.mem_singleton_self x⟩)
        have hgt := h2 x (Finset.mem_inter.mpr ⟨hxB, Finset.mem_singleton_self x⟩)
        linarith
      -- Apply Helly's theorem in `K^{d+1}` to the dual unit-margin half-spaces.
      let U := A ∪ B
      let n := U.card
      have hn : Module.finrank K (Fin (d + 1) → K) + 1 ≤ (univ : Finset (Fin n)).card := by
        rw [Module.finrank_fin_fun, Finset.card_univ, Fintype.card_fin]
        dsimp only [n, U]
        omega
      let e : Fin n ≃ U := (Fintype.equivFinOfCardEq (by simp [n])).symm
      let F : Fin n → Set (Fin (d + 1) → K) := fun i =>
        if (e i).val ∈ A then
          {v | dotProduct (fun j : Fin d => v j.castSucc) (e i).val + 1 ≤ v (Fin.last d)}
        else
          {v | v (Fin.last d) + 1 ≤ dotProduct (fun j : Fin d => v j.castSucc) (e i).val}
      have hconv : ∀ i ∈ (univ : Finset (Fin n)), Convex K (F i) := by
        intro i _ v₁ hv₁ v₂ hv₂ t₁ t₂ ht₁ ht₂ hsum
        dsimp only [F] at hv₁ hv₂ ⊢
        have hdot : dotProduct (fun j : Fin d => (t₁ • v₁ + t₂ • v₂) j.castSucc) (e i).val =
            t₁ * dotProduct (fun j : Fin d => v₁ j.castSucc) (e i).val +
              t₂ * dotProduct (fun j : Fin d => v₂ j.castSucc) (e i).val := by
          sum_ring [dotProduct, Pi.add_apply, Pi.smul_apply]
        split_ifs at hv₁ hv₂ ⊢ <;>
        · simp only [Set.mem_ofPred_eq] at hv₁ hv₂ ⊢
          rw [hdot, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          nlinarith
      have hhelly_sub : ∀ S ⊆ (univ : Finset (Fin n)),
          S.card = Module.finrank K (Fin (d + 1) → K) + 1 → (⋂ i ∈ S, F i).Nonempty := by
        intro S _ hScard
        rw [Module.finrank_fin_fun] at hScard
        have hTU : S.image (fun i => (e i).val) ⊆ U := fun _ hx => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact (e i).property
        obtain ⟨v, hv⟩ := kirchberger_dual_witness e (Finset.card_pos.mp (by omega))
          (hsub _ hTU (Finset.card_image_le.trans (by omega)))
        exact ⟨v, Set.mem_iInter₂.mpr fun i hiS => by
          have hvi := hv i hiS
          dsimp only [F]
          split_ifs with hA <;> simpa only [hA, ↓reduceIte, Set.mem_ofPred_eq] using hvi⟩
      obtain ⟨v, hv⟩ := Convex.helly_theorem hn hconv hhelly_sub
      have hv_all : ∀ i : Fin n, v ∈ F i := fun i => Set.mem_iInter₂.mp hv i (Finset.mem_univ i)
      refine ⟨fun j : Fin d => v j.castSucc, v (Fin.last d), fun x hxA => ?_, fun y hyB => ?_⟩
      · let i : Fin n := e.symm ⟨x, Finset.mem_union_left B hxA⟩
        have hei : (e i).val = x := congrArg Subtype.val (e.apply_symm_apply _)
        have hvi := hv_all i
        simp only [F, hei, hxA, ↓reduceIte, Set.mem_ofPred_eq] at hvi
        linarith
      · let i : Fin n := e.symm ⟨y, Finset.mem_union_right A hyB⟩
        have hei : (e i).val = y := congrArg Subtype.val (e.apply_symm_apply _)
        have hy_notA : y ∉ A := Finset.disjoint_right.mp hAdisjB hyB
        have hvi := hv_all i
        simp only [F, hei, hy_notA, ↓reduceIte, Set.mem_ofPred_eq] at hvi
        linarith

/-! ### Bárány's Colorful Carathéodory Theorem -/

/-- On a `(d + 1)`-point simplex in `K^d` whose minimum-norm point `q` is nonzero, `q` lies in a
proper facet: some vertex receives weight `0`. -/
private theorem exists_zero_weight_of_min_simplex {v : Fin (d + 1) → Fin d → K} {q : Fin d → K}
    (hq_ne : q ≠ 0) (hq_hull : InIndexedHull v univ q)
    (hq_var : ∀ i : Fin (d + 1), sqNorm q ≤ dotProduct q (v i)) :
    ∃ (i₀ : Fin (d + 1)) (w₁ : Fin (d + 1) → K),
      w₁ i₀ = 0 ∧ (∀ i, 0 ≤ w₁ i) ∧ (∑ i, w₁ i = 1) ∧ q = ∑ i, w₁ i • v i := by
  have hq_pos : 0 < sqNorm q := sqNorm_pos_of_ne_zero hq_ne
  obtain ⟨w₀, hw₀_nn, hw₀_sum, hw₀_eq⟩ := hq_hull
  by_cases h0 : ∃ i₀, w₀ i₀ = 0
  · obtain ⟨i₀, hi₀⟩ := h0
    exact ⟨i₀, w₀, hi₀, fun i => hw₀_nn i (Finset.mem_univ i), hw₀_sum, hw₀_eq⟩
  · push Not at h0
    have hw₀_pos : ∀ i, 0 < w₀ i := fun i => lt_of_le_of_ne (hw₀_nn i (Finset.mem_univ i))
      (Ne.symm (h0 i))
    -- Positive weights force every vertex onto the supporting hyperplane `⟨q, x⟩ = sqNorm q`.
    have hall_eq : ∀ i : Fin (d + 1), dotProduct q (v i) = sqNorm q := by
      intro i
      by_contra hne
      have hgt : sqNorm q < dotProduct q (v i) := lt_of_le_of_ne (hq_var i) (Ne.symm hne)
      have hdot_eq : dotProduct q q = ∑ j : Fin (d + 1), dotProduct q (w₀ j • v j) :=
        (congrArg (dotProduct q) hw₀_eq).trans (dotProduct_sum _ _ _)
      have hsum_lt : sqNorm q < dotProduct q q := by
        rw [hdot_eq]
        calc sqNorm q = ∑ j : Fin (d + 1), w₀ j * sqNorm q := by
              rw [← Finset.sum_mul, hw₀_sum, one_mul]
          _ < ∑ j : Fin (d + 1), w₀ j * dotProduct q (v j) := by
              refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hq_var j)
                (hw₀_nn j (Finset.mem_univ j))) ⟨i, Finset.mem_univ _,
                  mul_lt_mul_of_pos_left hgt (hw₀_pos i)⟩
          _ = ∑ j : Fin (d + 1), dotProduct q (w₀ j • v j) :=
              Finset.sum_congr rfl fun j _ => by rw [dotProduct_smul, smul_eq_mul]
      exact lt_irrefl _ hsum_lt
    -- The `d` edge vectors `v j.succ - v 0` lie in the `(d - 1)`-dimensional hyperplane `ker φ`,
    -- yielding a nontrivial affine dependence for Carathéodory weight elimination.
    let φ : (Fin d → K) →ₗ[K] K :=
      { toFun := fun x => dotProduct q x
        map_add' := fun x y => dotProduct_add _ _ _
        map_smul' := fun r x => by simp }
    let H : Submodule K (Fin d → K) := LinearMap.ker φ
    have hH_ne_top : H ≠ ⊤ := fun htop => by
      have hqH : q ∈ H := htop ▸ Submodule.mem_top
      exact hq_pos.ne' (LinearMap.mem_ker.mp hqH)
    have hH_rank : Module.finrank K H < d := by
      have := Submodule.finrank_lt hH_ne_top
      rwa [Module.finrank_fin_fun] at this
    let L : (Fin d → K) →ₗ[K] H :=
      { toFun := fun c => ⟨∑ j : Fin d, c j • (v j.succ - v 0), by
          rw [LinearMap.mem_ker]
          change dotProduct q (∑ j : Fin d, c j • (v j.succ - v 0)) = 0
          rw [dotProduct_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [dotProduct_smul, smul_eq_mul, dotProduct_sub, hall_eq j.succ, hall_eq 0,
            sub_self, mul_zero]⟩
        map_add' := fun _ _ => Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
        map_smul' := fun _ _ => Subtype.ext (by simp [mul_smul, Finset.smul_sum]) }
    have hrank_lt : Module.finrank K H < Module.finrank K (Fin d → K) := by
      rw [Module.finrank_fin_fun]
      exact hH_rank
    have hker_ne : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hrank_lt
    obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hc_vec : ∑ j : Fin d, c j • (v j.succ - v 0) = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hc_mem)
    let cFull : Fin (d + 1) → K := Fin.cons (-(∑ j : Fin d, c j)) c
    have hcFull_sum : ∑ i : Fin (d + 1), cFull i = 0 := by
      rw [Fin.sum_univ_succ]
      simp [cFull]
    have hcFull_vec : ∑ i : Fin (d + 1), cFull i • v i = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [cFull, Fin.cons_zero, Fin.cons_succ, neg_smul, Finset.sum_smul]
      have hsub : -(∑ j : Fin d, c j • v 0) + ∑ j : Fin d, c j • v j.succ =
          ∑ j : Fin d, c j • (v j.succ - v 0) := by
        rw [add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => (smul_sub _ _ _).symm
      rw [hsub, hc_vec]
    have hcFull_ne : ∃ i ∈ (univ : Finset (Fin (d + 1))), cFull i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc_ne (funext fun j => hall j.succ (Finset.mem_univ _))
    obtain ⟨i₀, w₁, _, hw₁_i₀, hw₁_nn, hw₁_sum, hw₁_vec⟩ :=
      exists_caratheodory_drop hw₀_nn hw₀_sum hcFull_sum hcFull_vec hcFull_ne
    exact ⟨i₀, w₁, hw₁_i₀, fun i => hw₁_nn i (Finset.mem_univ i), hw₁_sum,
      hw₀_eq.trans hw₁_vec.symm⟩

/-- Origin case (`p = 0`) of Bárány's Colorful Carathéodory theorem over every ordered field `K`. -/
private theorem colorful_caratheodory_origin (C' : Fin (d + 1) → Set (Fin d → K))
    (hC' : ∀ i, (0 : Fin d → K) ∈ convexHull K (C' i)) :
    ∃ (c : Fin (d + 1) → Fin d → K) (w : Fin (d + 1) → K),
      (∀ i, c i ∈ C' i) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (0 : Fin d → K) = ∑ i, w i • c i := by
  have hcar : ∀ i : Fin (d + 1), ∃ (pts : Fin (d + 1) → Fin d → K) (wt : Fin (d + 1) → K),
      (∀ j, pts j ∈ C' i) ∧ (∀ j, 0 ≤ wt j) ∧ (∑ j, wt j = 1) ∧ 0 = ∑ j, wt j • pts j :=
    fun i => caratheodory_fin_of_mem_convexHull (hC' i)
  choose pts wt hpts_mem hwt_nn hwt_sum hwt_zero using hcar
  -- Minimize `sqNorm (qOf σ)` over the finite set of colorful `(d + 1)`-tuples `σ`.
  let σType := Fin (d + 1) → Fin (d + 1)
  let vOf (σ : σType) : Fin (d + 1) → Fin d → K := fun i => pts i (σ i)
  have hmin_ex : ∀ σ : σType, ∃ q : Fin d → K, InIndexedHull (vOf σ) univ q ∧
      (∀ i : Fin (d + 1), sqNorm q ≤ dotProduct q (vOf σ i)) ∧
      ∀ y : Fin d → K, InIndexedHull (vOf σ) univ y → sqNorm q ≤ sqNorm y := fun σ => by
    obtain ⟨q, hq, hv, hgl⟩ := exists_simplex_min_sqDist (Nat.succ_pos d) (vOf σ) 0
    simp only [sub_zero] at hv hgl
    exact ⟨q, hq, hv, hgl⟩
  choose qOf hq_hull hq_var hq_min using hmin_ex
  obtain ⟨σ₀, _, hσ₀_min⟩ := Finset.exists_min_image (univ : Finset σType)
    (fun σ => sqNorm (qOf σ)) ⟨fun _ => 0, Finset.mem_univ _⟩
  -- If `qOf σ₀ ≠ 0`, drop a zero-weight color `i₀` and swap in a strictly closer point of `C' i₀`.
  have hq₀_zero : qOf σ₀ = 0 := by
    by_contra hq_ne
    have hq_pos : 0 < sqNorm (qOf σ₀) := sqNorm_pos_of_ne_zero hq_ne
    obtain ⟨i₀, w₁, hw₁_i₀, hw₁_nn, hw₁_sum, hw₁_eq⟩ :=
      exists_zero_weight_of_min_simplex hq_ne (hq_hull σ₀) (hq_var σ₀)
    have hex_neg : ∃ j₀ : Fin (d + 1), dotProduct (qOf σ₀) (pts i₀ j₀) < sqNorm (qOf σ₀) := by
      by_contra hall
      push Not at hall
      have hsum_pos : 0 < dotProduct (qOf σ₀) (∑ j, wt i₀ j • pts i₀ j) := by
        rw [dotProduct_sum]
        calc (0 : K) < sqNorm (qOf σ₀) := hq_pos
          _ = ∑ j, wt i₀ j * sqNorm (qOf σ₀) := by
              rw [← Finset.sum_mul, hwt_sum i₀, one_mul]
          _ ≤ ∑ j, wt i₀ j * dotProduct (qOf σ₀) (pts i₀ j) :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hall j) (hwt_nn i₀ j)
          _ = ∑ j, dotProduct (qOf σ₀) (wt i₀ j • pts i₀ j) :=
              Finset.sum_congr rfl fun j _ => by rw [dotProduct_smul, smul_eq_mul]
      rw [← hwt_zero i₀, dotProduct_zero] at hsum_pos
      exact lt_irrefl _ hsum_pos
    obtain ⟨j₀, hj₀⟩ := hex_neg
    let σ₁ : σType := Function.update σ₀ i₀ j₀
    obtain ⟨t₀, ht₀_pos, ht₀_le, hy_sq⟩ := exists_lineSearch_sqNorm_lt hj₀
    have hq_σ₁ : qOf σ₀ = ∑ i, w₁ i • vOf σ₁ i := by
      rw [hw₁_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = i₀
      · subst hi
        simp [hw₁_i₀]
      · simp [vOf, σ₁, Function.update_of_ne hi]
    have hy_hull : InIndexedHull (vOf σ₁) univ ((1 - t₀) • qOf σ₀ + t₀ • pts i₀ j₀) := by
      have hupd : vOf σ₁ i₀ = pts i₀ j₀ := by simp [vOf, σ₁]
      rw [← hupd]
      exact inIndexedHull_lineSegment ⟨w₁, fun i _ => hw₁_nn i, hw₁_sum, hq_σ₁⟩
        ht₀_pos.le (by linarith)
    have hle1 : sqNorm (qOf σ₁) ≤ sqNorm ((1 - t₀) • qOf σ₀ + t₀ • pts i₀ j₀) :=
      hq_min σ₁ _ hy_hull
    have hle2 : sqNorm (qOf σ₀) ≤ sqNorm (qOf σ₁) := hσ₀_min σ₁ (Finset.mem_univ σ₁)
    linarith
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := hq_hull σ₀
  rw [hq₀_zero] at hw_eq
  exact ⟨vOf σ₀, w, fun i => hpts_mem i (σ₀ i), fun i => hw_nn i (Finset.mem_univ i), hw_sum, hw_eq⟩

/-- Bárány's (1982) Colorful Carathéodory Theorem over every linearly ordered field `K`. -/
theorem colorful_caratheodory (C : Fin (d + 1) → Set (Fin d → K)) (p : Fin d → K)
    (hp : ∀ i : Fin (d + 1), p ∈ convexHull K (C i)) :
    ∃ (c : Fin (d + 1) → Fin d → K) (w : Fin (d + 1) → K),
      (∀ i, c i ∈ C i) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ p = ∑ i, w i • c i := by
  let C' : Fin (d + 1) → Set (Fin d → K) := fun i => (fun x => x - p) '' C i
  have hC' : ∀ i, (0 : Fin d → K) ∈ convexHull K (C' i) := by
    intro i
    obtain ⟨q, w, hq, hw_nn, hw_sum, hp_eq⟩ := caratheodory_fin_of_mem_convexHull (hp i)
    have hzero_eq : (0 : Fin d → K) = ∑ j : Fin (d + 1), w j • (q j - p) := by
      rw [sum_smul_sub_const hw_sum p, ← hp_eq, sub_self]
    rw [hzero_eq]
    exact sum_smul_mem_convexHull (fun j _ => ⟨q j, hq j, rfl⟩) (fun j _ => hw_nn j) hw_sum
  obtain ⟨c', w, hc'_mem, hw_nn, hw_sum, hzero_eq⟩ := colorful_caratheodory_origin C' hC'
  choose c hc_mem hc_eq using hc'_mem
  refine ⟨c, w, hc_mem, hw_nn, hw_sum, ?_⟩
  have hc'_sum : ∑ i, w i • c' i = (∑ i, w i • c i) - p := by
    have hcongr : ∑ i, w i • c' i = ∑ i, w i • (c i - p) :=
      Finset.sum_congr rfl fun i _ => by rw [← hc_eq i]
    rw [hcongr, sum_smul_sub_const hw_sum p]
  rw [hc'_sum] at hzero_eq
  exact (sub_eq_zero.mp hzero_eq.symm).symm

/-! ### Sarkaria–Bárány–Onn Tverberg Theorem, Sharpness, and Rado's Centerpoint -/

/-- Centered simplex vectors `v : Fin r → Fin (r - 1) → K` for Sarkaria's tensor-product proof of
Tverberg's theorem. -/
private def sarkariaSimplexVec (K : Type u) [Field K] (r : ℕ) (k : Fin r) (a : Fin (r - 1)) : K :=
  if k.val < r - 1 then (if a.val = k.val then 1 else 0) else -1

/-- The centered simplex vectors `sarkariaSimplexVec K r` have vanishing coordinate sums and only
constant linear dependencies. -/
private theorem sarkaria_simplex_sum_and_ker {r : ℕ} (hr : 2 ≤ r) :
    (∀ a : Fin (r - 1), ∑ k : Fin r, sarkariaSimplexVec K r k a = 0) ∧
    (∀ α : Fin r → K, (∀ a : Fin (r - 1), ∑ k : Fin r, α k * sarkariaSimplexVec K r k a = 0) →
      ∀ k : Fin r, α k = α ⟨r - 1, by omega⟩) := by
  have hpair_eval : ∀ (α : Fin r → K) (a : Fin (r - 1)),
      ∑ k : Fin r, α k * sarkariaSimplexVec K r k a =
        α ⟨a.val, by omega⟩ - α ⟨r - 1, by omega⟩ := by
    intro α a
    let ka : Fin r := ⟨a.val, by omega⟩
    let kl : Fin r := ⟨r - 1, by omega⟩
    have hne : ka ≠ kl := fun h => by
      have hval := congrArg Fin.val h
      have halt := a.isLt
      change a.val = r - 1 at hval
      omega
    have hsub : ∑ k : Fin r, α k * sarkariaSimplexVec K r k a =
        α ka * sarkariaSimplexVec K r ka a + α kl * sarkariaSimplexVec K r kl a := by
      rw [← Finset.sum_pair (f := fun k => α k * sarkariaSimplexVec K r k a) hne]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hnot => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      dsimp only [sarkariaSimplexVec]
      have hk_lt : k.val < r - 1 := by
        have := k.isLt
        have hne_val : k.val ≠ r - 1 := fun heq => hnot.right (Fin.ext heq)
        omega
      have hne_a : a.val ≠ k.val := fun heq => hnot.left (Fin.ext heq.symm)
      simp [hk_lt, hne_a]
    rw [hsub]
    simp [sarkariaSimplexVec, ka, kl, a.isLt]
    ring
  refine ⟨fun a => by simpa using hpair_eval (fun _ => 1) a, fun α hα k => ?_⟩
  by_cases hkm : k.val < r - 1
  · have ha := hα ⟨k.val, hkm⟩
    rw [hpair_eval α ⟨k.val, hkm⟩] at ha
    linarith
  · have hkval : k.val = r - 1 := by omega
    have hkeq : k = ⟨r - 1, by omega⟩ := Fin.ext hkval
    rw [hkeq]

/-- Tverberg's Theorem (1966/1981; Sarkaria 1992; Bárány–Onn 1997) over every linearly ordered
field `K`, for every `r ≥ 1` (prime powers and composites alike) and every `d ≥ 0`. -/
theorem tverberg_partition {r : ℕ} (hr : 1 ≤ r)
    (p : Fin ((r - 1) * (d + 1) + 1) → Fin d → K) :
    ∃ (P : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))) (z : Fin d → K),
      (∀ k : Fin r, (P k).Nonempty) ∧
      (∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → Disjoint (P k₁) (P k₂)) ∧
      ∀ k : Fin r, InIndexedHull p (P k) z := by
  by_cases hr1 : r = 1
  · subst hr1
    refine ⟨fun _ => univ, p ⟨0, by omega⟩, fun _ => ⟨⟨0, by omega⟩, Finset.mem_univ _⟩,
      fun k₁ k₂ hne => absurd (Subsingleton.elim k₁ k₂) hne, fun _ =>
        ⟨fun _ => 1, fun _ _ => zero_le_one, by simp, ?_⟩⟩
    have hsum1 : ∑ i : Fin ((1 - 1) * (d + 1) + 1), (1 : K) • p i = p ⟨0, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · exact one_smul K _
      · intro i _ hi
        have hi0 : i.val = 0 := by
          have := i.isLt
          omega
        exact absurd (Fin.ext hi0) hi
      · intro h
        exact absurd (Finset.mem_univ _) h
    exact hsum1.symm
  · -- Lift to the `(r - 1)(d + 1)`-dimensional Sarkaria tensor product and apply Bárány's theorem.
    have hr2 : 2 ≤ r := by omega
    let m := r - 1
    let D := m * (d + 1)
    let N := D + 1
    let v : Fin r → Fin m → K := sarkariaSimplexVec K r
    obtain ⟨hv_sum, hv_ker⟩ := sarkaria_simplex_sum_and_ker (K := K) hr2
    let pHat : Fin N → Fin (d + 1) → K := fun i => Fin.cons 1 (p i)
    let ten (k : Fin r) (i : Fin N) : Fin D → K := fun idx =>
      v k (finProdFinEquiv.symm idx).fst * pHat i (finProdFinEquiv.symm idx).snd
    let C : Fin N → Set (Fin D → K) := fun i => Set.range fun k : Fin r => ten k i
    have hr_pos : (0 : K) < (r : K) := Nat.cast_pos.mpr (by omega)
    have h0_mem : ∀ i : Fin N, (0 : Fin D → K) ∈ convexHull K (C i) := fun i => by
      have hzero_sum : (0 : Fin D → K) = ∑ k : Fin r, ((1 : K) / (r : K)) • ten k i := by
        funext idx
        simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ten]
        have hfac : ∑ k : Fin r, (1 : K) / (r : K) * (v k (finProdFinEquiv.symm idx).fst *
            pHat i (finProdFinEquiv.symm idx).snd) =
            ((1 : K) / (r : K) * pHat i (finProdFinEquiv.symm idx).snd) *
              ∑ k : Fin r, v k (finProdFinEquiv.symm idx).fst := by
          sum_ring
        rw [hfac, hv_sum, mul_zero]
      rw [hzero_sum]
      refine sum_smul_mem_convexHull (fun k _ => ⟨k, rfl⟩)
        (fun _ _ => div_nonneg zero_le_one hr_pos.le) ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hr_pos.ne']
    obtain ⟨c, w, hc_mem, hw_nn, hw_sum, hzero_eq⟩ := colorful_caratheodory C 0 h0_mem
    choose col hcol using hc_mem
    -- Group indices by chosen simplex color `col i ∈ Fin r`; kernel property equates all parts.
    let P : Fin r → Finset (Fin N) := fun k => univ.filter fun i => col i = k
    have hP_disj : ∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → Disjoint (P k₁) (P k₂) := fun k₁ k₂ hne =>
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
    have hcoord : ∀ (b : Fin (d + 1)) (k : Fin r),
        ∑ i ∈ P k, w i * pHat i b = ∑ i ∈ P ⟨m, by omega⟩, w i * pHat i b := fun b =>
      hv_ker (fun k => ∑ i ∈ P k, w i * pHat i b) fun a => by
        have hidx := congrFun hzero_eq (finProdFinEquiv (a, b))
        simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hidx
        calc ∑ k : Fin r, (∑ i ∈ P k, w i * pHat i b) * v k a
            = ∑ k : Fin r, ∑ i ∈ P k, w i * (v k a * pHat i b) := by
              sum_ring
          _ = ∑ k : Fin r, ∑ i ∈ P k, w i * (v (col i) a * pHat i b) :=
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i hi => by
                rw [(Finset.mem_filter.mp hi).right]
          _ = ∑ i : Fin N, w i * (v (col i) a * pHat i b) :=
              Finset.sum_fiberwise_of_maps_to (g := col) (t := univ)
                (fun _ _ => Finset.mem_univ _) _
          _ = ∑ i : Fin N, w i * c i (finProdFinEquiv (a, b)) :=
              Finset.sum_congr rfl fun i _ => by
                rw [← hcol i]
                simp only [ten, Equiv.symm_apply_apply]
          _ = 0 := hidx.symm
    have hS_eq : ∀ k : Fin r, ∑ i ∈ P k, w i = (1 : K) / (r : K) := by
      have hall : ∀ k : Fin r, ∑ i ∈ P k, w i = ∑ i ∈ P ⟨m, by omega⟩, w i := fun k => by
        simpa [pHat] using hcoord 0 k
      have htot : ∑ k : Fin r, ∑ i ∈ P k, w i = 1 :=
        (Finset.sum_fiberwise_of_maps_to (g := col) (t := univ)
          (fun _ _ => Finset.mem_univ _) w).trans hw_sum
      have hmul : (r : K) * ∑ i ∈ P ⟨m, by omega⟩, w i = 1 := by
        simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
          (Finset.sum_congr rfl fun k _ => (hall k).symm).trans htot
      intro k
      rw [hall k, eq_div_iff hr_pos.ne', mul_comm]
      exact hmul
    have hPne : ∀ k : Fin r, (P k).Nonempty := fun k => by
      by_contra hemp
      have h0 := hS_eq k
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at h0
      exact (div_pos zero_lt_one hr_pos).ne h0
    let z : Fin d → K := ∑ i ∈ P ⟨m, by omega⟩, ((r : K) * w i) • p i
    refine ⟨P, z, hPne, hP_disj, fun k =>
      ⟨fun i => (r : K) * w i, fun i _ => mul_nonneg hr_pos.le (hw_nn i),
        by rw [← Finset.mul_sum, hS_eq k, mul_one_div_cancel hr_pos.ne'], ?_⟩⟩
    funext j
    dsimp only [z]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    congr 1
    simpa [pHat] using (hcoord j.succ k).symm

/-- Small distinct perturbation `ε c = (c + 1) / (2 r (d + 1))` for the Tverberg sharpness
construction. -/
private def tverbergSharpEps (K : Type u) [Field K] (d r : ℕ) (c : Fin (r - 1)) : K :=
  ((c.val + 1 : ℕ) : K) / ((2 * r * (d + 1) : ℕ) : K)

/-- Point `(c, cl)` in the `(d + 1)`-cluster Tverberg sharpness family near `0` and the `d`
standard basis vectors. -/
private def tverbergSharpClusterPt (K : Type u) [Field K] (d r : ℕ)
    (c : Fin (r - 1)) (cl : Fin (d + 1)) : Fin d → K :=
  Fin.cases (fun _ => tverbergSharpEps K d r c)
    (fun j₀ t => if t = j₀ then 1 + tverbergSharpEps K d r c else 0) cl

/-- Flattened `(r - 1)(d + 1)`-point family witnessing Tverberg sharpness. -/
private def tverbergSharpFamily (K : Type u) [Field K] (d r : ℕ) :
    Fin ((r - 1) * (d + 1)) → Fin d → K := fun idx =>
  tverbergSharpClusterPt K d r (finProdFinEquiv.symm idx).fst (finProdFinEquiv.symm idx).snd

/-- Perturbed `(d + 1)`-cluster point family of size `(r - 1)(d + 1)` witnessing Tverberg sharpness:
distinct perturbations near the origin and the `d` standard basis vectors are injective and bounded
inside `(0, 1 / (2 (d + 1)))`. -/
private theorem tverberg_sharp_clusters_spec (K : Type u) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d r : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r) :
    (∀ c : Fin (r - 1), 0 < tverbergSharpEps K d r c) ∧
    (∀ c : Fin (r - 1), tverbergSharpEps K d r c < (1 : K) / ((2 * (d + 1) : ℕ) : K)) ∧
    Function.Injective (tverbergSharpFamily K d r) := by
  let D : K := ((2 * r * (d + 1) : ℕ) : K)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
    (by omega))
  have hε_pos : ∀ c : Fin (r - 1), 0 < tverbergSharpEps K d r c := fun c =>
    div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hD_pos
  have hε_lt : ∀ c : Fin (r - 1),
      tverbergSharpEps K d r c < (1 : K) / ((2 * (d + 1) : ℕ) : K) := fun c => by
    have h2d : (0 : K) < ((2 * (d + 1) : ℕ) : K) := Nat.cast_pos.mpr (by omega)
    dsimp only [tverbergSharpEps]
    rw [div_lt_div_iff₀ hD_pos h2d, one_mul]
    have hnat : (c.val + 1) * (2 * (d + 1)) < 2 * r * (d + 1) := by
      have hcr : c.val + 1 < r := by
        have := c.isLt
        omega
      calc (c.val + 1) * (2 * (d + 1)) < r * (2 * (d + 1)) :=
            Nat.mul_lt_mul_of_pos_right hcr (by omega)
        _ = 2 * r * (d + 1) := by ring
    dsimp only [D]
    exact_mod_cast hnat
  have hε_lt1 : ∀ c : Fin (r - 1), tverbergSharpEps K d r c < 1 := fun c =>
    (hε_lt c).trans (by
      rw [div_lt_one (Nat.cast_pos.mpr (by omega))]
      have : 1 < 2 * (d + 1) := by omega
      exact_mod_cast this)
  have hε_inj : Function.Injective (tverbergSharpEps K d r) := fun c₁ c₂ h => by
    have h1 : ((c₁.val + 1 : ℕ) : K) = ((c₂.val + 1 : ℕ) : K) :=
      mul_right_cancel₀ hD_pos.ne' ((div_eq_div_iff hD_pos.ne' hD_pos.ne').mp h)
    have h2 : c₁.val + 1 = c₂.val + 1 := Nat.cast_injective h1
    exact Fin.ext (by omega)
  have hpt_inj : ∀ c₁ c₂ cl₁ cl₂,
      tverbergSharpClusterPt K d r c₁ cl₁ = tverbergSharpClusterPt K d r c₂ cl₂ →
        c₁ = c₂ ∧ cl₁ = cl₂ := by
    intro c₁ c₂ cl₁ cl₂
    refine Fin.cases ?_ (fun j₁ => ?_) cl₁ <;> refine Fin.cases ?_ (fun j₂ => ?_) cl₂ <;> intro h
    · simp only [tverbergSharpClusterPt, Fin.cases_zero] at h
      exact ⟨hε_inj (congrFun h ⟨0, hd⟩), rfl⟩
    · simp only [tverbergSharpClusterPt, Fin.cases_zero, Fin.cases_succ] at h
      have hc := congrFun h j₂
      simp only [↓reduceIte] at hc
      linarith [hε_lt1 c₁, hε_pos c₂]
    · simp only [tverbergSharpClusterPt, Fin.cases_zero, Fin.cases_succ] at h
      have hc := congrFun h j₁
      simp only [↓reduceIte] at hc
      linarith [hε_lt1 c₂, hε_pos c₁]
    · simp only [tverbergSharpClusterPt, Fin.cases_succ] at h
      by_cases hj : j₁ = j₂
      · subst hj
        have hc := congrFun h j₁
        simp only [↓reduceIte] at hc
        exact ⟨hε_inj (add_left_cancel hc), rfl⟩
      · have hc := congrFun h j₁
        simp only [↓reduceIte, ite_eq_right hj] at hc
        linarith [hε_pos c₁]
  refine ⟨hε_pos, hε_lt, fun i₁ i₂ h => ?_⟩
  obtain ⟨hc, hcl⟩ := hpt_inj _ _ _ _ h
  exact finProdFinEquiv.symm.injective (Prod.ext hc hcl)

/-- Pigeonhole obstruction on `(r - 1)`-element clusters: `r` pairwise disjoint subsets of
`Fin ((r - 1) * (d + 1))` cannot all intersect the same cluster `cl : Fin (d + 1)`. -/
private theorem tverberg_cluster_pigeonhole {d r : ℕ} (hr : 1 ≤ r)
    {P : Fin r → Finset (Fin ((r - 1) * (d + 1)))}
    (hPdisj : ∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → Disjoint (P k₁) (P k₂)) (cl : Fin (d + 1))
    (hall : ∀ k : Fin r, ∃ idx ∈ P k, (finProdFinEquiv.symm idx).snd = cl) : False := by
  let m := r - 1
  have hcluster_card :
      (univ.filter fun idx : Fin (m * (d + 1)) =>
        (finProdFinEquiv.symm idx).snd = cl).card = m := by
    have heq : (univ.filter fun idx : Fin (m * (d + 1)) => (finProdFinEquiv.symm idx).snd = cl) =
        univ.image (fun c : Fin m => finProdFinEquiv (c, cl)) := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        exact ⟨(finProdFinEquiv.symm idx).fst, by rw [← h, Equiv.apply_symm_apply]⟩
      · rintro ⟨c, rfl⟩
        simp
    rw [heq, Finset.card_image_of_injective _ (fun c₁ c₂ h =>
      (Prod.mk.inj (finProdFinEquiv.injective h)).left), Finset.card_fin]
  choose f hfP hfcl using hall
  have hfinj : Function.Injective f := fun k₁ k₂ h => by
    by_contra hne
    exact Finset.disjoint_left.mp (hPdisj k₁ k₂ hne) (hfP k₁) (h ▸ hfP k₂)
  have hsub : univ.image f ⊆
      univ.filter (fun idx : Fin (m * (d + 1)) => (finProdFinEquiv.symm idx).snd = cl) := by
    intro idx hidx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hidx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfcl k⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin, hcluster_card] at hle
  omega

/-- Unit-sharp strictly injective counterexample to Tverberg's theorem at `(r - 1) * (d + 1)`
points for all `d ≥ 1` and `r ≥ 1`. -/
theorem exists_injective_no_tverberg_partition (K : Type u) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    ∃ p : Fin ((r - 1) * (d + 1)) → Fin d → K, Function.Injective p ∧
      ¬ ∃ (P : Fin r → Finset (Fin ((r - 1) * (d + 1)))) (z : Fin d → K),
        (∀ k : Fin r, (P k).Nonempty) ∧
        (∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → Disjoint (P k₁) (P k₂)) ∧
        ∀ k : Fin r, InIndexedHull p (P k) z := by
  by_cases hr1 : r = 1
  · subst hr1
    have h0 : (1 - 1) * (d + 1) = 0 := by omega
    refine ⟨fun i => Fin.elim0 (i.cast h0), fun i => Fin.elim0 (i.cast h0), ?_⟩
    rintro ⟨P, _, hne, _, _⟩
    obtain ⟨i, _⟩ := hne 0
    exact Fin.elim0 (i.cast h0)
  · have hr2 : 2 ≤ r := by omega
    let p : Fin ((r - 1) * (d + 1)) → Fin d → K := tverbergSharpFamily K d r
    obtain ⟨hε_pos, hε_lt, hp_inj⟩ := tverberg_sharp_clusters_spec K hd hr2
    refine ⟨p, hp_inj, ?_⟩
    rintro ⟨P, z, _, hPdisj, hPhull⟩
    -- Either `∑ z t ≤ 1` (forcing all `r` parts into the origin cluster `0`), or some coordinate
    -- exceeds `1 / (2 (d + 1))` (forcing all `r` parts into that basis cluster `j₀.succ`).
    by_cases hsum_le : ∑ t : Fin d, z t ≤ 1
    · refine tverberg_cluster_pigeonhole hr hPdisj 0 fun k => ?_
      by_contra hno0
      push Not at hno0
      obtain ⟨w, hw_nn, hw_sum, hz_eq⟩ := hPhull k
      have hgt1 : ∀ idx ∈ P k, 1 < ∑ t : Fin d, p idx t := fun idx hidx => by
        have hne0 := hno0 idx hidx
        dsimp only [p, tverbergSharpFamily]
        generalize hcl : (finProdFinEquiv.symm idx).snd = cl at hne0 ⊢
        refine Fin.cases (fun h => absurd rfl h) (fun j₀ _ => ?_) cl hne0
        simp only [tverbergSharpClusterPt, Fin.cases_succ]
        rw [Finset.sum_eq_single j₀]
        · simp only [↓reduceIte]
          linarith [hε_pos (finProdFinEquiv.symm idx).fst]
        · intro t _ ht
          simp [ht]
        · intro h
          exact absurd (Finset.mem_univ _) h
      have hsum_gt : 1 < ∑ t : Fin d, z t := by
        rw [hz_eq]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        have hfact : ∑ idx ∈ P k, ∑ t : Fin d, w idx * p idx t =
            ∑ idx ∈ P k, w idx * ∑ t : Fin d, p idx t :=
          Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        rw [hfact]
        exact lt_sum_mul_of_forall_lt hw_nn hw_sum hgt1
      linarith
    · push Not at hsum_le
      obtain ⟨j₀, -, hj₀⟩ := Finset.exists_lt_of_card_mul_lt_sum (s := Finset.univ)
        (f := z) (c := (1 : K) / ((2 * (d + 1) : ℕ) : K)) <| by
          have hlt1 : (d : K) * ((1 : K) / ((2 * (d + 1) : ℕ) : K)) < 1 := by
            rw [mul_one_div, div_lt_one (Nat.cast_pos.mpr (by omega))]
            have hd_lt : d < 2 * (d + 1) := by omega
            exact_mod_cast hd_lt
          rw [Finset.card_univ, Fintype.card_fin]
          linarith
      refine tverberg_cluster_pigeonhole hr hPdisj j₀.succ fun k => ?_
      by_contra hno
      push Not at hno
      obtain ⟨w, hw_nn, hw_sum, hz_eq⟩ := hPhull k
      have hcoord_lt : ∀ idx ∈ P k, p idx j₀ < (1 : K) / ((2 * (d + 1) : ℕ) : K) := by
        intro idx hidx
        have hne := hno idx hidx
        dsimp only [p, tverbergSharpFamily]
        generalize hcl : (finProdFinEquiv.symm idx).snd = cl at hne ⊢
        refine Fin.cases (fun _ => hε_lt _) (fun j hne' => ?_) cl hne
        simp only [tverbergSharpClusterPt, Fin.cases_succ]
        rw [ite_eq_right (fun h => hne' (congrArg Fin.succ h.symm))]
        exact div_pos zero_lt_one (Nat.cast_pos.mpr (by omega))
      have hz_le : z j₀ ≤ (1 : K) / ((2 * (d + 1) : ℕ) : K) := by
        have hz := congrFun hz_eq j₀
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hz
        rw [hz]
        calc ∑ idx ∈ P k, w idx * p idx j₀
            ≤ ∑ idx ∈ P k, w idx * ((1 : K) / ((2 * (d + 1) : ℕ) : K)) :=
              Finset.sum_le_sum fun idx hidx => mul_le_mul_of_nonneg_left
                (hcoord_lt idx hidx).le (hw_nn idx hidx)
          _ = (1 : K) / ((2 * (d + 1) : ℕ) : K) := by rw [← Finset.sum_mul, hw_sum, one_mul]
      linarith

/-- Rado's (1946) Centerpoint Theorem over every linearly ordered field `K` with exact threshold
`(n + d) / (d + 1)`. -/
theorem exists_rado_centerpoint {n : ℕ} (p : Fin n → Fin d → K) :
    ∃ c : Fin d → K, ∀ (a : Fin d → K) (γ : K), dotProduct a c ≤ γ →
      (n + d) / (d + 1) ≤ (univ.filter fun i : Fin n => dotProduct a (p i) ≤ γ).card := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, fun _ _ _ => ?_⟩
    rw [zero_add, Nat.div_eq_of_lt (Nat.lt_succ_self d)]
    exact Nat.zero_le _
  let r := (n + d) / (d + 1)
  have hr1 : 1 ≤ r := by
    dsimp only [r]
    exact Nat.div_pos (by omega) (by omega)
  have hNle : (r - 1) * (d + 1) + 1 ≤ n := by
    have hmul : r * (d + 1) ≤ n + d := Nat.div_mul_le_self (n + d) (d + 1)
    have hsub : (r - 1) * (d + 1) + (d + 1) = r * (d + 1) := by
      have : r = (r - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.add_mul, one_mul]
    omega
  -- Apply Tverberg's theorem to the first `(r - 1)(d + 1) + 1` points to obtain the centerpoint.
  let emb : Fin ((r - 1) * (d + 1) + 1) → Fin n := fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hNle⟩
  have hemb_inj : Function.Injective emb := fun i j h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
  obtain ⟨P, c, hPne, hPdisj, hPhull⟩ := tverberg_partition hr1 (p ∘ emb)
  refine ⟨c, fun a γ hac => ?_⟩
  -- Every Tverberg part `P k` contains at least one point in the closed half-space `⟨a, x⟩ ≤ γ`.
  have hex : ∀ k : Fin r, ∃ idx ∈ P k, dotProduct a (p (emb idx)) ≤ γ := by
    intro k
    by_contra hall
    push Not at hall
    obtain ⟨w, hw_nn, hw_sum, hc_eq⟩ := hPhull k
    have hgt : γ < dotProduct a c := by
      rw [hc_eq, dotProduct_sum]
      have hrew : ∑ idx ∈ P k, dotProduct a (w idx • (p ∘ emb) idx) =
          ∑ idx ∈ P k, w idx * dotProduct a (p (emb idx)) :=
        Finset.sum_congr rfl fun idx _ => by
          rw [dotProduct_smul, smul_eq_mul]
          rfl
      rw [hrew]
      exact lt_sum_mul_of_forall_lt hw_nn hw_sum hall
    linarith
  choose f hfP hfdot using hex
  have hfinj : Function.Injective (fun k : Fin r => emb (f k)) := fun k₁ k₂ h => by
    by_contra hne
    have hfeq := hemb_inj h
    exact Finset.disjoint_left.mp (hPdisj k₁ k₂ hne) (hfP k₁) (hfeq ▸ hfP k₂)
  have hsub : univ.image (fun k : Fin r => emb (f k)) ⊆
      univ.filter (fun i : Fin n => dotProduct a (p i) ≤ γ) := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfdot k⟩
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hfinj, Finset.card_fin] at hcard

end OrderedFieldHeadlines

end Cslib.Combinatorics.OrderedFieldConvexity
