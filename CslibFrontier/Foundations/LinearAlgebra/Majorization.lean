/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Majorization, Karamata, Schur Convexity, Muirhead, and AM–GM over Ordered Rings and Fields

Topology-free majorization and classical symmetric-inequality theory over arbitrary linearly
ordered commutative rings and fields `F`, built directly on Mathlib's `Tuple.sortDesc`,
`doublyStochastic`, `Equiv.Perm.permMatrix`, and `ConvexOn`:

1. **Hardy–Littlewood–Pólya Three-Way Majorization Theorem (1929/1934):** equivalence between
   partial-sum majorization `VecMajorizes x y`, existence of a doubly stochastic matrix
   `M ∈ doublyStochastic F (Fin n)` with `y = M *ᵥ x`, and finite chains of elementary pinching
   `T`-transforms `IsTTransformChain x y`.
2. **Karamata's Convex Inequality & Schur Convexity (1932):** two-way characterization of
   majorization via separable sums of `ConvexOn F Set.univ` functions, together with the algebraic
   Schur-convexity criterion (permutation symmetry plus nonincreasingness under `2`-coordinate
   pinching `T`-transforms with `0 ≤ t < 1`).
3. **Muirhead's Theorem (1903) & AM–GM:** exact two-way Muirhead symmetric-sum inequality over
   every linearly ordered field (with the nonnegative forward direction and `n`-variable AM–GM
   plus equality characterization proved over every linearly ordered commutative ring).

## Main definitions

* `Cslib.LinearAlgebra.Majorization.VecMajorizes`: partial-sum majorization via `Tuple.sortDesc`.
* `Cslib.LinearAlgebra.Majorization.tTransformMat`: elementary `2`-coordinate pinching matrix.
* `Cslib.LinearAlgebra.Majorization.IsTTransformChain`: reachability by finite `T`-transform chains.
* `Cslib.LinearAlgebra.Majorization.IsSchurConvexFn`: Schur convexity (`Φ y ≤ Φ x`).
* `Cslib.LinearAlgebra.Majorization.muirheadSymSum`: Muirhead symmetric monomial sum.

## Main results

* `Cslib.LinearAlgebra.Majorization.vecMajorizes_iff_exists_doublyStochastic`
* `Cslib.LinearAlgebra.Majorization.vecMajorizes_iff_isTTransformChain`
* `Cslib.LinearAlgebra.Majorization.karamata_majorization_iff`
* `Cslib.LinearAlgebra.Majorization.isSchurConvexFn_sum_of_convexOn`
* `Cslib.LinearAlgebra.Majorization.isSchurConvexFn_iff_symm_pinch`
* `Cslib.LinearAlgebra.Majorization.muirhead_symmetric_ineq_iff`
* `Cslib.LinearAlgebra.Majorization.muirhead_symmetric_ineq_of_nonneg`
* `Cslib.LinearAlgebra.Majorization.ordered_ring_am_gm`
* `Cslib.LinearAlgebra.Majorization.ordered_ring_am_gm_eq_iff`
-/

public section

namespace Cslib.LinearAlgebra.Majorization

open scoped BigOperators Matrix

universe u v

private abbrev vecSortDesc {α : Type v} [LinearOrder α] {n : ℕ} (x : Fin n → α) : Fin n → α :=
  x ∘ Tuple.sortDesc x

/-- `x` majorizes `y` (`VecMajorizes x y`) if every leading partial sum of `y ∘ Tuple.sortDesc y`
is at most that of `x ∘ Tuple.sortDesc x`, and the total sums coincide. -/
@[expose] def VecMajorizes {F : Type u} [AddCommMonoid F] [LinearOrder F] {n : ℕ}
    (x y : Fin n → F) : Prop :=
  (∀ k : Fin n,
    ∑ i ∈ Finset.Iic k, (y ∘ Tuple.sortDesc y) i ≤
      ∑ i ∈ Finset.Iic k, (x ∘ Tuple.sortDesc x) i) ∧
    ∑ i : Fin n, y i = ∑ i : Fin n, x i

/-- Elementary Robin Hood / pinching `T`-transform matrix `(1 - t) • 1 + t • P_{swap i j}`. -/
@[expose] def tTransformMat {F : Type u} [Ring F] {n : ℕ}
    (i j : Fin n) (t : F) : Matrix (Fin n) (Fin n) F :=
  (1 - t) • (1 : Matrix (Fin n) (Fin n) F) + t • (Equiv.swap i j).permMatrix F

/-- `y` is obtained from `x` by applying a finite sequence of `T`-transforms with parameters
`0 ≤ t_r ≤ 1` (including transpositions at `t_r = 1` and the empty product `1` at `m = 0`). -/
@[expose] def IsTTransformChain {F : Type u} [Ring F] [PartialOrder F] {n : ℕ}
    (x y : Fin n → F) : Prop :=
  ∃ (m : ℕ) (is js : Fin m → Fin n) (ts : Fin m → F),
    (∀ r : Fin m, 0 ≤ ts r ∧ ts r ≤ 1) ∧
    y = (List.ofFn fun r : Fin m => tTransformMat (is r) (js r) (ts r)).prod *ᵥ x

/-- Schur convexity of `Φ : (Fin n → F) → F`: `VecMajorizes x y → Φ y ≤ Φ x`. -/
@[expose] def IsSchurConvexFn {F : Type u} [AddCommMonoid F] [LinearOrder F] {n : ℕ}
    (Φ : (Fin n → F) → F) : Prop :=
  ∀ x y : Fin n → F, VecMajorizes x y → Φ y ≤ Φ x

/-- R. F. Muirhead's symmetric monomial sum `∑_{σ : Perm (Fin n)} ∏_{i : Fin n} x (σ i) ^ a i`. -/
@[expose] def muirheadSymSum {F : Type u} [CommSemiring F] {n : ℕ}
    (a : Fin n → ℕ) (x : Fin n → F) : F :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, x (σ i) ^ a i

/-! ### Shared sorting and single-step pinching machinery -/

private theorem vecSortDesc_eq_self_of_antitone {α : Type v} [LinearOrder α] {n : ℕ}
    {x : Fin n → α} (hx : Antitone x) : x ∘ Tuple.sortDesc x = x :=
  (Tuple.unique_antitone (σ := 1) hx (Tuple.antitone_sortDesc x)).symm

private theorem vecMajorizes_sortDesc {G : Type u} [AddCommMonoid G] [LinearOrder G] {n : ℕ}
    {x y : Fin n → G} (hmaj : VecMajorizes x y) :
    VecMajorizes (vecSortDesc x) (vecSortDesc y) := by
  refine ⟨?_, ?_⟩
  · simpa only [vecSortDesc_eq_self_of_antitone (Tuple.antitone_sortDesc _)] using hmaj.1
  · simp only [vecSortDesc, Function.comp_apply, Equiv.sum_comp]
    exact hmaj.2

private theorem antitone_majorization_pinch_step {G : Type u} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {n : ℕ} {x y : Fin n → G}
    (hx : Antitone x) (hy : Antitone y) (hmaj : VecMajorizes x y) (hxy : x ≠ y) :
    ∃ (p q : Fin n) (δ : G), p < q ∧ 0 < δ ∧
      y p ≤ x p - δ ∧ x q + δ ≤ y q ∧
      let x' : Fin n → G := fun i => if i = p then x p - δ else if i = q then x q + δ else x i
      Antitone x' ∧ VecMajorizes x' y ∧
        (Finset.univ.filter fun r : Fin n => x' r ≠ y r).card <
          (Finset.univ.filter fun r : Fin n => x r ≠ y r).card := by
  rcases n with _ | m
  · exact absurd (funext fun i => Fin.elim0 i) hxy
  have hmaj_raw : (∀ k, ∑ i ∈ Finset.Iic k, y i ≤ ∑ i ∈ Finset.Iic k, x i) ∧
      ∑ i, y i = ∑ i, x i := by
    simpa only [VecMajorizes, vecSortDesc_eq_self_of_antitone hx,
      vecSortDesc_eq_self_of_antitone hy] using hmaj
  have hlt_ne : (Finset.univ.filter fun r : Fin (m + 1) => x r < y r).Nonempty := by
    by_contra hemp
    have hle : ∀ r, y r ≤ x r := fun r => not_lt.mp fun h =>
      hemp ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩⟩
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => sub_nonneg.mpr (hle r)).mp
      (by rw [Finset.sum_sub_distrib, hmaj_raw.2, sub_self])
    exact hxy (funext fun r => sub_eq_zero.mp (h0 r (Finset.mem_univ r)))
  let q := (Finset.univ.filter fun r : Fin (m + 1) => x r < y r).min' hlt_ne
  have hxq_lt_yq : x q < y q := (Finset.mem_filter.mp (Finset.min'_mem _ hlt_ne)).2
  have hq_min : ∀ r, r < q → y r ≤ x r := fun r hrq => not_lt.mp fun h =>
    not_le_of_gt hrq (Finset.min'_le _ r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩))
  have hgt_ne : (Finset.univ.filter fun r : Fin (m + 1) => r < q ∧ y r < x r).Nonempty := by
    by_contra hemp
    exact not_le_of_gt (Finset.sum_lt_sum (fun i hi =>
      (eq_or_lt_of_le (Finset.mem_Iic.mp hi)).elim (fun h => h ▸ hxq_lt_yq.le) fun hlt =>
        not_lt.mp fun h => hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt, h⟩⟩)
      ⟨q, Finset.mem_Iic.mpr le_rfl, hxq_lt_yq⟩) (hmaj_raw.1 q)
  let p := (Finset.univ.filter fun r : Fin (m + 1) => r < q ∧ y r < x r).max' hgt_ne
  have ⟨hpq, hyp_lt_xp⟩ := (Finset.mem_filter.mp (Finset.max'_mem _ hgt_ne)).2
  have hqp : q ≠ p := hpq.ne.symm
  have hmid : ∀ r, p < r → r < q → x r = y r := fun r hpr hrq => le_antisymm
    (not_lt.mp fun h => not_le_of_gt hpr (Finset.le_max' _ r
      (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrq, h⟩))) (hq_min r hrq)
  let δ : G := min (x p - y p) (y q - x q)
  have hδpos : 0 < δ := lt_min (sub_pos.mpr hyp_lt_xp) (sub_pos.mpr hxq_lt_yq)
  have hbp : y p ≤ x p - δ := le_sub_comm.mp (min_le_left _ _)
  have hbq : x q + δ ≤ y q := add_le_of_le_sub_left (min_le_right _ _)
  let x' : Fin (m + 1) → G := fun i => if i = p then x p - δ else if i = q then x q + δ else x i
  have hx'_anti : Antitone x' := Fin.antitone_iff_succ_le.mpr fun i => by
    have hlt : i.castSucc < i.succ := Fin.castSucc_lt_succ
    by_cases h1 : i.succ ≤ p
    · have hb : x' i.succ ≤ x i.succ := by
        dsimp only [x']
        split_ifs with hp' hq'
        · exact hp' ▸ sub_le_self _ hδpos.le
        · exact absurd hq' (ne_of_lt (h1.trans_lt hpq))
        · exact le_rfl
      simpa only [x', ne_of_lt (hlt.trans_le h1), ne_of_lt ((hlt.trans_le h1).trans hpq),
        ↓reduceIte] using hb.trans (hx hlt.le)
    · have hpa : p ≤ i.castSucc := Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ (lt_of_not_ge h1))
      by_cases h2 : i.succ ≤ q
      · have ha : y i.castSucc ≤ x' i.castSucc := by
          dsimp only [x']
          split_ifs with hp' hq'
          · exact hp' ▸ hbp
          · exact absurd hq' (ne_of_lt (hlt.trans_le h2))
          · exact (hmid _ (lt_of_le_of_ne hpa (Ne.symm hp')) (hlt.trans_le h2)).ge
        have hb : x' i.succ ≤ y i.succ := by
          dsimp only [x']
          split_ifs with hp' hq'
          · exact absurd hp' (ne_of_gt (lt_of_not_ge h1))
          · exact hq' ▸ hbq
          · exact (hmid _ (lt_of_not_ge h1) (lt_of_le_of_ne h2 hq')).le
        exact hb.trans ((hy hlt.le).trans ha)
      · have hqa : q ≤ i.castSucc := Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ (lt_of_not_ge h2))
        have ha : x i.castSucc ≤ x' i.castSucc := by
          dsimp only [x']
          split_ifs with hp' hq'
          · exact absurd hp' (ne_of_gt (hpq.trans_le hqa))
          · exact hq' ▸ le_add_of_nonneg_right hδpos.le
          · exact le_rfl
        simpa only [x', ne_of_gt (lt_of_not_ge h1), ne_of_gt (lt_of_not_ge h2), ↓reduceIte] using
          (hx hlt.le).trans ha
  have hdiff_sum : ∀ s : Finset (Fin (m + 1)),
      ∑ i ∈ s, x' i = (∑ i ∈ s, x i) - (if p ∈ s then δ else 0) + (if q ∈ s then δ else 0) :=
    fun s => by
      have hsub : ∑ i ∈ s, (x' i - x i) = -(if p ∈ s then δ else 0) + (if q ∈ s then δ else 0) := by
        have hterm : ∀ i, x' i - x i = (if i = p then -δ else 0) + (if i = q then δ else 0) :=
          fun i => by
            by_cases h1 : i = p
            · simp only [x', h1, hqp.symm, ↓reduceIte, add_zero, sub_sub_cancel_left]
            · by_cases h2 : i = q
              · simp only [x', h2, hqp, ↓reduceIte, zero_add, add_sub_cancel_left]
              · simp only [x', h1, h2, ↓reduceIte, sub_self, add_zero]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
        split_ifs <;> simp only [neg_zero]
      rw [Finset.sum_sub_distrib] at hsub
      rw [eq_add_of_sub_eq hsub]
      abel
  have hx'_maj : VecMajorizes x' y := by
    rw [VecMajorizes, vecSortDesc_eq_self_of_antitone hx'_anti, vecSortDesc_eq_self_of_antitone hy,
      hdiff_sum Finset.univ]
    simp only [Finset.mem_univ, ↓reduceIte, sub_add_cancel]
    refine ⟨fun k => ?_, hmaj_raw.2⟩
    rw [hdiff_sum (Finset.Iic k)]
    simp only [Finset.mem_Iic]
    by_cases hpk : p ≤ k
    · by_cases hqk : q ≤ k
      · simpa only [hpk, hqk, ↓reduceIte, sub_add_cancel] using hmaj_raw.1 k
      · simp only [hpk, hqk, ↓reduceIte, add_zero]
        rcases le_total (x p - y p) (y q - x q) with hcase | hcase
        · have hle : ∑ i ∈ Finset.Iic k, y i ≤ ∑ i ∈ Finset.Iic k, x' i :=
            Finset.sum_le_sum fun i hi => by
              have hik := Finset.mem_Iic.mp hi
              by_cases hip : i = p
              · simp only [x', hip, ↓reduceIte, δ, min_eq_left hcase, sub_sub_cancel, le_rfl]
              · simp only [x', hip, ne_of_lt (hik.trans_lt (lt_of_not_ge hqk)), ↓reduceIte]
                exact hq_min i (hik.trans_lt (lt_of_not_ge hqk))
          rw [hdiff_sum (Finset.Iic k)] at hle
          simpa only [Finset.mem_Iic, hpk, hqk, ↓reduceIte, add_zero] using hle
        · have hkq : k < q := lt_of_not_ge hqk
          have htail : ∑ i ∈ Finset.Ioc k q, y i - ∑ i ∈ Finset.Ioc k q, x i = δ := by
            rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i hi => by
              by_cases hiq : i = q
              · exact show y i - x i = if i = q then δ else 0 by
                  simp only [hiq, ↓reduceIte, δ, min_eq_right hcase]
              · exact show y i - x i = if i = q then δ else 0 by
                  simp only [hiq, ↓reduceIte]
                  rw [hmid i (hpk.trans_lt (Finset.mem_Ioc.mp hi).1)
                    (lt_of_le_of_ne (Finset.mem_Ioc.mp hi).2 hiq), sub_self],
              Finset.sum_ite_eq']
            simp only [Finset.mem_Ioc, hkq, le_rfl, and_self, ↓reduceIte]
          have hqle := hmaj_raw.1 q
          rw [← Finset.Iic_union_Ioc_eq_Iic hkq.le,
            Finset.sum_union (Finset.Iic_disjoint_Ioc le_rfl),
            Finset.sum_union (Finset.Iic_disjoint_Ioc le_rfl), eq_add_of_sub_eq htail] at hqle
          exact le_sub_iff_add_le.mpr (le_of_add_le_add_right (a := ∑ i ∈ Finset.Ioc k q, x i)
            (by simpa only [add_assoc, add_comm δ] using hqle))
    · simpa only [hpk, show ¬ q ≤ k from fun h => hpk (hpq.le.trans h), ↓reduceIte, sub_zero,
        add_zero] using hmaj_raw.1 k
  have hsub : (Finset.univ.filter fun r => x' r ≠ y r) ⊆
      (Finset.univ.filter fun r => x r ≠ y r) := fun r hr =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ r, by
      by_cases hrp : r = p
      · exact hrp ▸ hyp_lt_xp.ne'
      · by_cases hrq : r = q
        · exact hrq ▸ hxq_lt_yq.ne
        · simpa only [x', hrp, hrq, ↓reduceIte] using (Finset.mem_filter.mp hr).2⟩
  have hcard : (Finset.univ.filter fun r => x' r ≠ y r).card <
      (Finset.univ.filter fun r => x r ≠ y r).card :=
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr <|
      (le_total (x p - y p) (y q - x q)).elim
        (fun hcase => ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hyp_lt_xp.ne'⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, x', ↓reduceIte, δ,
            min_eq_left hcase, sub_sub_cancel]⟩)
        (fun hcase => ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hxq_lt_yq.ne⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, x', hqp, ↓reduceIte, δ,
            min_eq_right hcase, add_sub_cancel]⟩))
  exact ⟨p, q, δ, hpq, hδpos, hbp, hbq, hx'_anti, hx'_maj, hcard⟩

/-! ### 1. Hardy–Littlewood–Pólya three-way majorization equivalence -/

private theorem tTransformMat_isDoublyStochastic {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} (i j : Fin n) {t : F} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    tTransformMat i j t ∈ doublyStochastic F (Fin n) :=
  convex_doublyStochastic (one_mem _) permMatrix_mem_doublyStochastic
    (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

private theorem tTransformMat_mulVec_apply {F : Type u} [CommRing F] {n : ℕ}
    (i j : Fin n) (t : F) (x : Fin n → F) (r : Fin n) :
    (tTransformMat i j t *ᵥ x) r = (1 - t) * x r + t * x (Equiv.swap i j r) := by
  simp only [tTransformMat, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.permMatrix_mulVec, Function.comp_apply]

private theorem isTTransformChain_refl {F : Type u} [Ring F] [PartialOrder F] {n : ℕ}
    (x : Fin n → F) : IsTTransformChain x x :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun r => Fin.elim0 r, by
    simp only [List.ofFn_zero, List.prod_nil, Matrix.one_mulVec]⟩

private theorem isTTransformChain_trans {F : Type u} [Ring F] [PartialOrder F] {n : ℕ}
    {x y z : Fin n → F} (hxy : IsTTransformChain x y) (hyz : IsTTransformChain y z) :
    IsTTransformChain x z := by
  rcases hxy with ⟨m₁, is₁, js₁, ts₁, hts₁, hy⟩
  rcases hyz with ⟨m₂, is₂, js₂, ts₂, hts₂, hz⟩
  refine ⟨m₂ + m₁, Fin.append is₂ is₁, Fin.append js₂ js₁, Fin.append ts₂ ts₁,
    Fin.addCases (fun a => by simpa only [Fin.append_left] using hts₂ a)
      (fun b => by simpa only [Fin.append_right] using hts₁ b), ?_⟩
  have hof : (List.ofFn fun r : Fin (m₂ + m₁) =>
      tTransformMat (Fin.append is₂ is₁ r) (Fin.append js₂ js₁ r) (Fin.append ts₂ ts₁ r)) =
      (List.ofFn fun r : Fin m₂ => tTransformMat (is₂ r) (js₂ r) (ts₂ r)) ++
      (List.ofFn fun r : Fin m₁ => tTransformMat (is₁ r) (js₁ r) (ts₁ r)) := by
    refine List.ext_getElem (by simp only [List.length_ofFn, List.length_append])
      fun k hk1 _ => ?_
    simp only [List.length_ofFn] at hk1
    rw [List.getElem_ofFn]
    by_cases hk : k < m₂
    · rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hk), List.getElem_ofFn]
      have heq : (⟨k, hk1⟩ : Fin (m₂ + m₁)) = Fin.castAdd m₁ ⟨k, hk⟩ := rfl
      simp only [heq, Fin.append_left]
    · rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega), List.getElem_ofFn]
      have heq : (⟨k, hk1⟩ : Fin (m₂ + m₁)) = Fin.natAdd m₂ ⟨k - m₂, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_natAdd]; omega)
      simp only [heq, Fin.append_right, List.length_ofFn]
  rw [hof, List.prod_append, ← Matrix.mulVec_mulVec, ← hy, hz]

private theorem isTTransformChain_step {F : Type u} [Ring F] [PartialOrder F] {n : ℕ}
    (x : Fin n → F) (i j : Fin n) {t : F} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsTTransformChain x (tTransformMat i j t *ᵥ x) :=
  ⟨1, fun _ => i, fun _ => j, fun _ => t, fun _ => ⟨ht0, ht1⟩, by
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]⟩

private theorem isTTransformChain_of_perm {F : Type u} [CommRing F] [PartialOrder F]
    [IsOrderedRing F] {n : ℕ} (x : Fin n → F) (σ : Equiv.Perm (Fin n)) :
    IsTTransformChain x (fun i => x (σ i)) := by
  induction σ using Equiv.Perm.swap_induction_on generalizing x with
  | one => exact isTTransformChain_refl x
  | swap_mul τ a b _ ih =>
    have hstep : IsTTransformChain x (fun i => x (Equiv.swap a b i)) := by
      have heq : (fun i => x (Equiv.swap a b i)) = tTransformMat a b 1 *ᵥ x := funext fun r => by
        rw [tTransformMat_mulVec_apply, sub_self, zero_mul, zero_add, one_mul]
      exact heq ▸ isTTransformChain_step x a b zero_le_one le_rfl
    exact isTTransformChain_trans hstep (ih (fun i => x (Equiv.swap a b i)))

private theorem doublyStochastic_implies_vecMajorizes {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {x y : Fin n → F} {M : Matrix (Fin n) (Fin n) F}
    (hM : M ∈ doublyStochastic F (Fin n)) (hy : y = M *ᵥ x) : VecMajorizes x y := by
  refine ⟨fun k => ?_, hy ▸ sum_mulVec_of_mem_doublyStochastic hM⟩
  let N : Matrix (Fin n) (Fin n) F :=
    (Tuple.sortDesc y).permMatrix F * M * (Tuple.sortDesc x)⁻¹.permMatrix F
  have hN : N ∈ doublyStochastic F (Fin n) :=
    mul_mem (mul_mem permMatrix_mem_doublyStochastic hM) permMatrix_mem_doublyStochastic
  have hNy : vecSortDesc y = N *ᵥ vecSortDesc x := by
    have h2 : x = (Tuple.sortDesc x)⁻¹.permMatrix F *ᵥ vecSortDesc x := funext fun i => by
      simp only [Matrix.permMatrix_mulVec, Function.comp_apply, vecSortDesc,
        Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    dsimp only [N]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← h2, ← hy]
    funext i
    rw [Matrix.permMatrix_mulVec]
  let c : Fin n → F := fun j => ∑ i ∈ Finset.Iic k, N i j
  have hc0 : ∀ j, 0 ≤ c j := fun j => Finset.sum_nonneg fun i _ => hN.1 i j
  have hc1 : ∀ j, c j ≤ 1 := fun j =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hN.1 i j).trans_eq
      (sum_col_of_mem_doublyStochastic hN j)
  have hcsum : ∑ j, c j = ∑ j ∈ Finset.Iic k, (1 : F) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => sum_row_of_mem_doublyStochastic hN i
  have hy_part : ∑ i ∈ Finset.Iic k, vecSortDesc y i = ∑ j, c j * vecSortDesc x j := by
    simp only [hNy, Matrix.mulVec, dotProduct, c, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hkx : ∑ j, (c j - if j ≤ k then 1 else 0) * vecSortDesc x k = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilt : Finset.univ.filter (fun j : Fin n => j ≤ k) = Finset.Iic k := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    rw [hfilt, hcsum, sub_self, zero_mul]
  have hdiff : (∑ i ∈ Finset.Iic k, vecSortDesc y i) - (∑ j ∈ Finset.Iic k, vecSortDesc x j) =
      ∑ j, (c j - if j ≤ k then 1 else 0) * (vecSortDesc x j - vecSortDesc x k) := by
    have hsplit : ∑ j ∈ Finset.Iic k, vecSortDesc x j =
        ∑ j, (if j ≤ k then (1 : F) else 0) * vecSortDesc x j := by
      have hfilt : Finset.univ.filter (fun j : Fin n => j ≤ k) = Finset.Iic k := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
      simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, hfilt]
    rw [hy_part, hsplit]
    have hexp : ∑ j, (c j - if j ≤ k then 1 else 0) * (vecSortDesc x j - vecSortDesc x k) =
        (∑ j, (c j - if j ≤ k then 1 else 0) * vecSortDesc x j) -
          ∑ j, (c j - if j ≤ k then 1 else 0) * vecSortDesc x k := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => mul_sub _ _ _
    rw [hexp, hkx, sub_zero, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => (sub_mul _ _ _).symm
  have hle0 : ∑ j, (c j - if j ≤ k then 1 else 0) * (vecSortDesc x j - vecSortDesc x k) ≤ 0 :=
    Finset.sum_nonpos fun j _ => by
      by_cases hjk : j ≤ k
      · simp only [hjk, ↓reduceIte]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hc1 j))
          (sub_nonneg.mpr (Tuple.antitone_sortDesc x hjk))
      · simp only [hjk, ↓reduceIte, sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (hc0 j)
          (sub_nonpos.mpr (Tuple.antitone_sortDesc x (le_of_not_ge hjk)))
  linarith

private theorem vecMajorizes_antitone_to_tTransformChain {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} :
    ∀ (d : ℕ) (x y : Fin n → F),
      Antitone x → Antitone y → VecMajorizes x y →
      (Finset.univ.filter fun r : Fin n => x r ≠ y r).card ≤ d →
      IsTTransformChain x y := by
  intro d
  induction d with
  | zero =>
    intro x y _ _ _ hcard
    have heq : x = y := funext fun r => by_contra fun hne =>
      Finset.notMem_empty r ((Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)) ▸
        Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
    exact heq ▸ isTTransformChain_refl y
  | succ d ih =>
    intro x y hx hy hmaj hcard
    by_cases hxy : x = y
    · exact hxy ▸ isTTransformChain_refl y
    · obtain ⟨p, q, δ, hpq, hδpos, hbp, hbq, hx'_anti, hx'_maj, hlt⟩ :=
        antitone_majorization_pinch_step hx hy hmaj hxy
      have hdiff_pos : 0 < x p - x q := by
        have := hy hpq.le
        linarith
      let t : F := δ / (x p - x q)
      have ht0 : 0 ≤ t := (div_pos hδpos hdiff_pos).le
      have ht1 : t ≤ 1 := (div_le_one hdiff_pos).mpr (by have := hy hpq.le; linarith)
      have hx'_eq : tTransformMat p q t *ᵥ x =
          fun i => if i = p then x p - δ else if i = q then x q + δ else x i := funext fun i => by
        rw [tTransformMat_mulVec_apply]
        have hmul : t * (x p - x q) = δ := div_mul_cancel₀ δ hdiff_pos.ne'
        by_cases hip : i = p
        · subst hip
          simp only [Equiv.swap_apply_left, ↓reduceIte]
          linarith
        · by_cases hiq : i = q
          · subst hiq
            simp only [Equiv.swap_apply_right, hip, ↓reduceIte]
            linarith
          · simp only [Equiv.swap_apply_of_ne_of_ne hip hiq, hip, hiq, ↓reduceIte]
            ring
      exact isTTransformChain_trans (isTTransformChain_step x p q ht0 ht1)
        (hx'_eq ▸ ih _ y hx'_anti hy hx'_maj (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hcard)))

/-- **Hardy–Littlewood–Pólya Majorization Theorem (1929/1934, `T`-Transform Form):** over every
linearly ordered field `F`, `VecMajorizes x y` iff `y` is obtained from `x` by a finite chain of
elementary pinching `T`-transforms. -/
theorem vecMajorizes_iff_isTTransformChain {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} (x y : Fin n → F) :
    VecMajorizes x y ↔ IsTTransformChain x y := by
  constructor
  · intro hmaj
    have h1 : IsTTransformChain x (vecSortDesc x) := isTTransformChain_of_perm x (Tuple.sortDesc x)
    have h2 : IsTTransformChain (vecSortDesc x) (vecSortDesc y) :=
      vecMajorizes_antitone_to_tTransformChain _ _ _ (Tuple.antitone_sortDesc x)
        (Tuple.antitone_sortDesc y) (vecMajorizes_sortDesc hmaj) le_rfl
    have h3 : IsTTransformChain (vecSortDesc y) y := by
      have heq : y = fun i => vecSortDesc y ((Tuple.sortDesc y)⁻¹ i) := funext fun i => by
        simp only [vecSortDesc, Function.comp_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      conv_rhs => rw [heq]
      exact isTTransformChain_of_perm (vecSortDesc y) (Tuple.sortDesc y)⁻¹
    exact isTTransformChain_trans (isTTransformChain_trans h1 h2) h3
  · rintro ⟨m, is, js, ts, hts, hy⟩
    refine doublyStochastic_implies_vecMajorizes (Submonoid.list_prod_mem _ fun A hA => ?_) hy
    rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩
    exact tTransformMat_isDoublyStochastic (is r) (js r) (hts r).1 (hts r).2

/-- **Hardy–Littlewood–Pólya Majorization Theorem (1929/1934, Doubly Stochastic Form):** over every
linearly ordered field `F`, `VecMajorizes x y` iff `y = M *ᵥ x` for a doubly stochastic matrix
`M ∈ doublyStochastic F (Fin n)`. -/
theorem vecMajorizes_iff_exists_doublyStochastic {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} (x y : Fin n → F) :
    VecMajorizes x y ↔
      ∃ M : Matrix (Fin n) (Fin n) F, M ∈ doublyStochastic F (Fin n) ∧ y = M *ᵥ x := by
  constructor
  · intro hmaj
    rcases (vecMajorizes_iff_isTTransformChain x y).mp hmaj with ⟨m, is, js, ts, hts, hy⟩
    refine ⟨(List.ofFn fun r : Fin m => tTransformMat (is r) (js r) (ts r)).prod,
      Submonoid.list_prod_mem _ fun A hA => ?_, hy⟩
    rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩
    exact tTransformMat_isDoublyStochastic (is r) (js r) (hts r).1 (hts r).2
  · rintro ⟨_, hM, hy⟩
    exact doublyStochastic_implies_vecMajorizes hM hy

/-! ### 2. Karamata's convex majorization inequality and Schur convexity -/

/-- **J. Karamata's Two-Way Convex Majorization Inequality (1932):** over every linearly ordered
field `F`, `VecMajorizes x y` iff `∑ i, φ (y i) ≤ ∑ i, φ (x i)` for every `ConvexOn F Set.univ`
function `φ : F → F`. -/
theorem karamata_majorization_iff {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} (x y : Fin n → F) :
    VecMajorizes x y ↔
      ∀ φ : F → F, ConvexOn F Set.univ φ → ∑ i : Fin n, φ (y i) ≤ ∑ i : Fin n, φ (x i) := by
  constructor
  · intro hmaj φ hφ
    rcases (vecMajorizes_iff_exists_doublyStochastic x y).mp hmaj with ⟨M, hM, rfl⟩
    calc ∑ i : Fin n, φ ((M *ᵥ x) i)
        ≤ ∑ i : Fin n, ∑ j : Fin n, M i j * φ (x j) := Finset.sum_le_sum fun i _ =>
          hφ.map_sum_le (fun j _ => hM.1 i j) (sum_row_of_mem_doublyStochastic hM i)
            (fun j _ => Set.mem_univ (x j))
      _ = ∑ j : Fin n, (∑ i : Fin n, M i j) * φ (x j) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ j : Fin n, φ (x j) := Finset.sum_congr rfl fun j _ => by
          rw [sum_col_of_mem_doublyStochastic hM j, one_mul]
  · intro hall
    have hsum_le : ∑ i, y i ≤ ∑ i, x i := hall id (convexOn_id convex_univ)
    have hsum_ge : ∑ i, x i ≤ ∑ i, y i := by
      have h := hall (fun u => -u)
        ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ => by simp only [smul_eq_mul]; linarith⟩
      simp only [Finset.sum_neg_distrib] at h
      linarith
    refine ⟨fun k => ?_, le_antisymm hsum_le hsum_ge⟩
    let c : F := vecSortDesc x k
    let φk : F → F := fun u => max (u - c) 0
    have hconv_k : ConvexOn F Set.univ φk :=
      ⟨convex_univ, fun u _ v _ a b ha hb hab => by
        simp only [φk, smul_eq_mul, max_le_iff]
        refine ⟨?_, add_nonneg (mul_nonneg ha (le_max_right _ _))
          (mul_nonneg hb (le_max_right _ _))⟩
        have h1 := mul_le_mul_of_nonneg_left (le_max_left (u - c) 0) ha
        have h2 := mul_le_mul_of_nonneg_left (le_max_left (v - c) 0) hb
        have hc : c = (a + b) * c := by rw [hab, one_mul]
        linarith⟩
    have hineq : ∑ i, φk (vecSortDesc y i) ≤ ∑ i, φk (vecSortDesc x i) := by
      have h1 := Equiv.sum_comp (Tuple.sortDesc y) (fun i => φk (y i))
      have h2 := Equiv.sum_comp (Tuple.sortDesc x) (fun i => φk (x i))
      simpa only [vecSortDesc, Function.comp_apply, h1, h2] using hall φk hconv_k
    have hx_eval : ∑ i, φk (vecSortDesc x i) = ∑ i ∈ Finset.Iic k, (vecSortDesc x i - c) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i ≤ k)]
      have hfilt : Finset.univ.filter (fun i : Fin n => i ≤ k) = Finset.Iic k := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
      rw [hfilt, Finset.sum_eq_zero fun i hi => max_eq_right
        (sub_nonpos.mpr (Tuple.antitone_sortDesc x (le_of_not_ge (Finset.mem_filter.mp hi).2))),
        add_zero]
      exact Finset.sum_congr rfl fun i hi =>
        max_eq_left (sub_nonneg.mpr (Tuple.antitone_sortDesc x (Finset.mem_Iic.mp hi)))
    have hy_lb : ∑ i ∈ Finset.Iic k, (vecSortDesc y i - c) ≤ ∑ i, φk (vecSortDesc y i) :=
      (Finset.sum_le_sum fun i _ => le_max_left _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => le_max_right _ _)
    have hle := hy_lb.trans (hineq.trans_eq hx_eval)
    simp only [Finset.sum_sub_distrib] at hle
    linarith

/-- Separable sums of convex functions are Schur-convex over every linearly ordered field `F`. -/
theorem isSchurConvexFn_sum_of_convexOn {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {φ : F → F} (hφ : ConvexOn F Set.univ φ) :
    IsSchurConvexFn (fun z : Fin n → F => ∑ i : Fin n, φ (z i)) :=
  fun x y hmaj => (karamata_majorization_iff x y).mp hmaj φ hφ

/-- Algebraic Schur criterion: `Φ : (Fin n → F) → F` is Schur-convex iff it is permutation-symmetric
and nonincreasing under every elementary `2`-coordinate pinching `T`-transform with `0 ≤ t < 1`. -/
theorem isSchurConvexFn_iff_symm_pinch {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} (Φ : (Fin n → F) → F) :
    IsSchurConvexFn Φ ↔
      (∀ (x : Fin n → F) (σ : Equiv.Perm (Fin n)), Φ (fun i => x (σ i)) = Φ x) ∧
      ∀ (x : Fin n → F) (i j : Fin n) (t : F),
        0 ≤ t → t < 1 → Φ (tTransformMat i j t *ᵥ x) ≤ Φ x := by
  constructor
  · intro hS
    refine ⟨fun x σ => ?_, fun x i j t ht0 ht1 =>
      hS _ _ ((vecMajorizes_iff_isTTransformChain _ _).mpr
        (isTTransformChain_step x i j ht0 ht1.le))⟩
    have h1 := (vecMajorizes_iff_isTTransformChain x (fun i => x (σ i))).mpr
      (isTTransformChain_of_perm x σ)
    have h2 : VecMajorizes (fun i => x (σ i)) x := by
      have heq : x = fun i => (fun j => x (σ j)) (σ⁻¹ i) := funext fun i => by
        simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      conv_rhs => rw [heq]
      exact (vecMajorizes_iff_isTTransformChain _ _).mpr (isTTransformChain_of_perm _ σ⁻¹)
    exact le_antisymm (hS _ _ h1) (hS _ _ h2)
  · rintro ⟨hsymm, hpinch⟩ x y hmaj
    rcases (vecMajorizes_iff_isTTransformChain x y).mp hmaj with ⟨m, is, js, ts, hts, rfl⟩
    clear hmaj
    induction m with
    | zero =>
      simp only [List.ofFn_zero, List.prod_nil, Matrix.one_mulVec, le_rfl]
    | succ m ih =>
      rw [List.ofFn_succ, List.prod_cons, ← Matrix.mulVec_mulVec]
      have hstep : ∀ z : Fin n → F, Φ (tTransformMat (is 0) (js 0) (ts 0) *ᵥ z) ≤ Φ z := fun z => by
        rcases eq_or_lt_of_le (hts 0).2 with ht1 | ht1
        · have heq : tTransformMat (is 0) (js 0) (ts 0) *ᵥ z =
              fun r => z (Equiv.swap (is 0) (js 0) r) := funext fun r => by
            rw [tTransformMat_mulVec_apply, ht1, sub_self, zero_mul, zero_add, one_mul]
          rw [heq, hsymm z (Equiv.swap (is 0) (js 0))]
        · exact hpinch z (is 0) (js 0) (ts 0) (hts 0).1 ht1
      exact (hstep _).trans (ih (fun r => is r.succ) (fun r => js r.succ) (fun r => ts r.succ)
        (fun r => hts r.succ))

/-! ### 3. Muirhead's symmetric mean theorem and ordered-ring AM–GM -/

private theorem muirhead_pinch_le {F : Type u} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} {a : Fin n → ℕ} {p q : Fin n} (hpq : p ≠ q) {δ : ℕ}
    (hδ : a q + δ ≤ a p - δ) (hδp : δ ≤ a p) {x : Fin n → F} (hx : ∀ i : Fin n, 0 ≤ x i) :
    let a' : Fin n → ℕ := fun i => if i = p then a p - δ else if i = q then a q + δ else a i
    muirheadSymSum a' x ≤ muirheadSymSum a x := by
  intro a'
  have hswap : ∀ σ : Equiv.Perm (Fin n),
      (∏ i, x (σ i) ^ a' i) + (∏ i, x ((σ * Equiv.swap p q) i) ^ a' i) ≤
      (∏ i, x (σ i) ^ a i) + (∏ i, x ((σ * Equiv.swap p q) i) ^ a i) := by
    intro σ
    set u := x (σ p)
    set v := x (σ q)
    set R := ∏ i ∈ (Finset.univ.erase p).erase q, x (σ i) ^ a i
    have hsplit : ∀ (e : Fin n → ℕ) (τ : Equiv.Perm (Fin n)),
        (∀ i, i ≠ p → i ≠ q → e i = a i ∧ τ i = σ i) →
        (∏ i, x (τ i) ^ e i) = x (τ p) ^ e p * x (τ q) ^ e q * R := fun e τ h => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
        ← Finset.mul_prod_erase (Finset.univ.erase p) _
          (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩), ← mul_assoc]
      congr 1
      exact Finset.prod_congr rfl fun i hi => by
        have h' := h i (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi))
          (Finset.ne_of_mem_erase hi)
        rw [h'.1, h'.2]
    rw [hsplit a σ fun _ _ _ => ⟨rfl, rfl⟩,
      hsplit a _ fun i hp hq => ⟨rfl, by
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hp hq]⟩,
      hsplit a' σ fun i hp hq => ⟨by simp only [a', hp, hq, ↓reduceIte], rfl⟩,
      hsplit a' _ fun i hp hq => ⟨by simp only [a', hp, hq, ↓reduceIte], by
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hp hq]⟩]
    simp only [a', ↓reduceIte, hpq.symm, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => pow_nonneg (hx _) _)
    have hdiff : (u ^ a p * v ^ a q + v ^ a p * u ^ a q) -
        (u ^ (a p - δ) * v ^ (a q + δ) + v ^ (a p - δ) * u ^ (a q + δ)) =
        u ^ a q * v ^ a q * (u ^ (a p - δ - a q) - v ^ (a p - δ - a q)) * (u ^ δ - v ^ δ) := by
      have h1 : ∀ z : F, z ^ a p = z ^ a q * z ^ (a p - δ - a q) * z ^ δ := fun z => by
        rw [← pow_add, ← pow_add, show a q + (a p - δ - a q) + δ = a p by omega]
      have h2 : ∀ z : F, z ^ (a p - δ) = z ^ a q * z ^ (a p - δ - a q) := fun z => by
        rw [← pow_add, show a q + (a p - δ - a q) = a p - δ by omega]
      simp_rw [h1, h2, pow_add]
      ring
    have hfac : 0 ≤ (u ^ (a p - δ - a q) - v ^ (a p - δ - a q)) * (u ^ δ - v ^ δ) :=
      (le_total v u).elim
        (fun h => mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hx _) h _))
          (sub_nonneg.mpr (pow_le_pow_left₀ (hx _) h _)))
        (fun h => mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ (hx _) h _))
          (sub_nonpos.mpr (pow_le_pow_left₀ (hx _) h _)))
    have hnn := mul_nonneg
      (mul_nonneg (pow_nonneg (hx (σ p)) (a q)) (pow_nonneg (hx (σ q)) (a q))) hfac
    rw [← mul_assoc] at hnn
    linarith
  have hreindex : ∀ e : Fin n → ℕ, muirheadSymSum e x =
      ∑ σ : Equiv.Perm (Fin n), ∏ i, x ((σ * Equiv.swap p q) i) ^ e i := fun e =>
    (Equiv.sum_comp (Equiv.mulRight (Equiv.swap p q)) (fun τ => ∏ i, x (τ i) ^ e i)).symm
  have hdouble : ∀ e : Fin n → ℕ, muirheadSymSum e x + muirheadSymSum e x =
      ∑ σ : Equiv.Perm (Fin n),
        ((∏ i, x (σ i) ^ e i) + ∏ i, x ((σ * Equiv.swap p q) i) ^ e i) := fun e => by
    rw [Finset.sum_add_distrib, ← hreindex e]
    rfl
  have hsum2 : muirheadSymSum a' x + muirheadSymSum a' x ≤
      muirheadSymSum a x + muirheadSymSum a x := by
    rw [hdouble a', hdouble a]
    exact Finset.sum_le_sum fun σ _ => hswap σ
  by_contra hgt
  exact not_lt_of_ge hsum2 (add_lt_add (lt_of_not_ge hgt) (lt_of_not_ge hgt))

private theorem vecMajorizes_nat_antitone_muirhead_le {F : Type u} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} :
    ∀ (d : ℕ) (a b : Fin n → ℕ),
      Antitone a → Antitone b → VecMajorizes a b →
      (Finset.univ.filter fun r : Fin n => a r ≠ b r).card ≤ d →
      ∀ x : Fin n → F, (∀ i : Fin n, 0 ≤ x i) → muirheadSymSum b x ≤ muirheadSymSum a x := by
  intro d
  induction d with
  | zero =>
    intro a b _ _ _ hcard x _
    have heq : a = b := funext fun r => by_contra fun hne =>
      Finset.notMem_empty r ((Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)) ▸
        Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
    rw [heq]
  | succ d ih =>
    intro a b ha hb hmaj hcard x hx
    by_cases hab : a = b
    · rw [hab]
    · have haZ : Antitone (fun i => (a i : ℤ)) := fun _ _ h => Int.ofNat_le.mpr (ha h)
      have hbZ : Antitone (fun i => (b i : ℤ)) := fun _ _ h => Int.ofNat_le.mpr (hb h)
      have hmajZ : VecMajorizes (fun i => (a i : ℤ)) (fun i => (b i : ℤ)) := by
        rw [VecMajorizes, vecSortDesc_eq_self_of_antitone haZ, vecSortDesc_eq_self_of_antitone hbZ]
        rw [VecMajorizes, vecSortDesc_eq_self_of_antitone ha, vecSortDesc_eq_self_of_antitone hb]
          at hmaj
        exact ⟨fun k => by simpa only [← Nat.cast_sum] using (Nat.cast_le (α := ℤ)).mpr (hmaj.1 k),
          by simpa only [← Nat.cast_sum] using congrArg (Nat.cast (R := ℤ)) hmaj.2⟩
      obtain ⟨p, q, δ, hpq, hδpos, hbp, hbq, ha'Z_anti, ha'Z_maj, hltZ⟩ :=
        antitone_majorization_pinch_step haZ hbZ hmajZ
          (fun h => hab (funext fun i => Int.ofNat.inj (congrFun h i)))
      have hδN : (δ.toNat : ℤ) = δ := Int.toNat_of_nonneg hδpos.le
      have hδ_le_ap : δ.toNat ≤ a p := by omega
      let a' : Fin n → ℕ :=
        fun i => if i = p then a p - δ.toNat else if i = q then a q + δ.toNat else a i
      have ha'_cast : ∀ i, (a' i : ℤ) =
          if i = p then (a p : ℤ) - δ else if i = q then (a q : ℤ) + δ else (a i : ℤ) := fun i => by
        by_cases hip : i = p
        · simp only [a', hip, ↓reduceIte, Nat.cast_sub hδ_le_ap, hδN]
        · by_cases hiq : i = q
          · simp only [a', hiq, hpq.ne.symm, ↓reduceIte, Nat.cast_add, hδN]
          · simp only [a', hip, hiq, ↓reduceIte]
      have ha'_anti : Antitone a' := fun _ _ h =>
        Int.ofNat_le.mp (by simpa only [ha'_cast] using ha'Z_anti h)
      have ha'_maj : VecMajorizes a' b := by
        rw [VecMajorizes, vecSortDesc_eq_self_of_antitone ha'_anti,
          vecSortDesc_eq_self_of_antitone hb]
        rw [VecMajorizes, vecSortDesc_eq_self_of_antitone ha'Z_anti,
          vecSortDesc_eq_self_of_antitone hbZ] at ha'Z_maj
        exact ⟨fun k => (Nat.cast_le (α := ℤ)).mp (by
            simpa only [← ha'_cast, ← Nat.cast_sum] using ha'Z_maj.1 k),
          Nat.cast_injective (R := ℤ) (by
            simpa only [← ha'_cast, ← Nat.cast_sum] using ha'Z_maj.2)⟩
      have hcard' : (Finset.univ.filter fun r => a' r ≠ b r).card ≤ d := by
        have h1 : (Finset.univ.filter fun r => a' r ≠ b r) =
            (Finset.univ.filter fun r =>
              (if r = p then (a p : ℤ) - δ else if r = q then (a q : ℤ) + δ else (a r : ℤ)) ≠
                (b r : ℤ)) :=
          Finset.filter_congr fun r _ => by simp only [ne_eq, ← Int.ofNat_inj, ha'_cast]
        have h2 : (Finset.univ.filter fun r => a r ≠ b r) =
            (Finset.univ.filter fun r => (a r : ℤ) ≠ (b r : ℤ)) :=
          Finset.filter_congr fun r _ => by simp only [ne_eq, Int.ofNat_inj]
        exact Nat.le_of_lt_succ (lt_of_lt_of_le (h1 ▸ hltZ) (h2 ▸ hcard))
      exact (ih a' b ha'_anti hb ha'_maj hcard' x hx).trans
        (muirhead_pinch_le hpq.ne (by have := hb hpq.le; omega) hδ_le_ap hx)

private theorem muirheadSymSum_sortDesc {F : Type u} [CommSemiring F] {n : ℕ}
    (c : Fin n → ℕ) (x : Fin n → F) :
    muirheadSymSum (vecSortDesc c) x = muirheadSymSum c x := by
  let σ := Tuple.sortDesc c
  simp only [muirheadSymSum, vecSortDesc, Function.comp_apply]
  refine (Equiv.sum_comp (Equiv.mulRight σ) (fun τ => ∏ i, x (τ i) ^ c (σ i))).symm.trans ?_
  refine Finset.sum_congr rfl fun τ _ => ?_
  refine (Equiv.prod_comp σ⁻¹ (fun i => x ((τ * σ) i) ^ c (σ i))).symm.trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- Nonnegative Muirhead inequality: over every linearly ordered commutative ring `F`, if `a`
majorizes `b` on `Fin n → ℕ`, then `muirheadSymSum b x ≤ muirheadSymSum a x` for every
nonnegative `x : Fin n → F`. -/
theorem muirhead_symmetric_ineq_of_nonneg {F : Type u} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {a b : Fin n → ℕ}
    (hmaj : VecMajorizes a b) {x : Fin n → F} (hx : ∀ i : Fin n, 0 ≤ x i) :
    muirheadSymSum b x ≤ muirheadSymSum a x := by
  rw [← muirheadSymSum_sortDesc a x, ← muirheadSymSum_sortDesc b x]
  exact vecMajorizes_nat_antitone_muirhead_le _ _ _ (Tuple.antitone_sortDesc a)
    (Tuple.antitone_sortDesc b) (vecMajorizes_sortDesc hmaj) le_rfl x hx

private theorem antitone_sum_perm_le {n : ℕ} {a : Fin n → ℕ} (ha : Antitone a)
    (k : Fin n) (σ : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, if σ i ≤ k then a i else 0) ≤ ∑ i ∈ Finset.Iic k, a i := by
  set A := Finset.univ.filter fun i : Fin n => σ i ≤ k
  set B := Finset.Iic k
  have hcard : A.card = B.card :=
    Finset.card_bij (fun i _ => σ i)
      (fun i hi => Finset.mem_Iic.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h => σ.injective h)
      (fun j hj => ⟨σ⁻¹ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        exact Finset.mem_Iic.mp hj⟩, by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]⟩)
  have hdiff : (A \ B).card = (B \ A).card := Nat.add_right_cancel (by
    rw [Finset.card_sdiff_add_card_inter, hcard, Finset.inter_comm,
      Finset.card_sdiff_add_card_inter])
  have hA : ∑ i : Fin n, (if σ i ≤ k then a i else 0) = (∑ i ∈ A \ B, a i) + ∑ i ∈ A ∩ B, a i := by
    rw [← Finset.sum_filter, ← Finset.sum_union (Finset.disjoint_sdiff_inter A B),
      Finset.sdiff_union_inter]
  have hB : ∑ i ∈ B, a i = (∑ i ∈ B \ A, a i) + ∑ i ∈ B ∩ A, a i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter B A), Finset.sdiff_union_inter]
  rw [hA, hB, Finset.inter_comm B A]
  have h1 : ∑ i ∈ A \ B, a i ≤ (A \ B).card * a k :=
    (Finset.sum_le_sum fun i hi => ha (le_of_not_ge (Finset.mem_Iic.not.mp
      (Finset.mem_sdiff.mp hi).2))).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
  have h2 : (B \ A).card * a k ≤ ∑ i ∈ B \ A, a i :=
    (by rw [Finset.sum_const, smul_eq_mul] : (B \ A).card * a k = ∑ _ ∈ B \ A, a k).trans_le
      (Finset.sum_le_sum fun i hi => ha (Finset.mem_Iic.mp (Finset.mem_sdiff.mp hi).1))
  rw [hdiff] at h1
  omega

/-- **R. F. Muirhead's Symmetric Mean Theorem (1903, Exact `iff`, All Linearly Ordered Fields):**
`muirheadSymSum b x ≤ muirheadSymSum a x` holds for all strictly positive `x : Fin n → F` iff
`VecMajorizes a b` on `Fin n → ℕ`. -/
theorem muirhead_symmetric_ineq_iff {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} (a b : Fin n → ℕ) :
    (∀ x : Fin n → F, (∀ i : Fin n, 0 < x i) → muirheadSymSum b x ≤ muirheadSymSum a x) ↔
      VecMajorizes a b := by
  refine ⟨fun hall => ?_, fun hmaj x hx =>
    muirhead_symmetric_ineq_of_nonneg hmaj fun i => (hx i).le⟩
  have hfact_pos : (0 : F) < (n.factorial : F) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hconst : ∀ (c : Fin n → ℕ) (t : F),
      muirheadSymSum c (fun _ => t) = (n.factorial : F) * t ^ (∑ i, c i) := fun c t => by
    simp only [muirheadSymSum, Finset.prod_pow_eq_pow_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hsum_eq : ∑ i, b i = ∑ i, a i := by
    have h2 : (2 : F) ^ (∑ i, b i) ≤ (2 : F) ^ (∑ i, a i) :=
      le_of_mul_le_mul_left (by simpa only [hconst] using hall (fun _ => 2) fun _ => by norm_num)
        hfact_pos
    have hinv : (2⁻¹ : F) ^ (∑ i, b i) ≤ (2⁻¹ : F) ^ (∑ i, a i) :=
      le_of_mul_le_mul_left
        (by simpa only [hconst] using hall (fun _ => 2⁻¹) fun _ => inv_pos.mpr (by norm_num))
        hfact_pos
    apply le_antisymm
    · exact not_lt.mp fun hgt =>
        not_le_of_gt (pow_lt_pow_right₀ (by norm_num : (1 : F) < 2) hgt) h2
    · exact not_lt.mp fun hgt => by
        have hlt := inv_strictAnti₀ (pow_pos (by norm_num : (0 : F) < 2) _)
          (pow_lt_pow_right₀ (by norm_num : (1 : F) < 2) hgt)
        rw [← inv_pow, ← inv_pow] at hlt
        exact not_le_of_gt hlt hinv
  refine ⟨fun k => ?_, hsum_eq⟩
  let t : F := (n.factorial + 1 : F)
  have ht1 : (1 : F) < t := by linarith
  let x : Fin n → F := fun i => if i ≤ k then t else 1
  have hxpos : ∀ i, 0 < x i := fun i => by
    dsimp only [x]
    split_ifs
    · exact lt_trans zero_lt_one ht1
    · exact zero_lt_one
  have hineq : muirheadSymSum (vecSortDesc b) x ≤ muirheadSymSum (vecSortDesc a) x := by
    rw [muirheadSymSum_sortDesc, muirheadSymSum_sortDesc]
    exact hall x hxpos
  have hterm : ∀ (c : Fin n → ℕ) (σ : Equiv.Perm (Fin n)),
      ∏ i, x (σ i) ^ c i = t ^ (∑ i, if σ i ≤ k then c i else 0) := fun c σ => by
    have hfac : ∀ i, x (σ i) ^ c i = t ^ (if σ i ≤ k then c i else 0) := fun i => by
      dsimp only [x]
      split_ifs <;> simp only [one_pow, pow_zero]
    simp_rw [hfac, Finset.prod_pow_eq_pow_sum]
  have hlb : t ^ (∑ i ∈ Finset.Iic k, vecSortDesc b i) ≤ muirheadSymSum (vecSortDesc b) x := by
    have h1 := Finset.single_le_sum
      (f := fun σ : Equiv.Perm (Fin n) => ∏ i, x (σ i) ^ vecSortDesc b i)
      (fun σ _ => Finset.prod_nonneg fun i _ => pow_nonneg (hxpos _).le _) (Finset.mem_univ 1)
    rw [hterm (vecSortDesc b) 1] at h1
    have hsum : (∑ i, if (1 : Equiv.Perm (Fin n)) i ≤ k then vecSortDesc b i else 0) =
        ∑ i ∈ Finset.Iic k, vecSortDesc b i := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      rw [Finset.mem_filter, Finset.mem_Iic]
      exact ⟨And.right, fun h => ⟨Finset.mem_univ i, h⟩⟩
    rw [hsum] at h1
    exact h1
  have hub : muirheadSymSum (vecSortDesc a) x ≤
      (n.factorial : F) * t ^ (∑ i ∈ Finset.Iic k, vecSortDesc a i) := by
    calc muirheadSymSum (vecSortDesc a) x
        ≤ ∑ _σ : Equiv.Perm (Fin n), t ^ (∑ i ∈ Finset.Iic k, vecSortDesc a i) :=
          Finset.sum_le_sum fun σ _ => by
            rw [hterm]
            exact pow_le_pow_right₀ ht1.le (antitone_sum_perm_le (Tuple.antitone_sortDesc a) k σ)
      _ = (n.factorial : F) * t ^ (∑ i ∈ Finset.Iic k, vecSortDesc a i) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  by_contra hgt
  have hpow : t * t ^ (∑ i ∈ Finset.Iic k, vecSortDesc a i) ≤
      t ^ (∑ i ∈ Finset.Iic k, vecSortDesc b i) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ ht1.le (Nat.lt_of_not_ge hgt)
  have hstrict := mul_lt_mul_of_pos_right (by linarith : (n.factorial : F) < t)
    (pow_pos (lt_trans zero_lt_one ht1) (∑ i ∈ Finset.Iic k, vecSortDesc a i))
  linarith [hlb.trans (hineq.trans hub)]

private theorem prod_le_pow_of_sum_eq_mul {F : Type u} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} :
    ∀ (d : ℕ) (y : Fin n → F) (c : F),
      (∀ i, 0 ≤ y i) → ∑ i, y i = (n : F) * c →
      (Finset.univ.filter fun i : Fin n => y i ≠ c).card ≤ d →
      ∏ i, y i ≤ c ^ n ∧ ((∃ i, y i ≠ c) → ∏ i, y i < c ^ n) := by
  intro d
  induction d with
  | zero =>
    intro y c _ _ hcard
    have hall : ∀ i, y i = c := fun i => by_contra fun hne =>
      Finset.notMem_empty i ((Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)) ▸
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    simp only [hall, Finset.prod_const, Finset.card_fin, le_rfl, true_and]
    rintro ⟨i, hi⟩
    exact False.elim (hi rfl)
  | succ d ih =>
    intro y c hy hsum hcard
    by_cases hall : ∀ i, y i = c
    · simp only [hall, Finset.prod_const, Finset.card_fin, le_rfl, true_and]
      rintro ⟨i, hi⟩
      exact False.elim (hi rfl)
    · have hsum0 : ∑ i, (y i - c) = 0 := by
        rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, sub_self]
      have hlt : ∃ p, y p < c := by
        by_contra hnone
        push Not at hnone
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.mpr (hnone i)).mp hsum0
        exact hall fun i => sub_eq_zero.mp (h0 i (Finset.mem_univ i))
      have hgt : ∃ q, c < y q := by
        by_contra hnone
        push Not at hnone
        have h0 : ∑ i, (c - y i) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum,
            sub_self]
        have h0' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.mpr (hnone i)).mp h0
        exact hall fun i => (sub_eq_zero.mp (h0' i (Finset.mem_univ i))).symm
      rcases hlt with ⟨p, hp⟩
      rcases hgt with ⟨q, hq⟩
      have hpq : p ≠ q := fun h => lt_asymm hp (h ▸ hq)
      have hcpos : 0 < c := lt_of_le_of_lt (hy p) hp
      let y' : Fin n → F := fun i => if i = p then c else if i = q then y p + y q - c else y i
      have hy' : ∀ i, 0 ≤ y' i := fun i => by
        dsimp only [y']
        split_ifs
        · exact hcpos.le
        · linarith [hy p]
        · exact hy i
      have hsum' : ∑ i, y' i = (n : F) * c := by
        rw [← hsum, ← Finset.add_sum_erase Finset.univ y' (Finset.mem_univ p),
          ← Finset.add_sum_erase (Finset.univ.erase p) y'
            (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
          ← Finset.add_sum_erase Finset.univ y (Finset.mem_univ p),
          ← Finset.add_sum_erase (Finset.univ.erase p) y
            (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
        have hrest : ∑ i ∈ (Finset.univ.erase p).erase q, y' i =
            ∑ i ∈ (Finset.univ.erase p).erase q, y i :=
          Finset.sum_congr rfl fun i hi => by
            simp only [y', Finset.ne_of_mem_erase hi,
              Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi), ↓reduceIte]
        simp only [y', ↓reduceIte, hpq.symm, hrest]
        ring
      have hcard' : (Finset.univ.filter fun i => y' i ≠ c).card ≤ d := by
        have hsub : (Finset.univ.filter fun i => y' i ≠ c) ⊂
            (Finset.univ.filter fun i => y i ≠ c) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi => by
            have hne := (Finset.mem_filter.mp hi).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
            by_cases hip : i = p
            · exact hip ▸ hp.ne
            · by_cases hiq : i = q
              · exact hiq ▸ hq.ne'
              · simpa only [y', hip, hiq, ↓reduceIte] using hne,
            fun heq => by
              have hp_mem : p ∈ Finset.univ.filter fun i => y' i ≠ c :=
                heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp.ne⟩
              exact (Finset.mem_filter.mp hp_mem).2 (by simp only [y', ↓reduceIte])⟩
        exact Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card hsub) hcard)
      have hle' := (ih y' c hy' hsum' hcard').1
      have hpair : y p * y q < y' p * y' q := by
        simp only [y', ↓reduceIte, hpq.symm]
        nlinarith
      set R := ∏ i ∈ (Finset.univ.erase p).erase q, y i
      have hprod_y : ∏ i, y i = y p * y q * R := by
        rw [← Finset.mul_prod_erase Finset.univ y (Finset.mem_univ p),
          ← Finset.mul_prod_erase (Finset.univ.erase p) y
            (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩), ← mul_assoc]
      have hprod_y' : ∏ i, y' i = y' p * y' q * R := by
        rw [← Finset.mul_prod_erase Finset.univ y' (Finset.mem_univ p),
          ← Finset.mul_prod_erase (Finset.univ.erase p) y'
            (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩), ← mul_assoc]
        congr 1
        exact Finset.prod_congr rfl fun i hi => by
          have hiq := Finset.ne_of_mem_erase hi
          have hip := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
          simp only [y', hip, hiq, ↓reduceIte]
      have hR : 0 ≤ R := Finset.prod_nonneg fun i _ => hy i
      have hstrict : ∏ i, y i < c ^ n := by
        rcases eq_or_lt_of_le hR with hR0 | hRpos
        · rw [hprod_y, ← hR0, mul_zero]
          exact pow_pos hcpos n
        · exact (hprod_y ▸ hprod_y' ▸ mul_lt_mul_of_pos_right hpair hRpos).trans_le hle'
      exact ⟨hstrict.le, fun _ => hstrict⟩

/-- **Ordered-Ring `n`-Variable AM–GM Inequality:** over every linearly ordered commutative ring
`F` and for every `n : ℕ` and nonnegative `x : Fin n → F`,
`(∏ i, x i) * (n : F) ^ n ≤ (∑ i, x i) ^ n`. -/
theorem ordered_ring_am_gm {F : Type u} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} {x : Fin n → F} (hx : ∀ i : Fin n, 0 ≤ x i) :
    (∏ i : Fin n, x i) * (n : F) ^ n ≤ (∑ i : Fin n, x i) ^ n := by
  have h := (prod_le_pow_of_sum_eq_mul _ (fun i => (n : F) * x i) (∑ i, x i)
    (fun i => mul_nonneg (Nat.cast_nonneg n) (hx i))
    (by rw [← Finset.mul_sum]) le_rfl).1
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_comm] using h

/-- **Exact Equality Characterization of AM–GM (All Linearly Ordered Commutative Rings):** for
nonnegative `x : Fin n → F`, `(∏ i, x i) * (n : F) ^ n = (∑ i, x i) ^ n` iff all coordinates of
`x` are equal (`∀ i j, x i = x j`). -/
theorem ordered_ring_am_gm_eq_iff {F : Type u} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} {x : Fin n → F} (hx : ∀ i : Fin n, 0 ≤ x i) :
    (∏ i : Fin n, x i) * (n : F) ^ n = (∑ i : Fin n, x i) ^ n ↔ ∀ i j : Fin n, x i = x j := by
  constructor
  · intro heq i j
    have hn : 0 < (n : F) := Nat.cast_pos.mpr (Fin.pos i)
    have h := (prod_le_pow_of_sum_eq_mul _ (fun k => (n : F) * x k) (∑ k, x k)
      (fun k => mul_nonneg (Nat.cast_nonneg n) (hx k))
      (by rw [← Finset.mul_sum]) le_rfl).2
    have hall : ∀ k, (n : F) * x k = ∑ r, x r := by
      by_contra hne
      push Not at hne
      have hlt := h hne
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_comm] at hlt
      exact hlt.ne heq
    have hmul : (n : F) * x i = (n : F) * x j := (hall i).trans (hall j).symm
    exact mul_left_cancel₀ hn.ne' hmul
  · intro hall
    rcases n with _ | m
    · simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, pow_zero, mul_one]
    · have hconst : ∀ i : Fin (m + 1), x i = x 0 := fun i => hall i 0
      simp only [hconst, Finset.prod_const, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_pow, mul_comm]

end Cslib.LinearAlgebra.Majorization
