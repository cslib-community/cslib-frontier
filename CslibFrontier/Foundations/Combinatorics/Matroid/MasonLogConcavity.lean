/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Foundations.Combinatorics.Matroid.MatroidAtlas
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Sym.Sym2

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spanning Forest Log-Concavity and Mason's Inequality

Completes an elementary rational proof of Mason's ultra-log-concavity inequality for all finite
matroids and derives spanning-forest log-concavity for all finite simple graphs via the graphic
cycle matroid.

## Main definitions

* `cycleFinMatroid`: the graphic (cycle) matroid of a finite simple graph `G`.
* `spanningForestCount`: number `τ_k(G)` of spanning forests of `G` with `k` edges.

## Main results

* `thm_mason_ultra_log_concave`: for every finite matroid `M` and `1 ≤ k`,
  `(k + 1) * I_{k+1}(M) * I_{k-1}(M) ≤ k * I_k(M)^2`.
* `thm_matroid_indepCount_log_concave`: for every finite matroid `M` and `1 ≤ k`,
  `I_{k+1}(M) * I_{k-1}(M) ≤ I_k(M)^2`.
* `thm_spanning_forest_log_concavity`: for every finite simple graph `G` and `1 ≤ k`,
  `τ_{k+1}(G) * τ_{k-1}(G) ≤ τ_k(G)^2`.
-/

public section

namespace Cslib.Combinatorics.Matroid

/-! ### 1. Inductive Proof of Mason's Ultra-Log-Concavity for All Finite Matroids -/

/-- Master induction: `MHypH M k` holds for every finite matroid `M` and `1 ≤ k`. -/
private theorem mHypH_all : ∀ (k : ℕ), 1 ≤ k →
    ∀ {E : Type*} [Fintype E] [DecidableEq E] (M : FinMatroid E), MHypH M k := by
  classical
  intro k
  induction k with
  | zero => intro hk; omega
  | succ m ih =>
    intro hk E _ _ M
    by_cases hm : m = 0
    · subst hm; exact mHypH_one M
    have hk2 : 2 ≤ m + 1 := by omega
    have hm1 : 1 ≤ m := by omega
    by_cases hI0 : M.indepCount (m + 2) = 0
    · intro v; rw [mBform_mh_mh, hI0, Nat.cast_zero, mul_zero, mul_zero]; exact sq_nonneg _
    have hIpos : 0 < M.indepCount (m + 2) := Nat.pos_of_ne_zero hI0
    obtain ⟨S₀, hS₀_mem⟩ := Finset.card_pos.mp hIpos
    have ⟨hS₀_ind, hS₀_card⟩ := (Finset.mem_filter.mp hS₀_mem).2
    have hhh_pos : 0 < mBform (matroidMat M (m + 1)) (mhVec E) (mhVec E) := by
      rw [mBform_mh_mh]; positivity
    refine mHyp_of_orth_nonpos (matroidMat_symm M (m + 1)) (mhVec E) hhh_pos fun v hvh => ?_
    let d : E → ℚ := fun u => ∑ f : E, matroidMat M (m + 1) (Sum.inl u) (Sum.inl f)
    let R : (E ⊕ Unit → ℚ) → E → ℚ := fun w u =>
      ∑ j : E ⊕ Unit, matroidMat M (m + 1) (Sum.inl u) j * w j
    have hd_eq : ∀ u : E, d u = ((m + 1 : ℕ) : ℚ) *
        ((Finset.univ.filter fun S : Finset E => S ∈ M.Indep ∧ S.card = m + 2 ∧ u ∈ S).card : ℚ) :=
      fun u => (sum_matroidMat_inl_inl M (m + 1) u).trans
        (congrArg (fun c : ℕ => ((m + 1 : ℕ) : ℚ) * (c : ℚ))
          (congrArg Finset.card (Finset.filter_congr_decidable _ _ _)))
    have hd_nn : ∀ u : E, 0 ≤ d u := fun u => by rw [hd_eq]; positivity
    have hd_pos_iff : ∀ u : E, 0 < d u ↔
        ∃ S : Finset E, S ∈ M.Indep ∧ S.card = m + 2 ∧ u ∈ S := by
      intro u
      rw [hd_eq]
      have hm_pos : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := by positivity
      rw [mul_pos_iff_of_pos_left hm_pos, Nat.cast_pos, Finset.card_pos]
      constructor
      · rintro ⟨S, hS⟩; exact ⟨S, (Finset.mem_filter.mp hS).2⟩
      · rintro ⟨S, hS⟩; exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩
    have hinact_zero : ∀ u : E, d u = 0 → ∀ j : E ⊕ Unit,
        matroidMat M (m + 1) (Sum.inl u) j = 0 := by
      intro u hdu j
      rcases j with f | ⟨⟩
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun f' _ =>
          matroidMat_nonneg M (m + 1) (Sum.inl u) (Sum.inl f')).mp hdu f (Finset.mem_univ f)
      · simp only [matroidMat_inl_inr]; norm_cast
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro S _ ⟨hSI, hScard, huS⟩
        obtain ⟨T, hST, _, hTI, hTcard⟩ := M.indep_extend 1 hSI hS₀_ind (by omega)
        have hpos : 0 < d u := (hd_pos_iff u).mpr ⟨T, hTI, by omega, hST huS⟩
        linarith
    let U := { u : E // 0 < d u }
    have hU_nonempty : Nonempty U := by
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < S₀.card)
      exact ⟨⟨e₀, (hd_pos_iff e₀).mpr ⟨S₀, hS₀_ind, hS₀_card, he₀⟩⟩⟩
    have hquad_bound : ∀ w : E ⊕ Unit → ℚ,
        mBform (matroidMat M (m + 1)) w w ≤ ∑ u : U, (R w u.val) ^ 2 / d u.val := by
      intro w
      have hpb := matroid_pullback_quad M hk2 w
      have hm_pos : (0 : ℚ) < (m : ℚ) := by positivity
      have hterm_le : ∀ u : { u : E // {u} ∈ M.Indep },
          mBform (matroidMat (M.contract u.val u.property) m) (restrictVec u.val w)
            (restrictVec u.val w) ≤
          if 0 < d u.val then (m : ℚ) * ((R w u.val) ^ 2 / d u.val) else 0 := by
        intro u
        have hdu_eq : mBform (matroidMat (M.contract u.val u.property) m)
            (mhVec { e : E // e ≠ u.val }) (mhVec { e : E // e ≠ u.val }) = (m : ℚ) * d u.val := by
          have hrow := matroid_pullback_row M hk2 u.val u.property (mhVec E)
          have hres : restrictVec u.val (mhVec E) = mhVec { e : E // e ≠ u.val } := by
            funext idx; rcases idx with a | ⟨⟩ <;> rfl
          rw [hres] at hrow
          have halign : mBform (matroidMat (M.contract u.val u.property) m)
              (mhVec { e : E // e ≠ u.val }) (mhVec { e : E // e ≠ u.val }) =
              ((m + 1 - 1 : ℕ) : ℚ) *
                ∑ j : E ⊕ Unit, matroidMat M (m + 1) (Sum.inl u.val) j * mhVec E j := by
            simpa [Nat.add_sub_cancel] using hrow
          rw [halign]
          simp only [Nat.add_sub_cancel, Fintype.sum_sum_type, mhVec_inl, mhVec_inr, mul_one,
            mul_zero,
            Finset.sum_const_zero, add_zero, d]
        by_cases hpos : 0 < d u.val
        · simp only [hpos, ↓reduceIte]
          have hih := ih hm1 (M.contract u.val u.property) (restrictVec u.val w)
          have hrow := matroid_pullback_row M hk2 u.val u.property w
          simp only [Nat.add_sub_cancel] at hrow
          rw [hdu_eq, hrow] at hih
          have hden : 0 < (m : ℚ) * d u.val := mul_pos hm_pos hpos
          have hdiv := (le_div_iff₀ hden).mpr hih
          have hsimp : ((m : ℚ) * R w u.val) ^ 2 / ((m : ℚ) * d u.val) =
              (m : ℚ) * ((R w u.val) ^ 2 / d u.val) := by
            have hne_m : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
            have hne_d : d u.val ≠ 0 := ne_of_gt hpos
            field_simp [hne_m, hne_d]
          exact hdiv.trans_eq hsimp
        · simp only [hpos, ↓reduceIte]
          have hno : ∀ r ≤ m + 2, ∀ S : Finset E, S ∈ M.Indep → S.card = r → u.val ∉ S := by
            intro r hr S hSI hScard huS
            obtain ⟨T, hST, _, hTI, hTcard⟩ := M.indep_extend (m + 2 - r) hSI hS₀_ind (by omega)
            exact hpos ((hd_pos_iff u.val).mpr ⟨T, hTI, by omega, hST huS⟩)
          have hu_not_map : ∀ T : Finset { e : E // e ≠ u.val },
              u.val ∉ T.map ⟨Subtype.val, Subtype.val_injective⟩ := fun T => by
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
            rintro ⟨x, _, hx⟩; exact x.property hx
          have hMu0 : ∀ i j, matroidMat (M.contract u.val u.property) m i j = 0 := by
            intro i j
            have hzero : ∀ (P : Finset { e : E // e ≠ u.val } → Prop) [DecidablePred P],
                (∀ T, ¬ P T) → ((Finset.univ.filter P).card : ℚ) = 0 := fun P _ h => by
              simp [Finset.filter_eq_empty_iff.mpr fun T _ => h T]
            rcases i with a | u' <;> rcases j with b | w
            · simp only [matroidMat_inl_inl]
              split_ifs
              · rfl
              · exact hzero _ fun T ⟨hTI, hTcard, _, _⟩ =>
                  hno (m + 2) le_rfl _ hTI
                    (by rw [Finset.card_insert_of_notMem (hu_not_map T), Finset.card_map, hTcard])
                    (Finset.mem_insert_self u.val _)
            · simp only [matroidMat_inl_inr]
              exact hzero _ fun T ⟨hTI, hTcard, _⟩ =>
                hno (m + 1) (by omega) _ hTI
                  (by rw [Finset.card_insert_of_notMem (hu_not_map T), Finset.card_map, hTcard])
                  (Finset.mem_insert_self u.val _)
            · simp only [matroidMat_inr_inl]
              exact hzero _ fun T ⟨hTI, hTcard, _⟩ =>
                hno (m + 1) (by omega) _ hTI
                  (by rw [Finset.card_insert_of_notMem (hu_not_map T), Finset.card_map, hTcard])
                  (Finset.mem_insert_self u.val _)
            · simp only [matroidMat_inr_inr, FinMatroid.indepCount_eq]
              exact hzero _ fun T ⟨hTI, hTcard⟩ =>
                hno m (by omega) _ hTI
                  (by
                    rw [Finset.card_insert_of_notMem (hu_not_map T), Finset.card_map, hTcard]
                    omega)
                  (Finset.mem_insert_self u.val _)
          simp only [mBform_eq]; simp [hMu0]
      have hsum_le : (m : ℚ) * mBform (matroidMat M (m + 1)) w w ≤
          (m : ℚ) * ∑ u : U, (R w u.val) ^ 2 / d u.val := by
        simp only [Nat.add_sub_cancel] at hpb
        rw [← hpb]
        refine (Finset.sum_le_sum fun u _ => hterm_le u).trans (le_of_eq ?_)
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_bij (fun u hu => ⟨u.val, (Finset.mem_filter.mp hu).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : U → E) h))
          (fun u _ => by
            obtain ⟨S, hSI, _, huS⟩ := (hd_pos_iff u.val).mp u.property
            exact ⟨⟨u.val, M.indep_subset (Finset.singleton_subset_iff.mpr huS) hSI⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property⟩, rfl⟩)
          (fun _ _ => rfl)
      exact le_of_mul_le_mul_left hsum_le hm_pos
    let A_U : U → U → ℚ := fun u w => matroidMat M (m + 1) (Sum.inl u.val) (Sum.inl w.val)
    have hA_sym : ∀ u w : U, A_U u w = A_U w u := fun u w => matroidMat_symm M (m + 1) _ _
    have hA_nn : ∀ u w : U, 0 ≤ A_U u w := fun u w => matroidMat_nonneg M (m + 1) _ _
    have hA_conn : ∀ u₁ u₂ : U, u₁ ≠ u₂ → 0 < A_U u₁ u₂ ∨ ∃ t : U, 0 < A_U u₁ t ∧ 0 < A_U t u₂ := by
      intro u₁ u₂ hne
      obtain ⟨S₁, hS₁I, hS₁card, hu₁S₁⟩ := (hd_pos_iff u₁.val).mp u₁.property
      obtain ⟨S₂, hS₂I, _, hu₂S₂⟩ := (hd_pos_iff u₂.val).mp u₂.property
      have hu₂_ind : {u₂.val} ∈ M.Indep :=
        M.indep_subset (Finset.singleton_subset_iff.mpr hu₂S₂) hS₂I
      obtain ⟨T, hu₂T, hTsub, hTI, hTcard⟩ :=
        M.indep_extend (m + 1) hu₂_ind hS₁I (by rw [Finset.card_singleton]; omega)
      have hu₂_in_T : u₂.val ∈ T := hu₂T (Finset.mem_singleton_self u₂.val)
      have hpos_of : ∀ {a b : U} {S : Finset E}, a ≠ b → S ∈ M.Indep → S.card = m + 2 →
          a.val ∈ S → b.val ∈ S → 0 < A_U a b := by
        intro a b S hab hSI hSc haS hbS
        have hab' : a.val ≠ b.val := fun h => hab (Subtype.ext h)
        simp only [A_U, matroidMat_inl_inl, hab', ↓reduceIte, Nat.cast_pos]
        exact Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSI, hSc, haS, hbS⟩⟩
      by_cases hu₁_in_T : u₁.val ∈ T
      · exact Or.inl (hpos_of hne hTI (by omega) hu₁_in_T hu₂_in_T)
      · have hT_erase_pos : 0 < (T.erase u₂.val).card := by
          rw [Finset.card_erase_of_mem hu₂_in_T]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hT_erase_pos
        have hxu₂ : x ≠ u₂.val := (Finset.mem_erase.mp hx).1
        have hxT : x ∈ T := (Finset.mem_erase.mp hx).2
        have hxS₁ : x ∈ S₁ := by
          rcases Finset.mem_union.mp (hTsub hxT) with h | h
          · exact absurd (Finset.mem_singleton.mp h) hxu₂
          · exact h
        have hxu₁ : x ≠ u₁.val := fun h => hu₁_in_T (h ▸ hxT)
        let t : U := ⟨x, (hd_pos_iff x).mpr ⟨T, hTI, by omega, hxT⟩⟩
        have hne1t : u₁ ≠ t := fun h => hxu₁ (congrArg Subtype.val h).symm
        have hnet2 : t ≠ u₂ := fun h => hxu₂ (congrArg Subtype.val h)
        exact Or.inr ⟨t, hpos_of hne1t hS₁I hS₁card hu₁S₁ hxS₁,
          hpos_of hnet2 hTI (by omega) hxT hu₂_in_T⟩
    have hd_U_eq : ∀ u : U, (∑ u' : U, A_U u u') = d u.val := by
      intro u; dsimp only [d, A_U]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : E => 0 < d w)]
      have h0 : ∑ w ∈ Finset.univ.filter (fun w : E => ¬ 0 < d w),
          matroidMat M (m + 1) (Sum.inl u.val) (Sum.inl w) = 0 := by
        refine Finset.sum_eq_zero fun w hw => ?_
        have hdw0 : d w = 0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp hw).2) (hd_nn w)
        rw [matroidMat_symm, hinact_zero w hdw0]
      rw [h0, add_zero]; symm
      refine Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun u' _ => ⟨u'.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u'.property⟩, rfl⟩)
        (fun _ _ => rfl)
    have hsum_Rv : ∑ u : U, R v u.val = 0 := by
      have htot : ∑ u : E, R v u = 0 := by
        have : mBform (matroidMat M (m + 1)) v (mhVec E) = ∑ u : E, R v u := by
          rw [mBform_comm (matroidMat_symm M (m + 1))]
          simp only [mBform_eq]
          simp only [Fintype.sum_sum_type, mhVec_inl, mhVec_inr, one_mul, zero_mul,
            Finset.sum_const_zero,
            add_zero, R]
        linarith
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : E => 0 < d u)] at htot
      have h0 : ∑ u ∈ Finset.univ.filter (fun u : E => ¬ 0 < d u), R v u = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have hdu0 : d u = 0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp hu).2) (hd_nn u)
        dsimp only [R]; exact Finset.sum_eq_zero fun j _ => by rw [hinact_zero u hdu0 j, zero_mul]
      rw [h0, add_zero] at htot
      trans (∑ x ∈ Finset.univ.filter (fun u : E => 0 < d u), R v x)
      · refine Finset.sum_bij (fun u _ => u.val)
          (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun u hu => ⟨⟨u, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      · exact htot
    obtain ⟨hL_psd, hL_surj⟩ := mLaplacian_surj A_U hA_sym hA_nn hA_conn
    obtain ⟨wU, hwU⟩ := hL_surj (fun u : U => R v u.val) hsum_Rv
    let δ : E ⊕ Unit → ℚ
      | Sum.inl u => if h : 0 < d u then wU ⟨u, h⟩ else 0
      | Sum.inr () => 0
    let v' : E ⊕ Unit → ℚ := v + δ
    have hRv' : ∀ u : U, R v' u.val = d u.val * wU u := by
      intro u
      have hLw := congrFun hwU u; dsimp only at hLw; rw [hd_U_eq u] at hLw
      have hRδ : R δ u.val = ∑ u' : U, A_U u u' * wU u' := by
        dsimp only [R, A_U]
        simp only [Fintype.sum_sum_type, δ, mul_zero, Finset.sum_const_zero, add_zero]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : E => 0 < d w)]
        have h0 : ∑ w ∈ Finset.univ.filter (fun w : E => ¬ 0 < d w),
            matroidMat M (m + 1) (Sum.inl u.val) (Sum.inl w) *
              (if h : 0 < d w then wU ⟨w, h⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun w hw => by simp [(Finset.mem_filter.mp hw).2]
        rw [h0, add_zero]
        refine Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun u' _ => ⟨u'.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u'.property⟩, rfl⟩)
          (fun w hw => by simp [(Finset.mem_filter.mp hw).2])
      have hRadd : R v' u.val = R v u.val + R δ u.val := by
        dsimp only [R, v', Pi.add_apply]; simp only [mul_add, Finset.sum_add_distrib]
      linarith
    have hδv : mBform (matroidMat M (m + 1)) δ v = ∑ u : U, wU u * R v u.val := by
      simp only [mBform_eq]
      simp only [Fintype.sum_sum_type, δ, zero_mul, Finset.sum_const_zero, add_zero]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : E => 0 < d u)]
      have h0 : ∑ u ∈ Finset.univ.filter (fun u : E => ¬ 0 < d u),
          ((∑ j : E, (if h : 0 < d u then wU ⟨u, h⟩ else 0) *
              matroidMat M (m + 1) (Sum.inl u) (Sum.inl j) * v (Sum.inl j)) +
           (∑ j : Unit, (if h : 0 < d u then wU ⟨u, h⟩ else 0) *
              matroidMat M (m + 1) (Sum.inl u) (Sum.inr j) * v (Sum.inr j))) = 0 :=
        Finset.sum_eq_zero fun u hu => by simp [(Finset.mem_filter.mp hu).2]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun u _ => ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property⟩, rfl⟩)
        (fun u hu => by
          have hpos : 0 < d u := (Finset.mem_filter.mp hu).2
          simp only [hpos, ↓reduceDIte, R, Fintype.sum_sum_type, mul_add, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring)
    have hδδ : mBform (matroidMat M (m + 1)) δ δ =
        ∑ u : U, wU u * (∑ u' : U, A_U u u' * wU u') := by
      simp only [mBform_eq]
      simp only [Fintype.sum_sum_type, δ, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : E => 0 < d u)]
      have h0 : ∑ u ∈ Finset.univ.filter (fun u : E => ¬ 0 < d u),
          ∑ j : E, (if h : 0 < d u then wU ⟨u, h⟩ else 0) *
            matroidMat M (m + 1) (Sum.inl u) (Sum.inl j) *
            (if h : 0 < d j then wU ⟨j, h⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun _ _ => by
          simp [(Finset.mem_filter.mp hu).2]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun u _ => ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property⟩, rfl⟩)
        (fun u hu => by
          have hpos : 0 < d u := (Finset.mem_filter.mp hu).2
          simp only [hpos, ↓reduceDIte, A_U, Finset.mul_sum]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : E => 0 < d j)]
          have h0' : ∑ j ∈ Finset.univ.filter (fun j : E => ¬ 0 < d j),
              wU ⟨u, hpos⟩ * matroidMat M (m + 1) (Sum.inl u) (Sum.inl j) *
                (if h : 0 < d j then wU ⟨j, h⟩ else 0) = 0 :=
            Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
          rw [h0', add_zero]
          refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun u' _ => ⟨u'.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u'.property⟩, rfl⟩)
            (fun j hj => by simp [(Finset.mem_filter.mp hj).2]; ring))
    have hbd := hquad_bound v'
    have hRHS : ∑ u : U, (R v' u.val) ^ 2 / d u.val = ∑ u : U, d u.val * (wU u) ^ 2 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hRv' u]; have hne : d u.val ≠ 0 := ne_of_gt u.property; field_simp [hne]
    have hLHS : mBform (matroidMat M (m + 1)) v' v' =
        mBform (matroidMat M (m + 1)) v v + 2 * mBform (matroidMat M (m + 1)) δ v +
          mBform (matroidMat M (m + 1)) δ δ := by
      dsimp only [v']
      rw [mBform_add_left, mBform_add_right, mBform_add_right,
        mBform_comm (matroidMat_symm M (m + 1)) v δ]
      ring
    have hLw_form : ∑ u : U, wU u * R v u.val =
        (∑ u : U, d u.val * (wU u) ^ 2) - ∑ u : U, wU u * (∑ u' : U, A_U u u' * wU u') := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hLw := congrFun hwU u; dsimp only at hLw; rw [hd_U_eq u] at hLw; rw [← hLw]; ring
    have hpsd_w : 0 ≤ (∑ u : U, d u.val * (wU u) ^ 2) -
        ∑ u : U, wU u * (∑ u' : U, A_U u u' * wU u') := by
      have h0 := hL_psd wU
      rw [← Finset.sum_sub_distrib]
      convert h0 using 1
      refine Finset.sum_congr rfl fun u _ => by dsimp only; rw [hd_U_eq u]; ring
    linarith

/-- **Mason's Ultra-Log-Concavity Inequality (2nd strongest form)**: for every finite matroid `M`
and `1 ≤ k`, `(k + 1) * I_{k+1}(M) * I_{k-1}(M) ≤ k * I_k(M)^2`. -/
theorem thm_mason_ultra_log_concave {E : Type*} [Fintype E] [DecidableEq E] (M : FinMatroid E)
    {k : ℕ} (hk : 1 ≤ k) :
    (k + 1) * M.indepCount (k + 1) * M.indepCount (k - 1) ≤ k * (M.indepCount k) ^ 2 := by
  have h := mHypH_all k hk M (me0Vec E)
  rw [mBform_me0_me0, mBform_mh_mh, mBform_comm (matroidMat_symm M k), mBform_mh_me0] at h
  have hk_pos : (0 : ℚ) < (k : ℚ) := by positivity
  have hq : (((k + 1) * M.indepCount (k + 1) * M.indepCount (k - 1) : ℕ) : ℚ) ≤
      ((k * (M.indepCount k) ^ 2 : ℕ) : ℚ) := by
    have h1 : (k : ℚ) * (((k + 1 : ℕ) : ℚ) * (M.indepCount (k + 1) : ℚ) *
        (M.indepCount (k - 1) : ℚ)) ≤ (k : ℚ) * ((k : ℚ) * (M.indepCount k : ℚ) ^ 2) := by
      linarith
    have h2 := le_of_mul_le_mul_left h1 hk_pos
    push_cast at h2 ⊢; linarith
  exact_mod_cast hq

/-- **Matroid Independent-Set Log-Concavity**: for every finite matroid `M` and `1 ≤ k`,
`I_{k+1}(M) * I_{k-1}(M) ≤ I_k(M)^2`. -/
theorem thm_matroid_indepCount_log_concave {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) {k : ℕ} (hk : 1 ≤ k) :
    M.indepCount (k + 1) * M.indepCount (k - 1) ≤ (M.indepCount k) ^ 2 := by
  have h := thm_mason_ultra_log_concave M hk
  have hle : k * (M.indepCount (k + 1) * M.indepCount (k - 1)) ≤ k * (M.indepCount k) ^ 2 :=
    calc k * (M.indepCount (k + 1) * M.indepCount (k - 1))
        ≤ (k + 1) * (M.indepCount (k + 1) * M.indepCount (k - 1)) :=
          Nat.mul_le_mul_right _ (Nat.le_succ k)
      _ = (k + 1) * M.indepCount (k + 1) * M.indepCount (k - 1) := by ring
      _ ≤ k * (M.indepCount k) ^ 2 := h
  exact Nat.le_of_mul_le_mul_left hle (by omega)

/-! ### 2. Graphic Matroid and Spanning Forest Log-Concavity -/

section GraphicMatroid

/-- Any walk in `fromEdgeSet (insert s(u, v) I)` either stays in `fromEdgeSet I` or connects its
endpoints to `{u, v}` in `fromEdgeSet I`. -/
private lemma walk_fromEdgeSet_insert_reach {V : Type*} (I : Finset (Sym2 V)) {u v a b : V}
    (p : (SimpleGraph.fromEdgeSet (insert s(u, v) (I : Set (Sym2 V)))).Walk a b) :
    let G := SimpleGraph.fromEdgeSet (I : Set (Sym2 V))
    G.Reachable a b ∨
      ((G.Reachable a u ∨ G.Reachable a v) ∧ (G.Reachable u b ∨ G.Reachable v b)) := by
  intro G
  induction p with
  | nil => exact Or.inl SimpleGraph.Reachable.rfl
  | @cons x y z hadj p ih =>
    rw [SimpleGraph.fromEdgeSet_adj] at hadj
    rcases Set.mem_insert_iff.mp hadj.1 with heq | hmem
    · have hxy : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := Sym2.eq_iff.mp heq
      right
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨Or.inl SimpleGraph.Reachable.rfl, ?_⟩
        rcases ih with hyz | ⟨_, hzb⟩
        · exact Or.inr hyz
        · exact hzb
      · refine ⟨Or.inr SimpleGraph.Reachable.rfl, ?_⟩
        rcases ih with hyz | ⟨_, hzb⟩
        · exact Or.inl hyz
        · exact hzb
    · have hGadj : G.Adj x y := by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hmem, hadj.2⟩
      have hGxy : G.Reachable x y := hGadj.reachable
      rcases ih with hyz | ⟨hyuv, hzb⟩
      · exact Or.inl (hGxy.trans hyz)
      · exact Or.inr ⟨hyuv.elim (fun h => Or.inl (hGxy.trans h)) (fun h => Or.inr (hGxy.trans h)),
          hzb⟩

/-- Any walk in `fromEdgeSet (insert s(u, v) I)` containing `s(u, v)` exactly once splits into two
`fromEdgeSet I`-walks connecting its endpoints to opposite ends of `s(u, v)`. -/
private lemma walk_fromEdgeSet_insert_count_one {V : Type*} [DecidableEq V]
    (I : Finset (Sym2 V)) {u v a b : V}
    (p : (SimpleGraph.fromEdgeSet (insert s(u, v) (I : Set (Sym2 V)))).Walk a b)
    (hcnt : p.edges.count s(u, v) = 1) :
    let G := SimpleGraph.fromEdgeSet (I : Set (Sym2 V))
    (G.Reachable a u ∧ G.Reachable v b) ∨ (G.Reachable a v ∧ G.Reachable u b) := by
  intro G
  have hzero : ∀ {c d : V}
      (q : (SimpleGraph.fromEdgeSet (insert s(u, v) (I : Set (Sym2 V)))).Walk c d),
      q.edges.count s(u, v) = 0 → G.Reachable c d := by
    intro c d q hq
    induction q with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons x y z hadj q ih =>
      simp only [SimpleGraph.Walk.edges_cons, List.count_cons] at hq
      have hne : s(x, y) ≠ s(u, v) := fun h => by simp [h] at hq
      rw [SimpleGraph.fromEdgeSet_adj] at hadj
      have hmem : s(x, y) ∈ (I : Set (Sym2 V)) := by
        rcases Set.mem_insert_iff.mp hadj.1 with h | h
        · exact absurd h hne
        · exact h
      have hGadj : G.Adj x y := by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hmem, hadj.2⟩
      exact hGadj.reachable.trans (ih (by simpa [hne] using hq))
  induction p with
  | nil => simp at hcnt
  | @cons x y z hadj p ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.count_cons] at hcnt
    by_cases hxy : s(x, y) = s(u, v)
    · have hp0 : p.edges.count s(u, v) = 0 := by simp [hxy] at hcnt; omega
      have hyz : G.Reachable y z := hzero p hp0
      rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨SimpleGraph.Reachable.rfl, hyz⟩
      · exact Or.inr ⟨SimpleGraph.Reachable.rfl, hyz⟩
    · have hp1 : p.edges.count s(u, v) = 1 := by simpa [hxy] using hcnt
      rw [SimpleGraph.fromEdgeSet_adj] at hadj
      have hmem : s(x, y) ∈ (I : Set (Sym2 V)) := by
        rcases Set.mem_insert_iff.mp hadj.1 with h | h
        · exact absurd h hxy
        · exact h
      have hGadj : G.Adj x y := by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hmem, hadj.2⟩
      rcases ih hp1 with ⟨hyu, hvz⟩ | ⟨hyv, huz⟩
      · exact Or.inl ⟨hGadj.reachable.trans hyu, hvz⟩
      · exact Or.inr ⟨hGadj.reachable.trans hyv, huz⟩

/-- Monotonicity of `IsAcyclic`: subgraphs of acyclic graphs are acyclic. -/
private lemma isAcyclic_of_le {V : Type*} {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) (h₂ : G₂.IsAcyclic) : G₁.IsAcyclic := by
  intro w c hc
  let φ : G₁ →g G₂ := SimpleGraph.Hom.ofLE hle
  have hsupp : (c.map φ).support = c.support := by
    rw [SimpleGraph.Walk.support_map]; simp [φ]
  have hedges : (c.map φ).edges = c.edges := by
    rw [SimpleGraph.Walk.edges_map]; simp [φ]
  have hne : c.map φ ≠ SimpleGraph.Walk.nil := fun h => by
    have hlen : (c.map φ).length = c.length := SimpleGraph.Walk.length_map φ c
    have h3 := hc.three_le_length
    rw [h] at hlen; simp at hlen; omega
  have htr : (c.map φ).IsTrail := ⟨hedges ▸ hc.isCircuit.isTrail.edges_nodup⟩
  have hsn : (c.map φ).support.tail.Nodup := hsupp ▸ hc.support_nodup
  exact h₂ (c.map φ) ⟨⟨htr, hne⟩, hsn⟩

/-- Adding a non-loop edge `s(u, v)` to an acyclic edge set `I` preserves acyclicity iff `u` and
`v` are not already reachable in `fromEdgeSet I`. -/
private lemma fromEdgeSet_insert_isAcyclic_iff {V : Type*}
    {I : Finset (Sym2 V)} {u v : V} (huv : u ≠ v) (hnot : s(u, v) ∉ I)
    (hI : (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).IsAcyclic) :
    (SimpleGraph.fromEdgeSet (insert s(u, v) (I : Set (Sym2 V)))).IsAcyclic ↔
      ¬ (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).Reachable u v := by
  classical
  let G := SimpleGraph.fromEdgeSet (I : Set (Sym2 V))
  let G' := SimpleGraph.fromEdgeSet (insert s(u, v) (I : Set (Sym2 V)))
  have hle : G ≤ G' := SimpleGraph.fromEdgeSet_mono (Set.subset_insert _ _)
  let φ : G →g G' := SimpleGraph.Hom.ofLE hle
  constructor
  · intro hG' hreach
    obtain ⟨p, hp⟩ := hreach.exists_isPath
    have hadj' : G'.Adj v u := by
      rw [SimpleGraph.fromEdgeSet_adj]
      refine ⟨?_, huv.symm⟩
      rw [Sym2.eq_swap]; exact Set.mem_insert _ _
    let p' : G'.Walk u v := p.map φ
    have hsupp : p'.support = p.support := by rw [SimpleGraph.Walk.support_map]; simp [φ]
    have hedges : p'.edges = p.edges := by rw [SimpleGraph.Walk.edges_map]; simp [φ]
    have hp'_path : p'.IsPath := SimpleGraph.Walk.IsPath.mk' (hsupp ▸ hp.support_nodup)
    have hnot_edge : s(v, u) ∉ p'.edges := by
      rw [hedges]
      intro hmem
      have hmemI : s(v, u) ∈ G.edgeSet := SimpleGraph.Walk.edges_subset_edgeSet p hmem
      rw [SimpleGraph.edgeSet_fromEdgeSet] at hmemI
      have hvu : s(v, u) ∈ (I : Set (Sym2 V)) := hmemI.1
      rw [Sym2.eq_swap] at hvu
      exact hnot hvu
    have hcyc : (SimpleGraph.Walk.cons hadj' p').IsCycle :=
      (SimpleGraph.Walk.cons_isCycle_iff p' hadj').mpr ⟨hp'_path, hnot_edge⟩
    exact hG' _ hcyc
  · intro hnotreach w c hc
    by_cases hmem : s(u, v) ∈ c.edges
    · have hnodup : c.edges.Nodup := hc.isCircuit.isTrail.edges_nodup
      have hcnt : c.edges.count s(u, v) = 1 :=
        (List.nodup_iff_count_le_one.mp hnodup s(u, v)).antisymm (List.count_pos_iff.mpr hmem)
      rcases walk_fromEdgeSet_insert_count_one I c hcnt with ⟨hwu, hvw⟩ | ⟨hwv, huw⟩
      · exact hnotreach (hwu.symm.trans hvw.symm)
      · exact hnotreach (huw.trans hwv)
    · have hlifts : ∀ {a b : V} (q : G'.Walk a b), s(u, v) ∉ q.edges →
          ∃ r : G.Walk a b, r.support = q.support ∧ r.edges = q.edges := by
        intro a b q hq
        induction q with
        | nil => exact ⟨SimpleGraph.Walk.nil, rfl, rfl⟩
        | @cons x y z hadj q ih =>
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hq
          rw [SimpleGraph.fromEdgeSet_adj] at hadj
          have hmem' : s(x, y) ∈ (I : Set (Sym2 V)) := by
            rcases Set.mem_insert_iff.mp hadj.1 with h | h
            · exact absurd h.symm hq.1
            · exact h
          have hGadj : G.Adj x y := by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hmem', hadj.2⟩
          obtain ⟨r, hrs, hre⟩ := ih hq.2
          exact ⟨SimpleGraph.Walk.cons hGadj r, by simp [hrs], by simp [hre]⟩
      obtain ⟨r, hrs, hre⟩ := hlifts c hmem
      have hr_ne : r ≠ SimpleGraph.Walk.nil := fun h => by
        have hlen : c.support.length = 1 := by rw [← hrs, h]; rfl
        have hgt := hc.three_le_length
        have hsupp_len := c.length_support
        omega
      have hr_trail : r.IsTrail := ⟨hre ▸ hc.isCircuit.isTrail.edges_nodup⟩
      have hr_supp : r.support.tail.Nodup := hrs ▸ hc.support_nodup
      exact hI r ⟨⟨hr_trail, hr_ne⟩, hr_supp⟩

/-- Component-count Euler formula for finite forests: if `I : Finset (Sym2 V)` contains no diagonal
edges and `fromEdgeSet I` is acyclic, then `|cc(fromEdgeSet I)| + I.card = |V|`. -/
private lemma card_connectedComponent_add_card_eq {V : Type*} [Fintype V] :
    ∀ (I : Finset (Sym2 V)), (∀ e ∈ I, ¬ e.IsDiag) →
      (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).IsAcyclic →
      Nat.card (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).ConnectedComponent + I.card =
        Fintype.card V := by
  classical
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro _ _
    simp only [Finset.coe_empty, SimpleGraph.fromEdgeSet_empty, Finset.card_empty, add_zero]
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      (Equiv.ofBijective (SimpleGraph.connectedComponentMk (⊥ : SimpleGraph V)) ⟨?_, ?_⟩).symm
    · intro x y h
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp h
      cases p with
      | nil => rfl
      | cons hadj _ => exact False.elim hadj
    · intro c; obtain ⟨x, rfl⟩ := c.exists_rep; exact ⟨x, rfl⟩
  | @insert e I heI ih =>
    intro hnod hacyc
    obtain ⟨u, v⟩ := e
    have huv : u ≠ v := by
      have hnd := hnod s(u, v) (Finset.mem_insert_self _ _)
      rwa [Sym2.mk_isDiag_iff] at hnd
    have hnodI : ∀ e' ∈ I, ¬ e'.IsDiag := fun e' he' => hnod e' (Finset.mem_insert_of_mem he')
    have hle : SimpleGraph.fromEdgeSet (I : Set (Sym2 V)) ≤
        SimpleGraph.fromEdgeSet (insert s(u, v) (I : Set (Sym2 V))) :=
      SimpleGraph.fromEdgeSet_mono (Set.subset_insert _ _)
    have hacyc' : (SimpleGraph.fromEdgeSet (insert s(u, v) (I : Set (Sym2 V)))).IsAcyclic := by
      simpa using hacyc
    have hacycI : (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).IsAcyclic :=
      isAcyclic_of_le hle hacyc'
    have hnotreach : ¬ (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).Reachable u v :=
      (fromEdgeSet_insert_isAcyclic_iff huv heI hacycI).mp hacyc'
    have hIH := ih hnodI hacycI
    let G := SimpleGraph.fromEdgeSet (I : Set (Sym2 V))
    let G' := SimpleGraph.fromEdgeSet (insert s(u, v) (I : Set (Sym2 V)))
    have : Finite G.ConnectedComponent :=
      Finite.of_surjective G.connectedComponentMk fun c => c.exists_rep
    have : Finite G'.ConnectedComponent :=
      Finite.of_surjective G'.connectedComponentMk fun c => c.exists_rep
    let : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
    let : Fintype G'.ConnectedComponent := Fintype.ofFinite G'.ConnectedComponent
    let π : G.ConnectedComponent → G'.ConnectedComponent :=
      SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
    let cu : G.ConnectedComponent := G.connectedComponentMk u
    let cv : G.ConnectedComponent := G.connectedComponentMk v
    have hcuv : cu ≠ cv := fun h => hnotreach (SimpleGraph.ConnectedComponent.eq.mp h)
    have hπ_uv : π cu = π cv := by
      change G'.connectedComponentMk u = G'.connectedComponentMk v
      have hadj' : G'.Adj u v := by
        rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert _ _, huv⟩
      exact SimpleGraph.ConnectedComponent.eq.mpr hadj'.reachable
    have hπ_bij : Fintype.card G'.ConnectedComponent =
        (Finset.univ.erase cv : Finset G.ConnectedComponent).card := by
      symm
      refine Finset.card_bij (fun c _ => π c)
        (fun _ _ => Finset.mem_univ _)
        (fun c₁ hc₁ c₂ hc₂ hπeq => by
          obtain ⟨a, rfl⟩ := c₁.exists_rep
          obtain ⟨b, rfl⟩ := c₂.exists_rep
          have ha_ne_v : ¬ G.Reachable a v := fun h =>
            (Finset.mem_erase.mp hc₁).1 (SimpleGraph.ConnectedComponent.eq.mpr h)
          have hb_ne_v : ¬ G.Reachable b v := fun h =>
            (Finset.mem_erase.mp hc₂).1 (SimpleGraph.ConnectedComponent.eq.mpr h)
          have hreach' : G'.Reachable a b := SimpleGraph.ConnectedComponent.eq.mp hπeq
          obtain ⟨p⟩ := hreach'
          rcases walk_fromEdgeSet_insert_reach I p with hab | ⟨hauv, hubv⟩
          · exact SimpleGraph.ConnectedComponent.eq.mpr hab
          · have hau : G.Reachable a u := hauv.resolve_right ha_ne_v
            have hub : G.Reachable u b := hubv.resolve_right (fun h => hb_ne_v h.symm)
            exact SimpleGraph.ConnectedComponent.eq.mpr (hau.trans hub))
        (fun c' _ => by
          obtain ⟨a, rfl⟩ := c'.exists_rep
          by_cases hav : G.connectedComponentMk a = cv
          · refine ⟨cu, Finset.mem_erase.mpr ⟨hcuv, Finset.mem_univ _⟩, ?_⟩
            rw [hπ_uv, ← hav]; rfl
          · exact ⟨G.connectedComponentMk a, Finset.mem_erase.mpr ⟨hav, Finset.mem_univ _⟩, rfl⟩)
    rw [Finset.coe_insert, Finset.card_insert_of_notMem heI]
    change Nat.card G'.ConnectedComponent + (I.card + 1) = Fintype.card V
    rw [Nat.card_eq_fintype_card, hπ_bij, Finset.card_erase_of_mem (Finset.mem_univ cv)]
    change Nat.card G.ConnectedComponent + I.card = Fintype.card V at hIH
    rw [Nat.card_eq_fintype_card] at hIH
    have hpos : 0 < Fintype.card G.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨cu⟩
    change (Fintype.card G.ConnectedComponent - 1) + (I.card + 1) = Fintype.card V
    omega

end GraphicMatroid

/-- The cycle (graphic) matroid of a finite simple graph `G` on ground set `Sym2 V`: an edge subset
`I` is independent iff `I ⊆ G.edgeSet` and `fromEdgeSet I` is acyclic. -/
def cycleFinMatroid {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    FinMatroid (Sym2 V) where
  Indep := { I | (∀ e ∈ I, e ∈ G.edgeSet) ∧
    (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).IsAcyclic }
  indep_empty := by
    refine ⟨fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
    simp only [Finset.coe_empty, SimpleGraph.fromEdgeSet_empty]
    intro v c hc
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons hadj _ => exact False.elim hadj
  indep_subset I J hsub hJ :=
    ⟨fun e he => hJ.1 e (hsub he),
      isAcyclic_of_le (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr hsub)) hJ.2⟩
  indep_aug I J hI hJ hlt := by
    let GI := SimpleGraph.fromEdgeSet (I : Set (Sym2 V))
    let GJ := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
    have : Finite GI.ConnectedComponent :=
      Finite.of_surjective GI.connectedComponentMk fun c => c.exists_rep
    have : Finite GJ.ConnectedComponent :=
      Finite.of_surjective GJ.connectedComponentMk fun c => c.exists_rep
    have hnodI : ∀ e ∈ I, ¬ e.IsDiag := fun e he => G.not_isDiag_of_mem_edgeSet (hI.1 e he)
    have hnodJ : ∀ e ∈ J, ¬ e.IsDiag := fun e he => G.not_isDiag_of_mem_edgeSet (hJ.1 e he)
    have hcI : Nat.card GI.ConnectedComponent + I.card = Fintype.card V :=
      card_connectedComponent_add_card_eq I hnodI hI.2
    have hcJ : Nat.card GJ.ConnectedComponent + J.card = Fintype.card V :=
      card_connectedComponent_add_card_eq J hnodJ hJ.2
    have hcc_lt : Nat.card GJ.ConnectedComponent < Nat.card GI.ConnectedComponent := by omega
    have hex : ∃ e ∈ J, ∃ u v : V, e = s(u, v) ∧ ¬ GI.Reachable u v := by
      by_contra hnone
      push Not at hnone
      have hreach_imp : ∀ x y : V, GJ.Reachable x y → GI.Reachable x y := by
        intro x y ⟨p⟩
        induction p with
        | nil => exact SimpleGraph.Reachable.rfl
        | @cons a b c hadj _ ih =>
          rw [SimpleGraph.fromEdgeSet_adj] at hadj
          exact (hnone s(a, b) hadj.1 a b rfl).trans ih
      let φ : GJ.ConnectedComponent → GI.ConnectedComponent :=
        Quot.lift (fun x => GI.connectedComponentMk x) fun x y hxy =>
          SimpleGraph.ConnectedComponent.eq.mpr (hreach_imp x y hxy)
      have hsurj : Function.Surjective φ := fun c => by
        obtain ⟨x, rfl⟩ := c.exists_rep
        exact ⟨GJ.connectedComponentMk x, rfl⟩
      have hle := Nat.card_le_card_of_surjective φ hsurj
      omega
    obtain ⟨e, heJ, u, v, rfl, hnotreach⟩ := hex
    have huv : u ≠ v := fun h => hnotreach (h ▸ SimpleGraph.Reachable.rfl)
    have heI : s(u, v) ∉ I := fun hmem => by
      have hadj : GI.Adj u v := by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hmem, huv⟩
      exact hnotreach hadj.reachable
    refine ⟨s(u, v), Finset.mem_sdiff.mpr ⟨heJ, heI⟩, ?_, ?_⟩
    · intro e' he'
      rcases Finset.mem_insert.mp he' with rfl | h
      · exact hJ.1 _ heJ
      · exact hI.1 _ h
    · rw [Finset.coe_insert]
      exact (fromEdgeSet_insert_isAcyclic_iff huv heI hI.2).mpr hnotreach

/-- Number `τ_k(G)` of spanning forests (acyclic `k`-edge subgraphs) of a finite simple graph `G`
with `k` edges. -/
noncomputable def spanningForestCount {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun I : Finset (Sym2 V) =>
    I.card = k ∧ (∀ e ∈ I, e ∈ G.edgeSet) ∧
      (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).IsAcyclic).card

theorem spanningForestCount_eq_cycleFinMatroid_indepCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    spanningForestCount G k = (cycleFinMatroid G).indepCount k := by
  classical
  simp only [spanningForestCount, FinMatroid.indepCount_eq, cycleFinMatroid]
  congr 1
  ext I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  tauto

/-- Spanning-forest log-concavity: for every finite simple graph `G` and
every `1 ≤ k`, the spanning forest counts `τ_k(G)` are log-concave:
`τ_{k+1}(G) * τ_{k-1}(G) ≤ τ_k(G)^2`. -/
theorem thm_spanning_forest_log_concavity {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    spanningForestCount G (k + 1) * spanningForestCount G (k - 1) ≤
      (spanningForestCount G k) ^ 2 := by
  classical
  simp_rw [spanningForestCount_eq_cycleFinMatroid_indepCount]
  exact thm_matroid_indepCount_log_concave (cycleFinMatroid G) hk

end Cslib.Combinatorics.Matroid
