/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Systematic Matroid Cut-Rank Identities

Establishes the exact cut-rank and code-codimension identities for the systematic column matroid
`M([-I_m | M])` of any matrix `M ∈ F^{m × n}` over an arbitrary field `F`: for any subset
`A ⊆ Fin m ⊕ Fin n` splitting into `Y₁ ⊔ X₁`,
1. `λ_{M_M}(A) = λ_{M_M}(Aᶜ)`,
2. `λ_{M_M}(A) = rank(M[Y₁ᶜ, X₁]) + rank(M[Y₁, X₁ᶜ])`,
3. `λ_{M_M}(A) + dim(C_{M, A}) + dim((C_M^⊥)_A) = |A|`.

## Main results

* `Cslib.Circuits.Linear.MatroidGirthLB.matroid_cut_rank_identities`: Proposition 2.1, proving all
  three cut-rank and code-codimension identities simultaneously over every field `F`.
* `Cslib.Circuits.Linear.MatroidGirthLB.matroidColRank_eq`, `matroidColRank_univ`: column-rank
  formulas for `H_M = [-I_m | M]`.
-/

public section

open scoped BigOperators

namespace Cslib.Circuits.Linear.MatroidGirthLB

private lemma supportedOn_finrank {α : Type*} {F : Type*} [Field F]
    (A : Finset α) :
    Module.finrank F ↥(supportedOn (F := F) A) = A.card := by
  classical
  let e : ↥(supportedOn (F := F) A) ≃ₗ[F] ({a // a ∈ A} → F) :=
    { toFun := fun v a => v.val a.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f =>
        ⟨fun a => if h : a ∈ A then f ⟨a, h⟩ else 0, by
          intro a ha
          simp only [ha, ↓reduceDIte]⟩
      left_inv := fun v => by
        ext a
        by_cases ha : a ∈ A
        · simp only [ha, ↓reduceDIte]
        · simp only [ha, ↓reduceDIte]
          exact (v.property a ha).symm
      right_inv := fun f => by
        ext a
        simp only [a.property, ↓reduceDIte] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

private lemma systematicMatrix_inl {m n : ℕ} {F : Type*} [Ring F]
    (M : Matrix (Fin m) (Fin n) F) (i k : Fin m) :
    systematicMatrix M k (Sum.inl i) = if k = i then -1 else 0 := by
  simp only [systematicMatrix, Matrix.fromCols_apply_inl, Matrix.neg_apply, Matrix.one_apply]
  split_ifs <;> simp

private lemma systematicMatrix_inr {m n : ℕ} {F : Type*} [Ring F]
    (M : Matrix (Fin m) (Fin n) F) (j : Fin n) (k : Fin m) :
    systematicMatrix M k (Sum.inr j) = M k j := by
  simp only [systematicMatrix, Matrix.fromCols_apply_inr]

private lemma matrix_submatrix_rank_eq_of_eq {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) {S₁ S₂ : Finset (Fin m)} {T₁ T₂ : Finset (Fin n)}
    (hS : S₁ = S₂) (hT : T₁ = T₂) :
    (M.submatrix (fun i : {i // i ∈ S₁} => i.val) (fun j : {j // j ∈ T₁} => j.val)).rank =
      (M.submatrix (fun i : {i // i ∈ S₂} => i.val) (fun j : {j // j ∈ T₂} => j.val)).rank := by
  subst hS
  subst hT
  rfl

/-- Column rank of `A ⊆ Fin m ⊕ Fin n` in `[-I_m | M]` equals `|Y₁| + rank(M[Y₁ᶜ, X₁])`. -/
theorem matroidColRank_eq {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) (A : Finset (Fin m ⊕ Fin n)) :
    let Y₁ : Finset (Fin m) := Finset.univ.filter (fun i => Sum.inl i ∈ A)
    let X₁ : Finset (Fin n) := Finset.univ.filter (fun j => Sum.inr j ∈ A)
    matroidColRank M A =
      Y₁.card +
        (M.submatrix (fun i : {i // i ∈ Y₁ᶜ} => i.val) (fun j : {j // j ∈ X₁} => j.val)).rank := by
  intro Y₁ X₁
  let S : Submodule F (Fin m → F) :=
    Submodule.span F ((fun j => (systematicMatrix M).col j) '' (A : Set (Fin m ⊕ Fin n)))
  let subM : Matrix {i // i ∈ Y₁ᶜ} {j // j ∈ X₁} F :=
    M.submatrix (fun i => i.val) (fun j => j.val)
  let π : (Fin m → F) →ₗ[F] ({i // i ∈ Y₁ᶜ} → F) :=
    { toFun := fun v i => v i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsupp_le : supportedOn (F := F) Y₁ ≤ S := by
    intro v hv
    have hv_eq : v = ∑ i ∈ Y₁, (-v i) • (systematicMatrix M).col (Sum.inl i) := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
        systematicMatrix_inl]
      by_cases hk : k ∈ Y₁
      · rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte, mul_neg, mul_one, neg_neg]
        · intro i _ hik
          simp only [Ne.symm hik, ↓reduceIte, mul_zero]
        · intro hk'
          exact absurd hk hk'
      · rw [hv k hk, Finset.sum_eq_zero]
        intro i hi
        have hki : k ≠ i := fun h => hk (h ▸ hi)
        simp only [hki, ↓reduceIte, mul_zero]
    rw [hv_eq]
    refine Submodule.sum_mem S fun i hi => Submodule.smul_mem S (-v i) ?_
    refine Submodule.subset_span ⟨Sum.inl i, ?_, rfl⟩
    exact (Finset.mem_filter.mp hi).2
  have hker_finrank : Module.finrank F ↥(π.domRestrict S).ker = Y₁.card := by
    let e : ↥(π.domRestrict S).ker ≃ₗ[F] ↥(supportedOn (F := F) Y₁) :=
      { toFun := fun v =>
          ⟨v.val.val, by
            intro i hi
            have hi' : i ∈ Y₁ᶜ := Finset.mem_compl.mpr hi
            exact congr_fun (LinearMap.mem_ker.mp v.property) ⟨i, hi'⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun v =>
          ⟨⟨v.val, hsupp_le v.property⟩, by
            rw [LinearMap.mem_ker]
            ext i
            have hi : i.val ∉ Y₁ := Finset.mem_compl.mp i.property
            exact v.property i.val hi⟩
        left_inv := fun v => by ext i; rfl
        right_inv := fun v => by ext i; rfl }
    rw [e.finrank_eq, supportedOn_finrank]
  have hrange_eq : (π.domRestrict S).range = Submodule.span F (Set.range subM.col) := by
    have h1 : (π.domRestrict S).range = Submodule.map π S := by
      ext w
      simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists,
        Submodule.mem_map, exists_prop]
    rw [h1, Submodule.map_span]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨j, hjA, rfl⟩, rfl⟩
      cases j with
      | inl i =>
        have hiY : i ∈ Y₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hjA⟩
        have h0 : π ((systematicMatrix M).col (Sum.inl i)) = 0 := by
          ext k
          have hki : k.val ≠ i := fun h => (Finset.mem_compl.mp k.property) (h ▸ hiY)
          simp only [π, LinearMap.coe_mk, AddHom.coe_mk, Matrix.col_apply, systematicMatrix_inl,
            hki, ↓reduceIte, Pi.zero_apply]
        rw [h0]
        exact Submodule.zero_mem _
      | inr j =>
        have hjX : j ∈ X₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjA⟩
        refine Submodule.subset_span ⟨⟨j, hjX⟩, ?_⟩
        ext k
        simp only [π, subM, LinearMap.coe_mk, AddHom.coe_mk, Matrix.col_apply,
          Matrix.submatrix_apply, systematicMatrix_inr]
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine Submodule.subset_span ?_
      refine ⟨(systematicMatrix M).col (Sum.inr j.val), ?_, ?_⟩
      · exact ⟨Sum.inr j.val, (Finset.mem_filter.mp j.property).2, rfl⟩
      · ext k
        simp only [π, subM, LinearMap.coe_mk, AddHom.coe_mk, Matrix.col_apply,
          Matrix.submatrix_apply, systematicMatrix_inr]
  have hrn := LinearMap.finrank_range_add_finrank_ker (π.domRestrict S)
  rw [hrange_eq, Matrix.finrank_span_range_col, hker_finrank] at hrn
  dsimp only [matroidColRank, S, subM] at hrn ⊢
  omega

/-- The full column rank `r(E)` of `[-I_m | M]` equals `m`. -/
theorem matroidColRank_univ {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) :
    matroidColRank M Finset.univ = m := by
  dsimp only [matroidColRank]
  have htop : Submodule.span F
      ((fun j => (systematicMatrix M).col j) ''
        ((Finset.univ : Finset (Fin m ⊕ Fin n)) : Set (Fin m ⊕ Fin n))) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv_eq : v = ∑ i : Fin m, (-v i) • (systematicMatrix M).col (Sum.inl i) := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
        systematicMatrix_inl]
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, mul_neg, mul_one, neg_neg]
      · intro i _ hik
        simp only [Ne.symm hik, ↓reduceIte, mul_zero]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    rw [hv_eq]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (-v i) ?_
    exact Submodule.subset_span ⟨Sum.inl i, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]

private lemma finrank_primalCode_inf_supportedOn {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) (A : Finset (Fin m ⊕ Fin n)) :
    let Y₁ : Finset (Fin m) := Finset.univ.filter (fun i => Sum.inl i ∈ A)
    let X₁ : Finset (Fin n) := Finset.univ.filter (fun j => Sum.inr j ∈ A)
    Module.finrank F ↥(primalCode M ⊓ supportedOn A) +
      (M.submatrix (fun i : {i // i ∈ Y₁ᶜ} => i.val) (fun j : {j // j ∈ X₁} => j.val)).rank =
      X₁.card := by
  intro Y₁ X₁
  let subM : Matrix {i // i ∈ Y₁ᶜ} {j // j ∈ X₁} F :=
    M.submatrix (fun i => i.val) (fun j => j.val)
  let e : ↥(primalCode M ⊓ supportedOn A) ≃ₗ[F] ↥subM.mulVecLin.ker :=
    { toFun := fun v =>
        ⟨fun j => v.val (Sum.inr j.val), by
          rw [LinearMap.mem_ker]
          rcases v.property.1 with ⟨x, hx⟩
          ext i
          have hxi : ∀ j : Fin n, x j = v.val (Sum.inr j) := fun j => by
            simpa only [LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr] using
              congr_fun hx (Sum.inr j)
          have hsupp_x : ∀ j : Fin n, j ∉ X₁ → x j = 0 := by
            intro j hj
            rw [hxi j]
            apply v.property.2 (Sum.inr j)
            intro hjA
            exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjA⟩)
          have hMx : (M.mulVec x) i.val = 0 := by
            have h1 := congr_fun hx (Sum.inl i.val)
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl] at h1
            rw [h1]
            apply v.property.2 (Sum.inl i.val)
            intro hiA
            exact (Finset.mem_compl.mp i.property)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ i.val, hiA⟩)
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, subM,
            Matrix.submatrix_apply, Pi.zero_apply]
          rw [← hMx]
          simp only [Matrix.mulVec, dotProduct]
          rw [← Finset.sum_subset (Finset.subset_univ X₁)]
          · rw [Finset.sum_coe_sort X₁ (fun j => M i.val j * v.val (Sum.inr j))]
            refine Finset.sum_congr rfl fun j _ => by rw [hxi j]
          · intro j _ hjX
            simp only [hsupp_x j hjX, mul_zero]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y =>
        let x : Fin n → F := fun j => if h : j ∈ X₁ then y.val ⟨j, h⟩ else 0
        ⟨Sum.elim (M.mulVec x) x, by
          refine ⟨⟨x, rfl⟩, ?_⟩
          intro s hs
          cases s with
          | inl i =>
            have hiY : i ∈ Y₁ᶜ := by
              rw [Finset.mem_compl, Finset.mem_filter]
              exact fun h => hs h.2
            have hy0 := congr_fun (LinearMap.mem_ker.mp y.property) ⟨i, hiY⟩
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, subM,
              Matrix.submatrix_apply, Pi.zero_apply] at hy0
            simp only [Sum.elim_inl, Matrix.mulVec, dotProduct]
            rw [← hy0, ← Finset.sum_subset (Finset.subset_univ X₁)]
            · rw [← Finset.sum_attach X₁ (fun j => M i j * x j)]
              change ∑ j ∈ X₁.attach, M i j.val * x j.val =
                ∑ j : {j // j ∈ X₁}, M i j.val * y.val j
              rw [← Finset.univ_eq_attach]
              refine Finset.sum_congr rfl fun j _ => by simp only [x, j.property, ↓reduceDIte]
            · intro j _ hjX
              simp only [x, hjX, ↓reduceDIte, mul_zero]
          | inr j =>
            have hjX : j ∉ X₁ := fun h => hs (Finset.mem_filter.mp h).2
            simp only [Sum.elim_inr, x, hjX, ↓reduceDIte]⟩
      left_inv := fun v => by
        rcases v with ⟨v, ⟨x, hx⟩, hvsupp⟩
        ext s
        have hxi : ∀ j : Fin n, x j = v (Sum.inr j) := fun j => by
          simpa only [LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr] using congr_fun hx (Sum.inr j)
        have hxeq : (fun j => if h : j ∈ X₁ then v (Sum.inr j) else 0) = x := by
          ext j
          by_cases hj : j ∈ X₁
          · simp only [hj, ↓reduceDIte, hxi j]
          · simp only [hj, ↓reduceDIte]
            rw [hxi j]
            symm
            apply hvsupp (Sum.inr j)
            exact fun hA => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hA⟩)
        cases s with
        | inl i =>
          simp only [Sum.elim_inl]
          rw [hxeq]
          simpa only [LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl] using congr_fun hx (Sum.inl i)
        | inr j =>
          simp only [Sum.elim_inr]
          by_cases hj : j ∈ X₁
          · simp only [hj, ↓reduceDIte]
          · simp only [hj, ↓reduceDIte]
            symm
            apply hvsupp (Sum.inr j)
            exact fun hA => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hA⟩)
      right_inv := fun y => by
        ext j
        simp only [Sum.elim_inr, j.property, ↓reduceDIte] }
  rw [e.finrank_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker subM.mulVecLin
  rw [Module.finrank_pi, Fintype.card_coe, Matrix.finrank_range_mulVecLin] at hrn
  dsimp only [subM] at hrn ⊢
  omega

private lemma finrank_dualCode_inf_supportedOn {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) (A : Finset (Fin m ⊕ Fin n)) :
    let Y₁ : Finset (Fin m) := Finset.univ.filter (fun i => Sum.inl i ∈ A)
    let X₁ : Finset (Fin n) := Finset.univ.filter (fun j => Sum.inr j ∈ A)
    Module.finrank F ↥(dualCode M ⊓ supportedOn A) +
      (M.submatrix (fun i : {i // i ∈ Y₁} => i.val) (fun j : {j // j ∈ X₁ᶜ} => j.val)).rank =
      Y₁.card := by
  intro Y₁ X₁
  let subM : Matrix {i // i ∈ Y₁} {j // j ∈ X₁ᶜ} F :=
    M.submatrix (fun i => i.val) (fun j => j.val)
  let e : ↥(dualCode M ⊓ supportedOn A) ≃ₗ[F] ↥subM.transpose.mulVecLin.ker :=
    { toFun := fun v =>
        ⟨fun i => -v.val (Sum.inl i.val), by
          rw [LinearMap.mem_ker]
          rcases v.property.1 with ⟨c, hc⟩
          ext j
          have hci : ∀ i : Fin m, c i = -v.val (Sum.inl i) := fun i => by
            have h1 := congr_fun hc (Sum.inl i)
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Pi.neg_apply] at h1
            linear_combination -h1
          have hsupp_c : ∀ i : Fin m, i ∉ Y₁ → c i = 0 := by
            intro i hi
            rw [hci i]
            have h0 : v.val (Sum.inl i) = 0 := by
              apply v.property.2 (Sum.inl i)
              intro hiA
              exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiA⟩)
            simp only [h0, neg_zero]
          have hMc : (M.transpose.mulVec c) j.val = 0 := by
            have h1 := congr_fun hc (Sum.inr j.val)
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr] at h1
            rw [h1]
            apply v.property.2 (Sum.inr j.val)
            intro hjA
            exact (Finset.mem_compl.mp j.property)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ j.val, hjA⟩)
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            subM, Matrix.submatrix_apply, Pi.zero_apply]
          rw [← hMc]
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          rw [← Finset.sum_subset (Finset.subset_univ Y₁)]
          · rw [Finset.sum_coe_sort Y₁ (fun i => M i j.val * (-v.val (Sum.inl i)))]
            refine Finset.sum_congr rfl fun i _ => by rw [hci i]
          · intro i _ hiY
            simp only [hsupp_c i hiY, mul_zero]⟩
      map_add' := fun _ _ => by ext i; simp only [Submodule.coe_add, Pi.add_apply, neg_add]
      map_smul' := fun _ _ => by
        ext i; simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_neg]
      invFun := fun y =>
        let c : Fin m → F := fun i => if h : i ∈ Y₁ then y.val ⟨i, h⟩ else 0
        ⟨Sum.elim (-c) (M.transpose.mulVec c), by
          refine ⟨⟨c, rfl⟩, ?_⟩
          intro s hs
          cases s with
          | inl i =>
            have hiY : i ∉ Y₁ := fun h => hs (Finset.mem_filter.mp h).2
            simp only [Sum.elim_inl, Pi.neg_apply, c, hiY, ↓reduceDIte, neg_zero]
          | inr j =>
            have hjX : j ∈ X₁ᶜ := by
              rw [Finset.mem_compl, Finset.mem_filter]
              exact fun h => hs h.2
            have hy0 := congr_fun (LinearMap.mem_ker.mp y.property) ⟨j, hjX⟩
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
              subM, Matrix.submatrix_apply, Pi.zero_apply] at hy0
            simp only [Sum.elim_inr, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
            rw [← hy0, ← Finset.sum_subset (Finset.subset_univ Y₁)]
            · rw [← Finset.sum_attach Y₁ (fun i => M i j * c i)]
              change ∑ i ∈ Y₁.attach, M i.val j * c i.val =
                ∑ i : {i // i ∈ Y₁}, M i.val j * y.val i
              rw [← Finset.univ_eq_attach]
              refine Finset.sum_congr rfl fun i _ => by simp only [c, i.property, ↓reduceDIte]
            · intro i _ hiY
              simp only [c, hiY, ↓reduceDIte, mul_zero]⟩
      left_inv := fun v => by
        rcases v with ⟨v, ⟨c, hc⟩, hvsupp⟩
        ext s
        have hci : ∀ i : Fin m, c i = -v (Sum.inl i) := fun i => by
          have h1 := congr_fun hc (Sum.inl i)
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Pi.neg_apply] at h1
          linear_combination -h1
        have hceq : (fun i => if h : i ∈ Y₁ then -v (Sum.inl i) else 0) = c := by
          ext i
          by_cases hi : i ∈ Y₁
          · simp only [hi, ↓reduceDIte, hci i]
          · simp only [hi, ↓reduceDIte]
            rw [hci i]
            have h0 : v (Sum.inl i) = 0 := by
              apply hvsupp (Sum.inl i)
              exact fun hA => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hA⟩)
            simp only [h0, neg_zero]
        cases s with
        | inl i =>
          simp only [Sum.elim_inl, Pi.neg_apply]
          by_cases hi : i ∈ Y₁
          · simp only [hi, ↓reduceDIte, neg_neg]
          · simp only [hi, ↓reduceDIte, neg_zero]
            symm
            apply hvsupp (Sum.inl i)
            exact fun hA => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hA⟩)
        | inr j =>
          simp only [Sum.elim_inr]
          rw [hceq]
          simpa only [LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr] using congr_fun hc (Sum.inr j)
      right_inv := fun y => by
        ext i
        simp only [Sum.elim_inl, Pi.neg_apply, i.property, ↓reduceDIte, neg_neg] }
  rw [e.finrank_eq, ← Matrix.rank_transpose subM]
  have hrn := LinearMap.finrank_range_add_finrank_ker subM.transpose.mulVecLin
  rw [Module.finrank_pi, Fintype.card_coe, Matrix.finrank_range_mulVecLin] at hrn
  omega

private lemma card_sum_filter {m n : ℕ} (A : Finset (Fin m ⊕ Fin n)) :
    (Finset.univ.filter (fun i : Fin m => Sum.inl i ∈ A)).card +
      (Finset.univ.filter (fun j : Fin n => Sum.inr j ∈ A)).card = A.card := by
  let Y₁ := Finset.univ.filter (fun i : Fin m => Sum.inl i ∈ A)
  let X₁ := Finset.univ.filter (fun j : Fin n => Sum.inr j ∈ A)
  have hA : A = Y₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ X₁.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext s
    cases s with
    | inl i => simp [Y₁, X₁]
    | inr j => simp [Y₁, X₁]
  have hdisj : Disjoint (Y₁.map ⟨Sum.inl, Sum.inl_injective⟩)
      (X₁.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hs1 hs2
    rcases hs1 with ⟨i, _, rfl⟩
    rcases hs2 with ⟨j, _, h⟩
    cases h
  conv_rhs => rw [hA]
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/-- **Proposition 2.1 (Systematic Matroid Cut-Rank Identities):** Over every field `F`, the
connectivity `λ_{M_M}(A)` is symmetric, equals the sum of cross-submatrix ranks
`rank(M[Y₂, X₁]) + rank(M[Y₁, X₂])`, and satisfies
`λ_{M_M}(A) + dim(C_{M, A}) + dim((C_M^⊥)_A) = |A|`. -/
theorem matroid_cut_rank_identities {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) (A : Finset (Fin m ⊕ Fin n)) :
    let Y₁ : Finset (Fin m) := Finset.univ.filter (fun i => Sum.inl i ∈ A)
    let X₁ : Finset (Fin n) := Finset.univ.filter (fun j => Sum.inr j ∈ A)
    matroidConnectivity M A = matroidConnectivity M Aᶜ ∧
      matroidConnectivity M A =
        (M.submatrix (fun i : {i // i ∈ Y₁ᶜ} => i.val) (fun j : {j // j ∈ X₁} => j.val)).rank +
        (M.submatrix (fun i : {i // i ∈ Y₁} => i.val) (fun j : {j // j ∈ X₁ᶜ} => j.val)).rank ∧
      matroidConnectivity M A +
        Module.finrank F ↥(primalCode M ⊓ supportedOn A) +
        Module.finrank F ↥(dualCode M ⊓ supportedOn A) = A.card := by
  intro Y₁ X₁
  have hsym : matroidConnectivity M A = matroidConnectivity M Aᶜ := by
    simp only [matroidConnectivity, compl_compl, add_comm]
  have hY₂ : Finset.univ.filter (fun i : Fin m => Sum.inl i ∈ Aᶜ) = Y₁ᶜ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Y₁]
  have hX₂ : Finset.univ.filter (fun j : Fin n => Sum.inr j ∈ Aᶜ) = X₁ᶜ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, X₁]
  have hrA := matroidColRank_eq M A
  dsimp only at hrA
  have hrAc := matroidColRank_eq M Aᶜ
  dsimp only at hrAc
  have hrAc' : matroidColRank M Aᶜ =
      Y₁ᶜ.card +
        (M.submatrix (fun i : {i // i ∈ Y₁} => i.val)
          (fun j : {j // j ∈ X₁ᶜ} => j.val)).rank := by
    rw [hrAc, hY₂]
    congr 1
    exact matrix_submatrix_rank_eq_of_eq M (compl_compl Y₁) hX₂
  have hrU := matroidColRank_univ M
  have hYcard : Y₁.card + Y₁ᶜ.card = m := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hconn : matroidConnectivity M A =
      (M.submatrix (fun i : {i // i ∈ Y₁ᶜ} => i.val) (fun j : {j // j ∈ X₁} => j.val)).rank +
      (M.submatrix (fun i : {i // i ∈ Y₁} => i.val) (fun j : {j // j ∈ X₁ᶜ} => j.val)).rank := by
    dsimp only [matroidConnectivity]
    rw [hrA, hrAc', hrU]
    dsimp only [Y₁, X₁] at hYcard ⊢
    omega
  have hp := finrank_primalCode_inf_supportedOn M A
  dsimp only at hp
  have hd := finrank_dualCode_inf_supportedOn M A
  dsimp only at hd
  have hcard := card_sum_filter A
  have hsum : matroidConnectivity M A +
      Module.finrank F ↥(primalCode M ⊓ supportedOn A) +
      Module.finrank F ↥(dualCode M ⊓ supportedOn A) = A.card := by
    dsimp only [Y₁, X₁] at hconn
    omega
  exact ⟨hsym, hconn, hsum⟩

end Cslib.Circuits.Linear.MatroidGirthLB

end
