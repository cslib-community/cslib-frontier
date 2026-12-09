/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# Symplectic Groups, Iwasawa Simplicity of `PSL_n` and `PSp_{2m}`, and Tits BN-Pairs / Bruhat Cells

Zero-`Real`, zero-`Complex`, and zero-`noncomputable` classical-group and building theory over
arbitrary fields `K` (including characteristic `2`):

1. **Darboux alternating normal form and symplectic groups `Sp_{2m}(K)`:** alternating matrices
   `IsAlternatingMat`, Darboux's normal-form congruence theorem over every field `K`, the
   symplectic group `SympMatGroup m K` on contiguous `Fin (2 * m)` coordinates, symplectic
   transvections `sympTransvec`, Dieudonné's transvection generation and nonzero-vector
   transitivity, Cartan–Liouville `M.det = 1`, exact center `{±1}`, Dickson's finite-field order
   formula, and Dickson's exceptional isomorphism `SympMatGroup 2 (ZMod 2) ≃* Equiv.Perm (Fin 6)`.
2. **Iwasawa's simplicity criterion and projective classical simple groups:** Iwasawa's
   primitive-action simplicity criterion, all-field perfectness of `SL_n(K)` and simplicity of
   `ProjSL n K` for `3 ≤ n` (including Klein's simple group `ProjSL 3 (ZMod 2)` of order `168`),
   and the exact all-field simplicity and perfectness dichotomy for `ProjSp m K` (`2 ≤ m`,
   including `ProjSp 3 (ZMod 2)` of order `1,451,520`).
3. **Bruhat–Tits `(B, N)`-pairs and `GL_n(K)` Schubert cells:** abstract Tits `(B, N)`-pair axioms
   `IsTitsBNPair`, unique double-coset Bruhat decomposition, parabolic subgroup lattice
   order-isomorphism `Set S ≃o {P : Subgroup G // B ≤ P}` (`2 ^ |S|` standard parabolics),
   instantiated on `GL_n(K)` with Weyl group `≃* Equiv.Perm (Fin n)`, unique Schubert normal form
   `g = u * P_π * b`, finite-field cell cardinality `|B| * q ^ inv(π)`, and the Mahonian flag
   Poincaré factorization.

Unlike `Mathlib.LinearAlgebra.SymplecticGroup` (which indexes `2m × 2m` matrices over
`Fin m ⊕ Fin m`), this module works over contiguous `Fin (2 * m)` Darboux coordinates for direct
compatibility with `darbouxNormalMat`, `ProjSp`, and `Sp_4(ZMod 2) ≃* S_6`.

## Main definitions

* `IsAlternatingMat`, `darbouxSympForm`, `darbouxNormalMat`, `sympFormPair`, `IsSympMatrix`,
  `SympMatGroup`, `instFintypeSympMatGroup`, `sympTransvecMat`, `sympTransvec`,
  `sympMatGroup_two_zmod2_mulEquiv_perm6`
* `ProjSL`, `ProjSp`
* `TitsWeylGroup`, `bruhatDoubleCoset`, `IsTitsBNPair`, `titsStandardParabolic`,
  `titsStandardParabolicOrderIso`, `glPermUnit`, `glBorelSubgroup`, `glMonomialSubgroup`
  (with unfolding specification `mem_glBorel_and_glMonomial_iff`),
  `instNormalGlTorusInMonomial`, `glWeylMulEquiv`, `glSimpleReflSet`, `glBruhatCell`,
  `IsSchubertUnitUpper`, `bruhatInvCount`, `instFintypeGlBorelSubgroup`,
  `instFintypeGlBruhatCell`

## Main results

* `darbouxSympForm_and_sympTransvec_basic`: algebraic identities for `darbouxSympForm` and
  `sympTransvec` over commutative rings.
* `darboux_alternating_normal_form`: Darboux's alternating-matrix normal form over every field `K`.
* `sympMatGroup_eq_closure_transvec`: symplectic transvection generation and nonzero-vector
  transitivity.
* `isSympMatrix_det_eq_one`: every symplectic matrix over a field has determinant `1`.
* `mem_center_sympMatGroup_iff`: exact center `{±1}` of `Sp_{2m}(K)` for `1 ≤ m`.
* `sympMatGroup_card`: Dickson's exact finite-field order formula for `Sp_{2m}(F)`.
* `sympMatGroup_two_zmod2_card_and_derived`: order `720`, non-simplicity, and derived subgroup
  `≃* alternatingGroup (Fin 6)` of order `360` for `Sp_4(ZMod 2)`.
* `iwasawa_primitive_simplicity`: Iwasawa's primitive-action simplicity criterion.
* `projSL_isSimpleGroup_all_fields`: perfectness and center of `SL_n(K)` and simplicity of
  `ProjSL n K` for `3 ≤ n`.
* `projSL_finite_card`: finite-field orders of `SL_n(F)`, its center, and `ProjSL n F` (`1 ≤ n`).
* `projSL_three_zmod2_klein_168`: simplicity and order `168` of Klein's group `ProjSL 3 (ZMod 2)`.
* `projSp_isSimpleGroup_all_fields_iff`: complete all-field simplicity and perfectness dichotomy
  for `ProjSp m K` (`2 ≤ m`).
* `projSp_finite_card`: finite-field order relation for `ProjSp m F` (`1 ≤ m`).
* `projSp_three_zmod2_simple_and_card`: simplicity and order `1,451,520` of `ProjSp 3 (ZMod 2)`.
* `titsBNPair_bruhat_existsUnique`: unique double-coset Bruhat decomposition in a Tits
  `(B, N)`-pair.
* `titsStandardParabolic_card_and_rigidity`: carrier, cardinality `2 ^ |S|`, and parabolic-image
  structure `B ⊔ M = P_J` for normal subgroups in a Tits `(B, N)`-pair.
* `gl_isTitsBNPair_and_bruhat`: canonical Weyl-group identification, `IsTitsBNPair`, unique Bruhat
  cell, and `2 ^ (n - 1)` standard parabolics for `GL_n(K)`.
* `gl_schubert_normal_form_existsUnique`: unique Schubert normal form `g = u * P_π * b` on
  `GL_n(K)`.
* `gl_bruhat_cell_card_and_flag_poincare`: finite-field Bruhat cell cardinality `|B| * q ^ inv(π)`
  and Mahonian flag Poincaré factorization.

## References

* G. Darboux, *Sur le problème de Pfaff*, Bull. Sci. Math. Astron. (1882).
* L. E. Dickson, *Linear Groups with an Exposition of the Galois Field Theory*, Teubner (1901).
* K. Iwasawa, *Über die Einfachheit der speziellen projektiven Gruppen*, Proc. Imp. Acad. Tokyo
  (1941).
* J. Dieudonné, *Sur les groupes classiques*, Hermann (1948).
* F. Bruhat, *Sur les représentations induites des groupes de Lie*, Bull. Soc. Math. France
  (1956).
* J. Tits, *Théorème de Bruhat et sous-groupes paraboliques*, C. R. Acad. Sci. Paris (1962).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory.SymplecticPSLAndBruhat

open scoped BigOperators Matrix

universe u v

private lemma fin_ne_of_val_ne {n : ℕ} {a b : Fin n} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

private lemma matrix_eq_smul_one_of_scale {n : ℕ} {K : Type u} [Field K] (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin n) K) (hscale : ∀ u : Fin n → K, u ≠ 0 → ∃ c : K, M *ᵥ u = c • u) :
    ∃ c : K, M = c • 1 := by
  have hbasis : ∀ i : Fin n, ∃ c : K, M *ᵥ Pi.single i 1 = c • Pi.single i 1 := fun i =>
    hscale (Pi.single i (1 : K)) fun h => by
      have h0 := congrFun h i; simp only [Pi.single_eq_same, Pi.zero_apply] at h0
      exact one_ne_zero h0
  choose cvec hcvec using hbasis
  have hceq : ∀ i j : Fin n, cvec i = cvec j := fun i j => by
    by_cases hij : i = j
    · rw [hij]
    · have hne : (Pi.single i (1 : K) : Fin n → K) + Pi.single j 1 ≠ 0 := fun h0 => by
        have h := congrFun h0 i
        simp only [Pi.add_apply, Pi.single_apply, ↓reduceIte, hij, add_zero, Pi.zero_apply] at h
        exact one_ne_zero h
      obtain ⟨c, hc⟩ := hscale ((Pi.single i (1 : K) : Fin n → K) + Pi.single j 1) hne
      rw [Matrix.mulVec_add, hcvec i, hcvec j, smul_add] at hc
      have hi := congrFun hc i; have hj := congrFun hc j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, ↓reduceIte, hij, Ne.symm hij,
        smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hi hj
      rw [hi, hj]
  refine ⟨cvec ⟨0, by omega⟩, Matrix.ext_of_mulVec_single fun j => ?_⟩
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, hcvec j, hceq j ⟨0, by omega⟩]

private lemma det_diagonal_single_ite {n : ℕ} {K : Type u} [CommRing K] (idx : Fin n) (c : K) :
    (Matrix.diagonal fun k : Fin n => if k = idx then c else 1).det = c := by
  rw [Matrix.det_diagonal, Finset.prod_eq_single idx]
  · simp only [↓reduceIte]
  · intro k _ hk; simp only [hk, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### 1. Darboux normal form, `Sp_{2m}(K)`, transvections, center, order, & `Sp_4(𝔽_2) ≃* S_6` -/

/-- A square matrix `Ω` is alternating if its diagonal vanishes and `Ω j i = -Ω i j`. -/
@[expose] def IsAlternatingMat {n : ℕ} {K : Type u} [Ring K]
    (Ω : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i : Fin n, Ω i i = 0) ∧ ∀ i j : Fin n, Ω j i = -Ω i j

/-- Standard `2m × 2m` Darboux symplectic matrix `[[0, I_m], [-I_m, 0]]` over `K`. -/
@[expose] def darbouxSympForm (m : ℕ) (K : Type u) [Ring K] :
    Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
  Matrix.of fun i j =>
    if i.val + m = j.val then 1 else if j.val + m = i.val then -1 else 0

/-- Canonical degenerate Darboux normal-form matrix of rank `2 * r ≤ n`. -/
@[expose] def darbouxNormalMat (n r : ℕ) (K : Type u) [Ring K] :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j =>
    if h : i.val < 2 * r ∧ j.val < 2 * r then
      darbouxSympForm r K ⟨i.val, h.left⟩ ⟨j.val, h.right⟩
    else 0

/-- Standard alternating bilinear pairing `u ⬝ᵥ (darbouxSympForm m K *ᵥ v)` on `Fin (2 * m) → K`. -/
@[expose] def sympFormPair {m : ℕ} {K : Type u} [CommRing K]
    (u v : Fin (2 * m) → K) : K :=
  u ⬝ᵥ (darbouxSympForm m K *ᵥ v)

/-- Symplectic matrix predicate `Mᵀ * darbouxSympForm m K * M = darbouxSympForm m K`. -/
@[expose] def IsSympMatrix {m : ℕ} {K : Type u} [CommRing K]
    (M : Matrix (Fin (2 * m)) (Fin (2 * m)) K) : Prop :=
  M.transpose * darbouxSympForm m K * M = darbouxSympForm m K

private lemma darbouxSympForm_isAlternating (m : ℕ) (K : Type u) [Ring K] :
    IsAlternatingMat (darbouxSympForm m K) := by
  constructor
  · intro i
    simp only [darbouxSympForm, Matrix.of_apply]
    have hlt : i.val < 2 * m := i.isLt
    have hne : i.val + m ≠ i.val := by omega
    simp only [hne, ↓reduceIte]
  · intro i j
    simp only [darbouxSympForm, Matrix.of_apply]
    by_cases h1 : i.val + m = j.val
    · have h2 : j.val + m ≠ i.val := by omega
      simp only [h1, h2, ↓reduceIte]
    · by_cases h2 : j.val + m = i.val
      · simp only [h1, h2, ↓reduceIte, neg_neg]
      · simp only [h1, h2, ↓reduceIte, neg_zero]

private lemma darbouxSympForm_mulVec_apply {m : ℕ} {K : Type u} [CommRing K]
    (u : Fin (2 * m) → K) (i : Fin (2 * m)) :
    (darbouxSympForm m K *ᵥ u) i =
      if h : i.val < m then u ⟨i.val + m, by omega⟩
      else -u ⟨i.val - m, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, darbouxSympForm, Matrix.of_apply]
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i.val + m, by omega⟩]
    · simp only [↓reduceIte, one_mul]
    · intro j _ hne
      have h1 : i.val + m ≠ j.val := fun h => hne (Fin.ext h.symm)
      have h2 : j.val + m ≠ i.val := by omega
      simp only [h1, h2, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single ⟨i.val - m, by omega⟩]
    · have h1 : i.val + m ≠ i.val - m := by omega
      have h2 : i.val - m + m = i.val := by omega
      simp only [h1, h2, ↓reduceIte, neg_one_mul]
    · intro j _ hne
      have h1 : i.val + m ≠ j.val := by omega
      have h2 : j.val + m ≠ i.val := fun h => hne (Fin.ext (by dsimp only; omega))
      simp only [h1, h2, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma darbouxSympForm_mul_self (m : ℕ) (K : Type u) [CommRing K] :
    darbouxSympForm m K * darbouxSympForm m K = -1 := by
  ext i j
  rw [Matrix.mul_apply]
  change (darbouxSympForm m K *ᵥ fun k => darbouxSympForm m K k j) i = (-1 : Matrix _ _ K) i j
  rw [darbouxSympForm_mulVec_apply]
  simp only [Matrix.neg_apply, Matrix.one_apply]
  by_cases hi : i.val < m
  · simp only [hi, ↓reduceDIte, darbouxSympForm, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      have h1 : i.val + m + m ≠ i.val := by omega
      simp only [h1, ↓reduceIte]
    · have h1 : i.val + m + m ≠ j.val := by omega
      have h2 : j.val + m ≠ i.val + m := fun h => hij (Fin.ext (by omega))
      simp only [h1, h2, hij, ↓reduceIte, neg_zero]
  · simp only [hi, ↓reduceDIte, darbouxSympForm, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      have h1 : i.val - m + m = i.val := by omega
      simp only [h1, ↓reduceIte]
    · have h1 : i.val - m + m ≠ j.val := fun h => hij (Fin.ext (by omega))
      have h2 : j.val + m ≠ i.val - m := by omega
      simp only [h1, h2, hij, ↓reduceIte, neg_zero]

private lemma fin_two_mul_sum {m : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin (2 * m) → M) :
    ∑ i : Fin (2 * m), f i =
      ∑ j : Fin m, (f ⟨j.val, by omega⟩ + f ⟨j.val + m, by omega⟩) := by
  have h2m : 2 * m = m + m := Nat.two_mul m
  let e : Fin (m + m) ≃ Fin (2 * m) := finCongr h2m.symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_add, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => congrArg f (Fin.ext ?_)
  simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
  omega

private lemma sympFormPair_eq_sum {m : ℕ} {K : Type u} [CommRing K]
    (u v : Fin (2 * m) → K) :
    sympFormPair u v =
      ∑ j : Fin m, (u ⟨j.val, by omega⟩ * v ⟨j.val + m, by omega⟩ -
        u ⟨j.val + m, by omega⟩ * v ⟨j.val, by omega⟩) := by
  simp only [sympFormPair, dotProduct]
  rw [fin_two_mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [darbouxSympForm_mulVec_apply, darbouxSympForm_mulVec_apply]
  have hj1 : j.val < m := j.isLt
  have hj2 : ¬ j.val + m < m := by omega
  simp only [hj1, hj2, ↓reduceDIte, mul_neg, sub_eq_add_neg]
  have hsub : (⟨j.val + m - m, by omega⟩ : Fin (2 * m)) = ⟨j.val, by omega⟩ :=
    Fin.ext (Nat.add_sub_cancel j.val m)
  rw [hsub]

private lemma sympFormPair_self {m : ℕ} {K : Type u} [CommRing K]
    (u : Fin (2 * m) → K) : sympFormPair u u = 0 := by
  rw [sympFormPair_eq_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  ring

private lemma sympFormPair_antisymm {m : ℕ} {K : Type u} [CommRing K]
    (u v : Fin (2 * m) → K) : sympFormPair u v = -sympFormPair v u := by
  rw [sympFormPair_eq_sum, sympFormPair_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma sympFormPair_add_left {m : ℕ} {K : Type u} [CommRing K]
    (u₁ u₂ v : Fin (2 * m) → K) :
    sympFormPair (u₁ + u₂) v = sympFormPair u₁ v + sympFormPair u₂ v := by
  simp only [sympFormPair, add_dotProduct]

private lemma sympFormPair_add_right {m : ℕ} {K : Type u} [CommRing K]
    (u v₁ v₂ : Fin (2 * m) → K) :
    sympFormPair u (v₁ + v₂) = sympFormPair u v₁ + sympFormPair u v₂ := by
  simp only [sympFormPair, Matrix.mulVec_add, dotProduct_add]

private lemma sympFormPair_smul_left {m : ℕ} {K : Type u} [CommRing K]
    (c : K) (u v : Fin (2 * m) → K) :
    sympFormPair (c • u) v = c * sympFormPair u v := by
  simp only [sympFormPair, smul_dotProduct, smul_eq_mul]

private lemma sympFormPair_smul_right {m : ℕ} {K : Type u} [CommRing K]
    (c : K) (u v : Fin (2 * m) → K) :
    sympFormPair u (c • v) = c * sympFormPair u v := by
  simp only [sympFormPair, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

private lemma sympFormPair_sub_right {m : ℕ} {K : Type u} [CommRing K]
    (u v₁ v₂ : Fin (2 * m) → K) :
    sympFormPair u (v₁ - v₂) = sympFormPair u v₁ - sympFormPair u v₂ := by
  rw [sub_eq_add_neg, sympFormPair_add_right, ← neg_one_smul K v₂, sympFormPair_smul_right]
  ring

private lemma sympFormPair_mulVec {m : ℕ} {K : Type u} [CommRing K]
    {M : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (hM : IsSympMatrix M)
    (u v : Fin (2 * m) → K) :
    sympFormPair (M *ᵥ u) (M *ᵥ v) = sympFormPair u v := by
  simp only [sympFormPair, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, Matrix.mulVec_mulVec]
  rw [← Matrix.mul_assoc M.transpose, hM]

private def darbouxSwapPerm (m : ℕ) : Equiv.Perm (Fin (2 * m)) where
  toFun i := if h : i.val < m then ⟨i.val + m, by omega⟩ else ⟨i.val - m, by omega⟩
  invFun i := if h : i.val < m then ⟨i.val + m, by omega⟩ else ⟨i.val - m, by omega⟩
  left_inv i := by
    ext
    dsimp only
    by_cases h1 : i.val < m
    · have h2 : ¬ i.val + m < m := by omega
      simp only [h1, h2, ↓reduceDIte]
      omega
    · have h2 : i.val - m < m := by omega
      simp only [h1, h2, ↓reduceDIte]
      omega
  right_inv i := by
    ext
    dsimp only
    by_cases h1 : i.val < m
    · have h2 : ¬ i.val + m < m := by omega
      simp only [h1, h2, ↓reduceDIte]
      omega
    · have h2 : i.val - m < m := by omega
      simp only [h1, h2, ↓reduceDIte]
      omega

private lemma darbouxSwapPerm_eq_prod_swaps (m : ℕ) :
    darbouxSwapPerm m =
      ((List.finRange m).map fun k : Fin m =>
        Equiv.swap (⟨k.val, by omega⟩ : Fin (2 * m)) ⟨k.val + m, by omega⟩).prod := by
  suffices h : ∀ r (hr : r ≤ m) (x : Fin (2 * m)),
      (((List.finRange r).map fun k : Fin r =>
        Equiv.swap (⟨k.val, by omega⟩ : Fin (2 * m)) ⟨k.val + m, by omega⟩).prod) x =
      if h1 : x.val < r then ⟨x.val + m, by omega⟩
      else if h2 : m ≤ x.val ∧ x.val < m + r then ⟨x.val - m, by omega⟩
      else x by
    ext x
    have hx := h m le_rfl x
    simp only [darbouxSwapPerm, Equiv.coe_fn_mk]
    rw [hx]
    by_cases h1 : x.val < m
    · simp only [h1, ↓reduceDIte]
    · have h2 : m ≤ x.val ∧ x.val < m + m := by omega
      simp only [h1, h2, and_self, ↓reduceDIte]
  intro r
  induction r with
  | zero =>
    intro _ x
    simp only [List.finRange_zero, List.map_nil, List.prod_nil, Equiv.Perm.coe_one, id_eq]
    have h1 : ¬ x.val < 0 := Nat.not_lt_zero _
    have h2 : ¬ (m ≤ x.val ∧ x.val < m + 0) := by omega
    simp only [h1, h2, ↓reduceDIte]
  | succ r ih =>
    intro hr x
    rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, Equiv.Perm.mul_apply]
    have hprev :
        ((List.finRange r).map (fun k : Fin r =>
          Equiv.swap (⟨k.val, by omega⟩ : Fin (2 * m)) ⟨k.val + m, by omega⟩)) =
        ((List.finRange r).map Fin.castSucc).map (fun k : Fin (r + 1) =>
          Equiv.swap (⟨k.val, by omega⟩ : Fin (2 * m)) ⟨k.val + m, by omega⟩) := by
      rw [List.map_map]
      rfl
    rw [← hprev, ih (Nat.le_of_succ_le hr)]
    set a : Fin (2 * m) := ⟨r, by omega⟩
    set b : Fin (2 * m) := ⟨r + m, by omega⟩
    have hsw : Equiv.swap (⟨(Fin.last r).val, by omega⟩ : Fin (2 * m))
        ⟨(Fin.last r).val + m, by omega⟩ = Equiv.swap a b := rfl
    rw [hsw]
    set y : Fin (2 * m) := Equiv.swap a b x
    by_cases hxa : x = a
    · subst hxa
      have hy : y = b := Equiv.swap_apply_left a b
      rw [hy]
      have h1 : ¬ b.val < r := by simp only [b]; omega
      have h2 : ¬ (m ≤ b.val ∧ b.val < m + r) := by simp only [b]; omega
      have h3 : a.val < r + 1 := by simp only [a]; omega
      simp only [h1, h2, h3, ↓reduceDIte]
      rfl
    · by_cases hxb : x = b
      · subst hxb
        have hy : y = a := Equiv.swap_apply_right a b
        rw [hy]
        have h1 : ¬ a.val < r := by simp only [a]; omega
        have h2 : ¬ (m ≤ a.val ∧ a.val < m + r) := by simp only [a]; omega
        have h3 : ¬ b.val < r + 1 := by simp only [b]; omega
        have h4 : m ≤ b.val ∧ b.val < m + (r + 1) := by simp only [b]; omega
        simp only [h1, h2, h3, h4, and_self, ↓reduceDIte]
        exact Fin.ext (by simp only [a, b]; omega)
      · have hy : y = x := Equiv.swap_apply_of_ne_of_ne hxa hxb
        rw [hy]
        have hne1 : x.val ≠ r := fun h => hxa (Fin.ext h)
        have hne2 : x.val ≠ r + m := fun h => hxb (Fin.ext h)
        by_cases h1 : x.val < r
        · have h1' : x.val < r + 1 := by omega
          simp only [h1, h1', ↓reduceDIte]
        · have h1' : ¬ x.val < r + 1 := by omega
          by_cases h2 : m ≤ x.val ∧ x.val < m + r
          · have h2' : m ≤ x.val ∧ x.val < m + (r + 1) := by omega
            simp only [h1, h1', h2, h2', ↓reduceDIte]
          · have h2' : ¬ (m ≤ x.val ∧ x.val < m + (r + 1)) := by omega
            simp only [h1, h1', h2, h2', ↓reduceDIte]

private lemma sign_darbouxSwapPerm (m : ℕ) :
    Equiv.Perm.sign (darbouxSwapPerm m) = (-1 : ℤˣ) ^ m := by
  rw [darbouxSwapPerm_eq_prod_swaps, Equiv.Perm.sign_prod_list_swap]
  · simp only [List.length_map, List.length_finRange]
  · intro g hg
    rw [List.mem_map] at hg
    obtain ⟨k, _, rfl⟩ := hg
    exact ⟨⟨k.val, by omega⟩, ⟨k.val + m, by omega⟩, fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega, rfl⟩

private lemma darbouxSympForm_det (m : ℕ) (K : Type u) [CommRing K] :
    (darbouxSympForm m K).det = 1 := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (darbouxSwapPerm m)]
  · rw [sign_darbouxSwapPerm]
    have hprod : ∏ i : Fin (2 * m), darbouxSympForm m K (darbouxSwapPerm m i) i = (-1 : K) ^ m := by
      have h2m : 2 * m = m + m := Nat.two_mul m
      let e : Fin (m + m) ≃ Fin (2 * m) := finCongr h2m.symm
      rw [← Equiv.prod_comp e, Fin.prod_univ_add]
      have h1 : ∏ j : Fin m, darbouxSympForm m K (darbouxSwapPerm m (e (Fin.castAdd m j)))
          (e (Fin.castAdd m j)) = (-1 : K) ^ m := by
        have hconst : ∀ j : Fin m, darbouxSympForm m K (darbouxSwapPerm m (e (Fin.castAdd m j)))
            (e (Fin.castAdd m j)) = (-1 : K) := by
          intro j
          simp only [e, finCongr_apply, darbouxSwapPerm, Equiv.coe_fn_mk, darbouxSympForm,
            Matrix.of_apply, Fin.val_cast, Fin.val_castAdd, j.isLt, ↓reduceDIte]
          have ha : j.val + m + m ≠ j.val := by omega
          simp only [ha, ↓reduceIte]
        simp only [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h2 : ∏ j : Fin m, darbouxSympForm m K (darbouxSwapPerm m (e (Fin.natAdd m j)))
          (e (Fin.natAdd m j)) = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        simp only [e, finCongr_apply, darbouxSwapPerm, Equiv.coe_fn_mk, darbouxSympForm,
          Matrix.of_apply, Fin.val_cast, Fin.val_natAdd]
        have ha : ¬ m + j.val < m := by omega
        simp only [ha, ↓reduceDIte]
        have hb : m + j.val - m + m = m + j.val := by omega
        simp only [hb, ↓reduceIte]
      rw [h1, h2, mul_one]
    rw [hprod, Units.smul_def, zsmul_eq_mul]
    push_cast
    rw [← mul_pow]
    norm_num
  · intro σ _ hne
    have hex : ∃ i : Fin (2 * m), σ i ≠ darbouxSwapPerm m i := by
      by_contra h
      push Not at h
      exact hne (Equiv.ext h)
    obtain ⟨i, hi⟩ := hex
    have hzero : darbouxSympForm m K (σ i) i = 0 := by
      simp only [darbouxSympForm, Matrix.of_apply]
      have h1 : (σ i).val + m ≠ i.val := by
        intro heq
        apply hi
        ext
        simp only [darbouxSwapPerm, Equiv.coe_fn_mk]
        have hlt : ¬ i.val < m := by omega
        simp only [hlt, ↓reduceDIte]
        omega
      have h2 : i.val + m ≠ (σ i).val := by
        intro heq
        apply hi
        ext
        simp only [darbouxSwapPerm, Equiv.coe_fn_mk]
        have hlt : i.val < m := by omega
        simp only [hlt, ↓reduceDIte]
        omega
      simp only [h1, h2, ↓reduceIte]
    rw [Finset.prod_eq_zero (f := fun j : Fin (2 * m) => darbouxSympForm m K (σ j) j)
      (Finset.mem_univ i) hzero, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Symplectic group `Sp_{2m}(K) := {g : GL_{2m}(K) | IsSympMatrix g.val}`. -/
def SympMatGroup (m : ℕ) (K : Type u) [CommRing K] :
    Subgroup (Matrix.GeneralLinearGroup (Fin (2 * m)) K) where
  carrier := {g | IsSympMatrix g.val}
  one_mem' := by
    change (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) K).transpose *
      darbouxSympForm m K * 1 = darbouxSympForm m K
    simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  mul_mem' {a b} ha hb := by
    change (a.val * b.val).transpose * darbouxSympForm m K * (a.val * b.val) = darbouxSympForm m K
    calc
      (a.val * b.val).transpose * darbouxSympForm m K * (a.val * b.val)
          = b.val.transpose * (a.val.transpose * darbouxSympForm m K * a.val) * b.val := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = b.val.transpose * darbouxSympForm m K * b.val := by rw [ha]
      _ = darbouxSympForm m K := hb
  inv_mem' {a} ha := by
    change (a⁻¹ : Matrix.GeneralLinearGroup (Fin (2 * m)) K).val.transpose *
      darbouxSympForm m K * (a⁻¹ : Matrix.GeneralLinearGroup (Fin (2 * m)) K).val =
      darbouxSympForm m K
    have h2 : a.val * (a⁻¹ : Matrix.GeneralLinearGroup (Fin (2 * m)) K).val = 1 := a.val_inv
    have h3 : (a⁻¹ : Matrix.GeneralLinearGroup (Fin (2 * m)) K).val.transpose *
        a.val.transpose = 1 := by
      rw [← Matrix.transpose_mul, h2, Matrix.transpose_one]
    calc
      (a⁻¹).val.transpose * darbouxSympForm m K * (a⁻¹).val
          = (a⁻¹).val.transpose * (a.val.transpose * darbouxSympForm m K * a.val) * (a⁻¹).val := by
            rw [ha]
      _ = ((a⁻¹).val.transpose * a.val.transpose) * darbouxSympForm m K * (a.val * (a⁻¹).val) := by
            simp only [Matrix.mul_assoc]
      _ = darbouxSympForm m K := by
            rw [h3, h2, Matrix.one_mul, Matrix.mul_one]

/-- Computable unit constructor for any symplectic matrix using `-J * Mᵀ * J`. -/
private def sympMatrixToUnit {m : ℕ} {K : Type u} [CommRing K]
    (M : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (hM : IsSympMatrix M) :
    Matrix.GeneralLinearGroup (Fin (2 * m)) K :=
  have hinv_left : (-darbouxSympForm m K * M.transpose * darbouxSympForm m K) * M = 1 := by
    calc
      (-darbouxSympForm m K * M.transpose * darbouxSympForm m K) * M
          = -(darbouxSympForm m K * (M.transpose * darbouxSympForm m K * M)) := by
            simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(darbouxSympForm m K * darbouxSympForm m K) := by rw [hM]
      _ = 1 := by rw [darbouxSympForm_mul_self, neg_neg]
  { val := M
    inv := -darbouxSympForm m K * M.transpose * darbouxSympForm m K
    val_inv := mul_eq_one_comm.mp hinv_left
    inv_val := hinv_left }

/-- Explicit computable `Fintype` instance on `SympMatGroup m F`. -/
instance instFintypeSympMatGroup (m : ℕ) (F : Type u) [CommRing F] [Fintype F] [DecidableEq F] :
    Fintype (SympMatGroup m F) :=
  letI : DecidablePred (IsSympMatrix (m := m) (K := F)) :=
    fun M => inferInstanceAs (Decidable (_ = _))
  Fintype.ofEquiv {M : Matrix (Fin (2 * m)) (Fin (2 * m)) F // IsSympMatrix M}
    { toFun := fun M =>
        ⟨{ val := M.val
           inv := -darbouxSympForm m F * M.val.transpose * darbouxSympForm m F
           val_inv := by
             have hinv_left :
                 (-darbouxSympForm m F * M.val.transpose * darbouxSympForm m F) * M.val = 1 := by
               calc
                 (-darbouxSympForm m F * M.val.transpose * darbouxSympForm m F) * M.val
                     = -(darbouxSympForm m F *
                         (M.val.transpose * darbouxSympForm m F * M.val)) := by
                       simp only [Matrix.neg_mul, Matrix.mul_assoc]
                 _ = -(darbouxSympForm m F * darbouxSympForm m F) := by rw [M.property]
                 _ = 1 := by rw [darbouxSympForm_mul_self, neg_neg]
             exact mul_eq_one_comm.mp hinv_left
           inv_val := by
             calc
               (-darbouxSympForm m F * M.val.transpose * darbouxSympForm m F) * M.val
                   = -(darbouxSympForm m F *
                       (M.val.transpose * darbouxSympForm m F * M.val)) := by
                     simp only [Matrix.neg_mul, Matrix.mul_assoc]
               _ = -(darbouxSympForm m F * darbouxSympForm m F) := by rw [M.property]
               _ = 1 := by rw [darbouxSympForm_mul_self, neg_neg] },
         by exact M.property⟩
      invFun := fun g => ⟨g.val.val, by exact g.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Units.ext rfl) }

/-- Underlying matrix of a symplectic transvection `x ↦ x + (c * sympFormPair x u) • u`. -/
@[expose] def sympTransvecMat {m : ℕ} {K : Type u} [CommRing K]
    (u : Fin (2 * m) → K) (c : K) : Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
  1 + Matrix.of fun i j => c * u i * (darbouxSympForm m K *ᵥ u) j

private lemma sympTransvecMat_mulVec {m : ℕ} {K : Type u} [CommRing K]
    (u x : Fin (2 * m) → K) (c : K) :
    sympTransvecMat u c *ᵥ x = x + (c * sympFormPair x u) • u := by
  rw [sympTransvecMat, Matrix.add_mulVec, Matrix.one_mulVec]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.of_apply,
    sympFormPair]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma sympTransvecMat_mul_same {m : ℕ} {K : Type u} [CommRing K]
    (u : Fin (2 * m) → K) (c d : K) :
    sympTransvecMat u c * sympTransvecMat u d = sympTransvecMat u (c + d) := by
  rw [sympTransvecMat, sympTransvecMat, sympTransvecMat, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
  have hzero : ∑ k : Fin (2 * m),
      c * u i * (darbouxSympForm m K *ᵥ u) k * (d * u k * (darbouxSympForm m K *ᵥ u) j) = 0 := by
    have hfac : ∑ k : Fin (2 * m),
        c * u i * (darbouxSympForm m K *ᵥ u) k * (d * u k * (darbouxSympForm m K *ᵥ u) j) =
        (c * d * u i * (darbouxSympForm m K *ᵥ u) j) * sympFormPair u u := by
      simp only [sympFormPair, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hfac, sympFormPair_self, mul_zero]
  rw [hzero]
  ring

private lemma sympTransvecMat_zero {m : ℕ} {K : Type u} [CommRing K]
    (u : Fin (2 * m) → K) : sympTransvecMat u 0 = 1 := by
  ext i j
  simp only [sympTransvecMat, Matrix.add_apply, Matrix.of_apply, zero_mul, add_zero]

private lemma sympTransvecMat_isSymp {m : ℕ} {K : Type u} [CommRing K]
    (u : Fin (2 * m) → K) (c : K) : IsSympMatrix (sympTransvecMat u c) := by
  unfold IsSympMatrix
  set R : Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
    Matrix.of fun i j => c * u i * (darbouxSympForm m K *ᵥ u) j
  have h1 : sympTransvecMat u c = 1 + R := rfl
  rw [h1, Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.one_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_one, Matrix.mul_one]
  have hRJ : R.transpose * darbouxSympForm m K =
      -(darbouxSympForm m K * R) := by
    ext i j
    simp only [R, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
    have hJuj : (darbouxSympForm m K *ᵥ u) j = ∑ k : Fin (2 * m), darbouxSympForm m K j k * u k :=
      rfl
    have hJui : (darbouxSympForm m K *ᵥ u) i = ∑ k : Fin (2 * m), darbouxSympForm m K i k * u k :=
      rfl
    have hL : ∑ k : Fin (2 * m), c * u k * (darbouxSympForm m K *ᵥ u) i * darbouxSympForm m K k j =
        -(c * (darbouxSympForm m K *ᵥ u) i * (darbouxSympForm m K *ᵥ u) j) := by
      rw [hJuj, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(darbouxSympForm_isAlternating m K).right j k]
      ring
    have hR : ∑ k : Fin (2 * m),
        darbouxSympForm m K i k * (c * u k * (darbouxSympForm m K *ᵥ u) j) =
        c * (darbouxSympForm m K *ᵥ u) i * (darbouxSympForm m K *ᵥ u) j := by
      rw [hJui, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hL, hR]
  have hRJR : R.transpose * darbouxSympForm m K * R = 0 := by
    ext i j
    rw [hRJ, Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply]
    have hmul : ∑ k : Fin (2 * m), (darbouxSympForm m K * R) i k * R k j = 0 := by
      have hterm : ∀ k : Fin (2 * m), (darbouxSympForm m K * R) i k =
          c * (darbouxSympForm m K *ᵥ u) i * (darbouxSympForm m K *ᵥ u) k := by
        intro k
        simp only [R, Matrix.mul_apply, Matrix.of_apply]
        have hJui : (darbouxSympForm m K *ᵥ u) i =
            ∑ l : Fin (2 * m), darbouxSympForm m K i l * u l := rfl
        rw [hJui, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
      simp_rw [hterm]
      have hfac : ∑ k : Fin (2 * m),
          c * (darbouxSympForm m K *ᵥ u) i * (darbouxSympForm m K *ᵥ u) k *
            R k j =
          (c * c * (darbouxSympForm m K *ᵥ u) i * (darbouxSympForm m K *ᵥ u) j) *
            sympFormPair u u := by
        simp only [R, Matrix.of_apply, sympFormPair, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hfac, sympFormPair_self, mul_zero]
    rw [hmul, neg_zero]
    rfl
  rw [hRJR, hRJ]
  abel

private lemma sympTransvecMat_det {m : ℕ} {K : Type u} [CommRing K]
    (u : Fin (2 * m) → K) (c : K) : (sympTransvecMat u c).det = 1 := by
  have heq : sympTransvecMat u c =
      1 + Matrix.replicateCol Unit (c • u) *
        Matrix.replicateRow Unit (darbouxSympForm m K *ᵥ u) := by
    ext i j
    simp only [sympTransvecMat, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply,
      Fintype.univ_punit, Finset.sum_singleton, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq, Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hdot : (darbouxSympForm m K *ᵥ u) ⬝ᵥ (c • u) = c * sympFormPair u u := by
    rw [dotProduct_comm]
    exact sympFormPair_smul_left c u u
  rw [hdot, sympFormPair_self, mul_zero, add_zero]

/-- Computable symplectic transvection `τ_{u, c} : SympMatGroup m K`. -/
def sympTransvec {m : ℕ} {K : Type u} [CommRing K]
    (u : Fin (2 * m) → K) (c : K) : SympMatGroup m K :=
  ⟨{ val := sympTransvecMat u c
     inv := sympTransvecMat u (-c)
     val_inv := by rw [sympTransvecMat_mul_same, add_neg_cancel, sympTransvecMat_zero]
     inv_val := by rw [sympTransvecMat_mul_same, neg_add_cancel, sympTransvecMat_zero] },
   sympTransvecMat_isSymp u c⟩

/-- Basic algebraic laws of `SympMatGroup`, `darbouxSympForm`, and `sympTransvec`. -/
theorem darbouxSympForm_and_sympTransvec_basic (m : ℕ) (K : Type u) [CommRing K] :
    (∀ h : Matrix.GeneralLinearGroup (Fin (2 * m)) K,
        h ∈ SympMatGroup m K ↔ IsSympMatrix h.val) ∧
      IsAlternatingMat (darbouxSympForm m K) ∧
      darbouxSympForm m K * darbouxSympForm m K = -1 ∧
      (darbouxSympForm m K).det = 1 ∧
      (∀ (u : Fin (2 * m) → K) (c : K),
        (sympTransvec u c).val.val = sympTransvecMat u c) ∧
      (∀ (u x : Fin (2 * m) → K) (c : K),
        sympTransvecMat u c *ᵥ x = x + (c * sympFormPair x u) • u) ∧
      (∀ (u : Fin (2 * m) → K) (c : K),
        (sympTransvecMat u c).det = 1) ∧
      (∀ (u : Fin (2 * m) → K) (c d : K),
        sympTransvec u (c + d) = sympTransvec u c * sympTransvec u d) ∧
      (∀ (g : SympMatGroup m K) (u : Fin (2 * m) → K) (c : K),
        g * sympTransvec u c * g⁻¹ = sympTransvec (g.val.val *ᵥ u) c) := by
  refine ⟨fun _ => Iff.rfl, darbouxSympForm_isAlternating m K, darbouxSympForm_mul_self m K,
    darbouxSympForm_det m K, fun _ _ => rfl, fun u x c => sympTransvecMat_mulVec u x c,
    fun u c => sympTransvecMat_det u c, ?_, ?_⟩
  · intro u c d
    apply Subtype.ext
    apply Units.ext
    exact (sympTransvecMat_mul_same u c d).symm
  · intro g u c
    rw [mul_inv_eq_iff_eq_mul]
    apply Subtype.ext
    apply Units.ext
    change g.val.val * sympTransvecMat u c = sympTransvecMat (g.val.val *ᵥ u) c * g.val.val
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sympTransvecMat_mulVec,
      sympTransvecMat_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, sympFormPair_mulVec g.property]

private lemma alternating_quad_eq_zero {n : ℕ} {K : Type u} [CommRing K]
    {Ω : Matrix (Fin n) (Fin n) K} (hΩ : IsAlternatingMat Ω) (v : Fin n → K) :
    ∑ i : Fin n, ∑ j : Fin n, v i * Ω i j * v j = 0 := by
  induction n with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ]
    rw [Finset.sum_add_distrib]
    have hdiag : v 0 * Ω 0 0 * v 0 = 0 := by rw [hΩ.left 0, mul_zero, zero_mul]
    have hsub : IsAlternatingMat (Matrix.of fun i j : Fin n => Ω i.succ j.succ) :=
      ⟨fun i => hΩ.left i.succ, fun i j => hΩ.right i.succ j.succ⟩
    have hrest : ∑ i : Fin n, ∑ j : Fin n, v i.succ * Ω i.succ j.succ * v j.succ = 0 :=
      ih hsub (fun i => v i.succ)
    have hcross : ∑ j : Fin n, v 0 * Ω 0 j.succ * v j.succ +
        ∑ i : Fin n, v i.succ * Ω i.succ 0 * v 0 = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hΩ.right 0 i.succ]
      ring
    rw [hdiag, zero_add, hrest, add_zero, hcross]

private lemma isAlternatingMat_congr {n : ℕ} {K : Type u} [CommRing K]
    {Ω : Matrix (Fin n) (Fin n) K} (hΩ : IsAlternatingMat Ω)
    (P : Matrix (Fin n) (Fin n) K) :
    IsAlternatingMat (P.transpose * Ω * P) := by
  constructor
  · intro i
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hrew : ∑ k : Fin n, (∑ l : Fin n, P l i * Ω l k) * P k i =
        ∑ l : Fin n, ∑ k : Fin n, P l i * Ω l k * P k i := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    rw [hrew]
    exact alternating_quad_eq_zero hΩ (fun l => P l i)
  · intro i j
    have hΩt : Ω.transpose = -Ω := by ext a b; exact hΩ.right a b
    have ht : (P.transpose * Ω * P).transpose = -(P.transpose * Ω * P) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hΩt,
        Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    exact congrFun (congrFun ht i) j

private def permMatrixUnit {n : ℕ} (K : Type u) [CommRing K]
    (π : Equiv.Perm (Fin n)) : Matrix.GeneralLinearGroup (Fin n) K where
  val := Matrix.of fun i j => if i = π j then 1 else 0
  inv := Matrix.of fun i j => if i = π⁻¹ j then 1 else 0
  val_inv := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (π⁻¹ i)]
    · have h1 : π (π⁻¹ i) = i := π.apply_symm_apply i
      have h2 : π⁻¹ i = π⁻¹ j ↔ i = j := π.symm.injective.eq_iff
      simp only [h1, h2, ↓reduceIte, one_mul]
    · intro k _ hk
      have hne : i ≠ π k := fun h => hk (by rw [h]; exact (π.symm_apply_apply k).symm)
      simp only [hne, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  inv_val := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (π i)]
    · have h1 : π⁻¹ (π i) = i := π.symm_apply_apply i
      have h2 : π i = π j ↔ i = j := π.injective.eq_iff
      simp only [h1, h2, ↓reduceIte, one_mul]
    · intro k _ hk
      have hne : i ≠ π⁻¹ k := fun h => hk (by rw [h]; exact (π.apply_symm_apply k).symm)
      simp only [hne, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma permMatrixUnit_congr_apply {n : ℕ} {K : Type u} [CommRing K]
    (π : Equiv.Perm (Fin n)) (Ω : Matrix (Fin n) (Fin n) K) (a b : Fin n) :
    ((permMatrixUnit K π).val.transpose * Ω * (permMatrixUnit K π).val) a b = Ω (π a) (π b) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permMatrixUnit, Matrix.of_apply]
  rw [Finset.sum_eq_single (π b)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (π a)]
    · simp only [↓reduceIte, one_mul]
    · intro k _ hk
      simp only [hk, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    simp only [hk, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma fin_sum_shift_two {n : ℕ} {M : Type*} [AddCommMonoid M] (hn : 2 ≤ n)
    (f : Fin n → M) (h0 : f ⟨0, by omega⟩ = 0) (h1 : f ⟨1, by omega⟩ = 0) :
    ∑ k : Fin n, f k = ∑ k : Fin (n - 2), f ⟨k.val + 2, by omega⟩ := by
  have heq : 2 + (n - 2) = n := by omega
  let e : Fin (2 + (n - 2)) ≃ Fin n := finCongr heq
  rw [← Equiv.sum_comp e, Fin.sum_univ_add, Fin.sum_univ_two]
  have hf0 : f (e (Fin.castAdd (n - 2) 0)) = 0 := h0
  have hf1 : f (e (Fin.castAdd (n - 2) 1)) = 0 := h1
  rw [hf0, hf1, zero_add, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact Fin.ext (by simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega)

private def darbouxReorderTo (n r' : ℕ) (hr : 2 * (r' + 1) ≤ n) (a : Fin n) : Fin n :=
  if h0 : a.val = 0 then ⟨0, by omega⟩
  else if h1 : a.val < r' + 1 then ⟨a.val + 1, by omega⟩
  else if h2 : a.val = r' + 1 then ⟨1, by omega⟩
  else if h3 : a.val < 2 * (r' + 1) then ⟨a.val, by omega⟩
  else a

private def darbouxReorderInv (n r' : ℕ) (hr : 2 * (r' + 1) ≤ n) (b : Fin n) : Fin n :=
  if h0 : b.val = 0 then ⟨0, by omega⟩
  else if h1 : b.val = 1 then ⟨r' + 1, by omega⟩
  else if h2 : b.val < r' + 2 then ⟨b.val - 1, by omega⟩
  else if h3 : b.val < 2 * (r' + 1) then ⟨b.val, by omega⟩
  else b

private def darbouxReorderPerm (n r' : ℕ) (hr : 2 * (r' + 1) ≤ n) : Equiv.Perm (Fin n) where
  toFun := darbouxReorderTo n r' hr
  invFun := darbouxReorderInv n r' hr
  left_inv a := by
    ext
    by_cases h0 : a.val = 0
    · have ht : darbouxReorderTo n r' hr a = ⟨0, by omega⟩ := by
        simp only [darbouxReorderTo, h0, ↓reduceDIte]
      rw [ht]; simp only [darbouxReorderInv, ↓reduceDIte]; exact h0.symm
    · by_cases h1 : a.val < r' + 1
      · have ht : darbouxReorderTo n r' hr a = ⟨a.val + 1, by omega⟩ := by
          simp only [darbouxReorderTo, h0, h1, ↓reduceDIte]
        rw [ht]
        have h2 : a.val + 1 ≠ 0 := by omega
        have h3 : a.val + 1 ≠ 1 := by omega
        have h4 : a.val + 1 < r' + 2 := by omega
        simp only [darbouxReorderInv, h2, h3, h4, ↓reduceDIte]
        omega
      · by_cases h2 : a.val = r' + 1
        · have ht : darbouxReorderTo n r' hr a = ⟨1, by omega⟩ := by
            unfold darbouxReorderTo
            rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1),
              dite_eq_left_of_eq_true (eq_true h2)]
          rw [ht]
          have h3 : (1 : ℕ) ≠ 0 := by omega
          unfold darbouxReorderInv
          rw [dite_eq_right_of_eq_false (eq_false h3), dite_eq_left_of_eq_true (eq_true rfl)]
          exact h2.symm
        · have ht : darbouxReorderTo n r' hr a = a := by
            unfold darbouxReorderTo
            rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1),
              dite_eq_right_of_eq_false (eq_false h2)]
            by_cases h3 : a.val < 2 * (r' + 1)
            · rw [dite_eq_left_of_eq_true (eq_true h3)]
            · rw [dite_eq_right_of_eq_false (eq_false h3)]
          rw [ht]
          have h4 : a.val ≠ 1 := by omega
          have h5 : ¬ a.val < r' + 2 := by omega
          unfold darbouxReorderInv
          rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h4),
            dite_eq_right_of_eq_false (eq_false h5)]
          by_cases h3 : a.val < 2 * (r' + 1)
          · rw [dite_eq_left_of_eq_true (eq_true h3)]
          · rw [dite_eq_right_of_eq_false (eq_false h3)]
  right_inv b := by
    ext
    by_cases h0 : b.val = 0
    · have hi : darbouxReorderInv n r' hr b = ⟨0, by omega⟩ := by
        simp only [darbouxReorderInv, h0, ↓reduceDIte]
      rw [hi]; simp only [darbouxReorderTo, ↓reduceDIte]; exact h0.symm
    · by_cases h1 : b.val = 1
      · have hi : darbouxReorderInv n r' hr b = ⟨r' + 1, by omega⟩ := by
          unfold darbouxReorderInv
          rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left_of_eq_true (eq_true h1)]
        rw [hi]
        have h2 : r' + 1 ≠ 0 := by omega
        have h3 : ¬ r' + 1 < r' + 1 := by omega
        unfold darbouxReorderTo
        rw [dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false h3),
          dite_eq_left_of_eq_true (eq_true rfl)]
        exact h1.symm
      · by_cases h2 : b.val < r' + 2
        · have hi : darbouxReorderInv n r' hr b = ⟨b.val - 1, by omega⟩ := by
            unfold darbouxReorderInv
            rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1),
              dite_eq_left_of_eq_true (eq_true h2)]
          rw [hi]
          have h3 : b.val - 1 ≠ 0 := by omega
          have h4 : b.val - 1 < r' + 1 := by omega
          simp only [darbouxReorderTo, h3, h4, ↓reduceDIte]
          omega
        · have hi : darbouxReorderInv n r' hr b = b := by
            unfold darbouxReorderInv
            rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1),
              dite_eq_right_of_eq_false (eq_false h2)]
            by_cases h3 : b.val < 2 * (r' + 1)
            · rw [dite_eq_left_of_eq_true (eq_true h3)]
            · rw [dite_eq_right_of_eq_false (eq_false h3)]
          rw [hi]
          have h4 : ¬ b.val < r' + 1 := by omega
          have h5 : b.val ≠ r' + 1 := by omega
          unfold darbouxReorderTo
          rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h4),
            dite_eq_right_of_eq_false (eq_false h5)]
          by_cases h3 : b.val < 2 * (r' + 1)
          · rw [dite_eq_left_of_eq_true (eq_true h3)]
          · rw [dite_eq_right_of_eq_false (eq_false h3)]

private lemma darboux_exists_congr {K : Type u} [Field K] :
    ∀ (n : ℕ) (Ω : Matrix (Fin n) (Fin n) K), IsAlternatingMat Ω →
      ∃ (r : ℕ) (P : Matrix.GeneralLinearGroup (Fin n) K),
        2 * r ≤ n ∧ P.val.transpose * Ω * P.val = darbouxNormalMat n r K := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Ω hΩ
    by_cases hzero : ∀ i j : Fin n, Ω i j = 0
    · refine ⟨0, 1, Nat.zero_le n, ?_⟩
      ext i j
      simp only [Units.val_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hzero i j,
        darbouxNormalMat, Matrix.of_apply, Nat.mul_zero, Nat.not_lt_zero, and_self, ↓reduceDIte]
    · push Not at hzero
      obtain ⟨i₀, j₀, hij₀⟩ := hzero
      have hne₀ : i₀ ≠ j₀ := fun h => hij₀ (h ▸ hΩ.left i₀)
      have hn2 : 2 ≤ n := by
        by_contra hlt
        have : Subsingleton (Fin n) := ⟨fun a b => Fin.ext (by omega)⟩
        exact hne₀ (Subsingleton.elim i₀ j₀)
      let idx0 : Fin n := ⟨0, by omega⟩
      let idx1 : Fin n := ⟨1, by omega⟩
      have h01 : idx0 ≠ idx1 := fin_ne_of_val_ne (by dsimp only [idx0, idx1]; omega)
      let σ₁ : Equiv.Perm (Fin n) := Equiv.swap idx0 i₀
      let j₁ : Fin n := σ₁ j₀
      have hj₁0 : j₁ ≠ idx0 := by
        intro h
        apply hne₀
        have : j₁ = σ₁ i₀ := by rw [h, Equiv.swap_apply_right]
        exact (σ₁.injective this).symm
      let σ₂ : Equiv.Perm (Fin n) := Equiv.swap idx1 j₁
      let π : Equiv.Perm (Fin n) := σ₁ * σ₂
      have hπ0 : π idx0 = i₀ := by
        change σ₁ (σ₂ idx0) = i₀
        rw [Equiv.swap_apply_of_ne_of_ne h01 hj₁0.symm, Equiv.swap_apply_left]
      have hπ1 : π idx1 = j₀ := by
        change σ₁ (σ₂ idx1) = j₀
        rw [Equiv.swap_apply_left]
        exact Equiv.swap_apply_self idx0 i₀ j₀
      let dFun : Fin n → K := fun k => if k = idx1 then (Ω i₀ j₀)⁻¹ else 1
      let dInv : Fin n → K := fun k => if k = idx1 then Ω i₀ j₀ else 1
      let D : Matrix.GeneralLinearGroup (Fin n) K :=
        { val := Matrix.diagonal dFun
          inv := Matrix.diagonal dInv
          val_inv := by
            rw [Matrix.diagonal_mul_diagonal]
            ext a b
            simp only [Matrix.diagonal_apply, Matrix.one_apply, dFun, dInv]
            split_ifs with h1 h2
            · exact inv_mul_cancel₀ hij₀
            · exact mul_one 1
            · rfl
          inv_val := by
            rw [Matrix.diagonal_mul_diagonal]
            ext a b
            simp only [Matrix.diagonal_apply, Matrix.one_apply, dFun, dInv]
            split_ifs with h1 h2
            · exact mul_inv_cancel₀ hij₀
            · exact mul_one 1
            · rfl }
      let P₁ : Matrix.GeneralLinearGroup (Fin n) K := permMatrixUnit K π * D
      let Ω₁ : Matrix (Fin n) (Fin n) K := P₁.val.transpose * Ω * P₁.val
      have hΩ₁_alt : IsAlternatingMat Ω₁ := isAlternatingMat_congr hΩ P₁.val
      have hΩ₁_01 : Ω₁ idx0 idx1 = 1 := by
        have h1 : Ω₁ = D.val.transpose * ((permMatrixUnit K π).val.transpose * Ω *
            (permMatrixUnit K π).val) * D.val := by
          simp only [Ω₁, P₁, Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
        rw [h1]
        simp only [D, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal,
          permMatrixUnit_congr_apply, hπ0, hπ1, dFun]
        simp only [h01, ↓reduceIte, one_mul, mul_inv_cancel₀ hij₀]
      have hΩ₁_10 : Ω₁ idx1 idx0 = -1 := by rw [hΩ₁_alt.right idx0 idx1, hΩ₁_01]
      let Nmat : Matrix (Fin n) (Fin n) K := Matrix.of fun a b =>
        if a = idx0 ∧ 2 ≤ b.val then Ω₁ idx1 b
        else if a = idx1 ∧ 2 ≤ b.val then -Ω₁ idx0 b
        else 0
      have hNN : Nmat * Nmat = 0 := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.zero_apply, Nmat, Matrix.of_apply]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : 2 ≤ k.val
        · have hk0 : k ≠ idx0 := fin_ne_of_val_ne (by dsimp only [idx0]; omega)
          have hk1 : k ≠ idx1 := fin_ne_of_val_ne (by dsimp only [idx1]; omega)
          simp only [hk0, hk1, false_and, ↓reduceIte, mul_zero]
        · simp only [hk, and_false, ↓reduceIte, zero_mul]
      let E : Matrix.GeneralLinearGroup (Fin n) K :=
        { val := 1 + Nmat
          inv := 1 - Nmat
          val_inv := by
            rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
              Matrix.mul_one, hNN, sub_zero, sub_add_cancel]
          inv_val := by
            rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.one_mul,
              Matrix.mul_one, hNN, add_zero, add_sub_cancel_right] }
      let Ω₂ : Matrix (Fin n) (Fin n) K := E.val.transpose * Ω₁ * E.val
      have hΩ₂_alt : IsAlternatingMat Ω₂ := isAlternatingMat_congr hΩ₁_alt E.val
      have hΩ₁E_apply : ∀ a b : Fin n, (Ω₁ * E.val) a b =
          if 2 ≤ b.val then Ω₁ a b + Ω₁ a idx0 * Ω₁ idx1 b - Ω₁ a idx1 * Ω₁ idx0 b
          else Ω₁ a b := by
        intro a b
        have hmulE : Ω₁ * E.val = Ω₁ + Ω₁ * Nmat := by
          change Ω₁ * (1 + Nmat) = Ω₁ + Ω₁ * Nmat
          rw [Matrix.mul_add, Matrix.mul_one]
        rw [hmulE]
        simp only [Matrix.add_apply, Matrix.mul_apply, Nmat, Matrix.of_apply]
        by_cases hb : 2 ≤ b.val
        · simp only [hb, and_true, ↓reduceIte]
          have hsum : ∑ k : Fin n, Ω₁ a k *
              (if k = idx0 then Ω₁ idx1 b else if k = idx1 then -Ω₁ idx0 b else 0) =
              Ω₁ a idx0 * Ω₁ idx1 b - Ω₁ a idx1 * Ω₁ idx0 b := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ idx1⟩)]
            have hrest : ∑ k ∈ (Finset.univ.erase idx0).erase idx1, Ω₁ a k *
                (if k = idx0 then Ω₁ idx1 b else if k = idx1 then -Ω₁ idx0 b else 0) = 0 := by
              refine Finset.sum_eq_zero fun k hk => ?_
              have hk1 : k ≠ idx1 := (Finset.mem_erase.mp hk).left
              have hk0 : k ≠ idx0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).right).left
              simp only [hk0, hk1, ↓reduceIte, mul_zero]
            rw [hrest, add_zero]
            simp only [↓reduceIte, h01.symm, mul_neg, sub_eq_add_neg]
          rw [hsum]
          ring
        · simp only [hb, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
      have hΩ₂_0_right : ∀ b : Fin n, Ω₂ idx0 b = if b = idx1 then 1 else 0 := by
        intro b
        have hcol0 : ∀ k : Fin n, E.val k idx0 = if k = idx0 then 1 else 0 := by
          intro k
          simp only [E, Matrix.add_apply, Matrix.one_apply, Nmat, Matrix.of_apply]
          have hnot : ¬ 2 ≤ idx0.val := by dsimp only [idx0]; omega
          simp only [hnot, and_false, ↓reduceIte, add_zero]
        have hstep : Ω₂ idx0 b = (Ω₁ * E.val) idx0 b := by
          simp only [Ω₂, Matrix.mul_assoc, Matrix.mul_apply, Matrix.transpose_apply]
          simp_rw [hcol0]
          rw [Finset.sum_eq_single idx0]
          · simp only [↓reduceIte, one_mul]
          · intro k _ hk; simp only [hk, ↓reduceIte, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hstep, hΩ₁E_apply]
        by_cases hb : 2 ≤ b.val
        · have hb1 : b ≠ idx1 := fin_ne_of_val_ne (by dsimp only [idx1]; omega)
          simp only [hb, hb1, ↓reduceIte, hΩ₁_alt.left idx0, zero_mul, add_zero, hΩ₁_01, one_mul,
            sub_self]
        · by_cases hb0 : b = idx0
          · subst hb0
            simp only [hb, h01, ↓reduceIte, hΩ₁_alt.left idx0]
          · have hb1 : b = idx1 := Fin.ext (by
              have : b.val ≠ 0 := fun h => hb0 (Fin.ext h)
              dsimp only [idx1]; omega)
            subst hb1
            simp only [hb, ↓reduceIte, hΩ₁_01]
      have hΩ₂_1_right : ∀ b : Fin n, Ω₂ idx1 b = if b = idx0 then -1 else 0 := by
        intro b
        have hcol1 : ∀ k : Fin n, E.val k idx1 = if k = idx1 then 1 else 0 := by
          intro k
          simp only [E, Matrix.add_apply, Matrix.one_apply, Nmat, Matrix.of_apply]
          have hnot : ¬ 2 ≤ idx1.val := by dsimp only [idx1]; omega
          simp only [hnot, and_false, ↓reduceIte, add_zero]
        have hstep : Ω₂ idx1 b = (Ω₁ * E.val) idx1 b := by
          simp only [Ω₂, Matrix.mul_assoc, Matrix.mul_apply, Matrix.transpose_apply]
          simp_rw [hcol1]
          rw [Finset.sum_eq_single idx1]
          · simp only [↓reduceIte, one_mul]
          · intro k _ hk; simp only [hk, ↓reduceIte, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hstep, hΩ₁E_apply]
        by_cases hb : 2 ≤ b.val
        · have hb0 : b ≠ idx0 := fin_ne_of_val_ne (by dsimp only [idx0]; omega)
          simp only [hb, hb0, ↓reduceIte, hΩ₁_alt.left idx1, zero_mul, sub_zero, hΩ₁_10,
            neg_one_mul, add_neg_cancel]
        · by_cases hb0 : b = idx0
          · subst hb0; simp only [hb, ↓reduceIte, hΩ₁_10]
          · have hb1 : b = idx1 := Fin.ext (by
              have : b.val ≠ 0 := fun h => hb0 (Fin.ext h)
              dsimp only [idx1]; omega)
            subst hb1
            simp only [hb, hb0, ↓reduceIte, hΩ₁_alt.left idx1]
      let Ω' : Matrix (Fin (n - 2)) (Fin (n - 2)) K :=
        Matrix.of fun a b => Ω₂ ⟨a.val + 2, by omega⟩ ⟨b.val + 2, by omega⟩
      have hΩ'_alt : IsAlternatingMat Ω' :=
        ⟨fun a => hΩ₂_alt.left ⟨a.val + 2, by omega⟩,
         fun a b => hΩ₂_alt.right ⟨a.val + 2, by omega⟩ ⟨b.val + 2, by omega⟩⟩
      obtain ⟨r', Q', hr', hQ'⟩ := ih (n - 2) (by omega) Ω' hΩ'_alt
      let liftBlock (M : Matrix (Fin (n - 2)) (Fin (n - 2)) K) : Matrix (Fin n) (Fin n) K :=
        Matrix.of fun a b =>
          if ha : 2 ≤ a.val then
            if hb : 2 ≤ b.val then M ⟨a.val - 2, by omega⟩ ⟨b.val - 2, by omega⟩ else 0
          else if a = b then 1 else 0
      have hlift_mul : ∀ A B : Matrix (Fin (n - 2)) (Fin (n - 2)) K,
          liftBlock A * liftBlock B = liftBlock (A * B) := by
        intro A B
        ext a b
        simp only [liftBlock, Matrix.mul_apply, Matrix.of_apply]
        by_cases ha : 2 ≤ a.val
        · by_cases hb : 2 ≤ b.val
          · simp only [ha, hb, ↓reduceDIte]
            rw [fin_sum_shift_two hn2]
            · refine Finset.sum_congr rfl fun k _ => ?_
              have hk : 2 ≤ k.val + 2 := by omega
              simp only [hk, ↓reduceDIte]
              have hksub : (⟨k.val + 2 - 2, by omega⟩ : Fin (n - 2)) = k :=
                Fin.ext (Nat.add_sub_cancel k.val 2)
              rw [hksub]
            · simp only [Nat.not_le_of_lt (by omega : 0 < 2), ↓reduceDIte, zero_mul]
            · simp only [Nat.not_le_of_lt (by omega : 1 < 2), ↓reduceDIte, zero_mul]
          · simp only [ha, hb, ↓reduceDIte]
            refine Finset.sum_eq_zero fun k _ => ?_
            split_ifs with hk hkb
            · exact mul_zero _
            · exact zero_mul _
            · exact zero_mul _
        · by_cases hb : 2 ≤ b.val
          · simp only [ha, hb, ↓reduceDIte]
            have hab : a ≠ b := fun h => ha (h ▸ hb)
            simp only [hab, ↓reduceIte]
            refine Finset.sum_eq_zero fun k _ => ?_
            by_cases hak : a = k
            · subst hak
              simp only [ha, ↓reduceDIte, ↓reduceIte, one_mul, hab]
            · simp only [hak, ↓reduceIte, zero_mul]
          · simp only [ha, hb, ↓reduceDIte]
            rw [Finset.sum_eq_single a]
            · simp only [ha, ↓reduceDIte, ↓reduceIte, one_mul]
            · intro k _ hka
              simp only [hka.symm, ↓reduceIte, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
      have hlift_one : liftBlock (1 : Matrix (Fin (n - 2)) (Fin (n - 2)) K) = 1 := by
        ext a b
        simp only [liftBlock, Matrix.of_apply, Matrix.one_apply]
        by_cases ha : 2 ≤ a.val
        · by_cases hb : 2 ≤ b.val
          · simp only [ha, hb, ↓reduceDIte]
            have hiff : (⟨a.val - 2, by omega⟩ : Fin (n - 2)) = ⟨b.val - 2, by omega⟩ ↔ a = b := by
              constructor
              · intro h; exact Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega)
              · rintro rfl; rfl
            simp only [hiff]
          · have hab : a ≠ b := fun h => hb (h ▸ ha)
            simp only [ha, hb, hab, ↓reduceDIte, ↓reduceIte]
        · simp only [ha, ↓reduceDIte]
      let Q : Matrix.GeneralLinearGroup (Fin n) K :=
        { val := liftBlock Q'.val
          inv := liftBlock Q'.inv
          val_inv := by rw [hlift_mul, Q'.val_inv, hlift_one]
          inv_val := by rw [hlift_mul, Q'.inv_val, hlift_one] }
      let Ω₃ : Matrix (Fin n) (Fin n) K := Q.val.transpose * Ω₂ * Q.val
      have hΩ₃_apply : ∀ a b : Fin n, Ω₃ a b =
          if ha : 2 ≤ a.val then
            if hb : 2 ≤ b.val then
              darbouxNormalMat (n - 2) r' K ⟨a.val - 2, by omega⟩ ⟨b.val - 2, by omega⟩
            else 0
          else if a = idx0 ∧ b = idx1 then 1
          else if a = idx1 ∧ b = idx0 then -1
          else 0 := by
        intro a b
        have hcol_low : ∀ x k : Fin n, ¬ 2 ≤ x.val →
            Q.val k x = if k = x then 1 else 0 := by
          intro x k hx
          simp only [Q, liftBlock, Matrix.of_apply]
          by_cases hk : 2 ≤ k.val
          · have hne : k ≠ x := fun h => hx (h ▸ hk)
            simp only [hk, hx, hne, ↓reduceDIte, ↓reduceIte]
          · simp only [hk, ↓reduceDIte]
        have hcol_hi : ∀ x k : Fin n, 2 ≤ x.val → ¬ 2 ≤ k.val → Q.val k x = 0 := by
          intro x k hx hk
          have hne : k ≠ x := fun h => hk (h ▸ hx)
          simp only [Q, liftBlock, Matrix.of_apply, hk, hne, ↓reduceDIte, ↓reduceIte]
        by_cases ha : 2 ≤ a.val
        · by_cases hb : 2 ≤ b.val
          · simp only [ha, hb, ↓reduceDIte]
            rw [← hQ']
            simp only [Ω₃, Matrix.mul_apply, Matrix.transpose_apply]
            rw [fin_sum_shift_two hn2]
            · refine Finset.sum_congr rfl fun k _ => ?_
              have hmid : (∑ l : Fin n, Q.val l a * Ω₂ l ⟨k.val + 2, by omega⟩) =
                  ∑ l : Fin (n - 2), Q'.val l ⟨a.val - 2, by omega⟩ * Ω' l k := by
                rw [fin_sum_shift_two hn2]
                · refine Finset.sum_congr rfl fun l _ => ?_
                  simp only [Q, liftBlock, Ω', Matrix.of_apply, ha, ↓reduceDIte]
                  have hl2 : 2 ≤ l.val + 2 := by omega
                  simp only [hl2, ↓reduceDIte]
                  have hlsub : (⟨l.val + 2 - 2, by omega⟩ : Fin (n - 2)) = l :=
                    Fin.ext (Nat.add_sub_cancel l.val 2)
                  rw [hlsub]
                · rw [hcol_hi a idx0 ha (by dsimp only [idx0]; omega), zero_mul]
                · rw [hcol_hi a idx1 ha (by dsimp only [idx1]; omega), zero_mul]
              rw [hmid]
              congr 1
              simp only [Q, liftBlock, Matrix.of_apply, hb, ↓reduceDIte]
              have hk2 : 2 ≤ k.val + 2 := by omega
              simp only [hk2, ↓reduceDIte]
              have hksub : (⟨k.val + 2 - 2, by omega⟩ : Fin (n - 2)) = k :=
                Fin.ext (Nat.add_sub_cancel k.val 2)
              rw [hksub]
            · rw [hcol_hi b idx0 hb (by dsimp only [idx0]; omega), mul_zero]
            · rw [hcol_hi b idx1 hb (by dsimp only [idx1]; omega), mul_zero]
          · simp only [ha, hb, ↓reduceDIte]
            simp only [Ω₃, Matrix.mul_apply, Matrix.transpose_apply]
            simp_rw [hcol_low b _ hb]
            rw [Finset.sum_eq_single b]
            · simp only [↓reduceIte, mul_one]
              refine Finset.sum_eq_zero fun l _ => ?_
              by_cases hl : 2 ≤ l.val
              · have hΩ₂0 : Ω₂ l b = 0 := by
                  rw [hΩ₂_alt.right b l]
                  by_cases hb0 : b = idx0
                  · subst hb0; rw [hΩ₂_0_right l]
                    have hl1 : l ≠ idx1 := fin_ne_of_val_ne (by dsimp only [idx1]; omega)
                    simp only [hl1, ↓reduceIte, neg_zero]
                  · have hb1 : b = idx1 := Fin.ext (by
                      have : b.val ≠ 0 := fun h => hb0 (Fin.ext h)
                      dsimp only [idx1]; omega)
                    subst hb1; rw [hΩ₂_1_right l]
                    have hl0 : l ≠ idx0 := fin_ne_of_val_ne (by dsimp only [idx0]; omega)
                    simp only [hl0, ↓reduceIte, neg_zero]
                rw [hΩ₂0, mul_zero]
              · rw [hcol_hi a l ha hl, zero_mul]
            · intro k _ hk; simp only [hk, ↓reduceIte, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [ha, ↓reduceDIte]
          simp only [Ω₃, Matrix.mul_apply, Matrix.transpose_apply]
          have hrow : ∀ k : Fin n, (∑ l : Fin n, Q.val l a * Ω₂ l k) = Ω₂ a k := by
            intro k
            simp_rw [hcol_low a _ ha]
            rw [Finset.sum_eq_single a]
            · simp only [↓reduceIte, one_mul]
            · intro l _ hl; simp only [hl, ↓reduceIte, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hrow]
          by_cases ha0 : a = idx0
          · subst ha0
            simp only [h01, false_and, true_and, ↓reduceIte]
            simp_rw [hΩ₂_0_right]
            rw [Finset.sum_eq_single idx1]
            · simp only [↓reduceIte, one_mul]
              by_cases hb : 2 ≤ b.val
              · have hb1 : b ≠ idx1 := fin_ne_of_val_ne (by dsimp only [idx1]; omega)
                simp only [hb1, ↓reduceIte]
                exact hcol_hi b idx1 hb (by dsimp only [idx1]; omega)
              · rw [hcol_low b idx1 hb]
                simp only [eq_comm]
            · intro k _ hk; simp only [hk, ↓reduceIte, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have ha1 : a = idx1 := Fin.ext (by
              have : a.val ≠ 0 := fun h => ha0 (Fin.ext h)
              dsimp only [idx1]; omega)
            subst ha1
            simp only [h01.symm, false_and, true_and, ↓reduceIte]
            simp_rw [hΩ₂_1_right]
            rw [Finset.sum_eq_single idx0]
            · simp only [↓reduceIte, neg_one_mul]
              by_cases hb : 2 ≤ b.val
              · have hb0 : b ≠ idx0 := fin_ne_of_val_ne (by dsimp only [idx0]; omega)
                simp only [hb0, ↓reduceIte]
                rw [hcol_hi b idx0 hb (by dsimp only [idx0]; omega), neg_zero]
              · rw [hcol_low b idx0 hb]
                by_cases h : b = idx0
                · simp only [h, ↓reduceIte]
                · simp only [h, Ne.symm h, ↓reduceIte, neg_zero]
            · intro k _ hk; simp only [hk, ↓reduceIte, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
      have hr : 2 * (r' + 1) ≤ n := by omega
      let ρ := darbouxReorderPerm n r' hr
      let Ptot : Matrix.GeneralLinearGroup (Fin n) K := P₁ * E * Q * permMatrixUnit K ρ
      refine ⟨r' + 1, Ptot, hr, ?_⟩
      have htot : Ptot.val.transpose * Ω * Ptot.val =
          (permMatrixUnit K ρ).val.transpose * Ω₃ * (permMatrixUnit K ρ).val := by
        simp only [Ptot, Ω₃, Ω₂, Ω₁, Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [htot]
      ext a b
      rw [permMatrixUnit_congr_apply, hΩ₃_apply]
      have hρ0 : ∀ x : Fin n, ρ x = idx0 ↔ x.val = 0 := by
        intro x
        constructor
        · intro hx
          have := congrArg (fun y => ρ.symm y) hx
          rw [Equiv.symm_apply_apply] at this
          have hv := congrArg Fin.val this
          simp only [ρ, darbouxReorderPerm, Equiv.coe_fn_symm_mk, darbouxReorderInv, idx0,
            ↓reduceDIte] at hv
          exact hv
        · intro hx
          apply Fin.ext
          simp only [ρ, darbouxReorderPerm, Equiv.coe_fn_mk, darbouxReorderTo, hx, ↓reduceDIte,
            idx0]
      have hρ1 : ∀ x : Fin n, ρ x = idx1 ↔ x.val = r' + 1 := by
        intro x
        constructor
        · intro hx
          have := congrArg (fun y => ρ.symm y) hx
          rw [Equiv.symm_apply_apply] at this
          have hv := congrArg Fin.val this
          simp only [ρ, darbouxReorderPerm, Equiv.coe_fn_symm_mk, darbouxReorderInv, idx1] at hv
          have h10 : (1 : ℕ) ≠ 0 := by omega
          rw [dite_eq_right_of_eq_false (eq_false h10)] at hv
          simp only [↓reduceDIte] at hv
          exact hv
        · intro hx
          apply Fin.ext
          have hne0 : x.val ≠ 0 := by omega
          have hlt : ¬ x.val < r' + 1 := by omega
          simp only [ρ, darbouxReorderPerm, Equiv.coe_fn_mk, darbouxReorderTo, idx1]
          rw [dite_eq_right_of_eq_false (eq_false hne0), dite_eq_right_of_eq_false (eq_false hlt),
            dite_eq_left_of_eq_true (eq_true hx)]
      have hρ_val : ∀ x : Fin n, x.val ≠ 0 → x.val ≠ r' + 1 →
          2 ≤ (ρ x).val ∧
            (ρ x).val - 2 = if x.val < r' + 1 then x.val - 1 else x.val - 2 := by
        intro x hx0 hxr
        by_cases hlt : x.val < r' + 1
        · have hv : (ρ x).val = x.val + 1 := by
            simp only [ρ, darbouxReorderPerm, Equiv.coe_fn_mk, darbouxReorderTo]
            rw [dite_eq_right_of_eq_false (eq_false hx0), dite_eq_left_of_eq_true (eq_true hlt)]
          rw [hv, ite_eq_left_of_eq_true _ _ (eq_true hlt)]
          exact ⟨by omega, by omega⟩
        · have hv : (ρ x).val = x.val := by
            simp only [ρ, darbouxReorderPerm, Equiv.coe_fn_mk, darbouxReorderTo]
            rw [dite_eq_right_of_eq_false (eq_false hx0), dite_eq_right_of_eq_false (eq_false hlt),
              dite_eq_right_of_eq_false (eq_false hxr)]
            by_cases hlt2 : x.val < 2 * (r' + 1)
            · rw [dite_eq_left_of_eq_true (eq_true hlt2)]
            · rw [dite_eq_right_of_eq_false (eq_false hlt2)]
          rw [hv, ite_eq_right_of_eq_false _ _ (eq_false hlt)]
          exact ⟨by omega, rfl⟩
      by_cases ha0 : a.val = 0
      · have hpa : ρ a = idx0 := (hρ0 a).mpr ha0
        have hnot2 : ¬ 2 ≤ (ρ a).val := by rw [hpa]; dsimp only [idx0]; omega
        rw [dite_eq_right_of_eq_false (eq_false hnot2)]
        simp only [hpa, h01, true_and, false_and, ↓reduceIte, hρ1, darbouxNormalMat,
          darbouxSympForm, Matrix.of_apply]
        by_cases hbr : b.val = r' + 1
        · have hlt : a.val < 2 * (r' + 1) ∧ b.val < 2 * (r' + 1) := by omega
          have heq : a.val + (r' + 1) = b.val := by omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true hbr), dite_eq_left_of_eq_true (eq_true hlt),
            ite_eq_left_of_eq_true _ _ (eq_true heq)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hbr)]; split_ifs <;> first | rfl | omega
      · by_cases har : a.val = r' + 1
        · have hpa : ρ a = idx1 := (hρ1 a).mpr har
          have hnot2 : ¬ 2 ≤ (ρ a).val := by rw [hpa]; dsimp only [idx1]; omega
          rw [dite_eq_right_of_eq_false (eq_false hnot2)]
          simp only [hpa, h01.symm, true_and, false_and, ↓reduceIte, hρ0, darbouxNormalMat,
            darbouxSympForm, Matrix.of_apply]
          by_cases hb0 : b.val = 0
          · have hlt : a.val < 2 * (r' + 1) ∧ b.val < 2 * (r' + 1) := by omega
            have h1 : a.val + (r' + 1) ≠ b.val := by omega
            have h2 : b.val + (r' + 1) = a.val := by omega
            rw [ite_eq_left_of_eq_true _ _ (eq_true hb0), dite_eq_left_of_eq_true (eq_true hlt),
              ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hb0)]; split_ifs <;> first | rfl | omega
        · have ha2 := hρ_val a ha0 har
          rw [dite_eq_left_of_eq_true (eq_true ha2.left)]
          by_cases hb0 : b.val = 0
          · have hpb : ρ b = idx0 := (hρ0 b).mpr hb0
            have hnot2 : ¬ 2 ≤ (ρ b).val := by rw [hpb]; dsimp only [idx0]; omega
            rw [dite_eq_right_of_eq_false (eq_false hnot2)]
            simp only [darbouxNormalMat, darbouxSympForm, Matrix.of_apply]
            split_ifs <;> first | rfl | omega
          · by_cases hbr : b.val = r' + 1
            · have hpb : ρ b = idx1 := (hρ1 b).mpr hbr
              have hnot2 : ¬ 2 ≤ (ρ b).val := by rw [hpb]; dsimp only [idx1]; omega
              rw [dite_eq_right_of_eq_false (eq_false hnot2)]
              simp only [darbouxNormalMat, darbouxSympForm, Matrix.of_apply]
              split_ifs <;> first | rfl | omega
            · have hb2 := hρ_val b hb0 hbr
              rw [dite_eq_left_of_eq_true (eq_true hb2.left)]
              simp only [darbouxNormalMat, darbouxSympForm, Matrix.of_apply]
              have ha_eq := ha2.right
              have hb_eq := hb2.right
              by_cases hlt_in : (ρ a).val - 2 < 2 * r' ∧ (ρ b).val - 2 < 2 * r'
              · have hlt_out : a.val < 2 * (r' + 1) ∧ b.val < 2 * (r' + 1) := by
                  split_ifs at ha_eq hb_eq <;> omega
                rw [dite_eq_left_of_eq_true (eq_true hlt_in),
                  dite_eq_left_of_eq_true (eq_true hlt_out)]
                have hiff1 : (ρ a).val - 2 + r' = (ρ b).val - 2 ↔ a.val + (r' + 1) = b.val := by
                  split_ifs at ha_eq hb_eq <;> omega
                have hiff2 : (ρ b).val - 2 + r' = (ρ a).val - 2 ↔ b.val + (r' + 1) = a.val := by
                  split_ifs at ha_eq hb_eq <;> omega
                simp only [hiff1, hiff2]
              · have hlt_out : ¬ (a.val < 2 * (r' + 1) ∧ b.val < 2 * (r' + 1)) := by
                  split_ifs at ha_eq hb_eq <;> omega
                rw [dite_eq_right_of_eq_false (eq_false hlt_in),
                  dite_eq_right_of_eq_false (eq_false hlt_out)]

/-- G. Darboux's alternating-matrix normal form (1882) over every field `K` (including `ZMod 2`). -/
theorem darboux_alternating_normal_form {n : ℕ} {K : Type u} [Field K]
    {Ω : Matrix (Fin n) (Fin n) K} (hΩ : IsAlternatingMat Ω) :
    (∃ (r : ℕ) (P : Matrix.GeneralLinearGroup (Fin n) K),
      2 * r ≤ n ∧ P.val.transpose * Ω * P.val = darbouxNormalMat n r K) ∧
    (IsUnit Ω ↔
      ∃ (m : ℕ) (hm : n = 2 * m) (P : Matrix.GeneralLinearGroup (Fin n) K),
        P.val.transpose * Ω * P.val =
          (darbouxSympForm m K).submatrix (Fin.cast hm) (Fin.cast hm)) ∧
    (IsUnit Ω → Even n) := by
  obtain ⟨r, P, hr, hP⟩ := darboux_exists_congr n Ω hΩ
  have hunit_iff : IsUnit Ω ↔
      ∃ (m : ℕ) (hm : n = 2 * m) (P : Matrix.GeneralLinearGroup (Fin n) K),
        P.val.transpose * Ω * P.val =
          (darbouxSympForm m K).submatrix (Fin.cast hm) (Fin.cast hm) := by
    constructor
    · intro hu
      have hdet_ne : (darbouxNormalMat n r K).det ≠ 0 := by
        rw [← hP, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
        have hPdet : P.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det P.val).mp P.isUnit |>.ne_zero
        have hΩdet : Ω.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det Ω).mp hu |>.ne_zero
        exact mul_ne_zero (mul_ne_zero hPdet hΩdet) hPdet
      have hnr : n = 2 * r := by
        by_contra hne
        have hlt : 2 * r < n := lt_of_le_of_ne hr (Ne.symm hne)
        apply hdet_ne
        refine Matrix.det_eq_zero_of_row_eq_zero ⟨2 * r, hlt⟩ fun j => ?_
        simp only [darbouxNormalMat, Matrix.of_apply, lt_irrefl, false_and, ↓reduceDIte]
      refine ⟨r, hnr, P, ?_⟩
      rw [hP]
      ext i j
      simp only [darbouxNormalMat, Matrix.of_apply, Matrix.submatrix_apply]
      have hi : i.val < 2 * r := by omega
      have hj : j.val < 2 * r := by omega
      simp only [hi, hj, and_self, ↓reduceDIte]
      rfl
    · rintro ⟨m, hm, Q, hQ⟩
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      intro hΩ0
      have hdet0 : ((darbouxSympForm m K).submatrix (Fin.cast hm) (Fin.cast hm)).det = 0 := by
        rw [← hQ, Matrix.det_mul, Matrix.det_mul, hΩ0, mul_zero, zero_mul]
      have hdet1 : ((darbouxSympForm m K).submatrix (Fin.cast hm) (Fin.cast hm)).det = 1 := by
        change ((darbouxSympForm m K).submatrix (finCongr hm) (finCongr hm)).det = 1
        rw [Matrix.det_submatrix_equiv_self (finCongr hm), darbouxSympForm_det]
      exact zero_ne_one (hdet0.symm.trans hdet1)
  refine ⟨⟨r, P, hr, hP⟩, hunit_iff, fun hu => ?_⟩
  obtain ⟨m, hm, _, _⟩ := hunit_iff.mp hu
  exact ⟨m, by omega⟩

/-! #### Symplectic transvection generation, `det = 1`, center, order, and `Sp_4(ZMod 2) ≃* S_6` -/

private lemma exists_sympFormPair_ne_zero {m : ℕ} {K : Type u} [Field K]
    {u : Fin (2 * m) → K} (hu : u ≠ 0) :
    ∃ x : Fin (2 * m) → K, sympFormPair u x ≠ 0 := by
  have hJu : darbouxSympForm m K *ᵥ u ≠ 0 := by
    intro h0
    apply hu
    have h1 := congrArg (darbouxSympForm m K *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, darbouxSympForm_mul_self, Matrix.neg_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero, neg_eq_zero] at h1
    exact h1
  have hex : ∃ i : Fin (2 * m), (darbouxSympForm m K *ᵥ u) i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hJu (funext hall)
  obtain ⟨i, hi⟩ := hex
  refine ⟨Pi.single i 1, ?_⟩
  rw [sympFormPair_antisymm, neg_ne_zero]
  simp only [sympFormPair, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact hi

private lemma transvec_closure_trans_nonzero {m : ℕ} {K : Type u} [Field K]
    {u v : Fin (2 * m) → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ t ∈ Subgroup.closure {t : SympMatGroup m K | ∃ (w : Fin (2 * m) → K) (c : K),
      t = sympTransvec w c}, t.val.val *ᵥ u = v := by
  set T := Subgroup.closure {t : SympMatGroup m K | ∃ (w : Fin (2 * m) → K) (c : K),
    t = sympTransvec w c}
  have hstep : ∀ a b : Fin (2 * m) → K, sympFormPair a b ≠ 0 →
      ∃ t ∈ T, t.val.val *ᵥ a = b := by
    intro a b hab
    refine ⟨sympTransvec (a - b) (sympFormPair a b)⁻¹,
      Subgroup.subset_closure ⟨a - b, (sympFormPair a b)⁻¹, rfl⟩, ?_⟩
    change sympTransvecMat (a - b) (sympFormPair a b)⁻¹ *ᵥ a = b
    rw [sympTransvecMat_mulVec, sympFormPair_sub_right, sympFormPair_self, zero_sub, mul_neg,
      inv_mul_cancel₀ hab, neg_one_smul]
    abel
  by_cases huv : sympFormPair u v ≠ 0
  · exact hstep u v huv
  · push Not at huv
    obtain ⟨x, hux⟩ := exists_sympFormPair_ne_zero hu
    obtain ⟨y, hvy⟩ := exists_sympFormPair_ne_zero hv
    have hbridge : ∃ z : Fin (2 * m) → K, sympFormPair u z ≠ 0 ∧ sympFormPair z v ≠ 0 := by
      by_cases hvx : sympFormPair v x ≠ 0
      · exact ⟨x, hux, by rw [sympFormPair_antisymm]; exact neg_ne_zero.mpr hvx⟩
      · by_cases huy : sympFormPair u y ≠ 0
        · exact ⟨y, huy, by rw [sympFormPair_antisymm]; exact neg_ne_zero.mpr hvy⟩
        · push Not at hvx huy
          refine ⟨x + y, ?_, ?_⟩
          · rw [sympFormPair_add_right, huy, add_zero]; exact hux
          · rw [sympFormPair_antisymm, neg_ne_zero, sympFormPair_add_right, hvx, zero_add]
            exact hvy
    obtain ⟨z, huz, hzv⟩ := hbridge
    obtain ⟨t₁, ht₁, h1⟩ := hstep u z huz
    obtain ⟨t₂, ht₂, h2⟩ := hstep z v hzv
    refine ⟨t₂ * t₁, T.mul_mem ht₂ ht₁, ?_⟩
    change (t₂.val.val * t₁.val.val) *ᵥ u = v
    rw [← Matrix.mulVec_mulVec, h1, h2]

private lemma transvec_closure_trans_hyperbolic {m : ℕ} {K : Type u} [Field K]
    {u₁ v₁ u₂ v₂ : Fin (2 * m) → K}
    (h1 : sympFormPair u₁ v₁ = 1) (h2 : sympFormPair u₂ v₂ = 1) :
    ∃ t ∈ Subgroup.closure {t : SympMatGroup m K | ∃ (w : Fin (2 * m) → K) (c : K),
      t = sympTransvec w c}, t.val.val *ᵥ u₁ = u₂ ∧ t.val.val *ᵥ v₁ = v₂ := by
  set T := Subgroup.closure {t : SympMatGroup m K | ∃ (w : Fin (2 * m) → K) (c : K),
    t = sympTransvec w c}
  have hu₁ : u₁ ≠ 0 := fun h => by rw [h, sympFormPair, zero_dotProduct] at h1; exact zero_ne_one h1
  have hu₂ : u₂ ≠ 0 := fun h => by rw [h, sympFormPair, zero_dotProduct] at h2; exact zero_ne_one h2
  obtain ⟨t₀, ht₀, ht₀u⟩ := transvec_closure_trans_nonzero hu₁ hu₂
  set w₁ := t₀.val.val *ᵥ v₁
  have hw₁ : sympFormPair u₂ w₁ = 1 := by
    rw [← ht₀u, sympFormPair_mulVec t₀.property, h1]
  have hfix : ∀ a b : Fin (2 * m) → K,
      sympFormPair u₂ a = 1 → sympFormPair u₂ b = 1 → sympFormPair a b ≠ 0 →
      ∃ t ∈ T, t.val.val *ᵥ u₂ = u₂ ∧ t.val.val *ᵥ a = b := by
    intro a b ha hb hab
    refine ⟨sympTransvec (a - b) (sympFormPair a b)⁻¹,
      Subgroup.subset_closure ⟨a - b, (sympFormPair a b)⁻¹, rfl⟩, ?_, ?_⟩
    · change sympTransvecMat (a - b) (sympFormPair a b)⁻¹ *ᵥ u₂ = u₂
      rw [sympTransvecMat_mulVec, sympFormPair_sub_right, ha, hb, sub_self, mul_zero, zero_smul,
        add_zero]
    · change sympTransvecMat (a - b) (sympFormPair a b)⁻¹ *ᵥ a = b
      rw [sympTransvecMat_mulVec, sympFormPair_sub_right, sympFormPair_self, zero_sub, mul_neg,
        inv_mul_cancel₀ hab, neg_one_smul]
      abel
  have hsecond : ∃ t ∈ T, t.val.val *ᵥ u₂ = u₂ ∧ t.val.val *ᵥ w₁ = v₂ := by
    by_cases hne : sympFormPair w₁ v₂ ≠ 0
    · exact hfix w₁ v₂ hw₁ h2 hne
    · push Not at hne
      set v' := u₂ + w₁
      have hv' : sympFormPair u₂ v' = 1 := by
        rw [sympFormPair_add_right, sympFormPair_self, zero_add, hw₁]
      have h1' : sympFormPair w₁ v' ≠ 0 := by
        rw [sympFormPair_add_right, sympFormPair_self, add_zero, sympFormPair_antisymm, hw₁]
        exact neg_ne_zero.mpr one_ne_zero
      have h2' : sympFormPair v' v₂ ≠ 0 := by
        rw [sympFormPair_add_left, h2, hne, add_zero]
        exact one_ne_zero
      obtain ⟨ta, hta, hau, hav⟩ := hfix w₁ v' hw₁ hv' h1'
      obtain ⟨tb, htb, hbu, hbv⟩ := hfix v' v₂ hv' h2 h2'
      refine ⟨tb * ta, T.mul_mem htb hta, ?_, ?_⟩
      · change (tb.val.val * ta.val.val) *ᵥ u₂ = u₂
        rw [← Matrix.mulVec_mulVec, hau, hbu]
      · change (tb.val.val * ta.val.val) *ᵥ w₁ = v₂
        rw [← Matrix.mulVec_mulVec, hav, hbv]
  obtain ⟨t₁, ht₁, ht₁u, ht₁v⟩ := hsecond
  refine ⟨t₁ * t₀, T.mul_mem ht₁ ht₀, ?_, ?_⟩
  · change (t₁.val.val * t₀.val.val) *ᵥ u₁ = u₂
    rw [← Matrix.mulVec_mulVec, ht₀u, ht₁u]
  · change (t₁.val.val * t₀.val.val) *ᵥ v₁ = v₂
    rw [← Matrix.mulVec_mulVec]
    exact ht₁v

private def sympEmbIdx (m : ℕ) (i : Fin (2 * m)) : Fin (2 * (m + 1)) :=
  if h : i.val < m then ⟨i.val + 1, by omega⟩ else ⟨i.val + 2, by omega⟩

private def sympLiftMat {m : ℕ} {K : Type u} [CommRing K]
    (M : Matrix (Fin (2 * m)) (Fin (2 * m)) K) :
    Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K :=
  Matrix.of fun i j =>
    if hi : i.val = 0 ∨ i.val = m + 1 then
      if i = j then 1 else 0
    else if hj : j.val = 0 ∨ j.val = m + 1 then 0
    else
      M (if h : i.val < m + 1 then ⟨i.val - 1, by omega⟩ else ⟨i.val - 2, by omega⟩)
        (if h : j.val < m + 1 then ⟨j.val - 1, by omega⟩ else ⟨j.val - 2, by omega⟩)

private lemma fin_sum_symp_split {m : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin (2 * (m + 1)) → M) (h0 : f ⟨0, by omega⟩ = 0) (hm : f ⟨m + 1, by omega⟩ = 0) :
    ∑ k : Fin (2 * (m + 1)), f k = ∑ i : Fin (2 * m), f (sympEmbIdx m i) := by
  rw [fin_two_mul_sum, fin_two_mul_sum, Fin.sum_univ_succ]
  simp only [Fin.val_zero]
  have hzero : f ⟨0, by omega⟩ + f ⟨0 + (m + 1), by omega⟩ = 0 := by
    have h1 : (⟨0 + (m + 1), by omega⟩ : Fin (2 * (m + 1))) = ⟨m + 1, by omega⟩ :=
      Fin.ext (Nat.zero_add (m + 1))
    rw [h0, h1, hm, add_zero]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : sympEmbIdx m ⟨j.val, by omega⟩ = ⟨j.val + 1, by omega⟩ := by
    simp only [sympEmbIdx, j.isLt, ↓reduceDIte]
  have h2 : sympEmbIdx m ⟨j.val + m, by omega⟩ = ⟨j.val + 1 + (m + 1), by omega⟩ := by
    simp only [sympEmbIdx, Nat.not_lt_of_ge (Nat.le_add_left m j.val), ↓reduceDIte]
    exact Fin.ext (by dsimp only; omega)
  rw [h1, h2]
  rfl

private lemma sympEmbIdx_ne {m : ℕ} (i : Fin (2 * m)) :
    ¬ ((sympEmbIdx m i).val = 0 ∨ (sympEmbIdx m i).val = m + 1) := by
  by_cases hi : i.val < m
  · have h1 : (sympEmbIdx m i).val = i.val + 1 := by simp only [sympEmbIdx, hi, ↓reduceDIte]
    omega
  · have h1 : (sympEmbIdx m i).val = i.val + 2 := by simp only [sympEmbIdx, hi, ↓reduceDIte]
    omega

private lemma sympEmbIdx_unemb {m : ℕ} (i : Fin (2 * m)) :
    (have hne := sympEmbIdx_ne i
     if h : (sympEmbIdx m i).val < m + 1 then
       (⟨(sympEmbIdx m i).val - 1, by omega⟩ : Fin (2 * m))
     else ⟨(sympEmbIdx m i).val - 2, by omega⟩) = i := by
  by_cases hi : i.val < m
  · have h1 : (sympEmbIdx m i).val = i.val + 1 := by simp only [sympEmbIdx, hi, ↓reduceDIte]
    have hlt : (sympEmbIdx m i).val < m + 1 := by omega
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    exact Fin.ext (by dsimp only; omega)
  · have h1 : (sympEmbIdx m i).val = i.val + 2 := by simp only [sympEmbIdx, hi, ↓reduceDIte]
    have hlt : ¬ (sympEmbIdx m i).val < m + 1 := by omega
    rw [dite_eq_right_of_eq_false (eq_false hlt)]
    exact Fin.ext (by dsimp only; omega)

private lemma sympEmbIdx_unemb_right {m : ℕ} {i : Fin (2 * (m + 1))}
    (hi : ¬ (i.val = 0 ∨ i.val = m + 1)) :
    sympEmbIdx m
      (if h : i.val < m + 1 then ⟨i.val - 1, by omega⟩ else ⟨i.val - 2, by omega⟩) = i := by
  by_cases h : i.val < m + 1
  · rw [dite_eq_left_of_eq_true (eq_true h)]; ext; simp only [sympEmbIdx]
    have hlt : i.val - 1 < m := by omega
    rw [dite_eq_left_of_eq_true (eq_true hlt)]; dsimp only; omega
  · rw [dite_eq_right_of_eq_false (eq_false h)]; ext; simp only [sympEmbIdx]
    have hlt : ¬ i.val - 2 < m := by omega
    rw [dite_eq_right_of_eq_false (eq_false hlt)]; dsimp only; omega

private lemma darbouxSympForm_sympEmbIdx {m : ℕ} {K : Type u} [CommRing K]
    (a b : Fin (2 * m)) :
    darbouxSympForm (m + 1) K (sympEmbIdx m a) (sympEmbIdx m b) = darbouxSympForm m K a b := by
  simp only [darbouxSympForm, Matrix.of_apply]
  by_cases ha : a.val < m <;> by_cases hb : b.val < m <;>
    (simp only [sympEmbIdx, ha, hb, ↓reduceDIte]; split_ifs <;> first | rfl | omega)

private lemma sympLiftMat_apply_emb {m : ℕ} {K : Type u} [CommRing K]
    (M : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (i j : Fin (2 * m)) :
    sympLiftMat M (sympEmbIdx m i) (sympEmbIdx m j) = M i j := by
  simp only [sympLiftMat, Matrix.of_apply]
  rw [dite_eq_right_of_eq_false (eq_false (sympEmbIdx_ne i)),
    dite_eq_right_of_eq_false (eq_false (sympEmbIdx_ne j)), sympEmbIdx_unemb, sympEmbIdx_unemb]

private lemma sympLiftMat_mul {m : ℕ} {K : Type u} [CommRing K]
    (A B : Matrix (Fin (2 * m)) (Fin (2 * m)) K) :
    sympLiftMat A * sympLiftMat B = sympLiftMat (A * B) := by
  ext i j
  simp only [Matrix.mul_apply]
  by_cases hi : i.val = 0 ∨ i.val = m + 1
  · rw [Finset.sum_eq_single i]
    · simp only [sympLiftMat, Matrix.of_apply, hi, ↓reduceDIte, ↓reduceIte, one_mul]
    · intro k _ hki
      simp only [sympLiftMat, Matrix.of_apply, hi, ↓reduceDIte, hki.symm, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases hj : j.val = 0 ∨ j.val = m + 1
    · simp only [sympLiftMat, Matrix.of_apply, hi, hj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.val = 0 ∨ k.val = m + 1
      · simp only [hk, ↓reduceDIte, zero_mul]
      · simp only [hk, ↓reduceDIte, mul_zero]
    · rw [fin_sum_symp_split]
      · have h1 : ∀ k : Fin (2 * m), sympLiftMat A i (sympEmbIdx m k) =
            A (if h : i.val < m + 1 then ⟨i.val - 1, by omega⟩ else ⟨i.val - 2, by omega⟩) k := by
          intro k
          simp only [sympLiftMat, Matrix.of_apply]
          rw [dite_eq_right_of_eq_false (eq_false hi),
            dite_eq_right_of_eq_false (eq_false (sympEmbIdx_ne k)), sympEmbIdx_unemb]
        have h2 : ∀ k : Fin (2 * m), sympLiftMat B (sympEmbIdx m k) j =
            B k (if h : j.val < m + 1 then ⟨j.val - 1, by omega⟩ else ⟨j.val - 2, by omega⟩) := by
          intro k
          simp only [sympLiftMat, Matrix.of_apply]
          rw [dite_eq_right_of_eq_false (eq_false (sympEmbIdx_ne k)),
            dite_eq_right_of_eq_false (eq_false hj), sympEmbIdx_unemb]
        simp_rw [h1, h2]
        simp only [sympLiftMat, Matrix.of_apply, Matrix.mul_apply, hi, hj, ↓reduceDIte]
      · simp only [sympLiftMat, Matrix.of_apply, hi, true_or, ↓reduceDIte, zero_mul]
      · simp only [sympLiftMat, Matrix.of_apply, hi, or_true, ↓reduceDIte, zero_mul]

private lemma sympLiftMat_one {m : ℕ} {K : Type u} [CommRing K] :
    sympLiftMat (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) K) = 1 := by
  ext i j
  simp only [sympLiftMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hi : i.val = 0 ∨ i.val = m + 1
  · rw [dite_eq_left_of_eq_true (eq_true hi)]
  · rw [dite_eq_right_of_eq_false (eq_false hi)]
    by_cases hj : j.val = 0 ∨ j.val = m + 1
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      rw [dite_eq_left_of_eq_true (eq_true hj), ite_eq_right_of_eq_false _ _ (eq_false hij)]
    · rw [dite_eq_right_of_eq_false (eq_false hj)]
      have hiff : (if h : i.val < m + 1 then (⟨i.val - 1, by omega⟩ : Fin (2 * m))
            else ⟨i.val - 2, by omega⟩) =
          (if h : j.val < m + 1 then ⟨j.val - 1, by omega⟩ else ⟨j.val - 2, by omega⟩) ↔
          i = j := by
        constructor
        · intro h
          ext
          by_cases h1 : i.val < m + 1 <;> by_cases h2 : j.val < m + 1
          · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at h
            have hv := congrArg Fin.val h; dsimp only at hv; omega
          · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2)] at h
            have hv := congrArg Fin.val h; dsimp only at hv; omega
          · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)] at h
            have hv := congrArg Fin.val h; dsimp only at hv; omega
          · rw [dite_eq_right_of_eq_false (eq_false h1),
              dite_eq_right_of_eq_false (eq_false h2)] at h
            have hv := congrArg Fin.val h; dsimp only at hv; omega
        · rintro rfl; rfl
      simp only [hiff]

private lemma sympLiftMat_isSymp {m : ℕ} {K : Type u} [CommRing K]
    {M : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (hM : IsSympMatrix M) :
    IsSympMatrix (sympLiftMat M) := by
  unfold IsSympMatrix
  ext i j
  have hL : ((sympLiftMat M).transpose * darbouxSympForm (m + 1) K * sympLiftMat M) i j =
      darbouxSympForm (m + 1) K i j := by
    by_cases hi : i.val = 0 ∨ i.val = m + 1
    · simp only [Matrix.mul_apply, Matrix.transpose_apply]
      have hrow : ∀ k : Fin (2 * (m + 1)),
          (∑ l : Fin (2 * (m + 1)), sympLiftMat M l i * darbouxSympForm (m + 1) K l k) =
          darbouxSympForm (m + 1) K i k := by
        intro k
        rw [Finset.sum_eq_single i]
        · simp only [sympLiftMat, Matrix.of_apply, hi, ↓reduceDIte, ↓reduceIte, one_mul]
        · intro l _ hli
          by_cases hl : l.val = 0 ∨ l.val = m + 1
          · simp only [sympLiftMat, Matrix.of_apply, hl, ↓reduceDIte, hli, ↓reduceIte, zero_mul]
          · simp only [sympLiftMat, Matrix.of_apply, hl, hi, ↓reduceDIte, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hrow]
      by_cases hj : j.val = 0 ∨ j.val = m + 1
      · rw [Finset.sum_eq_single j]
        · simp only [sympLiftMat, Matrix.of_apply, hj, ↓reduceDIte, ↓reduceIte, mul_one]
        · intro k _ hkj
          by_cases hk : k.val = 0 ∨ k.val = m + 1
          · simp only [sympLiftMat, Matrix.of_apply, hk, ↓reduceDIte, hkj, ↓reduceIte, mul_zero]
          · simp only [sympLiftMat, Matrix.of_apply, hk, hj, ↓reduceDIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hJ0 : darbouxSympForm (m + 1) K i j = 0 := by
          simp only [darbouxSympForm, Matrix.of_apply]
          have h1 : i.val + (m + 1) ≠ j.val := by omega
          have h2 : j.val + (m + 1) ≠ i.val := by omega
          simp only [h1, h2, ↓reduceIte]
        rw [hJ0]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k.val = 0 ∨ k.val = m + 1
        · have hkj : k ≠ j := fun h => hj (h ▸ hk)
          simp only [sympLiftMat, Matrix.of_apply, hk, hkj, ↓reduceDIte, ↓reduceIte, mul_zero]
        · have hJik : darbouxSympForm (m + 1) K i k = 0 := by
            simp only [darbouxSympForm, Matrix.of_apply]
            have h1 : i.val + (m + 1) ≠ k.val := by omega
            have h2 : k.val + (m + 1) ≠ i.val := by omega
            simp only [h1, h2, ↓reduceIte]
          rw [hJik, zero_mul]
    · by_cases hj : j.val = 0 ∨ j.val = m + 1
      · have hJ0 : darbouxSympForm (m + 1) K i j = 0 := by
          simp only [darbouxSympForm, Matrix.of_apply]
          have h1 : i.val + (m + 1) ≠ j.val := by omega
          have h2 : j.val + (m + 1) ≠ i.val := by omega
          simp only [h1, h2, ↓reduceIte]
        rw [hJ0]
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        rw [Finset.sum_eq_single j]
        · simp only [sympLiftMat, Matrix.of_apply, hj, ↓reduceDIte, ↓reduceIte, mul_one]
          refine Finset.sum_eq_zero fun l _ => ?_
          by_cases hl : l.val = 0 ∨ l.val = m + 1
          · have hli : l ≠ i := fun h => hi (h ▸ hl)
            simp only [hl, hli, ↓reduceDIte, ↓reduceIte, zero_mul]
          · have hJlj : darbouxSympForm (m + 1) K l j = 0 := by
              simp only [darbouxSympForm, Matrix.of_apply]
              have h1 : l.val + (m + 1) ≠ j.val := by omega
              have h2 : j.val + (m + 1) ≠ l.val := by omega
              simp only [h1, h2, ↓reduceIte]
            rw [hJlj, mul_zero]
        · intro k _ hkj
          by_cases hk : k.val = 0 ∨ k.val = m + 1
          · simp only [sympLiftMat, Matrix.of_apply, hk, ↓reduceDIte, hkj, ↓reduceIte, mul_zero]
          · simp only [sympLiftMat, Matrix.of_apply, hk, hj, ↓reduceDIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · let i' : Fin (2 * m) :=
          if h : i.val < m + 1 then ⟨i.val - 1, by omega⟩ else ⟨i.val - 2, by omega⟩
        let j' : Fin (2 * m) :=
          if h : j.val < m + 1 then ⟨j.val - 1, by omega⟩ else ⟨j.val - 2, by omega⟩
        have hi' : sympEmbIdx m i' = i := sympEmbIdx_unemb_right hi
        have hj' : sympEmbIdx m j' = j := sympEmbIdx_unemb_right hj
        rw [← hi', ← hj', darbouxSympForm_sympEmbIdx, ← hM]
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        rw [fin_sum_symp_split]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [sympLiftMat_apply_emb]
          congr 1
          rw [fin_sum_symp_split]
          · refine Finset.sum_congr rfl fun l _ => ?_
            rw [sympLiftMat_apply_emb, darbouxSympForm_sympEmbIdx]
          · have h0 : sympLiftMat M ⟨0, by omega⟩ (sympEmbIdx m i') = 0 := by
              rw [hi']; simp only [sympLiftMat, Matrix.of_apply, true_or, ↓reduceDIte]
              have hne : (⟨0, by omega⟩ : Fin (2 * (m + 1))) ≠ i :=
                fun h => hi (Or.inl (by rw [← h]))
              simp only [hne, ↓reduceIte]
            rw [h0, zero_mul]
          · have hm : sympLiftMat M ⟨m + 1, by omega⟩ (sympEmbIdx m i') = 0 := by
              rw [hi']; simp only [sympLiftMat, Matrix.of_apply, or_true, ↓reduceDIte]
              have hne : (⟨m + 1, by omega⟩ : Fin (2 * (m + 1))) ≠ i :=
                fun h => hi (Or.inr (by rw [← h]))
              simp only [hne, ↓reduceIte]
            rw [hm, zero_mul]
        · have h0 : sympLiftMat M ⟨0, by omega⟩ (sympEmbIdx m j') = 0 := by
            rw [hj']; simp only [sympLiftMat, Matrix.of_apply, true_or, ↓reduceDIte]
            have hne : (⟨0, by omega⟩ : Fin (2 * (m + 1))) ≠ j :=
              fun h => hj (Or.inl (by rw [← h]))
            simp only [hne, ↓reduceIte]
          rw [h0, mul_zero]
        · have hm : sympLiftMat M ⟨m + 1, by omega⟩ (sympEmbIdx m j') = 0 := by
            rw [hj']; simp only [sympLiftMat, Matrix.of_apply, or_true, ↓reduceDIte]
            have hne : (⟨m + 1, by omega⟩ : Fin (2 * (m + 1))) ≠ j :=
              fun h => hj (Or.inr (by rw [← h]))
            simp only [hne, ↓reduceIte]
          rw [hm, mul_zero]
  exact hL

private def sympLift (m : ℕ) (K : Type u) [CommRing K] :
    SympMatGroup m K →* SympMatGroup (m + 1) K where
  toFun g :=
    ⟨{ val := sympLiftMat g.val.val
       inv := sympLiftMat g.val.inv
       val_inv := by rw [sympLiftMat_mul, g.val.val_inv, sympLiftMat_one]
       inv_val := by rw [sympLiftMat_mul, g.val.inv_val, sympLiftMat_one] },
     sympLiftMat_isSymp g.property⟩
  map_one' := Subtype.ext (Units.ext sympLiftMat_one)
  map_mul' a b := Subtype.ext (Units.ext (sympLiftMat_mul a.val.val b.val.val).symm)

private lemma sympLift_injective (m : ℕ) (K : Type u) [CommRing K] :
    Function.Injective (sympLift m K) := by
  intro a b hab
  apply Subtype.ext
  apply Units.ext
  ext i j
  have h := congrFun (congrFun (congrArg (fun g : SympMatGroup (m + 1) K => g.val.val) hab)
    (sympEmbIdx m i)) (sympEmbIdx m j)
  simpa only [sympLift, MonoidHom.coe_mk, OneHom.coe_mk, sympLiftMat_apply_emb] using h

private lemma sympLift_transvec {m : ℕ} {K : Type u} [CommRing K]
    (u : Fin (2 * m) → K) (c : K) :
    sympLift m K (sympTransvec u c) =
      sympTransvec (fun k : Fin (2 * (m + 1)) =>
        if hk : k.val = 0 ∨ k.val = m + 1 then 0
        else u (if h : k.val < m + 1 then ⟨k.val - 1, by omega⟩ else ⟨k.val - 2, by omega⟩)) c := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  set u' : Fin (2 * (m + 1)) → K := fun k =>
    if hk : k.val = 0 ∨ k.val = m + 1 then 0
    else u (if h : k.val < m + 1 then ⟨k.val - 1, by omega⟩ else ⟨k.val - 2, by omega⟩)
  have hJu' : ∀ k : Fin (2 * (m + 1)), (darbouxSympForm (m + 1) K *ᵥ u') k =
      if hk : k.val = 0 ∨ k.val = m + 1 then 0
      else (darbouxSympForm m K *ᵥ u)
        (if h : k.val < m + 1 then ⟨k.val - 1, by omega⟩ else ⟨k.val - 2, by omega⟩) := by
    intro k
    rw [darbouxSympForm_mulVec_apply]
    by_cases hk : k.val = 0 ∨ k.val = m + 1
    · simp only [hk, ↓reduceDIte]
      rcases hk with h0 | hm
      · have hlt : k.val < m + 1 := by omega
        simp only [hlt, ↓reduceDIte, u']
        have hkm : k.val + (m + 1) = m + 1 := by omega
        simp only [hkm, or_true, ↓reduceDIte]
      · have hlt : ¬ k.val < m + 1 := by omega
        simp only [hlt, ↓reduceDIte, u']
        have hk0 : k.val - (m + 1) = 0 := by omega
        simp only [hk0, true_or, ↓reduceDIte, neg_zero]
    · simp only [hk, ↓reduceDIte]
      by_cases hlt : k.val < m + 1
      · simp only [hlt, ↓reduceDIte, darbouxSympForm_mulVec_apply]
        have hlt' : k.val - 1 < m := by omega
        simp only [hlt', ↓reduceDIte, u']
        have hne : ¬ (k.val + (m + 1) = 0 ∨ k.val + (m + 1) = m + 1) := by omega
        have hge : ¬ k.val + (m + 1) < m + 1 := by omega
        simp only [hne, hge, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp only; omega)
      · simp only [hlt, ↓reduceDIte, darbouxSympForm_mulVec_apply]
        have hlt' : ¬ k.val - 2 < m := by omega
        simp only [hlt', ↓reduceDIte, u']
        have hne : ¬ (k.val - (m + 1) = 0 ∨ k.val - (m + 1) = m + 1) := by omega
        have hlt2 : k.val - (m + 1) < m + 1 := by omega
        simp only [hne, hlt2, ↓reduceDIte]
        congr 2; exact Fin.ext (by dsimp only; omega)
  change sympLiftMat (sympTransvecMat u c) i j = sympTransvecMat u' c i j
  simp only [sympLiftMat, sympTransvecMat, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply,
    hJu']
  by_cases hi : i.val = 0 ∨ i.val = m + 1
  · simp only [hi, ↓reduceDIte, u', mul_zero, zero_mul, add_zero]
  · by_cases hj : j.val = 0 ∨ j.val = m + 1
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp only [hi, hj, hij, ↓reduceDIte, ↓reduceIte, mul_zero, add_zero]
    · simp only [hi, hj, ↓reduceDIte, u']
      congr 1
      have hiff : (if h : i.val < m + 1 then (⟨i.val - 1, by omega⟩ : Fin (2 * m))
            else ⟨i.val - 2, by omega⟩) =
          (if h : j.val < m + 1 then ⟨j.val - 1, by omega⟩ else ⟨j.val - 2, by omega⟩) ↔ i = j := by
        constructor
        · intro h
          ext
          by_cases h1 : i.val < m + 1 <;> by_cases h2 : j.val < m + 1
          · simp only [h1, h2, ↓reduceDIte] at h
            have hv := congrArg Fin.val h; dsimp only at hv; omega
          · simp only [h1, h2, ↓reduceDIte] at h
            have hv := congrArg Fin.val h; dsimp only at hv; omega
          · simp only [h1, h2, ↓reduceDIte] at h
            have hv := congrArg Fin.val h; dsimp only at hv; omega
          · simp only [h1, h2, ↓reduceDIte] at h
            have hv := congrArg Fin.val h; dsimp only at hv; omega
        · rintro rfl; rfl
      simp only [hiff]

private lemma mem_range_sympLift_iff {m : ℕ} {K : Type u} [CommRing K]
    (g : SympMatGroup (m + 1) K) :
    g ∈ (sympLift m K).range ↔
      g.val.val *ᵥ Pi.single ⟨0, by omega⟩ 1 = Pi.single ⟨0, by omega⟩ 1 ∧
      g.val.val *ᵥ Pi.single ⟨m + 1, by omega⟩ 1 = Pi.single ⟨m + 1, by omega⟩ 1 := by
  set e0 : Fin (2 * (m + 1)) → K := Pi.single ⟨0, by omega⟩ 1
  set f0 : Fin (2 * (m + 1)) → K := Pi.single ⟨m + 1, by omega⟩ 1
  constructor
  · rintro ⟨h, rfl⟩
    constructor
    · ext i
      simp only [sympLift, MonoidHom.coe_mk, OneHom.coe_mk, e0, Matrix.mulVec_single_one,
        Matrix.col_apply, sympLiftMat, Matrix.of_apply, Pi.single_apply]
      by_cases hi : i.val = 0 ∨ i.val = m + 1
      · simp only [hi, ↓reduceDIte]
      · have hne : i ≠ ⟨0, by omega⟩ := fun heq => hi (Or.inl (by rw [heq]))
        simp only [hi, hne, true_or, ↓reduceDIte, ↓reduceIte]
    · ext i
      simp only [sympLift, MonoidHom.coe_mk, OneHom.coe_mk, f0, Matrix.mulVec_single_one,
        Matrix.col_apply, sympLiftMat, Matrix.of_apply, Pi.single_apply]
      by_cases hi : i.val = 0 ∨ i.val = m + 1
      · simp only [hi, ↓reduceDIte]
      · have hne : i ≠ ⟨m + 1, by omega⟩ := fun heq => hi (Or.inr (by rw [heq]))
        simp only [hi, hne, or_true, ↓reduceDIte, ↓reduceIte]
  · rintro ⟨he0, hf0⟩
    have hcol0 : ∀ i : Fin (2 * (m + 1)), g.val.val i ⟨0, by omega⟩ =
        if i.val = 0 then 1 else 0 := by
      intro i
      have h := congrFun he0 i
      simp only [e0, Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply] at h
      rw [h]
      congr 1; exact propext ⟨fun heq => by rw [heq], fun hv => Fin.ext hv⟩
    have hcolf : ∀ i : Fin (2 * (m + 1)), g.val.val i ⟨m + 1, by omega⟩ =
        if i.val = m + 1 then 1 else 0 := by
      intro i
      have h := congrFun hf0 i
      simp only [f0, Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply] at h
      rw [h]
      congr 1; exact propext ⟨fun heq => by rw [heq], fun hv => Fin.ext hv⟩
    have hrow0 : ∀ j : Fin (2 * (m + 1)), g.val.val ⟨0, by omega⟩ j =
        if j.val = 0 then 1 else 0 := by
      intro j
      have hpair := sympFormPair_mulVec g.property (Pi.single j 1) f0
      rw [hf0] at hpair
      have hLHS : sympFormPair (g.val.val *ᵥ Pi.single j 1) f0 = g.val.val ⟨0, by omega⟩ j := by
        simp only [sympFormPair, dotProduct, f0, Matrix.mulVec_single_one, Matrix.col_apply]
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp only [darbouxSympForm, Matrix.of_apply, zero_add, ↓reduceIte, mul_one]
        · intro k _ hk
          simp only [darbouxSympForm, Matrix.of_apply]
          have h1 : k.val + (m + 1) ≠ m + 1 := fun h => hk (Fin.ext (by dsimp only; omega))
          have h2 : m + 1 + (m + 1) ≠ k.val := by omega
          simp only [h1, h2, ↓reduceIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hRHS : sympFormPair (Pi.single j 1) f0 = if j.val = 0 then 1 else 0 := by
        simp only [sympFormPair, dotProduct, f0, Matrix.mulVec_single_one, Matrix.col_apply,
          Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, darbouxSympForm, Matrix.of_apply]
        have h1 : j.val + (m + 1) = m + 1 ↔ j.val = 0 := by omega
        have h2 : m + 1 + (m + 1) ≠ j.val := by omega
        simp only [h1, h2, ↓reduceIte]
      rw [← hLHS, hpair, hRHS]
    have hrowf : ∀ j : Fin (2 * (m + 1)), g.val.val ⟨m + 1, by omega⟩ j =
        if j.val = m + 1 then 1 else 0 := by
      intro j
      have hpair := sympFormPair_mulVec g.property e0 (Pi.single j 1)
      rw [he0] at hpair
      have hLHS : sympFormPair e0 (g.val.val *ᵥ Pi.single j 1) = g.val.val ⟨m + 1, by omega⟩ j := by
        simp only [sympFormPair, dotProduct, e0, Pi.single_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, darbouxSympForm_mulVec_apply,
          Nat.zero_lt_succ, ↓reduceDIte, zero_add, Matrix.mulVec_single_one, Matrix.col_apply]
      have hRHS : sympFormPair e0 (Pi.single j 1) = if j.val = m + 1 then 1 else 0 := by
        simp only [sympFormPair, dotProduct, e0, Pi.single_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, darbouxSympForm_mulVec_apply,
          Nat.zero_lt_succ, ↓reduceDIte, zero_add]
        have hiff : (⟨m + 1, by omega⟩ : Fin (2 * (m + 1))) = j ↔ j.val = m + 1 :=
          ⟨fun h => by rw [← h], fun h => Fin.ext h.symm⟩
        simp only [hiff]
      rw [← hLHS, hpair, hRHS]
    let M' : Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
      Matrix.of fun a b => g.val.val (sympEmbIdx m a) (sympEmbIdx m b)
    have hlift_eq : sympLiftMat M' = g.val.val := by
      ext i j
      by_cases hi0 : i.val = 0
      · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi', hrow0 j]
        simp only [sympLiftMat, Matrix.of_apply, true_or, ↓reduceDIte]
        have hiff : (⟨0, by omega⟩ : Fin (2 * (m + 1))) = j ↔ j.val = 0 :=
          ⟨fun h => by rw [← h], fun h => Fin.ext h.symm⟩
        simp only [hiff]
      · by_cases him : i.val = m + 1
        · have hi' : i = ⟨m + 1, by omega⟩ := Fin.ext him
          rw [hi', hrowf j]
          simp only [sympLiftMat, Matrix.of_apply, or_true, ↓reduceDIte]
          have hiff : (⟨m + 1, by omega⟩ : Fin (2 * (m + 1))) = j ↔ j.val = m + 1 :=
            ⟨fun h => by rw [← h], fun h => Fin.ext h.symm⟩
          simp only [hiff]
        · have hi : ¬ (i.val = 0 ∨ i.val = m + 1) := not_or.mpr ⟨hi0, him⟩
          by_cases hj0 : j.val = 0
          · have hj' : j = ⟨0, by omega⟩ := Fin.ext hj0
            rw [hj', hcol0 i]
            simp only [sympLiftMat, Matrix.of_apply, hi0, him, or_self, true_or, ↓reduceDIte,
              ↓reduceIte]
          · by_cases hjm : j.val = m + 1
            · have hj' : j = ⟨m + 1, by omega⟩ := Fin.ext hjm
              rw [hj', hcolf i]
              simp only [sympLiftMat, Matrix.of_apply, hi0, him, or_self, or_true, ↓reduceDIte,
                ↓reduceIte]
            · have hj : ¬ (j.val = 0 ∨ j.val = m + 1) := not_or.mpr ⟨hj0, hjm⟩
              simp only [sympLiftMat, M', Matrix.of_apply, hi, hj, ↓reduceDIte]
              have hi_back := sympEmbIdx_unemb_right hi
              have hj_back := sympEmbIdx_unemb_right hj
              rw [hi_back, hj_back]
    have hM'_symp : IsSympMatrix M' := by
      unfold IsSympMatrix
      ext a b
      rw [← darbouxSympForm_sympEmbIdx a b, ← g.property, ← hlift_eq]
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [fin_sum_symp_split]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [sympLiftMat_apply_emb]
        congr 1
        rw [fin_sum_symp_split]
        · refine Finset.sum_congr rfl fun l _ => ?_
          rw [sympLiftMat_apply_emb, darbouxSympForm_sympEmbIdx]
        · rw [hlift_eq, hrow0,
            ite_eq_right_of_eq_false _ _ (eq_false (fun h => sympEmbIdx_ne a (Or.inl h))), zero_mul]
        · rw [hlift_eq, hrowf,
            ite_eq_right_of_eq_false _ _ (eq_false (fun h => sympEmbIdx_ne a (Or.inr h))), zero_mul]
      · rw [hlift_eq, hrow0,
          ite_eq_right_of_eq_false _ _ (eq_false (fun h => sympEmbIdx_ne b (Or.inl h))), mul_zero]
      · rw [hlift_eq, hrowf,
          ite_eq_right_of_eq_false _ _ (eq_false (fun h => sympEmbIdx_ne b (Or.inr h))), mul_zero]
    refine ⟨⟨sympMatrixToUnit M' hM'_symp, hM'_symp⟩, ?_⟩
    apply Subtype.ext
    apply Units.ext
    exact hlift_eq

/-- All-field symplectic transvection generation and nonzero-vector transitivity. -/
theorem sympMatGroup_eq_closure_transvec (m : ℕ) (K : Type u) [Field K] :
    Subgroup.closure {t : SympMatGroup m K | ∃ (u : Fin (2 * m) → K) (c : K),
      t = sympTransvec u c} = ⊤ ∧
    ∀ u v : Fin (2 * m) → K, u ≠ 0 → v ≠ 0 →
      ∃ g : SympMatGroup m K, g.val.val *ᵥ u = v := by
  have hgen : ∀ k : ℕ, Subgroup.closure {t : SympMatGroup k K |
      ∃ (u : Fin (2 * k) → K) (c : K), t = sympTransvec u c} = ⊤ := by
    intro k
    induction k with
    | zero =>
      rw [eq_top_iff]
      intro g _
      have hg1 : g = 1 := by
        apply Subtype.ext; apply Units.ext; ext i; exact Fin.elim0 i
      rw [hg1]
      exact Subgroup.one_mem _
    | succ k ih =>
      set T := Subgroup.closure {t : SympMatGroup (k + 1) K |
        ∃ (u : Fin (2 * (k + 1)) → K) (c : K), t = sympTransvec u c}
      rw [eq_top_iff]
      intro g _
      set e0 : Fin (2 * (k + 1)) → K := Pi.single ⟨0, by omega⟩ 1
      set f0 : Fin (2 * (k + 1)) → K := Pi.single ⟨k + 1, by omega⟩ 1
      have hef : sympFormPair e0 f0 = 1 := by
        simp only [sympFormPair, dotProduct, e0, f0, Pi.single_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, darbouxSympForm_mulVec_apply,
          Nat.zero_lt_succ, ↓reduceDIte, zero_add]
      have hgef : sympFormPair (g.val.val *ᵥ e0) (g.val.val *ᵥ f0) = 1 := by
        rw [sympFormPair_mulVec g.property, hef]
      obtain ⟨t, ht, hte, htf⟩ := transvec_closure_trans_hyperbolic hgef hef
      have htg_fix : (t * g) ∈ (sympLift k K).range := by
        rw [mem_range_sympLift_iff]
        constructor
        · change (t.val.val * g.val.val) *ᵥ e0 = e0; rw [← Matrix.mulVec_mulVec, hte]
        · change (t.val.val * g.val.val) *ᵥ f0 = f0; rw [← Matrix.mulVec_mulVec, htf]
      obtain ⟨h', hh'⟩ := htg_fix
      have hlift_in : sympLift k K h' ∈ T := by
        have hmem : h' ∈ Subgroup.closure {t : SympMatGroup k K |
            ∃ (u : Fin (2 * k) → K) (c : K), t = sympTransvec u c} := by
          rw [ih]; trivial
        refine Subgroup.closure_induction (p := fun x _ => sympLift k K x ∈ T)
          ?_ ?_ ?_ ?_ hmem
        · rintro _ ⟨u, c, rfl⟩
          rw [sympLift_transvec]
          exact Subgroup.subset_closure ⟨_, c, rfl⟩
        · rw [map_one]; exact T.one_mem
        · intro x y _ _ hx hy; rw [map_mul]; exact T.mul_mem hx hy
        · intro x _ hx; rw [map_inv]; exact T.inv_mem hx
      rw [hh'] at hlift_in
      have hg_eq : g = t⁻¹ * (t * g) := by simp only [inv_mul_cancel_left]
      rw [hg_eq]
      exact T.mul_mem (T.inv_mem ht) hlift_in
  refine ⟨hgen m, fun u v hu hv => ?_⟩
  obtain ⟨t, _, htv⟩ := transvec_closure_trans_nonzero hu hv
  exact ⟨t, htv⟩

/-- Cartan–Liouville determinant theorem: every symplectic matrix over any field has `det = 1`. -/
theorem isSympMatrix_det_eq_one {m : ℕ} {K : Type u} [Field K]
    {M : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (hM : IsSympMatrix M) :
    M.det = 1 := by
  let g : SympMatGroup m K := ⟨sympMatrixToUnit M hM, hM⟩
  have hg : g ∈ Subgroup.closure {t : SympMatGroup m K |
      ∃ (u : Fin (2 * m) → K) (c : K), t = sympTransvec u c} := by
    rw [(sympMatGroup_eq_closure_transvec m K).left]; trivial
  have hdet : g.val.val.det = 1 := by
    refine Subgroup.closure_induction (p := fun x _ => x.val.val.det = 1) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨u, c, rfl⟩; exact sympTransvecMat_det u c
    · exact Matrix.det_one
    · intro x y _ _ hx hy
      change (x.val.val * y.val.val).det = 1
      rw [Matrix.det_mul, hx, hy, mul_one]
    · intro x _ hx
      have h1 : (x⁻¹).val.val.det * x.val.val.det = 1 := by
        rw [← Matrix.det_mul]
        have : (x⁻¹).val.val * x.val.val = 1 := x.val.inv_val
        rw [this, Matrix.det_one]
      rw [hx, mul_one] at h1
      exact h1
  exact hdet

private lemma symp_eq_one_or_neg_one_of_scale {m : ℕ} {K : Type u} [Field K] (hm : 1 ≤ m)
    (g : SympMatGroup m K)
    (hscale : ∀ u : Fin (2 * m) → K, u ≠ 0 → ∃ c : K, g.val.val *ᵥ u = c • u) :
    g.val.val = 1 ∨ g.val.val = -1 := by
  obtain ⟨c, hmat⟩ := matrix_eq_smul_one_of_scale (by omega) g.val.val hscale
  have hcsq : c * c = 1 := by
    have hsymp : IsSympMatrix g.val.val := g.property
    unfold IsSympMatrix at hsymp
    rw [hmat, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul] at hsymp
    have h0m := congrFun (congrFun hsymp ⟨0, by omega⟩) ⟨m, by omega⟩
    simp only [Matrix.smul_apply, smul_eq_mul, darbouxSympForm, Matrix.of_apply, zero_add,
      ↓reduceIte, mul_one] at h0m
    exact h0m
  have hfac : (c - 1) * (c + 1) = 0 := by linear_combination hcsq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; rw [hmat, sub_eq_zero.mp h1, one_smul]
  · right; rw [hmat, eq_neg_of_add_eq_zero_left h2, neg_one_smul]

/-- Exact center `{±1}` of `Sp_{2m}(K)` for `1 ≤ m`. -/
theorem mem_center_sympMatGroup_iff {m : ℕ} {K : Type u} [Field K] (hm : 1 ≤ m)
    (g : SympMatGroup m K) :
    g ∈ Subgroup.center (SympMatGroup m K) ↔ g.val.val = 1 ∨ g.val.val = -1 := by
  constructor
  · intro hg
    rw [Subgroup.mem_center_iff] at hg
    refine symp_eq_one_or_neg_one_of_scale hm g fun u hu => ?_
    have hcomm : g * sympTransvec u 1 * g⁻¹ = sympTransvec u 1 := by
      rw [← hg (sympTransvec u 1), mul_inv_cancel_right]
    obtain ⟨_, _, _, _, _, _, _, _, hconj⟩ := darbouxSympForm_and_sympTransvec_basic m K
    have hconj := hconj g u 1
    rw [hcomm] at hconj
    obtain ⟨x, hxu⟩ := exists_sympFormPair_ne_zero hu
    have hact := congrArg (fun t : SympMatGroup m K => t.val.val *ᵥ x) hconj
    change sympTransvecMat u 1 *ᵥ x = sympTransvecMat (g.val.val *ᵥ u) 1 *ᵥ x at hact
    rw [sympTransvecMat_mulVec, sympTransvecMat_mulVec, one_mul, one_mul] at hact
    have heq : sympFormPair x u • u = sympFormPair x (g.val.val *ᵥ u) • (g.val.val *ᵥ u) :=
      add_left_cancel hact
    have hne : sympFormPair x (g.val.val *ᵥ u) ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at heq
      have hxune : sympFormPair x u ≠ 0 := by
        rw [sympFormPair_antisymm]; exact neg_ne_zero.mpr hxu
      exact hu ((smul_eq_zero.mp heq).resolve_left hxune)
    refine ⟨(sympFormPair x (g.val.val *ᵥ u))⁻¹ * sympFormPair x u, ?_⟩
    rw [mul_smul, heq, inv_smul_smul₀ hne]
  · intro h
    rw [Subgroup.mem_center_iff]
    intro k
    apply Subtype.ext
    apply Units.ext
    rcases h with h1 | h2
    · change k.val.val * g.val.val = g.val.val * k.val.val
      rw [h1, Matrix.mul_one, Matrix.one_mul]
    · change k.val.val * g.val.val = g.val.val * k.val.val
      rw [h2, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul]

/-- L. E. Dickson's finite-field symplectic group order formula (1901). -/
theorem sympMatGroup_card (m : ℕ) (F : Type u) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (SympMatGroup m F) =
      Fintype.card F ^ (m ^ 2) *
        ∏ j : Fin m, (Fintype.card F ^ (2 * (j.val + 1)) - 1) := by
  induction m with
  | zero =>
    let _ : Unique (SympMatGroup 0 F) :=
      ⟨⟨1⟩, fun g => Subtype.ext (Units.ext (by ext i; exact Fin.elim0 i))⟩
    simp only [Fintype.card_unique, sq, mul_zero, pow_zero, Finset.univ_eq_empty, Finset.prod_empty,
      mul_one]
  | succ m ih =>
    set q := Fintype.card F
    set G := SympMatGroup (m + 1) F
    set e0 : Fin (2 * (m + 1)) → F := Pi.single ⟨0, by omega⟩ 1
    set f0 : Fin (2 * (m + 1)) → F := Pi.single ⟨m + 1, by omega⟩ 1
    let H := {p : (Fin (2 * (m + 1)) → F) × (Fin (2 * (m + 1)) → F) //
      sympFormPair p.fst p.snd = 1}
    have hef : sympFormPair e0 f0 = 1 := by
      simp only [sympFormPair, dotProduct, e0, f0, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, darbouxSympForm_mulVec_apply,
        Nat.zero_lt_succ, ↓reduceDIte, zero_add]
    let actMap : G → H := fun g =>
      ⟨(g.val.val *ᵥ e0, g.val.val *ᵥ f0), by rw [sympFormPair_mulVec g.property, hef]⟩
    have hsurj : Function.Surjective actMap := by
      rintro ⟨⟨u, v⟩, huv⟩
      obtain ⟨t, _, htu, htv⟩ := transvec_closure_trans_hyperbolic hef huv
      exact ⟨t, Subtype.ext (Prod.ext htu htv)⟩
    have hfiber : ∀ p : H, (Finset.univ.filter fun g : G => actMap g = p).card =
        Fintype.card (SympMatGroup m F) := by
      intro p
      obtain ⟨g₀, rfl⟩ := hsurj p
      let φ : SympMatGroup m F → G := fun h => g₀ * sympLift m F h
      have hφ_inj : Function.Injective φ :=
        (mul_right_injective g₀).comp (sympLift_injective m F)
      have hfilt : (Finset.univ.filter fun g : G => actMap g = actMap g₀) =
          Finset.univ.image φ := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro heq
          have hpair : (g.val.val *ᵥ e0, g.val.val *ᵥ f0) =
              (g₀.val.val *ᵥ e0, g₀.val.val *ᵥ f0) := congrArg Subtype.val heq
          have h1e : g.val.val *ᵥ e0 = g₀.val.val *ᵥ e0 := congrArg Prod.fst hpair
          have h2f : g.val.val *ᵥ f0 = g₀.val.val *ᵥ f0 := congrArg Prod.snd hpair
          have hfix_vec : ∀ v : Fin (2 * (m + 1)) → F, g.val.val *ᵥ v = g₀.val.val *ᵥ v →
              (g₀⁻¹ * g).val.val *ᵥ v = v := fun v hv => by
            change (g₀⁻¹.val.val * g.val.val) *ᵥ v = v
            rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_mulVec]
            change (g₀⁻¹.val * g₀.val).val *ᵥ v = v
            rw [Subgroup.coe_inv, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
          have h1 := hfix_vec e0 h1e
          have h2 := hfix_vec f0 h2f
          obtain ⟨h, hh⟩ := (mem_range_sympLift_iff (g₀⁻¹ * g)).mpr ⟨h1, h2⟩
          exact ⟨h, by simp only [φ, hh, mul_inv_cancel_left]⟩
        · rintro ⟨h, rfl⟩
          have hfix := (mem_range_sympLift_iff (sympLift m F h)).mp ⟨h, rfl⟩
          apply Subtype.ext
          apply Prod.ext
          · change (g₀.val.val * (sympLift m F h).val.val) *ᵥ e0 = g₀.val.val *ᵥ e0
            rw [← Matrix.mulVec_mulVec, hfix.left]
          · change (g₀.val.val * (sympLift m F h).val.val) *ᵥ f0 = g₀.val.val *ᵥ f0
            rw [← Matrix.mulVec_mulVec, hfix.right]
      rw [hfilt, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ]
    have hcardG : Fintype.card G = Fintype.card H * Fintype.card (SympMatGroup m F) := by
      have hsum : Fintype.card G =
          ∑ p : H, (Finset.univ.filter fun g : G => actMap g = p).card := by
        rw [← Finset.card_univ, ← Finset.card_biUnion]
        · congr 1; ext g; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter,
            true_and, exists_eq']
        · intro p₁ _ p₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro g hg1 hg2
          rw [Finset.mem_filter] at hg1 hg2
          exact hne (hg1.right.symm.trans hg2.right)
      rw [hsum]
      simp_rw [hfiber]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hcardH : Fintype.card H = (q ^ (2 * (m + 1)) - 1) * q ^ (2 * m + 1) := by
      let nzU := {u : Fin (2 * (m + 1)) → F // u ≠ 0}
      have hcard_nzU : Fintype.card nzU = q ^ (2 * (m + 1)) - 1 := by
        have hzero1 : Fintype.card {u : Fin (2 * (m + 1)) → F // u = 0} = 1 := Fintype.card_unique
        rw [Fintype.card_subtype_compl, hzero1, Fintype.card_fun, Fintype.card_fin]
      have hvfiber : ∀ u : nzU,
          (Finset.univ.filter fun v : Fin (2 * (m + 1)) → F => sympFormPair u.val v = 1).card =
          q ^ (2 * m + 1) := by
        intro u
        have hJu : darbouxSympForm (m + 1) F *ᵥ u.val ≠ 0 := by
          intro h0
          apply u.property
          have h1 := congrArg (darbouxSympForm (m + 1) F *ᵥ ·) h0
          rw [Matrix.mulVec_mulVec, darbouxSympForm_mul_self, Matrix.neg_mulVec, Matrix.one_mulVec,
            Matrix.mulVec_zero, neg_eq_zero] at h1
          exact h1
        have hex : ∃ i₀ : Fin (2 * (m + 1)), (darbouxSympForm (m + 1) F *ᵥ u.val) i₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact hJu (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        let a : F := -(darbouxSympForm (m + 1) F *ᵥ u.val) i₀
        have ha : a ≠ 0 := neg_ne_zero.mpr hi₀
        have hpair_eq : ∀ v : Fin (2 * (m + 1)) → F,
            sympFormPair u.val v =
              a * v i₀ + ∑ k ∈ Finset.univ.erase i₀,
                (-(darbouxSympForm (m + 1) F *ᵥ u.val) k) * v k := by
          intro v
          rw [sympFormPair_antisymm]
          simp only [sympFormPair, dotProduct]
          rw [← Finset.sum_neg_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          congr 1
          · simp only [a]; ring
          · refine Finset.sum_congr rfl fun k _ => ?_; ring
        let rest := {k : Fin (2 * (m + 1)) // k ≠ i₀} → F
        let toV : rest → {v : Fin (2 * (m + 1)) → F // sympFormPair u.val v = 1} := fun w =>
          ⟨fun k => if hk : k = i₀ then
              a⁻¹ * (1 - ∑ j ∈ Finset.univ.erase i₀,
                (-(darbouxSympForm (m + 1) F *ᵥ u.val) j) *
                  if hj : j = i₀ then 0 else w ⟨j, hj⟩)
            else w ⟨k, hk⟩, by
              rw [hpair_eq]
              simp only [↓reduceDIte, mul_inv_cancel_left₀ ha]
              have hsum_eq : ∑ k ∈ Finset.univ.erase i₀,
                  (-(darbouxSympForm (m + 1) F *ᵥ u.val) k) *
                    (if hk : k = i₀ then
                      a⁻¹ * (1 - ∑ j ∈ Finset.univ.erase i₀,
                        (-(darbouxSympForm (m + 1) F *ᵥ u.val) j) *
                          if hj : j = i₀ then 0 else w ⟨j, hj⟩)
                    else w ⟨k, hk⟩) =
                  ∑ j ∈ Finset.univ.erase i₀,
                    (-(darbouxSympForm (m + 1) F *ᵥ u.val) j) *
                      (if hj : j = i₀ then 0 else w ⟨j, hj⟩) := by
                refine Finset.sum_congr rfl fun k hk => ?_
                have hne : k ≠ i₀ := (Finset.mem_erase.mp hk).left
                simp only [hne, ↓reduceDIte]
              rw [hsum_eq, sub_add_cancel]⟩
        let fromV : {v : Fin (2 * (m + 1)) → F // sympFormPair u.val v = 1} → rest :=
          fun v k => v.val k.val
        have heq : Fintype.card {v : Fin (2 * (m + 1)) → F // sympFormPair u.val v = 1} =
            Fintype.card rest := by
          refine Fintype.card_congr ⟨fromV, toV, ?_, ?_⟩
          · intro v
            apply Subtype.ext
            ext k
            by_cases hk : k = i₀
            · subst hk
              simp only [toV, fromV, ↓reduceDIte]
              have hv1 := v.property
              rw [hpair_eq] at hv1
              have hsum_eq : ∑ j ∈ Finset.univ.erase k,
                  (-(darbouxSympForm (m + 1) F *ᵥ u.val) j) *
                    (if hj : j = k then 0 else v.val j) =
                  ∑ j ∈ Finset.univ.erase k,
                    (-(darbouxSympForm (m + 1) F *ᵥ u.val) j) * v.val j := by
                refine Finset.sum_congr rfl fun j hj => ?_
                simp only [(Finset.mem_erase.mp hj).left, ↓reduceDIte]
              have hdiff : 1 - ∑ j ∈ Finset.univ.erase k,
                  (-(darbouxSympForm (m + 1) F *ᵥ u.val) j) * v.val j = a * v.val k := by
                linear_combination -hv1
              rw [hsum_eq, hdiff, inv_mul_cancel_left₀ ha]
            · simp only [toV, fromV, hk, ↓reduceDIte]
          · intro w
            ext k
            simp only [fromV, toV, k.property, ↓reduceDIte]
        rw [← Fintype.card_coe]
        have hcoe : Fintype.card (Finset.univ.filter fun v : Fin (2 * (m + 1)) → F =>
            sympFormPair u.val v = 1) =
            Fintype.card {v : Fin (2 * (m + 1)) → F // sympFormPair u.val v = 1} := by
          refine Fintype.card_congr
            { toFun := fun v => ⟨v.val, (Finset.mem_filter.mp v.property).right⟩
              invFun := fun v => ⟨v.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.property⟩⟩
              left_inv := fun _ => Subtype.ext rfl
              right_inv := fun _ => Subtype.ext rfl }
        have hi₀1 : Fintype.card {k : Fin (2 * (m + 1)) // k = i₀} = 1 := Fintype.card_unique
        rw [hcoe, heq, Fintype.card_fun, Fintype.card_subtype_compl, hi₀1, Fintype.card_fin]
        have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [hsub]
      have hH_equiv : Fintype.card H =
          Fintype.card (Σ u : nzU, {v : Fin (2 * (m + 1)) → F // sympFormPair u.val v = 1}) := by
        refine Fintype.card_congr
          { toFun := fun p => ⟨⟨p.val.fst, fun h0 => by
                have := p.property; rw [h0, sympFormPair, zero_dotProduct] at this
                exact zero_ne_one this⟩, ⟨p.val.snd, p.property⟩⟩
            invFun := fun p => ⟨(p.fst.val, p.snd.val), p.snd.property⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => rfl }
      rw [hH_equiv, Fintype.card_sigma]
      have hterm : ∀ u : nzU,
          Fintype.card {v : Fin (2 * (m + 1)) → F // sympFormPair u.val v = 1} =
          q ^ (2 * m + 1) := by
        intro u
        rw [← hvfiber u, ← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun v => ⟨v.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.property⟩⟩
            invFun := fun v => ⟨v.val, (Finset.mem_filter.mp v.property).right⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => Subtype.ext rfl }
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, hcard_nzU, smul_eq_mul]
    rw [hcardG, hcardH, ih, Fin.prod_univ_castSucc]
    have hpow : q ^ (2 * m + 1) * q ^ (m ^ 2) = q ^ ((m + 1) ^ 2) := by
      rw [← pow_add]; congr 1; ring
    have hlast : (Fin.last m : Fin (m + 1)).val + 1 = m + 1 := rfl
    rw [hlast]
    calc
      (q ^ (2 * (m + 1)) - 1) * q ^ (2 * m + 1) *
          (q ^ (m ^ 2) * ∏ j : Fin m, (q ^ (2 * (j.val + 1)) - 1))
          = (q ^ (2 * m + 1) * q ^ (m ^ 2)) *
            ((∏ j : Fin m, (q ^ (2 * (j.val + 1)) - 1)) * (q ^ (2 * (m + 1)) - 1)) := by ring
      _ = q ^ ((m + 1) ^ 2) *
            ((∏ j : Fin m, (q ^ (2 * (j.val + 1)) - 1)) * (q ^ (2 * (m + 1)) - 1)) := by
            rw [hpow]

/-! #### Computable `Sp_4(ZMod 2) ≃* Equiv.Perm (Fin 6)` -/

private lemma ndrec_heq {α : Sort*} {a b : α} (h : a = b) {motive : α → Sort*} (x : motive a) :
    HEq (Eq.ndrec x h) x := by
  subst h; rfl

private def multisetUnique {α : Type*} (m : Multiset α) : (∃! a : α, a ∈ m) → α :=
  Quot.rec
    (motive := fun m : Multiset α => (∃! a : α, a ∈ m) → α)
    (fun l hl => match l with
      | a :: _ => a
      | [] => False.elim (by
          rcases hl with ⟨_, ha, _⟩; exact List.not_mem_nil (Multiset.mem_coe.mp ha)))
    (fun l₁ l₂ hperm => by
      apply eq_of_heq
      refine (ndrec_heq (motive := fun m : Multiset α => (∃! a : α, a ∈ m) → α)
        (Quot.sound hperm) _).trans ?_
      have hcast : ∀ {p q : Prop} (hpq : p = q) (f : p → α) (g : q → α),
          (∀ (x : p) (y : q), f x = g y) → HEq f g := by
        rintro p _ rfl f g hfg
        exact heq_of_eq (funext fun x => hfg x x)
      refine hcast (propext (existsUnique_congr fun a => ?_)) _ _ ?_
      · exact Multiset.mem_coe.trans (hperm.mem_iff.trans Multiset.mem_coe.symm)
      · intro hl₁ hl₂
        cases l₁ with
        | nil =>
          exact False.elim (by
            rcases hl₁ with ⟨_, ha, _⟩; exact List.not_mem_nil (Multiset.mem_coe.mp ha))
        | cons a₁ t₁ =>
          cases l₂ with
          | nil =>
            exact False.elim (by
              rcases hl₂ with ⟨_, ha, _⟩; exact List.not_mem_nil (Multiset.mem_coe.mp ha))
          | cons a₂ t₂ =>
            rcases hl₁ with ⟨a, _, huniq⟩
            exact (huniq a₁ (Multiset.mem_coe.mpr List.mem_cons_self)).trans
              (huniq a₂ (Multiset.mem_coe.mpr (hperm.symm.subset List.mem_cons_self))).symm)
    m

private lemma multisetUnique_mem {α : Type*} (m : Multiset α) (h : ∃! a : α, a ∈ m) :
    multisetUnique m h ∈ m := by
  induction m using Quot.ind with
  | _ l =>
    cases l with
    | nil => exact False.elim (by rcases h with ⟨_, ha, _⟩; exact List.not_mem_nil ha)
    | cons a t => exact Multiset.mem_coe.mpr List.mem_cons_self

private def finsetUnique {α : Type*} (s : Finset α) (h : ∃! a : α, a ∈ s) : α :=
  multisetUnique s.val h

private lemma finsetUnique_mem {α : Type*} (s : Finset α) (h : ∃! a : α, a ∈ s) :
    finsetUnique s h ∈ s :=
  multisetUnique_mem s.val h

private def sp4Basis6 : Fin 4 → Fin 6 → ZMod 2
  | 0 => ![1, 1, 0, 0, 0, 0]
  | 1 => ![0, 0, 1, 1, 0, 0]
  | 2 => ![0, 1, 0, 0, 0, 1]
  | 3 => ![0, 0, 0, 1, 1, 0]

private def sp4JIdx : Fin 4 → Fin 4
  | 0 => 2
  | 1 => 3
  | 2 => 0
  | 3 => 1

private def permAct6 (σ : Equiv.Perm (Fin 6)) (v : Fin 6 → ZMod 2) : Fin 6 → ZMod 2 :=
  fun x => v (σ⁻¹ x)

private lemma sp4Basis6_sum (i : Fin 4) : ∑ x : Fin 6, sp4Basis6 i x = 0 := by
  fin_cases i <;> decide

private lemma sp4Basis6_dot (i j : Fin 4) :
    sp4Basis6 i ⬝ᵥ sp4Basis6 j = darbouxSympForm 2 (ZMod 2) i j := by
  fin_cases i <;> fin_cases j <;> decide

private lemma decomp_even6 : ∀ v : Fin 6 → ZMod 2, ∑ x : Fin 6, v x = 0 →
    v = (∑ i : Fin 4, (v ⬝ᵥ sp4Basis6 (sp4JIdx i)) • sp4Basis6 i) +
      (v 0 + v 1 + v 5) • (fun _ : Fin 6 => (1 : ZMod 2)) := by
  decide

private lemma permAct6_dot (σ : Equiv.Perm (Fin 6)) (u v : Fin 6 → ZMod 2) :
    permAct6 σ u ⬝ᵥ permAct6 σ v = u ⬝ᵥ v := by
  simp only [dotProduct, permAct6]
  exact Equiv.sum_comp σ⁻¹ (fun x => u x * v x)

private lemma permAct6_sum (σ : Equiv.Perm (Fin 6)) (v : Fin 6 → ZMod 2) :
    ∑ x : Fin 6, permAct6 σ v x = ∑ x : Fin 6, v x :=
  Equiv.sum_comp σ⁻¹ v

private def permToSp4Mat (σ : Equiv.Perm (Fin 6)) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j => permAct6 σ (sp4Basis6 j) ⬝ᵥ sp4Basis6 (sp4JIdx i)

private lemma permToSp4Mat_one : permToSp4Mat 1 = 1 := by
  ext i j
  simp only [permToSp4Mat, Matrix.of_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> decide

private lemma permToSp4Mat_mul (σ τ : Equiv.Perm (Fin 6)) :
    permToSp4Mat (σ * τ) = permToSp4Mat σ * permToSp4Mat τ := by
  ext i j
  simp only [permToSp4Mat, Matrix.of_apply, Matrix.mul_apply]
  have hact : permAct6 (σ * τ) (sp4Basis6 j) = permAct6 σ (permAct6 τ (sp4Basis6 j)) := by
    ext x; simp only [permAct6, mul_inv_rev, Equiv.Perm.mul_apply]
  have heven : ∑ x : Fin 6, permAct6 τ (sp4Basis6 j) x = 0 := by
    rw [permAct6_sum, sp4Basis6_sum]
  conv_lhs => rw [hact, decomp_even6 (permAct6 τ (sp4Basis6 j)) heven]
  have hlin : permAct6 σ
      ((∑ k : Fin 4, (permAct6 τ (sp4Basis6 j) ⬝ᵥ sp4Basis6 (sp4JIdx k)) • sp4Basis6 k) +
        (permAct6 τ (sp4Basis6 j) 0 + permAct6 τ (sp4Basis6 j) 1 +
          permAct6 τ (sp4Basis6 j) 5) • fun _ => (1 : ZMod 2)) =
      (∑ k : Fin 4, (permAct6 τ (sp4Basis6 j) ⬝ᵥ sp4Basis6 (sp4JIdx k)) •
        permAct6 σ (sp4Basis6 k)) +
        (permAct6 τ (sp4Basis6 j) 0 + permAct6 τ (sp4Basis6 j) 1 +
          permAct6 τ (sp4Basis6 j) 5) • fun _ => (1 : ZMod 2) := by
    ext x; simp only [permAct6, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  rw [hlin, add_dotProduct, smul_dotProduct, sum_dotProduct]
  have hconst0 : (fun _ : Fin 6 => (1 : ZMod 2)) ⬝ᵥ sp4Basis6 (sp4JIdx i) = 0 := by
    simp only [dotProduct, one_mul, sp4Basis6_sum]
  rw [hconst0, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_dotProduct, smul_eq_mul, mul_comm]

private lemma permToSp4Mat_isSymp (σ : Equiv.Perm (Fin 6)) :
    IsSympMatrix (m := 2) (permToSp4Mat σ) := by
  unfold IsSympMatrix
  ext i j
  have h1 : permAct6 σ (sp4Basis6 i) ⬝ᵥ permAct6 σ (sp4Basis6 j) =
      darbouxSympForm 2 (ZMod 2) i j := by
    rw [permAct6_dot, sp4Basis6_dot]
  rw [← h1]
  have hev_i : ∑ x : Fin 6, permAct6 σ (sp4Basis6 i) x = 0 := by
    rw [permAct6_sum, sp4Basis6_sum]
  have hev_j : ∑ x : Fin 6, permAct6 σ (sp4Basis6 j) x = 0 := by
    rw [permAct6_sum, sp4Basis6_sum]
  conv_rhs =>
    rw [decomp_even6 (permAct6 σ (sp4Basis6 i)) hev_i,
        decomp_even6 (permAct6 σ (sp4Basis6 j)) hev_j]
  have hc0 : ∀ k : Fin 4, (fun _ : Fin 6 => (1 : ZMod 2)) ⬝ᵥ sp4Basis6 k = 0 := fun k => by
    simp only [dotProduct, one_mul, sp4Basis6_sum]
  have hc0' : ∀ k : Fin 4, sp4Basis6 k ⬝ᵥ (fun _ : Fin 6 => (1 : ZMod 2)) = 0 := fun k => by
    rw [dotProduct_comm]; exact hc0 k
  have hcc : (fun _ : Fin 6 => (1 : ZMod 2)) ⬝ᵥ (fun _ : Fin 6 => (1 : ZMod 2)) = 0 := by decide
  simp only [add_dotProduct, dotProduct_add, sum_dotProduct, dotProduct_sum, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hc0, hc0', hcc, mul_zero, Finset.sum_const_zero, add_zero,
    sp4Basis6_dot]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permToSp4Mat, Matrix.of_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

private def permToSp4Hom : Equiv.Perm (Fin 6) →* SympMatGroup 2 (ZMod 2) where
  toFun σ := ⟨sympMatrixToUnit (m := 2) (permToSp4Mat σ) (permToSp4Mat_isSymp σ),
    permToSp4Mat_isSymp σ⟩
  map_one' := Subtype.ext (Units.ext permToSp4Mat_one)
  map_mul' σ τ := Subtype.ext (Units.ext (permToSp4Mat_mul σ τ))

private lemma permToSp4Hom_injective : Function.Injective permToSp4Hom := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  have hmat : permToSp4Mat σ = 1 :=
    congrArg (fun g : SympMatGroup 2 (ZMod 2) => g.val.val) hσ
  let ones : Fin 6 → ZMod 2 := fun _ => 1
  have hfix : ∀ v : Fin 6 → ZMod 2, ∑ x : Fin 6, v x = 0 →
      permAct6 σ v = v ∨ permAct6 σ v = v + ones := by
    intro v hv
    have hcoord : ∀ k : Fin 4, permAct6 σ v ⬝ᵥ sp4Basis6 (sp4JIdx k) =
        v ⬝ᵥ sp4Basis6 (sp4JIdx k) := by
      intro k
      have hv_dec := decomp_even6 v hv
      conv_lhs => rw [hv_dec]
      have hlin : permAct6 σ
          ((∑ i : Fin 4, (v ⬝ᵥ sp4Basis6 (sp4JIdx i)) • sp4Basis6 i) +
            (v 0 + v 1 + v 5) • ones) =
          (∑ i : Fin 4, (v ⬝ᵥ sp4Basis6 (sp4JIdx i)) • permAct6 σ (sp4Basis6 i)) +
            (v 0 + v 1 + v 5) • ones := by
        ext x; simp only [permAct6, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, ones]
      rw [hlin, add_dotProduct, smul_dotProduct, sum_dotProduct]
      have hc0 : ones ⬝ᵥ sp4Basis6 (sp4JIdx k) = 0 := by
        simp only [ones, dotProduct, one_mul, sp4Basis6_sum]
      rw [hc0, smul_zero, add_zero]
      have hterm : ∀ i : Fin 4, (v ⬝ᵥ sp4Basis6 (sp4JIdx i)) • permAct6 σ (sp4Basis6 i) ⬝ᵥ
          sp4Basis6 (sp4JIdx k) =
          (v ⬝ᵥ sp4Basis6 (sp4JIdx i)) * (if k = i then 1 else 0) := by
        intro i
        rw [smul_dotProduct, smul_eq_mul]
        have hm := congrFun (congrFun hmat k) i
        simp only [permToSp4Mat, Matrix.of_apply, Matrix.one_apply] at hm
        rw [hm]
      simp_rw [hterm]
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, mul_one]
      · intro i _ hik; simp only [hik.symm, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hv1 := decomp_even6 v hv
    have hv2 := decomp_even6 (permAct6 σ v) (by rw [permAct6_sum, hv])
    simp_rw [hcoord] at hv2
    have hcases : ∀ x y : ZMod 2, y = x ∨ y = x + 1 := by decide
    rcases hcases (v 0 + v 1 + v 5) (permAct6 σ v 0 + permAct6 σ v 1 + permAct6 σ v 5) with hd | hd
    · left; rw [hv2, hd, ← hv1]
    · right; rw [hv2, hd, add_smul, one_smul, ← add_assoc, ← hv1]
  by_contra hne
  have hex : ∃ a : Fin 6, σ a ≠ a := by
    by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
  obtain ⟨a, ha⟩ := hex
  have hex_c_all : ∀ x y : Fin 6, ∃ c : Fin 6, c ≠ x ∧ c ≠ y := by decide
  obtain ⟨c, hca, hcsa⟩ := hex_c_all a (σ a)
  let v : Fin 6 → ZMod 2 := Pi.single a 1 + Pi.single c 1
  have hv_sum : ∑ x : Fin 6, v x = 0 := by
    simp only [v, Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    decide
  rcases hfix v hv_sum with heq | heq
  · have hval := congrFun heq (σ a)
    have hinv : σ⁻¹ (σ a) = a := σ.symm_apply_apply a
    simp only [permAct6, hinv, v, Pi.add_apply, Pi.single_apply, ↓reduceIte, ha, hcsa.symm,
      hca.symm, add_zero] at hval
    exact one_ne_zero hval
  · have hcard1 : (Finset.univ.filter fun x : Fin 6 => permAct6 σ v x = 1).card = 2 := by
      have hset : (Finset.univ.filter fun x : Fin 6 => permAct6 σ v x = 1) = {σ a, σ c} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, permAct6, v, Pi.add_apply, Pi.single_apply]
        constructor
        · intro hx
          by_cases h1 : σ⁻¹ x = a
          · left; exact (Equiv.symm_apply_eq σ).mp h1
          · by_cases h2 : σ⁻¹ x = c
            · right; exact (Equiv.symm_apply_eq σ).mp h2
            · simp only [h1, h2, ↓reduceIte, add_zero] at hx
              exact absurd hx zero_ne_one
        · rintro (rfl | rfl)
          · have hinv : σ⁻¹ (σ a) = a := σ.symm_apply_apply a
            simp only [hinv, ↓reduceIte, hca.symm, add_zero]
          · have hinv : σ⁻¹ (σ c) = c := σ.symm_apply_apply c
            simp only [hinv, ↓reduceIte, hca, zero_add]
      rw [hset, Finset.card_pair (fun h => hca (σ.injective h).symm)]
    have hcard2 : (Finset.univ.filter fun x : Fin 6 => (v + ones) x = 1).card = 4 := by
      have hcompl : (Finset.univ.filter fun x : Fin 6 => (v + ones) x = 1) =
          ({a, c} : Finset (Fin 6))ᶜ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
          Finset.mem_insert, Finset.mem_singleton, Pi.add_apply, v, ones, Pi.single_apply]
        by_cases h1 : x = a
        · subst h1
          simp only [↓reduceIte, hca.symm, add_zero, true_or, not_true_eq_false, iff_false]
          decide
        · by_cases h2 : x = c
          · subst h2
            simp only [h1, ↓reduceIte, zero_add, or_true, not_true_eq_false, iff_false]
            decide
          · simp only [h1, h2, ↓reduceIte, add_zero, zero_add, or_self, not_false_eq_true]
      rw [hcompl, Finset.card_compl, Fintype.card_fin, Finset.card_pair hca.symm]
    rw [heq] at hcard1
    omega

private lemma sympMatGroup_two_zmod2_card :
    Fintype.card (SympMatGroup 2 (ZMod 2)) = 720 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [sympMatGroup_card 2 (ZMod 2), ZMod.card 2]
  decide

private lemma permToSp4Hom_bijective : Function.Bijective permToSp4Hom := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨permToSp4Hom_injective, ?_⟩
  rw [sympMatGroup_two_zmod2_card, Fintype.card_perm, Fintype.card_fin]
  decide

private lemma permToSp4Hom_fiber_unique (g : SympMatGroup 2 (ZMod 2)) :
    ∃! σ : Equiv.Perm (Fin 6),
      σ ∈ Finset.univ.filter fun τ : Equiv.Perm (Fin 6) => permToSp4Hom τ = g := by
  obtain ⟨σ, hσ⟩ := permToSp4Hom_bijective.right g
  refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩, fun τ hτ => ?_⟩
  exact permToSp4Hom_injective ((Finset.mem_filter.mp hτ).right.trans hσ.symm)

/-- L. E. Dickson's exceptional isomorphism `Sp_4(ZMod 2) ≃* S_6` (1901). -/
@[nolint defsWithUnderscore]
def sympMatGroup_two_zmod2_mulEquiv_perm6 :
    SympMatGroup 2 (ZMod 2) ≃* Equiv.Perm (Fin 6) where
  toFun g := finsetUnique
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 6) => permToSp4Hom σ = g)
    (permToSp4Hom_fiber_unique g)
  invFun := permToSp4Hom
  left_inv g := by
    have hmem := finsetUnique_mem
      (Finset.univ.filter fun σ : Equiv.Perm (Fin 6) => permToSp4Hom σ = g)
      (permToSp4Hom_fiber_unique g)
    exact (Finset.mem_filter.mp hmem).right
  right_inv σ := by
    have hmem := finsetUnique_mem
      (Finset.univ.filter fun τ : Equiv.Perm (Fin 6) => permToSp4Hom τ = permToSp4Hom σ)
      (permToSp4Hom_fiber_unique (permToSp4Hom σ))
    exact permToSp4Hom_injective (Finset.mem_filter.mp hmem).right
  map_mul' g₁ g₂ := by
    apply permToSp4Hom_injective
    have hleft : ∀ g : SympMatGroup 2 (ZMod 2),
        permToSp4Hom (finsetUnique
          (Finset.univ.filter fun σ : Equiv.Perm (Fin 6) => permToSp4Hom σ = g)
          (permToSp4Hom_fiber_unique g)) = g := by
      intro g
      exact (Finset.mem_filter.mp (finsetUnique_mem _ (permToSp4Hom_fiber_unique g))).right
    rw [map_mul, hleft (g₁ * g₂), hleft g₁, hleft g₂]

/-- Structure of `Sp_4(ZMod 2)`: order `720`, non-simple, derived subgroup `≃* A_6` (`360`). -/
theorem sympMatGroup_two_zmod2_card_and_derived :
    Fintype.card (SympMatGroup 2 (ZMod 2)) = 720 ∧
      ¬ IsSimpleGroup (SympMatGroup 2 (ZMod 2)) ∧
      Nonempty ((⁅(⊤ : Subgroup (SympMatGroup 2 (ZMod 2))),
        (⊤ : Subgroup (SympMatGroup 2 (ZMod 2)))⁆ : Subgroup (SympMatGroup 2 (ZMod 2))) ≃*
          alternatingGroup (Fin 6)) ∧
      IsSimpleGroup (⁅(⊤ : Subgroup (SympMatGroup 2 (ZMod 2))),
        (⊤ : Subgroup (SympMatGroup 2 (ZMod 2)))⁆ : Subgroup (SympMatGroup 2 (ZMod 2))) ∧
      Nat.card (⁅(⊤ : Subgroup (SympMatGroup 2 (ZMod 2))),
        (⊤ : Subgroup (SympMatGroup 2 (ZMod 2)))⁆ : Subgroup (SympMatGroup 2 (ZMod 2))) = 360 := by
  let e := sympMatGroup_two_zmod2_mulEquiv_perm6
  have h5 : 5 ≤ Nat.card (Fin 6) := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega
  have hcomm_map :
      ((⁅(⊤ : Subgroup (SympMatGroup 2 (ZMod 2))), ⊤⁆ :
        Subgroup (SympMatGroup 2 (ZMod 2)))).map e.toMonoidHom =
      alternatingGroup (Fin 6) := by
    rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ e.surjective]
    exact alternatingGroup.commutator_perm_eq h5
  let eComm : (⁅(⊤ : Subgroup (SympMatGroup 2 (ZMod 2))),
      (⊤ : Subgroup (SympMatGroup 2 (ZMod 2)))⁆ : Subgroup (SympMatGroup 2 (ZMod 2))) ≃*
      alternatingGroup (Fin 6) :=
    (e.subgroupMap (⁅(⊤ : Subgroup (SympMatGroup 2 (ZMod 2))), ⊤⁆ :
      Subgroup (SympMatGroup 2 (ZMod 2)))).trans (MulEquiv.subgroupCongr hcomm_map)
  have hA6_simple : IsSimpleGroup (alternatingGroup (Fin 6)) :=
    alternatingGroup.isSimpleGroup h5
  have hA6_card : Nat.card (alternatingGroup (Fin 6)) = 360 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  have hnot_simple : ¬ IsSimpleGroup (SympMatGroup 2 (ZMod 2)) := by
    intro hS
    have hS6 : IsSimpleGroup (Equiv.Perm (Fin 6)) := e.symm.isSimpleGroup
    rcases hS6.eq_bot_or_eq_top_of_normal (alternatingGroup (Fin 6)) with hbot | htop
    · have h1 : Nat.card (alternatingGroup (Fin 6)) = 1 := by rw [hbot]; exact Nat.card_unique
      omega
    · have h2 : (alternatingGroup (Fin 6)).index = 1 := by rw [htop, Subgroup.index_top]
      have hidx : (alternatingGroup (Fin 6)).index = 2 := alternatingGroup.index_eq_two
      omega
  refine ⟨sympMatGroup_two_zmod2_card, hnot_simple, ⟨eComm⟩, eComm.isSimpleGroup, ?_⟩
  rw [Nat.card_congr eComm.toEquiv, hA6_card]

/-! ### 2. Iwasawa's criterion & all-field simplicity of `PSL_n(K)` (`n ≥ 3`) and `PSp_{2m}(K)` -/

/-- Projective special linear group `PSL_n(K) := SL_n(K) ⧸ Z(SL_n(K))`. -/
abbrev ProjSL (n : ℕ) (K : Type u) [CommRing K] : Type u :=
  Matrix.SpecialLinearGroup (Fin n) K ⧸
    Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K)

/-- Projective symplectic group `PSp_{2m}(K) := Sp_{2m}(K) ⧸ Z(Sp_{2m}(K))`. -/
abbrev ProjSp (m : ℕ) (K : Type u) [CommRing K] : Type u :=
  SympMatGroup m K ⧸ Subgroup.center (SympMatGroup m K)

/-- K. Iwasawa's primitive-action simplicity criterion (1941). -/
theorem iwasawa_primitive_simplicity {G : Type u} {Ω : Type v} [Group G] [MulAction G Ω]
    (hfaith : ∀ g : G, (∀ x : Ω, g • x = x) → g = 1)
    (x₀ : Ω) (htrans : ∀ x : Ω, ∃ g : G, g • x₀ = x)
    (hmax : MulAction.stabilizer G x₀ ≠ ⊤ ∧
      ∀ H : Subgroup G, MulAction.stabilizer G x₀ < H → H = ⊤)
    (hperf : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤)
    (A : Subgroup G) (hAS : A ≤ MulAction.stabilizer G x₀)
    (hAnorm : ∀ s ∈ MulAction.stabilizer G x₀, ∀ a ∈ A, s * a * s⁻¹ ∈ A)
    (hAab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hAgen : Subgroup.closure {y : G | ∃ g : G, ∃ a ∈ A, y = g * a * g⁻¹} = ⊤) :
    IsSimpleGroup G := by
  have hnt : Nontrivial G := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    apply hmax.left
    rw [eq_top_iff]
    intro g _
    rw [Subsingleton.elim g 1]
    exact Subgroup.one_mem _
  refine ⟨fun N hN => ?_⟩
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  · right
    have hnot_le : ¬ N ≤ MulAction.stabilizer G x₀ := by
      intro hle
      have hex : ∃ n ∈ N, n ≠ 1 := by
        by_contra hall
        push Not at hall
        apply hbot
        rw [eq_bot_iff]
        intro n hn
        exact Subgroup.mem_bot.mpr (hall n hn)
      obtain ⟨n, hnN, hn1⟩ := hex
      have hmove : ∃ x : Ω, n • x ≠ x := by
        by_contra hfix
        push Not at hfix
        exact hn1 (hfaith n hfix)
      obtain ⟨x, hx⟩ := hmove
      obtain ⟨g, rfl⟩ := htrans x
      have hconj : g⁻¹ * n * g ∈ N := by
        have := hN.conj_mem n hnN g⁻¹
        simpa only [inv_inv] using this
      have hstab : (g⁻¹ * n * g) • x₀ = x₀ := hle hconj
      apply hx
      calc
        n • (g • x₀) = g • ((g⁻¹ * n * g) • x₀) := by
          simp only [mul_smul, smul_inv_smul]
        _ = g • x₀ := by rw [hstab]
    have hlt : MulAction.stabilizer G x₀ < MulAction.stabilizer G x₀ ⊔ N :=
      lt_of_le_of_ne le_sup_left (fun heq => hnot_le (heq ▸ le_sup_right))
    have hsup_top : (MulAction.stabilizer G x₀ ⊔ A) ⊔ N = ⊤ := by
      rw [sup_eq_left.mpr hAS]
      exact hmax.right _ hlt
    rw [sup_eq_left.mpr hAS] at hsup_top
    have hNA_top : N ⊔ A = ⊤ := by
      rw [eq_top_iff, ← hAgen, Subgroup.closure_le]
      rintro y ⟨g, a, haA, rfl⟩
      have hg : g ∈ ((MulAction.stabilizer G x₀ ⊔ N : Subgroup G) : Set G) := by
        change g ∈ MulAction.stabilizer G x₀ ⊔ N
        rw [hsup_top]; trivial
      rw [Subgroup.mul_normal] at hg
      obtain ⟨s, hsS, n, hnN, rfl⟩ := Set.mem_mul.mp hg
      have hsa : s * a * s⁻¹ ∈ A := hAnorm s hsS a haA
      have hn' : s * n * s⁻¹ ∈ N := hN.conj_mem n hnN s
      have heq : (s * n) * a * (s * n)⁻¹ = (s * n * s⁻¹) * (s * a * s⁻¹) * (s * n * s⁻¹)⁻¹ := by
        simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
      rw [heq]
      exact (N ⊔ A).mul_mem
        ((N ⊔ A).mul_mem (Subgroup.mem_sup_left hn') (Subgroup.mem_sup_right hsa))
        ((N ⊔ A).inv_mem (Subgroup.mem_sup_left hn'))
    have hquot_comm : ∀ q₁ q₂ : G ⧸ N, q₁ * q₂ = q₂ * q₁ := by
      intro q₁ q₂
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      have hg₁ : g₁ ∈ ((A ⊔ N : Subgroup G) : Set G) := by
        change g₁ ∈ A ⊔ N; rw [sup_comm, hNA_top]; trivial
      have hg₂ : g₂ ∈ ((A ⊔ N : Subgroup G) : Set G) := by
        change g₂ ∈ A ⊔ N; rw [sup_comm, hNA_top]; trivial
      rw [Subgroup.mul_normal] at hg₁ hg₂
      obtain ⟨a₁, ha₁, n₁, hn₁, rfl⟩ := Set.mem_mul.mp hg₁
      obtain ⟨a₂, ha₂, n₂, hn₂, rfl⟩ := Set.mem_mul.mp hg₂
      have hmk : ∀ a : G, ∀ n ∈ N, (QuotientGroup.mk (a * n) : G ⧸ N) = QuotientGroup.mk a := by
        intro a n hn
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).mpr hn, mul_one]
      rw [hmk a₁ n₁ hn₁, hmk a₂ n₂ hn₂, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
        hAab a₁ ha₁ a₂ ha₂]
    have hcomm_le : (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ : Subgroup G) ≤ N := by
      rw [Subgroup.commutator_le]
      intro x _ y _
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk (x * y * x⁻¹ * y⁻¹) = (1 : G ⧸ N)
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv, QuotientGroup.mk_inv, hquot_comm (QuotientGroup.mk x),
        mul_inv_cancel_right, mul_inv_cancel]
    rw [hperf] at hcomm_le
    exact top_le_iff.mp hcomm_le

/-! #### Shared projective space `ProjLine d K` and quotient action -/

private def projLineSetoid (d : ℕ) (K : Type u) [Field K] :
    Setoid {v : Fin d → K // v ≠ 0} where
  r u v := ∃ c : K, c ≠ 0 ∧ u.val = c • v.val
  iseqv :=
    { refl := fun _ => ⟨1, one_ne_zero, (one_smul K _).symm⟩
      symm := by
        rintro u v ⟨c, hc, h⟩
        exact ⟨c⁻¹, inv_ne_zero hc, by rw [h, inv_smul_smul₀ hc]⟩
      trans := by
        rintro u v w ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩
        exact ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, by rw [h₁, h₂, mul_smul]⟩ }

private abbrev ProjLine (d : ℕ) (K : Type u) [Field K] : Type u :=
  Quotient (projLineSetoid d K)

private def mkProjLine {d : ℕ} {K : Type u} [Field K] (v : Fin d → K) (hv : v ≠ 0) :
    ProjLine d K :=
  Quotient.mk (projLineSetoid d K) ⟨v, hv⟩

private lemma mkProjLine_eq_iff {d : ℕ} {K : Type u} [Field K]
    {u v : Fin d → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    mkProjLine u hu = mkProjLine v hv ↔ ∃ c : K, c ≠ 0 ∧ u = c • v :=
  Quotient.eq (r := projLineSetoid d K)

private lemma gl_mulVec_ne_zero {d : ℕ} {K : Type u} [Field K]
    (g : Matrix.GeneralLinearGroup (Fin d) K) {v : Fin d → K} (hv : v ≠ 0) :
    g.val *ᵥ v ≠ 0 := by
  intro h0
  apply hv
  have h1 := congrArg (g.inv *ᵥ ·) h0
  rw [Matrix.mulVec_mulVec, g.inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
  exact h1

@[instance_reducible]
private def glProjAction (d : ℕ) (K : Type u) [Field K] :
    MulAction (Matrix.GeneralLinearGroup (Fin d) K) (ProjLine d K) where
  smul g x := Quotient.liftOn x
    (fun v => mkProjLine (g.val *ᵥ v.val) (gl_mulVec_ne_zero g v.property))
    (fun u v ⟨c, hc, huv⟩ =>
      (mkProjLine_eq_iff _ _).mpr ⟨c, hc, by rw [huv, Matrix.mulVec_smul]⟩)
  one_smul x := by
    induction x using Quotient.ind with
    | _ v =>
      change mkProjLine _ _ = mkProjLine v.val v.property
      exact (mkProjLine_eq_iff _ _).mpr ⟨1, one_ne_zero, by
        simp only [Units.val_one, Matrix.one_mulVec, one_smul]⟩
  mul_smul g₁ g₂ x := by
    induction x using Quotient.ind with
    | _ v =>
      change mkProjLine _ _ = mkProjLine _ _
      exact (mkProjLine_eq_iff _ _).mpr ⟨1, one_ne_zero, by
        simp only [Units.val_mul, Matrix.mulVec_mulVec, one_smul]⟩

@[instance_reducible]
private def quotMulAction {G : Type u} {Ω : Type v} [Group G] (Z : Subgroup G) [Z.Normal]
    [MulAction G Ω] (hZ : ∀ z ∈ Z, ∀ x : Ω, z • x = x) :
    MulAction (G ⧸ Z) Ω where
  smul q x := Quotient.liftOn q (fun g : G => g • x) (fun g₁ g₂ hrel => by
    have hmem : g₁⁻¹ * g₂ ∈ Z := (QuotientGroup.leftRel_apply).mp hrel
    have heq : g₂ = g₁ * (g₁⁻¹ * g₂) := by simp only [mul_inv_cancel_left]
    rw [heq, mul_smul, hZ _ hmem x])
  one_smul x := one_smul G x
  mul_smul q₁ q₂ x := by
    induction q₁ using Quotient.ind with
    | _ g₁ =>
      induction q₂ using Quotient.ind with
      | _ g₂ => exact mul_smul g₁ g₂ x

/-! #### `SL_n(K)` perfectness, center, and `PSL_n(K)` simplicity (`3 ≤ n`) -/

private def slTransvec {n : ℕ} {K : Type u} [CommRing K]
    (i j : Fin n) (hij : i ≠ j) (c : K) : Matrix.SpecialLinearGroup (Fin n) K :=
  ⟨Matrix.transvection i j c, Matrix.det_transvection_of_ne i j hij c⟩

private lemma slTransvec_add {n : ℕ} {K : Type u} [CommRing K]
    (i j : Fin n) (hij : i ≠ j) (c d : K) :
    slTransvec i j hij c * slTransvec i j hij d = slTransvec i j hij (c + d) := by
  apply Subtype.ext
  exact Matrix.transvection_mul_transvection_same i j hij c d

private lemma slTransvec_zero {n : ℕ} {K : Type u} [CommRing K]
    (i j : Fin n) (hij : i ≠ j) :
    slTransvec i j hij (0 : K) = 1 := by
  apply Subtype.ext
  change Matrix.transvection i j (0 : K) = 1
  exact Matrix.transvection_zero i j

private lemma slTransvec_inv {n : ℕ} {K : Type u} [CommRing K]
    (i j : Fin n) (hij : i ≠ j) (c : K) :
    (slTransvec i j hij c)⁻¹ = slTransvec i j hij (-c) := by
  rw [inv_eq_iff_mul_eq_one, slTransvec_add, add_neg_cancel, slTransvec_zero]

private lemma matrix_single_mul_single_ne {n : ℕ} {K : Type u} [CommRing K]
    {i j k l : Fin n} (h : j ≠ k) (a b : K) :
    Matrix.single i j a * Matrix.single k l b = 0 := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases ht : j = t
  · subst ht; simp only [h.symm, false_and, ↓reduceIte, mul_zero]
  · simp only [ht, and_false, ↓reduceIte, zero_mul]

private lemma slTransvec_commutator {n : ℕ} {K : Type u} [CommRing K]
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) (c : K) :
    slTransvec i k hik c * slTransvec k j hkj 1 *
      (slTransvec i k hik c)⁻¹ * (slTransvec k j hkj 1)⁻¹ = slTransvec i j hij c := by
  rw [slTransvec_inv, slTransvec_inv]
  apply Subtype.ext
  change Matrix.transvection i k c * Matrix.transvection k j 1 *
      Matrix.transvection i k (-c) * Matrix.transvection k j (-1) = Matrix.transvection i j c
  have h1 : Matrix.transvection i k c * Matrix.transvection k j 1 =
      1 + Matrix.single i k c + Matrix.single k j 1 + Matrix.single i j c := by
    simp only [Matrix.transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.single_mul_single_same, mul_one]
    abel
  have h2 : Matrix.transvection i k (-c) * Matrix.transvection k j (-1) =
      1 + Matrix.single i k (-c) + Matrix.single k j (-1) + Matrix.single i j c := by
    simp only [Matrix.transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.single_mul_single_same, mul_neg, mul_one, neg_neg]
    abel
  rw [Matrix.mul_assoc, h1, h2]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.single_mul_single_same,
    matrix_single_mul_single_ne hik.symm,
    matrix_single_mul_single_ne hij.symm, matrix_single_mul_single_ne hkj.symm]
  ext a b
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    Matrix.zero_apply]
  split_ifs <;> ring

private lemma sl_diag_two_in_transvec_closure {n : ℕ} {K : Type u} [Field K]
    {i j : Fin n} (hij : i ≠ j) {a : K} (ha : a ≠ 0) :
    (⟨Matrix.diagonal fun k => if k = i then a else if k = j then a⁻¹ else 1, by
      rw [Matrix.det_diagonal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
          (if k = i then a else if k = j then a⁻¹ else 1) = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).left
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).right).left
        simp only [hki, hkj, ↓reduceIte]
      rw [hrest, mul_one]
      simp only [↓reduceIte, hij.symm, mul_inv_cancel₀ ha]⟩ :
      Matrix.SpecialLinearGroup (Fin n) K) ∈
      Subgroup.closure {t : Matrix.SpecialLinearGroup (Fin n) K |
        ∃ (p q : Fin n) (hpq : p ≠ q) (c : K), t = slTransvec p q hpq c} := by
  set T := Subgroup.closure {t : Matrix.SpecialLinearGroup (Fin n) K |
    ∃ (p q : Fin n) (hpq : p ≠ q) (c : K), t = slTransvec p q hpq c}
  let W (x : K) : Matrix.SpecialLinearGroup (Fin n) K :=
    slTransvec i j hij x * slTransvec j i hij.symm (-x⁻¹) * slTransvec i j hij x
  have hW_mem : ∀ x : K, W x ∈ T := fun x =>
    T.mul_mem (T.mul_mem (Subgroup.subset_closure ⟨i, j, hij, x, rfl⟩)
      (Subgroup.subset_closure ⟨j, i, hij.symm, -x⁻¹, rfl⟩))
      (Subgroup.subset_closure ⟨i, j, hij, x, rfl⟩)
  have hW_val : ∀ x : K, x ≠ 0 → (W x).val =
      Matrix.of fun r s =>
        if r = i ∧ s = j then x
        else if r = j ∧ s = i then -x⁻¹
        else if r = s ∧ r ≠ i ∧ r ≠ j then 1
        else 0 := by
    intro x hx
    ext r s
    change (Matrix.transvection i j x * Matrix.transvection j i (-x⁻¹) *
      Matrix.transvection i j x) r s = _
    simp only [Matrix.transvection, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.single_mul_single_same, matrix_single_mul_single_ne hij.symm,
      Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Matrix.zero_apply, Matrix.of_apply]
    by_cases hri : r = i
    · subst hri
      by_cases hsj : s = j
      · subst hsj
        simp only [hij, hij.symm, ↓reduceIte, and_self, false_and, and_false,
          mul_neg, neg_mul, mul_inv_cancel₀ hx]
        ring
      · by_cases hsi : s = r
        · subst hsi
          simp only [hij, hij.symm, ne_eq, not_true_eq_false, ↓reduceIte, and_self, false_and,
            and_false, mul_neg, mul_inv_cancel₀ hx]
          ring
        · simp only [hij, hij.symm, hsj, Ne.symm hsj, hsi, Ne.symm hsi, ↓reduceIte, and_false,
            false_and]
          ring
    · by_cases hrj : r = j
      · subst hrj
        by_cases hsi : s = i
        · subst hsi
          simp only [hij, hij.symm, ↓reduceIte, and_self, false_and, and_false]
          ring
        · by_cases hsj : s = r
          · subst hsj
            simp only [hij, hij.symm, ne_eq, not_true_eq_false, ↓reduceIte, and_self, false_and,
              and_false, neg_mul, inv_mul_cancel₀ hx]
            ring
          · simp only [hij, hij.symm, hsi, Ne.symm hsi, hsj, Ne.symm hsj, ↓reduceIte, and_false,
              false_and]
            ring
      · simp only [hri, hrj, Ne.symm hri, Ne.symm hrj, ne_eq, not_false_eq_true, false_and,
          ↓reduceIte, and_true]
        ring
  have hdet_diag : (Matrix.diagonal fun k => if k = i then a else if k = j then a⁻¹ else 1).det =
      1 := by
    rw [Matrix.det_diagonal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
        (if k = i then a else if k = j then a⁻¹ else 1) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).left
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).right).left
      simp only [hki, hkj, ↓reduceIte]
    rw [hrest, mul_one]
    simp only [↓reduceIte, hij.symm, mul_inv_cancel₀ ha]
  have hprod : W a * W (-1) =
      ⟨Matrix.diagonal fun k => if k = i then a else if k = j then a⁻¹ else 1, hdet_diag⟩ := by
    apply Subtype.ext
    change (W a).val * (W (-1)).val = _
    rw [hW_val a ha, hW_val (-1) (neg_ne_zero.mpr one_ne_zero)]
    ext r s
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hri : r = i
    · subst hri
      rw [Finset.sum_eq_single j]
      · simp only [hij.symm, ↓reduceIte, and_self, true_and, false_and, inv_neg, inv_one, neg_neg]
        by_cases hsr : r = s
        · subst hsr; simp only [↓reduceIte, mul_one]
        · simp only [hsr, Ne.symm hsr, ne_eq, not_true_eq_false, and_false, ↓reduceIte, mul_zero]
      · intro k _ hkj
        simp only [hij, hkj, and_false, false_and, ↓reduceIte]
        simp only [ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hrj : r = j
      · subst hrj
        rw [Finset.sum_eq_single i]
        · simp only [hij, hij.symm, ↓reduceIte, and_self, true_and, false_and]
          by_cases hsr : r = s
          · subst hsr; simp only [↓reduceIte, mul_neg, mul_one, neg_neg]
          · simp only [hsr, Ne.symm hsr, ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte,
              mul_zero]
        · intro k _ hki
          simp only [hij.symm, hki, and_false, false_and, ↓reduceIte]
          simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single r]
        · simp only [hri, hrj, ne_eq, not_false_eq_true, false_and, and_self, and_true, ↓reduceIte,
            one_mul]
        · intro k _ hkr
          simp only [hri, hrj, false_and, hkr.symm, ↓reduceIte, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hprod]
  exact T.mul_mem (hW_mem a) (hW_mem (-1))

private lemma sl_eq_closure_transvec {n : ℕ} {K : Type u} [Field K] :
    Subgroup.closure {t : Matrix.SpecialLinearGroup (Fin n) K |
      ∃ (i j : Fin n) (hij : i ≠ j) (c : K), t = slTransvec i j hij c} = ⊤ := by
  set T := Subgroup.closure {t : Matrix.SpecialLinearGroup (Fin n) K |
    ∃ (i j : Fin n) (hij : i ≠ j) (c : K), t = slTransvec i j hij c}
  rw [eq_top_iff]
  intro g _
  obtain ⟨L₁, L₂, D, hg⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec g.val
  have hL_in : ∀ L : List (Matrix.TransvectionStruct (Fin n) K),
      (⟨(L.map Matrix.TransvectionStruct.toMatrix).prod,
        Matrix.TransvectionStruct.det_toMatrix_prod L⟩ :
        Matrix.SpecialLinearGroup (Fin n) K) ∈ T := by
    intro L
    induction L with
    | nil => exact T.one_mem
    | cons t L ih =>
      have heq : (⟨((t :: L).map Matrix.TransvectionStruct.toMatrix).prod,
          Matrix.TransvectionStruct.det_toMatrix_prod (t :: L)⟩ :
          Matrix.SpecialLinearGroup (Fin n) K) =
          slTransvec t.i t.j t.hij t.c *
            ⟨(L.map Matrix.TransvectionStruct.toMatrix).prod,
              Matrix.TransvectionStruct.det_toMatrix_prod L⟩ := Subtype.ext rfl
      rw [heq]
      exact T.mul_mem (Subgroup.subset_closure ⟨t.i, t.j, t.hij, t.c, rfl⟩) ih
  have hDdet : (Matrix.diagonal D).det = 1 := by
    have h1 := g.property
    rw [hg, Matrix.det_mul, Matrix.det_mul, Matrix.TransvectionStruct.det_toMatrix_prod,
      Matrix.TransvectionStruct.det_toMatrix_prod, one_mul, mul_one] at h1
    exact h1
  let dSL : Matrix.SpecialLinearGroup (Fin n) K := ⟨Matrix.diagonal D, hDdet⟩
  have hdSL_in : dSL ∈ T := by
    have hind : ∀ k ≤ n, ∀ (f : Fin n → K) (hf : (Matrix.diagonal f).det = 1),
        (∀ i : Fin n, i.val < k → f i = 1) →
        (⟨Matrix.diagonal f, hf⟩ : Matrix.SpecialLinearGroup (Fin n) K) ∈ T := by
      intro k hk
      suffices h : ∀ r, r ≤ n → ∀ (f : Fin n → K) (hf : (Matrix.diagonal f).det = 1),
          (∀ i : Fin n, i.val < n - r → f i = 1) →
          (⟨Matrix.diagonal f, hf⟩ : Matrix.SpecialLinearGroup (Fin n) K) ∈ T by
        exact fun f hf h1 => h (n - k) (Nat.sub_le n k) f hf
          (by intro i hi; exact h1 i (by omega))
      intro r
      induction r with
      | zero =>
        intro _ f hf h1
        have hfeq : f = fun _ => 1 := funext fun i => h1 i (by omega)
        have heq : (⟨Matrix.diagonal f, hf⟩ : Matrix.SpecialLinearGroup (Fin n) K) =
            (1 : Matrix.SpecialLinearGroup (Fin n) K) := by
          apply Subtype.ext
          change Matrix.diagonal f = 1
          rw [hfeq, Matrix.diagonal_one]
        rw [heq]; exact T.one_mem
      | succ r ih =>
        intro hr f hf h1
        by_cases hr0 : r = 0
        · subst hr0
          have hfeq : f = fun _ => 1 := by
            ext i
            by_cases hi : i.val < n - 1
            · exact h1 i hi
            · have hlast : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              have hprod : ∏ j : Fin n, f j = 1 := by rw [← Matrix.det_diagonal]; exact hf
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at hprod
              have hrest : ∏ j ∈ Finset.univ.erase i, f j = 1 := by
                refine Finset.prod_eq_one fun j hj => h1 j ?_
                have hne : j ≠ i := (Finset.mem_erase.mp hj).left
                have : j.val ≠ n - 1 := fun hv => hne (hlast ▸ Fin.ext hv)
                omega
              rw [hrest, mul_one] at hprod
              exact hprod
          have heq : (⟨Matrix.diagonal f, hf⟩ : Matrix.SpecialLinearGroup (Fin n) K) =
              (1 : Matrix.SpecialLinearGroup (Fin n) K) := by
            apply Subtype.ext
            change Matrix.diagonal f = 1
            rw [hfeq, Matrix.diagonal_one]
          rw [heq]; exact T.one_mem
        · let i₀ : Fin n := ⟨n - (r + 1), by omega⟩
          let j₀ : Fin n := ⟨n - 1, by omega⟩
          have hij : i₀ ≠ j₀ := fin_ne_of_val_ne (by dsimp only [i₀, j₀]; omega)
          have hfi₀ : f i₀ ≠ 0 := by
            intro h0
            have hprod : ∏ j : Fin n, f j = 1 := by rw [← Matrix.det_diagonal]; exact hf
            rw [Finset.prod_eq_zero (Finset.mem_univ i₀) h0] at hprod
            exact zero_ne_one hprod
          let step : Matrix.SpecialLinearGroup (Fin n) K :=
            ⟨Matrix.diagonal fun k => if k = i₀ then f i₀ else if k = j₀ then (f i₀)⁻¹ else 1, by
              rw [Matrix.det_diagonal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
                ← Finset.mul_prod_erase _ _
                  (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩)]
              have hrest : ∏ k ∈ (Finset.univ.erase i₀).erase j₀,
                  (if k = i₀ then f i₀ else if k = j₀ then (f i₀)⁻¹ else 1) = 1 := by
                refine Finset.prod_eq_one fun k hk => ?_
                have hkj : k ≠ j₀ := (Finset.mem_erase.mp hk).left
                have hki : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).right).left
                simp only [hki, hkj, ↓reduceIte]
              rw [hrest, mul_one]
              simp only [↓reduceIte, hij.symm, mul_inv_cancel₀ hfi₀]⟩
          have hstep_in : step ∈ T := sl_diag_two_in_transvec_closure hij hfi₀
          let f' : Fin n → K := fun k =>
            if k = i₀ then 1 else if k = j₀ then f i₀ * f j₀ else f k
          have hf'_mul : step.val * Matrix.diagonal f' = Matrix.diagonal f := by
            change Matrix.diagonal _ * Matrix.diagonal f' = Matrix.diagonal f
            rw [Matrix.diagonal_mul_diagonal]
            congr 1; ext k
            by_cases hki : k = i₀
            · subst hki; simp only [f', ↓reduceIte, mul_one]
            · by_cases hkj : k = j₀
              · subst hkj; simp only [f', hki, ↓reduceIte, inv_mul_cancel_left₀ hfi₀]
              · simp only [f', hki, hkj, ↓reduceIte, one_mul]
          have hf'_det : (Matrix.diagonal f').det = 1 := by
            have := congrArg Matrix.det hf'_mul
            rw [Matrix.det_mul, step.property, one_mul, hf] at this
            exact this
          have hf'_in : (⟨Matrix.diagonal f', hf'_det⟩ : Matrix.SpecialLinearGroup (Fin n) K) ∈ T :=
            ih (by omega) f' hf'_det fun k hk => by
              by_cases hki : k = i₀
              · subst hki; simp only [f', ↓reduceIte]
              · have hkj : k ≠ j₀ := fin_ne_of_val_ne (by dsimp only [j₀]; omega)
                have hklt : k.val < n - (r + 1) := by
                  have hne : k.val ≠ n - (r + 1) := fun h => hki (Fin.ext h)
                  omega
                simp only [f', hki, hkj, ↓reduceIte, h1 k hklt]
          have hmul_eq : (⟨Matrix.diagonal f, hf⟩ : Matrix.SpecialLinearGroup (Fin n) K) =
              step * ⟨Matrix.diagonal f', hf'_det⟩ := Subtype.ext hf'_mul.symm
          rw [hmul_eq]
          exact T.mul_mem hstep_in hf'_in
    exact hind 0 (Nat.zero_le n) D hDdet (fun _ hi => absurd hi (Nat.not_lt_zero _))
  have hg_eq : g =
      ⟨(L₁.map Matrix.TransvectionStruct.toMatrix).prod,
        Matrix.TransvectionStruct.det_toMatrix_prod L₁⟩ * dSL *
      ⟨(L₂.map Matrix.TransvectionStruct.toMatrix).prod,
        Matrix.TransvectionStruct.det_toMatrix_prod L₂⟩ := Subtype.ext hg
  rw [hg_eq]
  exact T.mul_mem (T.mul_mem (hL_in L₁) hdSL_in) (hL_in L₂)

private lemma mem_center_sl_iff {n : ℕ} {K : Type u} [Field K] (hn : 1 ≤ n)
    (g : Matrix.SpecialLinearGroup (Fin n) K) :
    g ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K) ↔
      ∃ c : K, c ^ n = 1 ∧ g.val = c • 1 := by
  constructor
  · intro hg
    rw [Subgroup.mem_center_iff] at hg
    have hoff : ∀ i j : Fin n, i ≠ j → g.val i j = 0 := by
      intro i j hij
      have hcomm := congrArg Subtype.val (hg (slTransvec j i hij.symm 1))
      change Matrix.transvection j i 1 * g.val = g.val * Matrix.transvection j i 1 at hcomm
      have hji := congrFun (congrFun hcomm i) i
      rw [Matrix.transvection_mul_apply_of_ne j i i i hij 1 g.val,
        Matrix.mul_transvection_apply_same j i i 1 g.val, one_mul] at hji
      linear_combination -hji
    have hdiag : ∀ i j : Fin n, g.val i i = g.val j j := by
      intro i j
      by_cases hij : i = j
      · rw [hij]
      · have hcomm := congrArg Subtype.val (hg (slTransvec i j hij 1))
        change Matrix.transvection i j 1 * g.val = g.val * Matrix.transvection i j 1 at hcomm
        have hij_eq := congrFun (congrFun hcomm i) j
        rw [Matrix.transvection_mul_apply_same i j j 1 g.val,
          Matrix.mul_transvection_apply_same i j i 1 g.val, one_mul, one_mul] at hij_eq
        linear_combination -hij_eq
    let c : K := g.val ⟨0, by omega⟩ ⟨0, by omega⟩
    have hmat : g.val = c • 1 := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, c, hdiag i ⟨0, by omega⟩]
      · simp only [hij, ↓reduceIte, hoff i j hij]
    refine ⟨c, ?_, hmat⟩
    have hdet := g.property
    rw [hmat, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet
    exact hdet
  · rintro ⟨c, _, hmat⟩
    rw [Subgroup.mem_center_iff]
    intro k
    apply Subtype.ext
    change k.val * g.val = g.val * k.val
    rw [hmat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

private lemma sl_exists_map_pair {n : ℕ} {K : Type u} [Field K] (hn : 3 ≤ n)
    {u v : Fin n → K} (hu : u ≠ 0) (hlin : ∀ c : K, v ≠ c • u) :
    ∃ g : Matrix.SpecialLinearGroup (Fin n) K,
      g.val *ᵥ Pi.single ⟨0, by omega⟩ 1 = u ∧ g.val *ᵥ Pi.single ⟨1, by omega⟩ 1 = v := by
  let idx0 : Fin n := ⟨0, by omega⟩
  let idx1 : Fin n := ⟨1, by omega⟩
  let idx2 : Fin n := ⟨2, by omega⟩
  have h01 : idx0 ≠ idx1 := fin_ne_of_val_ne (by dsimp only [idx0, idx1]; omega)
  have h02 : idx0 ≠ idx2 := fin_ne_of_val_ne (by dsimp only [idx0, idx2]; omega)
  have h12 : idx1 ≠ idx2 := fin_ne_of_val_ne (by dsimp only [idx1, idx2]; omega)
  have hex0 : ∃ i₀ : Fin n, u i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hu (funext hall)
  have hperm_swap : ∀ (idx i : Fin n) (w : Fin n → K),
      ((permMatrixUnit K (Equiv.swap idx i)).val *ᵥ w) idx = w i := fun idx i w => by
    simp only [permMatrixUnit, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single i]
    · simp only [Equiv.swap_apply_right, ↓reduceIte, one_mul]
    · intro k _ hk
      have hne : idx ≠ Equiv.swap idx i k := fun h => hk (by
        have := Equiv.swap_apply_right idx i
        exact (Equiv.swap idx i).injective (h.symm.trans this.symm))
      simp only [hne, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcol_elim : ∀ (idx : Fin n) (w : Fin n → K) (hw : w idx ≠ 0),
      ∃ L : Matrix.GeneralLinearGroup (Fin n) K,
        L.val *ᵥ w = Pi.single idx 1 ∧
        ∀ j : Fin n, j ≠ idx → L.val *ᵥ Pi.single j 1 = Pi.single j 1 := fun idx w hw => by
    let colMat : K → (Fin n → K) → Matrix (Fin n) (Fin n) K := fun d c => Matrix.of fun a b =>
      if a = b then if a = idx then d else 1 else if b = idx then c a else 0
    have hmul_id : ∀ (d₁ d₂ : K) (c₁ c₂ : Fin n → K), d₁ * d₂ = 1 →
        (∀ a ≠ idx, c₂ a + c₁ a * d₂ = 0) → colMat d₁ c₁ * colMat d₂ c₂ = 1 :=
      fun d₁ d₂ c₁ c₂ hd hc => by
        ext a b; simp only [colMat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
        by_cases ha : a = idx
        · subst a; rw [Finset.sum_eq_single idx]
          · by_cases hb : idx = b
            · subst b; simp only [↓reduceIte, hd]
            · simp only [hb, Ne.symm hb, ↓reduceIte, mul_zero]
          · intro k _ hk; simp only [hk, Ne.symm hk, ↓reduceIte, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm ha, Finset.mem_univ idx⟩)]
          have hrest : ∑ k ∈ (Finset.univ.erase a).erase idx,
              (if a = k then if a = idx then d₁ else 1 else if k = idx then c₁ a else 0) *
              (if k = b then if k = idx then d₂ else 1 else if b = idx then c₂ k else 0) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hk0 : k ≠ idx := (Finset.mem_erase.mp hk).left
            have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).right).left
            simp only [hka.symm, hk0, ↓reduceIte, zero_mul]
          rw [hrest, add_zero]
          by_cases hb : b = idx
          · subst hb; simp only [ha, ↓reduceIte, one_mul, hc a ha]
          · by_cases hab : a = b
            · subst hab; simp only [ha, Ne.symm ha, ↓reduceIte, one_mul, mul_zero, add_zero]
            · simp only [ha, hb, hab, Ne.symm hb, ↓reduceIte, mul_zero, add_zero]
    let L : Matrix.GeneralLinearGroup (Fin n) K :=
      { val := colMat (w idx)⁻¹ (fun a => -w a * (w idx)⁻¹)
        inv := colMat (w idx) w
        val_inv := hmul_id _ _ _ _ (inv_mul_cancel₀ hw) fun a _ => by
          rw [mul_assoc, inv_mul_cancel₀ hw, mul_one, add_neg_cancel]
        inv_val := hmul_id _ _ _ _ (mul_inv_cancel₀ hw) fun a _ => by
          rw [mul_comm (w a), neg_mul, mul_comm (w idx)⁻¹, neg_add_cancel] }
    refine ⟨L, ?_, fun j hj => by
      ext a; simp only [L, colMat, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.of_apply,
        Pi.single_apply, hj, ↓reduceIte]
      by_cases ha : a = j
      · subst ha; simp only [hj, ↓reduceIte]
      · simp only [ha, ↓reduceIte]⟩
    ext a; simp only [L, colMat, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.single_apply]
    by_cases ha : a = idx
    · subst a; rw [Finset.sum_eq_single idx]
      · simp only [↓reduceIte, inv_mul_cancel₀ hw]
      · intro k _ hk; simp only [hk, Ne.symm hk, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm ha, Finset.mem_univ idx⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase a).erase idx,
          (if a = k then if a = idx then (w idx)⁻¹ else 1
            else if k = idx then -w a * (w idx)⁻¹ else 0) * w k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk0 : k ≠ idx := (Finset.mem_erase.mp hk).left
        have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).right).left
        simp only [hka.symm, hk0, ↓reduceIte, zero_mul]
      rw [hrest, add_zero]; simp only [ha, ↓reduceIte, one_mul]
      rw [mul_assoc, inv_mul_cancel₀ hw, mul_one, add_neg_cancel]
  obtain ⟨i₀, hi₀⟩ := hex0
  let P₀ : Matrix.GeneralLinearGroup (Fin n) K := permMatrixUnit K (Equiv.swap idx0 i₀)
  let u₁ : Fin n → K := P₀.val *ᵥ u
  have hu₁0 : u₁ idx0 ≠ 0 := by rw [show u₁ idx0 = u i₀ from hperm_swap idx0 i₀ u]; exact hi₀
  obtain ⟨L₁, hL₁u, _⟩ := hcol_elim idx0 u₁ hu₁0
  let A₁ : Matrix.GeneralLinearGroup (Fin n) K := L₁ * P₀
  have hA₁u : A₁.val *ᵥ u = Pi.single idx0 1 := by
    change (L₁.val * P₀.val) *ᵥ u = Pi.single idx0 1; rw [← Matrix.mulVec_mulVec]; exact hL₁u
  let v₁ : Fin n → K := A₁.val *ᵥ v
  have hex1 : ∃ i₁ : Fin n, i₁ ≠ idx0 ∧ v₁ i₁ ≠ 0 := by
    by_contra hall; push Not at hall; apply hlin (v₁ idx0)
    have hv1_eq : v₁ = v₁ idx0 • Pi.single idx0 1 := by
      ext k; by_cases hk : k = idx0
      · subst hk; simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      · simp only [Pi.smul_apply, Pi.single_eq_of_ne hk, smul_eq_mul, mul_zero, hall k hk]
    have hmul := congrArg (A₁.inv *ᵥ ·) hv1_eq
    rw [Matrix.mulVec_mulVec, A₁.inv_val, Matrix.one_mulVec, Matrix.mulVec_smul, ← hA₁u,
      Matrix.mulVec_mulVec, A₁.inv_val, Matrix.one_mulVec] at hmul
    exact hmul
  obtain ⟨i₁, hi₁0, hi₁⟩ := hex1
  let P₁ : Matrix.GeneralLinearGroup (Fin n) K := permMatrixUnit K (Equiv.swap idx1 i₁)
  have hP₁e0 : P₁.val *ᵥ Pi.single idx0 1 = Pi.single idx0 1 := by
    ext a
    simp only [P₁, permMatrixUnit, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.of_apply,
      Pi.single_apply, Equiv.swap_apply_of_ne_of_ne h01 hi₁0.symm]
  let v₂ : Fin n → K := P₁.val *ᵥ v₁
  have hv₂1 : v₂ idx1 ≠ 0 := by rw [show v₂ idx1 = v₁ i₁ from hperm_swap idx1 i₁ v₁]; exact hi₁
  obtain ⟨L₂, hL₂v₂, hL₂e⟩ := hcol_elim idx1 v₂ hv₂1
  have hL₂e0 : L₂.val *ᵥ Pi.single idx0 1 = Pi.single idx0 1 := hL₂e idx0 h01
  let M : Matrix.GeneralLinearGroup (Fin n) K := (L₂ * P₁ * A₁)⁻¹
  have hMe0 : M.val *ᵥ Pi.single idx0 1 = u := by
    have h : (L₂ * P₁ * A₁).val *ᵥ u = Pi.single idx0 1 := by
      simp only [Units.val_mul, ← Matrix.mulVec_mulVec, hA₁u, hP₁e0, hL₂e0]
    rw [← h, Matrix.mulVec_mulVec]
    change (M * (L₂ * P₁ * A₁)).val *ᵥ u = u
    rw [inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  have hMe1 : M.val *ᵥ Pi.single idx1 1 = v := by
    have h : (L₂ * P₁ * A₁).val *ᵥ v = Pi.single idx1 1 := by
      simp only [Units.val_mul, ← Matrix.mulVec_mulVec]
      exact hL₂v₂
    rw [← h, Matrix.mulVec_mulVec]
    change (M * (L₂ * P₁ * A₁)).val *ᵥ v = v
    rw [inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  have hMdet : M.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det M.val).mp M.isUnit |>.ne_zero
  let Dscale : Matrix (Fin n) (Fin n) K :=
    Matrix.diagonal fun k => if k = idx2 then (M.val.det)⁻¹ else 1
  have hDdet : Dscale.det = (M.val.det)⁻¹ := det_diagonal_single_ite idx2 (M.val.det)⁻¹
  refine ⟨⟨M.val * Dscale, by rw [Matrix.det_mul, hDdet, mul_inv_cancel₀ hMdet]⟩, ?_, ?_⟩
  · change (M.val * Dscale) *ᵥ Pi.single idx0 1 = u
    rw [← Matrix.mulVec_mulVec]
    have hd0 : Dscale *ᵥ Pi.single idx0 1 = Pi.single idx0 1 := by
      ext a
      simp only [Dscale, Matrix.mulVec_diagonal, Pi.single_apply]
      by_cases ha : a = idx0
      · subst ha; simp only [h02, ↓reduceIte, mul_one]
      · simp only [ha, ↓reduceIte, mul_zero]
    rw [hd0, hMe0]
  · change (M.val * Dscale) *ᵥ Pi.single idx1 1 = v
    rw [← Matrix.mulVec_mulVec]
    have hd1 : Dscale *ᵥ Pi.single idx1 1 = Pi.single idx1 1 := by
      ext a
      simp only [Dscale, Matrix.mulVec_diagonal, Pi.single_apply]
      by_cases ha : a = idx1
      · subst ha; simp only [h12, ↓reduceIte, mul_one]
      · simp only [ha, ↓reduceIte, mul_zero]
    rw [hd1, hMe1]

/-- Jordan–Dickson–Iwasawa all-field simplicity of `PSL_n(K)` for every `3 ≤ n`. -/
theorem projSL_isSimpleGroup_all_fields (n : ℕ) (K : Type u) [Field K] (hn : 3 ≤ n) :
    ⁅(⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin n) K)),
      (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin n) K))⁆ = ⊤ ∧
    (∀ g : Matrix.SpecialLinearGroup (Fin n) K,
      g ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K) ↔
        ∃ c : K, c ^ n = 1 ∧ g.val = c • 1) ∧
    IsSimpleGroup (ProjSL n K) := by
  have hperf_SL :
      (⁅(⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin n) K)),
        (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin n) K))⁆ :
        Subgroup (Matrix.SpecialLinearGroup (Fin n) K)) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have hg : g ∈ Subgroup.closure {t : Matrix.SpecialLinearGroup (Fin n) K |
        ∃ (i j : Fin n) (hij : i ≠ j) (c : K), t = slTransvec i j hij c} := by
      rw [sl_eq_closure_transvec]; trivial
    refine Subgroup.closure_induction (p := fun x _ => x ∈
        (⁅(⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin n) K)),
          (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin n) K))⁆ :
          Subgroup (Matrix.SpecialLinearGroup (Fin n) K)))
      ?_ (Subgroup.one_mem _) (fun _ _ _ _ hx hy => Subgroup.mul_mem _ hx hy)
      (fun _ _ hx => Subgroup.inv_mem _ hx) hg
    rintro _ ⟨i, j, hij, c, rfl⟩
    have hex_k : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
      by_cases h0 : (⟨0, by omega⟩ : Fin n) ≠ i ∧ (⟨0, by omega⟩ : Fin n) ≠ j
      · exact ⟨⟨0, by omega⟩, h0⟩
      · by_cases h1 : (⟨1, by omega⟩ : Fin n) ≠ i ∧ (⟨1, by omega⟩ : Fin n) ≠ j
        · exact ⟨⟨1, by omega⟩, h1⟩
        · refine ⟨⟨2, by omega⟩, ?_, ?_⟩
          · intro h; apply h0; constructor
            · intro h'; have := congrArg Fin.val (h.trans h'.symm); dsimp only at this; omega
            · intro h'; apply h1; constructor
              · intro h''; have := congrArg Fin.val (h.trans h''.symm); dsimp only at this; omega
              · intro h''; have := congrArg Fin.val (h'.trans h''.symm); dsimp only at this; omega
          · intro h; apply h0; constructor
            · intro h'; apply h1; constructor
              · intro h''; have := congrArg Fin.val (h'.trans h''.symm); dsimp only at this; omega
              · intro h''; have := congrArg Fin.val (h.trans h''.symm); dsimp only at this; omega
            · intro h'; have := congrArg Fin.val (h.trans h'.symm); dsimp only at this; omega
    obtain ⟨k, hki, hkj⟩ := hex_k
    rw [← slTransvec_commutator hij hki.symm hkj c]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hcenter := mem_center_sl_iff (by omega : 1 ≤ n) (K := K)
  refine ⟨hperf_SL, hcenter, ?_⟩
  let _ : MulAction (Matrix.GeneralLinearGroup (Fin n) K) (ProjLine n K) := glProjAction n K
  let _ : MulAction (Matrix.SpecialLinearGroup (Fin n) K) (ProjLine n K) :=
    MulAction.compHom (ProjLine n K) Matrix.SpecialLinearGroup.toGL
  have hZ_act : ∀ z ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K),
      ∀ x : ProjLine n K, z • x = x := by
    intro z hz x
    obtain ⟨c, hcn, hmat⟩ := (hcenter z).mp hz
    have hc0 : c ≠ 0 := fun h0 => by
      rw [h0, zero_pow (by omega : n ≠ 0)] at hcn; exact zero_ne_one hcn
    induction x using Quotient.ind with
    | _ v =>
      change mkProjLine (z.val *ᵥ v.val) _ = mkProjLine v.val v.property
      exact (mkProjLine_eq_iff _ _).mpr ⟨c, hc0, by
        rw [hmat, Matrix.smul_mulVec, Matrix.one_mulVec]⟩
  let _ : MulAction (ProjSL n K) (ProjLine n K) :=
    quotMulAction (Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K)) hZ_act
  have hfaith : ∀ q : ProjSL n K, (∀ x : ProjLine n K, q • x = x) → q = 1 := by
    intro q hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [QuotientGroup.eq_one_iff, hcenter]
    have hscale : ∀ v : Fin n → K, v ≠ 0 → ∃ c : K, g.val *ᵥ v = c • v := by
      intro v hv
      have hqv := hq (mkProjLine v hv)
      change mkProjLine (g.val *ᵥ v) _ = mkProjLine v hv at hqv
      obtain ⟨c, _, hc⟩ := (mkProjLine_eq_iff _ _).mp hqv
      exact ⟨c, hc⟩
    obtain ⟨c, hmat⟩ := matrix_eq_smul_one_of_scale (by omega) g.val hscale
    refine ⟨c, ?_, hmat⟩
    have hdet := g.property
    rw [hmat, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet
    exact hdet
  let idx0 : Fin n := ⟨0, by omega⟩
  let idx1 : Fin n := ⟨1, by omega⟩
  have h01 : idx0 ≠ idx1 := fin_ne_of_val_ne (by dsimp only [idx0, idx1]; omega)
  have he0_ne : (Pi.single idx0 (1 : K) : Fin n → K) ≠ 0 := fun h => by
    have := congrFun h idx0; simp only [Pi.single_eq_same, Pi.zero_apply] at this
    exact one_ne_zero this
  have he1_ne : (Pi.single idx1 (1 : K) : Fin n → K) ≠ 0 := fun h => by
    have := congrFun h idx1; simp only [Pi.single_eq_same, Pi.zero_apply] at this
    exact one_ne_zero this
  let x₀ : ProjLine n K := mkProjLine (Pi.single idx0 1) he0_ne
  let x₁ : ProjLine n K := mkProjLine (Pi.single idx1 1) he1_ne
  have hx01 : x₀ ≠ x₁ := by
    intro h
    obtain ⟨c, _, hc⟩ := (mkProjLine_eq_iff he0_ne he1_ne).mp h
    have h0 := congrFun hc idx0
    simp only [Pi.smul_apply, Pi.single_apply, ↓reduceIte, h01, smul_eq_mul, mul_zero] at h0
    exact one_ne_zero h0
  have h2trans : ∀ y : ProjLine n K, y ≠ x₀ →
      ∃ g : Matrix.SpecialLinearGroup (Fin n) K,
        (QuotientGroup.mk g : ProjSL n K) • x₀ = x₀ ∧
        (QuotientGroup.mk g : ProjSL n K) • x₁ = y := by
    intro y hy
    induction y using Quotient.ind with
    | _ v =>
      have hlin : ∀ c : K, v.val ≠ c • Pi.single idx0 1 := by
        intro c hc
        apply hy
        have hc0 : c ≠ 0 := fun h0 => v.property (by rw [hc, h0, zero_smul])
        exact (mkProjLine_eq_iff v.property he0_ne).mpr ⟨c, hc0, hc⟩
      obtain ⟨g, hg0, hg1⟩ := sl_exists_map_pair hn he0_ne hlin
      refine ⟨g, ?_, ?_⟩
      · change mkProjLine (g.val *ᵥ Pi.single idx0 1) _ = x₀
        exact (mkProjLine_eq_iff _ _).mpr ⟨1, one_ne_zero, by rw [hg0, one_smul]⟩
      · change mkProjLine (g.val *ᵥ Pi.single idx1 1) _ = mkProjLine v.val v.property
        exact (mkProjLine_eq_iff _ _).mpr ⟨1, one_ne_zero, by rw [hg1, one_smul]⟩
  have htrans : ∀ x : ProjLine n K, ∃ q : ProjSL n K, q • x₀ = x := by
    intro x
    by_cases hx : x = x₀
    · exact ⟨1, by rw [one_smul, hx]⟩
    · induction x using Quotient.ind with
      | _ v =>
        have hlin : ∀ c : K, Pi.single idx0 (1 : K) ≠ c • v.val := by
          intro c hc
          apply hx
          have hc0 : c ≠ 0 := fun h0 => he0_ne (by rw [hc, h0, zero_smul])
          exact ((mkProjLine_eq_iff he0_ne v.property).mpr ⟨c, hc0, hc⟩).symm
        obtain ⟨g, hg0, _⟩ := sl_exists_map_pair hn v.property hlin
        refine ⟨QuotientGroup.mk g, ?_⟩
        change mkProjLine (g.val *ᵥ Pi.single idx0 1) _ = mkProjLine v.val v.property
        exact (mkProjLine_eq_iff _ _).mpr ⟨1, one_ne_zero, by rw [hg0, one_smul]⟩
  have hmax : MulAction.stabilizer (ProjSL n K) x₀ ≠ ⊤ ∧
      ∀ H : Subgroup (ProjSL n K), MulAction.stabilizer (ProjSL n K) x₀ < H → H = ⊤ := by
    constructor
    · intro htop
      obtain ⟨q, hq⟩ := htrans x₁
      have hfix : q • x₀ = x₀ := (MulAction.mem_stabilizer_iff.mp (htop.symm ▸ trivial))
      exact hx01 (hfix.symm.trans hq)
    · intro H hlt
      obtain ⟨h, hhH, hhS⟩ : ∃ h ∈ H, h ∉ MulAction.stabilizer (ProjSL n K) x₀ := by
        by_contra hall
        push Not at hall
        exact hlt.ne (le_antisymm hlt.le hall)
      have hhne : h • x₀ ≠ x₀ := hhS
      rw [eq_top_iff]
      intro q _
      by_cases hq : q • x₀ = x₀
      · exact hlt.le hq
      · obtain ⟨g₁, hg₁0, hg₁1⟩ := h2trans (h • x₀) hhne
        obtain ⟨g₂, hg₂0, hg₂1⟩ := h2trans (q • x₀) hq
        let s : ProjSL n K := QuotientGroup.mk g₂ * (QuotientGroup.mk g₁)⁻¹
        have hsS : s ∈ MulAction.stabilizer (ProjSL n K) x₀ :=
          Subgroup.mul_mem _ hg₂0 (Subgroup.inv_mem _ hg₁0)
        have hsh : (s * h) • x₀ = q • x₀ := by
          rw [mul_smul]
          change (QuotientGroup.mk g₂ * (QuotientGroup.mk g₁)⁻¹) • (h • x₀) = q • x₀
          rw [mul_smul, ← hg₁1, inv_smul_smul, hg₂1]
        have hrest : (s * h)⁻¹ * q ∈ MulAction.stabilizer (ProjSL n K) x₀ := by
          rw [MulAction.mem_stabilizer_iff, mul_smul, ← hsh, inv_smul_smul]
        have hqeq : q = s * h * ((s * h)⁻¹ * q) := by simp only [mul_inv_cancel_left]
        rw [hqeq]
        exact H.mul_mem (H.mul_mem (hlt.le hsS) hhH) (hlt.le hrest)
  have hperf_PSL :
      (⁅(⊤ : Subgroup (ProjSL n K)), (⊤ : Subgroup (ProjSL n K))⁆ : Subgroup (ProjSL n K)) = ⊤ := by
    have hmap : ((⁅(⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin n) K)),
        (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin n) K))⁆ :
        Subgroup (Matrix.SpecialLinearGroup (Fin n) K))).map
        (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K))) =
        (⁅(⊤ : Subgroup (ProjSL n K)), (⊤ : Subgroup (ProjSL n K))⁆ : Subgroup (ProjSL n K)) := by
      rw [Subgroup.map_commutator,
        Subgroup.map_top_of_surjective _ QuotientGroup.mk_surjective]
    rw [hperf_SL, Subgroup.map_top_of_surjective _ QuotientGroup.mk_surjective] at hmap
    exact hmap.symm
  let A_SL : Subgroup (Matrix.SpecialLinearGroup (Fin n) K) :=
    { carrier := {a | a.val idx0 idx0 = 1 ∧
        ∀ i j : Fin n, i ≠ idx0 → a.val i j = if i = j then 1 else 0}
      one_mem' := ⟨Matrix.one_apply_eq idx0, fun i j _ => Matrix.one_apply⟩
      mul_mem' := by
        rintro a b ⟨ha0, ha⟩ ⟨hb0, hb⟩
        refine ⟨?_, fun i j hi => ?_⟩
        · change (a.val * b.val) idx0 idx0 = 1
          rw [Matrix.mul_apply, Finset.sum_eq_single idx0]
          · rw [ha0, hb0, mul_one]
          · intro k _ hk; rw [hb k idx0 hk, ite_eq_right_of_eq_false _ _ (eq_false hk), mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · change (a.val * b.val) i j = if i = j then 1 else 0
          rw [Matrix.mul_apply, Finset.sum_eq_single i]
          · rw [ha i i hi, ite_eq_left_of_eq_true _ _ (eq_true rfl), one_mul, hb i j hi]
          · intro k _ hk
            rw [ha i k hi, ite_eq_right_of_eq_false _ _ (eq_false hk.symm), zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
      inv_mem' := by
        rintro a ⟨ha0, ha⟩
        have hinv : a⁻¹.val = Matrix.of fun i j =>
            if i = j then 1 else if i = idx0 then -a.val idx0 j else 0 := by
          have hmul : (Matrix.of fun i j =>
              if i = j then 1 else if i = idx0 then -a.val idx0 j else 0) * a.val = 1 := by
            ext i j
            simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
            by_cases hi : i = idx0
            · subst hi
              by_cases hj : idx0 = j
              · subst hj
                rw [Finset.sum_eq_single idx0]
                · simp only [↓reduceIte, one_mul, ha0]
                · intro k _ hk
                  rw [ha k idx0 hk, ite_eq_right_of_eq_false _ _ (eq_false hk), mul_zero]
                · intro h; exact absurd (Finset.mem_univ _) h
              · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0),
                  ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ j⟩)]
                have hrest : ∑ k ∈ (Finset.univ.erase idx0).erase j,
                    (if idx0 = k then 1 else if idx0 = idx0 then -a.val idx0 k else 0) *
                      a.val k j = 0 := by
                  refine Finset.sum_eq_zero fun k hk => ?_
                  have hkj : k ≠ j := (Finset.mem_erase.mp hk).left
                  have hk0 : k ≠ idx0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).right).left
                  rw [ha k j hk0, ite_eq_right_of_eq_false _ _ (eq_false hkj), mul_zero]
                rw [hrest, add_zero]
                simp only [hj, ↓reduceIte, one_mul, ha j j (Ne.symm hj), mul_one, add_neg_cancel]
            · rw [Finset.sum_eq_single i]
              · simp only [↓reduceIte, one_mul, ha i j hi]
              · intro k _ hk; simp only [hk.symm, hi, ↓reduceIte, zero_mul]
              · intro h; exact absurd (Finset.mem_univ _) h
          have heq := congrArg (· * a⁻¹.val) hmul
          rw [Matrix.mul_assoc, Matrix.one_mul] at heq
          have haa : a.val * a⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel a)
          rw [haa, Matrix.mul_one] at heq
          exact heq.symm
        refine ⟨?_, fun i j hi => ?_⟩
        · rw [hinv]; simp only [Matrix.of_apply, ↓reduceIte]
        · rw [hinv]; simp only [Matrix.of_apply, hi, ↓reduceIte] }
  let π := QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K))
  let A : Subgroup (ProjSL n K) := A_SL.map π
  have hAS : A ≤ MulAction.stabilizer (ProjSL n K) x₀ := by
    rintro _ ⟨a, ⟨ha0, ha⟩, rfl⟩
    change mkProjLine (a.val *ᵥ Pi.single idx0 1) _ = x₀
    refine (mkProjLine_eq_iff _ _).mpr ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    ext i
    simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply]
    by_cases hi : i = idx0
    · subst hi; simp only [↓reduceIte, ha0]
    · simp only [hi, ↓reduceIte, ha i idx0 hi]
  have hAnorm : ∀ s ∈ MulAction.stabilizer (ProjSL n K) x₀, ∀ a ∈ A, s * a * s⁻¹ ∈ A := by
    rintro s hs _ ⟨a, ⟨ha0, ha⟩, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective s
    have hge0 : ∃ c : K, c ≠ 0 ∧ g.val *ᵥ Pi.single idx0 1 = c • Pi.single idx0 1 :=
      (mkProjLine_eq_iff _ _).mp hs
    obtain ⟨c, hc0, hgc⟩ := hge0
    have hgcol : ∀ i : Fin n, g.val i idx0 = if i = idx0 then c else 0 := by
      intro i
      have h := congrFun hgc i
      simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, Pi.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero] at h
      exact h
    have hginv_col : ∀ i : Fin n, g⁻¹.val i idx0 = if i = idx0 then c⁻¹ else 0 := by
      have hinv_e0 : g⁻¹.val *ᵥ Pi.single idx0 1 = c⁻¹ • Pi.single idx0 1 := by
        have h1 := congrArg (g⁻¹.val *ᵥ ·) hgc
        have hgg : g⁻¹.val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
        rw [Matrix.mulVec_mulVec, hgg, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
        have h2 := congrArg (c⁻¹ • ·) h1
        rw [inv_smul_smul₀ hc0] at h2
        exact h2.symm
      intro i
      have h := congrFun hinv_e0 i
      simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, Pi.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero] at h
      exact h
    refine ⟨g * a * g⁻¹, ?_, by simp only [π, map_mul, map_inv]; rfl⟩
    have hga : ∀ i j : Fin n, (g.val * a.val) i j =
        g.val i j + if i = idx0 ∧ j ≠ idx0 then c * a.val idx0 j else 0 := by
      intro i j
      rw [Matrix.mul_apply]
      by_cases hj : j = idx0
      · subst hj
        rw [Finset.sum_eq_single idx0]
        · simp only [ha0, mul_one, ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]
        · intro k _ hk; rw [ha k idx0 hk, ite_eq_right_of_eq_false _ _ (eq_false hk), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase idx0).erase j, g.val i k * a.val k j = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).left
          have hk0 : k ≠ idx0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).right).left
          rw [ha k j hk0, ite_eq_right_of_eq_false _ _ (eq_false hkj), mul_zero]
        rw [hrest, add_zero, ha j j hj, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one, hgcol i]
        by_cases hi : i = idx0
        · subst hi
          have hcond : idx0 = idx0 ∧ j ≠ idx0 := ⟨rfl, hj⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true rfl),
            ite_eq_left_of_eq_true _ _ (eq_true hcond), add_comm]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hi),
            ite_eq_right_of_eq_false _ _ (eq_false (fun h => hi h.left)),
            zero_mul, zero_add, add_zero]
    have hgg : g.val * g⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel g)
    refine ⟨?_, fun i j hi => ?_⟩
    · change ((g.val * a.val) * g⁻¹.val) idx0 idx0 = 1
      rw [Matrix.mul_apply]
      have hga0 : ∀ k : Fin n, (g.val * a.val) idx0 k =
          g.val idx0 k + if k ≠ idx0 then c * a.val idx0 k else 0 := fun k => by
        rw [hga idx0 k]; simp only [true_and]
      simp_rw [hga0]
      have hsum : ∑ k : Fin n,
          (g.val idx0 k + if k ≠ idx0 then c * a.val idx0 k else 0) *
            g⁻¹.val k idx0 = (g.val * g⁻¹.val) idx0 idx0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = idx0
        · subst hk; simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
        · have hgk0 : g⁻¹.val k idx0 = 0 := by
            rw [hginv_col k, ite_eq_right_of_eq_false _ _ (eq_false hk)]
          rw [hgk0, mul_zero, mul_zero]
      rw [hsum, hgg, Matrix.one_apply_eq]
    · change ((g.val * a.val) * g⁻¹.val) i j = if i = j then 1 else 0
      rw [Matrix.mul_apply]
      simp_rw [hga i]
      have hsum : ∑ k : Fin n,
          (g.val i k + if i = idx0 ∧ k ≠ idx0 then c * a.val idx0 k else 0) *
            g⁻¹.val k j = (g.val * g⁻¹.val) i j := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hi h.left)), add_zero]
      rw [hsum, hgg, Matrix.one_apply]
  have hAab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
    rintro _ ⟨a, ⟨ha0, ha⟩, rfl⟩ _ ⟨b, ⟨hb0, hb⟩, rfl⟩
    rw [← map_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    ext i j
    change (a.val * b.val) i j = (b.val * a.val) i j
    by_cases hi : i = idx0
    · subst hi
      by_cases hj : j = idx0
      · subst hj
        rw [Matrix.mul_apply, Matrix.mul_apply,
          Finset.sum_eq_single idx0, Finset.sum_eq_single idx0]
        · rw [ha0, hb0]
        · intro k _ hk; rw [ha k idx0 hk, ite_eq_right_of_eq_false _ _ (eq_false hk), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro k _ hk; rw [hb k idx0 hk, ite_eq_right_of_eq_false _ _ (eq_false hk), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hpair : ∀ x y : Matrix.SpecialLinearGroup (Fin n) K,
            x.val idx0 idx0 = 1 → (∀ r s, r ≠ idx0 → x.val r s = if r = s then 1 else 0) →
            y.val idx0 idx0 = 1 → (∀ r s, r ≠ idx0 → y.val r s = if r = s then 1 else 0) →
            (x.val * y.val) idx0 j = x.val idx0 j + y.val idx0 j := by
          intro x y hx0 hx hy0 hy
          rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ idx0),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
          have hrest : ∑ k ∈ (Finset.univ.erase idx0).erase j, x.val idx0 k * y.val k j = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).left
            have hk0 : k ≠ idx0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).right).left
            rw [hy k j hk0, ite_eq_right_of_eq_false _ _ (eq_false hkj), mul_zero]
          rw [hrest, add_zero, hx0, one_mul, hy j j hj, ite_eq_left_of_eq_true _ _ (eq_true rfl),
            mul_one, add_comm]
        rw [hpair a b ha0 ha hb0 hb, hpair b a hb0 hb ha0 ha, add_comm]
    · rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single i, Finset.sum_eq_single i]
      · rw [ha i i hi, hb i i hi, ite_eq_left_of_eq_true _ _ (eq_true rfl), one_mul, one_mul,
          ha i j hi, hb i j hi]
      · intro k _ hk; rw [hb i k hi, ite_eq_right_of_eq_false _ _ (eq_false hk.symm), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; rw [ha i k hi, ite_eq_right_of_eq_false _ _ (eq_false hk.symm), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hAgen : Subgroup.closure {y : ProjSL n K | ∃ g : ProjSL n K, ∃ a ∈ A, y = g * a * g⁻¹} =
      ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hg_mem : g ∈ Subgroup.closure {t : Matrix.SpecialLinearGroup (Fin n) K |
        ∃ (i j : Fin n) (hij : i ≠ j) (c : K), t = slTransvec i j hij c} := by
      rw [sl_eq_closure_transvec]; trivial
    refine Subgroup.closure_induction
      (p := fun x _ => (QuotientGroup.mk x : ProjSL n K) ∈
        Subgroup.closure {y : ProjSL n K | ∃ p : ProjSL n K, ∃ a ∈ A, y = p * a * p⁻¹})
      ?_ ?_ ?_ ?_ hg_mem
    · rintro _ ⟨i, j, hij, c, rfl⟩
      have hmem01 : slTransvec idx0 idx1 h01 c ∈ A_SL := by
        refine ⟨?_, fun r s hr => ?_⟩
        · change (Matrix.transvection idx0 idx1 c) idx0 idx0 = 1
          simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq,
            Matrix.single_apply, h01.symm, and_false, ↓reduceIte, add_zero]
        · change (Matrix.transvection idx0 idx1 c) r s = if r = s then 1 else 0
          simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
            hr.symm, false_and, ↓reduceIte, add_zero]
      let σ₁ : Equiv.Perm (Fin n) := Equiv.swap idx0 i
      let j₁ : Fin n := σ₁ j
      have hj₁0 : j₁ ≠ idx0 := fun h => hij (σ₁.injective (by
        change σ₁ i = σ₁ j; rw [Equiv.swap_apply_right, ← h]))
      let σ₂ : Equiv.Perm (Fin n) := Equiv.swap idx1 j₁
      let σ : Equiv.Perm (Fin n) := σ₁ * σ₂
      have hσ0 : σ idx0 = i := by
        change σ₁ (σ₂ idx0) = i
        rw [Equiv.swap_apply_of_ne_of_ne h01 hj₁0.symm, Equiv.swap_apply_left]
      have hσ1 : σ idx1 = j := by
        change σ₁ (σ₂ idx1) = j
        rw [Equiv.swap_apply_left]
        exact Equiv.swap_apply_self idx0 i j
      let idx2 : Fin n := ⟨2, by omega⟩
      have h02 : idx0 ≠ idx2 := fin_ne_of_val_ne (by dsimp only [idx0, idx2]; omega)
      have h12 : idx1 ≠ idx2 := fin_ne_of_val_ne (by dsimp only [idx1, idx2]; omega)
      let P := permMatrixUnit K σ
      set dP : K := P.val.det
      have hPdet : dP ≠ 0 := (Matrix.isUnit_iff_isUnit_det P.val).mp P.isUnit |>.ne_zero
      let D : Matrix (Fin n) (Fin n) K :=
        Matrix.diagonal fun k => if k = idx2 then dP⁻¹ else 1
      have hDdet : D.det = dP⁻¹ := det_diagonal_single_ite idx2 dP⁻¹
      let hSL : Matrix.SpecialLinearGroup (Fin n) K :=
        ⟨P.val * D, by rw [Matrix.det_mul, hDdet, mul_inv_cancel₀ hPdet]⟩
      have hconj : hSL * slTransvec idx0 idx1 h01 c * hSL⁻¹ = slTransvec i j hij c := by
        rw [mul_inv_eq_iff_eq_mul]
        apply Subtype.ext
        change (P.val * D) * Matrix.transvection idx0 idx1 c =
          Matrix.transvection i j c * (P.val * D)
        simp only [Matrix.transvection, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
          Matrix.one_mul]
        congr 1
        ext r s
        have hPapply : ∀ a b : Fin n, P.val a b = if a = σ b then 1 else 0 := fun _ _ => rfl
        simp only [Matrix.mul_apply, D, Matrix.diagonal_apply, Matrix.single_apply, hPapply]
        have hLHS : ∑ k : Fin n,
            (∑ l : Fin n, (if r = σ l then 1 else 0) *
              (if l = k then if l = idx2 then dP⁻¹ else 1 else 0)) *
            (if idx0 = k ∧ idx1 = s then c else 0) =
            if r = i ∧ idx1 = s then c else 0 := by
          by_cases hs : idx1 = s
          · subst hs
            rw [Finset.sum_eq_single idx0]
            · simp only [↓reduceIte, and_self, and_true]
              rw [Finset.sum_eq_single idx0]
              · simp only [hσ0, h02, ↓reduceIte, mul_one, ite_mul, one_mul, zero_mul]
              · intro l _ hl; simp only [hl, ↓reduceIte, mul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro k _ hk; simp only [hk.symm, false_and, ↓reduceIte, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hs, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        have hRHS : ∑ k : Fin n, (if i = r ∧ j = k then c else 0) *
            ∑ l : Fin n, (if k = σ l then 1 else 0) *
              (if l = s then if l = idx2 then dP⁻¹ else 1 else 0) =
            if r = i ∧ idx1 = s then c else 0 := by
          by_cases hr : r = i
          · subst hr
            rw [Finset.sum_eq_single j]
            · simp only [↓reduceIte, and_self, true_and]
              rw [Finset.sum_eq_single s]
              · by_cases hs : idx1 = s
                · subst hs; simp only [hσ1, h12, ↓reduceIte, mul_one]
                · have hne : j ≠ σ s := fun h => hs (σ.injective (hσ1.trans h))
                  simp only [hne, hs, ↓reduceIte, zero_mul, mul_zero]
              · intro l _ hl; simp only [hl, ↓reduceIte, mul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro k _ hk; simp only [hk.symm, and_false, ↓reduceIte, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hr, Ne.symm hr, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
        rw [hLHS, hRHS]
      apply Subgroup.subset_closure
      refine ⟨π hSL, π (slTransvec idx0 idx1 h01 c), ⟨slTransvec idx0 idx1 h01 c, hmem01, rfl⟩, ?_⟩
      change π (slTransvec i j hij c) = π hSL * π (slTransvec idx0 idx1 h01 c) * (π hSL)⁻¹
      rw [← map_inv π, ← map_mul π, ← map_mul π, hconj]
    · exact Subgroup.one_mem _
    · intro x y _ _ hx hy; rw [QuotientGroup.mk_mul]; exact Subgroup.mul_mem _ hx hy
    · intro x _ hx; rw [QuotientGroup.mk_inv]; exact Subgroup.inv_mem _ hx
  exact iwasawa_primitive_simplicity hfaith x₀ htrans hmax hperf_PSL A hAS hAnorm hAab hAgen

private lemma nat_card_units_pow_eq_one {F : Type u} [Field F] [Fintype F] (n : ℕ) :
    Nat.card {c : Fˣ // c ^ n = 1} = Nat.gcd n (Fintype.card F - 1) := by
  let _ : DecidableEq F := Classical.decEq F
  set m := Fintype.card F - 1
  have hm_card : Fintype.card Fˣ = m := Fintype.card_units F
  have hm_pos : 0 < m := by rw [← hm_card]; exact Fintype.card_pos
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = m := by
    rw [← hm_card, ← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  let e : Fin m ≃ Fˣ :=
    Equiv.ofBijective (fun k : Fin m => g ^ k.val)
      (by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨fun a b hab => Fin.ext ?_, by rw [Fintype.card_fin, hm_card]⟩
        exact (pow_injOn_Iio_orderOf (x := g) (by rw [hord]; exact a.isLt)
          (by rw [hord]; exact b.isLt) hab))
  set d := Nat.gcd n m
  set t := m / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right n hm_pos
  have htd : t * d = m := Nat.div_mul_cancel (Nat.gcd_dvd_right n m)
  have ht_pos : 0 < t := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at htd; exact hm_pos.ne' htd.symm
  have hdvd_iff : ∀ k : ℕ, m ∣ k * n ↔ t ∣ k := by
    intro k
    have hnd : n = (n / d) * d := (Nat.div_mul_cancel (Nat.gcd_dvd_left n m)).symm
    have hcop : Nat.Coprime (n / d) t := Nat.coprime_div_gcd_div_gcd hd_pos
    constructor
    · intro h
      have h1 : t * d ∣ k * (n / d) * d := by
        rw [htd, mul_assoc, ← hnd]; exact h
      have h2 : t ∣ k * (n / d) := (Nat.mul_dvd_mul_iff_right hd_pos).mp h1
      exact hcop.symm.dvd_of_dvd_mul_right h2
    · rintro ⟨q, rfl⟩
      refine ⟨q * (n / d), ?_⟩
      calc
        t * q * n = t * q * ((n / d) * d) := by rw [← hnd]
        _ = (t * d) * (q * (n / d)) := by ring
        _ = m * (q * (n / d)) := by rw [htd]
  let eSub : Fin d ≃ {c : Fˣ // c ^ n = 1} :=
    { toFun := fun j =>
        ⟨g ^ (j.val * t), by
          rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hord, hdvd_iff]
          exact dvd_mul_left t j.val⟩
      invFun := fun c =>
        ⟨(e.symm c.val).val / t, by
          have hlt : (e.symm c.val).val < m := (e.symm c.val).isLt
          rw [Nat.div_lt_iff_lt_mul ht_pos, mul_comm, htd]
          exact hlt⟩
      left_inv := fun j => by
        apply Fin.ext
        have hlt : j.val * t < m := by
          have h1 : j.val * t + t ≤ d * t := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right t j.isLt
          have hmul : d * t = m := by rw [mul_comm, htd]
          omega
        have he_eq : e.symm (g ^ (j.val * t)) = ⟨j.val * t, hlt⟩ := by
          apply e.injective
          rw [Equiv.apply_symm_apply]
          rfl
        dsimp only
        rw [he_eq]
        exact Nat.mul_div_cancel j.val ht_pos
      right_inv := fun c => by
        apply Subtype.ext
        have hc_eq : g ^ (e.symm c.val).val = c.val := e.apply_symm_apply c.val
        have hpow : (g ^ (e.symm c.val).val) ^ n = 1 := by rw [hc_eq]; exact c.property
        rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hord, hdvd_iff] at hpow
        dsimp only
        rw [Nat.div_mul_cancel hpow, hc_eq] }
  rw [Nat.card_congr eSub.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Finite-field orders of `SL_n(F)`, its center, and `PSL_n(F)` (`1 ≤ n`). -/
theorem projSL_finite_card (n : ℕ) (F : Type u) [Field F] [Fintype F]
    (hn : 1 ≤ n) :
    let q := Fintype.card F
    Nat.card (Matrix.SpecialLinearGroup (Fin n) F) =
        q ^ (n * (n - 1) / 2) * ∏ k ∈ Finset.range (n - 1), (q ^ (k + 2) - 1) ∧
      Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F)) = Nat.gcd n (q - 1) ∧
      Nat.card (ProjSL n F) * Nat.gcd n (q - 1) =
        Nat.card (Matrix.SpecialLinearGroup (Fin n) F) := by
  have : NeZero n := ⟨by omega⟩
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hprod_GL : ∏ i : Fin n, (q ^ n - q ^ i.val) =
      q ^ (n * (n - 1) / 2) * (q - 1) * ∏ k ∈ Finset.range (n - 1), (q ^ (k + 2) - 1) := by
    have hfac : ∀ i : Fin n, q ^ n - q ^ i.val = q ^ i.val * (q ^ (n - i.val) - 1) := by
      intro i
      rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le i.isLt.le]
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hsum : ∑ i : Fin n, i.val = n * (n - 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun x => x) n, Finset.sum_range_id]
    rw [hsum]
    have hrev : ∏ i : Fin n, (q ^ (n - i.val) - 1) =
        ∏ j ∈ Finset.range n, (q ^ (j + 1) - 1) := by
      refine Finset.prod_bij (fun i _ => n - 1 - i.val) (fun i _ => Finset.mem_range.mpr (by omega))
        (fun a _ b _ h => Fin.ext (by omega))
        (fun j hj => ⟨⟨n - 1 - j, by have := Finset.mem_range.mp hj; omega⟩, Finset.mem_univ _,
          by have := Finset.mem_range.mp hj; dsimp only; omega⟩)
        (fun i _ => by congr 2; omega)
    have hsplit : ∏ j ∈ Finset.range n, (q ^ (j + 1) - 1) =
        (q - 1) * ∏ k ∈ Finset.range (n - 1), (q ^ (k + 2) - 1) := by
      have hn_eq : n = (n - 1) + 1 := by omega
      rw [hn_eq, Finset.prod_range_succ']
      simp only [zero_add, pow_one]
      rw [mul_comm]
      rfl
    rw [hrev, hsplit]
    ring
  have hcard_SL : Nat.card (Matrix.SpecialLinearGroup (Fin n) F) =
      q ^ (n * (n - 1) / 2) * ∏ k ∈ Finset.range (n - 1), (q ^ (k + 2) - 1) := by
    rw [Matrix.card_SL_field n, hprod_GL]
    have hrew : q ^ (n * (n - 1) / 2) * (q - 1) * ∏ k ∈ Finset.range (n - 1), (q ^ (k + 2) - 1) =
        (q ^ (n * (n - 1) / 2) * ∏ k ∈ Finset.range (n - 1), (q ^ (k + 2) - 1)) * (q - 1) := by
      ring
    rw [hrew, Nat.mul_div_cancel _ (by omega : 0 < q - 1)]
  have hcard_Z :
      Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F)) = Nat.gcd n (q - 1) := by
    let eZ : Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F) ≃ {c : Fˣ // c ^ n = 1} :=
      { toFun := fun g =>
          let c : F := g.val.val ⟨0, by omega⟩ ⟨0, by omega⟩
          have hc : c ^ n = 1 ∧ g.val.val = c • 1 := by
            obtain ⟨c', hc', hmat⟩ := (mem_center_sl_iff hn g.val).mp g.property
            have hcc : c = c' := by
              have h0 := congrFun (congrFun hmat ⟨0, by omega⟩) ⟨0, by omega⟩
              simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0
              exact h0
            exact ⟨hcc ▸ hc', hcc ▸ hmat⟩
          ⟨Units.mk0 c (fun h0 => by
            have := hc.left; rw [h0, zero_pow (by omega : n ≠ 0)] at this
            exact zero_ne_one this),
            Units.ext (by
              simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
              exact hc.left)⟩
        invFun := fun c =>
          ⟨⟨c.val.val • 1, by
            rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
            exact congrArg Units.val c.property⟩,
            (mem_center_sl_iff hn _).mpr ⟨c.val.val, congrArg Units.val c.property, rfl⟩⟩
        left_inv := fun g => by
          apply Subtype.ext; apply Subtype.ext
          obtain ⟨c', _, hmat⟩ := (mem_center_sl_iff hn g.val).mp g.property
          have h0 := congrFun (congrFun hmat ⟨0, by omega⟩) ⟨0, by omega⟩
          simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0
          change (g.val.val ⟨0, by omega⟩ ⟨0, by omega⟩) • 1 = g.val.val
          rw [h0, ← hmat]
        right_inv := fun c => by
          apply Subtype.ext; apply Units.ext
          change (c.val.val • (1 : Matrix (Fin n) (Fin n) F)) ⟨0, by omega⟩ ⟨0, by omega⟩ =
            c.val.val
          simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] }
    rw [Nat.card_congr eZ, nat_card_units_pow_eq_one n]
  have hlagrange : Nat.card (ProjSL n F) * Nat.gcd n (q - 1) =
      Nat.card (Matrix.SpecialLinearGroup (Fin n) F) := by
    rw [← hcard_Z]
    have hidx := Subgroup.index_mul_card
      (Subgroup.center (Matrix.SpecialLinearGroup (Fin n) F))
    rw [Subgroup.index_eq_card] at hidx
    exact hidx
  exact ⟨hcard_SL, hcard_Z, hlagrange⟩

/-- Klein's simple group `PSL_3(𝔽_2)` is simple of order `168`. -/
theorem projSL_three_zmod2_klein_168 :
    IsSimpleGroup (ProjSL 3 (ZMod 2)) ∧ Nat.card (ProjSL 3 (ZMod 2)) = 168 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨(projSL_isSimpleGroup_all_fields 3 (ZMod 2) (by decide)).right.right, ?_⟩
  have h := projSL_finite_card 3 (ZMod 2) (by decide)
  have hSL3 : Nat.card (Matrix.SpecialLinearGroup (Fin 3) (ZMod 2)) = 168 := by
    rw [h.left, ZMod.card]; decide
  have hmul := h.right.right
  rw [hSL3, ZMod.card] at hmul
  have hg : Nat.gcd 3 (2 - 1) = 1 := by decide
  rw [hg, mul_one] at hmul
  exact hmul

/-! #### All-field `PSp_{2m}(K)` simplicity dichotomy (`2 ≤ m`) and `Sp_6(ZMod 2)` -/

private def sympBlockDiag {m : ℕ} {K : Type u} [CommRing K]
    (A : Matrix.GeneralLinearGroup (Fin m) K) : SympMatGroup m K :=
  let mkB (X Y : Matrix (Fin m) (Fin m) K) : Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
    Matrix.of fun i j =>
      if hi : i.val < m then
        if hj : j.val < m then X ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if hj : j.val < m then 0
      else Y ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩
  have hBmul : ∀ X₁ Y₁ X₂ Y₂ : Matrix (Fin m) (Fin m) K,
      mkB X₁ Y₁ * mkB X₂ Y₂ = mkB (X₁ * X₂) (Y₁ * Y₂) := by
    intro X₁ Y₁ X₂ Y₂
    ext i j
    simp only [Matrix.mul_apply]
    rw [fin_two_mul_sum]
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · simp only [mkB, Matrix.of_apply, hi, hj, ↓reduceDIte]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk1 : k.val < m := k.isLt
      have hk2 : ¬ k.val + m < m := by omega
      simp only [hk1, hk2, ↓reduceDIte, mul_zero, add_zero]
    · simp only [mkB, Matrix.of_apply, hi, hj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk1 : k.val < m := k.isLt
      have hk2 : ¬ k.val + m < m := by omega
      simp only [hk1, hk2, ↓reduceDIte, mul_zero, zero_mul, add_zero]
    · simp only [mkB, Matrix.of_apply, hi, hj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk1 : k.val < m := k.isLt
      have hk2 : ¬ k.val + m < m := by omega
      simp only [hk1, hk2, ↓reduceDIte, mul_zero, zero_mul, add_zero]
    · simp only [mkB, Matrix.of_apply, hi, hj, ↓reduceDIte]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk1 : k.val < m := k.isLt
      have hk2 : ¬ k.val + m < m := by omega
      simp only [hk1, hk2, ↓reduceDIte, mul_zero, zero_add]
      have hksub : (⟨k.val + m - m, by omega⟩ : Fin m) = k := Fin.ext (Nat.add_sub_cancel k.val m)
      rw [hksub]
  have hBone : mkB 1 1 = 1 := by
    ext i j
    simp only [mkB, Matrix.of_apply, Matrix.one_apply]
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · simp only [hi, hj, ↓reduceDIte]
      have hiff : (⟨i.val, hi⟩ : Fin m) = ⟨j.val, hj⟩ ↔ i = j :=
        ⟨fun h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; exact hv),
         fun h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only; exact hv)⟩
      simp only [hiff]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [hi, hj, hij, ↓reduceDIte, ↓reduceIte]
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp only [hi, hj, hij, ↓reduceDIte, ↓reduceIte]
    · simp only [hi, hj, ↓reduceDIte]
      have hiff : (⟨i.val - m, by omega⟩ : Fin m) = ⟨j.val - m, by omega⟩ ↔ i = j :=
        ⟨fun h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega),
         fun h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only; omega)⟩
      simp only [hiff]
  have hAt : A.val.transpose * A.inv.transpose = 1 := by
    rw [← Matrix.transpose_mul, A.inv_val, Matrix.transpose_one]
  have hAt' : A.inv.transpose * A.val.transpose = 1 := by
    rw [← Matrix.transpose_mul, A.val_inv, Matrix.transpose_one]
  ⟨{ val := mkB A.val A.inv.transpose
     inv := mkB A.inv A.val.transpose
     val_inv := by rw [hBmul, A.val_inv, hAt', hBone]
     inv_val := by rw [hBmul, A.inv_val, hAt, hBone] },
   by
     change (mkB A.val A.inv.transpose).transpose * darbouxSympForm m K *
       mkB A.val A.inv.transpose = darbouxSympForm m K
     ext i j
     simp only [Matrix.mul_apply, Matrix.transpose_apply]
     rw [fin_two_mul_sum]
     have hJrow : ∀ l k : Fin (2 * m), darbouxSympForm m K l k =
         if hl : l.val < m then if k.val = l.val + m then 1 else 0
         else if k.val + m = l.val then -1 else 0 := by
       intro l k
       simp only [darbouxSympForm, Matrix.of_apply]
       by_cases hl : l.val < m
       · have h2 : k.val + m ≠ l.val := by omega
         have h1 : l.val + m = k.val ↔ k.val = l.val + m := eq_comm
         simp only [hl, h1, h2, ↓reduceDIte, ↓reduceIte]
       · have h1 : l.val + m ≠ k.val := by omega
         simp only [hl, h1, ↓reduceDIte, ↓reduceIte]
     by_cases hi : i.val < m <;> by_cases hj : j.val < m
     · have hJ0 : darbouxSympForm m K i j = 0 := by
         rw [hJrow]; simp only [hi, ↓reduceDIte]
         exact ite_eq_right_of_eq_false _ _ (eq_false (by omega))
       rw [hJ0]
       refine Finset.sum_eq_zero fun k _ => ?_
       have hk1 : k.val < m := k.isLt
       have hk2 : ¬ k.val + m < m := by omega
       have hmid : ∑ l : Fin (2 * m), mkB A.val A.inv.transpose l i *
           darbouxSympForm m K l ⟨k.val, by omega⟩ = 0 := by
         rw [fin_two_mul_sum]
         refine Finset.sum_eq_zero fun l _ => ?_
         have hl1 : l.val < m := l.isLt
         have hl2 : ¬ l.val + m < m := by omega
         simp only [mkB, Matrix.of_apply, hl1, hl2, hi, ↓reduceDIte, zero_mul, add_zero]
         rw [hJrow]; simp only [hl1, ↓reduceDIte]
         have hne : k.val ≠ l.val + m := by omega
         simp only [hne, ↓reduceIte, mul_zero]
       rw [hmid, zero_mul, zero_add]
       simp only [mkB, Matrix.of_apply, hk2, hj, ↓reduceDIte, mul_zero]
     · have hJij : darbouxSympForm m K i j = if j.val = i.val + m then 1 else 0 := by
         rw [hJrow]; simp only [hi, ↓reduceDIte]
       rw [hJij]
       have hsum : ∑ k : Fin m,
           ((∑ l : Fin (2 * m), mkB A.val A.inv.transpose l i *
               darbouxSympForm m K l ⟨k.val, by omega⟩) *
             mkB A.val A.inv.transpose ⟨k.val, by omega⟩ j +
           (∑ l : Fin (2 * m), mkB A.val A.inv.transpose l i *
               darbouxSympForm m K l ⟨k.val + m, by omega⟩) *
             mkB A.val A.inv.transpose ⟨k.val + m, by omega⟩ j) =
           (A.val.transpose * A.inv.transpose) ⟨i.val, hi⟩ ⟨j.val - m, by omega⟩ := by
         rw [Matrix.mul_apply]
         refine Finset.sum_congr rfl fun k _ => ?_
         have hk1 : k.val < m := k.isLt
         have hk2 : ¬ k.val + m < m := by omega
         have hzero1 : mkB A.val A.inv.transpose ⟨k.val, by omega⟩ j = 0 := by
           simp only [mkB, Matrix.of_apply, hk1, hj, ↓reduceDIte]
         rw [hzero1, mul_zero, zero_add]
         have hleft : ∑ l : Fin (2 * m), mkB A.val A.inv.transpose l i *
             darbouxSympForm m K l ⟨k.val + m, by omega⟩ = A.val k ⟨i.val, hi⟩ := by
           rw [fin_two_mul_sum, Finset.sum_eq_single k]
           · have hl1 : k.val < m := k.isLt
             have hl2 : ¬ k.val + m < m := by omega
             simp only [mkB, Matrix.of_apply, hl1, hl2, hi, ↓reduceDIte, zero_mul, add_zero]
             rw [hJrow]; simp only [hl1, ↓reduceDIte, ↓reduceIte, mul_one]
           · intro l _ hlk
             have hl1 : l.val < m := l.isLt
             have hl2 : ¬ l.val + m < m := by omega
             simp only [mkB, Matrix.of_apply, hl1, hl2, hi, ↓reduceDIte, zero_mul, add_zero]
             rw [hJrow]; simp only [hl1, ↓reduceDIte]
             have hne : k.val + m ≠ l.val + m := fun h => hlk (Fin.ext (by omega))
             simp only [hne, ↓reduceIte, mul_zero]
           · intro h; exact absurd (Finset.mem_univ _) h
         rw [hleft]
         simp only [mkB, Matrix.of_apply, hk2, hj, ↓reduceDIte, Matrix.transpose_apply]
         have hksub : (⟨k.val + m - m, by omega⟩ : Fin m) = k :=
           Fin.ext (Nat.add_sub_cancel k.val m)
         rw [hksub]
       rw [hsum, hAt, Matrix.one_apply]
       have hiff : (⟨i.val, hi⟩ : Fin m) = ⟨j.val - m, by omega⟩ ↔ j.val = i.val + m :=
         ⟨fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega,
          fun h => Fin.ext (by dsimp only; omega)⟩
       simp only [hiff]
     · have hJij : darbouxSympForm m K i j = if j.val + m = i.val then -1 else 0 := by
         rw [hJrow]; simp only [hi, ↓reduceDIte]
       rw [hJij]
       have hsum : ∑ k : Fin m,
           ((∑ l : Fin (2 * m), mkB A.val A.inv.transpose l i *
               darbouxSympForm m K l ⟨k.val, by omega⟩) *
             mkB A.val A.inv.transpose ⟨k.val, by omega⟩ j +
           (∑ l : Fin (2 * m), mkB A.val A.inv.transpose l i *
               darbouxSympForm m K l ⟨k.val + m, by omega⟩) *
             mkB A.val A.inv.transpose ⟨k.val + m, by omega⟩ j) =
           -(A.inv * A.val) ⟨i.val - m, by omega⟩ ⟨j.val, hj⟩ := by
         rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
         refine Finset.sum_congr rfl fun k _ => ?_
         have hk1 : k.val < m := k.isLt
         have hk2 : ¬ k.val + m < m := by omega
         have hzero2 : mkB A.val A.inv.transpose ⟨k.val + m, by omega⟩ j = 0 := by
           simp only [mkB, Matrix.of_apply, hk2, hj, ↓reduceDIte]
         rw [hzero2, mul_zero, add_zero]
         have hleft : ∑ l : Fin (2 * m), mkB A.val A.inv.transpose l i *
             darbouxSympForm m K l ⟨k.val, by omega⟩ = -A.inv ⟨i.val - m, by omega⟩ k := by
           rw [fin_two_mul_sum, Finset.sum_eq_single k]
           · have hl1 : k.val < m := k.isLt
             have hl2 : ¬ k.val + m < m := by omega
             simp only [mkB, Matrix.of_apply, hl1, hl2, hi, ↓reduceDIte, zero_mul, zero_add]
             rw [hJrow]; simp only [hl2, ↓reduceDIte, ↓reduceIte, mul_neg, mul_one,
               Matrix.transpose_apply]
             have hksub : (⟨k.val + m - m, by omega⟩ : Fin m) = k :=
               Fin.ext (Nat.add_sub_cancel k.val m)
             rw [hksub]
           · intro l _ hlk
             have hl1 : l.val < m := l.isLt
             have hl2 : ¬ l.val + m < m := by omega
             simp only [mkB, Matrix.of_apply, hl1, hl2, hi, ↓reduceDIte, zero_mul, zero_add]
             rw [hJrow]; simp only [hl2, ↓reduceDIte]
             have hne : k.val + m ≠ l.val + m := fun h => hlk (Fin.ext (by omega))
             simp only [hne, ↓reduceIte, mul_zero]
           · intro h; exact absurd (Finset.mem_univ _) h
         rw [hleft]
         simp only [mkB, Matrix.of_apply, hk1, hj, ↓reduceDIte, neg_mul]
       rw [hsum, A.inv_val, Matrix.one_apply]
       have hiff : (⟨i.val - m, by omega⟩ : Fin m) = ⟨j.val, hj⟩ ↔ j.val + m = i.val :=
         ⟨fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega,
          fun h => Fin.ext (by dsimp only; omega)⟩
       by_cases h : j.val + m = i.val
       · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h)),
           ite_eq_left_of_eq_true _ _ (eq_true h)]
       · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (hiff.mp h'))),
           ite_eq_right_of_eq_false _ _ (eq_false h), neg_zero]
     · have hJ0 : darbouxSympForm m K i j = 0 := by
         rw [hJrow]; simp only [hi, ↓reduceDIte]
         exact ite_eq_right_of_eq_false _ _ (eq_false (by omega))
       rw [hJ0]
       refine Finset.sum_eq_zero fun k _ => ?_
       have hk1 : k.val < m := k.isLt
       have hk2 : ¬ k.val + m < m := by omega
       have hzero1 : mkB A.val A.inv.transpose ⟨k.val, by omega⟩ j = 0 := by
         simp only [mkB, Matrix.of_apply, hk1, hj, ↓reduceDIte]
       rw [hzero1, mul_zero, zero_add]
       have hmid : ∑ l : Fin (2 * m), mkB A.val A.inv.transpose l i *
           darbouxSympForm m K l ⟨k.val + m, by omega⟩ = 0 := by
         rw [fin_two_mul_sum]
         refine Finset.sum_eq_zero fun l _ => ?_
         have hl1 : l.val < m := l.isLt
         have hl2 : ¬ l.val + m < m := by omega
         simp only [mkB, Matrix.of_apply, hl1, hl2, hi, ↓reduceDIte, zero_mul, zero_add]
         rw [hJrow]; simp only [hl2, ↓reduceDIte]
         have hne : k.val + m + m ≠ l.val + m := by omega
         simp only [hne, ↓reduceIte, mul_zero]
       rw [hmid, zero_mul]⟩

private def sympBlockSiegelMat {m : ℕ} {K : Type u} [CommRing K]
    (S : Matrix (Fin m) (Fin m) K) : Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
  Matrix.of fun i j =>
    (if i = j then 1 else 0) +
      if hi : i.val < m then
        if hj : j.val < m then 0 else S ⟨i.val, hi⟩ ⟨j.val - m, by omega⟩
      else 0

private lemma sympBlockSiegelMat_mul {m : ℕ} {K : Type u} [CommRing K]
    (S₁ S₂ : Matrix (Fin m) (Fin m) K) :
    sympBlockSiegelMat S₁ * sympBlockSiegelMat S₂ = sympBlockSiegelMat (S₁ + S₂) := by
  ext i j
  simp only [Matrix.mul_apply, sympBlockSiegelMat, Matrix.of_apply, Matrix.add_apply]
  rw [fin_two_mul_sum]
  by_cases hi : i.val < m <;> by_cases hj : j.val < m
  · simp only [hi, hj, ↓reduceDIte, add_zero]
    rw [Finset.sum_eq_single ⟨i.val, hi⟩]
    · have hk1 : i.val < m := hi
      have hk2 : ¬ i.val + m < m := by omega
      have hne : i ≠ ⟨i.val + m, by omega⟩ := fin_ne_of_val_ne (by dsimp only; omega)
      have hne2 : (⟨i.val + m, by omega⟩ : Fin (2 * m)) ≠ j :=
        fin_ne_of_val_ne (by dsimp only; omega)
      simp only [hk1, hk2, hne, hne2, ↓reduceDIte, ↓reduceIte, add_zero, zero_add, one_mul,
        mul_zero]
    · intro k _ hk
      have hk1 : k.val < m := k.isLt
      have hk2 : ¬ k.val + m < m := by omega
      have hne1 : i ≠ ⟨k.val, by omega⟩ := fun h => hk (Fin.ext (by
        have hv := congrArg Fin.val h; dsimp only at hv; exact hv.symm))
      have hne2 : i ≠ ⟨k.val + m, by omega⟩ := fin_ne_of_val_ne (by dsimp only; omega)
      have hne3 : (⟨k.val + m, by omega⟩ : Fin (2 * m)) ≠ j :=
        fin_ne_of_val_ne (by dsimp only; omega)
      simp only [hk1, hk2, hne1, hne2, hne3, ↓reduceDIte, ↓reduceIte, add_zero, zero_add,
        zero_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hij : i ≠ j := fun h => hj (h ▸ hi)
    simp only [hi, hj, hij, ↓reduceDIte, ↓reduceIte, zero_add]
    have hsum1 : ∑ k : Fin m,
        ((if i = ⟨k.val, by omega⟩ then (1 : K) else 0) +
          if h : k.val < m then 0 else S₁ ⟨i.val, hi⟩ ⟨k.val - m, by omega⟩) *
        ((if (⟨k.val, by omega⟩ : Fin (2 * m)) = j then 1 else 0) +
          if h : k.val < m then S₂ ⟨k.val, h⟩ ⟨j.val - m, by omega⟩ else 0) =
        S₂ ⟨i.val, hi⟩ ⟨j.val - m, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨i.val, hi⟩]
      · have hne : (⟨i.val, by omega⟩ : Fin (2 * m)) ≠ j := fun h => hj (by
          have hv := congrArg Fin.val h; dsimp only at hv; omega)
        simp only [hi, hne, ↓reduceDIte, ↓reduceIte, add_zero, zero_add, one_mul]
      · intro k _ hk
        have hk1 : k.val < m := k.isLt
        have hne : i ≠ ⟨k.val, by omega⟩ := fun h => hk (Fin.ext (by
          have hv := congrArg Fin.val h; dsimp only at hv; exact hv.symm))
        simp only [hk1, hne, ↓reduceDIte, ↓reduceIte, add_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum2 : ∑ k : Fin m,
        ((if i = ⟨k.val + m, by omega⟩ then (1 : K) else 0) +
          if h : k.val + m < m then 0 else S₁ ⟨i.val, hi⟩ ⟨k.val + m - m, by omega⟩) *
        ((if (⟨k.val + m, by omega⟩ : Fin (2 * m)) = j then 1 else 0) +
          if h : k.val + m < m then S₂ ⟨k.val + m, h⟩ ⟨j.val - m, by omega⟩ else 0) =
        S₁ ⟨i.val, hi⟩ ⟨j.val - m, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨j.val - m, by omega⟩]
      · have hne : i ≠ ⟨j.val - m + m, by omega⟩ := fin_ne_of_val_ne (by dsimp only; omega)
        have hge : ¬ j.val - m + m < m := by omega
        have heq : (⟨j.val - m + m, by omega⟩ : Fin (2 * m)) = j := Fin.ext (by dsimp only; omega)
        simp only [hge, heq, hij, ↓reduceDIte, ↓reduceIte, zero_add, add_zero, mul_one]
        congr 1; exact Fin.ext (Nat.add_sub_cancel _ m)
      · intro k _ hk
        have hge : ¬ k.val + m < m := by omega
        have hne : (⟨k.val + m, by omega⟩ : Fin (2 * m)) ≠ j := fun h => hk (Fin.ext (by
          have hv := congrArg Fin.val h; dsimp only at hv; dsimp only; omega))
        simp only [hge, hne, ↓reduceDIte, ↓reduceIte, add_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_add_distrib, hsum1, hsum2, add_comm]
  · have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp only [hi, hj, hij, ↓reduceDIte, ↓reduceIte, add_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk1 : k.val < m := k.isLt
    have hk2 : ¬ k.val + m < m := by omega
    have hne1 : i ≠ ⟨k.val, by omega⟩ := fun h => hi (by
      have hv := congrArg Fin.val h; dsimp only at hv; omega)
    have hne2 : (⟨k.val + m, by omega⟩ : Fin (2 * m)) ≠ j := fin_ne_of_val_ne (by dsimp only; omega)
    simp only [hk1, hk2, hne1, hne2, ↓reduceDIte, ↓reduceIte, add_zero, zero_mul, mul_zero]
  · simp only [hi, hj, ↓reduceDIte, add_zero]
    rw [Finset.sum_eq_single ⟨i.val - m, by omega⟩]
    · have hlt : ¬ i.val - m + m < m := by omega
      have hne1 : i ≠ ⟨i.val - m, by omega⟩ := fun h => hi (by
        have hv := congrArg Fin.val h; dsimp only at hv; omega)
      have heq : (⟨i.val - m + m, by omega⟩ : Fin (2 * m)) = i := Fin.ext (by dsimp only; omega)
      simp only [hlt, hne1, heq, ↓reduceDIte, ↓reduceIte, add_zero, zero_mul, zero_add, one_mul]
    · intro k _ hk
      have hne1 : i ≠ ⟨k.val, by omega⟩ := fun h => hi (by
        have hv := congrArg Fin.val h; dsimp only at hv; omega)
      have hne2 : i ≠ ⟨k.val + m, by omega⟩ := fun h => hk (Fin.ext (by
        have hv := congrArg Fin.val h; dsimp only at hv; dsimp only; omega))
      simp only [hne1, hne2, ↓reduceIte, add_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma sympBlockSiegelMat_zero {m : ℕ} {K : Type u} [CommRing K] :
    sympBlockSiegelMat (0 : Matrix (Fin m) (Fin m) K) = 1 := by
  ext i j
  simp only [sympBlockSiegelMat, Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply]
  by_cases hi : i.val < m <;> by_cases hj : j.val < m <;>
    simp only [hi, hj, ↓reduceDIte, add_zero]

private def sympBlockSiegel {m : ℕ} {K : Type u} [CommRing K]
    (S : Matrix (Fin m) (Fin m) K) (hS : S.transpose = S) : SympMatGroup m K :=
  ⟨{ val := sympBlockSiegelMat S
     inv := sympBlockSiegelMat (-S)
     val_inv := by rw [sympBlockSiegelMat_mul, add_neg_cancel, sympBlockSiegelMat_zero]
     inv_val := by rw [sympBlockSiegelMat_mul, neg_add_cancel, sympBlockSiegelMat_zero] },
   by
     change (sympBlockSiegelMat S).transpose * darbouxSympForm m K * sympBlockSiegelMat S =
       darbouxSympForm m K
     let U : Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
       Matrix.of fun i j =>
         if hi : i.val < m then
           if hj : j.val < m then 0 else S ⟨i.val, hi⟩ ⟨j.val - m, by omega⟩
         else 0
     have hU : sympBlockSiegelMat S = 1 + U := by
       ext i j; simp only [sympBlockSiegelMat, U, Matrix.add_apply, Matrix.one_apply,
         Matrix.of_apply]
     rw [hU, Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.one_mul,
       Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_one, Matrix.mul_one]
     have hUJ : U.transpose * darbouxSympForm m K = -(darbouxSympForm m K * U) := by
       ext i j
       simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
       by_cases hi : i.val < m
       · have hL : ∑ k : Fin (2 * m),
             (if hk : k.val < m then
               if hi' : i.val < m then 0 else S ⟨k.val, hk⟩ ⟨i.val - m, by omega⟩
             else 0) * darbouxSympForm m K k j = 0 := by
           refine Finset.sum_eq_zero fun k _ => ?_
           by_cases hk : k.val < m <;> simp only [hk, hi, ↓reduceDIte, zero_mul]
         have hR : ∑ k : Fin (2 * m), darbouxSympForm m K i k *
             (if hk : k.val < m then
               if hj : j.val < m then 0 else S ⟨k.val, hk⟩ ⟨j.val - m, by omega⟩
             else 0) = 0 := by
           refine Finset.sum_eq_zero fun k _ => ?_
           by_cases hk : k.val < m
           · have hJ0 : darbouxSympForm m K i k = 0 := by
               simp only [darbouxSympForm, Matrix.of_apply]
               have h1 : i.val + m ≠ k.val := by omega
               have h2 : k.val + m ≠ i.val := by omega
               simp only [h1, h2, ↓reduceIte]
             rw [hJ0, zero_mul]
           · simp only [hk, ↓reduceDIte, mul_zero]
         rw [hL, hR, neg_zero]
       · by_cases hj : j.val < m
         · have hL : ∑ k : Fin (2 * m),
               (if hk : k.val < m then
                 if hi' : i.val < m then 0 else S ⟨k.val, hk⟩ ⟨i.val - m, by omega⟩
               else 0) * darbouxSympForm m K k j = 0 := by
             refine Finset.sum_eq_zero fun k _ => ?_
             by_cases hk : k.val < m
             · have hJ0 : darbouxSympForm m K k j = 0 := by
                 simp only [darbouxSympForm, Matrix.of_apply]
                 have h1 : k.val + m ≠ j.val := by omega
                 have h2 : j.val + m ≠ k.val := by omega
                 simp only [h1, h2, ↓reduceIte]
               rw [hJ0, mul_zero]
             · simp only [hk, ↓reduceDIte, zero_mul]
           have hR : ∑ k : Fin (2 * m), darbouxSympForm m K i k *
               (if hk : k.val < m then
                 if hj' : j.val < m then 0 else S ⟨k.val, hk⟩ ⟨j.val - m, by omega⟩
               else 0) = 0 := by
             refine Finset.sum_eq_zero fun k _ => ?_
             by_cases hk : k.val < m <;> simp only [hk, hj, ↓reduceDIte, mul_zero]
           rw [hL, hR, neg_zero]
         · have hL : ∑ k : Fin (2 * m),
               (if hk : k.val < m then
                 if hi' : i.val < m then 0 else S ⟨k.val, hk⟩ ⟨i.val - m, by omega⟩
               else 0) * darbouxSympForm m K k j =
               S ⟨j.val - m, by omega⟩ ⟨i.val - m, by omega⟩ := by
             rw [Finset.sum_eq_single ⟨j.val - m, by omega⟩]
             · have hlt : j.val - m < m := by omega
               simp only [hlt, hi, ↓reduceDIte, darbouxSympForm, Matrix.of_apply]
               have heq : j.val - m + m = j.val := by omega
               simp only [heq, ↓reduceIte, mul_one]
             · intro k _ hk
               by_cases hlt : k.val < m
               · have hJ0 : darbouxSympForm m K k j = 0 := by
                   simp only [darbouxSympForm, Matrix.of_apply]
                   have h1 : k.val + m ≠ j.val := fun h => hk (Fin.ext (by dsimp only; omega))
                   have h2 : j.val + m ≠ k.val := by omega
                   simp only [h1, h2, ↓reduceIte]
                 rw [hJ0, mul_zero]
               · simp only [hlt, ↓reduceDIte, zero_mul]
             · intro h; exact absurd (Finset.mem_univ _) h
           have hR : ∑ k : Fin (2 * m), darbouxSympForm m K i k *
               (if hk : k.val < m then
                 if hj' : j.val < m then 0 else S ⟨k.val, hk⟩ ⟨j.val - m, by omega⟩
               else 0) = -S ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩ := by
             rw [Finset.sum_eq_single ⟨i.val - m, by omega⟩]
             · have hlt : i.val - m < m := by omega
               simp only [hlt, hj, ↓reduceDIte, darbouxSympForm, Matrix.of_apply]
               have h1 : i.val + m ≠ i.val - m := by omega
               have h2 : i.val - m + m = i.val := by omega
               simp only [h1, h2, ↓reduceIte, neg_one_mul]
             · intro k _ hk
               by_cases hlt : k.val < m
               · have hJ0 : darbouxSympForm m K i k = 0 := by
                   simp only [darbouxSympForm, Matrix.of_apply]
                   have h1 : i.val + m ≠ k.val := by omega
                   have h2 : k.val + m ≠ i.val := fun h => hk (Fin.ext (by dsimp only; omega))
                   simp only [h1, h2, ↓reduceIte]
                 rw [hJ0, zero_mul]
               · simp only [hlt, ↓reduceDIte, mul_zero]
             · intro h; exact absurd (Finset.mem_univ _) h
           rw [hL, hR, neg_neg]
           exact congrFun (congrFun hS ⟨i.val - m, by omega⟩) ⟨j.val - m, by omega⟩
     have hUJU : U.transpose * darbouxSympForm m K * U = 0 := by
       ext i j
       rw [hUJ, Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply]
       have h0 : ∑ k : Fin (2 * m), (darbouxSympForm m K * U) i k * U k j = 0 := by
         refine Finset.sum_eq_zero fun k _ => ?_
         by_cases hk : k.val < m
         · have hJU0 : (darbouxSympForm m K * U) i k = 0 := by
             simp only [U, Matrix.mul_apply, Matrix.of_apply]
             refine Finset.sum_eq_zero fun l _ => ?_
             by_cases hl : l.val < m <;> simp only [hl, hk, ↓reduceDIte, mul_zero]
           rw [hJU0, zero_mul]
         · simp only [U, Matrix.of_apply, hk, ↓reduceDIte, mul_zero]
       rw [h0, neg_zero]; rfl
     rw [hUJU, hUJ]
     abel⟩

private lemma sympBlockDiag_conj_siegel {m : ℕ} {K : Type u} [CommRing K]
    (A : Matrix.GeneralLinearGroup (Fin m) K) (S : Matrix (Fin m) (Fin m) K)
    (hS : S.transpose = S) :
    sympBlockDiag A * sympBlockSiegel S hS * (sympBlockDiag A)⁻¹ * (sympBlockSiegel S hS)⁻¹ =
      sympBlockSiegel (A.val * S * A.val.transpose - S)
        (by rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, hS, Matrix.mul_assoc]) := by
  have hconj : sympBlockDiag A * sympBlockSiegel S hS * (sympBlockDiag A)⁻¹ =
      sympBlockSiegel (A.val * S * A.val.transpose)
        (by rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS,
          Matrix.mul_assoc]) := by
    rw [mul_inv_eq_iff_eq_mul]
    apply Subtype.ext; apply Units.ext
    ext i j
    change ((sympBlockDiag A).val.val * sympBlockSiegelMat S) i j =
      (sympBlockSiegelMat (A.val * S * A.val.transpose) * (sympBlockDiag A).val.val) i j
    simp only [Matrix.mul_apply]
    rw [fin_two_mul_sum, fin_two_mul_sum]
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · have hL : ∑ k : Fin m,
          ((sympBlockDiag A).val.val i ⟨k.val, by omega⟩ *
              sympBlockSiegelMat S ⟨k.val, by omega⟩ j +
            (sympBlockDiag A).val.val i ⟨k.val + m, by omega⟩ *
              sympBlockSiegelMat S ⟨k.val + m, by omega⟩ j) =
          A.val ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
        rw [Finset.sum_eq_single ⟨j.val, hj⟩]
        · have hk2 : ¬ j.val + m < m := by omega
          have hne : (⟨j.val + m, by omega⟩ : Fin (2 * m)) ≠ j :=
            fin_ne_of_val_ne (by dsimp only; omega)
          simp only [sympBlockDiag, sympBlockSiegelMat, Matrix.of_apply, hi, hj, hk2, hne,
            ↓reduceDIte, ↓reduceIte, add_zero, mul_one, zero_mul]
        · intro k _ hk
          have hk1 : k.val < m := k.isLt
          have hk2 : ¬ k.val + m < m := by omega
          have hne1 : (⟨k.val, by omega⟩ : Fin (2 * m)) ≠ j := fun h => hk (Fin.ext (by
            have hv := congrArg Fin.val h; dsimp only at hv; exact hv))
          have hne2 : (⟨k.val + m, by omega⟩ : Fin (2 * m)) ≠ j :=
            fin_ne_of_val_ne (by dsimp only; omega)
          simp only [sympBlockDiag, sympBlockSiegelMat, Matrix.of_apply, hi, hj, hk1, hk2,
            hne1, hne2, ↓reduceDIte, ↓reduceIte, add_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hR : ∑ k : Fin m,
          (sympBlockSiegelMat (A.val * S * A.val.transpose) i ⟨k.val, by omega⟩ *
              (sympBlockDiag A).val.val ⟨k.val, by omega⟩ j +
            sympBlockSiegelMat (A.val * S * A.val.transpose) i ⟨k.val + m, by omega⟩ *
              (sympBlockDiag A).val.val ⟨k.val + m, by omega⟩ j) =
          A.val ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
        rw [Finset.sum_eq_single ⟨i.val, hi⟩]
        · have hk2 : ¬ i.val + m < m := by omega
          simp only [sympBlockDiag, sympBlockSiegelMat, Matrix.of_apply, hi, hj, hk2,
            ↓reduceDIte, ↓reduceIte, add_zero, one_mul, mul_zero]
        · intro k _ hk
          have hk1 : k.val < m := k.isLt
          have hk2 : ¬ k.val + m < m := by omega
          have hne : i ≠ ⟨k.val, by omega⟩ := fun h => hk (Fin.ext (by
            have hv := congrArg Fin.val h; dsimp only at hv; exact hv.symm))
          simp only [sympBlockDiag, sympBlockSiegelMat, Matrix.of_apply, hi, hj, hk1, hk2, hne,
            ↓reduceDIte, ↓reduceIte, add_zero, zero_mul, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL, hR]
    · have hL : ∑ k : Fin m,
          ((sympBlockDiag A).val.val i ⟨k.val, by omega⟩ *
              sympBlockSiegelMat S ⟨k.val, by omega⟩ j +
            (sympBlockDiag A).val.val i ⟨k.val + m, by omega⟩ *
              sympBlockSiegelMat S ⟨k.val + m, by omega⟩ j) =
          (A.val * S) ⟨i.val, hi⟩ ⟨j.val - m, by omega⟩ := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk1 : k.val < m := k.isLt
        have hk2 : ¬ k.val + m < m := by omega
        have hne : (⟨k.val, by omega⟩ : Fin (2 * m)) ≠ j := fun h => hj (by
          have hv := congrArg Fin.val h; dsimp only at hv; omega)
        simp only [sympBlockDiag, sympBlockSiegelMat, Matrix.of_apply, hi, hj, hk1, hk2, hne,
          ↓reduceDIte, ↓reduceIte, zero_add, zero_mul, add_zero]
      have hR : ∑ k : Fin m,
          (sympBlockSiegelMat (A.val * S * A.val.transpose) i ⟨k.val, by omega⟩ *
              (sympBlockDiag A).val.val ⟨k.val, by omega⟩ j +
            sympBlockSiegelMat (A.val * S * A.val.transpose) i ⟨k.val + m, by omega⟩ *
              (sympBlockDiag A).val.val ⟨k.val + m, by omega⟩ j) =
          ((A.val * S * A.val.transpose) * A.inv.transpose) ⟨i.val, hi⟩ ⟨j.val - m, by omega⟩ := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk1 : k.val < m := k.isLt
        have hk2 : ¬ k.val + m < m := by omega
        have hne : i ≠ ⟨k.val + m, by omega⟩ := fin_ne_of_val_ne (by dsimp only; omega)
        simp only [sympBlockDiag, sympBlockSiegelMat, Matrix.of_apply, hi, hj, hk1, hk2, hne,
          ↓reduceDIte, ↓reduceIte, mul_zero, zero_add]
        have hksub : (⟨k.val + m - m, by omega⟩ : Fin m) = k := Fin.ext (Nat.add_sub_cancel k.val m)
        rw [hksub]
      rw [hL, hR, Matrix.mul_assoc (A.val * S), ← Matrix.transpose_mul, A.inv_val,
        Matrix.transpose_one, Matrix.mul_one]
    · have hL : ∑ k : Fin m,
          ((sympBlockDiag A).val.val i ⟨k.val, by omega⟩ *
              sympBlockSiegelMat S ⟨k.val, by omega⟩ j +
            (sympBlockDiag A).val.val i ⟨k.val + m, by omega⟩ *
              sympBlockSiegelMat S ⟨k.val + m, by omega⟩ j) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hk1 : k.val < m := k.isLt
        have hk2 : ¬ k.val + m < m := by omega
        have hne : (⟨k.val + m, by omega⟩ : Fin (2 * m)) ≠ j :=
          fin_ne_of_val_ne (by dsimp only; omega)
        simp only [sympBlockDiag, sympBlockSiegelMat, Matrix.of_apply, hi, hj, hk1, hk2, hne,
          ↓reduceDIte, ↓reduceIte, add_zero, zero_mul, mul_zero]
      have hR : ∑ k : Fin m,
          (sympBlockSiegelMat (A.val * S * A.val.transpose) i ⟨k.val, by omega⟩ *
              (sympBlockDiag A).val.val ⟨k.val, by omega⟩ j +
            sympBlockSiegelMat (A.val * S * A.val.transpose) i ⟨k.val + m, by omega⟩ *
              (sympBlockDiag A).val.val ⟨k.val + m, by omega⟩ j) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hk1 : k.val < m := k.isLt
        have hk2 : ¬ k.val + m < m := by omega
        have hne : i ≠ ⟨k.val, by omega⟩ := fun h => hi (by
          have hv := congrArg Fin.val h; dsimp only at hv; omega)
        simp only [sympBlockDiag, sympBlockSiegelMat, Matrix.of_apply, hi, hj, hk1, hk2, hne,
          ↓reduceDIte, ↓reduceIte, add_zero, zero_mul, mul_zero]
      rw [hL, hR]
    · have hL : ∑ k : Fin m,
          ((sympBlockDiag A).val.val i ⟨k.val, by omega⟩ *
              sympBlockSiegelMat S ⟨k.val, by omega⟩ j +
            (sympBlockDiag A).val.val i ⟨k.val + m, by omega⟩ *
              sympBlockSiegelMat S ⟨k.val + m, by omega⟩ j) =
          A.inv.transpose ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨j.val - m, by omega⟩]
        · have hk1 : j.val - m < m := by omega
          have heq : (⟨j.val - m + m, by omega⟩ : Fin (2 * m)) = j := Fin.ext (by dsimp only; omega)
          simp only [sympBlockDiag, sympBlockSiegelMat, Matrix.of_apply, hi, hj, hk1, heq,
            ↓reduceDIte, ↓reduceIte, zero_mul, zero_add, add_zero, mul_one]
        · intro k _ hk
          have hk1 : k.val < m := k.isLt
          have hk2 : ¬ k.val + m < m := by omega
          have hne : (⟨k.val + m, by omega⟩ : Fin (2 * m)) ≠ j := fun h => hk (Fin.ext (by
            have hv := congrArg Fin.val h; dsimp only at hv; dsimp only; omega))
          simp only [sympBlockDiag, sympBlockSiegelMat, Matrix.of_apply, hi, hj, hk1, hk2, hne,
            ↓reduceDIte, ↓reduceIte, zero_mul, add_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hR : ∑ k : Fin m,
          (sympBlockSiegelMat (A.val * S * A.val.transpose) i ⟨k.val, by omega⟩ *
              (sympBlockDiag A).val.val ⟨k.val, by omega⟩ j +
            sympBlockSiegelMat (A.val * S * A.val.transpose) i ⟨k.val + m, by omega⟩ *
              (sympBlockDiag A).val.val ⟨k.val + m, by omega⟩ j) =
          A.inv.transpose ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨i.val - m, by omega⟩]
        · have hk1 : i.val - m < m := by omega
          have heq : (⟨i.val - m + m, by omega⟩ : Fin (2 * m)) = i := Fin.ext (by dsimp only; omega)
          simp only [sympBlockDiag, sympBlockSiegelMat, Matrix.of_apply, hi, hj, hk1, heq,
            ↓reduceDIte, ↓reduceIte, mul_zero, zero_add, add_zero, one_mul]
        · intro k _ hk
          have hk1 : k.val < m := k.isLt
          have hk2 : ¬ k.val + m < m := by omega
          have hne : i ≠ ⟨k.val + m, by omega⟩ := fun h => hk (Fin.ext (by
            have hv := congrArg Fin.val h; dsimp only at hv; dsimp only; omega))
          simp only [sympBlockDiag, sympBlockSiegelMat, Matrix.of_apply, hi, hj, hk1, hk2, hne,
            ↓reduceDIte, ↓reduceIte, mul_zero, add_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL, hR]
  rw [hconj]
  apply Subtype.ext; apply Units.ext
  change sympBlockSiegelMat (A.val * S * A.val.transpose) * sympBlockSiegelMat (-S) =
    sympBlockSiegelMat (A.val * S * A.val.transpose - S)
  rw [sympBlockSiegelMat_mul, sub_eq_add_neg]

private lemma sympTransvec_e0_eq_siegel {m : ℕ} {K : Type u} [CommRing K] (hm : 1 ≤ m) (c : K) :
    sympTransvec (Pi.single (⟨0, by omega⟩ : Fin (2 * m)) (1 : K)) c =
      sympBlockSiegel (Matrix.single (⟨0, by omega⟩ : Fin m) ⟨0, by omega⟩ (-c))
        (by ext i j; simp only [Matrix.transpose_apply, Matrix.single_apply, and_comm]) := by
  apply Subtype.ext; apply Units.ext
  ext i j
  change sympTransvecMat (Pi.single ⟨0, by omega⟩ 1) c i j =
    sympBlockSiegelMat (Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ (-c)) i j
  simp only [sympTransvecMat, sympBlockSiegelMat, Matrix.add_apply, Matrix.one_apply,
    Matrix.of_apply, Pi.single_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    darbouxSympForm, Matrix.single_apply]
  congr 1
  by_cases hi : i.val < m
  · by_cases hj : j.val < m
    · have h1 : j.val + m ≠ 0 := by omega
      have h2 : 0 + m ≠ j.val := by omega
      simp only [hi, hj, h1, h2, ↓reduceDIte, ↓reduceIte, mul_zero]
    · by_cases hi0 : i = ⟨0, by omega⟩
      · have hi0' : (⟨0, by omega⟩ : Fin m) = ⟨i.val, hi⟩ :=
          Fin.ext (by have hv := congrArg Fin.val hi0; dsimp only at hv ⊢; exact hv.symm)
        have h1 : j.val + m ≠ 0 := by omega
        have h2 : 0 + m = j.val ↔ (⟨0, by omega⟩ : Fin m) = ⟨j.val - m, by omega⟩ :=
          ⟨fun h => Fin.ext (by dsimp only; omega),
           fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega⟩
        simp only [hj, hi0, hi0', h1, h2, (by omega : 0 < m), ↓reduceDIte, ↓reduceIte, true_and,
          mul_one, mul_ite, mul_neg, mul_zero]
      · have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨i.val, hi⟩ := fun h =>
          hi0 (Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; exact hv.symm))
        simp only [hi, hj, hi0, hne, ↓reduceDIte, ↓reduceIte, false_and, mul_zero, zero_mul]
  · have hne : i ≠ ⟨0, by omega⟩ := fun h => hi (by rw [h]; exact hm)
    simp only [hi, hne, ↓reduceDIte, ↓reduceIte, mul_zero, zero_mul]

private lemma sympTransvec_zero {m : ℕ} {K : Type u} [CommRing K] (c : K) :
    sympTransvec (0 : Fin (2 * m) → K) c = 1 := by
  apply Subtype.ext; apply Units.ext; ext i j
  change (1 + Matrix.of fun a b : Fin (2 * m) =>
    c * (0 : Fin (2 * m) → K) a * (darbouxSympForm m K *ᵥ 0) b) i j =
    (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) K) i j
  simp only [Matrix.add_apply, Matrix.of_apply, Pi.zero_apply, mul_zero, zero_mul, add_zero]

private lemma sympMatGroup_perfect_of_cond {m : ℕ} {K : Type u} [Field K] (hm : 2 ≤ m)
    (hcond : m = 2 → ∃ a : K, a ≠ 0 ∧ a ≠ 1) :
    (⁅(⊤ : Subgroup (SympMatGroup m K)), (⊤ : Subgroup (SympMatGroup m K))⁆ :
      Subgroup (SympMatGroup m K)) = ⊤ := by
  set D := (⁅(⊤ : Subgroup (SympMatGroup m K)), (⊤ : Subgroup (SympMatGroup m K))⁆ :
    Subgroup (SympMatGroup m K))
  have hD_norm : D.Normal := Subgroup.commutator_normal ⊤ ⊤
  let e0 : Fin (2 * m) → K := Pi.single ⟨0, by omega⟩ 1
  have he0_ne : e0 ≠ 0 := fun h => by
    have h0 := congrFun h ⟨0, by omega⟩
    simp only [e0, Pi.single_eq_same, Pi.zero_apply] at h0
    exact one_ne_zero h0
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fin_ne_of_val_ne (by dsimp only [i0, i1]; omega)
  have he0_in : ∀ c : K, sympTransvec e0 c ∈ D := by
    intro c
    rw [sympTransvec_e0_eq_siegel (by omega)]
    have hcomm_mem : ∀ (A : Matrix.GeneralLinearGroup (Fin m) K)
        (S : Matrix (Fin m) (Fin m) K) (hS : S.transpose = S),
        sympBlockSiegel (A.val * S * A.val.transpose - S)
          (by rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, hS, Matrix.mul_assoc]) ∈ D := by
      intro A S hS
      rw [← sympBlockDiag_conj_siegel A S hS]
      exact Subgroup.commutator_mem_commutator trivial trivial
    have hcomm_of_eq : ∀ (A : Matrix.GeneralLinearGroup (Fin m) K)
        (S : Matrix (Fin m) (Fin m) K) (hS : S.transpose = S),
        A.val * S * A.val.transpose - S = Matrix.single i0 i0 (-c) →
        sympBlockSiegel (Matrix.single i0 i0 (-c))
          (by ext i j; simp only [Matrix.transpose_apply, Matrix.single_apply, and_comm]) ∈ D := by
      intro A S hS hcalc
      have heq : sympBlockSiegel (Matrix.single i0 i0 (-c))
            (by ext i j; simp only [Matrix.transpose_apply, Matrix.single_apply, and_comm]) =
          sympBlockSiegel (A.val * S * A.val.transpose - S)
            (by rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
              Matrix.transpose_transpose, hS, Matrix.mul_assoc]) := by
        apply Subtype.ext; apply Units.ext; change sympBlockSiegelMat _ = sympBlockSiegelMat _
        rw [hcalc]
      rw [heq]; exact hcomm_mem A S hS
    by_cases h2 : (2 : K) ≠ 0
    · let A : Matrix.GeneralLinearGroup (Fin m) K :=
        { val := Matrix.transvection i0 i1 1
          inv := Matrix.transvection i0 i1 (-1)
          val_inv := by rw [Matrix.transvection_mul_transvection_same i0 i1 h01, add_neg_cancel,
            Matrix.transvection_zero]
          inv_val := by rw [Matrix.transvection_mul_transvection_same i0 i1 h01, neg_add_cancel,
            Matrix.transvection_zero] }
      let t : K := (-c) * (2 : K)⁻¹
      let S : Matrix (Fin m) (Fin m) K := Matrix.single i0 i1 t + Matrix.single i1 i0 t
      have hS : S.transpose = S := by
        ext r s; simp only [S, Matrix.transpose_apply, Matrix.add_apply, Matrix.single_apply,
          add_comm, and_comm]
      have hcalc : A.val * S * A.val.transpose - S = Matrix.single i0 i0 (-c) := by
        ext r s
        have hAS : A.val * S = Matrix.single i0 i0 t + Matrix.single i0 i1 t +
            Matrix.single i1 i0 t := by
          simp only [A, S, Matrix.transvection, Matrix.add_mul, Matrix.mul_add,
            Matrix.single_mul_single_same, matrix_single_mul_single_ne h01.symm, one_mul, add_zero]
          abel
        have hAt : A.val.transpose = 1 + Matrix.single i1 i0 1 := by
          ext a b; simp only [A, Matrix.transvection, Matrix.transpose_apply, Matrix.add_apply,
            Matrix.one_apply, Matrix.single_apply, eq_comm, and_comm]
        rw [hAS, hAt, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.add_mul,
          Matrix.single_mul_single_same, matrix_single_mul_single_ne h01,
          matrix_single_mul_single_ne h01, mul_one, add_zero, zero_add]
        simp only [S, Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply]
        by_cases hr : r = i0 <;> by_cases hs : s = i0
        · subst hr hs
          have h2t : t + t = -c := by
            simp only [t]; rw [← two_mul, mul_comm (2 : K), mul_assoc, inv_mul_cancel₀ h2, mul_one]
          simp only [h01.symm, ↓reduceIte, and_self, and_false, false_and, add_zero, sub_zero, h2t]
        · simp only [hr, Ne.symm hs, and_false, ↓reduceIte]; ring
        · simp only [hs, Ne.symm hr, false_and, ↓reduceIte]; ring
        · simp only [Ne.symm hr, Ne.symm hs, and_false, false_and, ↓reduceIte]; ring
      exact hcomm_of_eq A S hS hcalc
    · push Not at h2
      have hchar2 : ∀ x : K, x + x = 0 := fun x => by
        calc x + x = (2 : K) * x := by ring
        _ = 0 := by rw [h2, zero_mul]
      have hneg : ∀ x : K, -x = x := fun x =>
        eq_of_sub_eq_zero (by linear_combination -hchar2 x)
      by_cases hex_a : ∃ a : K, a ≠ 0 ∧ a ≠ 1
      · obtain ⟨a, ha0, ha1⟩ := hex_a
        have ha2 : a * a - 1 ≠ 0 := by
          intro h0
          have hfac : (a - 1) * (a - 1) = 0 := by
            have : (a - 1) * (a - 1) = a * a - 1 - (a + a) + 2 := by ring
            rw [this, h0, hchar2 a, h2]; ring
          exact ha1 (sub_eq_zero.mp ((mul_eq_zero.mp hfac).elim id id))
        let A : Matrix.GeneralLinearGroup (Fin m) K :=
          { val := Matrix.diagonal fun k => if k = i0 then a else 1
            inv := Matrix.diagonal fun k => if k = i0 then a⁻¹ else 1
            val_inv := by
              rw [Matrix.diagonal_mul_diagonal]
              ext r s; simp only [Matrix.diagonal_apply, Matrix.one_apply]
              split_ifs <;> first | exact mul_inv_cancel₀ ha0 | exact mul_one 1 | rfl
            inv_val := by
              rw [Matrix.diagonal_mul_diagonal]
              ext r s; simp only [Matrix.diagonal_apply, Matrix.one_apply]
              split_ifs <;> first | exact inv_mul_cancel₀ ha0 | exact mul_one 1 | rfl }
        let S : Matrix (Fin m) (Fin m) K := Matrix.single i0 i0 ((-c) * (a * a - 1)⁻¹)
        have hS : S.transpose = S := by
          ext r s; simp only [S, Matrix.transpose_apply, Matrix.single_apply, and_comm]
        have hcalc : A.val * S * A.val.transpose - S = Matrix.single i0 i0 (-c) := by
          ext r s
          simp only [A, S, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal,
            Matrix.sub_apply, Matrix.single_apply]
          by_cases hr : r = i0 <;> by_cases hs : s = i0
          · subst hr hs
            simp only [↓reduceIte, and_self]
            have : a * ((-c) * (a * a - 1)⁻¹) * a - (-c) * (a * a - 1)⁻¹ =
                (-c) * ((a * a - 1) * (a * a - 1)⁻¹) := by ring
            rw [this, mul_inv_cancel₀ ha2, mul_one]
          · simp only [hr, hs, Ne.symm hs, and_false, ↓reduceIte, mul_zero, zero_mul, sub_zero]
          · simp only [hr, hs, Ne.symm hr, false_and, ↓reduceIte, mul_zero, zero_mul, sub_zero]
          · simp only [hr, hs, Ne.symm hr, Ne.symm hs, and_false, ↓reduceIte, mul_zero, zero_mul,
              sub_zero]
        exact hcomm_of_eq A S hS hcalc
      · have hm3 : 3 ≤ m := by
          by_contra hlt
          exact hex_a (hcond (by omega))
        let i2 : Fin m := ⟨2, by omega⟩
        have h02 : i0 ≠ i2 := fin_ne_of_val_ne (by dsimp only [i0, i2]; omega)
        have h12 : i1 ≠ i2 := fin_ne_of_val_ne (by dsimp only [i1, i2]; omega)
        let A₁ : Matrix.GeneralLinearGroup (Fin m) K :=
          { val := Matrix.transvection i0 i2 1
            inv := Matrix.transvection i0 i2 (-1)
            val_inv := by rw [Matrix.transvection_mul_transvection_same i0 i2 h02, add_neg_cancel,
              Matrix.transvection_zero]
            inv_val := by rw [Matrix.transvection_mul_transvection_same i0 i2 h02, neg_add_cancel,
              Matrix.transvection_zero] }
        let S₁ : Matrix (Fin m) (Fin m) K := Matrix.single i1 i2 c + Matrix.single i2 i1 c
        have hS₁ : S₁.transpose = S₁ := by
          ext r s; simp only [S₁, Matrix.transpose_apply, Matrix.add_apply, Matrix.single_apply,
            add_comm, and_comm]
        have hcalc1 : A₁.val * S₁ * A₁.val.transpose - S₁ =
            Matrix.single i0 i1 c + Matrix.single i1 i0 c := by
          have hA₁S : A₁.val * S₁ = S₁ + Matrix.single i0 i1 c := by
            simp only [A₁, S₁, Matrix.transvection, Matrix.add_mul, Matrix.mul_add,
              Matrix.single_mul_single_same, matrix_single_mul_single_ne h12.symm, one_mul,
              add_zero]
            abel
          have hA₁t : A₁.val.transpose = 1 + Matrix.single i2 i0 1 := by
            ext a b; simp only [A₁, Matrix.transvection, Matrix.transpose_apply, Matrix.add_apply,
              Matrix.one_apply, Matrix.single_apply, eq_comm, and_comm]
          rw [hA₁S, hA₁t, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
          simp only [S₁, Matrix.add_mul, Matrix.single_mul_single_same,
            matrix_single_mul_single_ne h12, mul_one, add_zero]
          ext r s; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply]; ring
        let A₂ : Matrix.GeneralLinearGroup (Fin m) K :=
          { val := Matrix.transvection i0 i1 1
            inv := Matrix.transvection i0 i1 (-1)
            val_inv := by rw [Matrix.transvection_mul_transvection_same i0 i1 h01, add_neg_cancel,
              Matrix.transvection_zero]
            inv_val := by rw [Matrix.transvection_mul_transvection_same i0 i1 h01, neg_add_cancel,
              Matrix.transvection_zero] }
        let S₂ : Matrix (Fin m) (Fin m) K := Matrix.single i1 i1 c
        have hS₂ : S₂.transpose = S₂ := by
          ext r s; simp only [S₂, Matrix.transpose_apply, Matrix.single_apply, and_comm]
        have hcalc2 : A₂.val * S₂ * A₂.val.transpose - S₂ =
            Matrix.single i0 i0 c + (Matrix.single i0 i1 c + Matrix.single i1 i0 c) := by
          have hA₂S : A₂.val * S₂ = S₂ + Matrix.single i0 i1 c := by
            simp only [A₂, S₂, Matrix.transvection, Matrix.add_mul,
              Matrix.single_mul_single_same, one_mul]
          have hA₂t : A₂.val.transpose = 1 + Matrix.single i1 i0 1 := by
            ext a b; simp only [A₂, Matrix.transvection, Matrix.transpose_apply, Matrix.add_apply,
              Matrix.one_apply, Matrix.single_apply, eq_comm, and_comm]
          rw [hA₂S, hA₂t, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
          simp only [S₂, Matrix.single_mul_single_same, mul_one]
          ext r s; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply]; ring
        have h1_in := hcomm_mem A₁ S₁ hS₁
        have h2_in := hcomm_mem A₂ S₂ hS₂
        have hprod_eq : sympBlockSiegel (Matrix.single i0 i0 (-c))
              (by ext i j; simp only [Matrix.transpose_apply, Matrix.single_apply, and_comm]) =
            sympBlockSiegel (A₂.val * S₂ * A₂.val.transpose - S₂)
              (by rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
                Matrix.transpose_transpose, hS₂, Matrix.mul_assoc]) *
            sympBlockSiegel (A₁.val * S₁ * A₁.val.transpose - S₁)
              (by rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
                Matrix.transpose_transpose, hS₁, Matrix.mul_assoc]) := by
          apply Subtype.ext; apply Units.ext
          change sympBlockSiegelMat _ = sympBlockSiegelMat _ * sympBlockSiegelMat _
          rw [sympBlockSiegelMat_mul, hcalc1, hcalc2]
          congr 1; ext r s
          simp only [Matrix.add_apply, Matrix.single_apply]
          rw [hneg c]
          have : ∀ x y : K, x + (y + y) = x := fun x y => by rw [hchar2 y, add_zero]
          calc
            (if i0 = r ∧ i0 = s then c else 0)
                = (if i0 = r ∧ i0 = s then c else 0) +
                  (((if i0 = r ∧ i1 = s then c else 0) + (if i1 = r ∧ i0 = s then c else 0)) +
                   ((if i0 = r ∧ i1 = s then c else 0) + (if i1 = r ∧ i0 = s then c else 0))) :=
                  (this _ _).symm
            _ = _ := by ring
        rw [hprod_eq]
        exact D.mul_mem h2_in h1_in
  rw [eq_top_iff, ← (sympMatGroup_eq_closure_transvec m K).left, Subgroup.closure_le]
  rintro _ ⟨u, c, rfl⟩
  by_cases hu : u = 0
  · subst hu
    rw [sympTransvec_zero]; exact D.one_mem
  · obtain ⟨g, hg⟩ := (sympMatGroup_eq_closure_transvec m K).right e0 u he0_ne hu
    obtain ⟨_, _, _, _, _, _, _, _, hconj⟩ := darbouxSympForm_and_sympTransvec_basic m K
    have hconj := hconj g e0 c
    rw [hg] at hconj
    rw [← hconj]
    exact hD_norm.conj_mem _ (he0_in c) g

private lemma zmod2_ringEquiv_of_two_elems {K : Type u} [Field K]
    (h2 : ∀ a : K, a = 0 ∨ a = 1) : Nonempty (ZMod 2 ≃+* K) := by
  let _ : DecidableEq K := Classical.decEq K
  have h11 : (1 : K) + 1 = 0 := by
    rcases h2 (1 + 1) with h0 | h1
    · exact h0
    · exact absurd (add_left_cancel (h1.trans (add_zero (1 : K)).symm)) one_ne_zero
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  let f : ZMod 2 → K := fun x => if x = 0 then 0 else 1
  let g : K → ZMod 2 := fun a => if a = 0 then 0 else 1
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
    fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
  have h11z : (1 : ZMod 2) + 1 = 0 := by decide
  refine ⟨⟨⟨f, g, fun x => ?_, fun a => ?_⟩, fun x y => ?_, fun x y => ?_⟩⟩
  · rcases hz2 x with rfl | rfl <;> simp only [f, g, h10, one_ne_zero, ↓reduceIte]
  · rcases h2 a with rfl | rfl <;> simp only [g, f, one_ne_zero, h10, ↓reduceIte]
  · rcases hz2 x with rfl | rfl <;> rcases hz2 y with rfl | rfl <;>
      simp only [f, h10, ↓reduceIte, mul_zero, mul_one]
  · rcases hz2 x with rfl | rfl <;> rcases hz2 y with rfl | rfl <;>
      simp only [f, h10, h11z, ↓reduceIte, add_zero, zero_add, h11]

private def sympMatGroupMapRingEquiv (m : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : SympMatGroup m R ≃* SympMatGroup m S where
  toFun g :=
    ⟨{ val := g.val.val.map e
       inv := g.val.inv.map e
       val_inv := by
         rw [← Matrix.map_mul, g.val.val_inv, Matrix.map_one e (map_zero e) (map_one e)]
       inv_val := by
         rw [← Matrix.map_mul, g.val.inv_val, Matrix.map_one e (map_zero e) (map_one e)] },
     by
       change (g.val.val.map e).transpose * darbouxSympForm m S * g.val.val.map e =
         darbouxSympForm m S
       have hJ : (darbouxSympForm m R).map e = darbouxSympForm m S := by
         ext i j; simp only [Matrix.map_apply, darbouxSympForm, Matrix.of_apply]
         split_ifs <;> simp only [map_one, map_neg, map_zero]
       have hsymp : g.val.val.transpose * darbouxSympForm m R * g.val.val =
           darbouxSympForm m R := g.property
       rw [← hJ, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hsymp]⟩
  invFun g :=
    ⟨{ val := g.val.val.map e.symm
       inv := g.val.inv.map e.symm
       val_inv := by rw [← Matrix.map_mul, g.val.val_inv,
         Matrix.map_one e.symm (map_zero e.symm) (map_one e.symm)]
       inv_val := by rw [← Matrix.map_mul, g.val.inv_val,
         Matrix.map_one e.symm (map_zero e.symm) (map_one e.symm)] },
     by
       change (g.val.val.map e.symm).transpose * darbouxSympForm m R * g.val.val.map e.symm =
         darbouxSympForm m R
       have hJ : (darbouxSympForm m S).map e.symm = darbouxSympForm m R := by
         ext i j; simp only [Matrix.map_apply, darbouxSympForm, Matrix.of_apply]
         split_ifs <;> simp only [map_one, map_neg, map_zero]
       have hsymp : g.val.val.transpose * darbouxSympForm m S * g.val.val =
           darbouxSympForm m S := g.property
       rw [← hJ, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hsymp]⟩
  left_inv g := by
    apply Subtype.ext; apply Units.ext; ext i j
    simp only [Matrix.map_apply, RingEquiv.symm_apply_apply]
  right_inv g := by
    apply Subtype.ext; apply Units.ext; ext i j
    simp only [Matrix.map_apply, RingEquiv.apply_symm_apply]
  map_mul' a b := by
    apply Subtype.ext; apply Units.ext
    exact Matrix.map_mul

/-- Jordan–Dickson–Dieudonné complete all-field two-way simplicity dichotomy for `PSp_{2m}(K)`
(`2 ≤ m`). -/
theorem projSp_isSimpleGroup_all_fields_iff (m : ℕ) (K : Type u) [Field K] (hm : 2 ≤ m) :
    (IsSimpleGroup (ProjSp m K) ↔ (m = 2 → ∃ a : K, a ≠ 0 ∧ a ≠ 1)) ∧
      (⁅(⊤ : Subgroup (SympMatGroup m K)), (⊤ : Subgroup (SympMatGroup m K))⁆ = ⊤ ↔
        (m = 2 → ∃ a : K, a ≠ 0 ∧ a ≠ 1)) := by
  have hbad_imp : ¬ (m = 2 → ∃ a : K, a ≠ 0 ∧ a ≠ 1) →
      ¬ IsSimpleGroup (ProjSp m K) ∧
      (⁅(⊤ : Subgroup (SympMatGroup m K)), (⊤ : Subgroup (SympMatGroup m K))⁆ :
        Subgroup (SympMatGroup m K)) ≠ ⊤ := by
    intro hneg
    push Not at hneg
    obtain ⟨hm2, h2⟩ := hneg
    subst hm2
    have h2' : ∀ a : K, a = 0 ∨ a = 1 := fun a => by
      by_cases ha0 : a = 0
      · exact Or.inl ha0
      · exact Or.inr (h2 a ha0)
    obtain ⟨eR⟩ := zmod2_ringEquiv_of_two_elems h2'
    let eG : SympMatGroup 2 (ZMod 2) ≃* SympMatGroup 2 K := sympMatGroupMapRingEquiv 2 eR
    have hZbot : Subgroup.center (SympMatGroup 2 K) = ⊥ := by
      have h11 : (-1 : K) = 1 := by
        have h0 : (1 : K) + 1 = 0 := by
          have := map_add eR 1 1
          have h11z : (1 : ZMod 2) + 1 = 0 := by decide
          rw [h11z, map_zero, map_one] at this
          exact this.symm
        exact eq_of_sub_eq_zero (by linear_combination -h0)
      rw [eq_bot_iff]
      intro g hg
      rw [Subgroup.mem_bot]
      apply Subtype.ext; apply Units.ext
      rcases (mem_center_sympMatGroup_iff (by decide : 1 ≤ 2) g).mp hg with h | h
      · exact h
      · rw [h]
        change (-1 : Matrix (Fin 4) (Fin 4) K) = (1 : Matrix (Fin 4) (Fin 4) K)
        ext i j; simp only [Matrix.neg_apply, Matrix.one_apply]
        split_ifs
        · exact h11
        · exact neg_zero
    let eQ : ProjSp 2 K ≃* SympMatGroup 2 (ZMod 2) :=
      ((QuotientGroup.quotientMulEquivOfEq hZbot).trans QuotientGroup.quotientBot).trans eG.symm
    constructor
    · intro hS
      exact sympMatGroup_two_zmod2_card_and_derived.right.left eQ.symm.isSimpleGroup
    · intro hperf
      have hmap : (⁅(⊤ : Subgroup (SympMatGroup 2 (ZMod 2))), ⊤⁆ :
          Subgroup (SympMatGroup 2 (ZMod 2))).map eG.toMonoidHom = ⊤ := by
        rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ eG.surjective, hperf]
      have htop : (⁅(⊤ : Subgroup (SympMatGroup 2 (ZMod 2))), ⊤⁆ :
          Subgroup (SympMatGroup 2 (ZMod 2))) = ⊤ := by
        have hsub := Subgroup.comap_map_eq_self_of_injective (f := eG.toMonoidHom) eG.injective
          (⁅(⊤ : Subgroup (SympMatGroup 2 (ZMod 2))), ⊤⁆ : Subgroup (SympMatGroup 2 (ZMod 2)))
        rw [← hsub, hmap, Subgroup.comap_top]
      have h360 := sympMatGroup_two_zmod2_card_and_derived.right.right.right.right
      rw [htop, Subgroup.card_top, Nat.card_eq_fintype_card, sympMatGroup_two_zmod2_card] at h360
      omega
  have hgood_imp : (m = 2 → ∃ a : K, a ≠ 0 ∧ a ≠ 1) → IsSimpleGroup (ProjSp m K) := by
    intro hcond
    have hperf_Sp := sympMatGroup_perfect_of_cond hm hcond
    let _ : MulAction (Matrix.GeneralLinearGroup (Fin (2 * m)) K) (ProjLine (2 * m) K) :=
      glProjAction (2 * m) K
    let _ : MulAction (SympMatGroup m K) (ProjLine (2 * m) K) :=
      MulAction.compHom (ProjLine (2 * m) K) (SympMatGroup m K).subtype
    have hZ_act : ∀ z ∈ Subgroup.center (SympMatGroup m K),
        ∀ x : ProjLine (2 * m) K, z • x = x := by
      intro z hz x
      rcases (mem_center_sympMatGroup_iff (by omega) z).mp hz with h1 | h1
      · induction x using Quotient.ind with
        | _ v =>
          change mkProjLine (z.val.val *ᵥ v.val) _ = mkProjLine v.val v.property
          exact (mkProjLine_eq_iff _ _).mpr ⟨1, one_ne_zero, by
            rw [h1, Matrix.one_mulVec, one_smul]⟩
      · induction x using Quotient.ind with
        | _ v =>
          change mkProjLine (z.val.val *ᵥ v.val) _ = mkProjLine v.val v.property
          exact (mkProjLine_eq_iff _ _).mpr ⟨-1, neg_ne_zero.mpr one_ne_zero, by
            rw [h1, Matrix.neg_mulVec, Matrix.one_mulVec, neg_one_smul]⟩
    let _ : MulAction (ProjSp m K) (ProjLine (2 * m) K) :=
      quotMulAction (Subgroup.center (SympMatGroup m K)) hZ_act
    have hfaith : ∀ q : ProjSp m K, (∀ x : ProjLine (2 * m) K, q • x = x) → q = 1 := by
      intro q hq
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rw [QuotientGroup.eq_one_iff, mem_center_sympMatGroup_iff (by omega)]
      refine symp_eq_one_or_neg_one_of_scale (by omega) g fun v hv => ?_
      have hqv := hq (mkProjLine v hv)
      change mkProjLine (g.val.val *ᵥ v) _ = mkProjLine v hv at hqv
      obtain ⟨c, _, hc⟩ := (mkProjLine_eq_iff _ _).mp hqv
      exact ⟨c, hc⟩
    let e0 : Fin (2 * m) → K := Pi.single ⟨0, by omega⟩ 1
    let e1 : Fin (2 * m) → K := Pi.single ⟨1, by omega⟩ 1
    let f0 : Fin (2 * m) → K := Pi.single ⟨m, by omega⟩ 1
    have he0_ne : e0 ≠ 0 := fun h => by
      have h0 := congrFun h ⟨0, by omega⟩
      simp only [e0, Pi.single_eq_same, Pi.zero_apply] at h0
      exact one_ne_zero h0
    have he1_ne : e1 ≠ 0 := fun h => by
      have h0 := congrFun h ⟨1, by omega⟩
      simp only [e1, Pi.single_eq_same, Pi.zero_apply] at h0
      exact one_ne_zero h0
    have hf0_ne : f0 ≠ 0 := fun h => by
      have h0 := congrFun h ⟨m, by omega⟩
      simp only [f0, Pi.single_eq_same, Pi.zero_apply] at h0
      exact one_ne_zero h0
    let x₀ : ProjLine (2 * m) K := mkProjLine e0 he0_ne
    have htrans : ∀ x : ProjLine (2 * m) K, ∃ q : ProjSp m K, q • x₀ = x := by
      intro x
      induction x using Quotient.ind with
      | _ v =>
        obtain ⟨g, hg⟩ := (sympMatGroup_eq_closure_transvec m K).right e0 v.val he0_ne v.property
        refine ⟨QuotientGroup.mk g, ?_⟩
        change mkProjLine (g.val.val *ᵥ e0) _ = mkProjLine v.val v.property
        exact (mkProjLine_eq_iff _ _).mpr ⟨1, one_ne_zero, by rw [hg, one_smul]⟩
    have hef0 : sympFormPair e0 f0 = 1 := by
      simp only [sympFormPair, dotProduct, e0, f0, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, darbouxSympForm_mulVec_apply,
        (by omega : 0 < m), ↓reduceDIte, zero_add]
    have hBe0 : ∀ v : Fin (2 * m) → K, sympFormPair e0 v = v ⟨m, by omega⟩ := by
      intro v
      simp only [sympFormPair, dotProduct, e0, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, darbouxSympForm_mulVec_apply,
        (by omega : 0 < m), ↓reduceDIte, zero_add]
    have hO2_trans : ∀ v : Fin (2 * m) → K, (hv : v ≠ 0) → sympFormPair e0 v ≠ 0 →
        ∃ s ∈ MulAction.stabilizer (ProjSp m K) x₀, s • mkProjLine f0 hf0_ne = mkProjLine v hv := by
      intro v hv hpair
      have h1 : sympFormPair e0 ((sympFormPair e0 v)⁻¹ • v) = 1 := by
        rw [sympFormPair_smul_right, inv_mul_cancel₀ hpair]
      obtain ⟨g, _, hge, hgv⟩ := transvec_closure_trans_hyperbolic hef0 h1
      refine ⟨QuotientGroup.mk g, ?_, ?_⟩
      · change mkProjLine (g.val.val *ᵥ e0) _ = x₀
        exact (mkProjLine_eq_iff _ _).mpr ⟨1, one_ne_zero, by rw [hge, one_smul]⟩
      · change mkProjLine (g.val.val *ᵥ f0) _ = mkProjLine v hv
        exact (mkProjLine_eq_iff _ _).mpr ⟨(sympFormPair e0 v)⁻¹, inv_ne_zero hpair, hgv⟩
    have hO1_trans : ∀ v : Fin (2 * m) → K, (hv : v ≠ 0) → mkProjLine v hv ≠ x₀ →
        sympFormPair e0 v = 0 →
        ∃ s ∈ MulAction.stabilizer (ProjSp m K) x₀, s • mkProjLine e1 he1_ne = mkProjLine v hv := by
      intro v hv hvx0 hpair0
      have hfind_f : ∀ w : Fin (2 * m) → K, (hw : w ≠ 0) → mkProjLine w hw ≠ x₀ →
          sympFormPair e0 w = 0 →
          ∃ f : Fin (2 * m) → K, sympFormPair e0 f = 1 ∧ sympFormPair w f = 0 := by
        intro w hw hwx0 hwp
        have hex_k : ∃ k : Fin (2 * m), k.val ≠ 0 ∧ w k ≠ 0 := by
          by_contra hall
          push Not at hall
          have hw_eq : w = w ⟨0, by omega⟩ • e0 := by
            ext k
            by_cases hk : k.val = 0
            · have hk' : k = ⟨0, by omega⟩ := Fin.ext hk
              rw [hk']; simp only [e0, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
            · have hne : k ≠ ⟨0, by omega⟩ := fun h => hk (by rw [h])
              simp only [e0, Pi.smul_apply, Pi.single_eq_of_ne hne, smul_eq_mul, mul_zero,
                hall k hk]
          have hc0 : w ⟨0, by omega⟩ ≠ 0 := fun h0 => hw (by rw [hw_eq, h0, zero_smul])
          exact hwx0 ((mkProjLine_eq_iff hw he0_ne).mpr ⟨w ⟨0, by omega⟩, hc0, hw_eq⟩)
        obtain ⟨k, hk0, hwk⟩ := hex_k
        have hkm : k.val ≠ m := fun h => by
          rw [hBe0] at hwp
          have hk' : k = ⟨m, by omega⟩ := Fin.ext h
          exact hwk (hk' ▸ hwp)
        let x : Fin (2 * m) → K := Pi.single (darbouxSwapPerm m k) 1
        have hBex : sympFormPair e0 x = 0 := by
          rw [hBe0]
          have hne : (⟨m, by omega⟩ : Fin (2 * m)) ≠ darbouxSwapPerm m k := by
            intro h
            have h1 := congrArg (fun z => darbouxSwapPerm m z) h
            have h2 : darbouxSwapPerm m (darbouxSwapPerm m k) = k :=
              (darbouxSwapPerm m).left_inv k
            rw [h2] at h1
            have h3 : (darbouxSwapPerm m ⟨m, by omega⟩).val = 0 := by
              simp only [darbouxSwapPerm, Equiv.coe_fn_mk, lt_irrefl, ↓reduceDIte, Nat.sub_self]
            exact hk0 ((congrArg Fin.val h1).symm.trans h3)
          simp only [x, Pi.single_eq_of_ne hne]
        have hBwx : sympFormPair w x ≠ 0 := by
          have hval : sympFormPair w x =
              if k.val < m then w k else -w k := by
            simp only [sympFormPair, dotProduct, x, Matrix.mulVec_single_one, Matrix.col_apply]
            rw [Finset.sum_eq_single k]
            · by_cases hk : k.val < m
              · have hs : darbouxSwapPerm m k = ⟨k.val + m, by omega⟩ := by
                  simp only [darbouxSwapPerm, Equiv.coe_fn_mk, hk, ↓reduceDIte]
                rw [hs]; simp only [darbouxSympForm, Matrix.of_apply, hk, ↓reduceIte, mul_one]
              · have hs : darbouxSwapPerm m k = ⟨k.val - m, by omega⟩ := by
                  simp only [darbouxSwapPerm, Equiv.coe_fn_mk, hk, ↓reduceDIte]
                rw [hs]; simp only [darbouxSympForm, Matrix.of_apply, hk, ↓reduceIte]
                have h1 : k.val + m ≠ k.val - m := by omega
                have h2 : k.val - m + m = k.val := by omega
                simp only [h1, h2, ↓reduceIte, mul_neg, mul_one]
            · intro l _ hlk
              have hJ0 : darbouxSympForm m K l (darbouxSwapPerm m k) = 0 := by
                simp only [darbouxSympForm, Matrix.of_apply]
                by_cases hk : k.val < m
                · have hs : (darbouxSwapPerm m k).val = k.val + m := by
                    simp only [darbouxSwapPerm, Equiv.coe_fn_mk, hk, ↓reduceDIte]
                  rw [hs]
                  have h1 : l.val + m ≠ k.val + m := fun h => hlk (Fin.ext (by omega))
                  have h2 : k.val + m + m ≠ l.val := by omega
                  simp only [h1, h2, ↓reduceIte]
                · have hs : (darbouxSwapPerm m k).val = k.val - m := by
                    simp only [darbouxSwapPerm, Equiv.coe_fn_mk, hk, ↓reduceDIte]
                  rw [hs]
                  have h1 : l.val + m ≠ k.val - m := by omega
                  have h2 : k.val - m + m ≠ l.val := fun h => hlk (Fin.ext (by omega))
                  simp only [h1, h2, ↓reduceIte]
              rw [hJ0, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hval]
          split_ifs
          · exact hwk
          · exact neg_ne_zero.mpr hwk
        refine ⟨f0 - (sympFormPair w f0 * (sympFormPair w x)⁻¹) • x, ?_, ?_⟩
        · rw [sympFormPair_sub_right, sympFormPair_smul_right, hef0, hBex, mul_zero, sub_zero]
        · rw [sympFormPair_sub_right, sympFormPair_smul_right, mul_assoc, inv_mul_cancel₀ hBwx,
            mul_one, sub_self]
      obtain ⟨f₁, hf₁e, hf₁v⟩ := hfind_f v hv hvx0 hpair0
      obtain ⟨t, _, hte, htf⟩ := transvec_closure_trans_hyperbolic hf₁e hef0
      set v' := t.val.val *ᵥ v
      have hv'0 : v' ⟨0, by omega⟩ = 0 := by
        have h : sympFormPair v' f0 = v' ⟨0, by omega⟩ := by
          simp only [sympFormPair, dotProduct, f0, Matrix.mulVec_single_one, Matrix.col_apply]
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp only [darbouxSympForm, Matrix.of_apply, zero_add, ↓reduceIte, mul_one]
          · intro k _ hk
            simp only [darbouxSympForm, Matrix.of_apply]
            have h1 : k.val + m ≠ m := fun h => hk (Fin.ext (by dsimp only; omega))
            have h2 : m + m ≠ k.val := by omega
            simp only [h1, h2, ↓reduceIte, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [← h, ← htf, sympFormPair_mulVec t.property, hf₁v]
      have hv'm : v' ⟨m, by omega⟩ = 0 := by
        rw [← hBe0 v', ← hte, sympFormPair_mulVec t.property, hpair0]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      let w_sub : Fin (2 * m') → K := fun k => v' (sympEmbIdx m' k)
      let e1_sub : Fin (2 * m') → K := fun k => e1 (sympEmbIdx m' k)
      have hw_ne : w_sub ≠ 0 := by
        intro h0
        apply hv
        have hv'zero : v' = 0 := by
          ext i
          by_cases hi0 : i.val = 0
          · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0
            rw [hi']; exact hv'0
          · by_cases him : i.val = m' + 1
            · have hi' : i = ⟨m' + 1, by omega⟩ := Fin.ext him
              rw [hi']; exact hv'm
            · let k : Fin (2 * m') :=
                if h : i.val < m' + 1 then ⟨i.val - 1, by omega⟩ else ⟨i.val - 2, by omega⟩
              have hk : sympEmbIdx m' k = i := sympEmbIdx_unemb_right (not_or.mpr ⟨hi0, him⟩)
              rw [← hk]; exact congrFun h0 k
        have h1 := congrArg (t.val.inv *ᵥ ·) hv'zero
        rw [Matrix.mulVec_mulVec, t.val.inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        exact h1
      have he1s_ne : e1_sub ≠ 0 := by
        intro h0
        have h := congrFun h0 ⟨0, by omega⟩
        have hemb0 : sympEmbIdx m' ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
          simp only [sympEmbIdx, (by omega : 0 < m'), ↓reduceDIte]
        simp only [e1_sub, hemb0, e1, Pi.single_eq_same, Pi.zero_apply] at h
        exact one_ne_zero h
      obtain ⟨h', hh'⟩ := (sympMatGroup_eq_closure_transvec m' K).right e1_sub w_sub he1s_ne hw_ne
      have hlift_e1 : (sympLift m' K h').val.val *ᵥ e1 = v' := by
        ext i
        change (sympLiftMat h'.val.val *ᵥ e1) i = v' i
        simp only [Matrix.mulVec, dotProduct]
        rw [fin_sum_symp_split]
        · by_cases hi : i.val = 0 ∨ i.val = m' + 1
          · rcases hi with h0 | hm1
            · have hi' : i = ⟨0, by omega⟩ := Fin.ext h0
              rw [hi', hv'0]
              refine Finset.sum_eq_zero fun k _ => ?_
              have hne : (⟨0, by omega⟩ : Fin (2 * (m' + 1))) ≠ sympEmbIdx m' k := fun h =>
                sympEmbIdx_ne k (Or.inl (congrArg Fin.val h).symm)
              simp only [sympLiftMat, Matrix.of_apply, true_or, hne, ↓reduceDIte, ↓reduceIte,
                zero_mul]
            · have hi' : i = ⟨m' + 1, by omega⟩ := Fin.ext hm1
              rw [hi', hv'm]
              refine Finset.sum_eq_zero fun k _ => ?_
              have hne : (⟨m' + 1, by omega⟩ : Fin (2 * (m' + 1))) ≠ sympEmbIdx m' k := fun h =>
                sympEmbIdx_ne k (Or.inr (congrArg Fin.val h).symm)
              simp only [sympLiftMat, Matrix.of_apply, or_true, hne, ↓reduceDIte, ↓reduceIte,
                zero_mul]
          · let i' : Fin (2 * m') :=
              if h : i.val < m' + 1 then ⟨i.val - 1, by omega⟩ else ⟨i.val - 2, by omega⟩
            have hi' : sympEmbIdx m' i' = i := sympEmbIdx_unemb_right hi
            rw [← hi']
            have hterm : ∀ k : Fin (2 * m'),
                sympLiftMat h'.val.val (sympEmbIdx m' i') (sympEmbIdx m' k) * e1 (sympEmbIdx m' k) =
                h'.val.val i' k * e1_sub k := fun k => by rw [sympLiftMat_apply_emb]
            simp_rw [hterm]
            exact congrFun hh' i'
        · have hne : (⟨0, by omega⟩ : Fin (2 * (m' + 1))) ≠ ⟨1, by omega⟩ :=
          fin_ne_of_val_ne (by dsimp only; omega)
          simp only [e1, Pi.single_eq_of_ne hne, mul_zero]
        · have hne : (⟨m' + 1, by omega⟩ : Fin (2 * (m' + 1))) ≠ ⟨1, by omega⟩ :=
          fin_ne_of_val_ne (by dsimp only; omega)
          simp only [e1, Pi.single_eq_of_ne hne, mul_zero]
      let s : SympMatGroup (m' + 1) K := t⁻¹ * sympLift m' K h'
      have hfix_l := (mem_range_sympLift_iff (sympLift m' K h')).mp ⟨h', rfl⟩
      refine ⟨QuotientGroup.mk s, ?_, ?_⟩
      · change mkProjLine (s.val.val *ᵥ e0) _ = x₀
        refine (mkProjLine_eq_iff _ _).mpr ⟨1, one_ne_zero, ?_⟩
        rw [one_smul]
        change (t⁻¹.val.val * (sympLift m' K h').val.val) *ᵥ e0 = e0
        have hfe : (sympLift m' K h').val.val *ᵥ e0 = e0 := hfix_l.left
        rw [← Matrix.mulVec_mulVec, hfe]
        conv_lhs => rw [← hte]
        rw [Matrix.mulVec_mulVec]
        change (t⁻¹.val * t.val).val *ᵥ e0 = e0
        rw [Subgroup.coe_inv, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
      · change mkProjLine (s.val.val *ᵥ e1) _ = mkProjLine v hv
        refine (mkProjLine_eq_iff _ _).mpr ⟨1, one_ne_zero, ?_⟩
        rw [one_smul]
        change (t⁻¹.val.val * (sympLift m' K h').val.val) *ᵥ e1 = v
        rw [← Matrix.mulVec_mulVec, hlift_e1, Matrix.mulVec_mulVec]
        change (t⁻¹.val * t.val).val *ᵥ v = v
        rw [Subgroup.coe_inv, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    have hmax : MulAction.stabilizer (ProjSp m K) x₀ ≠ ⊤ ∧
        ∀ H : Subgroup (ProjSp m K), MulAction.stabilizer (ProjSp m K) x₀ < H → H = ⊤ := by
      have hxf0 : mkProjLine f0 hf0_ne ≠ x₀ := by
        intro h
        obtain ⟨c, _, hc⟩ := (mkProjLine_eq_iff hf0_ne he0_ne).mp h
        have hm0 := congrFun hc ⟨m, by omega⟩
        have hne : (⟨m, by omega⟩ : Fin (2 * m)) ≠ ⟨0, by omega⟩ :=
          fin_ne_of_val_ne (by dsimp only; omega)
        simp only [f0, e0, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne,
          smul_eq_mul, mul_zero] at hm0
        exact one_ne_zero hm0
      have hxe1 : mkProjLine e1 he1_ne ≠ x₀ := by
        intro h
        obtain ⟨c, _, hc⟩ := (mkProjLine_eq_iff he1_ne he0_ne).mp h
        have h10 := congrFun hc ⟨1, by omega⟩
        have hne : (⟨1, by omega⟩ : Fin (2 * m)) ≠ ⟨0, by omega⟩ :=
          fin_ne_of_val_ne (by dsimp only; omega)
        simp only [e1, e0, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne,
          smul_eq_mul, mul_zero] at h10
        exact one_ne_zero h10
      constructor
      · intro htop
        obtain ⟨q, hq⟩ := htrans (mkProjLine f0 hf0_ne)
        have hfix : q • x₀ = x₀ := MulAction.mem_stabilizer_iff.mp (htop.symm ▸ trivial)
        exact hxf0 (hq.symm.trans hfix)
      · intro H hlt
        obtain ⟨h, hhH, hhS⟩ : ∃ h ∈ H, h ∉ MulAction.stabilizer (ProjSp m K) x₀ := by
          by_contra hall; push Not at hall; exact hlt.ne (le_antisymm hlt.le hall)
        have hit_O1_to_O2 : (∃ h₁ ∈ H, h₁ • x₀ = mkProjLine e1 he1_ne) →
            ∃ h₂ ∈ H, h₂ • x₀ = mkProjLine f0 hf0_ne := by
          rintro ⟨h₁, hh₁H, hh₁e1⟩
          let τf : ProjSp m K := QuotientGroup.mk (sympTransvec f0 1)
          have hτf_fix : τf • mkProjLine e1 he1_ne = mkProjLine e1 he1_ne := by
            change mkProjLine (sympTransvecMat f0 1 *ᵥ e1) _ = mkProjLine e1 he1_ne
            refine (mkProjLine_eq_iff _ _).mpr ⟨1, one_ne_zero, ?_⟩
            rw [sympTransvecMat_mulVec, one_smul]
            have hB : sympFormPair e1 f0 = 0 := by
              simp only [sympFormPair, dotProduct, e1, f0, Pi.single_apply, ite_mul, one_mul,
                zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
                darbouxSympForm_mulVec_apply, (by omega : 1 < m), ↓reduceDIte]
              have hne : (⟨1 + m, by omega⟩ : Fin (2 * m)) ≠ ⟨m, by omega⟩ :=
                fin_ne_of_val_ne (by dsimp only; omega)
              simp only [hne, ↓reduceIte]
            rw [hB, mul_zero, zero_smul, add_zero]
          have hτf_H : τf ∈ H := by
            have hconjS : h₁⁻¹ * τf * h₁ ∈ MulAction.stabilizer (ProjSp m K) x₀ := by
              rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hh₁e1, hτf_fix, ← hh₁e1,
                inv_smul_smul]
            have heq : τf = h₁ * (h₁⁻¹ * τf * h₁) * h₁⁻¹ := by
              simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
            rw [heq]
            exact H.mul_mem (H.mul_mem hh₁H (hlt.le hconjS)) (H.inv_mem hh₁H)
          have hact : sympTransvecMat f0 1 *ᵥ e0 = e0 + f0 := by
            rw [sympTransvecMat_mulVec, hef0, mul_one, one_smul]
          have he0f0_ne : e0 + f0 ≠ 0 := fun h0 => by
            have h := congrFun h0 ⟨0, by omega⟩
            have hne : (⟨0, by omega⟩ : Fin (2 * m)) ≠ ⟨m, by omega⟩ := fun heq => by
              have hv := congrArg Fin.val heq; dsimp only at hv; omega
            simp only [Pi.add_apply, e0, f0, Pi.single_eq_same, Pi.single_eq_of_ne hne,
              add_zero, Pi.zero_apply] at h
            exact one_ne_zero h
          have hB_hit : sympFormPair e0 (e0 + f0) ≠ 0 := by
            rw [sympFormPair_add_right, sympFormPair_self, zero_add, hef0]; exact one_ne_zero
          obtain ⟨s, hsS, hs_map⟩ := hO2_trans (e0 + f0) he0f0_ne hB_hit
          refine ⟨s⁻¹ * τf, H.mul_mem (H.inv_mem (hlt.le hsS)) hτf_H, ?_⟩
          rw [mul_smul]
          have hτx0 : τf • x₀ = mkProjLine (e0 + f0) he0f0_ne := by
            change mkProjLine (sympTransvecMat f0 1 *ᵥ e0) _ = mkProjLine (e0 + f0) he0f0_ne
            exact (mkProjLine_eq_iff _ _).mpr ⟨1, one_ne_zero, by rw [hact, one_smul]⟩
          rw [hτx0, ← hs_map, inv_smul_smul]
        have hit_O2_to_O1 : (∃ h₂ ∈ H, h₂ • x₀ = mkProjLine f0 hf0_ne) →
            ∃ h₁ ∈ H, h₁ • x₀ = mkProjLine e1 he1_ne := by
          rintro ⟨h₂, hh₂H, hh₂f0⟩
          let i0 : Fin m := ⟨0, by omega⟩
          let i1 : Fin m := ⟨1, by omega⟩
          have h10 : i1 ≠ i0 := fin_ne_of_val_ne (by dsimp only [i0, i1]; omega)
          let A : Matrix.GeneralLinearGroup (Fin m) K :=
            { val := Matrix.transvection i1 i0 1
              inv := Matrix.transvection i1 i0 (-1)
              val_inv := by rw [Matrix.transvection_mul_transvection_same i1 i0 h10,
                add_neg_cancel, Matrix.transvection_zero]
              inv_val := by rw [Matrix.transvection_mul_transvection_same i1 i0 h10,
                neg_add_cancel, Matrix.transvection_zero] }
          let bD : ProjSp m K := QuotientGroup.mk (sympBlockDiag A)
          have hbD_f0 : (sympBlockDiag A).val.val *ᵥ f0 = f0 := by
            ext k
            simp only [f0, Matrix.mulVec_single_one, Matrix.col_apply, sympBlockDiag,
              Matrix.of_apply, Pi.single_apply]
            have hm_ge : ¬ m < m := lt_irrefl m
            by_cases hk : k.val < m
            · have hne : k ≠ ⟨m, by omega⟩ := fin_ne_of_val_ne (by dsimp only; omega)
              simp only [hk, hm_ge, hne, ↓reduceDIte, ↓reduceIte]
            · simp only [hk, hm_ge, ↓reduceDIte, Matrix.transpose_apply, A, Matrix.transvection,
                Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
              have hm0 : (⟨m - m, by omega⟩ : Fin m) = i0 := Fin.ext (Nat.sub_self m)
              rw [hm0]
              have hne1 : i1 ≠ i0 := h10
              have hiff : i0 = ⟨k.val - m, by omega⟩ ↔ k = ⟨m, by omega⟩ :=
                ⟨fun h => Fin.ext (by
                    have hv := congrArg Fin.val h; dsimp only [i0] at hv ⊢; omega),
                 fun h => Fin.ext (by
                    have hv := congrArg Fin.val h; dsimp only [i0] at hv ⊢; omega)⟩
              simp only [hne1, false_and, ↓reduceIte, add_zero, hiff]
          have hbD_H : bD ∈ H := by
            have hfix : bD • mkProjLine f0 hf0_ne = mkProjLine f0 hf0_ne := by
              change mkProjLine ((sympBlockDiag A).val.val *ᵥ f0) _ = mkProjLine f0 hf0_ne
              exact (mkProjLine_eq_iff _ _).mpr ⟨1, one_ne_zero, by rw [hbD_f0, one_smul]⟩
            have hconjS : h₂⁻¹ * bD * h₂ ∈ MulAction.stabilizer (ProjSp m K) x₀ := by
              rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hh₂f0, hfix, ← hh₂f0,
                inv_smul_smul]
            have heq : bD = h₂ * (h₂⁻¹ * bD * h₂) * h₂⁻¹ := by
              simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
            rw [heq]
            exact H.mul_mem (H.mul_mem hh₂H (hlt.le hconjS)) (H.inv_mem hh₂H)
          have hbD_e0 : (sympBlockDiag A).val.val *ᵥ e0 = e0 + e1 := by
            ext k
            simp only [e0, e1, Matrix.mulVec_single_one, Matrix.col_apply, sympBlockDiag,
              Matrix.of_apply, Pi.add_apply, Pi.single_apply]
            have h0m : 0 < m := by omega
            by_cases hk : k.val < m
            · simp only [hk, h0m, ↓reduceDIte, A, Matrix.transvection, Matrix.add_apply,
                Matrix.one_apply, Matrix.single_apply]
              have hiff0 : (⟨k.val, hk⟩ : Fin m) = i0 ↔ k = ⟨0, by omega⟩ :=
                ⟨fun h => Fin.ext (by
                    have hv := congrArg Fin.val h; dsimp only [i0] at hv; exact hv),
                 fun h => Fin.ext (by have hv := congrArg Fin.val h; dsimp only [i0]; exact hv)⟩
              have hiff1 : i1 = (⟨k.val, hk⟩ : Fin m) ↔ k = ⟨1, by omega⟩ :=
                ⟨fun h => Fin.ext (by
                    have hv := congrArg Fin.val h; dsimp only [i1] at hv; exact hv.symm),
                 fun h => Fin.ext (by
                    have hv := congrArg Fin.val h; dsimp only [i1]; exact hv.symm)⟩
              have h00 : (⟨0, h0m⟩ : Fin m) = i0 := rfl
              simp only [h00, and_true, hiff0, hiff1]
            · have hne0 : k ≠ ⟨0, by omega⟩ := fun h => hk (by rw [h]; exact h0m)
              have hne1 : k ≠ ⟨1, by omega⟩ := fun h => hk (by
                have hv := congrArg Fin.val h; dsimp only at hv; omega)
              simp only [hk, h0m, hne0, hne1, ↓reduceDIte, ↓reduceIte, add_zero]
          have he01_ne : e0 + e1 ≠ 0 := fun h0 => by
            have h := congrFun h0 ⟨0, by omega⟩
            have hne : (⟨0, by omega⟩ : Fin (2 * m)) ≠ ⟨1, by omega⟩ := fun heq => by
              have hv := congrArg Fin.val heq; dsimp only at hv; omega
            simp only [Pi.add_apply, e0, e1, Pi.single_eq_same, Pi.single_eq_of_ne hne,
              add_zero, Pi.zero_apply] at h
            exact one_ne_zero h
          have he01_x0 : mkProjLine (e0 + e1) he01_ne ≠ x₀ := by
            intro h
            obtain ⟨c, _, hc⟩ := (mkProjLine_eq_iff he01_ne he0_ne).mp h
            have h1 := congrFun hc ⟨1, by omega⟩
            have hne : (⟨1, by omega⟩ : Fin (2 * m)) ≠ ⟨0, by omega⟩ := fun heq => by
              have hv := congrArg Fin.val heq; dsimp only at hv; omega
            simp only [Pi.add_apply, Pi.smul_apply, e0, e1, Pi.single_eq_same,
              Pi.single_eq_of_ne hne, zero_add, smul_eq_mul, mul_zero] at h1
            exact one_ne_zero h1
          have hBe01 : sympFormPair e0 (e0 + e1) = 0 := by
            rw [hBe0]
            have hne0 : (⟨m, by omega⟩ : Fin (2 * m)) ≠ ⟨0, by omega⟩ :=
              fin_ne_of_val_ne (by dsimp only; omega)
            have hne1 : (⟨m, by omega⟩ : Fin (2 * m)) ≠ ⟨1, by omega⟩ :=
              fin_ne_of_val_ne (by dsimp only; omega)
            simp only [Pi.add_apply, e0, e1, Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1,
              add_zero]
          obtain ⟨s, hsS, hs_map⟩ := hO1_trans (e0 + e1) he01_ne he01_x0 hBe01
          refine ⟨s⁻¹ * bD, H.mul_mem (H.inv_mem (hlt.le hsS)) hbD_H, ?_⟩
          rw [mul_smul]
          have hbDx0 : bD • x₀ = mkProjLine (e0 + e1) he01_ne := by
            change mkProjLine ((sympBlockDiag A).val.val *ᵥ e0) _ = mkProjLine (e0 + e1) he01_ne
            exact (mkProjLine_eq_iff _ _).mpr ⟨1, one_ne_zero, by rw [hbD_e0, one_smul]⟩
          rw [hbDx0, ← hs_map, inv_smul_smul]
        have hboth : (∃ h₁ ∈ H, h₁ • x₀ = mkProjLine e1 he1_ne) ∧
            (∃ h₂ ∈ H, h₂ • x₀ = mkProjLine f0 hf0_ne) := by
          obtain ⟨v, hv⟩ : ∃ v : {w : Fin (2 * m) → K // w ≠ 0},
              mkProjLine v.val v.property = h • x₀ := Quotient.exists_rep (h • x₀)
          by_cases hBv : sympFormPair e0 v.val = 0
          · have hvx0 : mkProjLine v.val v.property ≠ x₀ := hv.symm ▸ hhS
            obtain ⟨s, hsS, hs_map⟩ := hO1_trans v.val v.property hvx0 hBv
            have h1 : ∃ h₁ ∈ H, h₁ • x₀ = mkProjLine e1 he1_ne :=
              ⟨s⁻¹ * h, H.mul_mem (H.inv_mem (hlt.le hsS)) hhH, by
                rw [mul_smul, ← hv, ← hs_map, inv_smul_smul]⟩
            exact ⟨h1, hit_O1_to_O2 h1⟩
          · obtain ⟨s, hsS, hs_map⟩ := hO2_trans v.val v.property hBv
            have h2 : ∃ h₂ ∈ H, h₂ • x₀ = mkProjLine f0 hf0_ne :=
              ⟨s⁻¹ * h, H.mul_mem (H.inv_mem (hlt.le hsS)) hhH, by
                rw [mul_smul, ← hv, ← hs_map, inv_smul_smul]⟩
            exact ⟨hit_O2_to_O1 h2, h2⟩
        rw [eq_top_iff]
        intro q _
        by_cases hqx : q • x₀ = x₀
        · exact hlt.le hqx
        · obtain ⟨v, hv⟩ : ∃ v : {w : Fin (2 * m) → K // w ≠ 0},
              mkProjLine v.val v.property = q • x₀ := Quotient.exists_rep (q • x₀)
          have hexH : ∃ h' ∈ H, h' • x₀ = q • x₀ := by
            by_cases hBv : sympFormPair e0 v.val = 0
            · obtain ⟨h₁, hh₁H, hh₁⟩ := hboth.left
              obtain ⟨s, hsS, hs_map⟩ := hO1_trans v.val v.property (hv.symm ▸ hqx) hBv
              exact ⟨s * h₁, H.mul_mem (hlt.le hsS) hh₁H, by rw [mul_smul, hh₁, hs_map, hv]⟩
            · obtain ⟨h₂, hh₂H, hh₂⟩ := hboth.right
              obtain ⟨s, hsS, hs_map⟩ := hO2_trans v.val v.property hBv
              exact ⟨s * h₂, H.mul_mem (hlt.le hsS) hh₂H, by rw [mul_smul, hh₂, hs_map, hv]⟩
          obtain ⟨h', hh'H, hh'q⟩ := hexH
          have hrest : h'⁻¹ * q ∈ MulAction.stabilizer (ProjSp m K) x₀ := by
            rw [MulAction.mem_stabilizer_iff, mul_smul, ← hh'q, inv_smul_smul]
          have hqeq : q = h' * (h'⁻¹ * q) := by simp only [mul_inv_cancel_left]
          rw [hqeq]
          exact H.mul_mem hh'H (hlt.le hrest)
    have hperf_PSp :
        (⁅(⊤ : Subgroup (ProjSp m K)), (⊤ : Subgroup (ProjSp m K))⁆ :
          Subgroup (ProjSp m K)) = ⊤ := by
      have hmap : ((⁅(⊤ : Subgroup (SympMatGroup m K)), (⊤ : Subgroup (SympMatGroup m K))⁆ :
          Subgroup (SympMatGroup m K))).map
          (QuotientGroup.mk' (Subgroup.center (SympMatGroup m K))) =
          (⁅(⊤ : Subgroup (ProjSp m K)), (⊤ : Subgroup (ProjSp m K))⁆ : Subgroup (ProjSp m K)) := by
        rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ QuotientGroup.mk_surjective]
      rw [hperf_Sp, Subgroup.map_top_of_surjective _ QuotientGroup.mk_surjective] at hmap
      exact hmap.symm
    let π := QuotientGroup.mk' (Subgroup.center (SympMatGroup m K))
    let A_Sp : Subgroup (SympMatGroup m K) :=
      { carrier := {t | ∃ c : K, t = sympTransvec e0 c}
        one_mem' := ⟨0, by
          apply Subtype.ext; apply Units.ext; exact (sympTransvecMat_zero e0).symm⟩
        mul_mem' := by
          rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
          obtain ⟨_, _, _, _, _, _, _, hadd, _⟩ := darbouxSympForm_and_sympTransvec_basic m K
          exact ⟨c + d, (hadd e0 c d).symm⟩
        inv_mem' := by
          rintro _ ⟨c, rfl⟩
          refine ⟨-c, ?_⟩
          rw [inv_eq_iff_mul_eq_one]
          obtain ⟨_, _, _, _, _, _, _, hadd, _⟩ := darbouxSympForm_and_sympTransvec_basic m K
          rw [← hadd e0 c (-c), add_neg_cancel]
          apply Subtype.ext; apply Units.ext; exact sympTransvecMat_zero e0 }
    let A : Subgroup (ProjSp m K) := A_Sp.map π
    have hAS : A ≤ MulAction.stabilizer (ProjSp m K) x₀ := by
      rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
      change mkProjLine (sympTransvecMat e0 c *ᵥ e0) _ = x₀
      exact (mkProjLine_eq_iff _ _).mpr ⟨1, one_ne_zero, by
        rw [sympTransvecMat_mulVec, sympFormPair_self, mul_zero, zero_smul, add_zero, one_smul]⟩
    have hAnorm : ∀ s ∈ MulAction.stabilizer (ProjSp m K) x₀, ∀ a ∈ A, s * a * s⁻¹ ∈ A := by
      rintro s hs _ ⟨_, ⟨c, rfl⟩, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective s
      obtain ⟨r, _, hgr⟩ := (mkProjLine_eq_iff _ _).mp hs
      obtain ⟨_, _, _, _, _, _, _, _, hconj⟩ := darbouxSympForm_and_sympTransvec_basic m K
      have hconj := hconj g e0 c
      have hscale_t : sympTransvec (r • e0) c = sympTransvec e0 (c * r * r) := by
        apply Subtype.ext; apply Units.ext; ext i j
        change sympTransvecMat (r • e0) c i j = sympTransvecMat e0 (c * r * r) i j
        simp only [sympTransvecMat, Matrix.add_apply, Matrix.of_apply, Pi.smul_apply,
          Matrix.mulVec_smul, smul_eq_mul]
        ring
      refine ⟨sympTransvec e0 (c * r * r), ⟨c * r * r, rfl⟩, ?_⟩
      change π (sympTransvec e0 (c * r * r)) = π g * π (sympTransvec e0 c) * (π g)⁻¹
      have hgr' : g.val.val *ᵥ e0 = r • e0 := hgr
      rw [← hscale_t, ← hgr', ← map_inv π, ← map_mul π, ← map_mul π, hconj]
    have hAab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
      rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩ _ ⟨_, ⟨d, rfl⟩, rfl⟩
      rw [← map_mul, ← map_mul]
      congr 1
      obtain ⟨_, _, _, _, _, _, _, hadd, _⟩ := darbouxSympForm_and_sympTransvec_basic m K
      rw [← hadd e0 c d, ← hadd e0 d c, add_comm]
    have hAgen : Subgroup.closure {y : ProjSp m K | ∃ g : ProjSp m K, ∃ a ∈ A, y = g * a * g⁻¹} =
        ⊤ := by
      rw [eq_top_iff]
      intro q _
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have hg_mem : g ∈ Subgroup.closure {t : SympMatGroup m K |
          ∃ (u : Fin (2 * m) → K) (c : K), t = sympTransvec u c} := by
        rw [(sympMatGroup_eq_closure_transvec m K).left]; trivial
      refine Subgroup.closure_induction
        (p := fun x _ => (QuotientGroup.mk x : ProjSp m K) ∈
          Subgroup.closure {y : ProjSp m K | ∃ p : ProjSp m K, ∃ a ∈ A, y = p * a * p⁻¹})
        ?_ ?_ ?_ ?_ hg_mem
      · rintro _ ⟨u, c, rfl⟩
        by_cases hu : u = 0
        · subst hu
          rw [sympTransvec_zero, QuotientGroup.mk_one]; exact Subgroup.one_mem _
        · obtain ⟨h, hh⟩ := (sympMatGroup_eq_closure_transvec m K).right e0 u he0_ne hu
          obtain ⟨_, _, _, _, _, _, _, _, hconj⟩ := darbouxSympForm_and_sympTransvec_basic m K
          have hconj := hconj h e0 c
          rw [hh] at hconj
          apply Subgroup.subset_closure
          refine ⟨π h, π (sympTransvec e0 c), ⟨sympTransvec e0 c, ⟨c, rfl⟩, rfl⟩, ?_⟩
          change π (sympTransvec u c) = π h * π (sympTransvec e0 c) * (π h)⁻¹
          rw [← map_inv π, ← map_mul π, ← map_mul π, hconj]
      · exact Subgroup.one_mem _
      · intro x y _ _ hx hy; rw [QuotientGroup.mk_mul]; exact Subgroup.mul_mem _ hx hy
      · intro x _ hx; rw [QuotientGroup.mk_inv]; exact Subgroup.inv_mem _ hx
    exact iwasawa_primitive_simplicity hfaith x₀ htrans hmax hperf_PSp A hAS hAnorm hAab hAgen
  refine ⟨⟨fun hS => by by_contra hneg; exact (hbad_imp hneg).left hS, hgood_imp⟩,
    ⟨fun hP => by by_contra hneg; exact (hbad_imp hneg).right hP,
      fun hcond => sympMatGroup_perfect_of_cond hm hcond⟩⟩

/-- Finite-field order relation between `PSp_{2m}(F)` and `Sp_{2m}(F)` (`1 ≤ m`). -/
theorem projSp_finite_card (m : ℕ) (F : Type u) [Field F] [Fintype F]
    [DecidableEq F] (hm : 1 ≤ m) :
    Nat.card (ProjSp m F) * Nat.gcd 2 (Fintype.card F - 1) = Fintype.card (SympMatGroup m F) := by
  have hcard_Z :
      Nat.card (Subgroup.center (SympMatGroup m F)) = Nat.gcd 2 (Fintype.card F - 1) := by
    let eZ : Subgroup.center (SympMatGroup m F) ≃ {c : Fˣ // c ^ 2 = 1} :=
      { toFun := fun g =>
          let c : F := g.val.val.val ⟨0, by omega⟩ ⟨0, by omega⟩
          have hc : c = 1 ∨ c = -1 := by
            rcases (mem_center_sympMatGroup_iff hm g.val).mp g.property with h | h
            · left; simp only [c, h, Matrix.one_apply_eq]
            · right; simp only [c, h, Matrix.neg_apply, Matrix.one_apply_eq]
          ⟨Units.mk0 c (by
            rcases hc with h | h
            · rw [h]; exact one_ne_zero
            · rw [h]; exact neg_ne_zero.mpr one_ne_zero),
            Units.ext (by
              simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
              rcases hc with h | h <;> rw [h] <;> ring)⟩
        invFun := fun c =>
          ⟨⟨{ val := c.val.val • 1
              inv := c.val.val • 1
              val_inv := by
                rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← sq]
                have hsq : c.val.val ^ 2 = 1 := congrArg Units.val c.property
                rw [hsq, one_smul]
              inv_val := by
                rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← sq]
                have hsq : c.val.val ^ 2 = 1 := congrArg Units.val c.property
                rw [hsq, one_smul] },
            by
              change (c.val.val • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) F)).transpose *
                darbouxSympForm m F * (c.val.val • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) F)) =
                darbouxSympForm m F
              rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
                Matrix.one_mul, Matrix.mul_one, smul_smul, ← sq]
              have hsq : c.val.val ^ 2 = 1 := congrArg Units.val c.property
              rw [hsq, one_smul]⟩,
            (mem_center_sympMatGroup_iff hm _).mpr (by
              have hsq : c.val.val ^ 2 = 1 := congrArg Units.val c.property
              have hfac : (c.val.val - 1) * (c.val.val + 1) = 0 := by linear_combination hsq
              rcases mul_eq_zero.mp hfac with h1 | h2
              · left; change c.val.val • 1 = 1; rw [sub_eq_zero.mp h1, one_smul]
              · right; change c.val.val • 1 = -1
                rw [eq_neg_of_add_eq_zero_left h2, neg_one_smul])⟩
        left_inv := fun g => by
          apply Subtype.ext; apply Subtype.ext; apply Units.ext
          rcases (mem_center_sympMatGroup_iff hm g.val).mp g.property with h | h
          · change (g.val.val.val ⟨0, by omega⟩ ⟨0, by omega⟩) • 1 = g.val.val.val
            rw [h, Matrix.one_apply_eq, one_smul]
          · change (g.val.val.val ⟨0, by omega⟩ ⟨0, by omega⟩) • 1 = g.val.val.val
            rw [h, Matrix.neg_apply, Matrix.one_apply_eq, neg_one_smul]
        right_inv := fun c => by
          apply Subtype.ext; apply Units.ext
          change (c.val.val • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) F))
            ⟨0, by omega⟩ ⟨0, by omega⟩ = c.val.val
          simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] }
    rw [Nat.card_congr eZ, nat_card_units_pow_eq_one 2]
  have hlag : Nat.card (ProjSp m F) * Nat.gcd 2 (Fintype.card F - 1) =
      Fintype.card (SympMatGroup m F) := by
    rw [← hcard_Z, ← Nat.card_eq_fintype_card]
    have hidx := Subgroup.index_mul_card (Subgroup.center (SympMatGroup m F))
    rw [Subgroup.index_eq_card] at hidx
    exact hidx
  exact hlag

/-- `PSp_6(𝔽_2) ≃* Sp_6(𝔽_2)` is simple of order `1,451,520`. -/
theorem projSp_three_zmod2_simple_and_card :
    IsSimpleGroup (ProjSp 3 (ZMod 2)) ∧ Nat.card (ProjSp 3 (ZMod 2)) = 1451520 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨(projSp_isSimpleGroup_all_fields_iff 3 (ZMod 2) (by decide)).left.mpr
    (fun h => absurd h (by decide)), ?_⟩
  have hmul := projSp_finite_card 3 (ZMod 2) (by decide)
  rw [sympMatGroup_card 3 (ZMod 2), ZMod.card] at hmul
  have hg : Nat.gcd 2 (2 - 1) = 1 := by decide
  have hval : 2 ^ (3 ^ 2) * ∏ j : Fin 3, (2 ^ (2 * (j.val + 1)) - 1) = 1451520 := by decide
  rw [hg, mul_one, hval] at hmul
  exact hmul

/-! ### 3. F. Bruhat & J. Tits's abstract BN-pair and `GL_n(K)` Bruhat & Schubert cells -/

/-- Weyl group `W := N ⧸ (B ⊓ N)` (realized as `N ⧸ B.subgroupOf N`) of a BN-pair. -/
@[nolint unusedArguments]
abbrev TitsWeylGroup {G : Type u} [Group G] (B N : Subgroup G)
    [(B.subgroupOf N).Normal] : Type u :=
  N ⧸ B.subgroupOf N

/-- Bruhat double coset `B w B ⊆ G` attached to `w : TitsWeylGroup B N`. -/
@[expose] def bruhatDoubleCoset {G : Type u} [Group G] (B N : Subgroup G)
    [(B.subgroupOf N).Normal] (w : TitsWeylGroup B N) : Set G :=
  {g : G | ∃ (b₁ b₂ : B) (nw : N),
    (QuotientGroup.mk nw : TitsWeylGroup B N) = w ∧ g = b₁.val * nw.val * b₂.val}

/-- J. Tits's `(B, N)`-pair axioms (1962). -/
structure IsTitsBNPair {G : Type u} [Group G] (B N : Subgroup G)
    [(B.subgroupOf N).Normal] (S : Set (TitsWeylGroup B N)) : Prop where
  /-- `B` and `N` generate `G`. -/
  sup_eq_top : B ⊔ N = ⊤
  /-- `S` generates the Weyl group `W = N ⧸ (B ⊓ N)`. -/
  closure_eq_top : Subgroup.closure S = ⊤
  /-- Simple reflections satisfy `s ^ 2 = 1`. -/
  sq_eq_one : ∀ s ∈ S, s ^ 2 = 1
  /-- Left Tits double-coset multiplication axiom `s B w ⊆ B w B ∪ B (s * w) B`. -/
  tits_mul : ∀ s ∈ S, ∀ (w : TitsWeylGroup B N) (ns nw : N) (b : B),
    (QuotientGroup.mk ns : TitsWeylGroup B N) = s →
    (QuotientGroup.mk nw : TitsWeylGroup B N) = w →
    ns.val * b.val * nw.val ∈ bruhatDoubleCoset B N w ∪ bruhatDoubleCoset B N (s * w)
  /-- Non-normalization axiom `¬ (s B s⁻¹ ≤ B)`. -/
  not_conj_le : ∀ s ∈ S, ∀ ns : N,
    (QuotientGroup.mk ns : TitsWeylGroup B N) = s →
    ¬ ∀ b : B, ns.val * b.val * ns.val⁻¹ ∈ B

private lemma bruhat_mul_B_left {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] {w : TitsWeylGroup B N} {g : G} (b : B)
    (hg : g ∈ bruhatDoubleCoset B N w) : b.val * g ∈ bruhatDoubleCoset B N w := by
  rcases hg with ⟨b₁, b₂, nw, hnw, rfl⟩
  exact ⟨b * b₁, b₂, nw, hnw, by simp only [Subgroup.coe_mul, mul_assoc]⟩

private lemma bruhat_mul_B_right {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] {w : TitsWeylGroup B N} {g : G} (b : B)
    (hg : g ∈ bruhatDoubleCoset B N w) : g * b.val ∈ bruhatDoubleCoset B N w := by
  rcases hg with ⟨b₁, b₂, nw, hnw, rfl⟩
  exact ⟨b₁, b₂ * b, nw, hnw, by simp only [Subgroup.coe_mul, mul_assoc]⟩

private lemma bruhat_one_iff {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] (g : G) : g ∈ bruhatDoubleCoset B N 1 ↔ g ∈ B := by
  constructor
  · rintro ⟨b₁, b₂, nw, hnw, rfl⟩
    have hmem : nw ∈ B.subgroupOf N := (QuotientGroup.eq_one_iff nw).mp hnw
    exact B.mul_mem (B.mul_mem b₁.property hmem) b₂.property
  · intro hg
    exact ⟨⟨g, hg⟩, 1, 1, QuotientGroup.mk_one _, by simp only [OneMemClass.coe_one, mul_one]⟩

private lemma bruhat_inv {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] {w : TitsWeylGroup B N} {g : G}
    (hg : g ∈ bruhatDoubleCoset B N w) : g⁻¹ ∈ bruhatDoubleCoset B N w⁻¹ := by
  rcases hg with ⟨b₁, b₂, nw, hnw, rfl⟩
  refine ⟨b₂⁻¹, b₁⁻¹, nw⁻¹, by rw [QuotientGroup.mk_inv, hnw], ?_⟩
  simp only [mul_inv_rev, Subgroup.coe_inv, mul_assoc]

private lemma bruhat_mem_of_rep {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] (nw : N) :
    nw.val ∈ bruhatDoubleCoset B N (QuotientGroup.mk nw) :=
  ⟨1, 1, nw, rfl, by simp only [OneMemClass.coe_one, one_mul, mul_one]⟩

private lemma tits_s_inv {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] {S : Set (TitsWeylGroup B N)}
    (hBN : IsTitsBNPair B N S) {s : TitsWeylGroup B N} (hs : s ∈ S) : s⁻¹ = s := by
  rw [inv_eq_iff_mul_eq_one, ← sq]
  exact hBN.sq_eq_one s hs

private lemma tits_s_ne_one {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] {S : Set (TitsWeylGroup B N)}
    (hBN : IsTitsBNPair B N S) {s : TitsWeylGroup B N} (hs : s ∈ S) : s ≠ 1 := by
  intro h1
  apply hBN.not_conj_le s hs 1 (by rw [QuotientGroup.mk_one, h1])
  intro b
  simp only [OneMemClass.coe_one, one_mul, inv_one, mul_one, b.property]

private lemma tits_mul_doubleCoset {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] {S : Set (TitsWeylGroup B N)}
    (hBN : IsTitsBNPair B N S) {s : TitsWeylGroup B N} (hs : s ∈ S)
    {w : TitsWeylGroup B N} {g₁ g₂ : G}
    (hg₁ : g₁ ∈ bruhatDoubleCoset B N s) (hg₂ : g₂ ∈ bruhatDoubleCoset B N w) :
    g₁ * g₂ ∈ bruhatDoubleCoset B N w ∪ bruhatDoubleCoset B N (s * w) := by
  rcases hg₁ with ⟨b₁, b₂, ns, hns, rfl⟩
  rcases hg₂ with ⟨b₃, b₄, nw, hnw, rfl⟩
  have hmid := hBN.tits_mul s hs w ns nw (b₂ * b₃) hns hnw
  have heq : b₁.val * ns.val * b₂.val * (b₃.val * nw.val * b₄.val) =
      b₁.val * (ns.val * (b₂ * b₃).val * nw.val * b₄.val) := by
    simp only [Subgroup.coe_mul, mul_assoc]
  rw [heq]
  rcases hmid with hm | hm
  · exact Or.inl (bruhat_mul_B_left b₁ (bruhat_mul_B_right b₄ hm))
  · exact Or.inr (bruhat_mul_B_left b₁ (bruhat_mul_B_right b₄ hm))

private lemma tits_mul_doubleCoset_right {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] {S : Set (TitsWeylGroup B N)}
    (hBN : IsTitsBNPair B N S) {s : TitsWeylGroup B N} (hs : s ∈ S)
    {w : TitsWeylGroup B N} {g₁ g₂ : G}
    (hg₁ : g₁ ∈ bruhatDoubleCoset B N w) (hg₂ : g₂ ∈ bruhatDoubleCoset B N s) :
    g₁ * g₂ ∈ bruhatDoubleCoset B N w ∪ bruhatDoubleCoset B N (w * s) := by
  have hinv := tits_mul_doubleCoset hBN hs
    (by rw [← tits_s_inv hBN hs]; exact bruhat_inv hg₂) (bruhat_inv hg₁)
  rcases hinv with hm | hm
  · have h := bruhat_inv hm
    rw [mul_inv_rev, inv_inv, inv_inv, inv_inv] at h
    exact Or.inl h
  · have h := bruhat_inv hm
    simp only [mul_inv_rev, inv_inv, tits_s_inv hBN hs] at h
    exact Or.inr h

private lemma exists_list_of_mem_closure_invol {W : Type u} [Group W]
    {T : Set W} (hinv : ∀ t ∈ T, t⁻¹ = t) {w : W} (hw : w ∈ Subgroup.closure T) :
    ∃ l : List W, (∀ t ∈ l, t ∈ T) ∧ l.prod = w := by
  refine Subgroup.closure_induction
    (p := fun x _ => ∃ l : List W, (∀ t ∈ l, t ∈ T) ∧ l.prod = x) ?_ ?_ ?_ ?_ hw
  · intro t ht; exact ⟨[t], by simp only [List.mem_singleton, forall_eq, ht], List.prod_singleton⟩
  · exact ⟨[], by simp only [List.not_mem_nil, false_implies, implies_true], List.prod_nil⟩
  · rintro _ _ _ _ ⟨l₁, h1, rfl⟩ ⟨l₂, h2, rfl⟩
    exact ⟨l₁ ++ l₂, fun t ht => (List.mem_append.mp ht).elim (h1 t) (h2 t), List.prod_append⟩
  · rintro _ hx ⟨l, hl, rfl⟩
    clear hx
    refine ⟨l.reverse, fun t ht => hl t (List.mem_reverse.mp ht), ?_⟩
    induction l with
    | nil => simp only [List.reverse_nil, List.prod_nil, inv_one]
    | cons a t ih =>
      rw [List.reverse_cons, List.prod_append, List.prod_singleton, List.prod_cons, mul_inv_rev,
        hinv a (hl a List.mem_cons_self), ih (fun x hx => hl x (List.mem_cons_of_mem a hx))]

private lemma bruhat_subset_of_mem {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] {w : TitsWeylGroup B N} {P : Subgroup G} (hBP : B ≤ P)
    {g : G} (hgP : g ∈ P) (hgC : g ∈ bruhatDoubleCoset B N w) :
    bruhatDoubleCoset B N w ⊆ P := by
  rcases hgC with ⟨b₁, b₂, nw, hnw, rfl⟩
  have hnwP : nw.val ∈ P := by
    have heq : nw.val = b₁.val⁻¹ * (b₁.val * nw.val * b₂.val) * b₂.val⁻¹ := by
      simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one]
    rw [heq]
    exact P.mul_mem (P.mul_mem (P.inv_mem (hBP b₁.property)) hgP) (P.inv_mem (hBP b₂.property))
  rintro _ ⟨b₃, b₄, nw', hnw', rfl⟩
  have hrel : nw⁻¹ * nw' ∈ B.subgroupOf N :=
    (QuotientGroup.eq).mp (hnw.trans hnw'.symm)
  have hnw'P : nw'.val ∈ P := by
    have heq : nw'.val = nw.val * (nw⁻¹ * nw').val := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left]
    rw [heq]
    exact P.mul_mem hnwP (hBP hrel)
  exact P.mul_mem (P.mul_mem (hBP b₃.property) hnw'P) (hBP b₄.property)

/-- Standard parabolic subgroup `P_J = ⋃_{w ∈ ⟨J⟩} B w B` indexed by `J : Set S`. -/
def titsStandardParabolic {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] {S : Set (TitsWeylGroup B N)}
    (hBN : IsTitsBNPair B N S) (J : Set S) : Subgroup G where
  carrier := {g : G |
    ∃ w ∈ Subgroup.closure {y : TitsWeylGroup B N | ∃ s ∈ J, s.val = y},
      g ∈ bruhatDoubleCoset B N w}
  one_mem' := ⟨1, Subgroup.one_mem _, (bruhat_one_iff 1).mpr B.one_mem⟩
  mul_mem' := by
    set TJ : Set (TitsWeylGroup B N) := {y | ∃ s ∈ J, s.val = y}
    have hinvJ : ∀ t ∈ TJ, t⁻¹ = t := by
      rintro _ ⟨s, _, rfl⟩; exact tits_s_inv hBN s.property
    rintro g₁ g₂ ⟨w₁, hw₁, hg₁⟩ ⟨w₂, hw₂, hg₂⟩
    obtain ⟨l, hl, rfl⟩ := exists_list_of_mem_closure_invol hinvJ hw₁
    have hind : ∀ (l : List (TitsWeylGroup B N)), (∀ t ∈ l, t ∈ TJ) →
        ∀ (x : G), x ∈ bruhatDoubleCoset B N l.prod →
        ∀ (y : G) (u : TitsWeylGroup B N), u ∈ Subgroup.closure TJ →
          y ∈ bruhatDoubleCoset B N u →
          ∃ w ∈ Subgroup.closure TJ, x * y ∈ bruhatDoubleCoset B N w := by
      intro l
      induction l with
      | nil =>
        intro _ x hx y u hu hy
        rw [List.prod_nil, bruhat_one_iff] at hx
        exact ⟨u, hu, bruhat_mul_B_left ⟨x, hx⟩ hy⟩
      | cons t l ih =>
        intro hl x hx y u hu hy
        have htTJ : t ∈ TJ := hl t List.mem_cons_self
        have htS : t ∈ S := by rcases htTJ with ⟨s, _, rfl⟩; exact s.property
        have hlTJ : ∀ z ∈ l, z ∈ TJ := fun z hz => hl z (List.mem_cons_of_mem t hz)
        rcases hx with ⟨b₁, b₂, nw, hnw, rfl⟩
        obtain ⟨nt, hnt⟩ := QuotientGroup.mk_surjective t
        obtain ⟨nl, hnl⟩ := QuotientGroup.mk_surjective l.prod
        have hrel : (nt * nl)⁻¹ * nw ∈ B.subgroupOf N := by
          rw [← QuotientGroup.eq, QuotientGroup.mk_mul, hnt, hnl, hnw, List.prod_cons]
        let b₀ : B := ⟨(nt * nl)⁻¹ * nw, hrel⟩
        have hnw_eq : nw.val = nt.val * (nl.val * b₀.val) := by
          simp only [b₀, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc,
            mul_inv_cancel_left]
        have htail_mem : nl.val * b₀.val * b₂.val ∈ bruhatDoubleCoset B N l.prod :=
          ⟨1, b₀ * b₂, nl, hnl, by simp only [OneMemClass.coe_one, one_mul, Subgroup.coe_mul,
            mul_assoc]⟩
        obtain ⟨w', hw', hmid⟩ := ih hlTJ _ htail_mem y u hu hy
        have hstep := tits_mul_doubleCoset hBN htS
          (bruhat_mul_B_left b₁ (by rw [← hnt]; exact bruhat_mem_of_rep nt)) hmid
        have heq : b₁.val * nw.val * b₂.val * y =
            (b₁.val * nt.val) * (nl.val * b₀.val * b₂.val * y) := by
          rw [hnw_eq]; simp only [mul_assoc]
        rw [heq]
        rcases hstep with h1 | h2
        · exact ⟨w', hw', h1⟩
        · exact ⟨t * w', Subgroup.mul_mem _ (Subgroup.subset_closure htTJ) hw', h2⟩
    exact hind l hl g₁ hg₁ g₂ w₂ hw₂ hg₂
  inv_mem' := by
    rintro g ⟨w, hw, hg⟩
    exact ⟨w⁻¹, Subgroup.inv_mem _ hw, bruhat_inv hg⟩

private def HasTitsWordLen {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] (S : Set (TitsWeylGroup B N)) (k : ℕ) (w : TitsWeylGroup B N) :
    Prop :=
  ∃ l : List (TitsWeylGroup B N), l.length = k ∧ (∀ s ∈ l, s ∈ S) ∧ l.prod = w

private def IsTitsMinLen {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] (S : Set (TitsWeylGroup B N)) (k : ℕ) (w : TitsWeylGroup B N) :
    Prop :=
  HasTitsWordLen S k w ∧ ∀ j < k, ¬ HasTitsWordLen S j w

private lemma nat_exists_min (P : ℕ → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ j < m, ¬ P j := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : ∃ j < n, P j
    · obtain ⟨j, hjn, hj⟩ := hlt; exact ih j hjn hj
    · exact ⟨n, hn, fun j hjn hj => hlt ⟨j, hjn, hj⟩⟩

private lemma exists_titsMinLen {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] {S : Set (TitsWeylGroup B N)}
    (hBN : IsTitsBNPair B N S) (w : TitsWeylGroup B N) :
    ∃ k : ℕ, IsTitsMinLen S k w := by
  have hw : w ∈ Subgroup.closure S := by rw [hBN.closure_eq_top]; trivial
  obtain ⟨l, hl, rfl⟩ := exists_list_of_mem_closure_invol (fun s hs => tits_s_inv hBN hs) hw
  exact nat_exists_min (fun k => HasTitsWordLen S k l.prod) ⟨l.length, l, rfl, hl, rfl⟩

private lemma titsMinLen_unique {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] {S : Set (TitsWeylGroup B N)} {k₁ k₂ : ℕ} {w : TitsWeylGroup B N}
    (h1 : IsTitsMinLen S k₁ w) (h2 : IsTitsMinLen S k₂ w) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h2.right k₁ hlt h1.left
  · exact h1.right k₂ hgt h2.left

/-- F. Bruhat (1956) and J. Tits's (1962) unique double-coset decomposition (`∃!`). -/
theorem titsBNPair_bruhat_existsUnique {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] {S : Set (TitsWeylGroup B N)}
    (hBN : IsTitsBNPair B N S) (g : G) :
    ∃! w : TitsWeylGroup B N, g ∈ bruhatDoubleCoset B N w := by
  have hex : ∃ w : TitsWeylGroup B N, g ∈ bruhatDoubleCoset B N w := by
    let P_top := titsStandardParabolic hBN Set.univ
    have hB_le : B ≤ P_top := fun b hb => ⟨1, Subgroup.one_mem _, (bruhat_one_iff b).mpr hb⟩
    have hN_le : N ≤ P_top := fun x hx => by
      have hset : {y : TitsWeylGroup B N | ∃ s ∈ (Set.univ : Set S), s.val = y} = S := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
        exact ⟨fun ⟨s, hs⟩ => hs ▸ s.property, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
      refine ⟨QuotientGroup.mk ⟨x, hx⟩, ?_, bruhat_mem_of_rep ⟨x, hx⟩⟩
      rw [hset, hBN.closure_eq_top]; trivial
    have htop : P_top = ⊤ := eq_top_iff.mpr (hBN.sup_eq_top ▸ sup_le hB_le hN_le)
    have hg : g ∈ P_top := by rw [htop]; trivial
    obtain ⟨w, _, hw⟩ := hg
    exact ⟨w, hw⟩
  obtain ⟨w₀, hw₀⟩ := hex
  refine ⟨w₀, hw₀, fun w₁ hw₁ => ?_⟩
  suffices hdisj : ∀ k : ℕ, ∀ u v : TitsWeylGroup B N,
      HasTitsWordLen S k u → (∀ j < k, ¬ HasTitsWordLen S j u ∧ ¬ HasTitsWordLen S j v) →
      (∃ x : G, x ∈ bruhatDoubleCoset B N u ∧ x ∈ bruhatDoubleCoset B N v) → u = v by
    have hex_min := nat_exists_min (fun k => HasTitsWordLen S k w₁ ∨ HasTitsWordLen S k w₀)
      (by obtain ⟨k, hk, _⟩ := exists_titsMinLen hBN w₁; exact ⟨k, Or.inl hk⟩)
    obtain ⟨k, hk_or, hk_min⟩ := hex_min
    have hno : ∀ j < k, ¬ HasTitsWordLen S j w₁ ∧ ¬ HasTitsWordLen S j w₀ := fun j hj =>
      not_or.mp (hk_min j hj)
    rcases hk_or with hk1 | hk0
    · exact hdisj k w₁ w₀ hk1 hno ⟨g, hw₁, hw₀⟩
    · exact (hdisj k w₀ w₁ hk0 (fun j hj => (hno j hj).symm) ⟨g, hw₀, hw₁⟩).symm
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u v hu hmin ⟨x, hxu, hxv⟩
    rcases hu with ⟨l, hlen, hlS, rfl⟩
    cases l with
    | nil =>
      rw [List.prod_nil] at hxu ⊢
      have hxB : x ∈ B := (bruhat_one_iff x).mp hxu
      rcases hxv with ⟨b₁, b₂, nv, hnv, rfl⟩
      have hnvB : nv ∈ B.subgroupOf N := by
        change nv.val ∈ B
        have heq : nv.val = b₁.val⁻¹ * (b₁.val * nv.val * b₂.val) * b₂.val⁻¹ := by
          simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one]
        rw [heq]
        exact B.mul_mem (B.mul_mem (B.inv_mem b₁.property) hxB) (B.inv_mem b₂.property)
      exact ((QuotientGroup.eq_one_iff nv).mpr hnvB).symm.trans hnv
    | cons s t =>
      have hsS : s ∈ S := hlS s List.mem_cons_self
      have htS : ∀ y ∈ t, y ∈ S := fun y hy => hlS y (List.mem_cons_of_mem s hy)
      have ht_len : HasTitsWordLen S t.length t.prod := ⟨t, rfl, htS, rfl⟩
      have ht_lt : t.length < k := by rw [← hlen, List.length_cons]; omega
      rw [List.prod_cons] at hxu ⊢
      rcases hxu with ⟨b₁, b₂, nst, hnst, rfl⟩
      obtain ⟨ns, hns⟩ := QuotientGroup.mk_surjective s
      obtain ⟨nt, hnt⟩ := QuotientGroup.mk_surjective t.prod
      have hrel : (ns * nt)⁻¹ * nst ∈ B.subgroupOf N := by
        rw [← QuotientGroup.eq, QuotientGroup.mk_mul, hns, hnt, hnst]
      let b₀ : B := ⟨(ns * nt)⁻¹ * nst, hrel⟩
      have hnt_mem : nt.val ∈ bruhatDoubleCoset B N t.prod := by
        rw [← hnt]; exact bruhat_mem_of_rep nt
      have hprod_mem : ns.val⁻¹ * b₁.val⁻¹ * (b₁.val * nst.val * b₂.val) ∈
          bruhatDoubleCoset B N v ∪ bruhatDoubleCoset B N (s * v) := by
        have hnsinv : ns.val⁻¹ ∈ bruhatDoubleCoset B N s := by
          rw [← tits_s_inv hBN hsS, ← hns]
          exact bruhat_inv (bruhat_mem_of_rep ns)
        exact tits_mul_doubleCoset hBN hsS (bruhat_mul_B_right b₁⁻¹ hnsinv) hxv
      have heq_nt : ns.val⁻¹ * b₁.val⁻¹ * (b₁.val * nst.val * b₂.val) =
          nt.val * (b₀.val * b₂.val) := by
        have hnst_eq : nst.val = ns.val * nt.val * b₀.val := by
          simp only [b₀, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc,
            mul_inv_cancel_left]
        rw [hnst_eq]
        simp only [mul_assoc, inv_mul_cancel_left]
      have hnt_in : nt.val ∈ bruhatDoubleCoset B N v ∪ bruhatDoubleCoset B N (s * v) := by
        rw [heq_nt] at hprod_mem
        rcases hprod_mem with hm | hm
        · have h := bruhat_mul_B_right (b₀ * b₂)⁻¹ hm
          simp only [Subgroup.coe_inv, Subgroup.coe_mul, mul_assoc, mul_inv_rev,
            mul_inv_cancel_left, mul_inv_cancel, mul_one] at h
          exact Or.inl h
        · have h := bruhat_mul_B_right (b₀ * b₂)⁻¹ hm
          simp only [Subgroup.coe_inv, Subgroup.coe_mul, mul_assoc, mul_inv_rev,
            mul_inv_cancel_left, mul_inv_cancel, mul_one] at h
          exact Or.inr h
      have hdisj_lt : ∀ z : TitsWeylGroup B N, nt.val ∈ bruhatDoubleCoset B N z →
          t.prod = z := by
        intro z hz
        obtain ⟨m, hm_or, hm_min⟩ := nat_exists_min
          (fun m => HasTitsWordLen S m t.prod ∨ HasTitsWordLen S m z) ⟨t.length, Or.inl ht_len⟩
        have hm_le : m ≤ t.length := by
          by_contra hgt; exact hm_min t.length (by omega) (Or.inl ht_len)
        have hno : ∀ j < m, ¬ HasTitsWordLen S j t.prod ∧ ¬ HasTitsWordLen S j z := fun j hj =>
          not_or.mp (hm_min j hj)
        rcases hm_or with hm1 | hm2
        · exact ih m (by omega) t.prod z hm1 hno ⟨nt.val, hnt_mem, hz⟩
        · exact (ih m (by omega) z t.prod hm2
            (fun j hj => (hno j hj).symm) ⟨nt.val, hz, hnt_mem⟩).symm
      rcases hnt_in with hv_mem | hsv_mem
      · have htv : t.prod = v := hdisj_lt v hv_mem
        exact absurd (htv ▸ ht_len) (hmin t.length ht_lt).right
      · have htsv : t.prod = s * v := hdisj_lt (s * v) hsv_mem
        rw [htsv, ← mul_assoc, ← sq, hBN.sq_eq_one s hsS, one_mul]

private lemma tits_bruhat_eq_of_mem {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] {S : Set (TitsWeylGroup B N)}
    (hBN : IsTitsBNPair B N S) {w₁ w₂ : TitsWeylGroup B N} {g : G}
    (h1 : g ∈ bruhatDoubleCoset B N w₁) (h2 : g ∈ bruhatDoubleCoset B N w₂) : w₁ = w₂ :=
  (titsBNPair_bruhat_existsUnique hBN g).unique h1 h2

private lemma tits_mul_step_core {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] {S : Set (TitsWeylGroup B N)}
    (hBN : IsTitsBNPair B N S) {s t u w : TitsWeylGroup B N}
    (hs : s ∈ S) (ht : t ∈ S) (hw_eq : w = u * t) (hsw_ne : s * w ≠ u)
    (hsu_mul : ∀ g₁ g₂, g₁ ∈ bruhatDoubleCoset B N s → g₂ ∈ bruhatDoubleCoset B N u →
      g₁ * g₂ ∈ bruhatDoubleCoset B N (s * u))
    {g₁ g₂ : G} (hg₁ : g₁ ∈ bruhatDoubleCoset B N s) (hg₂ : g₂ ∈ bruhatDoubleCoset B N w) :
    g₁ * g₂ ∈ bruhatDoubleCoset B N (s * w) := by
  rcases tits_mul_doubleCoset hBN hs hg₁ hg₂ with hbad | hgood
  · exfalso
    rcases hg₁ with ⟨b₁, b₂, ns, hns, rfl⟩
    rcases hg₂ with ⟨b₃, b₄, nw, hnw, rfl⟩
    obtain ⟨nu, hnu⟩ := QuotientGroup.mk_surjective u
    obtain ⟨nt, hnt⟩ := QuotientGroup.mk_surjective t
    have hrel : (nu * nt)⁻¹ * nw ∈ B.subgroupOf N := by
      rw [← QuotientGroup.eq, QuotientGroup.mk_mul, hnu, hnt, ← hw_eq, hnw]
    let b₀ : B := ⟨(nu * nt)⁻¹ * nw, hrel⟩
    have hnw_eq : nw.val = nu.val * nt.val * b₀.val := by
      simp only [b₀, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc,
        mul_inv_cancel_left]
    have h1 : (b₁.val * ns.val * b₂.val) * (b₃.val * nu.val) ∈
        bruhatDoubleCoset B N (s * u) :=
      hsu_mul _ _ ⟨b₁, b₂, ns, hns, rfl⟩
        ⟨b₃, 1, nu, hnu, by simp only [OneMemClass.coe_one, mul_one]⟩
    have h2 : (b₁.val * ns.val * b₂.val) * (b₃.val * nu.val) ∈
        bruhatDoubleCoset B N w ∪ bruhatDoubleCoset B N (w * t) := by
      have hntinv : nt.val⁻¹ ∈ bruhatDoubleCoset B N t := by
        rw [← tits_s_inv hBN ht, ← hnt]; exact bruhat_inv (bruhat_mem_of_rep nt)
      have hmul := tits_mul_doubleCoset_right hBN ht
        (bruhat_mul_B_right (b₀ * b₄)⁻¹ hbad) hntinv
      have hprod_eq : b₁.val * ns.val * b₂.val * (b₃.val * nw.val * b₄.val) * (b₀ * b₄)⁻¹.val *
          nt.val⁻¹ = (b₁.val * ns.val * b₂.val) * (b₃.val * nu.val) := by
        rw [hnw_eq]
        simp only [Subgroup.coe_inv, Subgroup.coe_mul, mul_inv_rev, mul_assoc,
          mul_inv_cancel_left, mul_inv_cancel, mul_one]
      rw [← hprod_eq]
      exact hmul
    rcases h2 with h2w | h2wt
    · have heq := tits_bruhat_eq_of_mem hBN h1 h2w
      exact hsw_ne (by rw [← heq, ← mul_assoc, ← sq, hBN.sq_eq_one s hs, one_mul])
    · have heq := tits_bruhat_eq_of_mem hBN h1 h2wt
      rw [hw_eq, mul_assoc, ← sq, hBN.sq_eq_one t ht, mul_one] at heq
      exact tits_s_ne_one hBN hs (mul_right_cancel (heq.trans (one_mul _).symm))
  · exact hgood

private lemma hasTitsWordLen_mul_right {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] {S : Set (TitsWeylGroup B N)} {j : ℕ} {x t : TitsWeylGroup B N}
    (hx : HasTitsWordLen S j x) (ht : t ∈ S) : HasTitsWordLen S (j + 1) (x * t) := by
  rcases hx with ⟨l₀, hl₀, hl₀S, hl₀p⟩
  exact ⟨l₀ ++ [t], by rw [List.length_append, List.length_singleton, hl₀],
    fun y hy => (List.mem_append.mp hy).elim (hl₀S y)
      (by simp only [List.mem_singleton]; rintro rfl; exact ht),
    by rw [List.prod_append, List.prod_singleton, hl₀p]⟩

private lemma tits_minLen_split_last {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] {S : Set (TitsWeylGroup B N)} {k : ℕ} {w : TitsWeylGroup B N}
    (hw : IsTitsMinLen S (k + 1) w) :
    ∃ u t : TitsWeylGroup B N, t ∈ S ∧ w = u * t ∧ IsTitsMinLen S k u := by
  rcases hw.left with ⟨l, hlen, hlS, hprod⟩
  have hl_ne : l ≠ [] := fun h => by rw [h, List.length_nil] at hlen; omega
  let l' := l.dropLast; let t := l.getLast hl_ne
  have hl_eq : l = l' ++ [t] := (List.dropLast_append_getLast hl_ne).symm
  have hl'_len : l'.length = k := by
    have h := congrArg List.length hl_eq
    rw [List.length_append, List.length_singleton, hlen] at h; omega
  have htS : t ∈ S := hlS t (List.getLast_mem hl_ne)
  have hl'S : ∀ y ∈ l', y ∈ S := fun y hy => hlS y (hl_eq ▸ List.mem_append_left [t] hy)
  have hw_eq : w = l'.prod * t := by rw [← hprod, hl_eq, List.prod_append, List.prod_singleton]
  refine ⟨l'.prod, t, htS, hw_eq, ⟨l', hl'_len, hl'S, rfl⟩, fun j hj hlt => ?_⟩
  exact hw.right (j + 1) (by omega) (hw_eq ▸ hasTitsWordLen_mul_right hlt htS)

private lemma tits_mul_eq_of_gt {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] {S : Set (TitsWeylGroup B N)}
    (hBN : IsTitsBNPair B N S) :
    ∀ k : ℕ, ∀ s ∈ S, ∀ w : TitsWeylGroup B N,
      IsTitsMinLen S k w → (∀ j ≤ k, ¬ HasTitsWordLen S j (s * w)) →
      ∀ g₁ g₂ : G, g₁ ∈ bruhatDoubleCoset B N s → g₂ ∈ bruhatDoubleCoset B N w →
        g₁ * g₂ ∈ bruhatDoubleCoset B N (s * w) := by
  intro k
  induction k with
  | zero =>
    intro s hs w hw _ g₁ g₂ hg₁ hg₂
    rcases hw.left with ⟨l, hlen, _, rfl⟩
    rw [List.length_eq_zero_iff.mp hlen, List.prod_nil] at hg₂ ⊢
    rw [mul_one]
    exact bruhat_mul_B_right ⟨g₂, (bruhat_one_iff g₂).mp hg₂⟩ hg₁
  | succ k ih =>
    intro s hs w hw hgt g₁ g₂ hg₁ hg₂
    obtain ⟨u, t, htS, hw_eq, hu_min⟩ := tits_minLen_split_last hw
    have hsu_gt : ∀ j ≤ k, ¬ HasTitsWordLen S j (s * u) := fun j hj hsuj =>
      hgt (j + 1) (by omega) (by rw [hw_eq, ← mul_assoc]; exact hasTitsWordLen_mul_right hsuj htS)
    exact tits_mul_step_core hBN hs htS hw_eq (fun hsw => hgt k (Nat.le_succ k) (hsw ▸ hu_min.left))
      (ih s hs u hu_min hsu_gt) hg₁ hg₂

private lemma tits_exists_self_in_sq {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] {S : Set (TitsWeylGroup B N)}
    (hBN : IsTitsBNPair B N S) {s : TitsWeylGroup B N} (hs : s ∈ S) (ns : N)
    (hns : (QuotientGroup.mk ns : TitsWeylGroup B N) = s) :
    ∃ b : B, ns.val * b.val * ns.val⁻¹ ∈ bruhatDoubleCoset B N s := by
  have hnot := hBN.not_conj_le s hs ns hns
  push Not at hnot
  obtain ⟨b, hb⟩ := hnot
  have hmem : ns.val * b.val * ns.val⁻¹ ∈
      bruhatDoubleCoset B N 1 ∪ bruhatDoubleCoset B N s := by
    have hnsinv : ns.val⁻¹ ∈ bruhatDoubleCoset B N s := by
      rw [← tits_s_inv hBN hs, ← hns]; exact bruhat_inv (bruhat_mem_of_rep ns)
    have hmul := tits_mul_doubleCoset hBN hs
      (bruhat_mul_B_right b (by rw [← hns]; exact bruhat_mem_of_rep ns)) hnsinv
    rw [← sq, hBN.sq_eq_one s hs] at hmul
    exact hmul.symm
  exact ⟨b, hmem.resolve_left (fun h1 => hb ((bruhat_one_iff _).mp h1))⟩

private lemma tits_not_both_mul_eq {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] {S : Set (TitsWeylGroup B N)}
    (hBN : IsTitsBNPair B N S) {s : TitsWeylGroup B N} (hs : s ∈ S) (w : TitsWeylGroup B N) :
    ¬ ((∀ g₁ g₂, g₁ ∈ bruhatDoubleCoset B N s → g₂ ∈ bruhatDoubleCoset B N w →
          g₁ * g₂ ∈ bruhatDoubleCoset B N (s * w)) ∧
       (∀ g₁ g₂, g₁ ∈ bruhatDoubleCoset B N s → g₂ ∈ bruhatDoubleCoset B N (s * w) →
          g₁ * g₂ ∈ bruhatDoubleCoset B N w)) := by
  rintro ⟨h1, h2⟩
  obtain ⟨ns, hns⟩ := QuotientGroup.mk_surjective s
  obtain ⟨nw, hnw⟩ := QuotientGroup.mk_surjective w
  obtain ⟨b, hb⟩ := tits_exists_self_in_sq hBN hs ns hns
  have hns_mem : ns.val ∈ bruhatDoubleCoset B N s := by rw [← hns]; exact bruhat_mem_of_rep ns
  have hnw_mem : nw.val ∈ bruhatDoubleCoset B N w := by rw [← hnw]; exact bruhat_mem_of_rep nw
  have hA : (ns.val * b.val * ns.val⁻¹) * nw.val ∈ bruhatDoubleCoset B N (s * w) :=
    h1 _ _ hb hnw_mem
  have hB : ns.val * (b.val * (ns.val⁻¹ * nw.val)) ∈ bruhatDoubleCoset B N w := by
    have hnsinv : ns.val⁻¹ ∈ bruhatDoubleCoset B N s := by
      rw [← tits_s_inv hBN hs, ← hns]; exact bruhat_inv (bruhat_mem_of_rep ns)
    exact h2 _ _ hns_mem (bruhat_mul_B_left b (h1 _ _ hnsinv hnw_mem))
  have heq_el : (ns.val * b.val * ns.val⁻¹) * nw.val = ns.val * (b.val * (ns.val⁻¹ * nw.val)) := by
    simp only [mul_assoc]
  rw [heq_el] at hA
  exact tits_s_ne_one hBN hs (mul_right_cancel ((tits_bruhat_eq_of_mem hBN hA hB).trans
    (one_mul w).symm))

private lemma tits_minLen_mul_ne {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] {S : Set (TitsWeylGroup B N)}
    (hBN : IsTitsBNPair B N S) :
    ∀ k : ℕ, ∀ s ∈ S, ∀ w : TitsWeylGroup B N,
      IsTitsMinLen S k w → ¬ IsTitsMinLen S k (s * w) := by
  intro k
  induction k with
  | zero =>
    intro s hs w hw hsw
    rcases hw.left with ⟨l, hlen, _, rfl⟩
    rw [List.length_eq_zero_iff.mp hlen, List.prod_nil, mul_one] at hsw
    rcases hsw.left with ⟨l', hlen', _, hl'⟩
    rw [List.length_eq_zero_iff.mp hlen', List.prod_nil] at hl'
    exact tits_s_ne_one hBN hs hl'.symm
  | succ k ih =>
    intro s hs w hw hsw
    have hstep : ∀ x : TitsWeylGroup B N, IsTitsMinLen S (k + 1) x →
        IsTitsMinLen S (k + 1) (s * x) →
        ∀ g₁ g₂, g₁ ∈ bruhatDoubleCoset B N s → g₂ ∈ bruhatDoubleCoset B N x →
          g₁ * g₂ ∈ bruhatDoubleCoset B N (s * x) := by
      intro x hx hsx g₁ g₂ hg₁ hg₂
      obtain ⟨u, t, htS, hx_eq, hu_min⟩ := tits_minLen_split_last hx
      have hlt_mul : ∀ j' < k, ¬ HasTitsWordLen S j' (s * u) := fun j' hj' hsuj' =>
        hsx.right (j' + 1) (by omega)
          (by rw [hx_eq, ← mul_assoc]; exact hasTitsWordLen_mul_right hsuj' htS)
      have hsu_gt : ∀ j ≤ k, ¬ HasTitsWordLen S j (s * u) := fun j hj hsuj => by
        rcases lt_or_eq_of_le hj with hlt | rfl
        · exact hlt_mul j hlt hsuj
        · exact ih s hs u hu_min ⟨hsuj, hlt_mul⟩
      exact tits_mul_step_core hBN hs htS hx_eq
        (fun hsx' => hsx.right k (Nat.lt_succ_self k) (hsx' ▸ hu_min.left))
        (tits_mul_eq_of_gt hBN k s hs u hu_min hsu_gt) hg₁ hg₂
    have hsw_back : s * (s * w) = w := by rw [← mul_assoc, ← sq, hBN.sq_eq_one s hs, one_mul]
    have hsw_step : ∀ g₁ g₂, g₁ ∈ bruhatDoubleCoset B N s →
        g₂ ∈ bruhatDoubleCoset B N (s * w) → g₁ * g₂ ∈ bruhatDoubleCoset B N w := by
      intro g₁ g₂ hg₁ hg₂
      have h := hstep (s * w) hsw (by rw [hsw_back]; exact hw) g₁ g₂ hg₁ hg₂
      rwa [hsw_back] at h
    exact tits_not_both_mul_eq hBN hs w ⟨hstep w hw hsw, hsw_step⟩

private lemma tits_minLen_step {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] {S : Set (TitsWeylGroup B N)}
    (hBN : IsTitsBNPair B N S) {s : TitsWeylGroup B N} (hs : s ∈ S)
    {w : TitsWeylGroup B N} {k : ℕ} (hw : IsTitsMinLen S k w) :
    IsTitsMinLen S (k + 1) (s * w) ∨ (∃ k', k = k' + 1 ∧ IsTitsMinLen S k' (s * w)) := by
  obtain ⟨m, hm⟩ := exists_titsMinLen hBN (s * w)
  have hm_le : m ≤ k + 1 := by
    by_contra hgt
    rcases hw.left with ⟨l, hlen, hlS, hprod⟩
    apply hm.right (k + 1) (by omega)
    exact ⟨s :: l, by rw [List.length_cons, hlen], fun y hy =>
      (List.mem_cons.mp hy).elim (· ▸ hs) (hlS y), by rw [List.prod_cons, hprod]⟩
  have hk_le : k ≤ m + 1 := by
    by_contra hgt
    rcases hm.left with ⟨l, hlen, hlS, hprod⟩
    apply hw.right (m + 1) (by omega)
    refine ⟨s :: l, by rw [List.length_cons, hlen], fun y hy =>
      (List.mem_cons.mp hy).elim (· ▸ hs) (hlS y), ?_⟩
    rw [List.prod_cons, hprod, ← mul_assoc, ← sq, hBN.sq_eq_one s hs, one_mul]
  have hne : m ≠ k := fun h => tits_minLen_mul_ne hBN k s hs w hw (h ▸ hm)
  by_cases h1 : m = k + 1
  · exact Or.inl (h1 ▸ hm)
  · exact Or.inr ⟨m, by omega, hm⟩

private lemma tits_exchange {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] {S : Set (TitsWeylGroup B N)}
    (hBN : IsTitsBNPair B N S) :
    ∀ (l : List (TitsWeylGroup B N)), (∀ t ∈ l, t ∈ S) → IsTitsMinLen S l.length l.prod →
      ∀ s ∈ S, ∀ k', l.length = k' + 1 → IsTitsMinLen S k' (s * l.prod) →
      ∃ l₁ l₂ : List (TitsWeylGroup B N), ∃ t ∈ S,
        l = l₁ ++ t :: l₂ ∧ s * l.prod = (l₁ ++ l₂).prod := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _ _ _ _ _ h; simp only [List.length_nil] at h; omega
  | append_singleton l' t ih =>
    intro hlS hmin s hs k' hlen hsw_min
    have htS : t ∈ S := hlS t (List.mem_append_right l' List.mem_cons_self)
    have hl'S : ∀ y ∈ l', y ∈ S := fun y hy => hlS y (List.mem_append_left [t] hy)
    have hl'_len : l'.length = k' := by
      rw [List.length_append, List.length_singleton] at hlen; omega
    have hprod_eq : (l' ++ [t]).prod = l'.prod * t := by
      rw [List.prod_append, List.prod_singleton]
    have hl'_min : IsTitsMinLen S l'.length l'.prod := by
      refine ⟨⟨l', rfl, hl'S, rfl⟩, fun j hj ⟨l₀, hl₀, hl₀S, hl₀p⟩ => ?_⟩
      apply hmin.right (j + 1) (by rw [List.length_append, List.length_singleton]; omega)
      refine ⟨l₀ ++ [t], by rw [List.length_append, List.length_singleton, hl₀],
        fun y hy => (List.mem_append.mp hy).elim (hl₀S y) (by
          simp only [List.mem_singleton]; rintro rfl; exact htS),
        by rw [List.prod_append, List.prod_singleton, hl₀p, ← hprod_eq]⟩
    rcases tits_minLen_step hBN hs hl'_min with hsl'_gt | ⟨k'', hk'', hsl'_lt⟩
    · have hsw_eq : s * l'.prod = l'.prod * t := by
        obtain ⟨ns, hns⟩ := QuotientGroup.mk_surjective s
        obtain ⟨nw, hnw⟩ := QuotientGroup.mk_surjective l'.prod
        obtain ⟨nt, hnt⟩ := QuotientGroup.mk_surjective t
        obtain ⟨b, hb⟩ := tits_exists_self_in_sq hBN hs ns hns
        let nx : N := ns * nw * nt
        have hnx : (QuotientGroup.mk nx : TitsWeylGroup B N) = s * (l' ++ [t]).prod := by
          simp only [nx, QuotientGroup.mk_mul, hns, hnw, hnt, hprod_eq, mul_assoc]
        have hsx_gt : ∀ j ≤ k', ¬ HasTitsWordLen S j (s * (s * (l' ++ [t]).prod)) := by
          rw [← mul_assoc, ← sq, hBN.sq_eq_one s hs, one_mul]
          intro j hj
          exact hmin.right j (by omega)
        have hz1 : (ns.val * b.val * ns.val⁻¹) * nx.val ∈
            bruhatDoubleCoset B N (l'.prod * t) := by
          have h := tits_mul_eq_of_gt hBN k' s hs (s * (l' ++ [t]).prod) hsw_min hsx_gt _ _
            hb (by rw [← hnx]; exact bruhat_mem_of_rep nx)
          rw [← mul_assoc, ← sq, hBN.sq_eq_one s hs, one_mul, hprod_eq] at h
          exact h
        have hz_eq : (ns.val * b.val * ns.val⁻¹) * nx.val = (ns.val * b.val * nw.val) * nt.val := by
          simp only [nx, Subgroup.coe_mul, mul_assoc, inv_mul_cancel_left]
        have hnsw : ns.val * b.val * nw.val ∈ bruhatDoubleCoset B N (s * l'.prod) :=
          tits_mul_eq_of_gt hBN l'.length s hs l'.prod hl'_min
            (fun j hj => hsl'_gt.right j (by omega)) _ _
            (bruhat_mul_B_right b (by rw [← hns]; exact bruhat_mem_of_rep ns))
            (by rw [← hnw]; exact bruhat_mem_of_rep nw)
        have hz2 : (ns.val * b.val * nw.val) * nt.val ∈
            bruhatDoubleCoset B N (s * l'.prod) ∪ bruhatDoubleCoset B N (s * l'.prod * t) :=
          tits_mul_doubleCoset_right hBN htS hnsw (by rw [← hnt]; exact bruhat_mem_of_rep nt)
        rw [hz_eq] at hz1
        rcases hz2 with h2a | h2b
        · exact (tits_bruhat_eq_of_mem hBN hz1 h2a).symm
        · have heq := tits_bruhat_eq_of_mem hBN hz1 h2b
          rw [mul_assoc] at heq
          exact absurd (mul_right_cancel (heq.symm.trans (one_mul _).symm)) (tits_s_ne_one hBN hs)
      refine ⟨l', [], t, htS, rfl, ?_⟩
      rw [hprod_eq, ← mul_assoc, hsw_eq, mul_assoc, ← sq, hBN.sq_eq_one t htS, mul_one,
        List.append_nil]
    · obtain ⟨l₁, l₂, u, huS, hl'_eq, hprod'⟩ := ih hl'S hl'_min s hs k'' hk'' hsl'_lt
      refine ⟨l₁, l₂ ++ [t], u, huS,
        by rw [hl'_eq]; simp only [List.append_assoc, List.cons_append], ?_⟩
      rw [hprod_eq, ← mul_assoc, hprod']
      simp only [List.prod_append, List.prod_singleton, mul_assoc]

private lemma tits_mem_J_of_mem_closure {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] {S : Set (TitsWeylGroup B N)}
    (hBN : IsTitsBNPair B N S) (J : Set S) (s : S)
    (hs : s.val ∈ Subgroup.closure {y : TitsWeylGroup B N | ∃ t ∈ J, t.val = y}) : s ∈ J := by
  set TJ : Set (TitsWeylGroup B N) := {y | ∃ t ∈ J, t.val = y}
  have hinvJ : ∀ t ∈ TJ, t⁻¹ = t := by rintro _ ⟨t, _, rfl⟩; exact tits_s_inv hBN t.property
  obtain ⟨l₀, hl₀, hl₀p⟩ := exists_list_of_mem_closure_invol hinvJ hs
  obtain ⟨r, ⟨l, hlen, hlTJ, hlprod⟩, hr_min⟩ :=
    nat_exists_min (fun r => ∃ l : List (TitsWeylGroup B N),
      l.length = r ∧ (∀ t ∈ l, t ∈ TJ) ∧ l.prod = s.val) ⟨l₀.length, l₀, rfl, hl₀, hl₀p⟩
  have hred : ∀ m ≤ l.length,
      IsTitsMinLen S m (l.drop (l.length - m)).prod := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.sub_zero, List.drop_length, List.prod_nil]
      exact ⟨⟨[], rfl, fun _ h => absurd h List.not_mem_nil, rfl⟩,
        fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      have hm' : m ≤ l.length := by omega
      have hsub := ih hm'
      have hidx : l.length - (m + 1) < l.length := by omega
      set a := l[l.length - (m + 1)]'hidx
      have hdrop : l.drop (l.length - (m + 1)) = a :: l.drop (l.length - m) := by
        have h1 : l.length - m = (l.length - (m + 1)) + 1 := by omega
        rw [h1, List.cons_getElem_drop_succ]
      have haTJ : a ∈ TJ := hlTJ a (List.getElem_mem hidx)
      have haS : a ∈ S := by rcases haTJ with ⟨t, _, hta⟩; exact hta ▸ t.property
      rw [hdrop, List.prod_cons]
      rcases tits_minLen_step hBN haS hsub with hgt | ⟨k', hk', hlt⟩
      · exact hgt
      · exfalso
        have htail_len : (l.drop (l.length - m)).length = m := by
          rw [List.length_drop]; omega
        have htailS : ∀ y ∈ l.drop (l.length - m), y ∈ S := fun y hy => by
          rcases hlTJ y (List.mem_of_mem_drop hy) with ⟨t, _, rfl⟩; exact t.property
        obtain ⟨l₁, l₂, u, _, htail_eq, hdel⟩ :=
          tits_exchange hBN (l.drop (l.length - m)) htailS (htail_len.symm ▸ hsub) a haS k'
            (htail_len.trans hk') hlt
        let l_new := l.take (l.length - (m + 1)) ++ (l₁ ++ l₂)
        have hnew_prod : l_new.prod = s.val := by
          calc
            l_new.prod
                = (l.take (l.length - (m + 1))).prod * (l₁ ++ l₂).prod := List.prod_append
            _ = (l.take (l.length - (m + 1))).prod * (a * (l.drop (l.length - m)).prod) := by
                  rw [← hdel]
            _ = (l.take (l.length - (m + 1)) ++ a :: l.drop (l.length - m)).prod := by
                  rw [← List.prod_cons, ← List.prod_append]
            _ = l.prod := by rw [← hdrop, List.take_append_drop]
            _ = s.val := hlprod
        have hnew_TJ : ∀ y ∈ l_new, y ∈ TJ := by
          intro y hy
          rcases List.mem_append.mp hy with h1 | h2
          · exact hlTJ y (List.mem_of_mem_take h1)
          · have hmem : y ∈ l.drop (l.length - m) := by
              rw [htail_eq]
              rcases List.mem_append.mp h2 with ha1 | ha2
              · exact List.mem_append_left _ ha1
              · exact List.mem_append_right _ (List.mem_cons_of_mem u ha2)
            exact hlTJ y (List.mem_of_mem_drop hmem)
        have hnew_len : l_new.length < r := by
          have h1 : l₁.length + l₂.length + 1 = m := by
            have := congrArg List.length htail_eq
            rw [htail_len, List.length_append, List.length_cons] at this
            omega
          simp only [l_new, List.length_append, List.length_take]
          omega
        exact hr_min l_new.length hnew_len ⟨l_new, rfl, hnew_TJ, hnew_prod⟩
  have hl_min : IsTitsMinLen S r s.val := by
    have h := hred l.length le_rfl
    rw [Nat.sub_self, List.drop_zero, hlprod, hlen] at h
    exact h
  have hs_min : IsTitsMinLen S 1 s.val := by
    refine ⟨⟨[s.val], rfl, fun y hy => (List.mem_singleton.mp hy) ▸ s.property,
      List.prod_singleton⟩, fun j hj ⟨l', hlen', _, hprod'⟩ => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    rw [List.length_eq_zero_iff.mp hlen', List.prod_nil] at hprod'
    exact tits_s_ne_one hBN s.property hprod'.symm
  have hr1 : r = 1 := titsMinLen_unique hl_min hs_min
  rw [hr1] at hlen
  rcases List.length_eq_one_iff.mp hlen with ⟨a, rfl⟩
  rw [List.prod_singleton] at hlprod
  rcases hlTJ a List.mem_cons_self with ⟨t, htJ, hta⟩
  have hts : t = s := Subtype.ext (hta.trans hlprod)
  exact hts ▸ htJ

private lemma tits_parabolic_eq_of_le {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] {S : Set (TitsWeylGroup B N)}
    (hBN : IsTitsBNPair B N S) (P : Subgroup G) (hBP : B ≤ P) :
    P = titsStandardParabolic hBN
      {s : S | ∃ ns : N, (QuotientGroup.mk ns : TitsWeylGroup B N) = s.val ∧ ns.val ∈ P} := by
  let JP : Set S := {s : S | ∃ ns : N, (QuotientGroup.mk ns : TitsWeylGroup B N) = s.val ∧
    ns.val ∈ P}
  let TJ : Set (TitsWeylGroup B N) := {y | ∃ s ∈ JP, s.val = y}
  apply le_antisymm
  · intro g hgP
    obtain ⟨w, hgw, _⟩ := titsBNPair_bruhat_existsUnique hBN g
    obtain ⟨k, hk⟩ := exists_titsMinLen hBN w
    suffices hmem : ∀ k : ℕ, ∀ w : TitsWeylGroup B N, IsTitsMinLen S k w →
        ∀ x ∈ P, x ∈ bruhatDoubleCoset B N w → w ∈ Subgroup.closure TJ by
      exact ⟨w, hmem k w hk g hgP hgw, hgw⟩
    intro k
    induction k with
    | zero =>
      intro w hw _ _ _
      rcases hw.left with ⟨l, hlen, _, rfl⟩
      rw [List.length_eq_zero_iff.mp hlen, List.prod_nil]
      exact Subgroup.one_mem _
    | succ k ih =>
      intro w hw x hxP hxC
      rcases hw.left with ⟨l, hlen, hlS, hprod⟩
      cases l with
      | nil => simp only [List.length_nil] at hlen; omega
      | cons s t =>
        have hsS : s ∈ S := hlS s List.mem_cons_self
        have htS : ∀ y ∈ t, y ∈ S := fun y hy => hlS y (List.mem_cons_of_mem s hy)
        have ht_len : t.length = k := by rw [List.length_cons] at hlen; omega
        have ht_min : IsTitsMinLen S k t.prod := by
          refine ⟨⟨t, ht_len, htS, rfl⟩, fun j hj ⟨l₀, hl₀, hl₀S, hl₀p⟩ => ?_⟩
          apply hw.right (j + 1) (by omega)
          exact ⟨s :: l₀, by rw [List.length_cons, hl₀], fun y hy =>
            (List.mem_cons.mp hy).elim (· ▸ hsS) (hl₀S y),
            by rw [List.prod_cons, hl₀p, ← hprod, List.prod_cons]⟩
        have hCw_sub : bruhatDoubleCoset B N w ⊆ P := bruhat_subset_of_mem hBP hxP hxC
        obtain ⟨ns, hns⟩ := QuotientGroup.mk_surjective s
        obtain ⟨nt, hnt⟩ := QuotientGroup.mk_surjective t.prod
        have hst_eq : s * t.prod = w := by rw [← hprod, List.prod_cons]
        have hgt : ∀ j ≤ k, ¬ HasTitsWordLen S j (s * t.prod) := fun j hj =>
          hw.right j (by omega) ∘ (hst_eq ▸ ·)
        have hconj_in : ∀ b : B, ns.val * b.val * ns.val⁻¹ ∈ P := by
          intro b
          have h1 : ns.val * b.val * nt.val ∈ P := hCw_sub (hst_eq ▸
            tits_mul_eq_of_gt hBN k s hsS t.prod ht_min hgt _ _
              (bruhat_mul_B_right b (by rw [← hns]; exact bruhat_mem_of_rep ns))
              (by rw [← hnt]; exact bruhat_mem_of_rep nt))
          have h2 : ns.val * nt.val ∈ P := hCw_sub (hst_eq ▸
            tits_mul_eq_of_gt hBN k s hsS t.prod ht_min hgt _ _
              (by rw [← hns]; exact bruhat_mem_of_rep ns)
              (by rw [← hnt]; exact bruhat_mem_of_rep nt))
          have heq : ns.val * b.val * ns.val⁻¹ =
              (ns.val * b.val * nt.val) * (ns.val * nt.val)⁻¹ := by
            simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
          rw [heq]
          exact P.mul_mem h1 (P.inv_mem h2)
        obtain ⟨b₀, hb₀⟩ := tits_exists_self_in_sq hBN hsS ns hns
        have hCs_sub : bruhatDoubleCoset B N s ⊆ P := bruhat_subset_of_mem hBP (hconj_in b₀) hb₀
        have hnsP : ns.val ∈ P := hCs_sub (by rw [← hns]; exact bruhat_mem_of_rep ns)
        have hs_in : s ∈ TJ := ⟨⟨s, hsS⟩, ⟨ns, hns, hnsP⟩, rfl⟩
        have hntP : nt.val ∈ P := by
          have h2 : ns.val * nt.val ∈ P := hCw_sub (hst_eq ▸
            tits_mul_eq_of_gt hBN k s hsS t.prod ht_min hgt _ _
              (by rw [← hns]; exact bruhat_mem_of_rep ns)
              (by rw [← hnt]; exact bruhat_mem_of_rep nt))
          have heq : nt.val = ns.val⁻¹ * (ns.val * nt.val) := by simp only [inv_mul_cancel_left]
          rw [heq]
          exact P.mul_mem (P.inv_mem hnsP) h2
        have ht_in : t.prod ∈ Subgroup.closure TJ :=
          ih t.prod ht_min nt.val hntP (by rw [← hnt]; exact bruhat_mem_of_rep nt)
        rw [← hst_eq]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure hs_in) ht_in
  · rintro g ⟨w, hw, hgw⟩
    have hsub : ∀ u ∈ Subgroup.closure TJ, bruhatDoubleCoset B N u ⊆ P := by
      intro u hu
      refine Subgroup.closure_induction (p := fun y _ => bruhatDoubleCoset B N y ⊆ P)
        ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨s, ⟨ns, hns, hnsP⟩, rfl⟩
        exact bruhat_subset_of_mem hBP hnsP (by rw [← hns]; exact bruhat_mem_of_rep ns)
      · intro x hx; exact hBP ((bruhat_one_iff x).mp hx)
      · intro u₁ u₂ _ _ h1 h2 x hx
        rcases hx with ⟨b₁, b₂, nu, hnu, rfl⟩
        obtain ⟨n₁, hn₁⟩ := QuotientGroup.mk_surjective u₁
        obtain ⟨n₂, hn₂⟩ := QuotientGroup.mk_surjective u₂
        have hrel : (n₁ * n₂)⁻¹ * nu ∈ B.subgroupOf N := by
          rw [← QuotientGroup.eq, QuotientGroup.mk_mul, hn₁, hn₂, hnu]
        have hnuP : nu.val ∈ P := by
          have heq : nu.val = n₁.val * n₂.val * ((n₁ * n₂)⁻¹ * nu).val := by
            simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc,
              mul_inv_cancel_left]
          rw [heq]
          exact P.mul_mem (P.mul_mem (h1 (by rw [← hn₁]; exact bruhat_mem_of_rep n₁))
            (h2 (by rw [← hn₂]; exact bruhat_mem_of_rep n₂))) (hBP hrel)
        exact P.mul_mem (P.mul_mem (hBP b₁.property) hnuP) (hBP b₂.property)
      · intro u₁ _ h1 x hx
        have hinv := bruhat_inv hx
        rw [inv_inv] at hinv
        have := P.inv_mem (h1 hinv)
        rwa [inv_inv] at this
    exact hsub w hw hgw

/-- J. Tits's parabolic subgroup lattice order-isomorphism `Set S ≃o {P // B ≤ P}` (1962). -/
def titsStandardParabolicOrderIso {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] {S : Set (TitsWeylGroup B N)}
    (hBN : IsTitsBNPair B N S) :
    Set S ≃o {P : Subgroup G // B ≤ P} where
  toFun J := ⟨titsStandardParabolic hBN J, fun b hb =>
    ⟨1, Subgroup.one_mem _, (bruhat_one_iff b).mpr hb⟩⟩
  invFun P := {s : S | ∃ ns : N, (QuotientGroup.mk ns : TitsWeylGroup B N) = s.val ∧
    ns.val ∈ P.val}
  left_inv J := by
    ext s
    constructor
    · rintro ⟨ns, hns, ⟨w, hw, hnsC⟩⟩
      have hws : s.val = w := tits_bruhat_eq_of_mem hBN
        (by rw [← hns]; exact bruhat_mem_of_rep ns) hnsC
      exact tits_mem_J_of_mem_closure hBN J s (hws ▸ hw)
    · intro hsJ
      obtain ⟨ns, hns⟩ := QuotientGroup.mk_surjective s.val
      exact ⟨ns, hns, ⟨s.val, Subgroup.subset_closure ⟨s, hsJ, rfl⟩,
        by rw [← hns]; exact bruhat_mem_of_rep ns⟩⟩
  right_inv P := Subtype.ext (tits_parabolic_eq_of_le hBN P.val P.property).symm
  map_rel_iff' {J₁ J₂} := by
    constructor
    · intro hle s hs1
      obtain ⟨ns, hns⟩ := QuotientGroup.mk_surjective s.val
      have hmem : ns.val ∈ titsStandardParabolic hBN J₂ :=
        hle ⟨s.val, Subgroup.subset_closure ⟨s, hs1, rfl⟩,
          by rw [← hns]; exact bruhat_mem_of_rep ns⟩
      rcases hmem with ⟨w, hw, hnsC⟩
      have hws : s.val = w := tits_bruhat_eq_of_mem hBN
        (by rw [← hns]; exact bruhat_mem_of_rep ns) hnsC
      exact tits_mem_J_of_mem_closure hBN J₂ s (hws ▸ hw)
    · rintro hsub g ⟨w, hw, hgw⟩
      refine ⟨w, Subgroup.closure_mono ?_ hw, hgw⟩
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨s, hsub hs, rfl⟩

/-- Carrier formula, `2 ^ |S|` cardinality of overgroups of `B`, and parabolic-image structure
`B ⊔ M = P_J` for normal subgroups `M ⊴ G` (the parabolic step of Tits's simplicity theorem). -/
theorem titsStandardParabolic_card_and_rigidity {G : Type u} [Group G] {B N : Subgroup G}
    [(B.subgroupOf N).Normal] {S : Set (TitsWeylGroup B N)}
    (hBN : IsTitsBNPair B N S) :
    (∀ J : Set S, (titsStandardParabolicOrderIso hBN J).val = titsStandardParabolic hBN J) ∧
      (∀ (J : Set S) (g : G), g ∈ titsStandardParabolic hBN J ↔
        ∃ w ∈ Subgroup.closure {y : TitsWeylGroup B N | ∃ s ∈ J, s.val = y},
          g ∈ bruhatDoubleCoset B N w) ∧
      (∀ [Fintype S], Nat.card {P : Subgroup G // B ≤ P} = 2 ^ Fintype.card S) ∧
      ∀ M : Subgroup G, M.Normal →
        ∃ JM : Set S, B ⊔ M = titsStandardParabolic hBN JM := by
  refine ⟨fun _ => rfl, fun _ _ => Iff.rfl, ?_, fun M _ => ?_⟩
  · intro _
    rw [Nat.card_congr (titsStandardParabolicOrderIso hBN).toEquiv.symm, Nat.card_eq_fintype_card,
      Fintype.card_set]
  · refine ⟨(titsStandardParabolicOrderIso hBN).symm ⟨B ⊔ M, le_sup_left⟩, ?_⟩
    exact (congrArg Subtype.val
      ((titsStandardParabolicOrderIso hBN).apply_symm_apply ⟨B ⊔ M, le_sup_left⟩)).symm

/-! #### Concrete `GL_n(K)` BN-pair, Schubert normal form, and flag Poincaré factorization -/

/-- Covariant permutation unit `P_π : GL_n(K)` with entry `(i, j) = 1` if `i = π j` else `0`. -/
def glPermUnit (K : Type u) [CommRing K] {n : ℕ}
    (π : Equiv.Perm (Fin n)) : Matrix.GeneralLinearGroup (Fin n) K :=
  permMatrixUnit K π

private lemma glPermUnit_mul {n : ℕ} (K : Type u) [CommRing K]
    (π σ : Equiv.Perm (Fin n)) : glPermUnit K (π * σ) = glPermUnit K π * glPermUnit K σ := by
  apply Units.ext; ext i j
  simp only [glPermUnit, permMatrixUnit, Units.val_mul, Matrix.mul_apply, Matrix.of_apply,
    Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (σ j)]
  · by_cases h : i = π (σ j) <;> simp only [h, ↓reduceIte, mul_one]
  · intro k _ hk; simp only [hk, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma glPermUnit_one {n : ℕ} (K : Type u) [CommRing K] :
    glPermUnit K (1 : Equiv.Perm (Fin n)) = 1 := by
  apply Units.ext; ext i j
  simp only [glPermUnit, permMatrixUnit, Matrix.of_apply, Equiv.Perm.coe_one, id_eq,
    Units.val_one, Matrix.one_apply]
  by_cases h : i = j <;> simp only [h, ↓reduceIte]

private lemma glPermUnit_inv {n : ℕ} (K : Type u) [CommRing K]
    (π : Equiv.Perm (Fin n)) : glPermUnit K π⁻¹ = (glPermUnit K π)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← glPermUnit_mul, inv_mul_cancel, glPermUnit_one]

private lemma glPermUnit_mul_diagonal_apply {n : ℕ} {K : Type u} [CommRing K]
    (σ : Equiv.Perm (Fin n)) (d : Fin n → K) (i j : Fin n) :
    ((glPermUnit K σ).val * Matrix.diagonal d) i j = if i = σ j then d j else 0 := by
  rw [Matrix.mul_diagonal]
  simp only [glPermUnit, permMatrixUnit, Matrix.of_apply, ite_mul, one_mul, zero_mul]

private lemma perm_apply_inv_self {α : Type*} (π : Equiv.Perm α) (x : α) : π (π⁻¹ x) = x :=
  π.apply_symm_apply x

private lemma perm_inv_apply_self {α : Type*} (π : Equiv.Perm α) (x : α) : π⁻¹ (π x) = x :=
  π.symm_apply_apply x

private lemma glPermUnit_conj_apply {n : ℕ} {K : Type u} [CommRing K]
    (π : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    ((glPermUnit K π).val * M * (glPermUnit K π)⁻¹.val) i j = M (π⁻¹ i) (π⁻¹ j) := by
  rw [← glPermUnit_inv]
  simp only [glPermUnit, permMatrixUnit, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (π⁻¹ j)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (π⁻¹ i)]
    · have h1 : π (π⁻¹ i) = i := perm_apply_inv_self π i
      simp only [h1, ↓reduceIte, one_mul]
    · intro k _ hk
      have hne : i ≠ π k := fun h => hk (by rw [h]; exact (perm_inv_apply_self π k).symm)
      simp only [hne, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk; simp only [hk, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma glBorel_diag_ne_zero {n : ℕ} {K : Type u} [Field K]
    {g : Matrix.GeneralLinearGroup (Fin n) K}
    (hg : ∀ i j : Fin n, j < i → g.val i j = 0) (i : Fin n) : g.val i i ≠ 0 := by
  have hdet_ne : g.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit |>.ne_zero
  have htri : g.val.BlockTriangular id := fun a b hab => hg a b hab
  have hdet : g.val.det = ∏ k : Fin n, g.val k k := Matrix.det_of_isUpperTriangular htri
  intro h0
  rw [hdet, Finset.prod_eq_zero (f := fun k => g.val k k) (Finset.mem_univ i) h0] at hdet_ne
  exact hdet_ne rfl

/-- Borel subgroup `B_n(K) ≤ GL_n(K)` of invertible upper-triangular matrices. -/
def glBorelSubgroup (n : ℕ) (K : Type u) [Field K] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) K) where
  carrier := {g | ∀ i j : Fin n, j < i → g.val i j = 0}
  one_mem' := fun i j hji => Matrix.one_apply_ne (ne_of_gt hji)
  mul_mem' := by
    intro a b ha hb i j hji
    change (a.val * b.val) i j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k < i
    · rw [ha i k hki, zero_mul]
    · rw [hb k j (lt_of_lt_of_le hji (not_lt.mp hki)), mul_zero]
  inv_mem' := by
    intro g hg i j hji
    have hdiag : ∀ k : Fin n, g.val k k ≠ 0 := glBorel_diag_ne_zero hg
    have hind : ∀ d : ℕ, ∀ a b : Fin n, n - 1 - a.val = d → b < a → g.inv a b = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro a b hd hba
        have hmul := congrFun (congrFun g.val_inv a) b
        rw [Matrix.mul_apply, Matrix.one_apply_ne (ne_of_gt hba)] at hmul
        rw [Finset.sum_eq_single a] at hmul
        · exact (mul_eq_zero.mp hmul).resolve_left (hdiag a)
        · intro k _ hka
          by_cases hlt : k < a
          · rw [hg a k hlt, zero_mul]
          · have hgt : a < k := lt_of_le_of_ne (not_lt.mp hlt) hka.symm
            rw [ih (n - 1 - k.val) (by omega) k b rfl (lt_trans hba hgt), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
    exact hind (n - 1 - i.val) i j rfl hji

/-- Monomial subgroup `N_n(K) ≤ GL_n(K)` of generalized permutation matrices `P_π * diag(d)`. -/
def glMonomialSubgroup (n : ℕ) (K : Type u) [Field K] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) K) where
  carrier := {g | ∃ (σ : Equiv.Perm (Fin n)) (d : Fin n → Kˣ),
    g.val = (glPermUnit K σ).val * Matrix.diagonal (fun i => (d i).val)}
  one_mem' := ⟨1, fun _ => 1, by
    rw [glPermUnit_one, Units.val_one, Matrix.one_mul]
    change (1 : Matrix (Fin n) (Fin n) K) = Matrix.diagonal (fun _ => (1 : K))
    rw [Matrix.diagonal_one]⟩
  mul_mem' := by
    rintro a b ⟨σ, d, ha⟩ ⟨τ, e, hb⟩
    refine ⟨σ * τ, fun j => d (τ j) * e j, ?_⟩
    change a.val * b.val = _
    rw [ha, hb]
    ext i j
    rw [Matrix.mul_apply, glPermUnit_mul_diagonal_apply]
    simp_rw [glPermUnit_mul_diagonal_apply]
    rw [Finset.sum_eq_single (τ j)]
    · simp only [↓reduceIte, Equiv.Perm.mul_apply, Units.val_mul]
      by_cases hi : i = σ (τ j) <;> simp only [hi, ↓reduceIte, zero_mul]
    · intro k _ hk
      simp only [hk, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  inv_mem' := by
    rintro a ⟨σ, d, ha⟩
    refine ⟨σ⁻¹, fun j => (d (σ⁻¹ j))⁻¹, ?_⟩
    have hmul : a.val * ((glPermUnit K σ⁻¹).val *
        Matrix.diagonal (fun j => ((d (σ⁻¹ j))⁻¹ : Kˣ).val)) = 1 := by
      rw [ha]
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp_rw [glPermUnit_mul_diagonal_apply]
      rw [Finset.sum_eq_single (σ⁻¹ j)]
      · have h2 : i = σ (σ⁻¹ j) ↔ i = j := by rw [perm_apply_inv_self]
        simp only [↓reduceIte, h2]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, Units.val_inv_eq_inv_val]
          exact mul_inv_cancel₀ (d (σ⁻¹ i)).ne_zero
        · simp only [hij, ↓reduceIte, zero_mul]
      · intro k _ hk; simp only [hk, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have heq := congrArg (a.inv * ·) hmul
    rw [← Matrix.mul_assoc, a.inv_val, Matrix.one_mul, Matrix.mul_one] at heq
    exact heq.symm

/-- Membership characterizations for `glPermUnit`, `glBorelSubgroup`, and `glMonomialSubgroup`. -/
theorem mem_glBorel_and_glMonomial_iff (n : ℕ) (K : Type u) [Field K] :
    (∀ π : Equiv.Perm (Fin n),
        (glPermUnit K π).val = (Matrix.of fun i j => if i = π j then 1 else 0)) ∧
      (∀ g : Matrix.GeneralLinearGroup (Fin n) K,
        g ∈ glBorelSubgroup n K ↔ ∀ i j : Fin n, j < i → g.val i j = 0) ∧
      (∀ g : Matrix.GeneralLinearGroup (Fin n) K,
        g ∈ glMonomialSubgroup n K ↔
          ∃ (σ : Equiv.Perm (Fin n)) (d : Fin n → Kˣ),
            g.val = (glPermUnit K σ).val * Matrix.diagonal (fun i => (d i).val)) :=
  ⟨fun _ => rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

private lemma perm_eq_one_of_le {n : ℕ} (σ : Equiv.Perm (Fin n))
    (h : ∀ j : Fin n, σ j ≤ j) : σ = 1 := by
  have hsum : ∑ j : Fin n, (σ j).val = ∑ j : Fin n, j.val := Equiv.sum_comp σ Fin.val
  have heq :=
    (Finset.sum_eq_sum_iff_of_le (f := fun j : Fin n => (σ j).val) (g := fun j : Fin n => j.val)
      (fun j _ => h j)).mp hsum
  ext j
  exact heq j (Finset.mem_univ j)

private lemma mem_glTorus_iff {n : ℕ} {K : Type u} [Field K]
    (g : glMonomialSubgroup n K) :
    g ∈ (glBorelSubgroup n K).subgroupOf (glMonomialSubgroup n K) ↔
      ∃ d : Fin n → Kˣ, g.val.val = Matrix.diagonal (fun i => (d i).val) := by
  constructor
  · intro hgB
    obtain ⟨σ, d, hgN⟩ := g.property
    have hle : ∀ j : Fin n, σ j ≤ j := by
      intro j
      by_contra hlt
      have hgt : j < σ j := not_le.mp hlt
      have h0 : g.val.val (σ j) j = 0 := hgB (σ j) j hgt
      rw [hgN, glPermUnit_mul_diagonal_apply] at h0
      simp only [↓reduceIte] at h0
      exact (d j).ne_zero h0
    have hσ1 : σ = 1 := perm_eq_one_of_le σ hle
    refine ⟨d, ?_⟩
    rw [hgN, hσ1, glPermUnit_one, Units.val_one, Matrix.one_mul]
  · rintro ⟨d, hd⟩ i j hji
    change g.val.val i j = 0
    rw [hd, Matrix.diagonal_apply_ne _ (ne_of_gt hji)]

/-- Normality of the diagonal torus `B_n(K) ⊓ N_n(K)` inside `N_n(K)`. -/
instance instNormalGlTorusInMonomial (n : ℕ) (K : Type u) [Field K] :
    ((glBorelSubgroup n K).subgroupOf (glMonomialSubgroup n K)).Normal where
  conj_mem := by
    intro t ht g
    rw [mem_glTorus_iff] at ht ⊢
    obtain ⟨d, hd⟩ := ht
    obtain ⟨σ, e, hg⟩ := g.property
    refine ⟨fun i => d (σ⁻¹ i), ?_⟩
    have hginv : g.val.inv =
        Matrix.diagonal (fun i => ((e i)⁻¹ : Kˣ).val) * (glPermUnit K σ)⁻¹.val := by
      have h1 : g.val.val *
          (Matrix.diagonal (fun i => ((e i)⁻¹ : Kˣ).val) * (glPermUnit K σ)⁻¹.val) = 1 := by
        rw [hg, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _),
          Matrix.diagonal_mul_diagonal]
        have hde : Matrix.diagonal (fun i => (e i).val * ((e i)⁻¹ : Kˣ).val) = 1 := by
          have : (fun i : Fin n => (e i).val * ((e i)⁻¹ : Kˣ).val) = fun _ => 1 :=
            funext fun i => Units.mul_inv (e i)
          rw [this, Matrix.diagonal_one]
        rw [hde, Matrix.one_mul]
        exact (glPermUnit K σ).val_inv
      have h2 := congrArg (g.val.inv * ·) h1
      rw [← Matrix.mul_assoc, g.val.inv_val, Matrix.one_mul, Matrix.mul_one] at h2
      exact h2.symm
    change (g.val.val * t.val.val) * g.val.inv = Matrix.diagonal (fun i => (d (σ⁻¹ i)).val)
    rw [hg, hd, hginv]
    have hmid : Matrix.diagonal (fun i => (e i).val) * Matrix.diagonal (fun i => (d i).val) *
        Matrix.diagonal (fun i => ((e i)⁻¹ : Kˣ).val) = Matrix.diagonal (fun i => (d i).val) := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext i
      rw [Units.val_inv_eq_inv_val, mul_comm (e i).val, mul_assoc,
        mul_inv_cancel₀ (e i).ne_zero, mul_one]
    have hconj : ((glPermUnit K σ).val * Matrix.diagonal (fun i => (e i).val) *
        Matrix.diagonal (fun i => (d i).val)) *
        (Matrix.diagonal (fun i => ((e i)⁻¹ : Kˣ).val) * (glPermUnit K σ)⁻¹.val) =
        (glPermUnit K σ).val * Matrix.diagonal (fun i => (d i).val) * (glPermUnit K σ)⁻¹.val := by
      calc
        ((glPermUnit K σ).val * Matrix.diagonal (fun i => (e i).val) *
            Matrix.diagonal (fun i => (d i).val)) *
            (Matrix.diagonal (fun i => ((e i)⁻¹ : Kˣ).val) * (glPermUnit K σ)⁻¹.val)
            = (glPermUnit K σ).val *
                (Matrix.diagonal (fun i => (e i).val) * Matrix.diagonal (fun i => (d i).val) *
                  Matrix.diagonal (fun i => ((e i)⁻¹ : Kˣ).val)) * (glPermUnit K σ)⁻¹.val := by
              simp only [Matrix.mul_assoc]
        _ = (glPermUnit K σ).val * Matrix.diagonal (fun i => (d i).val) *
              (glPermUnit K σ)⁻¹.val := by rw [hmid]
    rw [hconj]
    ext i j
    rw [glPermUnit_conj_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    have h1 : σ⁻¹ i = σ⁻¹ j ↔ i = j := σ.symm.injective.eq_iff
    simp only [h1]

private lemma glPermUnit_mem_monomial {n : ℕ} (K : Type u) [Field K] (π : Equiv.Perm (Fin n)) :
    glPermUnit K π ∈ glMonomialSubgroup n K :=
  ⟨π, fun _ => 1, by
    have : Matrix.diagonal (fun _ : Fin n => ((1 : Kˣ) : K)) = 1 := Matrix.diagonal_one
    rw [this, Matrix.mul_one]⟩

private def monomialPermHom (n : ℕ) (K : Type u) [Field K] [DecidableEq K] :
    glMonomialSubgroup n K →* Equiv.Perm (Fin n) :=
  have hex_row : ∀ (g : glMonomialSubgroup n K) (j : Fin n),
      ∃ i : Fin n, g.val.val i j ≠ 0 := by
    intro g j
    obtain ⟨σ, d, hg⟩ := g.property
    refine ⟨σ j, ?_⟩
    rw [hg, glPermUnit_mul_diagonal_apply]
    simp only [↓reduceIte]
    exact (d j).ne_zero
  have hex_col : ∀ (g : glMonomialSubgroup n K) (i : Fin n),
      ∃ j : Fin n, g.val.val i j ≠ 0 := by
    intro g i
    obtain ⟨σ, d, hg⟩ := g.property
    refine ⟨σ⁻¹ i, ?_⟩
    rw [hg, glPermUnit_mul_diagonal_apply, perm_apply_inv_self]
    simp only [↓reduceIte]
    exact (d (σ⁻¹ i)).ne_zero
  have hrow_eq : ∀ (g : glMonomialSubgroup n K) (σ : Equiv.Perm (Fin n)) (d : Fin n → Kˣ),
      g.val.val = (glPermUnit K σ).val * Matrix.diagonal (fun k => (d k).val) →
      ∀ j : Fin n, Fin.find (fun i : Fin n => g.val.val i j ≠ 0) (hex_row g j) = σ j := by
    intro g σ d hg j
    set r := Fin.find (fun i : Fin n => g.val.val i j ≠ 0) (hex_row g j)
    have hspec : g.val.val r j ≠ 0 := Fin.find_spec (hex_row g j)
    rw [hg, glPermUnit_mul_diagonal_apply] at hspec
    by_contra hne
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hspec
    exact hspec rfl
  have hcol_eq : ∀ (g : glMonomialSubgroup n K) (σ : Equiv.Perm (Fin n)) (d : Fin n → Kˣ),
      g.val.val = (glPermUnit K σ).val * Matrix.diagonal (fun k => (d k).val) →
      ∀ i : Fin n, Fin.find (fun j : Fin n => g.val.val i j ≠ 0) (hex_col g i) = σ⁻¹ i := by
    intro g σ d hg i
    set c := Fin.find (fun j : Fin n => g.val.val i j ≠ 0) (hex_col g i)
    have hspec : g.val.val i c ≠ 0 := Fin.find_spec (hex_col g i)
    rw [hg, glPermUnit_mul_diagonal_apply] at hspec
    by_contra hne
    have hne' : i ≠ σ c := fun h => hne (by rw [h]; exact (perm_inv_apply_self σ c).symm)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne')] at hspec
    exact hspec rfl
  { toFun := fun g =>
      { toFun := fun j => Fin.find (fun i : Fin n => g.val.val i j ≠ 0) (hex_row g j)
        invFun := fun i => Fin.find (fun j : Fin n => g.val.val i j ≠ 0) (hex_col g i)
        left_inv := fun j => by
          dsimp only
          obtain ⟨σ, d, hg⟩ := g.property
          rw [hrow_eq g σ d hg j, hcol_eq g σ d hg (σ j)]
          exact perm_inv_apply_self σ j
        right_inv := fun i => by
          dsimp only
          obtain ⟨σ, d, hg⟩ := g.property
          rw [hcol_eq g σ d hg i, hrow_eq g σ d hg (σ⁻¹ i)]
          exact perm_apply_inv_self σ i }
    map_one' := by
      apply Equiv.ext; intro j
      exact hrow_eq 1 1 (fun _ => 1) (by
        rw [glPermUnit_one, Units.val_one, Matrix.one_mul]
        exact Matrix.diagonal_one.symm) j
    map_mul' := fun a b => by
      obtain ⟨σ, d, ha⟩ := a.property
      obtain ⟨τ, e, hb⟩ := b.property
      have hab : (a * b).val.val = (glPermUnit K (σ * τ)).val *
          Matrix.diagonal (fun j => (d (τ j) * e j).val) := by
        change a.val.val * b.val.val = _
        rw [ha, hb]
        ext i j
        rw [Matrix.mul_apply, glPermUnit_mul_diagonal_apply]
        simp_rw [glPermUnit_mul_diagonal_apply]
        rw [Finset.sum_eq_single (τ j)]
        · simp only [↓reduceIte, Equiv.Perm.mul_apply, Units.val_mul]
          by_cases hi : i = σ (τ j) <;> simp only [hi, ↓reduceIte, zero_mul]
        · intro k _ hk; simp only [hk, ↓reduceIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      apply Equiv.ext; intro j
      dsimp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk]
      rw [hrow_eq (a * b) (σ * τ) (fun k => d (τ k) * e k) hab j,
        hrow_eq b τ e hb j, hrow_eq a σ d ha (τ j)]
      rfl }

private lemma monomialPermHom_eq_of_decomp {n : ℕ} {K : Type u} [Field K] [DecidableEq K]
    (g : glMonomialSubgroup n K) (σ : Equiv.Perm (Fin n)) (d : Fin n → Kˣ)
    (hg : g.val.val = (glPermUnit K σ).val * Matrix.diagonal (fun i => (d i).val)) :
    monomialPermHom n K g = σ := by
  apply Equiv.ext; intro j
  have hspec : g.val.val (monomialPermHom n K g j) j ≠ 0 := by
    unfold monomialPermHom
    dsimp only [MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk]
    exact Fin.find_spec (p := fun i : Fin n => g.val.val i j ≠ 0) _
  rw [hg, glPermUnit_mul_diagonal_apply] at hspec
  by_contra hne
  rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hspec
  exact hspec rfl

/-- Canonical computable Weyl group isomorphism `N_n(K) ⧸ (B_n(K) ⊓ N_n(K)) ≃* Perm (Fin n)`. -/
def glWeylMulEquiv (n : ℕ) (K : Type u) [Field K] [DecidableEq K] :
    TitsWeylGroup (glBorelSubgroup n K) (glMonomialSubgroup n K) ≃* Equiv.Perm (Fin n) :=
  let toHom : TitsWeylGroup (glBorelSubgroup n K) (glMonomialSubgroup n K) →* Equiv.Perm (Fin n) :=
    QuotientGroup.lift ((glBorelSubgroup n K).subgroupOf (glMonomialSubgroup n K))
      (monomialPermHom n K)
      (by
        intro g hg
        obtain ⟨d, hd⟩ := (mem_glTorus_iff g).mp hg
        exact monomialPermHom_eq_of_decomp g 1 d (by
          rw [glPermUnit_one, Units.val_one, Matrix.one_mul]; exact hd))
  { toFun := toHom
    invFun := fun π => QuotientGroup.mk ⟨glPermUnit K π, glPermUnit_mem_monomial K π⟩
    left_inv := fun q => by
      induction q using Quotient.ind with
      | _ g =>
        obtain ⟨σ, d, hg⟩ := g.property
        have hto : toHom (QuotientGroup.mk g) = σ := monomialPermHom_eq_of_decomp g σ d hg
        rw [hto, QuotientGroup.eq]
        rw [mem_glTorus_iff]
        refine ⟨d, ?_⟩
        change (glPermUnit K σ)⁻¹.val * g.val.val = Matrix.diagonal (fun i => (d i).val)
        rw [hg, ← Matrix.mul_assoc]
        have h1 : (glPermUnit K σ)⁻¹.val * (glPermUnit K σ).val = 1 := (glPermUnit K σ).inv_val
        rw [h1, Matrix.one_mul]
    right_inv := fun π =>
      monomialPermHom_eq_of_decomp ⟨glPermUnit K π, glPermUnit_mem_monomial K π⟩ π (fun _ => 1)
        (by
          have : Matrix.diagonal (fun _ : Fin n => ((1 : Kˣ) : K)) = 1 := Matrix.diagonal_one
          rw [this, Matrix.mul_one])
    map_mul' := toHom.map_mul }

/-- Coxeter simple reflections in `TitsWeylGroup` of `GL_n(K)`: adjacent transpositions. -/
@[expose] def glSimpleReflSet (n : ℕ) (K : Type u) [Field K] :
    Set (TitsWeylGroup (glBorelSubgroup n K) (glMonomialSubgroup n K)) :=
  {s | ∃ (i : ℕ) (hi : i + 1 < n)
    (h : glPermUnit K (Equiv.swap ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩) ∈
      glMonomialSubgroup n K),
    s = QuotientGroup.mk
      ⟨glPermUnit K (Equiv.swap ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩), h⟩}

/-- Explicit concrete Bruhat cell `B_n(K) * P_π * B_n(K)` in `GL_n(K)`. -/
@[expose] def glBruhatCell {n : ℕ} (K : Type u) [Field K] (π : Equiv.Perm (Fin n)) :
    Set (Matrix.GeneralLinearGroup (Fin n) K) :=
  {g | ∃ b₁ ∈ glBorelSubgroup n K, ∃ b₂ ∈ glBorelSubgroup n K,
    g = b₁ * glPermUnit K π * b₂}

/-- Schubert-reduced unit upper-triangular matrix predicate for `π`. -/
@[expose] def IsSchubertUnitUpper {n : ℕ} {K : Type u} [Field K] (π : Equiv.Perm (Fin n))
    (u : Matrix.GeneralLinearGroup (Fin n) K) : Prop :=
  (∀ i : Fin n, u.val i i = 1) ∧
    (∀ i j : Fin n, j < i → u.val i j = 0) ∧
    ∀ i j : Fin n, i < j → π⁻¹ i < π⁻¹ j → u.val i j = 0

/-- Computable Bruhat inversion count `|{(i, j) | i < j ∧ π j < π i}|` of `π : Perm (Fin n)`. -/
@[expose] def bruhatInvCount {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter
    fun p => p.fst < p.snd ∧ π p.snd < π p.fst).card

/-- Explicit computable `Fintype` instance on `glBorelSubgroup n F`. -/
instance instFintypeGlBorelSubgroup (n : ℕ) (F : Type u) [Field F] [Fintype F] [DecidableEq F] :
    Fintype (glBorelSubgroup n F) :=
  Fintype.ofEquiv ((Fin n → {x : F // x ≠ 0}) × ({p : Fin n × Fin n // p.fst < p.snd} → F))
    { toFun := fun p =>
        let M : Matrix (Fin n) (Fin n) F := Matrix.of fun i j =>
          if i = j then (p.fst i).val
          else if h : i < j then p.snd ⟨(i, j), h⟩ else 0
        ⟨{ val := M
           inv := M.det⁻¹ • M.adjugate
           val_inv := by
             have htri : ∀ a b : Fin n, b < a → M a b = 0 := fun a b hba => by
               simp only [M, Matrix.of_apply, ne_of_gt hba, ↓reduceIte,
                 dite_eq_right_of_eq_false (eq_false (not_lt_of_gt hba))]
             have hdet : M.det ≠ 0 := by
               rw [Matrix.det_of_isUpperTriangular (fun a b hab => htri a b hab)]
               exact Finset.prod_ne_zero_iff.mpr fun i _ => by
                 simp only [M, Matrix.of_apply, ↓reduceIte]; exact (p.fst i).property
             rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul]
           inv_val := by
             have htri : ∀ a b : Fin n, b < a → M a b = 0 := fun a b hba => by
               simp only [M, Matrix.of_apply, ne_of_gt hba, ↓reduceIte,
                 dite_eq_right_of_eq_false (eq_false (not_lt_of_gt hba))]
             have hdet : M.det ≠ 0 := by
               rw [Matrix.det_of_isUpperTriangular (fun a b hab => htri a b hab)]
               exact Finset.prod_ne_zero_iff.mpr fun i _ => by
                 simp only [M, Matrix.of_apply, ↓reduceIte]; exact (p.fst i).property
             rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul] },
         by
           intro a b hba
           simp only [M, Matrix.of_apply, ne_of_gt hba, ↓reduceIte,
             dite_eq_right_of_eq_false (eq_false (not_lt_of_gt hba))]⟩
      invFun := fun g =>
        (fun i => ⟨g.val.val i i, by exact glBorel_diag_ne_zero g.property i⟩,
         fun p => g.val.val p.val.fst p.val.snd)
      left_inv := fun p => by
        refine Prod.ext (funext fun i => Subtype.ext ?_) (funext fun x => ?_)
        · simp only [Matrix.of_apply, ↓reduceIte]
        · simp only [Matrix.of_apply, ne_of_lt x.property, ↓reduceIte, x.property, ↓reduceDIte]
      right_inv := fun g => by
        apply Subtype.ext; apply Units.ext; ext i j
        simp only [Matrix.of_apply]
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · simp only [ne_of_lt hlt, ↓reduceIte, hlt, ↓reduceDIte]
        · simp only [↓reduceIte]
        · simp only [ne_of_gt hgt, ↓reduceIte,
            dite_eq_right_of_eq_false (eq_false (not_lt_of_gt hgt)), g.property i j hgt] }

/-- Explicit computable `Fintype` instance on each Bruhat cell `{g // g ∈ glBruhatCell F π}`. -/
instance instFintypeGlBruhatCell {n : ℕ} (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (π : Equiv.Perm (Fin n)) : Fintype {g : Matrix.GeneralLinearGroup (Fin n) F //
      g ∈ glBruhatCell F π} :=
  letI : DecidableEq (Matrix.GeneralLinearGroup (Fin n) F) :=
    fun a b => decidable_of_iff (a.val = b.val) Units.ext_iff.symm
  Fintype.ofFinset
    ((Finset.univ : Finset (glBorelSubgroup n F × glBorelSubgroup n F)).image
      fun p => p.fst.val * glPermUnit F π * p.snd.val)
    (by
      intro g
      rw [Finset.mem_image]
      constructor
      · rintro ⟨p, _, rfl⟩
        exact ⟨p.fst.val, p.fst.property, p.snd.val, p.snd.property, rfl⟩
      · rintro ⟨b₁, hb₁, b₂, hb₂, rfl⟩
        exact ⟨(⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩), Finset.mem_univ _, rfl⟩)

private def glTransvecUnit {n : ℕ} {K : Type u} [CommRing K]
    (i j : Fin n) (hij : i ≠ j) (c : K) : Matrix.GeneralLinearGroup (Fin n) K where
  val := Matrix.transvection i j c
  inv := Matrix.transvection i j (-c)
  val_inv := by rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel,
    Matrix.transvection_zero]
  inv_val := by rw [Matrix.transvection_mul_transvection_same i j hij, neg_add_cancel,
    Matrix.transvection_zero]

private lemma glTransvecUnit_mem_borel {n : ℕ} {K : Type u} [Field K]
    {i j : Fin n} (hij : i < j) (c : K) :
    glTransvecUnit i j (ne_of_lt hij) c ∈ glBorelSubgroup n K := by
  intro a b hba
  change (1 + Matrix.single i j c) a b = 0
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, ne_of_gt hba, ↓reduceIte,
    zero_add]
  have hne : ¬ (i = a ∧ j = b) := by rintro ⟨rfl, rfl⟩; exact lt_asymm hij hba
  simp only [hne, ↓reduceIte]

private lemma glPermUnit_conj_transvec {n : ℕ} {K : Type u} [CommRing K]
    (π : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) (c : K) :
    glPermUnit K π * glTransvecUnit i j hij c * (glPermUnit K π)⁻¹ =
      glTransvecUnit (π i) (π j) (fun h => hij (π.injective h)) c := by
  apply Units.ext; ext a b
  change ((glPermUnit K π).val * Matrix.transvection i j c * (glPermUnit K π)⁻¹.val) a b =
    Matrix.transvection (π i) (π j) c a b
  rw [glPermUnit_conj_apply]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  have h1 : π⁻¹ a = π⁻¹ b ↔ a = b := π.symm.injective.eq_iff
  have h2 : i = π⁻¹ a ↔ π i = a := ⟨fun h => by rw [h, perm_apply_inv_self],
    fun h => by rw [← h, perm_inv_apply_self]⟩
  have h3 : j = π⁻¹ b ↔ π j = b := ⟨fun h => by rw [h, perm_apply_inv_self],
    fun h => by rw [← h, perm_inv_apply_self]⟩
  simp only [h1, h2, h3]

private lemma gl_exists_bruhat {n : ℕ} {K : Type u} [Field K]
    (g : Matrix.GeneralLinearGroup (Fin n) K) :
    ∃ (π : Equiv.Perm (Fin n)) (b₁ b₂ : Matrix.GeneralLinearGroup (Fin n) K),
      b₁ ∈ glBorelSubgroup n K ∧ b₂ ∈ glBorelSubgroup n K ∧ g = b₁ * glPermUnit K π * b₂ := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ n), ∃ (b₁ b₂ : Matrix.GeneralLinearGroup (Fin n) K),
      b₁ ∈ glBorelSubgroup n K ∧ b₂ ∈ glBorelSubgroup n K ∧
      ∃ (f : Fin k ↪ Fin n),
        ∀ (c : Fin k),
          (∀ r : Fin n, (b₁.val * g.val * b₂.val) r ⟨c.val, by omega⟩ =
            if r = f c then 1 else 0) ∧
          (∀ j : Fin n, (b₁.val * g.val * b₂.val) (f c) j =
            if j.val = c.val then 1 else 0) by
    obtain ⟨b₁, b₂, hb₁, hb₂, f, hf⟩ := h n le_rfl
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩)
    refine ⟨π, b₁⁻¹, b₂⁻¹, (glBorelSubgroup n K).inv_mem hb₁, (glBorelSubgroup n K).inv_mem hb₂, ?_⟩
    have hprod : b₁ * g * b₂ = glPermUnit K π := by
      apply Units.ext; ext r j
      have hc := (hf j).left r
      change (b₁.val * g.val * b₂.val) r j = if r = f j then 1 else 0
      exact hc
    rw [← hprod]
    simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one]
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨1, 1, (glBorelSubgroup n K).one_mem, (glBorelSubgroup n K).one_mem,
      ⟨Fin.elim0, fun a => Fin.elim0 a⟩, fun c => Fin.elim0 c⟩
  | succ k ih =>
    intro hkn
    obtain ⟨b₁, b₂, hb₁, hb₂, f, hf⟩ := ih (Nat.le_of_succ_le hkn)
    set M := b₁ * g * b₂
    let colk : Fin n := ⟨k, by omega⟩
    have hcol_ne : ∃ r : Fin n, M.val r colk ≠ 0 := by
      by_contra hall
      push Not at hall
      have hdet0 : M.val.det = 0 := Matrix.det_eq_zero_of_column_eq_zero colk hall
      exact ((Matrix.isUnit_iff_isUnit_det M.val).mp M.isUnit).ne_zero hdet0
    let _ : DecidablePred (fun r : Fin n => M.val r colk ≠ 0) := Classical.decPred _
    let S_nz : Finset (Fin n) := Finset.univ.filter fun r : Fin n => M.val r colk ≠ 0
    have hSnz : S_nz.Nonempty := by
      obtain ⟨r, hr⟩ := hcol_ne
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
    let r₀ : Fin n := S_nz.max' hSnz
    have hr₀_ne : M.val r₀ colk ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S_nz hSnz)).right
    have hr₀_max : ∀ r : Fin n, r₀ < r → M.val r colk = 0 := by
      intro r hgt
      by_contra hne
      have hle : r ≤ r₀ :=
        Finset.le_max' S_nz r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
      exact not_lt.mpr hle hgt
    have hr₀_fresh : ∀ c : Fin k, f c ≠ r₀ := by
      intro c heq
      have h0 := (hf c).right colk
      rw [heq] at h0
      have hne : colk.val ≠ c.val := by dsimp only [colk]; omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at h0
      exact hr₀_ne h0
    let dFun : Fin n → K := fun j => if j = colk then (M.val r₀ colk)⁻¹ else 1
    let D : Matrix.GeneralLinearGroup (Fin n) K :=
      { val := Matrix.diagonal dFun
        inv := Matrix.diagonal fun j => if j = colk then M.val r₀ colk else 1
        val_inv := by
          rw [Matrix.diagonal_mul_diagonal]; ext a b
          simp only [Matrix.diagonal_apply, Matrix.one_apply, dFun]
          split_ifs <;> first | exact inv_mul_cancel₀ hr₀_ne | exact mul_one 1 | rfl
        inv_val := by
          rw [Matrix.diagonal_mul_diagonal]; ext a b
          simp only [Matrix.diagonal_apply, Matrix.one_apply, dFun]
          split_ifs <;> first | exact mul_inv_cancel₀ hr₀_ne | exact mul_one 1 | rfl }
    have hD_B : D ∈ glBorelSubgroup n K := fun a b hba =>
      Matrix.diagonal_apply_ne dFun (ne_of_gt hba)
    set M₁ := M * D
    have hM₁_apply : ∀ a b : Fin n, M₁.val a b =
        if b = colk then M.val a colk * (M.val r₀ colk)⁻¹ else M.val a b := by
      intro a b
      change (M.val * Matrix.diagonal dFun) a b = _
      rw [Matrix.mul_diagonal]
      by_cases hb : b = colk
      · subst hb; simp only [dFun, ↓reduceIte]
      · simp only [dFun, hb, ↓reduceIte, mul_one]
    have hM₁_r0k : M₁.val r₀ colk = 1 := by
      rw [hM₁_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_inv_cancel₀ hr₀_ne]
    let E_L : Matrix.GeneralLinearGroup (Fin n) K :=
      { val := Matrix.of fun a b =>
          if a = b then 1 else if a < r₀ ∧ b = r₀ then -M₁.val a colk else 0
        inv := Matrix.of fun a b =>
          if a = b then 1 else if a < r₀ ∧ b = r₀ then M₁.val a colk else 0
        val_inv := by
          ext a b
          simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
          by_cases ha : a < r₀
          · have har : a ≠ r₀ := ne_of_lt ha
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨har.symm, Finset.mem_univ r₀⟩)]
            have hrest : ∑ l ∈ (Finset.univ.erase a).erase r₀,
                (if a = l then 1 else if a < r₀ ∧ l = r₀ then -M₁.val a colk else 0) *
                (if l = b then 1 else if l < r₀ ∧ b = r₀ then M₁.val l colk else 0) = 0 := by
              refine Finset.sum_eq_zero fun l hl => ?_
              have hlr : l ≠ r₀ := (Finset.mem_erase.mp hl).left
              have hla : l ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).right).left
              simp only [hla.symm, hlr, and_false, ↓reduceIte, zero_mul]
            rw [hrest, add_zero]
            by_cases hb : b = r₀
            · subst hb; simp only [ha, har, ↓reduceIte, and_self, one_mul, mul_one, add_neg_cancel]
            · simp only [ha, har, hb, Ne.symm hb, and_self, and_false, ↓reduceIte, one_mul,
                mul_zero, add_zero]
          · rw [Finset.sum_eq_single a]
            · simp only [ha, false_and, ↓reduceIte, one_mul]
            · intro l _ hla; simp only [hla.symm, ha, false_and, ↓reduceIte, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
        inv_val := by
          ext a b
          simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
          by_cases ha : a < r₀
          · have har : a ≠ r₀ := ne_of_lt ha
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨har.symm, Finset.mem_univ r₀⟩)]
            have hrest : ∑ l ∈ (Finset.univ.erase a).erase r₀,
                (if a = l then 1 else if a < r₀ ∧ l = r₀ then M₁.val a colk else 0) *
                (if l = b then 1 else if l < r₀ ∧ b = r₀ then -M₁.val l colk else 0) = 0 := by
              refine Finset.sum_eq_zero fun l hl => ?_
              have hlr : l ≠ r₀ := (Finset.mem_erase.mp hl).left
              have hla : l ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).right).left
              simp only [hla.symm, hlr, and_false, ↓reduceIte, zero_mul]
            rw [hrest, add_zero]
            by_cases hb : b = r₀
            · subst hb; simp only [ha, har, ↓reduceIte, and_self, one_mul, mul_one, neg_add_cancel]
            · simp only [ha, har, hb, Ne.symm hb, and_self, and_false, ↓reduceIte, one_mul,
                mul_zero, add_zero]
          · rw [Finset.sum_eq_single a]
            · simp only [ha, false_and, ↓reduceIte, one_mul]
            · intro l _ hla; simp only [hla.symm, ha, false_and, ↓reduceIte, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h }
    have hEL_B : E_L ∈ glBorelSubgroup n K := by
      intro a b hba
      simp only [E_L, Matrix.of_apply, ne_of_gt hba, ↓reduceIte]
      have hnot : ¬ (a < r₀ ∧ b = r₀) := by rintro ⟨h1, rfl⟩; exact lt_asymm h1 hba
      simp only [hnot, ↓reduceIte]
    set M₂ := E_L * M₁
    have hM₂_apply : ∀ a b : Fin n, M₂.val a b =
        if a < r₀ then M₁.val a b - M₁.val a colk * M₁.val r₀ b else M₁.val a b := by
      intro a b
      change (E_L.val * M₁.val) a b = _
      rw [Matrix.mul_apply]
      by_cases ha : a < r₀
      · have har : a ≠ r₀ := ne_of_lt ha
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨har.symm, Finset.mem_univ r₀⟩)]
        have hrest : ∑ l ∈ (Finset.univ.erase a).erase r₀, E_L.val a l * M₁.val l b = 0 := by
          refine Finset.sum_eq_zero fun l hl => ?_
          have hlr : l ≠ r₀ := (Finset.mem_erase.mp hl).left
          have hla : l ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).right).left
          simp only [E_L, Matrix.of_apply, hla.symm, hlr, and_false, ↓reduceIte, zero_mul]
        rw [hrest, add_zero]
        simp only [E_L, Matrix.of_apply, ha, har, ↓reduceIte, and_self, one_mul, neg_mul,
          sub_eq_add_neg]
      · rw [Finset.sum_eq_single a]
        · simp only [E_L, Matrix.of_apply, ha, ↓reduceIte, one_mul]
        · intro l _ hla; simp only [E_L, Matrix.of_apply, hla.symm, ha, false_and, ↓reduceIte,
            zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hM₂_colk : ∀ r : Fin n, M₂.val r colk = if r = r₀ then 1 else 0 := by
      intro r
      rw [hM₂_apply]
      by_cases hr : r < r₀
      · simp only [hr, ne_of_lt hr, ↓reduceIte, hM₁_r0k, mul_one, sub_self]
      · by_cases hreq : r = r₀
        · subst hreq; simp only [hr, ↓reduceIte, hM₁_r0k]
        · have hgt : r₀ < r := lt_of_le_of_ne (not_lt.mp hr) (Ne.symm hreq)
          simp only [hr, hreq, ↓reduceIte, hM₁_apply, hr₀_max r hgt, zero_mul]
    let E_R : Matrix.GeneralLinearGroup (Fin n) K :=
      { val := Matrix.of fun a b =>
          if a = b then 1 else if a = colk ∧ colk < b then -M₂.val r₀ b else 0
        inv := Matrix.of fun a b =>
          if a = b then 1 else if a = colk ∧ colk < b then M₂.val r₀ b else 0
        val_inv := by
          ext a b
          simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
          by_cases ha : a = colk
          · subst ha
            by_cases hb : colk < b
            · have hne : colk ≠ b := ne_of_lt hb
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ colk),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩)]
              have hrest : ∑ l ∈ (Finset.univ.erase colk).erase b,
                  (if colk = l then 1 else if colk = colk ∧ colk < l then -M₂.val r₀ l else 0) *
                  (if l = b then 1 else if l = colk ∧ colk < b then M₂.val r₀ b else 0) = 0 := by
                refine Finset.sum_eq_zero fun l hl => ?_
                have hlb : l ≠ b := (Finset.mem_erase.mp hl).left
                have hlk : l ≠ colk := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).right).left
                simp only [hlb, hlk, false_and, ↓reduceIte, mul_zero]
              rw [hrest, add_zero]
              simp only [hb, hne, ↓reduceIte, and_self, one_mul, mul_one, add_neg_cancel]
            · rw [Finset.sum_eq_single colk]
              · simp only [hb, and_false, ↓reduceIte, one_mul]
              · intro l _ hlk
                have hlb : ¬ (l = b ∧ colk < l) := by rintro ⟨rfl, h⟩; exact hb h
                by_cases hl : colk < l
                · have hne : l ≠ b := fun h => hb (h ▸ hl)
                  simp only [hne, hlk, false_and, ↓reduceIte, mul_zero]
                · simp only [hlk.symm, hl, and_false, ↓reduceIte, zero_mul]
              · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_single a]
            · simp only [ha, false_and, ↓reduceIte, one_mul]
            · intro l _ hla; simp only [hla.symm, ha, false_and, ↓reduceIte, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
        inv_val := by
          ext a b
          simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
          by_cases ha : a = colk
          · subst ha
            by_cases hb : colk < b
            · have hne : colk ≠ b := ne_of_lt hb
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ colk),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩)]
              have hrest : ∑ l ∈ (Finset.univ.erase colk).erase b,
                  (if colk = l then 1 else if colk = colk ∧ colk < l then M₂.val r₀ l else 0) *
                  (if l = b then 1 else if l = colk ∧ colk < b then -M₂.val r₀ b else 0) = 0 := by
                refine Finset.sum_eq_zero fun l hl => ?_
                have hlb : l ≠ b := (Finset.mem_erase.mp hl).left
                have hlk : l ≠ colk := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).right).left
                simp only [hlb, hlk, false_and, ↓reduceIte, mul_zero]
              rw [hrest, add_zero]
              simp only [hb, hne, ↓reduceIte, and_self, one_mul, mul_one, neg_add_cancel]
            · rw [Finset.sum_eq_single colk]
              · simp only [hb, and_false, ↓reduceIte, one_mul]
              · intro l _ hlk
                by_cases hl : colk < l
                · have hne : l ≠ b := fun h => hb (h ▸ hl)
                  simp only [hne, hlk, false_and, ↓reduceIte, mul_zero]
                · simp only [hlk.symm, hl, and_false, ↓reduceIte, zero_mul]
              · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_single a]
            · simp only [ha, false_and, ↓reduceIte, one_mul]
            · intro l _ hla; simp only [hla.symm, ha, false_and, ↓reduceIte, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h }
    have hER_B : E_R ∈ glBorelSubgroup n K := by
      intro a b hba
      simp only [E_R, Matrix.of_apply, ne_of_gt hba, ↓reduceIte]
      have hnot : ¬ (a = colk ∧ colk < b) := by rintro ⟨rfl, h1⟩; exact lt_asymm h1 hba
      simp only [hnot, ↓reduceIte]
    set M₃ := M₂ * E_R
    have hM₃_apply : ∀ a b : Fin n, M₃.val a b =
        if colk < b then M₂.val a b - M₂.val a colk * M₂.val r₀ b else M₂.val a b := by
      intro a b
      change (M₂.val * E_R.val) a b = _
      rw [Matrix.mul_apply]
      by_cases hb : colk < b
      · have hne : colk ≠ b := ne_of_lt hb
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ colk⟩)]
        have hrest : ∑ l ∈ (Finset.univ.erase b).erase colk, M₂.val a l * E_R.val l b = 0 := by
          refine Finset.sum_eq_zero fun l hl => ?_
          have hlk : l ≠ colk := (Finset.mem_erase.mp hl).left
          have hlb : l ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).right).left
          simp only [E_R, Matrix.of_apply, hlb, hlk, false_and, ↓reduceIte, mul_zero]
        rw [hrest, add_zero]
        simp only [E_R, Matrix.of_apply, hb, hne, ↓reduceIte, and_self, mul_one, mul_neg,
          sub_eq_add_neg]
      · rw [Finset.sum_eq_single b]
        · simp only [E_R, Matrix.of_apply, hb, ↓reduceIte, mul_one]
        · intro l _ hlb; simp only [E_R, Matrix.of_apply, hlb, hb, and_false, ↓reduceIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
    let f' : Fin (k + 1) ↪ Fin n :=
      { toFun := fun c => if hc : c.val < k then f ⟨c.val, hc⟩ else r₀
        inj' := by
          intro a b hab
          by_cases ha : a.val < k <;> by_cases hb : b.val < k
          · simp only [ha, hb, ↓reduceDIte] at hab
            exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) (f.injective hab))
          · simp only [ha, hb, ↓reduceDIte] at hab
            exact absurd hab (hr₀_fresh ⟨a.val, ha⟩)
          · simp only [ha, hb, ↓reduceDIte] at hab
            exact absurd hab.symm (hr₀_fresh ⟨b.val, hb⟩)
          · exact Fin.ext (by omega) }
    refine ⟨E_L * b₁, b₂ * D * E_R, (glBorelSubgroup n K).mul_mem hEL_B hb₁,
      (glBorelSubgroup n K).mul_mem ((glBorelSubgroup n K).mul_mem hb₂ hD_B) hER_B, f', ?_⟩
    have hM₃_eq : (E_L * b₁).val * g.val * (b₂ * D * E_R).val = M₃.val := by
      simp only [M₃, M₂, M₁, M, Units.val_mul, Matrix.mul_assoc]
    rw [hM₃_eq]
    intro c
    by_cases hc : c.val < k
    · have hfc : f' c = f ⟨c.val, hc⟩ := by
        change (if hc' : c.val < k then f ⟨c.val, hc'⟩ else r₀) = f ⟨c.val, hc⟩
        simp only [hc, ↓reduceDIte]
      have hck : (⟨c.val, by omega⟩ : Fin n) ≠ colk :=
        fin_ne_of_val_ne (by dsimp only [colk]; omega)
      have hck_lt : ¬ colk < ⟨c.val, by omega⟩ := by
        simp only [Fin.lt_def, colk]; omega
      have hM₁_c : ∀ r : Fin n,
          M₁.val r ⟨c.val, by omega⟩ = if r = f ⟨c.val, hc⟩ then 1 else 0 := by
        intro r; rw [hM₁_apply, ite_eq_right_of_eq_false _ _ (eq_false hck)]
        exact (hf ⟨c.val, hc⟩).left r
      have hM₁_r0c : M₁.val r₀ ⟨c.val, by omega⟩ = 0 := by
        rw [hM₁_c]; exact ite_eq_right_of_eq_false _ _ (eq_false (hr₀_fresh ⟨c.val, hc⟩).symm)
      have hM₁_fck : M₁.val (f ⟨c.val, hc⟩) colk = 0 := by
        rw [hM₁_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        have h0 : M.val (f ⟨c.val, hc⟩) colk = if colk.val = c.val then 1 else 0 :=
          (hf ⟨c.val, hc⟩).right colk
        have hne : colk.val ≠ c.val := by dsimp only [colk]; omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at h0
        rw [h0, zero_mul]
      rw [hfc]
      constructor
      · intro r
        rw [hM₃_apply, ite_eq_right_of_eq_false _ _ (eq_false hck_lt), hM₂_apply]
        by_cases hr : r < r₀
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hr), hM₁_r0c, mul_zero, sub_zero, hM₁_c]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hr), hM₁_c]
      · intro j
        rw [hM₃_apply, hM₂_apply]
        have hM₂_fc : ∀ x : Fin n,
            M₂.val (f ⟨c.val, hc⟩) x = M₁.val (f ⟨c.val, hc⟩) x := fun x => by
          rw [hM₂_apply]
          by_cases hlt : f ⟨c.val, hc⟩ < r₀
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), hM₁_fck, zero_mul, sub_zero]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
        have hM₂_fck : M₂.val (f ⟨c.val, hc⟩) colk = 0 := by rw [hM₂_fc, hM₁_fck]
        by_cases hjb : colk < j
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hjb), hM₂_fck, zero_mul, sub_zero, ← hM₂_apply,
            hM₂_fc, hM₁_apply, ite_eq_right_of_eq_false _ _ (eq_false (ne_of_gt hjb))]
          exact (hf ⟨c.val, hc⟩).right j
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hjb), ← hM₂_apply, hM₂_fc]
          by_cases hjk : j = colk
          · subst hjk; rw [hM₁_fck]
            have hne : colk.val ≠ c.val := by dsimp only [colk]; omega
            exact (ite_eq_right_of_eq_false _ _ (eq_false hne)).symm
          · rw [hM₁_apply, ite_eq_right_of_eq_false _ _ (eq_false hjk)]
            exact (hf ⟨c.val, hc⟩).right j
    · have hck_val : c.val = k := by omega
      have hfc : f' c = r₀ := by
        change (if hc' : c.val < k then f ⟨c.val, hc'⟩ else r₀) = r₀
        simp only [hc, ↓reduceDIte]
      have hceq : (⟨c.val, by omega⟩ : Fin n) = colk := Fin.ext hck_val
      rw [hfc, hceq]
      constructor
      · intro r
        rw [hM₃_apply, ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl colk)), hM₂_colk]
      · intro j
        rw [hM₃_apply]
        by_cases hjb : colk < j
        · have hne : j.val ≠ c.val := by
            have : k < j.val := hjb; omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true hjb), hM₂_colk r₀,
            ite_eq_left_of_eq_true _ _ (eq_true rfl), one_mul, sub_self,
            ite_eq_right_of_eq_false _ _ (eq_false hne)]
        · by_cases hjk : j = colk
          · subst hjk
            rw [ite_eq_right_of_eq_false _ _ (eq_false hjb), hM₂_colk r₀,
              ite_eq_left_of_eq_true _ _ (eq_true rfl),
              ite_eq_left_of_eq_true _ _ (eq_true hck_val.symm)]
          · have hjlt : j.val < k := by
              have hne : j.val ≠ k := fun h => hjk (Fin.ext h)
              have hle : j.val ≤ k := not_lt.mp hjb
              omega
            have hM₁_r0j : M₁.val r₀ j = 0 := by
              rw [hM₁_apply, ite_eq_right_of_eq_false _ _ (eq_false hjk)]
              have h0 := (hf ⟨j.val, hjlt⟩).left r₀
              rw [ite_eq_right_of_eq_false _ _ (eq_false (hr₀_fresh ⟨j.val, hjlt⟩).symm)] at h0
              exact h0
            rw [ite_eq_right_of_eq_false _ _ (eq_false hjb), hM₂_apply,
              ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl r₀)), hM₁_r0j]
            have hne : j.val ≠ c.val := by omega
            exact (ite_eq_right_of_eq_false _ _ (eq_false hne)).symm

private lemma gl_adj_swaps_generate (n : ℕ) :
    Subgroup.closure {s : Equiv.Perm (Fin n) | ∃ (i : ℕ) (hi : i + 1 < n),
      s = Equiv.swap ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩} = ⊤ := by
  set T := Subgroup.closure {s : Equiv.Perm (Fin n) | ∃ (i : ℕ) (hi : i + 1 < n),
    s = Equiv.swap ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩}
  have hlt_swap : ∀ d : ℕ, ∀ (a b : Fin n), a.val + d + 1 = b.val →
      Equiv.swap a b ∈ T := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have ha1 : a.val + 1 < n := by omega
      have hb : b = ⟨a.val + 1, ha1⟩ := Fin.ext (by dsimp only; omega)
      rw [hb]
      exact Subgroup.subset_closure ⟨a.val, ha1, rfl⟩
    | succ d ih =>
      intro a b hab
      have hm_lt : a.val + d + 1 < n := by omega
      let m : Fin n := ⟨a.val + d + 1, hm_lt⟩
      have h1 : Equiv.swap a m ∈ T := ih a m rfl
      have h2 : Equiv.swap m b ∈ T := by
        have hb : b = ⟨m.val + 1, by dsimp only [m]; omega⟩ := Fin.ext (by dsimp only [m]; omega)
        rw [hb]
        exact Subgroup.subset_closure ⟨m.val, by dsimp only [m]; omega, rfl⟩
      have hconj : Equiv.swap m b * Equiv.swap a m * Equiv.swap m b = Equiv.swap a b := by
        ext x
        have ham : a ≠ m := fun h => by have := congrArg Fin.val h; dsimp only [m] at this; omega
        have hab' : a ≠ b := fun h => by have := congrArg Fin.val h; omega
        have hmb : m ≠ b := fun h => by have := congrArg Fin.val h; dsimp only [m] at this; omega
        simp only [Equiv.Perm.mul_apply]
        by_cases hxa : x = a
        · subst hxa
          rw [Equiv.swap_apply_of_ne_of_ne ham hab', Equiv.swap_apply_left, Equiv.swap_apply_left,
            Equiv.swap_apply_left]
        · by_cases hxb : x = b
          · subst hxb
            rw [Equiv.swap_apply_right, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne ham hab', Equiv.swap_apply_right]
          · by_cases hxm : x = m
            · subst hxm
              rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab'.symm hmb.symm,
                Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ham.symm hmb]
            · rw [Equiv.swap_apply_of_ne_of_ne hxm hxb, Equiv.swap_apply_of_ne_of_ne hxa hxm,
                Equiv.swap_apply_of_ne_of_ne hxm hxb, Equiv.swap_apply_of_ne_of_ne hxa hxb]
      rw [← hconj]
      exact T.mul_mem (T.mul_mem h2 h1) h2
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
  rintro _ ⟨a, b, hab, rfl⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hlt_swap (b.val - a.val - 1) a b (by omega)
  · rw [Equiv.swap_comm]; exact hlt_swap (a.val - b.val - 1) b a (by omega)

private lemma gl_isTitsBNPair (n : ℕ) (K : Type u) [Field K] :
    IsTitsBNPair (glBorelSubgroup n K) (glMonomialSubgroup n K) (glSimpleReflSet n K) := by
  set B := glBorelSubgroup n K
  set N := glMonomialSubgroup n K
  have hS_sq : ∀ s ∈ glSimpleReflSet n K, s ^ 2 = 1 := by
    rintro _ ⟨i, hi, h, rfl⟩
    rw [sq, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
    rw [mem_glTorus_iff]
    refine ⟨fun _ => 1, ?_⟩
    change (glPermUnit K _ * glPermUnit K _).val = Matrix.diagonal (fun _ => (1 : K))
    rw [← glPermUnit_mul, Equiv.swap_mul_self, glPermUnit_one, Units.val_one, Matrix.diagonal_one]
  refine ⟨?_, ?_, hS_sq, ?_, ?_⟩
  · rw [eq_top_iff]
    intro g _
    obtain ⟨π, b₁, b₂, hb₁, hb₂, rfl⟩ := gl_exists_bruhat g
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mem_sup_left hb₁)
      (Subgroup.mem_sup_right (glPermUnit_mem_monomial K π))) (Subgroup.mem_sup_left hb₂)
  · rw [eq_top_iff]
    intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨σ, d, hg⟩ := g.property
    have hσ_mem : σ ∈ Subgroup.closure {s : Equiv.Perm (Fin n) | ∃ (i : ℕ) (hi : i + 1 < n),
        s = Equiv.swap ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩} := by
      rw [gl_adj_swaps_generate]; trivial
    have hq_eq : (QuotientGroup.mk g : TitsWeylGroup B N) =
        QuotientGroup.mk ⟨glPermUnit K σ, glPermUnit_mem_monomial K σ⟩ := by
      rw [QuotientGroup.eq, mem_glTorus_iff]
      refine ⟨fun k => (d k)⁻¹, ?_⟩
      change (g.val⁻¹ * glPermUnit K σ).val = Matrix.diagonal (fun k => ((d k)⁻¹ : Kˣ).val)
      have hmul : g.val.val * Matrix.diagonal (fun k => ((d k)⁻¹ : Kˣ).val) =
          (glPermUnit K σ).val := by
        rw [hg, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
        have h1 : Matrix.diagonal (fun i => (d i).val * ((d i)⁻¹ : Kˣ).val) = 1 := by
          have : (fun i : Fin n => (d i).val * ((d i)⁻¹ : Kˣ).val) = fun _ => 1 := funext fun i =>
            Units.mul_inv (d i)
          rw [this, Matrix.diagonal_one]
        rw [h1, Matrix.mul_one]
      have h2 := congrArg (g.val.inv * ·) hmul
      rw [← Matrix.mul_assoc, g.val.inv_val, Matrix.one_mul] at h2
      exact h2.symm
    rw [hq_eq]
    refine Subgroup.closure_induction
      (p := fun π _ => (QuotientGroup.mk ⟨glPermUnit K π, glPermUnit_mem_monomial K π⟩ :
        TitsWeylGroup B N) ∈ Subgroup.closure (glSimpleReflSet n K)) ?_ ?_ ?_ ?_ hσ_mem
    · rintro _ ⟨i, hi, rfl⟩
      exact Subgroup.subset_closure ⟨i, hi, glPermUnit_mem_monomial K _, rfl⟩
    · have h1 : (⟨glPermUnit K 1, glPermUnit_mem_monomial K 1⟩ : N) = 1 :=
        Subtype.ext (glPermUnit_one K)
      rw [h1, QuotientGroup.mk_one]; exact Subgroup.one_mem _
    · intro π₁ π₂ _ _ h1 h2
      have hm : (⟨glPermUnit K (π₁ * π₂), glPermUnit_mem_monomial K (π₁ * π₂)⟩ : N) =
          ⟨glPermUnit K π₁, glPermUnit_mem_monomial K π₁⟩ *
          ⟨glPermUnit K π₂, glPermUnit_mem_monomial K π₂⟩ := Subtype.ext (glPermUnit_mul K π₁ π₂)
      rw [hm, QuotientGroup.mk_mul]; exact Subgroup.mul_mem _ h1 h2
    · intro π _ h1
      have hi : (⟨glPermUnit K π⁻¹, glPermUnit_mem_monomial K π⁻¹⟩ : N) =
          (⟨glPermUnit K π, glPermUnit_mem_monomial K π⟩ : N)⁻¹ := Subtype.ext (glPermUnit_inv K π)
      rw [hi, QuotientGroup.mk_inv]; exact Subgroup.inv_mem _ h1
  · rintro _ ⟨i, hi, hs_mem, rfl⟩ w ns nw b hns hnw
    let idx0 : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩
    let idx1 : Fin n := ⟨i + 1, hi⟩
    have h01 : idx0 < idx1 := by simp only [Fin.lt_def, idx0, idx1]; omega
    let sPerm : Equiv.Perm (Fin n) := Equiv.swap idx0 idx1
    obtain ⟨σ, d, hnw_eq⟩ := nw.property
    have hns_rel : (⟨glPermUnit K sPerm, hs_mem⟩ : N)⁻¹ * ns ∈ B.subgroupOf N :=
      QuotientGroup.eq.mp hns.symm
    let b_s : B := ⟨(⟨glPermUnit K sPerm, hs_mem⟩ : N)⁻¹ * ns, hns_rel⟩
    have hns_eq : ns.val = glPermUnit K sPerm * b_s.val := by
      simp only [b_s, Subgroup.coe_inv, mul_inv_cancel_left]
    let dUnit : Matrix.GeneralLinearGroup (Fin n) K :=
      { val := Matrix.diagonal (fun k => (d k).val)
        inv := Matrix.diagonal (fun k => ((d k)⁻¹ : Kˣ).val)
        val_inv := by
          rw [Matrix.diagonal_mul_diagonal]
          have : (fun k => (d k).val * ((d k)⁻¹ : Kˣ).val) = fun _ => 1 :=
            funext fun k => Units.mul_inv (d k)
          rw [this, Matrix.diagonal_one]
        inv_val := by
          rw [Matrix.diagonal_mul_diagonal]
          have : (fun k => ((d k)⁻¹ : Kˣ).val * (d k).val) = fun _ => 1 :=
            funext fun k => Units.inv_mul (d k)
          rw [this, Matrix.diagonal_one] }
    have hdUnit_B : dUnit ∈ B := fun a b hba => Matrix.diagonal_apply_ne _ (ne_of_gt hba)
    have hnw_unit : nw.val = glPermUnit K σ * dUnit := Units.ext hnw_eq
    let b' : B := b_s * b
    let c : K := (b'.val.val idx0 idx0)⁻¹ * b'.val.val idx0 idx1
    let trNeg : Matrix.GeneralLinearGroup (Fin n) K := glTransvecUnit idx0 idx1 (ne_of_lt h01) (-c)
    let trPos : Matrix.GeneralLinearGroup (Fin n) K := glTransvecUnit idx0 idx1 (ne_of_lt h01) c
    have htrNeg_B : trNeg ∈ B := glTransvecUnit_mem_borel h01 (-c)
    have htrPos_B : trPos ∈ B := glTransvecUnit_mem_borel h01 c
    let b0 : Matrix.GeneralLinearGroup (Fin n) K := b'.val * trNeg
    have hb0_B : b0 ∈ B := B.mul_mem b'.property htrNeg_B
    have hb0_01 : b0.val idx0 idx1 = 0 := by
      change (b'.val.val * Matrix.transvection idx0 idx1 (-c)) idx0 idx1 = 0
      rw [Matrix.mul_transvection_apply_same]
      have hdiag0 : b'.val.val idx0 idx0 ≠ 0 := glBorel_diag_ne_zero b'.property idx0
      simp only [c]
      rw [neg_mul, mul_comm _ (b'.val.val idx0 idx0), ← mul_assoc, mul_inv_cancel₀ hdiag0,
        one_mul, add_neg_cancel]
    have hconj_b0 : glPermUnit K sPerm * b0 * (glPermUnit K sPerm)⁻¹ ∈ B := by
      intro a b_idx hba
      change ((glPermUnit K sPerm).val * b0.val * (glPermUnit K sPerm)⁻¹.val) a b_idx = 0
      rw [glPermUnit_conj_apply]
      have hsinv : sPerm⁻¹ = sPerm := Equiv.swap_inv idx0 idx1
      rw [hsinv]
      by_cases hpair : a = idx1 ∧ b_idx = idx0
      · rcases hpair with ⟨rfl, rfl⟩
        rw [Equiv.swap_apply_right, Equiv.swap_apply_left]; exact hb0_01
      · have hlt : sPerm b_idx < sPerm a := by
          have hba' : b_idx.val < a.val := hba
          by_cases ha0 : a = idx0
          · subst ha0
            have hb_ne0 : b_idx ≠ idx0 := ne_of_lt hba
            have hb_ne1 : b_idx ≠ idx1 := ne_of_lt (lt_trans hba h01)
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb_ne0 hb_ne1]
            exact lt_trans hba h01
          · by_cases ha1 : a = idx1
            · subst ha1
              have hb_ne0 : b_idx ≠ idx0 := fun h => hpair ⟨rfl, h⟩
              have hb_ne1 : b_idx ≠ idx1 := ne_of_lt hba
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb_ne0 hb_ne1]
              have : b_idx.val ≠ i := fun h => hb_ne0 (Fin.ext h)
              simp only [Fin.lt_def, idx0, idx1] at hba' ⊢; omega
            · rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1]
              by_cases hb0 : b_idx = idx0
              · subst hb0; rw [Equiv.swap_apply_left]
                have : a.val ≠ i + 1 := fun h => ha1 (Fin.ext h)
                simp only [Fin.lt_def, idx0, idx1] at hba' ⊢; omega
              · by_cases hb1 : b_idx = idx1
                · subst hb1; rw [Equiv.swap_apply_right]
                  exact lt_trans h01 hba
                · rw [Equiv.swap_apply_of_ne_of_ne hb0 hb1]; exact hba
        exact hb0_B (sPerm a) (sPerm b_idx) hlt
    have hb'_eq : b'.val = b0 * trPos := by
      simp only [b0, trNeg, trPos, mul_assoc]
      have h1 : glTransvecUnit idx0 idx1 (ne_of_lt h01) (-c) *
          glTransvecUnit idx0 idx1 (ne_of_lt h01) c = 1 := by
        apply Units.ext
        change Matrix.transvection idx0 idx1 (-c) * Matrix.transvection idx0 idx1 c = 1
        rw [Matrix.transvection_mul_transvection_same idx0 idx1 (ne_of_lt h01), neg_add_cancel,
          Matrix.transvection_zero]
      rw [h1, mul_one]
    have hfactor : ns.val * b.val * nw.val =
        (glPermUnit K sPerm * b0 * (glPermUnit K sPerm)⁻¹) *
        (glPermUnit K sPerm * trPos * glPermUnit K σ) * dUnit := by
      rw [hns_eq, hnw_unit]
      have hbb : b_s.val * b.val = b'.val := rfl
      calc
        glPermUnit K sPerm * b_s.val * b.val * (glPermUnit K σ * dUnit)
            = glPermUnit K sPerm * (b_s.val * b.val) * glPermUnit K σ * dUnit := by
              simp only [mul_assoc]
        _ = glPermUnit K sPerm * (b0 * trPos) * glPermUnit K σ * dUnit := by rw [hbb, hb'_eq]
        _ = (glPermUnit K sPerm * b0 * (glPermUnit K sPerm)⁻¹) *
            (glPermUnit K sPerm * trPos * glPermUnit K σ) * dUnit := by
              simp only [mul_assoc, inv_mul_cancel_left]
    rw [hfactor]
    have hnw_mk : (QuotientGroup.mk ⟨glPermUnit K σ, glPermUnit_mem_monomial K σ⟩ :
        TitsWeylGroup B N) = w := by
      rw [← hnw, QuotientGroup.eq, mem_glTorus_iff]
      refine ⟨d, ?_⟩
      change (glPermUnit K σ).inv * nw.val.val = Matrix.diagonal (fun k => (d k).val)
      rw [hnw_eq, ← Matrix.mul_assoc, (glPermUnit K σ).inv_val, Matrix.one_mul]
    have hsw_mk : (QuotientGroup.mk ⟨glPermUnit K (sPerm * σ),
        glPermUnit_mem_monomial K (sPerm * σ)⟩ : TitsWeylGroup B N) =
        QuotientGroup.mk ⟨glPermUnit K sPerm, hs_mem⟩ * w := by
      rw [← hnw_mk, ← QuotientGroup.mk_mul]
      congr 1; exact Subtype.ext (glPermUnit_mul K sPerm σ)
    by_cases hlt_σ : σ⁻¹ idx0 < σ⁻¹ idx1
    · right
      have htr_conj : (glPermUnit K σ)⁻¹ * trPos * glPermUnit K σ ∈ B := by
        rw [← glPermUnit_inv, ← inv_inv (glPermUnit K σ), ← glPermUnit_inv]
        simpa only [trPos, glPermUnit_conj_transvec, inv_inv] using
          glTransvecUnit_mem_borel hlt_σ c
      refine bruhat_mul_B_right ⟨dUnit, hdUnit_B⟩ (bruhat_mul_B_left ⟨_, hconj_b0⟩ ?_)
      have heq : glPermUnit K sPerm * trPos * glPermUnit K σ =
          glPermUnit K (sPerm * σ) * ((glPermUnit K σ)⁻¹ * trPos * glPermUnit K σ) := by
        rw [glPermUnit_mul]; simp only [mul_assoc, mul_inv_cancel_left]
      rw [heq]
      exact bruhat_mul_B_right ⟨_, htr_conj⟩ (hsw_mk ▸ bruhat_mem_of_rep ⟨glPermUnit K (sPerm * σ),
        glPermUnit_mem_monomial K (sPerm * σ)⟩)
    · by_cases hc0 : c = 0
      · right
        have htr1 : trPos = 1 := by
          apply Units.ext; change Matrix.transvection idx0 idx1 c = 1
          rw [hc0, Matrix.transvection_zero]
        rw [htr1, mul_one, ← glPermUnit_mul]
        exact bruhat_mul_B_right ⟨dUnit, hdUnit_B⟩ (bruhat_mul_B_left ⟨_, hconj_b0⟩
          (hsw_mk ▸ bruhat_mem_of_rep ⟨glPermUnit K (sPerm * σ),
            glPermUnit_mem_monomial K (sPerm * σ)⟩))
      · left
        have hgt_σ : σ⁻¹ idx1 < σ⁻¹ idx0 :=
          lt_of_le_of_ne (not_lt.mp hlt_σ) (fun h => ne_of_lt h01 (σ.symm.injective h.symm))
        let trL : Matrix.GeneralLinearGroup (Fin n) K :=
          glTransvecUnit idx0 idx1 (ne_of_lt h01) c⁻¹
        let d2 : Matrix.GeneralLinearGroup (Fin n) K :=
          { val := Matrix.diagonal fun k =>
              if k = idx0 then -c⁻¹ else if k = idx1 then c else 1
            inv := Matrix.diagonal fun k =>
              if k = idx0 then -c else if k = idx1 then c⁻¹ else 1
            val_inv := by
              rw [Matrix.diagonal_mul_diagonal]; ext a b
              simp only [Matrix.diagonal_apply, Matrix.one_apply]
              split_ifs <;> first | (rw [neg_mul, mul_neg, neg_neg]; exact inv_mul_cancel₀ hc0) |
                exact mul_inv_cancel₀ hc0 | exact mul_one 1 | rfl
            inv_val := by
              rw [Matrix.diagonal_mul_diagonal]; ext a b
              simp only [Matrix.diagonal_apply, Matrix.one_apply]
              split_ifs <;> first | (rw [neg_mul, mul_neg, neg_neg]; exact mul_inv_cancel₀ hc0) |
                exact inv_mul_cancel₀ hc0 | exact mul_one 1 | rfl }
        let trR : Matrix.GeneralLinearGroup (Fin n) K :=
          glTransvecUnit idx1 idx0 (ne_of_gt h01) c⁻¹
        have htrL_B : trL ∈ B := glTransvecUnit_mem_borel h01 c⁻¹
        have hd2_B : d2 ∈ B := fun a b hba => Matrix.diagonal_apply_ne _ (ne_of_gt hba)
        have h2x2 : glPermUnit K sPerm * trPos = trL * d2 * trR := by
          apply Units.ext; ext a b
          change ((glPermUnit K sPerm).val * Matrix.transvection idx0 idx1 c) a b =
            (Matrix.transvection idx0 idx1 c⁻¹ * d2.val * Matrix.transvection idx1 idx0 c⁻¹) a b
          have hL : ((glPermUnit K sPerm).val * Matrix.transvection idx0 idx1 c) a b =
              if a = idx0 then if b = idx1 then 1 else 0
              else if a = idx1 then if b = idx0 then 1 else if b = idx1 then c else 0
              else if a = b then 1 else 0 := by
            rw [Matrix.mul_apply, Finset.sum_eq_single (sPerm a)]
            · have h1 : sPerm (sPerm a) = a := Equiv.swap_apply_self idx0 idx1 a
              simp only [glPermUnit, permMatrixUnit, Matrix.of_apply, h1, ↓reduceIte, one_mul,
                Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
              by_cases ha0 : a = idx0
              · subst ha0
                simp only [sPerm, Equiv.swap_apply_left, ne_of_lt h01, false_and, ↓reduceIte,
                  add_zero]
                by_cases hb1 : b = idx1
                · subst hb1; simp only [↓reduceIte]
                · simp only [hb1, Ne.symm hb1, ↓reduceIte]
              · by_cases ha1 : a = idx1
                · subst ha1
                  simp only [sPerm, Equiv.swap_apply_right, ha0, ↓reduceIte, true_and]
                  by_cases hb0 : b = idx0
                  · subst hb0; simp only [ne_of_gt h01, ↓reduceIte, add_zero]
                  · by_cases hb1 : b = idx1
                    · subst hb1; simp only [ne_of_lt h01, ne_of_gt h01, ↓reduceIte, zero_add]
                    · simp only [hb0, Ne.symm hb0, hb1, Ne.symm hb1, ↓reduceIte, add_zero]
                · rw [Equiv.swap_apply_of_ne_of_ne ha0 ha1]
                  simp only [ha0, ha1, Ne.symm ha0, false_and, ↓reduceIte, add_zero]
            · intro k _ hk
              have hne : a ≠ sPerm k := fun h =>
                hk (by rw [h]; exact (Equiv.swap_apply_self _ _ k).symm)
              simp only [glPermUnit, permMatrixUnit, Matrix.of_apply, hne, ↓reduceIte, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hR : (Matrix.transvection idx0 idx1 c⁻¹ * d2.val * Matrix.transvection idx1 idx0 c⁻¹)
              a b =
              if a = idx0 then if b = idx1 then 1 else 0
              else if a = idx1 then if b = idx0 then 1 else if b = idx1 then c else 0
              else if a = b then 1 else 0 := by
            have hstep : ∀ x y : Fin n, (Matrix.transvection idx0 idx1 c⁻¹ * d2.val) x y =
                if x = idx0 ∧ y = idx0 then -c⁻¹
                else if x = idx0 ∧ y = idx1 then 1
                else if x = idx1 ∧ y = idx1 then c
                else if x = y ∧ x ≠ idx0 ∧ x ≠ idx1 then 1 else 0 := by
              intro x y
              rw [Matrix.mul_diagonal]
              simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
                Matrix.single_apply]
              by_cases hx0 : x = idx0
              · subst hx0
                by_cases hy0 : y = idx0
                · subst hy0; simp only [ne_of_gt h01, ↓reduceIte, and_self, and_false, add_zero,
                    one_mul]
                · by_cases hy1 : y = idx1
                  · subst hy1; simp only [ne_of_lt h01, ne_of_gt h01, ↓reduceIte, and_self,
                      and_false, zero_add, inv_mul_cancel₀ hc0]
                  · simp only [hy0, Ne.symm hy0, hy1, Ne.symm hy1, and_false, false_and, ↓reduceIte,
                      add_zero, zero_mul]
              · by_cases hx1 : x = idx1
                · subst hx1
                  by_cases hy1 : y = idx1
                  · subst hy1; simp only [ne_of_lt h01, ne_of_gt h01, ↓reduceIte, and_self,
                      false_and, add_zero, one_mul]
                  · simp only [hx0, hy1, Ne.symm hy1, false_and, and_false, ↓reduceIte,
                      add_zero, zero_mul]
                · simp only [hx0, hx1, Ne.symm hx0, false_and, ↓reduceIte, add_zero]
                  by_cases hxy : x = y
                  · subst hxy; simp only [hx0, hx1, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
                      mul_one]
                  · simp only [hxy, false_and, ↓reduceIte, zero_mul]
            by_cases hb0 : b = idx0
            · subst hb0
              rw [Matrix.mul_transvection_apply_same, hstep a idx0, hstep a idx1]
              by_cases ha0 : a = idx0
              · subst ha0; simp only [ne_of_lt h01, ne_of_gt h01, ↓reduceIte, and_self, and_false,
                  mul_one, neg_add_cancel]
              · by_cases ha1 : a = idx1
                · subst ha1; simp only [ne_of_lt h01, ne_of_gt h01, ↓reduceIte, and_self, false_and,
                    and_false, zero_add, inv_mul_cancel₀ hc0]
                · simp only [ha0, ha1, ne_of_lt h01, false_and, and_false, ↓reduceIte, mul_zero,
                    add_zero]
            · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hb0, hstep a b]
              by_cases ha0 : a = idx0
              · subst ha0
                by_cases hb1 : b = idx1
                · subst hb1; simp only [ne_of_gt h01, ↓reduceIte, and_self, and_false]
                · simp only [hb0, hb1, ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte]
              · by_cases ha1 : a = idx1
                · subst ha1
                  by_cases hb1 : b = idx1
                  · subst hb1; simp only [ne_of_gt h01, ↓reduceIte, and_self, false_and]
                  · simp only [hb0, hb1, ha0, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
                · simp only [ha0, ha1, ne_eq, not_false_eq_true, and_self, and_true, false_and,
                    ↓reduceIte]
          rw [hL, hR]
        have htrR_conj : (glPermUnit K σ)⁻¹ * trR * glPermUnit K σ ∈ B := by
          rw [← glPermUnit_inv, ← inv_inv (glPermUnit K σ), ← glPermUnit_inv]
          simpa only [trR, glPermUnit_conj_transvec, inv_inv] using
            glTransvecUnit_mem_borel hgt_σ c⁻¹
        have heq : glPermUnit K sPerm * trPos * glPermUnit K σ =
            (trL * d2) * glPermUnit K σ * ((glPermUnit K σ)⁻¹ * trR * glPermUnit K σ) := by
          rw [h2x2]; simp only [mul_assoc, mul_inv_cancel_left]
        rw [heq]
        refine bruhat_mul_B_right ⟨dUnit, hdUnit_B⟩ (bruhat_mul_B_left ⟨_, hconj_b0⟩ ?_)
        exact bruhat_mul_B_right ⟨_, htrR_conj⟩
          (bruhat_mul_B_left ⟨trL * d2, B.mul_mem htrL_B hd2_B⟩
            (hnw_mk ▸ bruhat_mem_of_rep ⟨glPermUnit K σ, glPermUnit_mem_monomial K σ⟩))
  · rintro _ ⟨i, hi, hs_mem, rfl⟩ ns hns hconj
    let idx0 : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩
    let idx1 : Fin n := ⟨i + 1, hi⟩
    have h01 : idx0 < idx1 := by simp only [Fin.lt_def, idx0, idx1]; omega
    let sPerm : Equiv.Perm (Fin n) := Equiv.swap idx0 idx1
    have hns_rel : (⟨glPermUnit K sPerm, hs_mem⟩ : N)⁻¹ * ns ∈ B.subgroupOf N :=
      QuotientGroup.eq.mp hns.symm
    let b_s : B := ⟨(⟨glPermUnit K sPerm, hs_mem⟩ : N)⁻¹ * ns, hns_rel⟩
    have hns_eq : ns.val = glPermUnit K sPerm * b_s.val := by
      simp only [b_s, Subgroup.coe_inv, mul_inv_cancel_left]
    let t01 : B := ⟨glTransvecUnit idx0 idx1 (ne_of_lt h01) 1, glTransvecUnit_mem_borel h01 1⟩
    let b_test : B := b_s⁻¹ * t01 * b_s
    have hmem : ns.val * b_test.val * ns.val⁻¹ ∈ B := hconj b_test
    have heq : ns.val * b_test.val * ns.val⁻¹ =
        glPermUnit K sPerm * t01.val * (glPermUnit K sPerm)⁻¹ := by
      rw [hns_eq]
      simp only [b_test, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc,
        mul_inv_cancel_left]
    rw [heq, glPermUnit_conj_transvec] at hmem
    have h0 := hmem idx1 idx0 h01
    change (1 + Matrix.single (sPerm idx0) (sPerm idx1) (1 : K)) idx1 idx0 = 0 at h0
    simp only [sPerm, Equiv.swap_apply_left, Equiv.swap_apply_right, Matrix.add_apply,
      Matrix.one_apply_ne (ne_of_gt h01), Matrix.single_apply, and_self, ↓reduceIte, zero_add] at h0
    exact one_ne_zero h0

private lemma bruhatDoubleCoset_eq_glBruhatCell {n : ℕ} {K : Type u} [Field K]
    (π : Equiv.Perm (Fin n)) :
    bruhatDoubleCoset (glBorelSubgroup n K) (glMonomialSubgroup n K)
      (QuotientGroup.mk ⟨glPermUnit K π, glPermUnit_mem_monomial K π⟩) = glBruhatCell K π := by
  ext g
  constructor
  · rintro ⟨b₁, b₂, nw, hnw, rfl⟩
    have hrel : (⟨glPermUnit K π, glPermUnit_mem_monomial K π⟩ : glMonomialSubgroup n K)⁻¹ * nw ∈
        (glBorelSubgroup n K).subgroupOf (glMonomialSubgroup n K) :=
      QuotientGroup.eq.mp hnw.symm
    have hnw_eq : nw.val = glPermUnit K π *
        ((⟨glPermUnit K π, glPermUnit_mem_monomial K π⟩ : glMonomialSubgroup n K)⁻¹ * nw).val := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left]
    refine ⟨b₁.val, b₁.property,
      ((⟨glPermUnit K π, glPermUnit_mem_monomial K π⟩ : glMonomialSubgroup n K)⁻¹ * nw).val *
        b₂.val,
      (glBorelSubgroup n K).mul_mem hrel b₂.property, ?_⟩
    rw [hnw_eq]; simp only [mul_assoc]
  · rintro ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    exact ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩, ⟨glPermUnit K π, glPermUnit_mem_monomial K π⟩, rfl, rfl⟩

/-- `GL_n(K)` Weyl-group identification, Tits BN-pair, unique Bruhat cell, and `2 ^ (n - 1)`
standard parabolics. -/
theorem gl_isTitsBNPair_and_bruhat (n : ℕ) (K : Type u) [Field K] (hn : 1 ≤ n) :
    (∀ [DecidableEq K] (π : Equiv.Perm (Fin n))
        (hπ : glPermUnit K π ∈ glMonomialSubgroup n K),
      glWeylMulEquiv n K (QuotientGroup.mk ⟨glPermUnit K π, hπ⟩) = π) ∧
    IsTitsBNPair (glBorelSubgroup n K) (glMonomialSubgroup n K) (glSimpleReflSet n K) ∧
      (∀ g : Matrix.GeneralLinearGroup (Fin n) K, ∃! π : Equiv.Perm (Fin n),
        g ∈ glBruhatCell K π) ∧
      Nat.card {P : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) //
        glBorelSubgroup n K ≤ P} = 2 ^ (n - 1) := by
  have hpin : ∀ [DecidableEq K] (π : Equiv.Perm (Fin n))
      (hπ : glPermUnit K π ∈ glMonomialSubgroup n K),
      glWeylMulEquiv n K (QuotientGroup.mk ⟨glPermUnit K π, hπ⟩) = π := by
    intro _ π hπ
    exact monomialPermHom_eq_of_decomp ⟨glPermUnit K π, hπ⟩ π (fun _ => 1) (by
      have : Matrix.diagonal (fun _ : Fin n => ((1 : Kˣ) : K)) = 1 := Matrix.diagonal_one
      rw [this, Matrix.mul_one])
  have hBN := gl_isTitsBNPair n K
  have hperm_inj : ∀ π₁ π₂ : Equiv.Perm (Fin n),
      (QuotientGroup.mk ⟨glPermUnit K π₁, glPermUnit_mem_monomial K π₁⟩ :
        TitsWeylGroup (glBorelSubgroup n K) (glMonomialSubgroup n K)) =
      QuotientGroup.mk ⟨glPermUnit K π₂, glPermUnit_mem_monomial K π₂⟩ → π₁ = π₂ := by
    intro π₁ π₂ heq
    rw [QuotientGroup.eq, mem_glTorus_iff] at heq
    obtain ⟨d, hd⟩ := heq
    change (glPermUnit K π₁⁻¹ * glPermUnit K π₂).val = Matrix.diagonal (fun i => (d i).val) at hd
    rw [← glPermUnit_mul] at hd
    have hdiag : ∀ j : Fin n, (π₁⁻¹ * π₂) j = j := by
      intro j
      have hj := congrFun (congrFun hd ((π₁⁻¹ * π₂) j)) j
      simp only [glPermUnit, permMatrixUnit, Matrix.of_apply, ↓reduceIte,
        Matrix.diagonal_apply] at hj
      by_contra hne
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hj
      exact one_ne_zero hj
    exact inv_mul_eq_one.mp (Equiv.ext hdiag)
  have huniq : ∀ g : Matrix.GeneralLinearGroup (Fin n) K, ∃! π : Equiv.Perm (Fin n),
      g ∈ glBruhatCell K π := by
    intro g
    obtain ⟨π, b₁, b₂, hb₁, hb₂, rfl⟩ := gl_exists_bruhat g
    refine ⟨π, ⟨b₁, hb₁, b₂, hb₂, rfl⟩, fun σ hσ => ?_⟩
    have h1 : b₁ * glPermUnit K π * b₂ ∈
        bruhatDoubleCoset (glBorelSubgroup n K) (glMonomialSubgroup n K)
          (QuotientGroup.mk ⟨glPermUnit K π, glPermUnit_mem_monomial K π⟩) := by
      rw [bruhatDoubleCoset_eq_glBruhatCell]; exact ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    have h2 : b₁ * glPermUnit K π * b₂ ∈
        bruhatDoubleCoset (glBorelSubgroup n K) (glMonomialSubgroup n K)
          (QuotientGroup.mk ⟨glPermUnit K σ, glPermUnit_mem_monomial K σ⟩) := by
      rw [bruhatDoubleCoset_eq_glBruhatCell]; exact hσ
    exact hperm_inj σ π (tits_bruhat_eq_of_mem hBN h2 h1)
  have hcardP : Nat.card {P : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) //
      glBorelSubgroup n K ≤ P} = 2 ^ (n - 1) := by
    let eS : Fin (n - 1) → glSimpleReflSet n K := fun k =>
      ⟨QuotientGroup.mk ⟨glPermUnit K (Equiv.swap ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩),
        glPermUnit_mem_monomial K _⟩,
       ⟨k.val, by omega, glPermUnit_mem_monomial K _, rfl⟩⟩
    have heS_bij : Function.Bijective eS := by
      constructor
      · intro a b hab
        have hsw := hperm_inj _ _ (congrArg Subtype.val hab)
        by_contra hne
        have hne_v : a.val ≠ b.val := fun hv => hne (Fin.ext hv)
        rcases lt_or_gt_of_ne hne_v with hlt | hgt
        · have h := congrArg (fun p : Equiv.Perm (Fin n) => p ⟨a.val, by omega⟩) hsw
          have h1 : (⟨a.val, by omega⟩ : Fin n) ≠ ⟨b.val, by omega⟩ := fun heq =>
            hne_v (congrArg (Fin.val : Fin n → ℕ) heq)
          have h2 : (⟨a.val, by omega⟩ : Fin n) ≠ ⟨b.val + 1, by omega⟩ := fun heq => by
            have := congrArg (Fin.val : Fin n → ℕ) heq; dsimp only at this; omega
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1 h2] at h
          have := congrArg (Fin.val : Fin n → ℕ) h; dsimp only at this; omega
        · have h := congrArg (fun p : Equiv.Perm (Fin n) => p ⟨b.val, by omega⟩) hsw
          have h1 : (⟨b.val, by omega⟩ : Fin n) ≠ ⟨a.val, by omega⟩ := fun heq =>
            hne_v (congrArg (Fin.val : Fin n → ℕ) heq).symm
          have h2 : (⟨b.val, by omega⟩ : Fin n) ≠ ⟨a.val + 1, by omega⟩ := fun heq => by
            have := congrArg (Fin.val : Fin n → ℕ) heq; dsimp only at this; omega
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_left] at h
          have := congrArg (Fin.val : Fin n → ℕ) h; dsimp only at this; omega
      · rintro ⟨_, i, hi, h, rfl⟩
        exact ⟨⟨i, by omega⟩, Subtype.ext rfl⟩
    let _ : Fintype (glSimpleReflSet n K) :=
      Fintype.ofEquiv (Fin (n - 1)) (Equiv.ofBijective eS heS_bij)
    have hcardS : Fintype.card (glSimpleReflSet n K) = n - 1 := by
      rw [Fintype.card_congr (Equiv.ofBijective eS heS_bij).symm, Fintype.card_fin]
    have hP := (titsStandardParabolic_card_and_rigidity hBN).right.right.left
    rw [hP, hcardS]
  exact ⟨hpin, hBN, huniq, hcardP⟩

/-- Unique Schubert normal form `g = u * P_π * b` on `GL_n(K)` over any field `K`. -/
theorem gl_schubert_normal_form_existsUnique {n : ℕ} {K : Type u} [Field K]
    (g : Matrix.GeneralLinearGroup (Fin n) K) :
    ∃! t : Equiv.Perm (Fin n) ×
        Matrix.GeneralLinearGroup (Fin n) K × Matrix.GeneralLinearGroup (Fin n) K,
      let (π, u, b) := t
      IsSchubertUnitUpper π u ∧
      b ∈ glBorelSubgroup n K ∧
      g = u * glPermUnit K π * b := by
  have hex : ∃ (π : Equiv.Perm (Fin n)) (u b : Matrix.GeneralLinearGroup (Fin n) K),
      IsSchubertUnitUpper π u ∧ b ∈ glBorelSubgroup n K ∧ g = u * glPermUnit K π * b := by
    obtain ⟨π, b₁, b₂, hb₁, hb₂, rfl⟩ := gl_exists_bruhat g
    let D : Matrix.GeneralLinearGroup (Fin n) K :=
      { val := Matrix.diagonal fun i => b₁.val i i
        inv := Matrix.diagonal fun i => (b₁.val i i)⁻¹
        val_inv := by
          rw [Matrix.diagonal_mul_diagonal]; ext a b
          simp only [Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs
          · exact mul_inv_cancel₀ (glBorel_diag_ne_zero hb₁ a)
          · rfl
        inv_val := by
          rw [Matrix.diagonal_mul_diagonal]; ext a b
          simp only [Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs
          · exact inv_mul_cancel₀ (glBorel_diag_ne_zero hb₁ a)
          · rfl }
    have hD_B : D ∈ glBorelSubgroup n K := fun a b hba => Matrix.diagonal_apply_ne _ (ne_of_gt hba)
    have hDinv_B : D⁻¹ ∈ glBorelSubgroup n K := (glBorelSubgroup n K).inv_mem hD_B
    let u₀ : Matrix.GeneralLinearGroup (Fin n) K := b₁ * D⁻¹
    have hu₀_B : u₀ ∈ glBorelSubgroup n K := (glBorelSubgroup n K).mul_mem hb₁ hDinv_B
    have hu₀_diag : ∀ i : Fin n, u₀.val i i = 1 := by
      intro i
      change (b₁.val * Matrix.diagonal fun k => (b₁.val k k)⁻¹) i i = 1
      rw [Matrix.mul_diagonal, mul_inv_cancel₀ (glBorel_diag_ne_zero hb₁ i)]
    let b' : Matrix.GeneralLinearGroup (Fin n) K :=
      (glPermUnit K π)⁻¹ * D * glPermUnit K π * b₂
    have hb'_B : b' ∈ glBorelSubgroup n K := by
      have hconjD : (glPermUnit K π)⁻¹ * D * glPermUnit K π ∈ glBorelSubgroup n K := by
        intro a b hba
        change ((glPermUnit K π)⁻¹.val * D.val * (glPermUnit K π).val) a b = 0
        rw [← glPermUnit_inv, ← inv_inv (glPermUnit K π), ← glPermUnit_inv,
          glPermUnit_conj_apply, inv_inv]
        exact Matrix.diagonal_apply_ne _ (fun h => ne_of_gt hba (π.injective h))
      exact (glBorelSubgroup n K).mul_mem hconjD hb₂
    have hstep0 : b₁ * glPermUnit K π * b₂ = u₀ * glPermUnit K π * b' := by
      simp only [u₀, b', mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
    suffices hclean : ∀ (j : ℕ), j ≤ n →
        ∃ (u b : Matrix.GeneralLinearGroup (Fin n) K),
          (∀ i : Fin n, u.val i i = 1) ∧
          (∀ i r : Fin n, r < i → u.val i r = 0) ∧
          (∀ (r c : Fin n), c.val < j → r < c → π⁻¹ r < π⁻¹ c → u.val r c = 0) ∧
          b ∈ glBorelSubgroup n K ∧
          u₀ * glPermUnit K π * b' = u * glPermUnit K π * b by
      obtain ⟨u, b, hdiag, htri, hsch, hbB, heq⟩ := hclean n le_rfl
      refine ⟨π, u, b, ⟨hdiag, htri, fun r c hrc hπrc => hsch r c c.isLt hrc hπrc⟩, hbB,
        hstep0.trans heq⟩
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨u₀, b', hu₀_diag, hu₀_B, fun _ _ hc => absurd hc (Nat.not_lt_zero _), hb'_B, rfl⟩
    | succ j ih =>
      intro hjn
      obtain ⟨u, b, hdiag, htri, hsch, hbB, heq⟩ := ih (Nat.le_of_succ_le hjn)
      let colj : Fin n := ⟨j, by omega⟩
      suffices hcol : ∀ (d : ℕ), d ≤ j →
          ∃ (u' b' : Matrix.GeneralLinearGroup (Fin n) K),
            (∀ i : Fin n, u'.val i i = 1) ∧
            (∀ i r : Fin n, r < i → u'.val i r = 0) ∧
            (∀ (r c : Fin n), c.val < j → r < c → π⁻¹ r < π⁻¹ c → u'.val r c = 0) ∧
            (∀ r : Fin n, j - d ≤ r.val → r < colj → π⁻¹ r < π⁻¹ colj → u'.val r colj = 0) ∧
            b' ∈ glBorelSubgroup n K ∧
            u * glPermUnit K π * b = u' * glPermUnit K π * b' by
        obtain ⟨u', b', hd', ht', hs', hcj, hb', heq'⟩ := hcol j le_rfl
        refine ⟨u', b', hd', ht', fun r c hc hrc hπrc => ?_, hb', heq.trans heq'⟩
        by_cases hcj' : c.val < j
        · exact hs' r c hcj' hrc hπrc
        · have hceq : c = colj := Fin.ext (by dsimp only [colj]; omega)
          rw [hceq] at hrc hπrc ⊢
          exact hcj r (by omega) hrc hπrc
      intro d
      induction d with
      | zero =>
        intro _
        exact ⟨u, b, hdiag, htri, hsch, fun r hr hlt => by
          have : r.val < j := hlt; omega, hbB, rfl⟩
      | succ d ihd =>
        intro hdj
        obtain ⟨u₁, b₁, hd₁, ht₁, hs₁, hcj₁, hb₁, heq₁⟩ := ihd (Nat.le_of_succ_le hdj)
        let rowi : Fin n := ⟨j - (d + 1), by omega⟩
        have hij : rowi < colj := by simp only [Fin.lt_def, rowi, colj]; omega
        by_cases hπ : π⁻¹ rowi < π⁻¹ colj
        · let α : K := u₁.val rowi colj
          let tr : Matrix.GeneralLinearGroup (Fin n) K :=
            glTransvecUnit rowi colj (ne_of_lt hij) (-α)
          let trInv : Matrix.GeneralLinearGroup (Fin n) K :=
            glTransvecUnit rowi colj (ne_of_lt hij) α
          have htr_inv : tr * trInv = 1 := by
            apply Units.ext
            change Matrix.transvection rowi colj (-α) * Matrix.transvection rowi colj α = 1
            rw [Matrix.transvection_mul_transvection_same rowi colj (ne_of_lt hij),
              neg_add_cancel, Matrix.transvection_zero]
          have hconj_B : (glPermUnit K π)⁻¹ * trInv * glPermUnit K π ∈ glBorelSubgroup n K := by
            rw [← glPermUnit_inv, ← inv_inv (glPermUnit K π), ← glPermUnit_inv]
            simpa only [trInv, glPermUnit_conj_transvec, inv_inv] using
              glTransvecUnit_mem_borel hπ α
          refine ⟨u₁ * tr, (glPermUnit K π)⁻¹ * trInv * glPermUnit K π * b₁, ?_, ?_, ?_, ?_,
            (glBorelSubgroup n K).mul_mem hconj_B hb₁, ?_⟩
          · intro r
            change (u₁.val * Matrix.transvection rowi colj (-α)) r r = 1
            by_cases hr : r = colj
            · subst hr
              rw [Matrix.mul_transvection_apply_same, ht₁ colj rowi hij, mul_zero, add_zero, hd₁]
            · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hr, hd₁]
          · intro r c hcr
            change (u₁.val * Matrix.transvection rowi colj (-α)) r c = 0
            by_cases hc : c = colj
            · subst hc
              rw [Matrix.mul_transvection_apply_same, ht₁ r colj hcr,
                ht₁ r rowi (lt_trans hij hcr), mul_zero, add_zero]
            · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hc, ht₁ r c hcr]
          · intro r c hc hrc hπrc
            have hne : c ≠ colj := fin_ne_of_val_ne (by dsimp only [colj]; omega)
            change (u₁.val * Matrix.transvection rowi colj (-α)) r c = 0
            rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hne, hs₁ r c hc hrc hπrc]
          · intro r hr hrc hπrc
            change (u₁.val * Matrix.transvection rowi colj (-α)) r colj = 0
            rw [Matrix.mul_transvection_apply_same]
            by_cases hreq : r = rowi
            · subst hreq; rw [hd₁ rowi, mul_one]; exact add_neg_cancel α
            · have hgt : rowi < r := by
                have hne : r.val ≠ j - (d + 1) := fun h => hreq (Fin.ext h)
                simp only [Fin.lt_def, rowi]; omega
              rw [ht₁ r rowi hgt, mul_zero, add_zero]
              exact hcj₁ r (by have : rowi.val < r.val := hgt; dsimp only [rowi] at this; omega)
                hrc hπrc
          · rw [heq₁]
            calc
              u₁ * glPermUnit K π * b₁
                  = u₁ * (tr * trInv) * glPermUnit K π * b₁ := by rw [htr_inv, mul_one]
              _ = (u₁ * tr) * glPermUnit K π *
                    ((glPermUnit K π)⁻¹ * trInv * glPermUnit K π * b₁) := by
                  simp only [mul_assoc, mul_inv_cancel_left]
        · refine ⟨u₁, b₁, hd₁, ht₁, hs₁, fun r hr hrc hπrc => ?_, hb₁, heq₁⟩
          have hne : r ≠ rowi := fun h => hπ (h ▸ hπrc)
          have hgt : j - d ≤ r.val := by
            have : r.val ≠ j - (d + 1) := fun h => hne (Fin.ext h)
            omega
          exact hcj₁ r hgt hrc hπrc
  obtain ⟨π, u, b, hu, hb, hg⟩ := hex
  refine ⟨(π, u, b), ⟨hu, hb, hg⟩, ?_⟩
  rintro ⟨π₂, u₂, b₂⟩ ⟨hu₂, hb₂, hg₂⟩
  have hπ_eq : π₂ = π := by
    by_cases hn0 : n = 0
    · subst hn0; exact Subsingleton.elim π₂ π
    · have h1 : g ∈ glBruhatCell K π := ⟨u, hu.right.left, b, hb, hg⟩
      have h2 : g ∈ glBruhatCell K π₂ := ⟨u₂, hu₂.right.left, b₂, hb₂, hg₂⟩
      exact (gl_isTitsBNPair_and_bruhat n K (by omega)).right.right.left g |>.unique h2 h1
  rcases hπ_eq with rfl
  let w : Matrix.GeneralLinearGroup (Fin n) K := u₂⁻¹ * u
  have hw_eq : w = glPermUnit K π₂ * (b₂ * b⁻¹) * (glPermUnit K π₂)⁻¹ := by
    have h1 : u₂ * glPermUnit K π₂ * b₂ = u * glPermUnit K π₂ * b := hg₂.symm.trans hg
    have h2 : u₂⁻¹ * (u₂ * glPermUnit K π₂ * b₂) * b⁻¹ * (glPermUnit K π₂)⁻¹ =
        u₂⁻¹ * (u * glPermUnit K π₂ * b) * b⁻¹ * (glPermUnit K π₂)⁻¹ := by rw [h1]
    simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] at h2
    simpa only [mul_assoc] using h2.symm
  have hw_B : w ∈ glBorelSubgroup n K :=
    (glBorelSubgroup n K).mul_mem ((glBorelSubgroup n K).inv_mem hu₂.right.left) hu.right.left
  have hw_diag : ∀ i : Fin n, w.val i i = 1 := by
    intro i
    have h1 : (u₂.val * w.val) i i = u.val i i := by
      change (u₂ * (u₂⁻¹ * u)).val i i = u.val i i; simp only [mul_inv_cancel_left]
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at h1
    · rw [hu₂.left i, hu.left i, one_mul] at h1; exact h1
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hu₂.right.left i k hlt, zero_mul]
      · rw [hw_B k i hgt, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hw_zero_inv : ∀ i j : Fin n, π₂⁻¹ j < π₂⁻¹ i → w.val i j = 0 := by
    intro i j hinv
    rw [hw_eq]
    change ((glPermUnit K π₂).val * (b₂ * b⁻¹).val * (glPermUnit K π₂)⁻¹.val) i j = 0
    rw [glPermUnit_conj_apply]
    exact (glBorelSubgroup n K).mul_mem hb₂ ((glBorelSubgroup n K).inv_mem hb)
      (π₂⁻¹ i) (π₂⁻¹ j) hinv
  have hw_zero_upper : ∀ d : ℕ, ∀ i j : Fin n, i < j → j.val - i.val = d → w.val i j = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i j hij hd
      have hmul : (u₂.val * w.val) i j = u.val i j := by
        change (u₂ * (u₂⁻¹ * u)).val i j = u.val i j; simp only [mul_inv_cancel_left]
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ne_of_gt hij, Finset.mem_univ j⟩)] at hmul
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, u₂.val i k * w.val k j = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).left
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).right).left
        by_cases hlt1 : k < i
        · rw [hu₂.right.left i k hlt1, zero_mul]
        · by_cases hgt2 : j < k
          · rw [hw_B k j hgt2, mul_zero]
          · have hlt2 : k < j := lt_of_le_of_ne (not_lt.mp hgt2) hkj
            have hgt1 : i < k := lt_of_le_of_ne (not_lt.mp hlt1) hki.symm
            rw [ih (j.val - k.val) (by have : i.val < k.val := hgt1; omega) k j hlt2 rfl, mul_zero]
      rw [hrest, add_zero, hu₂.left i, one_mul, hw_diag j, mul_one] at hmul
      rcases lt_or_gt_of_ne (fun h => ne_of_lt hij (π₂.symm.injective h)) with hlt | hgt
      · rw [hu₂.right.right i j hij hlt, hu.right.right i j hij hlt, add_zero] at hmul
        exact hmul
      · exact hw_zero_inv i j hgt
  have hw1 : w = 1 := by
    apply Units.ext; ext i j
    change w.val i j = (1 : Matrix (Fin n) (Fin n) K) i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [hw_zero_upper (j.val - i.val) i j hlt rfl, Matrix.one_apply_ne (ne_of_lt hlt)]
    · rw [hw_diag i, Matrix.one_apply_eq]
    · rw [hw_B i j hgt, Matrix.one_apply_ne (ne_of_gt hgt)]
  have hu_eq : u₂ = u := by
    have : u₂ * w = u := by simp only [w, mul_inv_cancel_left]
    rw [hw1, mul_one] at this; exact this
  have hb_eq : b₂ = b := by
    rw [hw1] at hw_eq
    have h1 : glPermUnit K π₂ * (b₂ * b⁻¹) = glPermUnit K π₂ := by
      have := congrArg (· * glPermUnit K π₂) hw_eq.symm
      simpa only [one_mul, mul_assoc, inv_mul_cancel, mul_one] using this
    exact mul_inv_eq_one.mp (mul_left_cancel (h1.trans (mul_one _).symm))
  exact Prod.ext rfl (Prod.ext hu_eq hb_eq)

private lemma bruhatInvCount_inv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    bruhatInvCount π⁻¹ = bruhatInvCount π := by
  unfold bruhatInvCount
  refine Finset.card_bij (fun p _ => (π⁻¹ p.snd, π⁻¹ p.fst)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hp.right.right, by
      rw [perm_apply_inv_self, perm_apply_inv_self]; exact hp.right.left⟩
  · intro p₁ _ p₂ _ h
    have h1 := π.symm.injective (congrArg Prod.fst h)
    have h2 := π.symm.injective (congrArg Prod.snd h)
    exact Prod.ext h2 h1
  · intro p hp
    rw [Finset.mem_filter] at hp
    refine ⟨(π p.snd, π p.fst), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.right.right, by
      rw [perm_inv_apply_self, perm_inv_apply_self]; exact hp.right.left⟩, ?_⟩
    exact Prod.ext (perm_inv_apply_self π p.fst) (perm_inv_apply_self π p.snd)

private lemma card_fin_strict_pairs (n : ℕ) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.fst < p.snd).card =
      n * (n - 1) / 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    let S := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter fun p => p.fst < p.snd
    let S_old := S.filter fun p => p.snd ≠ Fin.last n
    let S_new := S.filter fun p => p.snd = Fin.last n
    have hdisj : Disjoint S_old S_new :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    have hunion : S_old ∪ S_new = S := by
      ext p; simp only [S_old, S_new, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left,
        fun hp => (em _).symm.imp (And.intro hp) (And.intro hp)⟩
    have hcard_old : S_old.card = n * (n - 1) / 2 := by
      rw [← ih]
      refine Finset.card_bij (fun p _ =>
          (⟨p.fst.val, by
              have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ‹_›).left).right
              have h2 := (Finset.mem_filter.mp ‹_›).right
              have hlt : p.snd.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp p.snd.isLt)
                (fun heq => h2 (Fin.ext heq))
              exact lt_trans h1 hlt⟩,
           ⟨p.snd.val, by
              have h2 := (Finset.mem_filter.mp ‹_›).right
              exact lt_of_le_of_ne (Nat.lt_succ_iff.mp p.snd.isLt)
                (fun heq => h2 (Fin.ext heq))⟩))
        ?_ ?_ ?_
      · intro p hp
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).left).right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (Fin.ext (congrArg (fun x => x.fst.val) h))
          (Fin.ext (congrArg (fun x => x.snd.val) h))
      · intro p hp
        have h1 := (Finset.mem_filter.mp hp).right
        refine ⟨(p.fst.castSucc, p.snd.castSucc), ?_, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
        rw [Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, h1⟩, Fin.castSucc_ne_last p.snd⟩
    have hcard_new : S_new.card = n := by
      suffices h : S_new.card = (Finset.univ : Finset (Fin n)).card by
        simpa only [Finset.card_univ, Fintype.card_fin] using h
      refine Finset.card_bij (fun p hp =>
          ⟨p.fst.val, by
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).left).right
            have h2 := (Finset.mem_filter.mp hp).right
            rw [h2] at h1; exact h1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h => Prod.ext (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
          ((Finset.mem_filter.mp hp₁).right.trans (Finset.mem_filter.mp hp₂).right.symm))
        (fun i _ => ⟨(i.castSucc, Fin.last n),
          Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.castSucc_lt_last⟩, rfl⟩,
          Fin.ext rfl⟩)
    have hS : S.card = S_old.card + S_new.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    rw [hS, hcard_old, hcard_new]
    have hmul : 2 * (n * (n - 1) / 2 + n) = (n + 1) * n := by
      have heven : 2 ∣ n * (n - 1) := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k - 1), by ring⟩
        · refine ⟨(2 * k + 1) * k, ?_⟩
          have hsub : 2 * k + 1 - 1 = 2 * k := by omega
          rw [hsub]; ring
      rw [mul_add, Nat.mul_div_cancel' heven]
      cases n with
      | zero => rfl
      | succ m => rw [Nat.add_sub_cancel]; ring
    rw [Nat.add_sub_cancel, ← hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private def schubertUnitUpperOfFun {n : ℕ} {F : Type u} [Field F]
    (π : Equiv.Perm (Fin n))
    (f : ((Finset.univ : Finset (Fin n × Fin n)).filter
      fun p => p.fst < p.snd ∧ π⁻¹ p.snd < π⁻¹ p.fst) → F) :
    Matrix.GeneralLinearGroup (Fin n) F :=
  let invSet := (Finset.univ : Finset (Fin n × Fin n)).filter
    fun p => p.fst < p.snd ∧ π⁻¹ p.snd < π⁻¹ p.fst
  let M : Matrix (Fin n) (Fin n) F := Matrix.of fun i j =>
    if i = j then 1 else if h : (i, j) ∈ invSet then f ⟨(i, j), h⟩ else 0
  have htri : ∀ a b : Fin n, b < a → M a b = 0 := fun a b hba => by
    simp only [M, Matrix.of_apply, ne_of_gt hba, ↓reduceIte]
    have hnot : (a, b) ∉ invSet := fun hm =>
      lt_asymm (Finset.mem_filter.mp hm).right.left hba
    rw [dite_eq_right_of_eq_false (eq_false hnot)]
  have hdet1 : M.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (fun a b hab => htri a b hab)]
    exact Finset.prod_eq_one fun i _ => by simp only [M, Matrix.of_apply, ↓reduceIte]
  { val := M
    inv := M.adjugate
    val_inv := by rw [Matrix.mul_adjugate, hdet1, one_smul]
    inv_val := by rw [Matrix.adjugate_mul, hdet1, one_smul] }

private lemma schubertUnitUpperOfFun_val {n : ℕ} {F : Type u} [Field F]
    (π : Equiv.Perm (Fin n))
    (f : ((Finset.univ : Finset (Fin n × Fin n)).filter
      fun p => p.fst < p.snd ∧ π⁻¹ p.snd < π⁻¹ p.fst) → F)
    (i j : Fin n) :
    (schubertUnitUpperOfFun π f).val i j =
      if i = j then 1
      else if h : (i, j) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => p.fst < p.snd ∧ π⁻¹ p.snd < π⁻¹ p.fst) then f ⟨(i, j), h⟩ else 0 :=
  rfl

private def glBorelOfPair {n : ℕ} {F : Type u} [Field F]
    (p : (Fin n → Fˣ) ×
      (((Finset.univ : Finset (Fin n × Fin n)).filter fun x => x.fst < x.snd) → F)) :
    glBorelSubgroup n F :=
  let upSet := (Finset.univ : Finset (Fin n × Fin n)).filter fun x => x.fst < x.snd
  let M : Matrix (Fin n) (Fin n) F := Matrix.of fun i j =>
    if i = j then (p.fst i).val
    else if h : (i, j) ∈ upSet then p.snd ⟨(i, j), h⟩ else 0
  have htri : ∀ a b : Fin n, b < a → M a b = 0 := fun a b hba => by
    simp only [M, Matrix.of_apply, ne_of_gt hba, ↓reduceIte]
    have hnot : (a, b) ∉ upSet := fun hm => lt_asymm (Finset.mem_filter.mp hm).right hba
    rw [dite_eq_right_of_eq_false (eq_false hnot)]
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular (fun a b hab => htri a b hab)]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by
      simp only [M, Matrix.of_apply, ↓reduceIte]; exact (p.fst i).ne_zero
  ⟨{ val := M
     inv := M.det⁻¹ • M.adjugate
     val_inv := by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
       inv_mul_cancel₀ hdet, one_smul]
     inv_val := by rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul,
       inv_mul_cancel₀ hdet, one_smul] }, htri⟩

private lemma glBorelOfPair_val {n : ℕ} {F : Type u} [Field F]
    (p : (Fin n → Fˣ) ×
      (((Finset.univ : Finset (Fin n × Fin n)).filter fun x => x.fst < x.snd) → F))
    (i j : Fin n) :
    (glBorelOfPair p).val.val i j =
      if i = j then (p.fst i).val
      else if h : (i, j) ∈ ((Finset.univ : Finset (Fin n × Fin n)).filter
        fun x => x.fst < x.snd) then p.snd ⟨(i, j), h⟩ else 0 :=
  rfl

/-- Finite-field Bruhat cell size `|B| * q ^ inv(π)` and Mahonian flag Poincaré factorization. -/
theorem gl_bruhat_cell_card_and_flag_poincare (n : ℕ) (F : Type u) [Field F] [Fintype F]
    [DecidableEq F] :
    let q := Fintype.card F
    (∀ π : Equiv.Perm (Fin n),
      Fintype.card {g : Matrix.GeneralLinearGroup (Fin n) F // g ∈ glBruhatCell F π} =
        Fintype.card (glBorelSubgroup n F) * q ^ bruhatInvCount π) ∧
    Fintype.card (glBorelSubgroup n F) = (q - 1) ^ n * q ^ (n * (n - 1) / 2) ∧
    Nat.card (Matrix.GeneralLinearGroup (Fin n) F) =
      Fintype.card (glBorelSubgroup n F) * ∑ π : Equiv.Perm (Fin n), q ^ bruhatInvCount π ∧
    (∑ π : Equiv.Perm (Fin n), q ^ bruhatInvCount π) =
      ∏ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), q ^ j := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hcard_cell : ∀ π : Equiv.Perm (Fin n),
      Fintype.card {g : Matrix.GeneralLinearGroup (Fin n) F // g ∈ glBruhatCell F π} =
        Fintype.card (glBorelSubgroup n F) * q ^ bruhatInvCount π := by
    intro π
    let invSet := (Finset.univ : Finset (Fin n × Fin n)).filter
      fun p => p.fst < p.snd ∧ π⁻¹ p.snd < π⁻¹ p.fst
    have hmkU_sch : ∀ f : invSet → F, IsSchubertUnitUpper π (schubertUnitUpperOfFun π f) := by
      intro f
      refine ⟨fun i => by rw [schubertUnitUpperOfFun_val]; simp only [↓reduceIte],
        fun i j hji => by
          rw [schubertUnitUpperOfFun_val]
          simp only [ne_of_gt hji, ↓reduceIte]
          have hnot : (i, j) ∉ invSet := fun hm =>
            lt_asymm (Finset.mem_filter.mp hm).right.left hji
          rw [dite_eq_right_of_eq_false (eq_false hnot)],
        fun i j hij hπij => by
          rw [schubertUnitUpperOfFun_val]
          simp only [ne_of_lt hij, ↓reduceIte]
          have hnot : (i, j) ∉ invSet := fun hm =>
            lt_asymm (Finset.mem_filter.mp hm).right.right hπij
          rw [dite_eq_right_of_eq_false (eq_false hnot)]⟩
    let φ : (invSet → F) × glBorelSubgroup n F →
        {g : Matrix.GeneralLinearGroup (Fin n) F // g ∈ glBruhatCell F π} := fun p =>
      ⟨schubertUnitUpperOfFun π p.fst * glPermUnit F π * p.snd.val,
        ⟨schubertUnitUpperOfFun π p.fst, (hmkU_sch p.fst).right.left,
          p.snd.val, p.snd.property, rfl⟩⟩
    have hφ_bij : Function.Bijective φ := by
      constructor
      · intro p₁ p₂ h
        have huniq : (π, schubertUnitUpperOfFun π p₁.fst, p₁.snd.val) =
            (π, schubertUnitUpperOfFun π p₂.fst, p₂.snd.val) :=
          (gl_schubert_normal_form_existsUnique
            (schubertUnitUpperOfFun π p₁.fst * glPermUnit F π * p₁.snd.val)).unique
            ⟨hmkU_sch p₁.fst, p₁.snd.property, rfl⟩
            ⟨hmkU_sch p₂.fst, p₂.snd.property, congrArg Subtype.val h⟩
        have hu_eq : schubertUnitUpperOfFun π p₁.fst = schubertUnitUpperOfFun π p₂.fst :=
          congrArg (fun t => t.snd.fst) huniq
        have hb_eq : p₁.snd = p₂.snd := Subtype.ext (congrArg (fun t => t.snd.snd) huniq)
        refine Prod.ext (funext fun x => ?_) hb_eq
        have hlt : x.val.fst < x.val.snd := (Finset.mem_filter.mp x.property).right.left
        have hent := congrFun (congrFun
          (congrArg (fun M : Matrix.GeneralLinearGroup (Fin n) F => M.val) hu_eq)
          x.val.fst) x.val.snd
        rw [schubertUnitUpperOfFun_val, schubertUnitUpperOfFun_val] at hent
        have hx : (x.val.fst, x.val.snd) ∈ invSet := by simpa only [Prod.mk.eta] using x.property
        simp only [ne_of_lt hlt, ↓reduceIte] at hent
        rw [dite_eq_left_of_eq_true (eq_true hx), dite_eq_left_of_eq_true (eq_true hx)] at hent
        simpa only [Prod.mk.eta, Subtype.eta] using hent
      · rintro ⟨g, b₁, hb₁, b₂, hb₂, rfl⟩
        obtain ⟨⟨σ, u, b⟩, ⟨hu, hb, hgu⟩, _⟩ :=
          gl_schubert_normal_form_existsUnique (b₁ * glPermUnit F π * b₂)
        have hσπ : σ = π := by
          by_cases hn0 : n = 0
          · subst hn0; exact Subsingleton.elim σ π
          · exact (gl_isTitsBNPair_and_bruhat n F (by omega)).right.right.left
              (b₁ * glPermUnit F π * b₂) |>.unique ⟨u, hu.right.left, b, hb, hgu⟩
              ⟨b₁, hb₁, b₂, hb₂, rfl⟩
        rcases hσπ.symm with rfl
        let f : invSet → F := fun x => u.val x.val.fst x.val.snd
        have hmk_eq : schubertUnitUpperOfFun π f = u := by
          apply Units.ext; ext i j
          rw [schubertUnitUpperOfFun_val]
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (ne_of_lt hlt))]
            by_cases hmem : (i, j) ∈ invSet
            · rw [dite_eq_left_of_eq_true (eq_true hmem)]
            · rw [dite_eq_right_of_eq_false (eq_false hmem)]
              have hπlt : π⁻¹ i < π⁻¹ j := by
                have hnot : ¬ π⁻¹ j < π⁻¹ i := fun h => hmem (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hlt, h⟩)
                exact lt_of_le_of_ne (not_lt.mp hnot) (fun h => ne_of_lt hlt (π.symm.injective h))
              exact (hu.right.right i j hlt hπlt).symm
          · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), hu.left i]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (ne_of_gt hgt))]
            have hnot : (i, j) ∉ invSet := fun hm =>
              lt_asymm (Finset.mem_filter.mp hm).right.left hgt
            rw [dite_eq_right_of_eq_false (eq_false hnot), hu.right.left i j hgt]
        refine ⟨(f, ⟨b, hb⟩), Subtype.ext ?_⟩
        change schubertUnitUpperOfFun π f * glPermUnit F π * b = b₁ * glPermUnit F π * b₂
        rw [hmk_eq, ← hgu]
    rw [Fintype.card_congr (Equiv.ofBijective φ hφ_bij).symm, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_coe, mul_comm]
    congr 2
    exact bruhatInvCount_inv π
  have hcard_B : Fintype.card (glBorelSubgroup n F) = (q - 1) ^ n * q ^ (n * (n - 1) / 2) := by
    let upSet := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.fst < p.snd
    let eB : glBorelSubgroup n F ≃ (Fin n → Fˣ) × (upSet → F) :=
      { toFun := fun g =>
          (fun i => Units.mk0 (g.val.val i i) (glBorel_diag_ne_zero g.property i),
           fun p => g.val.val p.val.fst p.val.snd)
        invFun := glBorelOfPair
        left_inv := fun g => by
          apply Subtype.ext; apply Units.ext; ext i j
          rw [glBorelOfPair_val]
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · have hmem : (i, j) ∈ upSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
            rw [ite_eq_right_of_eq_false _ _ (eq_false (ne_of_lt hlt)),
              dite_eq_left_of_eq_true (eq_true hmem)]
          · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), Units.val_mk0]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (ne_of_gt hgt))]
            have hnot : (i, j) ∉ upSet := fun hm => lt_asymm (Finset.mem_filter.mp hm).right hgt
            rw [dite_eq_right_of_eq_false (eq_false hnot), g.property i j hgt]
        right_inv := fun p => by
          refine Prod.ext (funext fun i => Units.ext ?_) (funext fun x => ?_)
          · dsimp only; rw [Units.val_mk0, glBorelOfPair_val]; simp only [↓reduceIte]
          · have hlt : x.val.fst < x.val.snd := (Finset.mem_filter.mp x.property).right
            have hx : (x.val.fst, x.val.snd) ∈ upSet := by
              simpa only [Prod.mk.eta] using x.property
            dsimp only
            rw [glBorelOfPair_val, ite_eq_right_of_eq_false _ _ (eq_false (ne_of_lt hlt)),
              dite_eq_left_of_eq_true (eq_true hx)] }
    rw [Fintype.card_congr eB, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_units F, Fintype.card_coe, card_fin_strict_pairs]
  have hcard_GL_sum : Nat.card (Matrix.GeneralLinearGroup (Fin n) F) =
      Fintype.card (glBorelSubgroup n F) * ∑ π : Equiv.Perm (Fin n), q ^ bruhatInvCount π := by
    let φ : (Σ π : Equiv.Perm (Fin n), {g : Matrix.GeneralLinearGroup (Fin n) F //
        g ∈ glBruhatCell F π}) → Matrix.GeneralLinearGroup (Fin n) F := fun x => x.snd.val
    have hφ_bij : Function.Bijective φ := by
      constructor
      · intro x₁ x₂ h
        change x₁.snd.val = x₂.snd.val at h
        have hπ : x₁.fst = x₂.fst := by
          by_cases hn0 : n = 0
          · subst hn0; exact Subsingleton.elim x₁.fst x₂.fst
          · exact (gl_isTitsBNPair_and_bruhat n F (by omega)).right.right.left x₁.snd.val |>.unique
              x₁.snd.property (h ▸ x₂.snd.property)
        cases x₁ with
        | mk π₁ g₁ =>
          cases x₂ with
          | mk π₂ g₂ =>
            dsimp only at hπ
            subst hπ
            exact congrArg (Sigma.mk π₁) (Subtype.ext h)
      · intro g
        obtain ⟨π, b₁, b₂, hb₁, hb₂, rfl⟩ := gl_exists_bruhat g
        exact ⟨⟨π, ⟨b₁ * glPermUnit F π * b₂, ⟨b₁, hb₁, b₂, hb₂, rfl⟩⟩⟩, rfl⟩
    rw [Nat.card_congr (Equiv.ofBijective φ hφ_bij).symm, Nat.card_eq_fintype_card,
      Fintype.card_sigma]
    simp_rw [hcard_cell]
    rw [Finset.mul_sum]
  have hpoincare : (∑ π : Equiv.Perm (Fin n), q ^ bruhatInvCount π) =
      ∏ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), q ^ j := by
    have hgeom : ∀ k : ℕ, (q - 1) * ∑ j ∈ Finset.range (k + 1), q ^ j = q ^ (k + 1) - 1 := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.reduceAdd, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
          pow_one]
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, Nat.sub_mul, one_mul, ← pow_succ']
        have hle : 1 ≤ q ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
        have hle2 : q ^ (k + 1) ≤ q ^ (k + 1 + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
        omega
    have hGL_prod : Nat.card (Matrix.GeneralLinearGroup (Fin n) F) =
        Fintype.card (glBorelSubgroup n F) *
          ∏ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), q ^ j := by
      have hGL_eq : Nat.card (Matrix.GeneralLinearGroup (Fin n) F) =
          ∏ i : Fin n, (q ^ n - q ^ i.val) := Matrix.card_GL_field n
      rw [hGL_eq, hcard_B]
      have hfac : ∀ i : Fin n, q ^ n - q ^ i.val = q ^ i.val * (q ^ (n - i.val) - 1) := by
        intro i; rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le i.isLt.le]
      simp_rw [hfac]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hsum : ∑ i : Fin n, i.val = n * (n - 1) / 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun x => x) n, Finset.sum_range_id]
      rw [hsum]
      have hrev : ∏ i : Fin n, (q ^ (n - i.val) - 1) =
          ∏ k ∈ Finset.range n, (q ^ (k + 1) - 1) := by
        refine Finset.prod_bij (fun i _ => n - 1 - i.val)
          (fun i _ => Finset.mem_range.mpr (by omega))
          (fun a _ b _ h => Fin.ext (by omega))
          (fun k hk => ⟨⟨n - 1 - k, by have := Finset.mem_range.mp hk; omega⟩, Finset.mem_univ _,
            by have := Finset.mem_range.mp hk; dsimp only; omega⟩)
          (fun i _ => by congr 2; omega)
      rw [hrev]
      simp_rw [← hgeom]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      ring
    have hB_pos : 0 < Fintype.card (glBorelSubgroup n F) := by
      rw [hcard_B]
      exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    exact Nat.eq_of_mul_eq_mul_left hB_pos (hcard_GL_sum.symm.trans hGL_prod)
  exact ⟨hcard_cell, hcard_B, hcard_GL_sum, hpoincare⟩

end Cslib.GroupTheory.SymplecticPSLAndBruhat
