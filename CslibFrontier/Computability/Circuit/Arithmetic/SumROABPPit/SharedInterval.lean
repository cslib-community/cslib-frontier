/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Concentration
public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Model
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Matrix.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Generator
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Subset Coefficient Extraction and Shared-Interval Multilinear Concentration

This module provides reusable general-width helpers for slicing multivariate polynomials along
variable subsets (`extractSubsetCoeff`) and proving freezing-stable strong concentration of
shared-interval alternating matrix products (`sharedAltProd`,
`isStronglyConcentrated_sharedAlternating`, `intervalProd_extractSubset_as_sharedAltProd`).

## Main definitions

- `extractSubsetCoeff`, `sharedAltProd`: variable-subset monomial extraction and alternating
  matrix products.

## Main results

- `isStronglyConcentrated_sharedAlternating`: joint strong `(∑ ℓ_r)`-concentration for families
  of alternating matrix products sharing pairwise-disjoint strongly `ℓ_r`-concentrated factors.
- `intervalProd_extractSubset_as_sharedAltProd`: decomposition of an extracted ROABP interval
  matrix product into an alternating product over at most `S.card + 1` contiguous intervals.
-/

public section

namespace Cslib.Circuits.Arithmetic.SumROABPPit

open MvPolynomial
open scoped Polynomial Matrix

/-! ### §2. Subset Coefficient Extraction -/

open scoped Classical in
/-- Extract the polynomial coefficient of the monomial `w_S^α` (variables in `S`), returning a
polynomial supported strictly outside `S`. -/
@[expose] noncomputable def extractSubsetCoeff {K : Type*} [Field K] {n : ℕ}
    (S : Finset (Fin n)) (α : Fin n →₀ ℕ) (f : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  ∑ d ∈ f.support.filter (fun d => d.filter (· ∈ S) = α), monomial (d.filter (· ∉ S)) (f.coeff d)

theorem coeff_extractSubsetCoeff {K : Type*} [Field K] {n : ℕ}
    (S : Finset (Fin n)) {α : Fin n →₀ ℕ} (hα : α.support ⊆ S)
    (f : MvPolynomial (Fin n) K) (η : Fin n →₀ ℕ) :
    (extractSubsetCoeff S α f).coeff η = if Disjoint η.support S then f.coeff (α + η) else 0 := by
  classical
  rw [extractSubsetCoeff, coeff_sum]
  by_cases hdisj : Disjoint η.support S
  · rw [ite_eq_left hdisj]
    have hsplit_in : (α + η).filter (· ∈ S) = α := by
      ext v; simp only [Finsupp.filter_apply, Finsupp.add_apply]
      split_ifs with hv
      · have hη0 : η v = 0 := by_contra fun h =>
          Finset.disjoint_left.mp hdisj (Finsupp.mem_support_iff.mpr h) hv
        omega
      · exact (by_contra fun h => hv (hα (Finsupp.mem_support_iff.mpr h))).symm
    have hsplit_out : (α + η).filter (· ∉ S) = η := by
      ext v; simp only [Finsupp.filter_apply, Finsupp.add_apply]
      by_cases hv : v ∈ S
      · rw [ite_eq_right (not_not.mpr hv)]
        exact (by_contra fun h =>
          Finset.disjoint_left.mp hdisj (Finsupp.mem_support_iff.mpr h) hv).symm
      · rw [ite_eq_left hv]
        have hα0 : α v = 0 := by_contra fun h => hv (hα (Finsupp.mem_support_iff.mpr h)); omega
    have hd_unique : ∀ d ∈ f.support.filter (fun d => d.filter (· ∈ S) = α),
        d.filter (· ∉ S) = η → d = α + η := fun d hd hout => by
      have hin := (Finset.mem_filter.mp hd).right; ext v
      have h1 := congrArg (fun g : Fin n →₀ ℕ => g v) hin
      have h2 := congrArg (fun g : Fin n →₀ ℕ => g v) hout
      simp only [Finsupp.filter_apply] at h1 h2; simp only [Finsupp.add_apply]
      by_cases hv : v ∈ S
      · rw [ite_eq_left hv] at h1; rw [ite_eq_right (not_not.mpr hv)] at h2; omega
      · rw [ite_eq_right hv] at h1; rw [ite_eq_left hv] at h2; omega
    by_cases hmem : α + η ∈ f.support
    · rw [Finset.sum_eq_single (α + η)]
      · rw [hsplit_out, coeff_monomial, ite_eq_left rfl]
      · intro d hd hne; rw [coeff_monomial]; split_ifs with hout
        · exact absurd (hd_unique d hd hout) hne
        · rfl
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hmem, hsplit_in⟩) hnot
    · rw [mem_support_iff.not.mp hmem |> not_not.mp]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [coeff_monomial]; split_ifs with hout
      · exact absurd (hd_unique d hd hout ▸ (Finset.mem_filter.mp hd).left) hmem
      · rfl
  · rw [ite_eq_right hdisj]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [coeff_monomial]; split_ifs with hout
    · exfalso; apply hdisj; rw [Finset.disjoint_left]; intro v hv hvS
      rw [← hout, Finsupp.mem_support_iff, Finsupp.filter_apply,
        ite_eq_right (not_not.mpr hvS)] at hv
      exact hv rfl
    · rfl

theorem extractSubsetCoeff_zero {K : Type*} [Field K] {n : ℕ}
    (S : Finset (Fin n)) (α : Fin n →₀ ℕ) :
    extractSubsetCoeff (K := K) S α 0 = 0 := by
  simp [extractSubsetCoeff]

theorem extractSubsetCoeff_add {K : Type*} [Field K] {n : ℕ}
    (S : Finset (Fin n)) {α : Fin n →₀ ℕ} (hα : α.support ⊆ S) (f g : MvPolynomial (Fin n) K) :
    extractSubsetCoeff S α (f + g) = extractSubsetCoeff S α f + extractSubsetCoeff S α g := by
  refine MvPolynomial.ext _ _ fun η => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_extractSubsetCoeff S hα,
    coeff_extractSubsetCoeff S hα, coeff_extractSubsetCoeff S hα]
  split_ifs
  · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  · simp

theorem extractSubsetCoeff_smul {K : Type*} [Field K] {n : ℕ}
    (S : Finset (Fin n)) {α : Fin n →₀ ℕ} (hα : α.support ⊆ S) (r : K)
    (f : MvPolynomial (Fin n) K) :
    extractSubsetCoeff S α (r • f) = r • extractSubsetCoeff S α f := by
  refine MvPolynomial.ext _ _ fun η => ?_
  simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    coeff_extractSubsetCoeff S hα]
  split_ifs <;> simp

theorem extractSubsetCoeff_sum {K : Type*} [Field K] {n : ℕ} {ι : Type*}
    (S : Finset (Fin n)) {α : Fin n →₀ ℕ} (hα : α.support ⊆ S) (s : Finset ι)
    (g : ι → MvPolynomial (Fin n) K) :
    extractSubsetCoeff S α (∑ i ∈ s, g i) = ∑ i ∈ s, extractSubsetCoeff S α (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [extractSubsetCoeff_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, extractSubsetCoeff_add S hα, ih]

theorem extractSubsetCoeff_comp {K : Type*} [Field K] {n : ℕ}
    {S₁ S₂ : Finset (Fin n)} (hdisj : Disjoint S₁ S₂)
    {α₁ α₂ : Fin n →₀ ℕ} (h1 : α₁.support ⊆ S₁) (h2 : α₂.support ⊆ S₂)
    (f : MvPolynomial (Fin n) K) :
    extractSubsetCoeff S₂ α₂ (extractSubsetCoeff S₁ α₁ f) =
      extractSubsetCoeff (S₁ ∪ S₂) (α₁ + α₂) f := by
  have h12 : (α₁ + α₂).support ⊆ S₁ ∪ S₂ :=
    Finsupp.support_add.trans (Finset.union_subset_union h1 h2)
  refine MvPolynomial.ext _ _ fun η => ?_
  rw [coeff_extractSubsetCoeff S₂ h2, coeff_extractSubsetCoeff (S₁ ∪ S₂) h12]
  by_cases hη2 : Disjoint η.support S₂
  · rw [ite_eq_left hη2, coeff_extractSubsetCoeff S₁ h1]
    have hα2_1 : Disjoint α₂.support S₁ := hdisj.symm.mono_left h2
    have hiff : Disjoint (α₂ + η).support S₁ ↔ Disjoint η.support (S₁ ∪ S₂) := by
      rw [Finset.disjoint_union_right]
      exact ⟨fun h => ⟨h.mono_left fun v hv => Finsupp.mem_support_iff.mpr (by
          rw [Finsupp.add_apply]; have := Finsupp.mem_support_iff.mp hv; omega), hη2⟩,
        fun ⟨hη1, _⟩ => (Finset.disjoint_union_left.mpr ⟨hα2_1, hη1⟩).mono_left Finsupp.support_add⟩
    by_cases hc : Disjoint (α₂ + η).support S₁
    · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc), add_assoc]
    · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc)]
  · rw [ite_eq_right hη2, ite_eq_right fun h => hη2 (h.mono_right Finset.subset_union_right)]

theorem extractSubsetCoeff_mul_disjoint {K : Type*} [Field K] {n : ℕ}
    (P : Finset (Fin n)) {β : Fin n →₀ ℕ} (hβ : β.support ⊆ P)
    {p q : MvPolynomial (Fin n) K}
    (hp : ∀ d, p.coeff d ≠ 0 → d.support ⊆ P)
    (hq : ∀ d, q.coeff d ≠ 0 → Disjoint d.support P) :
    extractSubsetCoeff P β (p * q) = p.coeff β • q := by
  refine MvPolynomial.ext _ _ fun η => ?_
  rw [coeff_extractSubsetCoeff P hβ, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  by_cases hη : Disjoint η.support P
  · rw [ite_eq_left hη, coeff_mul, Finset.sum_eq_single (β, η)]
    · intro ⟨e₁, e₂⟩ he hne
      by_cases h1 : p.coeff e₁ = 0
      · rw [h1, zero_mul]
      · by_cases h2 : q.coeff e₂ = 0
        · rw [h2, mul_zero]
        · exfalso; apply hne; have hsum := Finset.mem_antidiagonal.mp he
          have he1 : e₁ = β := by
            ext v; have hsv := congrArg (fun g : Fin n →₀ ℕ => g v) hsum
            simp only [Finsupp.add_apply] at hsv
            by_cases hv : v ∈ P
            · have : e₂ v = 0 := by_contra fun h =>
                Finset.disjoint_left.mp (hq e₂ h2) (Finsupp.mem_support_iff.mpr h) hv
              have : η v = 0 := by_contra fun h =>
                Finset.disjoint_left.mp hη (Finsupp.mem_support_iff.mpr h) hv
              omega
            · have : e₁ v = 0 := by_contra fun h => hv (hp e₁ h1 (Finsupp.mem_support_iff.mpr h))
              have : β v = 0 := by_contra fun h => hv (hβ (Finsupp.mem_support_iff.mpr h)); omega
          exact Prod.ext he1 (add_left_cancel (he1 ▸ hsum))
    · intro hnot
      have hmem : (β, η) ∈ Finset.antidiagonal (β + η) := Finset.mem_antidiagonal.mpr rfl
      exact absurd hmem hnot
  · rw [ite_eq_right hη]
    have : q.coeff η = 0 := by_contra fun h => hη (hq η h); rw [this, mul_zero]

/-! ### §3. Shared-Interval Multilinear Concentration (General Width, Reusable) -/

/-- Entrywise alternating product of constant matrices and shared disjoint-variable matrix
polynomials. -/
@[expose] noncomputable def sharedAltProd {K : Type*} [Field K] {n w : ℕ} :
    Matrix (Fin w) (Fin w) K →
    List (Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) K) × Matrix (Fin w) (Fin w) K) →
    Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) K)
  | C₀, [] => C₀.map C
  | C₀, (N, C₁) :: rest => C₀.map C * N * sharedAltProd C₁ rest

theorem coeff_mul_disjoint_mat {K : Type*} [Field K] {n a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) (MvPolynomial (Fin n) K))
    (B : Matrix (Fin b) (Fin c) (MvPolynomial (Fin n) K))
    (V : Finset (Fin n))
    (hA : ∀ i k d, (A i k).coeff d ≠ 0 → d.support ⊆ V)
    (hB : ∀ k j d, (B k j).coeff d ≠ 0 → Disjoint d.support V)
    (m : Fin n →₀ ℕ) :
    matCoeff (A * B) m = matCoeff A (m.filter (· ∈ V)) * matCoeff B (m.filter (· ∉ V)) := by
  classical
  refine Matrix.ext fun i j => ?_
  simp only [matCoeff, Matrix.map_apply, Matrix.mul_apply, coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_mul, Finset.sum_eq_single (m.filter (· ∈ V), m.filter (· ∉ V))]
  · intro ⟨e₁, e₂⟩ he hne
    by_cases h1 : (A i k).coeff e₁ = 0
    · rw [h1, zero_mul]
    · by_cases h2 : (B k j).coeff e₂ = 0
      · rw [h2, mul_zero]
      · exfalso; apply hne; have hsum := Finset.mem_antidiagonal.mp he
        have h1eq : e₁ = m.filter (· ∈ V) := by
          ext v; simp only [Finsupp.filter_apply]
          have hsv := congrArg (fun g : Fin n →₀ ℕ => g v) hsum
          simp only [Finsupp.add_apply] at hsv
          split_ifs with hv
          · have : e₂ v = 0 := by_contra fun h =>
              Finset.disjoint_left.mp (hB k j e₂ h2) (Finsupp.mem_support_iff.mpr h) hv
            omega
          · exact by_contra fun h => hv (hA i k e₁ h1 (Finsupp.mem_support_iff.mpr h))
        refine Prod.ext h1eq ?_
        ext v; simp only [Finsupp.filter_apply]
        have hsv := congrArg (fun g : Fin n →₀ ℕ => g v) hsum; simp only [Finsupp.add_apply] at hsv
        by_cases hv : v ∈ V
        · rw [ite_eq_right (not_not.mpr hv)]
          exact (by_contra fun h =>
            Finset.disjoint_left.mp (hB k j e₂ h2) (Finsupp.mem_support_iff.mpr h) hv)
        · rw [ite_eq_left hv]
          have : e₁ v = 0 := by_contra fun h => hv (hA i k e₁ h1 (Finsupp.mem_support_iff.mpr h))
          omega
  · intro hnot
    have hsum : m.filter (· ∈ V) + m.filter (· ∉ V) = m := by
      ext v; simp only [Finsupp.add_apply, Finsupp.filter_apply]; split_ifs <;> omega
    exact absurd (Finset.mem_antidiagonal.mpr hsum) hnot
private theorem matCoeff_map_C_mul {K : Type*} [Field K] {n a b c : ℕ}
    (M : Matrix (Fin a) (Fin b) K) (A : Matrix (Fin b) (Fin c) (MvPolynomial (Fin n) K))
    (m : Fin n →₀ ℕ) : matCoeff (M.map C * A) m = M * matCoeff A m := Matrix.ext fun i j => by
    simp only [matCoeff, Matrix.map_apply, Matrix.mul_apply, coeff_sum, coeff_C_mul]

/-- **Shared-interval multilinear concentration (general width `w`):** Given a family indexed by
`j : Fin M` of alternating products `C₀ j * N₀ * C₁ j * ... * N_{k-1} * C_k j` where the `N_r` are
**shared** across all `j`, supported on pairwise disjoint variable sets `V_r`, and strongly
`ℓ_r`-concentrated, the joint tuple `j ↦ matCoeff (prod j) m` is strongly `(∑ ℓ_r)`-concentrated
over `K`. -/
theorem isStronglyConcentrated_sharedAlternating {K : Type*} [Field K] {n w M : ℕ} :
    ∀ (steps : List (Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) K) × Finset (Fin n) × ℕ))
      (C₀ : Fin M → Matrix (Fin w) (Fin w) K)
      (Cs : Fin M → List (Matrix (Fin w) (Fin w) K)), (∀ j, (Cs j).length = steps.length) →
      (steps.map fun (_, V, _) => V).Pairwise Disjoint →
      (∀ s ∈ steps, let (mat, V, _) := s; ∀ i k d, (mat i k).coeff d ≠ 0 → d.support ⊆ V) →
      (∀ s ∈ steps, let (mat, _, ℓ) := s; IsStronglyConcentratedMat ℓ mat) →
      IsStronglyConcentrated K ((steps.map fun (_, _, ℓ) => ℓ).sum) (fun m (j : Fin M) =>
          matCoeff (sharedAltProd (C₀ j) ((steps.map Prod.fst).zip (Cs j))) m)
  | [], C₀, Cs, _, _, _, _, m => by
      classical
      by_cases hm : m = 0
      · subst hm; exact Submodule.subset_span ⟨0, by simp, rfl⟩
      · have hz : (fun j : Fin M => matCoeff (sharedAltProd (C₀ j) []) m) = 0 := funext fun j =>
          Matrix.ext fun i k => by
            simp only [sharedAltProd, matCoeff, Matrix.map_apply, Matrix.zero_apply, coeff_C,
              ite_eq_right (Ne.symm hm), Pi.zero_apply]
        change (fun j : Fin M => matCoeff (sharedAltProd (C₀ j) []) m) ∈ _
        rw [hz]; exact Submodule.zero_mem _
  | (N, V, ℓ) :: rest, C₀, Cs, hlen, hdisj, hsupp, hconc, m => by
      classical
      have hne_c : ∀ j : Fin M, Cs j ≠ [] := fun j h => by have := hlen j; simp [h] at this
      let C₁ : Fin M → Matrix (Fin w) (Fin w) K := fun j => (Cs j).head (hne_c j)
      let Ctail : Fin M → List (Matrix (Fin w) (Fin w) K) := fun j => (Cs j).tail
      have hcs_eq : ∀ j, Cs j = C₁ j :: Ctail j := fun j => (List.cons_head_tail (hne_c j)).symm
      have hlen_t : ∀ j, (Ctail j).length = rest.length := fun j => by
        have := hlen j; rw [hcs_eq j] at this; simpa using this
      have hdisj_h : ∀ s ∈ rest, Disjoint V s.snd.fst := fun s hs =>
        (List.pairwise_cons.mp hdisj).left s.snd.fst (List.mem_map.mpr ⟨s, hs, rfl⟩)
      have hsupp_N : ∀ i k d, (N i k).coeff d ≠ 0 → d.support ⊆ V :=
        hsupp (N, V, ℓ) (List.mem_cons_self ..)
      have hsupp_tail : ∀ (j : Fin M) (A : Matrix (Fin w) (Fin w) K) (i k : Fin w) (d : Fin n →₀ ℕ),
          (sharedAltProd A ((rest.map Prod.fst).zip (Ctail j)) i k).coeff d ≠ 0 →
          Disjoint d.support V := by
        have hgen : ∀ (rs : List (Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) K) ×
            Finset (Fin n) × ℕ)) (cs : List (Matrix (Fin w) (Fin w) K))
            (A : Matrix (Fin w) (Fin w) K), (∀ s ∈ rs, Disjoint V s.snd.fst) →
            (∀ s ∈ rs, ∀ i k d, (s.fst i k).coeff d ≠ 0 → d.support ⊆ s.snd.fst) →
            ∀ i k d, (sharedAltProd A ((rs.map Prod.fst).zip cs) i k).coeff d ≠ 0 →
              Disjoint d.support V := by
          intro rs; induction rs with
          | nil =>
            intro cs A _ _ i k d hd
            simp only [List.map_nil, List.zip_nil_left, sharedAltProd, Matrix.map_apply,
              coeff_C] at hd
            split_ifs at hd with hd0
            · subst hd0; simp
            · exact absurd rfl hd
          | cons s rs ih =>
            intro cs A hdV hs i k d hd
            cases cs with
            | nil =>
              simp only [List.zip_nil_right, sharedAltProd, Matrix.map_apply, coeff_C] at hd
              split_ifs at hd with hd0
              · subst hd0; simp
              · exact absurd rfl hd
            | cons c cs' =>
              simp only [List.map_cons, List.zip_cons_cons, sharedAltProd,
                Matrix.mul_apply, coeff_sum] at hd
              obtain ⟨r₁, _, hr₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd; rw [coeff_mul] at hr₁
              obtain ⟨⟨e₁, e₂⟩, he, hne_e⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr₁
              have h1 := left_ne_zero_of_mul hne_e
              simp only [coeff_sum, Matrix.map_apply, coeff_C_mul] at h1
              obtain ⟨r₂, _, hr₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
              have hsub1 : e₁.support ⊆ s.snd.fst :=
                hs s (List.mem_cons_self ..) r₂ r₁ e₁ (right_ne_zero_of_mul hr₂)
              have hd1 : Disjoint e₁.support V :=
                (hdV s (List.mem_cons_self ..)).symm.mono_left hsub1
              have hd2 : Disjoint e₂.support V :=
                ih cs' c (fun x hx => hdV x (List.mem_cons_of_mem _ hx))
                  (fun x hx => hs x (List.mem_cons_of_mem _ hx)) r₁ k e₂
                  (right_ne_zero_of_mul hne_e)
              rw [← Finset.mem_antidiagonal.mp he]
              exact (Finset.disjoint_union_left.mpr ⟨hd1, hd2⟩).mono_left Finsupp.support_add
        intro j A; exact hgen rest (Ctail j) A hdisj_h
          (fun s hs => hsupp s (List.mem_cons_of_mem _ hs))
      set mV := m.filter (· ∈ V); set mR := m.filter (· ∉ V)
      have hcoeff_fac : ∀ (j : Fin M),
          matCoeff (sharedAltProd (C₀ j) ((((N, V, ℓ) :: rest).map Prod.fst).zip (Cs j))) m =
            C₀ j * matCoeff N mV *
              matCoeff (sharedAltProd (C₁ j) ((rest.map Prod.fst).zip (Ctail j))) mR := by
        intro j; rw [hcs_eq j, List.map_cons, List.zip_cons_cons, sharedAltProd]
        rw [coeff_mul_disjoint_mat _ _ V (fun i k d hd => by
            simp only [Matrix.mul_apply, Matrix.map_apply, coeff_sum, coeff_C_mul] at hd
            obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
            exact hsupp_N r k d (right_ne_zero_of_mul hr))
          (hsupp_tail j (C₁ j)), matCoeff_map_C_mul]
      have hsum_eq : ((((N, V, ℓ) :: rest).map fun s => s.snd.snd).sum) =
          ℓ + (rest.map fun s => s.snd.snd).sum := rfl
      have hfn_eq : (fun j : Fin M => matCoeff (sharedAltProd (C₀ j)
          ((((N, V, ℓ) :: rest).map Prod.fst).zip (Cs j))) m) = (fun j => C₀ j * matCoeff N mV *
          matCoeff (sharedAltProd (C₁ j) ((rest.map Prod.fst).zip (Ctail j))) mR) :=
        funext hcoeff_fac
      change (fun j : Fin M => matCoeff (sharedAltProd (C₀ j)
          ((((N, V, ℓ) :: rest).map Prod.fst).zip (Cs j))) m) ∈ _
      rw [hfn_eq]
      refine Submodule.span_induction (p := fun B _ =>
        (fun j : Fin M => C₀ j * B *
          matCoeff (sharedAltProd (C₁ j) ((rest.map Prod.fst).zip (Ctail j))) mR) ∈ _)
        ?_ ?_ ?_ ?_ (hconc (N, V, ℓ) (List.mem_cons_self ..) mV)
      · rintro _ ⟨τ, hτ, rfl⟩
        by_cases hN0 : matCoeff N τ = 0
        · have hz : (fun j : Fin M => C₀ j * matCoeff N τ *
              matCoeff (sharedAltProd (C₁ j) ((rest.map Prod.fst).zip (Ctail j))) mR) = 0 :=
            funext fun j => by rw [hN0, Matrix.mul_zero, Matrix.zero_mul]; rfl
          rw [hz]; exact Submodule.zero_mem _
        · have hτV : τ.support ⊆ V := by
            obtain ⟨i, k, hik⟩ : ∃ i k : Fin w, (N i k).coeff τ ≠ 0 := by
              by_contra hall; push Not at hall; exact hN0 (Matrix.ext fun i k => hall i k)
            exact hsupp_N i k τ hik
          have hih := isStronglyConcentrated_sharedAlternating rest
            (fun j => C₀ j * matCoeff N τ * C₁ j) Ctail hlen_t
            (List.pairwise_cons.mp hdisj).right
            (fun s hs => hsupp s (List.mem_cons_of_mem _ hs))
            (fun s hs => hconc s (List.mem_cons_of_mem _ hs)) mR
          have hshift : ∀ (j : Fin M) (d : Fin n →₀ ℕ),
              matCoeff (sharedAltProd (C₀ j * matCoeff N τ * C₁ j)
                ((rest.map Prod.fst).zip (Ctail j))) d = C₀ j * matCoeff N τ *
                matCoeff (sharedAltProd (C₁ j) ((rest.map Prod.fst).zip (Ctail j))) d := by
            intro j d
            have hgen : ∀ (A B : Matrix (Fin w) (Fin w) K)
                (l : List (Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) K) ×
                  Matrix (Fin w) (Fin w) K)),
                sharedAltProd (A * B) l = A.map C * sharedAltProd B l := by
              intro A B l; cases l with
              | nil =>
                simp only [sharedAltProd]
                exact map_mul (RingHom.mapMatrix (C : K →+* MvPolynomial (Fin n) K)) A B
              | cons p ps =>
                simp only [sharedAltProd, ← Matrix.mul_assoc]; congr 2
                exact map_mul (RingHom.mapMatrix (C : K →+* MvPolynomial (Fin n) K)) A B
            rw [hgen, matCoeff_map_C_mul]
          rw [show (fun j => C₀ j * matCoeff N τ *
              matCoeff (sharedAltProd (C₁ j) ((rest.map Prod.fst).zip (Ctail j))) mR) =
            (fun j => matCoeff (sharedAltProd (C₀ j * matCoeff N τ * C₁ j)
              ((rest.map Prod.fst).zip (Ctail j))) mR)
            from funext fun j => (hshift j mR).symm]
          refine Submodule.span_induction (p := fun x _ => x ∈ _) ?_ (Submodule.zero_mem _)
            (fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy)
            (fun r _ _ hx => Submodule.smul_mem _ r hx) hih
          rintro _ ⟨σ, hσ, rfl⟩
          by_cases hT0 : (fun j : Fin M => matCoeff (sharedAltProd (C₀ j * matCoeff N τ * C₁ j)
              ((rest.map Prod.fst).zip (Ctail j))) σ) = 0
          · dsimp only; rw [hT0]; exact Submodule.zero_mem _
          · have hσ_disj : Disjoint σ.support V := by
              obtain ⟨j, hj⟩ : ∃ j : Fin M,
                  matCoeff (sharedAltProd (C₁ j) ((rest.map Prod.fst).zip (Ctail j))) σ ≠ 0 := by
                by_contra hall; push Not at hall
                exact hT0 (funext fun j => by rw [hshift j σ, hall j, Matrix.mul_zero]; rfl)
              obtain ⟨i, k, hik⟩ : ∃ i k : Fin w,
                  (sharedAltProd (C₁ j) ((rest.map Prod.fst).zip (Ctail j)) i k).coeff σ ≠ 0 := by
                by_contra hall; push Not at hall; exact hj (Matrix.ext fun i k => hall i k)
              exact hsupp_tail j (C₁ j) i k σ hik
            refine Submodule.subset_span ⟨τ + σ, ?_, ?_⟩
            · rw [hsum_eq]
              exact (Finset.card_le_card Finsupp.support_add).trans
                ((Finset.card_union_le _ _).trans (Nat.add_le_add hτ hσ))
            · funext j; dsimp only
              rw [hcs_eq j, List.map_cons, List.zip_cons_cons, sharedAltProd,
                coeff_mul_disjoint_mat _ _ V (fun r s d hd => by
                  simp only [Matrix.mul_apply, Matrix.map_apply, coeff_sum, coeff_C_mul] at hd
                  obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
                  exact hsupp_N q s d (right_ne_zero_of_mul hq))
                (hsupp_tail j (C₁ j)), matCoeff_map_C_mul, hshift j σ]
              have hf1 : (τ + σ).filter (· ∈ V) = τ := by
                ext v; simp only [Finsupp.filter_apply, Finsupp.add_apply]
                split_ifs with hv
                · have : σ v = 0 := by_contra fun h =>
                    Finset.disjoint_left.mp hσ_disj (Finsupp.mem_support_iff.mpr h) hv
                  omega
                · exact (by_contra fun h => hv (hτV (Finsupp.mem_support_iff.mpr h))).symm
              have hf2 : (τ + σ).filter (· ∉ V) = σ := by
                ext v; simp only [Finsupp.filter_apply, Finsupp.add_apply]
                by_cases hv : v ∈ V
                · rw [ite_eq_right (not_not.mpr hv)]
                  exact (by_contra fun h =>
                    Finset.disjoint_left.mp hσ_disj (Finsupp.mem_support_iff.mpr h) hv).symm
                · rw [ite_eq_left hv]
                  have : τ v = 0 := by_contra fun h => hv (hτV (Finsupp.mem_support_iff.mpr h))
                  omega
              rw [hf1, hf2]
      · have hz : (fun j : Fin M => C₀ j * 0 *
            matCoeff (sharedAltProd (C₁ j) ((rest.map Prod.fst).zip (Ctail j))) mR) = 0 :=
          funext fun j => by rw [Matrix.mul_zero, Matrix.zero_mul]; rfl
        rw [hz]; exact Submodule.zero_mem _
      · intro X Y _ _ hX hY
        have ha : (fun j : Fin M => C₀ j * (X + Y) *
            matCoeff (sharedAltProd (C₁ j) ((rest.map Prod.fst).zip (Ctail j))) mR) =
            (fun j => C₀ j * X *
              matCoeff (sharedAltProd (C₁ j) ((rest.map Prod.fst).zip (Ctail j))) mR) +
            (fun j => C₀ j * Y *
              matCoeff (sharedAltProd (C₁ j) ((rest.map Prod.fst).zip (Ctail j))) mR) :=
          funext fun j => by rw [Matrix.mul_add, Matrix.add_mul]; rfl
        rw [ha]; exact Submodule.add_mem _ hX hY
      · intro r X _ hX
        have hs : (fun j : Fin M => C₀ j * (r • X) *
            matCoeff (sharedAltProd (C₁ j) ((rest.map Prod.fst).zip (Ctail j))) mR) =
            r • (fun j => C₀ j * X *
              matCoeff (sharedAltProd (C₁ j) ((rest.map Prod.fst).zip (Ctail j))) mR) :=
          funext fun j => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
        rw [hs]; exact Submodule.smul_mem _ r hX

/-- Extract coefficient `α` (on `S ∪ F₀`, where `α.support ⊆ S`) of a single
ROABP interval `[0, b)` as a `sharedAltProd` over the maximal contiguous intervals separated by
`S ∩ π([0, b))`. -/
theorem intervalProd_extractSubset_as_sharedAltProd {K : Type*} [Field K] {n d w M : ℕ}
    (P : UnknownOrderROABP K n d w) (S F₀ : Finset (Fin n))
    {b : ℕ} (α : Fin M → (Fin n →₀ ℕ)) (hα : ∀ j, (α j).support ⊆ S)
    (hαb : ∀ j v, v ∈ (α j).support → (P.order.symm v).val < b) :
    ∃ (ivs : List (ℕ × ℕ)) (Cs : Fin M → List (Matrix (Fin w) (Fin w) K)),
      ivs.length ≤ S.card + 1 ∧ (∀ iv ∈ ivs, iv.fst ≤ iv.snd ∧ iv.snd ≤ b) ∧
      (∀ j, (Cs j).length = ivs.length) ∧
      (ivs.map fun iv => (Finset.univ : Finset (Fin n)).filter fun v =>
        v ∉ S ∧ v ∉ F₀ ∧ iv.fst ≤ (P.order.symm v).val ∧ (P.order.symm v).val < iv.snd).Pairwise
        Disjoint ∧ (∀ (j : Fin M) (i k : Fin w),
        extractSubsetCoeff (S ∪ F₀) (α j) (P.intervalProd 0 b i k) = sharedAltProd 1
            ((ivs.map fun iv => shiftedFrozenInterval P 0 F₀ iv.fst iv.snd).zip (Cs j)) i k) ∧
      (∀ iv ∈ ivs, ∀ t : Fin n, iv.fst ≤ t.val → t.val < iv.snd → P.order t ∉ S) := by
  classical
  -- Induct on a sorted list of positions `pos` of `S` inside `[0, b)`.
  let pos : List (Fin n) := (List.finRange n).filter fun t =>
    decide (t.val < b ∧ P.order t ∈ S)
  let hlayer_coeff : ∀ (t : Fin n) (e : ℕ),
      Matrix (Fin w) (Fin w) K := fun t e => (P.layer t).map fun q => q.coeff e
  have hbuild : ∀ (l : List (Fin n)) (start : ℕ), start ≤ b →
      l.Pairwise (fun x y => x.val < y.val) →
      (∀ t ∈ l, start ≤ t.val ∧ t.val < b ∧ P.order t ∈ S) →
      (∀ t : Fin n, start ≤ t.val → t.val < b → P.order t ∈ S → t ∈ l) →
      ∃ (ivs : List (ℕ × ℕ)) (Cs : Fin M → List (Matrix (Fin w) (Fin w) K)),
        ivs.length = l.length + 1 ∧ (∀ iv ∈ ivs, start ≤ iv.fst ∧ iv.fst ≤ iv.snd ∧ iv.snd ≤ b) ∧
        (∀ j, (Cs j).length = ivs.length) ∧
        (ivs.map fun iv => (Finset.univ : Finset (Fin n)).filter fun v =>
          v ∉ S ∧ v ∉ F₀ ∧ iv.fst ≤ (P.order.symm v).val ∧ (P.order.symm v).val < iv.snd).Pairwise
          Disjoint ∧ (∀ (j : Fin M) (i k : Fin w),
          extractSubsetCoeff (S ∪ F₀) ((α j).filter fun v =>
            start ≤ (P.order.symm v).val ∧ (P.order.symm v).val < b)
            (P.intervalProd start b i k) = sharedAltProd 1
            ((ivs.map fun iv => shiftedFrozenInterval P 0 F₀ iv.fst iv.snd).zip (Cs j)) i k) ∧
        (∀ iv ∈ ivs, ∀ t : Fin n, iv.fst ≤ t.val → t.val < iv.snd → P.order t ∉ S) := by
    intro l
    induction l with
    | nil =>
      intro start hsb _ _ hnone
      refine ⟨[(start, b)], fun _ => [1], rfl, ?_, fun _ => rfl, List.pairwise_singleton _ _,
        ?_, ?_⟩
      · intro iv hiv; rw [List.mem_singleton.mp hiv]; exact ⟨le_rfl, hsb, le_rfl⟩
      · intro j i k
        simp only [List.map_singleton, List.zip_cons_cons, List.zip_nil_left, sharedAltProd]
        rw [show (1 : Matrix (Fin w) (Fin w) K).map (C : K →+* MvPolynomial (Fin n) K) = 1 from
            Matrix.ext fun _ _ => by simp [Matrix.one_apply], Matrix.one_mul, Matrix.mul_one]
        have hα0 : (α j).filter (fun v => start ≤ (P.order.symm v).val ∧
            (P.order.symm v).val < b) = 0 := by
          ext v; simp only [Finsupp.filter_apply, Finsupp.coe_zero, Pi.zero_apply]
          split_ifs with hv
          · exact by_contra fun h => by
              have hS : v ∈ S := hα j (Finsupp.mem_support_iff.mpr h)
              have := hnone (P.order.symm v) hv.left hv.right (by rwa [Equiv.apply_symm_apply])
              exact List.not_mem_nil this
          · rfl
        rw [hα0]; refine MvPolynomial.ext _ _ fun η => ?_
        rw [coeff_extractSubsetCoeff (S ∪ F₀) (by simp), zero_add]
        simp only [shiftedFrozenInterval, Matrix.map_apply]
        have hsf_coeff : ∀ f : MvPolynomial (Fin n) K, (shiftFreeze (0 : Fin n → K) F₀ f).coeff η =
              if Disjoint η.support F₀ then f.coeff η else 0 := fun f => by
          have heq : shiftFreeze (0 : Fin n → K) F₀ f =
              MvPolynomial.aeval (fun v => if v ∈ F₀ᶜ then (X v : MvPolynomial (Fin n) K) else 0)
                f := by
            congr 1; ext v; simp [shiftFreeze]
          rw [heq]
          by_cases hηF : Disjoint η.support F₀
          · rw [ite_eq_left hηF]
            exact coeff_kill_outside F₀ᶜ f fun v hv =>
              Finset.mem_compl.mpr (Finset.disjoint_left.mp hηF hv)
          · rw [ite_eq_right hηF]; rw [MvPolynomial.as_sum f, map_sum, coeff_sum]
            refine Finset.sum_eq_zero fun d _ => ?_
            rw [aeval_monomial, algebraMap_eq]
            by_cases hd : d.support ⊆ F₀ᶜ
            · have hp : d.prod (fun v r => (if v ∈ F₀ᶜ then (X v : MvPolynomial (Fin n) K)
                  else 0) ^ r) = monomial d 1 := by
                rw [monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod]
                exact Finset.prod_congr rfl fun v hv => by rw [ite_eq_left (hd hv)]
              rw [hp, C_mul_monomial, mul_one, coeff_monomial]
              split_ifs with hde
              · subst hde; exfalso; apply hηF; rw [Finset.disjoint_left]; intro v hv
                exact Finset.mem_compl.mp (hd hv)
              · rfl
            · obtain ⟨v, hvd, hvnot⟩ := Finset.not_subset.mp hd
              rw [Finsupp.prod, Finset.prod_eq_zero hvd (by
                rw [ite_eq_right hvnot, zero_pow (Finsupp.mem_support_iff.mp hvd)]), mul_zero]; rfl
        rw [hsf_coeff]
        by_cases hηF : Disjoint η.support F₀
        · rw [ite_eq_left hηF]
          by_cases hηS : Disjoint η.support S
          · rw [ite_eq_left (Finset.disjoint_union_right.mpr ⟨hηS, hηF⟩)]
          · rw [ite_eq_right fun h => hηS (h.mono_right Finset.subset_union_left)]
            symm; by_contra hc; obtain ⟨v, hvη, hvS⟩ := Finset.not_disjoint_iff.mp hηS
            have hvt := shiftedFrozenInterval_coeff_zero_outside P 0 ∅ start b (x := v)
            have hsf0 : P.intervalProd start b = shiftedFrozenInterval P 0 ∅ start b :=
              (shiftedFrozenInterval_zero_empty P start b).symm
            rw [hsf0] at hc
            have h1 : start ≤ (P.order.symm v).val := by_contra fun h =>
              Finsupp.mem_support_iff.mp hvη (hvt (Or.inr (Or.inl (not_le.mp h))) i k η hc)
            have h2 : (P.order.symm v).val < b := by_contra fun h =>
              Finsupp.mem_support_iff.mp hvη (hvt (Or.inr (Or.inr (not_lt.mp h))) i k η hc)
            exact List.not_mem_nil (hnone (P.order.symm v) h1 h2 (by rwa [Equiv.apply_symm_apply]))
        · rw [ite_eq_right hηF, ite_eq_right fun h => hηF (h.mono_right Finset.subset_union_right)]
      · intro iv hiv t ht1 ht2 hS; rw [List.mem_singleton.mp hiv] at ht1 ht2
        exact List.not_mem_nil (hnone t ht1 ht2 hS)
    | cons t ts ih =>
      intro start hsb hpw hmem hnone; obtain ⟨hst, htb, htS⟩ := hmem t (List.mem_cons_self ..)
      have hpw_t := List.pairwise_cons.mp hpw
      obtain ⟨ivs_r, Cs_r, hlen_r, hbd_r, hClen_r, hdisj_r, heq_r, hnoS_r⟩ :=
        ih (t.val + 1) htb hpw_t.right
          (fun x hx => ⟨hpw_t.left x hx, (hmem x (List.mem_cons_of_mem _ hx)).right⟩)
          (fun x h1 h2 hS => by
            have := hnone x (by omega) h2 hS
            rcases List.mem_cons.mp this with rfl | hxt
            · omega
            · exact hxt)
      refine ⟨(start, t.val) :: ivs_r, fun j => hlayer_coeff t (α j (P.order t)) :: Cs_r j,
        by simp [hlen_r], ?_, fun j => by simp [hClen_r j], ?_, ?_, ?_⟩
      · intro iv hiv
        rcases List.mem_cons.mp hiv with rfl | hr
        · exact ⟨le_rfl, hst, htb.le⟩
        · obtain ⟨h1, h2, h3⟩ := hbd_r iv hr; exact ⟨by omega, h2, h3⟩
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨?_, hdisj_r⟩
        rintro _ hmem_m; obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hmem_m
        obtain ⟨h1, _, _⟩ := hbd_r iv hiv; rw [Finset.disjoint_left]; intro v hv1 hv2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2; omega
      · intro j i k
        rw [List.map_cons, List.zip_cons_cons, sharedAltProd,
          show (1 : Matrix (Fin w) (Fin w) K).map (C : K →+* MvPolynomial (Fin n) K) = 1 from
            Matrix.ext fun _ _ => by simp [Matrix.one_apply], Matrix.one_mul]
        rw [← P.intervalProd_mul (b := t.val + 1) (by omega) htb,
          ← P.intervalProd_mul (b := t.val) hst (Nat.le_succ _)]
        have hhead_mat : ∀ r s, (P.intervalProd start t.val r s) =
            shiftedFrozenInterval P 0 ∅ start t.val r s := fun _ _ => by
          rw [shiftedFrozenInterval_zero_empty]
        have hα_split : (α j).filter (fun v => start ≤ (P.order.symm v).val ∧
            (P.order.symm v).val < b) = Finsupp.single (P.order t) (α j (P.order t)) +
              (α j).filter (fun v => t.val + 1 ≤ (P.order.symm v).val ∧
                (P.order.symm v).val < b) := by
          ext v; simp only [Finsupp.filter_apply, Finsupp.add_apply, Finsupp.single_apply]
          by_cases hvt : P.order t = v
          · subst hvt; rw [Equiv.symm_apply_apply]; simp [hst, htb]
          · rw [ite_eq_right hvt, zero_add]
            split_ifs with h1 h2 h3
            · rfl
            · exact by_contra fun h => by
                have hne_idx : (P.order.symm v).val ≠ t.val := fun he =>
                  hvt (by rw [← Equiv.apply_symm_apply P.order v, Fin.ext he])
                have hvS := hα j (Finsupp.mem_support_iff.mpr h)
                have hmem_l := hnone (P.order.symm v) h1.left h1.right
                  (by rwa [Equiv.apply_symm_apply])
                rcases List.mem_cons.mp hmem_l with heq | hts
                · exact hne_idx (congrArg Fin.val heq)
                · exact h2 ⟨hpw_t.left _ hts, h1.right⟩
            · exfalso; exact h1 ⟨by omega, h3.right⟩
            · rfl
        have hsupp_sub : ∀ (p : Fin n → Prop), ((α j).filter p).support ⊆ S ∪ F₀ := fun p v hv =>
          Finset.mem_union_left _ (hα j (Finsupp.mem_support_iff.mpr (by
            have := Finsupp.mem_support_iff.mp hv
            simp only [Finsupp.filter_apply] at this; split_ifs at this <;> tauto)))
        -- Compare coefficients directly at every `η`.
        refine MvPolynomial.ext _ _ fun η => ?_
        rw [coeff_extractSubsetCoeff (S ∪ F₀) (by
          intro v hv; refine Finset.mem_union_left _ (hα j (Finsupp.mem_support_iff.mpr ?_))
          have := Finsupp.mem_support_iff.mp hv
          simp only [Finsupp.filter_apply] at this; split_ifs at this <;> tauto)]
        have hsh_tail : sharedAltProd (hlayer_coeff t (α j (P.order t)))
            ((ivs_r.map fun iv => shiftedFrozenInterval P 0 F₀ iv.fst iv.snd).zip (Cs_r j)) =
            (hlayer_coeff t (α j (P.order t))).map C * sharedAltProd 1
              ((ivs_r.map fun iv => shiftedFrozenInterval P 0 F₀ iv.fst iv.snd).zip (Cs_r j)) := by
          have h1C : (1 : Matrix (Fin w) (Fin w) K).map (C : K →+* MvPolynomial (Fin n) K) = 1 :=
            Matrix.ext fun _ _ => by simp [Matrix.one_apply]
          cases (ivs_r.map fun iv => shiftedFrozenInterval P 0 F₀ iv.fst iv.snd).zip (Cs_r j) with
          | nil => simp only [sharedAltProd, h1C, Matrix.mul_one]
          | cons p ps => simp only [sharedAltProd, h1C, Matrix.one_mul, Matrix.mul_assoc]
        rw [hsh_tail]
        have hRHS_eq : ∀ r s, sharedAltProd 1
            ((ivs_r.map fun iv => shiftedFrozenInterval P 0 F₀ iv.fst iv.snd).zip (Cs_r j)) r s =
            extractSubsetCoeff (S ∪ F₀) ((α j).filter fun v =>
              t.val + 1 ≤ (P.order.symm v).val ∧ (P.order.symm v).val < b)
              (P.intervalProd (t.val + 1) b r s) := fun r s => (heq_r j r s).symm
        let V₁ : Finset (Fin n) := Finset.univ.filter fun v => (P.order.symm v).val < t.val
        let V₂ : Finset (Fin n) := Finset.univ.filter fun v => (P.order.symm v).val = t.val
        have hpart : ∀ (A B : Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) K)) (x : Fin n →₀ ℕ),
            (∀ r s d, (A r s).coeff d ≠ 0 → d.support ⊆ V₁) →
            (∀ r s d, (B r s).coeff d ≠ 0 → Disjoint d.support V₁) → ((A * B) i k).coeff x =
              ∑ r : Fin w, (A i r).coeff (x.filter (· ∈ V₁)) *
                (B r k).coeff (x.filter (· ∉ V₁)) := fun A B x hA hB => by
          have := congrFun (congrFun (coeff_mul_disjoint_mat A B V₁ hA hB x) i) k
          simpa only [matCoeff, Matrix.map_apply, Matrix.mul_apply] using this
        have hV1_L : ∀ r s d, (P.intervalProd start t.val r s).coeff d ≠ 0 → d.support ⊆ V₁ :=
          fun r s d hd v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, by_contra fun h =>
            Finsupp.mem_support_iff.mp hv (shiftedFrozenInterval_coeff_zero_outside P 0 ∅ start
              t.val (Or.inr (Or.inr (not_lt.mp h))) r s d (hhead_mat r s ▸ hd))⟩
        have hV1_R : ∀ r s d,
            ((P.intervalProd t.val (t.val + 1) * P.intervalProd (t.val + 1) b) r s).coeff d ≠ 0 →
            Disjoint d.support V₁ := fun r s d hd => by
          rw [P.intervalProd_mul (Nat.le_succ _) htb] at hd
          have hsf0 : P.intervalProd t.val b r s = shiftedFrozenInterval P 0 ∅ t.val b r s := by
            rw [shiftedFrozenInterval_zero_empty]
          rw [Finset.disjoint_left]; intro v hv hv1; have hlt := (Finset.mem_filter.mp hv1).right
          exact Finsupp.mem_support_iff.mp hv (shiftedFrozenInterval_coeff_zero_outside P 0 ∅
            t.val b (Or.inr (Or.inl hlt)) r s d (hsf0 ▸ hd))
        have hV1_sh : ∀ r s d,
            (shiftedFrozenInterval P 0 F₀ start t.val r s).coeff d ≠ 0 → d.support ⊆ V₁ :=
          fun r s d hd v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, by_contra fun h =>
            Finsupp.mem_support_iff.mp hv (shiftedFrozenInterval_coeff_zero_outside P 0 F₀ start
              t.val (Or.inr (Or.inr (not_lt.mp h))) r s d hd)⟩
        have hV1_shR : ∀ (r s : Fin w) (d : Fin n →₀ ℕ),
            (((hlayer_coeff t (α j (P.order t))).map (C : K →+* MvPolynomial (Fin n) K) *
              sharedAltProd 1 ((ivs_r.map fun iv => shiftedFrozenInterval P 0 F₀ iv.fst iv.snd).zip
                  (Cs_r j))) r s).coeff d ≠ 0 → Disjoint d.support V₁ := fun r s d hd => by
          simp only [Matrix.mul_apply, Matrix.map_apply, coeff_sum, coeff_C_mul] at hd
          obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
          have hq' := right_ne_zero_of_mul hq
          rw [hRHS_eq, coeff_extractSubsetCoeff (S ∪ F₀) (by
            intro v hv; refine Finset.mem_union_left _ (hα j (Finsupp.mem_support_iff.mpr ?_))
            have := Finsupp.mem_support_iff.mp hv
            simp only [Finsupp.filter_apply] at this; split_ifs at this <;> tauto)] at hq'
          split_ifs at hq' with hdisj_d
          · have hsf0 : P.intervalProd (t.val + 1) b q s =
                shiftedFrozenInterval P 0 ∅ (t.val + 1) b q s := by
              rw [shiftedFrozenInterval_zero_empty]
            rw [Finset.disjoint_left]; intro v hv hv1; have hlt := (Finset.mem_filter.mp hv1).right
            have h0 := shiftedFrozenInterval_coeff_zero_outside P 0 ∅ (t.val + 1) b (x := v)
              (Or.inr (Or.inl (Nat.lt_succ_of_lt hlt))) q s _ (hsf0 ▸ hq')
            rw [Finsupp.add_apply] at h0; exact Finsupp.mem_support_iff.mp hv (by omega)
          · exact absurd rfl hq'
        rw [hpart _ _ η hV1_sh hV1_shR]
        simp_rw [show ∀ r : Fin w,
            ((hlayer_coeff t (α j (P.order t))).map (C : K →+* MvPolynomial (Fin n) K) *
              sharedAltProd 1 ((ivs_r.map fun iv => shiftedFrozenInterval P 0 F₀ iv.fst iv.snd).zip
                  (Cs_r j))) r k = ∑ q : Fin w, C (hlayer_coeff t (α j (P.order t)) r q) *
              extractSubsetCoeff (S ∪ F₀) ((α j).filter fun v =>
                t.val + 1 ≤ (P.order.symm v).val ∧ (P.order.symm v).val < b)
                (P.intervalProd (t.val + 1) b q k) from fun r => by
          simp only [Matrix.mul_apply, Matrix.map_apply, hRHS_eq]]
        by_cases hη : Disjoint η.support (S ∪ F₀)
        · rw [ite_eq_left hη, Matrix.mul_assoc, hpart _ _ _ hV1_L hV1_R]
          have hα_v1 : ((α j).filter (fun v => start ≤ (P.order.symm v).val ∧
              (P.order.symm v).val < b) + η).filter (· ∈ V₁) = η.filter (· ∈ V₁) := by
            rw [hα_split]; ext v
            simp only [Finsupp.filter_apply, Finsupp.add_apply, Finsupp.single_apply, V₁,
              Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with hlt heq hge
            · subst heq; rw [Equiv.symm_apply_apply] at hlt; omega
            · subst heq; rw [Equiv.symm_apply_apply] at hlt; omega
            · omega
            · omega
            · rfl
          have hα_nv1 : ((α j).filter (fun v => start ≤ (P.order.symm v).val ∧
              (P.order.symm v).val < b) + η).filter (· ∉ V₁) =
              Finsupp.single (P.order t) (α j (P.order t)) +
                ((α j).filter (fun v => t.val + 1 ≤ (P.order.symm v).val ∧
                  (P.order.symm v).val < b) + η.filter (· ∉ V₁)) := by
            rw [hα_split]; ext v
            simp only [Finsupp.filter_apply, Finsupp.add_apply, Finsupp.single_apply, V₁,
              Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hvt : P.order t = v
            · subst hvt; rw [Equiv.symm_apply_apply]; simp
            · rw [ite_eq_right hvt, zero_add]; split_ifs <;> omega
          rw [hα_v1, hα_nv1]; refine Finset.sum_congr rfl fun r _ => ?_
          have hL_eq : (P.intervalProd start t.val i r).coeff (η.filter (· ∈ V₁)) =
              (shiftedFrozenInterval P 0 F₀ start t.val i r).coeff (η.filter (· ∈ V₁)) := by
            simp only [shiftedFrozenInterval, Matrix.map_apply]
            have heq : shiftFreeze (0 : Fin n → K) F₀ (P.intervalProd start t.val i r) =
                MvPolynomial.aeval (fun v => if v ∈ F₀ᶜ then (X v : MvPolynomial (Fin n) K) else 0)
                  (P.intervalProd start t.val i r) := by congr 1; ext v; simp [shiftFreeze]
            rw [heq, coeff_kill_outside]; intro v hv; refine Finset.mem_compl.mpr ?_
            have hvη : v ∈ η.support := Finsupp.mem_support_iff.mpr (by
              have := Finsupp.mem_support_iff.mp hv
              simp only [Finsupp.filter_apply] at this; split_ifs at this <;> tauto)
            exact Finset.disjoint_left.mp (hη.mono_right Finset.subset_union_right) hvη
          rw [hL_eq]; congr 1
          have hV2 : ∀ a c d, (P.intervalProd t.val (t.val + 1) a c).coeff d ≠ 0 →
              d.support ⊆ V₂ := fun a c d hd v hv => by
            have hsf0 : P.intervalProd t.val (t.val + 1) a c =
                shiftedFrozenInterval P 0 ∅ t.val (t.val + 1) a c := by
              rw [shiftedFrozenInterval_zero_empty]
            have h1 := by_contra fun h => Finsupp.mem_support_iff.mp hv
              (shiftedFrozenInterval_coeff_zero_outside P 0 ∅ t.val (t.val + 1)
                (Or.inr (Or.inl (not_le.mp h))) a c d (hsf0 ▸ hd))
            have h2 := by_contra fun h => Finsupp.mem_support_iff.mp hv
              (shiftedFrozenInterval_coeff_zero_outside P 0 ∅ t.val (t.val + 1)
                (Or.inr (Or.inr (not_lt.mp h))) a c d (hsf0 ▸ hd))
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩
          have hV2_R : ∀ a c d, (P.intervalProd (t.val + 1) b a c).coeff d ≠ 0 →
              Disjoint d.support V₂ := fun a c d hd => by
            have hsf0 : P.intervalProd (t.val + 1) b a c =
                shiftedFrozenInterval P 0 ∅ (t.val + 1) b a c := by
              rw [shiftedFrozenInterval_zero_empty]
            rw [Finset.disjoint_left]; intro v hv hv2; have heq := (Finset.mem_filter.mp hv2).right
            exact Finsupp.mem_support_iff.mp hv (shiftedFrozenInterval_coeff_zero_outside P 0 ∅
              (t.val + 1) b (Or.inr (Or.inl (by omega))) a c d (hsf0 ▸ hd))
          have hm2 := congrFun (congrFun (coeff_mul_disjoint_mat (P.intervalProd t.val (t.val + 1))
            (P.intervalProd (t.val + 1) b) V₂ hV2 hV2_R
            (Finsupp.single (P.order t) (α j (P.order t)) +
              ((α j).filter (fun v => t.val + 1 ≤ (P.order.symm v).val ∧
                (P.order.symm v).val < b) + η.filter (· ∉ V₁)))) r) k
          simp only [matCoeff, Matrix.map_apply] at hm2; rw [hm2, Matrix.mul_apply, coeff_sum]
          simp only [Matrix.map_apply]
          have hηt : η (P.order t) = 0 := by_contra fun h =>
            Finset.disjoint_left.mp hη (Finsupp.mem_support_iff.mpr h) (Finset.mem_union_left _ htS)
          have hfilt2 : (Finsupp.single (P.order t) (α j (P.order t)) +
              ((α j).filter (fun v => t.val + 1 ≤ (P.order.symm v).val ∧
                (P.order.symm v).val < b) + η.filter (· ∉ V₁))).filter (· ∈ V₂) =
              Finsupp.single (P.order t) (α j (P.order t)) := by
            ext v; simp only [Finsupp.filter_apply, Finsupp.add_apply, Finsupp.single_apply, V₂,
              Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hvt : P.order t = v
            · subst hvt; rw [Equiv.symm_apply_apply]; simp [hηt]
            · have hne : (P.order.symm v).val ≠ t.val := fun h =>
                hvt (by rw [← Equiv.apply_symm_apply P.order v, Fin.ext h])
              simp [hvt, hne]
          have hfiltn2 : (Finsupp.single (P.order t) (α j (P.order t)) +
              ((α j).filter (fun v => t.val + 1 ≤ (P.order.symm v).val ∧
                (P.order.symm v).val < b) + η.filter (· ∉ V₁))).filter (· ∉ V₂) =
              (α j).filter (fun v => t.val + 1 ≤ (P.order.symm v).val ∧
                (P.order.symm v).val < b) + η.filter (· ∉ V₁) := by
            ext v; simp only [Finsupp.filter_apply, Finsupp.add_apply, Finsupp.single_apply, V₂,
              Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hvt : P.order t = v
            · subst hvt; rw [Equiv.symm_apply_apply]; simp [hηt]
            · have hne : (P.order.symm v).val ≠ t.val := fun h =>
                hvt (by rw [← Equiv.apply_symm_apply P.order v, Fin.ext h])
              simp [hvt, hne]
          rw [hfilt2, hfiltn2]; refine Finset.sum_congr rfl fun q _ => ?_
          rw [coeff_C_mul, coeff_extractSubsetCoeff (S ∪ F₀) (by
          intro v hv; refine Finset.mem_union_left _ (hα j (Finsupp.mem_support_iff.mpr ?_))
          have := Finsupp.mem_support_iff.mp hv
          simp only [Finsupp.filter_apply] at this; split_ifs at this <;> tauto),
            ite_eq_left (hη.mono_left fun v hv => Finsupp.mem_support_iff.mpr (by
              have := Finsupp.mem_support_iff.mp hv
              simp only [Finsupp.filter_apply] at this; split_ifs at this <;> tauto))]
          congr 1; rw [P.intervalProd_singleton t]; simp only [Matrix.map_apply, hlayer_coeff]
          induction P.layer t r q using Polynomial.induction_on' with
          | add p₁ p₂ h1 h2 =>
            rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add,
              h1, h2]
          | monomial e c =>
            rw [Polynomial.aeval_monomial, algebraMap_eq, Polynomial.coeff_monomial,
              show C c * (X (P.order t) : MvPolynomial (Fin n) K) ^ e =
                monomial (Finsupp.single (P.order t) e) c by
                  simp [monomial_eq, Finsupp.prod_single_index], coeff_monomial]
            by_cases he : e = α j (P.order t)
            · subst he; simp
            · rw [ite_eq_right (fun h => he (by simpa using congrArg (fun g => g (P.order t)) h)),
                Finsupp.single_eq_of_ne (Ne.symm he)]
        · rw [ite_eq_right hη]; symm; obtain ⟨v, hvη, hvSF⟩ := Finset.not_disjoint_iff.mp hη
          refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hv1 : v ∈ V₁
          · apply mul_eq_zero_of_left; by_contra hc; have hlt := (Finset.mem_filter.mp hv1).right
            have hfv : (η.filter (· ∈ V₁)) v ≠ 0 := by
              rw [Finsupp.filter_apply, ite_eq_left hv1]; exact Finsupp.mem_support_iff.mp hvη
            rcases Finset.mem_union.mp hvSF with hvS | hvF
            · have hge : start ≤ (P.order.symm v).val := by_contra fun h =>
                hfv (shiftedFrozenInterval_coeff_zero_outside P 0 F₀ start t.val
                  (Or.inr (Or.inl (not_le.mp h))) i r _ hc)
              have hml := hnone (P.order.symm v) hge (by omega) (by rwa [Equiv.apply_symm_apply])
              rcases List.mem_cons.mp hml with heq | hts
              · have := congrArg Fin.val heq; omega
              · have := hpw_t.left _ hts; omega
            · exact hfv (shiftedFrozenInterval_coeff_zero_outside P 0 F₀ start t.val
                (Or.inl hvF) i r _ hc)
          · apply mul_eq_zero_of_right; rw [coeff_sum]; refine Finset.sum_eq_zero fun q _ => ?_
            rw [coeff_C_mul, coeff_extractSubsetCoeff (S ∪ F₀) (by
          intro v hv; refine Finset.mem_union_left _ (hα j (Finsupp.mem_support_iff.mpr ?_))
          have := Finsupp.mem_support_iff.mp hv
          simp only [Finsupp.filter_apply] at this; split_ifs at this <;> tauto),
              ite_eq_right fun h => Finset.disjoint_left.mp h (Finsupp.mem_support_iff.mpr (by
                rw [Finsupp.filter_apply, ite_eq_left hv1]; exact Finsupp.mem_support_iff.mp hvη))
                hvSF, mul_zero]
      · intro iv hiv x hx1 hx2 hS
        rcases List.mem_cons.mp hiv with rfl | hr
        · rcases List.mem_cons.mp (hnone x hx1 (by omega) hS) with rfl | hts
          · omega
          · have := hpw_t.left _ hts; omega
        · exact hnoS_r iv hr x hx1 hx2 hS
  obtain ⟨ivs, Cs, hlen, hbd, hClen, hdisj, heq, hnoS⟩ := hbuild pos 0 (Nat.zero_le b)
      (List.Pairwise.filter _ (List.pairwise_lt_finRange n))
      (fun t ht => by simp only [pos, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at ht; exact ⟨Nat.zero_le _, ht.left, ht.right⟩)
      (fun t _ htb htS => by simp [pos, htb, htS])
  have hpos_card : pos.length ≤ S.card := by
    have hnd : (pos.map P.order).Nodup := ((List.nodup_finRange n).filter _).map P.order.injective
    have hsub : (pos.map P.order).toFinset ⊆ S := fun v hv => by
      rw [List.mem_toFinset, List.mem_map] at hv; obtain ⟨t, ht, rfl⟩ := hv
      simp only [pos, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ht
      exact ht.right
    calc pos.length = (pos.map P.order).length := (List.length_map _).symm
      _ = (pos.map P.order).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ S.card := Finset.card_le_card hsub
  refine ⟨ivs, Cs, by omega, fun iv hiv => (hbd iv hiv).right, hClen, hdisj, ?_, hnoS⟩
  intro j i k
  have hfeq : (α j).filter (fun v => 0 ≤ (P.order.symm v).val ∧ (P.order.symm v).val < b) =
      α j := by
    ext v; simp only [Finsupp.filter_apply, Nat.zero_le, true_and]
    split_ifs with hlt
    · rfl
    · exact (by_contra fun h => hlt (hαb j v (Finsupp.mem_support_iff.mpr h))).symm
  rw [← hfeq]; exact heq j i k


end Cslib.Circuits.Arithmetic.SumROABPPit
