/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.Defs
public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Concentration
public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Generator
public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Model
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Finset.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.ConcentrationW2
import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.HittingLemmas
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Width-2 Interval Rank Preservation and Single-ROABP Hitting Set

This module establishes padded interval generic-rank preservation for unknown-order width-2 ROABPs
under the `2`-spike division-free Shpilka–Volkovich generator `svGen α 2` over **every** field
`F` and every field extension `E` equipped with an injective node map `α : Fin n → E`.

## Main results

- `intervalRankPreservation_svGen_two`: `svGenFrac α 2` preserves exact generic ranks of all
  padded intervals `[p, q] ⊆ [0, n + 1]` (including boundary endpoints `0` and `n + 1`).
- `aeval_svGen_two_ne_zero_single_w2`: sharp `K(1, 2) ≤ 2` formal hitting for single width-2
  unknown-order ROABPs over every field `F`.
- `exists_hittingSet_single_w2`: explicit finite hitting set of size `≤ 4 * n ^ 6 * d ^ 4` given
  any injection `Fin (minFieldSize n D) → E` (`1 ≤ n`, `1 ≤ d`, `D ≤ n * d`).
-/

public section

namespace Cslib.Circuits.Arithmetic.SumROABPPit

open MvPolynomial
open scoped Polynomial Matrix

/-! ### §1. Elementary `2 × 2` Specialization Helpers -/
private theorem det_map_algHom {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (φ : S →ₐ[R] T) {w : ℕ} (A : Matrix (Fin w) (Fin w) S) :
    (A.map φ).det = φ A.det := (φ.toRingHom.map_det A).symm

/-- Specialization at any point `a : Fin n → K` never increases the rank of a `2 × 2` matrix. -/
theorem rank_aeval_le_genericRank_w2 {F K : Type*} [Field F] [Field K] [Algebra F K] {n : ℕ}
    (A : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) F)) (a : Fin n → K) :
    (A.map (MvPolynomial.aeval a)).rank ≤ genericRank A := by
  by_cases h0 : genericRank A = 0
  · have hA : A = 0 := (genericRank_eq_zero_iff A).mp h0; subst hA
    have hm : (0 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) F)).map (MvPolynomial.aeval a) =
        0 := Matrix.ext fun _ _ => by simp only [Matrix.map_apply, Matrix.zero_apply, map_zero]
    rw [hm, (rank_eq_zero_iff_eq_zero _).mpr rfl]; exact Nat.zero_le _
  · by_cases h2 : genericRank A = 2
    · rw [h2]; exact rank_le_two _
    · have hle : genericRank A ≤ 2 := rank_le_two _
      have h1 : genericRank A = 1 := by omega
      have hd : A.det = 0 := ((genericRank_one_iff_two_by_two A).mp h1).right
      have hdm : (A.map (MvPolynomial.aeval a)).det = 0 := by rw [det_map_algHom, hd, map_zero]
      have hne2 : (A.map (MvPolynomial.aeval a)).rank ≠ 2 :=
        fun h => (rank_two_iff_det_ne_zero _).mp h hdm
      have hle' := rank_le_two (A.map (MvPolynomial.aeval a)); omega
private theorem aeval_svGen_ne_zero_of_at_most_two_vars {E : Type*} [Field E] {n : ℕ}
    {α : Fin n → E} (hα : Function.Injective α) {S : Set (Fin n)} {H : MvPolynomial (Fin n) E}
    (hH : H ≠ 0) (hsupp : H ∈ MvPolynomial.supported E S)
    (hS : S = ∅ ∨ (∃ x, S = {x}) ∨ (∃ x y, x ≠ y ∧ S = {x, y})) :
    MvPolynomial.aeval (svGen α 1) H ≠ 0 := by
  classical
  rcases hS with rfl | ⟨x, rfl⟩ | ⟨x, y, hxy, rfl⟩
  · obtain ⟨m, hm⟩ := support_nonempty.mpr hH
    have hm0 : m = 0 := by
      ext v; by_contra hv
      have hmv := (MvPolynomial.mem_vars_iff_mem_support v).mpr
        ⟨m, hm, Finsupp.mem_support_iff.mpr hv⟩
      exact Set.notMem_empty v (MvPolynomial.mem_supported.mp hsupp (Finset.mem_coe.mpr hmv))
    have hHc : H = C (H.coeff 0) := by
      rw [MvPolynomial.as_sum H, Finset.sum_eq_single 0]
      · simp
      · intro d hd hd0; exfalso; apply hd0; ext v; by_contra hv
        have hmv := (MvPolynomial.mem_vars_iff_mem_support v).mpr
          ⟨d, hd, Finsupp.mem_support_iff.mpr hv⟩
        exact Set.notMem_empty v (MvPolynomial.mem_supported.mp hsupp (Finset.mem_coe.mpr hmv))
      · intro hnot; exact absurd (hm0 ▸ hm) hnot
    rw [hHc, aeval_C, algebraMap_eq, ne_eq, C_eq_zero]
    exact fun hc => hH (by rw [hHc, hc, map_zero])
  · let q : E[X] := MvPolynomial.aeval (fun v : Fin n => if v = x then Polynomial.X else 0) H
    have hq_eq : Polynomial.aeval (X x : MvPolynomial (Fin n) E) q = H := by
      have h1 : ∀ f : MvPolynomial (Fin n) E, Polynomial.aeval (X x : MvPolynomial (Fin n) E)
            (MvPolynomial.aeval (fun v : Fin n => if v = x then Polynomial.X else 0) f) =
          MvPolynomial.aeval (fun v : Fin n => if v = x then (X x : MvPolynomial (Fin n) E) else 0)
            f := fun f => by
        induction f using MvPolynomial.induction_on with
        | C r =>
          rw [MvPolynomial.aeval_C (f := fun v : Fin n =>
            if v = x then (Polynomial.X : E[X]) else 0),
            Polynomial.algebraMap_eq, Polynomial.aeval_C, MvPolynomial.aeval_C]
        | add f₁ f₂ h1 h2 => rw [map_add, map_add, map_add, h1, h2]
        | mul_X f₁ v h1 =>
          rw [map_mul, map_mul, map_mul, h1]; congr 1; simp only [aeval_X]; split_ifs <;> simp
      rw [h1]
      refine (aeval_congr_of_coeff_zero (σ₂ := X) fun v ⟨m, hm, hmv⟩ => ?_).trans
        (MvPolynomial.aeval_X_left_apply H)
      have hvx : v = x := MvPolynomial.mem_supported.mp hsupp (Finset.mem_coe.mpr
        ((MvPolynomial.mem_vars_iff_mem_support v).mpr
          ⟨m, mem_support_iff.mpr hm, Finsupp.mem_support_iff.mpr hmv⟩))
      simp [hvx]
    have hq_ne : q ≠ 0 := fun hz => hH (by rw [← hq_eq, hz, map_zero])
    have hev : MvPolynomial.aeval (svGen α 1) H = Polynomial.aeval (svGen α 1 x) q := by
      rw [← hq_eq]
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ h1 h2 => rw [map_add, map_add, map_add, h1, h2]
      | monomial k r => simp [Polynomial.aeval_monomial, algebraMap_eq]
    rw [hev]; exact svGen_coord_transcendental le_rfl hα x hq_ne
  · let Q : MvPolynomial (Fin 2) E := MvPolynomial.aeval
      (fun v : Fin n => if v = x then (X 0 : MvPolynomial (Fin 2) E) else if v = y then X 1 else 0)
      H
    have hQ_eq : MvPolynomial.aeval ![X x, X y] Q = H := by
      have h1 : ∀ f : MvPolynomial (Fin n) E,
          MvPolynomial.aeval ![(X x : MvPolynomial (Fin n) E), X y]
            (MvPolynomial.aeval (fun v : Fin n =>
              if v = x then (X 0 : MvPolynomial (Fin 2) E) else if v = y then X 1 else 0) f) =
          MvPolynomial.aeval (fun v : Fin n =>
            if v = x then (X x : MvPolynomial (Fin n) E) else if v = y then X y else 0) f := by
        intro f; induction f using MvPolynomial.induction_on with
        | C r => rw [aeval_C, aeval_C, AlgHom.commutes]
        | add f₁ f₂ h1 h2 => rw [map_add, map_add, map_add, h1, h2]
        | mul_X f₁ v h1 =>
          rw [map_mul, map_mul, map_mul, h1]; congr 1; simp only [aeval_X]; split_ifs <;> simp
      rw [h1]
      refine (aeval_congr_of_coeff_zero (σ₂ := X) fun v ⟨m, hm, hmv⟩ => ?_).trans
        (MvPolynomial.aeval_X_left_apply H)
      have hv := MvPolynomial.mem_supported.mp hsupp (Finset.mem_coe.mpr
        ((MvPolynomial.mem_vars_iff_mem_support v).mpr
          ⟨m, mem_support_iff.mpr hm, Finsupp.mem_support_iff.mpr hmv⟩))
      rcases hv with rfl | rfl
      · simp
      · simp [hxy.symm]
    have hQ_ne : Q ≠ 0 := fun hz => hH (by rw [← hQ_eq, hz, map_zero])
    have hev : MvPolynomial.aeval (svGen α 1) H =
        MvPolynomial.aeval ![svGen α 1 x, svGen α 1 y] Q := by
      rw [← hQ_eq, ← AlgHom.comp_apply]
      exact congrArg (fun f : MvPolynomial (Fin 2) E →ₐ[E] _ => f Q)
        (by ext k; fin_cases k <;> simp)
    rw [hev]
    exact fun hz => hQ_ne ((algebraicIndependent_iff.mp
      (svGen_pair_algebraicIndependent le_rfl hα hxy)) Q hz)
private theorem aeval_X_mem_supported_singleton {E : Type*} [Field E] {n : ℕ} (v : Fin n)
    (p : E[X]) : Polynomial.aeval (X v : MvPolynomial (Fin n) E) p ∈
      MvPolynomial.supported E {v} := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial k r =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem ((MvPolynomial.supported E _).algebraMap_mem _)
      (pow_mem (MvPolynomial.mem_supported.mpr fun u hu => Set.mem_singleton_iff.mpr (by
        simpa only [Finset.mem_coe, MvPolynomial.vars_X, Finset.mem_singleton] using hu)) k)
private theorem paddedLayer_eval_sv1_rank {E : Type*} [Field E] {n d : ℕ}
    (P : UnknownOrderROABP E n d 2) {α : Fin n → E} (hα : Function.Injective α)
    (t : Fin (n + 2)) :
    ((P.paddedLayer t).map (MvPolynomial.aeval (svGenFrac α 1))).rank =
      genericRank (P.paddedLayer t) := by
  let R₁ := MvPolynomial (Fin 1 ⊕ Fin 1) E; let F₁ := FractionRing R₁
  have hmap_eq : (P.paddedLayer t).map (MvPolynomial.aeval (svGenFrac α 1)) =
      ((P.paddedLayer t).map (MvPolynomial.aeval (svGen α 1))).map (algebraMap R₁ F₁) :=
    Matrix.ext fun i j => by
      simp only [Matrix.map_apply]
      induction P.paddedLayer t i j using MvPolynomial.induction_on with
      | C r =>
        rw [aeval_C, aeval_C, IsScalarTower.algebraMap_apply E R₁ F₁, algebraMap_eq]
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
      | mul_X p v hp => rw [map_mul, map_mul, map_mul, aeval_X, aeval_X, hp]; rfl
  have hinj := IsFractionRing.injective R₁ F₁
  have hsupp_layer : ∀ i j, ∃ S : Set (Fin n), P.paddedLayer t i j ∈ MvPolynomial.supported E S ∧
      (S = ∅ ∨ ∃ x, S = {x}) := fun i j => by
    unfold UnknownOrderROABP.paddedLayer
    split_ifs with h0 hn
    · refine ⟨∅, ?_, Or.inl rfl⟩
      simp only [UnknownOrderROABP.leftBoundaryMat, Matrix.of_apply]
      split_ifs
      · exact (MvPolynomial.supported E ∅).algebraMap_mem _
      · exact zero_mem _
    · set s : Fin n := ⟨t.val - 1, by omega⟩
      refine ⟨{P.order s}, ?_, Or.inr ⟨P.order s, rfl⟩⟩
      simp only [Matrix.map_apply]; exact aeval_X_mem_supported_singleton _ _
    · refine ⟨∅, ?_, Or.inl rfl⟩
      simp only [UnknownOrderROABP.rightBoundaryMat, Matrix.of_apply]
      split_ifs
      · exact (MvPolynomial.supported E ∅).algebraMap_mem _
      · exact zero_mem _
  have hle := rank_aeval_le_genericRank_w2 (P.paddedLayer t) (svGenFrac α 1)
  refine le_antisymm hle ?_
  by_cases h0 : genericRank (P.paddedLayer t) = 0
  · rw [h0]; exact Nat.zero_le _
  · by_cases h2 : genericRank (P.paddedLayer t) = 2
    · rw [h2]; refine le_of_eq ((rank_two_iff_det_ne_zero _).mpr ?_).symm
      rw [hmap_eq, show (((P.paddedLayer t).map (MvPolynomial.aeval (svGen α 1))).map
          (algebraMap R₁ F₁)).det =
          algebraMap R₁ F₁ ((P.paddedLayer t).map (MvPolynomial.aeval (svGen α 1))).det from
        ((algebraMap R₁ F₁).map_det _).symm]
      have hdet_ne : (P.paddedLayer t).det ≠ 0 := (genericRank_two_iff_det_ne_zero _).mp h2
      obtain ⟨S0, hS0, hS0c⟩ := hsupp_layer 0 0
      have hdet_supp : ∃ S : Set (Fin n),
          (P.paddedLayer t).det ∈ MvPolynomial.supported E S ∧ (S = ∅ ∨ ∃ x, S = {x}) := by
        unfold UnknownOrderROABP.paddedLayer at hdet_ne ⊢
        split_ifs at hdet_ne ⊢ with h0' hn'
        · exfalso; apply hdet_ne
          simp [Matrix.det_fin_two, UnknownOrderROABP.leftBoundaryMat]
        · set s : Fin n := ⟨t.val - 1, by omega⟩
          refine ⟨{P.order s}, ?_, Or.inr ⟨P.order s, rfl⟩⟩
          rw [Matrix.det_fin_two]
          have hm : ∀ i j, ((P.layer s).map
              (Polynomial.aeval (X (P.order s) : MvPolynomial (Fin n) E))) i j ∈
              MvPolynomial.supported E {P.order s} := fun i j => by
            simp only [Matrix.map_apply]; exact aeval_X_mem_supported_singleton _ _
          exact sub_mem (mul_mem (hm 0 0) (hm 1 1)) (mul_mem (hm 0 1) (hm 1 0))
        · exfalso; apply hdet_ne
          simp [Matrix.det_fin_two, UnknownOrderROABP.rightBoundaryMat]
      obtain ⟨S, hS, hSc⟩ := hdet_supp
      have haev : MvPolynomial.aeval (svGen α 1) (P.paddedLayer t).det ≠ 0 :=
        aeval_svGen_ne_zero_of_at_most_two_vars hα hdet_ne hS (hSc.imp id Or.inl)
      intro hz; apply haev; rw [← det_map_algHom]; exact hinj (by rwa [map_zero])
    · have h1 : genericRank (P.paddedLayer t) = 1 := by
        have := rank_le_two ((P.paddedLayer t).map
          (algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E))))
        change genericRank (P.paddedLayer t) ≤ 2 at this; omega
      rw [h1]; have hne : P.paddedLayer t ≠ 0 := ((genericRank_one_iff_two_by_two _).mp h1).left
      obtain ⟨i, j, hij⟩ : ∃ i j : Fin 2, P.paddedLayer t i j ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (Matrix.ext fun i j => hall i j)
      obtain ⟨S, hS, hSc⟩ := hsupp_layer i j
      have haev : MvPolynomial.aeval (svGen α 1) (P.paddedLayer t i j) ≠ 0 :=
        aeval_svGen_ne_zero_of_at_most_two_vars hα hij hS (hSc.imp id Or.inl)
      have hmne : (P.paddedLayer t).map (MvPolynomial.aeval (svGenFrac α 1)) ≠ 0 := fun hz => by
        rw [hmap_eq] at hz
        exact haev (hinj (by
          simpa only [Matrix.map_apply, Matrix.zero_apply, map_zero] using
            congrFun (congrFun hz i) j))
      have hrne : ((P.paddedLayer t).map (MvPolynomial.aeval (svGenFrac α 1))).rank ≠ 0 :=
        fun hz => hmne ((rank_eq_zero_iff_eq_zero _).mp hz)
      omega
private theorem aeval_svGen_two_ne_zero_of_svGen_one {E : Type*} [Field E] {n : ℕ}
    {α : Fin n → E} {f : MvPolynomial (Fin n) E}
    (h1 : MvPolynomial.aeval (svGen α 1) f ≠ 0) :
    MvPolynomial.aeval (svGen α 2) f ≠ 0 := fun h2 => by
  apply h1
  let drop : MvPolynomial (Fin (1 + 1) ⊕ Fin (1 + 1)) E →ₐ[E] MvPolynomial (Fin 1 ⊕ Fin 1) E :=
    MvPolynomial.aeval fun v =>
      match v with
      | Sum.inl j =>
          if hj : j.val < 1 then (X (Sum.inl ⟨j.val, hj⟩) : MvPolynomial (Fin 1 ⊕ Fin 1) E) else 0
      | Sum.inr j =>
          if hj : j.val < 1 then (X (Sum.inr ⟨j.val, hj⟩) : MvPolynomial (Fin 1 ⊕ Fin 1) E) else 0
  have hd := congrArg drop (show MvPolynomial.aeval (svGen α (1 + 1)) f = 0 from h2)
  rw [map_zero, ← AlgHom.comp_apply] at hd
  have heq : drop.comp (MvPolynomial.aeval (svGen α (1 + 1))) = MvPolynomial.aeval (svGen α 1) :=
    MvPolynomial.algHom_ext fun i => by
      rw [AlgHom.comp_apply, aeval_X, aeval_X]; have h := aeval_dropRight_svGen α 1 1 i
      rw [← h]; congr 1; exact MvPolynomial.algHom_ext fun v => by cases v <;> simp [drop]
  rwa [heq] at hd
private theorem paddedLayer_eval_sv2_rank {E : Type*} [Field E] {n d : ℕ}
    (P : UnknownOrderROABP E n d 2) {α : Fin n → E} (hα : Function.Injective α)
    (t : Fin (n + 2)) :
    ((P.paddedLayer t).map (MvPolynomial.aeval (svGenFrac α 2))).rank =
      genericRank (P.paddedLayer t) := by
  let R₁ := MvPolynomial (Fin 1 ⊕ Fin 1) E; let F₁ := FractionRing R₁
  let R₂ := MvPolynomial (Fin 2 ⊕ Fin 2) E; let F₂ := FractionRing R₂
  have hinj1 := IsFractionRing.injective R₁ F₁; have hinj2 := IsFractionRing.injective R₂ F₂
  have hcomp : ∀ (K : ℕ) (f : MvPolynomial (Fin n) E), MvPolynomial.aeval (svGenFrac α K) f =
        algebraMap (MvPolynomial (Fin K ⊕ Fin K) E) _ (MvPolynomial.aeval (svGen α K) f) := by
    intro K f; induction f using MvPolynomial.induction_on with
    | C r =>
      rw [aeval_C, aeval_C,
        IsScalarTower.algebraMap_apply E (MvPolynomial (Fin K ⊕ Fin K) E) _, algebraMap_eq]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p v hp => rw [map_mul, map_mul, map_mul, aeval_X, aeval_X, hp]; rfl
  have h1 := paddedLayer_eval_sv1_rank P hα t
  refine le_antisymm (rank_aeval_le_genericRank_w2 _ _) ?_
  by_cases hr0 : genericRank (P.paddedLayer t) = 0
  · rw [hr0]; exact Nat.zero_le _
  · by_cases hr2 : genericRank (P.paddedLayer t) = 2
    · rw [hr2]; refine le_of_eq ((rank_two_iff_det_ne_zero _).mpr ?_).symm
      rw [det_map_algHom, hcomp 2]; have hd1 := (rank_two_iff_det_ne_zero _).mp (h1.trans hr2)
      rw [det_map_algHom, hcomp 1] at hd1
      have hd1' : MvPolynomial.aeval (svGen α 1) (P.paddedLayer t).det ≠ 0 :=
        fun hz => hd1 (by rw [hz, map_zero])
      intro hz; exact aeval_svGen_two_ne_zero_of_svGen_one hd1' (hinj2 (by rwa [map_zero]))
    · have hr1 : genericRank (P.paddedLayer t) = 1 := by
        have := rank_le_two ((P.paddedLayer t).map
          (algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E))))
        change genericRank (P.paddedLayer t) ≤ 2 at this; omega
      rw [hr1]; have hne1 := ((rank_one_iff_two_by_two _).mp (h1.trans hr1)).left
      obtain ⟨i, j, hij⟩ : ∃ i j : Fin 2,
          MvPolynomial.aeval (svGenFrac α 1) (P.paddedLayer t i j) ≠ 0 := by
        by_contra hall; push Not at hall; exact hne1 (Matrix.ext fun i j => hall i j)
      rw [hcomp 1] at hij
      have hne1' : MvPolynomial.aeval (svGen α 1) (P.paddedLayer t i j) ≠ 0 :=
        fun hz => hij (by rw [hz, map_zero])
      have hne2 : (P.paddedLayer t).map (MvPolynomial.aeval (svGenFrac α 2)) ≠ 0 := fun hz => by
        have hc := congrFun (congrFun hz i) j
        simp only [Matrix.map_apply, Matrix.zero_apply, hcomp 2] at hc
        exact aeval_svGen_two_ne_zero_of_svGen_one hne1' (hinj2 (by rwa [map_zero]))
      have : ((P.paddedLayer t).map (MvPolynomial.aeval (svGenFrac α 2))).rank ≠ 0 :=
        fun hz => hne2 ((rank_eq_zero_iff_eq_zero _).mp hz)
      omega
private theorem paddedLayer_coeff_zero_outside {E : Type*} [Field E] {n d w : ℕ}
    (P : UnknownOrderROABP E n d w) (t : Fin (n + 2)) {i j : Fin w} {m : Fin n →₀ ℕ}
    (hm : (P.paddedLayer t i j).coeff m ≠ 0) {v : Fin n} (hv : m v ≠ 0) :
    1 ≤ t.val ∧ t.val ≤ n ∧ (P.order.symm v).val + 1 = t.val := by
  unfold UnknownOrderROABP.paddedLayer at hm
  split_ifs at hm with h0 hn
  · exfalso; apply hm; simp only [UnknownOrderROABP.leftBoundaryMat, Matrix.of_apply]
    split_ifs
    · rw [coeff_C, ite_eq_right (fun h => hv (by rw [← h]; rfl))]
    · rfl
  · refine ⟨by omega, hn, ?_⟩
    set s : Fin n := ⟨t.val - 1, by omega⟩
    have hsup := aeval_X_mem_supported_singleton (P.order s) (P.layer s i j)
    have hveq : v = P.order s := MvPolynomial.mem_supported.mp hsup (Finset.mem_coe.mpr
      ((MvPolynomial.mem_vars_iff_mem_support v).mpr
        ⟨m, mem_support_iff.mpr hm, Finsupp.mem_support_iff.mpr hv⟩))
    rw [hveq, Equiv.symm_apply_apply]; dsimp only [s]; omega
  · exfalso; apply hm; simp only [UnknownOrderROABP.rightBoundaryMat, Matrix.of_apply]
    split_ifs
    · rw [coeff_C, ite_eq_right (fun h => hv (by rw [← h]; rfl))]
    · rfl
private theorem intervalProd_coeff_zero_outside {E : Type*} [Field E] {n d w : ℕ}
    (P : UnknownOrderROABP E n d w) {a b : ℕ} {i j : Fin w} {m : Fin n →₀ ℕ}
    (hm : (P.intervalProd a b i j).coeff m ≠ 0) {v : Fin n} (hv : m v ≠ 0) :
    a ≤ (P.order.symm v).val ∧ (P.order.symm v).val < b := by
  have hsf : P.intervalProd a b = shiftedFrozenInterval P 0 ∅ a b := Matrix.ext fun r s => by
    simp only [shiftedFrozenInterval, Matrix.map_apply]
    have h0 : shiftFreeze (0 : Fin n → E) ∅ = AlgHom.id E _ := by ext u; simp [shiftFreeze]
    rw [h0]; rfl
  rw [hsf] at hm
  exact ⟨by_contra fun h => hv (shiftedFrozenInterval_coeff_zero_outside P 0 ∅ a b
      (Or.inr (Or.inl (not_le.mp h))) i j m hm),
    by_contra fun h => hv (shiftedFrozenInterval_coeff_zero_outside P 0 ∅ a b
      (Or.inr (Or.inr (not_lt.mp h))) i j m hm)⟩
private theorem paddedIntervalProd_split_ends {E : Type*} [Field E] {n d w : ℕ}
    (P : UnknownOrderROABP E n d w) {t₁ t₂ : Fin (n + 2)} (hlt : t₁.val < t₂.val) :
    P.paddedIntervalProd t₁.val t₂.val =
      P.paddedLayer t₁ * P.intervalProd t₁.val (t₂.val - 1) * P.paddedLayer t₂ := by
  by_cases hadj : t₁.val + 1 = t₂.val
  · rw [show t₂.val - 1 = t₁.val by omega, P.intervalProd_empty le_rfl, Matrix.mul_one,
      ← P.paddedIntervalProd_mul (m := t₁.val) le_rfl (by omega),
      show t₁.val + 1 = t₂.val from hadj,
      P.paddedIntervalProd_singleton t₁, P.paddedIntervalProd_singleton t₂]
  · rw [← P.paddedIntervalProd_mul (m := t₂.val - 1) (by omega) (by omega),
      ← P.paddedIntervalProd_mul (m := t₁.val) le_rfl (by omega),
      show t₂.val - 1 + 1 = t₂.val by omega,
      P.paddedIntervalProd_singleton t₁, P.paddedIntervalProd_singleton t₂,
      P.paddedIntervalProd_eq_intervalProd (by omega)]
private theorem rank_eq_of_isUnit_mul_left {K : Type*} [Field K] {w : ℕ}
    {U A : Matrix (Fin w) (Fin w) K} (hU : IsUnit U) : (U * A).rank = A.rank := by
  obtain ⟨u, rfl⟩ := hU; refine le_antisymm (Matrix.rank_mul_le_right _ _) ?_
  calc A.rank = ((u⁻¹ : (Matrix (Fin w) (Fin w) K)ˣ).val * (u.val * A)).rank := by
        rw [← Matrix.mul_assoc, show (u⁻¹ : (Matrix (Fin w) (Fin w) K)ˣ).val * u.val = 1 from
          Units.ext_iff.mp (inv_mul_cancel u), Matrix.one_mul]
    _ ≤ (u.val * A).rank := Matrix.rank_mul_le_right _ _
private theorem rank_eq_of_isUnit_mul_right {K : Type*} [Field K] {w : ℕ}
    {A U : Matrix (Fin w) (Fin w) K} (hU : IsUnit U) : (A * U).rank = A.rank := by
  obtain ⟨u, rfl⟩ := hU; refine le_antisymm (Matrix.rank_mul_le_left _ _) ?_
  calc A.rank = ((A * u.val) * (u⁻¹ : (Matrix (Fin w) (Fin w) K)ˣ).val).rank := by
        rw [Matrix.mul_assoc, show u.val * (u⁻¹ : (Matrix (Fin w) (Fin w) K)ˣ).val = 1 from
          Units.ext_iff.mp (mul_inv_cancel u), Matrix.mul_one]
    _ ≤ (A * u.val).rank := Matrix.rank_mul_le_left _ _
private theorem paddedIntervalProd_isUnit_of_all_rank_two {E : Type*} [Field E] {n d : ℕ}
    (P : UnknownOrderROABP E n d 2) {α : Fin n → E} (hα : Function.Injective α)
    {p q : ℕ} (hq : q ≤ n + 1)
    (hall : ∀ t : Fin (n + 2), p ≤ t.val → t.val ≤ q → genericRank (P.paddedLayer t) = 2) :
    IsUnit ((P.paddedIntervalProd p q).map (MvPolynomial.aeval (svGenFrac α 2))) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  induction q with
  | zero =>
    by_cases hp : p = 0
    · subst hp; rw [P.paddedIntervalProd_singleton ⟨0, by omega⟩]
      exact (rank_two_iff_det_ne_zero _).mp
        ((paddedLayer_eval_sv2_rank P hα ⟨0, by omega⟩).trans (hall ⟨0, by omega⟩ le_rfl le_rfl))
    · have hnil : (List.finRange (n + 2)).filter
          (fun t => decide (p ≤ t.val ∧ t.val < 1)) = [] := by
        rw [List.filter_eq_nil_iff]; intro t _; simp only [decide_eq_true_eq]; omega
      rw [UnknownOrderROABP.paddedIntervalProd, hnil, List.map_nil, List.prod_nil,
        show (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) E)).map
          (MvPolynomial.aeval (svGenFrac α 2)) = 1 from
            Matrix.ext fun _ _ => by simp [Matrix.one_apply], Matrix.det_one]
      exact one_ne_zero
  | succ q ih =>
    by_cases hp : q + 1 < p
    · have hnil : (List.finRange (n + 2)).filter
          (fun t => decide (p ≤ t.val ∧ t.val < q + 2)) = [] := by
        rw [List.filter_eq_nil_iff]; intro t _; simp only [decide_eq_true_eq]; omega
      rw [UnknownOrderROABP.paddedIntervalProd, hnil, List.map_nil, List.prod_nil,
        show (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) E)).map
          (MvPolynomial.aeval (svGenFrac α 2)) = 1 from
            Matrix.ext fun _ _ => by simp [Matrix.one_apply], Matrix.det_one]
      exact one_ne_zero
    · by_cases hpe : p = q + 1
      · subst hpe; rw [P.paddedIntervalProd_singleton ⟨q + 1, by omega⟩]
        exact (rank_two_iff_det_ne_zero _).mp
          ((paddedLayer_eval_sv2_rank P hα ⟨q + 1, by omega⟩).trans
            (hall ⟨q + 1, by omega⟩ le_rfl le_rfl))
      · rw [← P.paddedIntervalProd_mul (m := q) (by omega) le_rfl,
          P.paddedIntervalProd_singleton ⟨q + 1, by omega⟩, det_map_algHom, Matrix.det_mul, map_mul]
        have h1 := ih (by omega) fun t h1 h2 => hall t h1 (by omega)
        have h2 := (rank_two_iff_det_ne_zero _).mp
          ((paddedLayer_eval_sv2_rank P hα ⟨q + 1, by omega⟩).trans
            (hall ⟨q + 1, by omega⟩ (by dsimp only; omega) le_rfl))
        rw [det_map_algHom] at h1 h2; exact mul_ne_zero h1 h2

/-! ### §2. Adjacent Rank-1 Pair Nonvanishing on `svGen α 2` -/
private theorem adj_pair_eval_sv2_ne_zero {E : Type*} [Field E] {n d : ℕ}
    (P : UnknownOrderROABP E n d 2) {α : Fin n → E} (hα : Function.Injective α)
    {t₁ t₂ : Fin (n + 2)} (hlt : t₁.val < t₂.val)
    (hr1 : genericRank (P.paddedLayer t₁) = 1) (hr2 : genericRank (P.paddedLayer t₂) = 1)
    (hmid : ∀ s : Fin n, t₁.val ≤ s.val → s.val < t₂.val - 1 →
      genericRank (P.paddedLayer ⟨s.val + 1, by omega⟩) = 2)
    (hne : P.paddedIntervalProd t₁.val t₂.val ≠ 0) :
    (P.paddedIntervalProd t₁.val t₂.val).map (MvPolynomial.aeval (svGenFrac α 2)) ≠ 0 := by
  classical
  let R₁ := MvPolynomial (Fin 1 ⊕ Fin 1) E; let F₁ := FractionRing R₁
  let R₂ := MvPolynomial (Fin 2 ⊕ Fin 2) E; let F₂ := FractionRing R₂
  let φ₁ : Fin n → F₁ := svGenFrac α 1; set M₁ := P.paddedLayer t₁
  set U := P.intervalProd t₁.val (t₂.val - 1); set M₂ := P.paddedLayer t₂
  rw [paddedIntervalProd_split_ends P hlt] at hne ⊢
  obtain ⟨i₀, j₀, m, hm⟩ : ∃ (i₀ j₀ : Fin 2) (m : Fin n →₀ ℕ), ((M₁ * U * M₂) i₀ j₀).coeff m ≠ 0 :=
    by_contra fun hall => by
      push Not at hall; exact hne (Matrix.ext fun i j => MvPolynomial.ext _ _ fun m => hall i j m)
  let inMid : Fin n → Prop := fun v => t₁.val ≤ (P.order.symm v).val ∧ (P.order.symm v).val <
    t₂.val - 1
  let mMid : Fin n →₀ ℕ := m.filter inMid; let mEnd : Fin n →₀ ℕ := m.filter fun v => ¬ inMid v
  -- Extract coefficient of `mMid` in the middle variables.
  let H : MvPolynomial (Fin n) E :=
    ∑ a : Fin 2, ∑ b : Fin 2, C ((U a b).coeff mMid) * (M₁ i₀ a * M₂ b j₀)
  have hH_coeff : H.coeff mEnd = ((M₁ * U * M₂) i₀ j₀).coeff m := by
    have hmul_eq : (M₁ * U * M₂) i₀ j₀ = ∑ a : Fin 2, ∑ b : Fin 2, U a b * (M₁ i₀ a * M₂ b j₀) := by
      simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hmul_eq]; simp only [H, coeff_sum, coeff_C_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    symm; rw [coeff_mul, Finset.sum_eq_single (mMid, mEnd)]
    · intro ⟨e₁, e₂⟩ he hne_p
      by_cases h1 : (U a b).coeff e₁ = 0
      · rw [h1, zero_mul]
      · by_cases h2 : (M₁ i₀ a * M₂ b j₀).coeff e₂ = 0
        · rw [h2, mul_zero]
        · exfalso; apply hne_p; have hsum := Finset.mem_antidiagonal.mp he
          have he₁_mid : ∀ v, e₁ v ≠ 0 → inMid v := fun v hv =>
            intervalProd_coeff_zero_outside P h1 hv
          have he₂_end : ∀ v, e₂ v ≠ 0 → ¬ inMid v := fun v hv hvm => by
            rw [coeff_mul] at h2
            obtain ⟨⟨c₁, c₂⟩, hc, hc_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
            have hcs := congrArg (fun f : Fin n →₀ ℕ => f v) (Finset.mem_antidiagonal.mp hc)
            simp only [Finsupp.add_apply] at hcs
            rcases (by omega : c₁ v ≠ 0 ∨ c₂ v ≠ 0) with hcv1 | hcv2
            · have := paddedLayer_coeff_zero_outside P t₁ (left_ne_zero_of_mul hc_ne) hcv1; omega
            · have := paddedLayer_coeff_zero_outside P t₂ (right_ne_zero_of_mul hc_ne) hcv2; omega
          have h1eq : e₁ = mMid := by
            ext v; simp only [mMid, Finsupp.filter_apply]
            have hsv := congrArg (fun f : Fin n →₀ ℕ => f v) hsum
            simp only [Finsupp.add_apply] at hsv
            split_ifs with hvm
            · have : e₂ v = 0 := by_contra fun h => he₂_end v h hvm
              omega
            · exact by_contra fun h => hvm (he₁_mid v h)
          exact Prod.ext h1eq (by
            ext v; simp only [mEnd, Finsupp.filter_apply]
            have hsv := congrArg (fun f : Fin n →₀ ℕ => f v) hsum
            simp only [Finsupp.add_apply] at hsv
            by_cases hvm : inMid v
            · rw [ite_eq_right (not_not.mpr hvm)]; exact by_contra fun h => he₂_end v h hvm
            · rw [ite_eq_left hvm]
              have : e₁ v = 0 := by_contra fun h => hvm (he₁_mid v h)
              omega)
    · intro hnot
      have hsum : mMid + mEnd = m := by
        ext v; simp only [mMid, mEnd, Finsupp.add_apply, Finsupp.filter_apply]
        split_ifs <;> omega
      exact absurd (Finset.mem_antidiagonal.mpr hsum) hnot
  have hH_ne : H ≠ 0 := fun hz => hm (by rw [← hH_coeff, hz]; rfl)
  -- `H` is supported in at most the two endpoint variables `{var(t₁), var(t₂)}`.
  have hH_ev1 : MvPolynomial.aeval φ₁ H ≠ 0 := by
    let S : Set (Fin n) := {v | (1 ≤ t₁.val ∧ t₁.val ≤ n ∧ (P.order.symm v).val + 1 = t₁.val) ∨
      (1 ≤ t₂.val ∧ t₂.val ≤ n ∧ (P.order.symm v).val + 1 = t₂.val)}
    have hH_supp : H ∈ MvPolynomial.supported E S := by
      rw [MvPolynomial.mem_supported]; intro v hv
      obtain ⟨e, he, hev⟩ := (MvPolynomial.mem_vars_iff_mem_support v).mp (Finset.mem_coe.mp hv)
      have he' := mem_support_iff.mp he; simp only [H, coeff_sum, coeff_C_mul] at he'
      obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero he'
      obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
      have hmul := right_ne_zero_of_mul hb; rw [coeff_mul] at hmul
      obtain ⟨⟨c₁, c₂⟩, hc, hc_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmul
      have hcs := congrArg (fun f : Fin n →₀ ℕ => f v) (Finset.mem_antidiagonal.mp hc)
      simp only [Finsupp.add_apply] at hcs; have hev' : e v ≠ 0 := Finsupp.mem_support_iff.mp hev
      rcases (by omega : c₁ v ≠ 0 ∨ c₂ v ≠ 0) with hcv1 | hcv2
      · exact Or.inl (paddedLayer_coeff_zero_outside P t₁ (left_ne_zero_of_mul hc_ne) hcv1)
      · exact Or.inr (paddedLayer_coeff_zero_outside P t₂ (right_ne_zero_of_mul hc_ne) hcv2)
    have hSc : S = ∅ ∨ (∃ x, S = {x}) ∨ (∃ x y, x ≠ y ∧ S = {x, y}) := by
      by_cases ht1 : 1 ≤ t₁.val ∧ t₁.val ≤ n <;> by_cases ht2 : 1 ≤ t₂.val ∧ t₂.val ≤ n
      · refine Or.inr (Or.inr ⟨P.order ⟨t₁.val - 1, by omega⟩, P.order ⟨t₂.val - 1, by omega⟩,
          fun he => by have := congrArg Fin.val (P.order.injective he); dsimp only at this; omega,
          Set.ext fun v => ?_⟩)
        simp only [S, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, ht1, ht2,
          true_and]
        constructor
        · rintro (h | h)
          · left; rw [← Equiv.apply_symm_apply P.order v]
            exact congrArg P.order (Fin.ext (by dsimp only; omega))
          · right; rw [← Equiv.apply_symm_apply P.order v]
            exact congrArg P.order (Fin.ext (by dsimp only; omega))
        · rintro (rfl | rfl) <;> [left; right] <;> (rw [Equiv.symm_apply_apply]; dsimp only; omega)
      · refine Or.inr (Or.inl ⟨P.order ⟨t₁.val - 1, by omega⟩, Set.ext fun v => ?_⟩)
        simp only [S, Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor
        · rintro (⟨_, _, h⟩ | ⟨h1, h2, _⟩)
          · rw [← Equiv.apply_symm_apply P.order v]
            exact congrArg P.order (Fin.ext (by dsimp only; omega))
          · exact absurd ⟨h1, h2⟩ ht2
        · rintro rfl; left
          exact ⟨ht1.left, ht1.right, by rw [Equiv.symm_apply_apply]; dsimp only; omega⟩
      · refine Or.inr (Or.inl ⟨P.order ⟨t₂.val - 1, by omega⟩, Set.ext fun v => ?_⟩)
        simp only [S, Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor
        · rintro (⟨h1, h2, _⟩ | ⟨_, _, h⟩)
          · exact absurd ⟨h1, h2⟩ ht1
          · rw [← Equiv.apply_symm_apply P.order v]
            exact congrArg P.order (Fin.ext (by dsimp only; omega))
        · rintro rfl; right
          exact ⟨ht2.left, ht2.right, by rw [Equiv.symm_apply_apply]; dsimp only; omega⟩
      · left; ext v; simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
        · exact ht1 ⟨h1, h2⟩
        · exact ht2 ⟨h1, h2⟩
    have h1 := aeval_svGen_ne_zero_of_at_most_two_vars hα hH_ne hH_supp hSc
    have hcf : MvPolynomial.aeval φ₁ H = algebraMap R₁ F₁ (MvPolynomial.aeval (svGen α 1) H) := by
      induction H using MvPolynomial.induction_on with
      | C r =>
        rw [aeval_C, aeval_C, IsScalarTower.algebraMap_apply E R₁ F₁, algebraMap_eq]
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
      | mul_X p v hp => rw [map_mul, map_mul, map_mul, aeval_X, aeval_X, hp]; rfl
    rw [hcf]; intro hz; exact h1 (IsFractionRing.injective R₁ F₁ (by rwa [map_zero]))
  -- Rank-1 constant evaluations of `M₁` and `M₂` at `φ₁`.
  set A₁ : Matrix (Fin 2) (Fin 2) F₁ := M₁.map (MvPolynomial.aeval φ₁)
  set A₂ : Matrix (Fin 2) (Fin 2) F₁ := M₂.map (MvPolynomial.aeval φ₁)
  have hA1_r1 : A₁.rank = 1 := (paddedLayer_eval_sv1_rank P hα t₁).trans hr1
  have hA2_r1 : A₂.rank = 1 := (paddedLayer_eval_sv1_rank P hα t₂).trans hr2
  obtain ⟨iL, jL, hA1_piv⟩ : ∃ iL jL : Fin 2, A₁ iL jL ≠ 0 := by
    by_contra hall; push Not at hall
    exact ((rank_one_iff_two_by_two A₁).mp hA1_r1).left (Matrix.ext fun i j => hall i j)
  obtain ⟨iR, jR, hA2_piv⟩ : ∃ iR jR : Fin 2, A₂ iR jR ≠ 0 := by
    by_contra hall; push Not at hall
    exact ((rank_one_iff_two_by_two A₂).mp hA2_r1).left (Matrix.ext fun i j => hall i j)
  have hA1_out := smul_eq_outer_of_det_zero A₁ ((rank_one_iff_two_by_two A₁).mp hA1_r1).right iL jL
  have hA2_out := smul_eq_outer_of_det_zero A₂ ((rank_one_iff_two_by_two A₂).mp hA2_r1).right iR jR
  -- Form shifted middle interval `Ush` over `F₁`.
  set PF₁ := P.baseChange (E := F₁); set q₁ : Fin 2 → F₁ := fun a => A₁ iL a
  set p₂ : Fin 2 → F₁ := fun b => A₂ b jR
  set Ush := shiftedFrozenInterval PF₁ φ₁ ∅ t₁.val (t₂.val - 1)
  let rowU : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin n) F₁) :=
    (Matrix.of fun (_ : Fin 1) a => (C : F₁ →+* MvPolynomial (Fin n) F₁) (q₁ a)) * Ush
  let Λ : Matrix (Fin 1) (Fin 2) F₁ →ₗ[F₁] F₁ :=
    { toFun := fun M => ∑ b : Fin 2, M 0 b * p₂ b
      map_add' := fun X Y => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r X => by
        simp only [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  -- Unshifted scalar product is nonzero at `mMid`, so `applyDualMat Λ rowU ≠ 0`.
  have hg_ne : applyDualMat Λ rowU ≠ 0 := by
    let unsh : MvPolynomial (Fin n) F₁ := ∑ a : Fin 2, ∑ b : Fin 2,
        C (q₁ a) * MvPolynomial.map (algebraMap E F₁) (U a b) * C (p₂ b)
    have hunsh_ne : unsh ≠ 0 := by
      have hc : (A₁ iL jL * A₂ iR jR) * MvPolynomial.aeval φ₁ H =
          A₁ i₀ jL * A₂ iR j₀ * unsh.coeff mMid := by
        simp only [H, unsh, map_sum, map_mul, aeval_C, coeff_sum, coeff_C_mul, mul_comm _ (C _),
          MvPolynomial.coeff_map, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have h1 := congrFun (congrFun hA1_out i₀) a; have h2 := congrFun (congrFun hA2_out b) j₀
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at h1 h2
        change A₁ iL jL * A₂ iR jR * (algebraMap E F₁ ((U a b).coeff mMid) * (A₁ i₀ a * A₂ b j₀)) =
          A₁ i₀ jL * A₂ iR j₀ * (p₂ b * (q₁ a * algebraMap E F₁ ((U a b).coeff mMid)))
        calc A₁ iL jL * A₂ iR jR * (algebraMap E F₁ ((U a b).coeff mMid) * (A₁ i₀ a * A₂ b j₀))
            = (A₁ iL jL * A₁ i₀ a) * (A₂ iR jR * A₂ b j₀) *
                algebraMap E F₁ ((U a b).coeff mMid) := by ring
          _ = (A₁ i₀ jL * A₁ iL a) * (A₂ b jR * A₂ iR j₀) *
                algebraMap E F₁ ((U a b).coeff mMid) := by rw [h1, h2]
          _ = A₁ i₀ jL * A₂ iR j₀ *
                (p₂ b * (q₁ a * algebraMap E F₁ ((U a b).coeff mMid))) := by ring
      intro hz; rw [hz] at hc; have h0 : (0 : MvPolynomial (Fin n) F₁).coeff mMid = 0 := rfl
      rw [h0, mul_zero] at hc; exact mul_ne_zero (mul_ne_zero hA1_piv hA2_piv) hH_ev1 hc
    have hshift_eq : shiftFreeze φ₁ ∅ unsh = applyDualMat Λ rowU := by
      refine MvPolynomial.ext _ _ fun d => ?_
      rw [coeff_applyDualMat]
      simp only [unsh, Λ, LinearMap.coe_mk, AddHom.coe_mk, rowU, matCoeff, Matrix.map_apply,
        Matrix.mul_apply, Matrix.of_apply, map_sum, map_mul, shiftFreeze, aeval_C, algebraMap_eq,
        Ush, shiftedFrozenInterval, PF₁, P.intervalProd_baseChange, coeff_sum, coeff_C_mul,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      rw [mul_comm _ (C (p₂ b)), coeff_C_mul, coeff_C_mul]; ring
    intro hz; apply hunsh_ne
    have hinv_s := congrArg (MvPolynomial.aeval fun v : Fin n => (X v : MvPolynomial (Fin n) F₁) -
      C (φ₁ v)) (hshift_eq.trans hz)
    rw [map_zero, ← AlgHom.comp_apply] at hinv_s
    have hid : (MvPolynomial.aeval fun v : Fin n => (X v : MvPolynomial (Fin n) F₁) -
        C (φ₁ v)).comp (shiftFreeze φ₁ ∅) = AlgHom.id F₁ _ := by
      ext v; simp [shiftFreeze]
    rwa [hid, AlgHom.id_apply] at hinv_s
  -- By strong `1`-concentration of `rowU`, pick `τ` with `τ.support.card ≤ 1` and coeff `≠ 0`.
  have hinv_mid : ∀ s : Fin n, t₁.val ≤ s.val → s.val < t₂.val - 1 →
      IsUnit ((PF₁.layer s).map (Polynomial.eval (φ₁ (PF₁.order s)))) := fun s hs1 hs2 => by
    have hr := (paddedLayer_eval_sv1_rank P hα ⟨s.val + 1, by omega⟩).trans (hmid s hs1 hs2)
    have hd := (rank_two_iff_det_ne_zero _).mp hr
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    convert hd using 2
    refine Matrix.ext fun i j => ?_
    simp only [PF₁, UnknownOrderROABP.baseChange, UnknownOrderROABP.paddedLayer,
      dite_eq_right (Nat.succ_ne_zero s.val), dite_eq_left (show s.val + 1 ≤ n by omega),
      Nat.add_sub_cancel, Matrix.map_apply]
    induction P.layer s i j using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.map_add, Polynomial.eval_add, map_add, map_add, hp, hq]
    | monomial k r =>
      rw [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.aeval_monomial,
        map_mul, map_pow, aeval_X, AlgHom.commutes]
  have hconc := invertible_w2_row_conc PF₁ φ₁ ∅ hinv_mid q₁
  obtain ⟨τ, hτ_card, hτ_ne⟩ : ∃ τ : Fin n →₀ ℕ, τ.support.card ≤ 1 ∧
      (applyDualMat Λ rowU).coeff τ ≠ 0 := by
    by_contra hall; push Not at hall; apply hg_ne
    refine MvPolynomial.ext _ _ fun d => ?_
    rw [show (0 : MvPolynomial (Fin n) F₁).coeff d = 0 from rfl, coeff_applyDualMat]
    exact (isStronglyConcentrated_iff_dual.mp hconc) Λ
      (fun τ hτ => by simpa only [coeff_applyDualMat] using hall τ hτ) d
  have hτ_inMid : ∀ v ∈ τ.support, inMid v := fun v hv => by
    have hcoeff_ne := hτ_ne; rw [coeff_applyDualMat] at hcoeff_ne
    have hrow_ne : matCoeff rowU τ ≠ 0 := fun hz => hcoeff_ne (by rw [hz, map_zero])
    obtain ⟨b, hb⟩ : ∃ b : Fin 2, (rowU 0 b).coeff τ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hrow_ne (Matrix.ext fun r b => by fin_cases r; exact hall b)
    simp only [rowU, Matrix.mul_apply, Matrix.of_apply, coeff_sum, coeff_C_mul] at hb
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    have hU_ne := right_ne_zero_of_mul ha; have htv : τ v ≠ 0 := Finsupp.mem_support_iff.mp hv
    exact ⟨by_contra fun h => htv (shiftedFrozenInterval_coeff_zero_outside PF₁ φ₁ ∅ t₁.val
        (t₂.val - 1) (Or.inr (Or.inl (not_le.mp h))) a b τ hU_ne),
      by_contra fun h => htv (shiftedFrozenInterval_coeff_zero_outside PF₁ φ₁ ∅ t₁.val
        (t₂.val - 1) (Or.inr (Or.inr (not_lt.mp h))) a b τ hU_ne)⟩
  -- Specialize `svGen α 2` into `MvPolynomial (Fin n) F₁` via spike 0 ↦ `φ₁`, 1 ↦ `τ.support`.
  let ψ : R₂ →ₐ[E] MvPolynomial (Fin n) F₁ := MvPolynomial.aeval fun v =>
    match v with
    | Sum.inl k =>
        if k.val = 0 then C (algebraMap R₁ F₁ (X (Sum.inl 0)))
        else if hne_s : τ.support.Nonempty then C (algebraMap E F₁ (α hne_s.choose))
        else 0
    | Sum.inr k =>
        if k.val = 0 then C (algebraMap R₁ F₁ (X (Sum.inr 0)))
        else if hne_s : τ.support.Nonempty then
          C (algebraMap E F₁ (lagrangeScale α hne_s.choose)⁻¹) * X hne_s.choose
        else 0
  have hψ_sv : ∀ u : Fin n, ψ (svGen α 2 u) =
      C (φ₁ u) + if u ∈ τ.support then X u else 0 := fun u => by
    rw [svGen, map_sum, Fin.sum_univ_two]; congr 1
    · change ψ (X (Sum.inr 0) * Polynomial.aeval (X (Sum.inl 0)) (lagrangeBasis α u)) =
        C (algebraMap R₁ F₁ (svGen α 1 u))
      rw [svGen, Fin.sum_univ_one, map_mul, map_mul, map_mul]; congr 1
      · dsimp only [ψ]; rw [aeval_X]; rfl
      · rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
          Polynomial.eval₂_eq_sum_range, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ => by
          rw [map_mul, map_pow, map_mul, map_pow, map_mul, map_pow, AlgHom.commutes,
            show ψ (X (Sum.inl 0)) = C (algebraMap R₁ F₁ (X (Sum.inl 0))) by
              dsimp only [ψ]; rw [aeval_X]; rfl, ← IsScalarTower.algebraMap_apply E R₁ F₁,
            IsScalarTower.algebraMap_apply E F₁ (MvPolynomial (Fin n) F₁), algebraMap_eq]
    · by_cases hne_s : τ.support.Nonempty
      · set v₀ := hne_s.choose; have hv₀ : v₀ ∈ τ.support := hne_s.choose_spec
        have hsing : ∀ w, w ∈ τ.support ↔ w = v₀ := fun w =>
          ⟨fun hw => by
            by_contra hne_w
            have h2c : ({w, v₀} : Finset (Fin n)).card = 2 := Finset.card_pair hne_w
            have hle : ({w, v₀} : Finset (Fin n)).card ≤ τ.support.card :=
              Finset.card_le_card (Finset.insert_subset hw (Finset.singleton_subset_iff.mpr hv₀))
            omega, fun h => h ▸ hv₀⟩
        have hite_eq : (if u ∈ τ.support then (X u : MvPolynomial (Fin n) F₁) else 0) =
            if u = v₀ then X u else 0 := by by_cases h : u = v₀ <;> simp [hsing, h]
        rw [map_mul, hite_eq]
        have hpe : ψ (Polynomial.aeval (X (Sum.inl 1)) (lagrangeBasis α u)) =
            C (algebraMap E F₁ ((lagrangeBasis α u).eval (α v₀))) := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
            map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun k _ => by
            rw [map_mul, map_pow, map_mul, map_pow, map_mul, map_pow,
              show ψ (X (Sum.inl 1)) = C (algebraMap E F₁ (α v₀)) by
                dsimp only [ψ]; rw [aeval_X]; simp [hne_s, v₀], algebraMap_eq, aeval_C,
              IsScalarTower.algebraMap_apply E F₁ (MvPolynomial (Fin n) F₁), algebraMap_eq]
        rw [hpe]
        rw [show ψ (X (Sum.inr 1)) = C (algebraMap E F₁ (lagrangeScale α v₀)⁻¹) * X v₀ by
          dsimp only [ψ]; rw [aeval_X]; simp [hne_s, v₀]]
        by_cases huv : u = v₀
        · rw [huv, ite_eq_left rfl, lagrangeBasis_eval_self]
          calc C (algebraMap E F₁ (lagrangeScale α v₀)⁻¹) * X v₀ *
                  C (algebraMap E F₁ (lagrangeScale α v₀))
              = C (algebraMap E F₁ ((lagrangeScale α v₀)⁻¹ * lagrangeScale α v₀)) * X v₀ := by
                  rw [map_mul, map_mul]; ring
            _ = X v₀ := by
                  rw [inv_mul_cancel₀ (lagrangeScale_ne_zero hα v₀), map_one, map_one, one_mul]
        · rw [ite_eq_right huv, lagrangeBasis_eval_ne α (Ne.symm huv), map_zero, map_zero, mul_zero]
      · have hemp : u ∉ τ.support := fun hu => hne_s ⟨u, hu⟩
        rw [ite_eq_right hemp, map_mul, show ψ (X (Sum.inr 1)) = 0 from by
            dsimp only [ψ]; rw [aeval_X]; simp [hne_s], zero_mul]
  -- Evaluate the `(iL, jR)` entry under `ψ`.
  intro hzero
  have hzero_poly : ((M₁ * U * M₂).map (MvPolynomial.aeval (svGen α 2))) iL jR = 0 := by
    have hc := congrFun (congrFun hzero iL) jR
    simp only [Matrix.map_apply, Matrix.zero_apply] at hc
    have hlift : MvPolynomial.aeval (svGenFrac α 2) ((M₁ * U * M₂) iL jR) =
        algebraMap R₂ F₂ (MvPolynomial.aeval (svGen α 2) ((M₁ * U * M₂) iL jR)) := by
      induction (M₁ * U * M₂) iL jR using MvPolynomial.induction_on with
      | C r =>
        rw [aeval_C, aeval_C, IsScalarTower.algebraMap_apply E R₂ F₂, algebraMap_eq]
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
      | mul_X p v hp => rw [map_mul, map_mul, map_mul, aeval_X, aeval_X, hp]; rfl
    rw [hlift] at hc; exact IsFractionRing.injective R₂ F₂ (by rwa [map_zero])
  have hψ0 := congrArg ψ hzero_poly; rw [map_zero] at hψ0; simp only [Matrix.map_apply] at hψ0
  let φψ : Fin n → MvPolynomial (Fin n) F₁ := fun u =>
    C (φ₁ u) + if u ∈ τ.support then X u else 0
  have hψ_comp : ∀ f : MvPolynomial (Fin n) E,
      ψ (MvPolynomial.aeval (svGen α 2) f) = MvPolynomial.aeval φψ f := fun f => by
    rw [← AlgHom.comp_apply]
    exact congrArg (fun g : MvPolynomial (Fin n) E →ₐ[E] _ => g f)
      (MvPolynomial.algHom_ext fun u => by
        simp only [AlgHom.comp_apply, aeval_X]; exact hψ_sv u)
  rw [hψ_comp] at hψ0
  have hlayer_c : ∀ (t : Fin (n + 2)) (ht : ∀ v ∈ τ.support, (P.order.symm v).val + 1 ≠ t.val)
      (r s : Fin 2), MvPolynomial.aeval φψ (P.paddedLayer t r s) =
        C (MvPolynomial.aeval φ₁ (P.paddedLayer t r s)) := fun t ht r s => by
    have hmap : ∀ f : MvPolynomial (Fin n) E,
        MvPolynomial.aeval φψ f = MvPolynomial.aeval φψ (MvPolynomial.map (algebraMap E F₁) f) :=
      fun f => by induction f using MvPolynomial.induction_on with
        | C c => simp [algebraMap_eq]
        | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
        | mul_X p v hp => rw [map_mul, map_mul, map_mul, map_X, aeval_X, aeval_X, hp]
    rw [hmap, aeval_congr_of_coeff_zero (σ₂ := fun u =>
        (C : F₁ →+* MvPolynomial (Fin n) F₁) (φ₁ u)) fun v ⟨d, hd, hdv⟩ => by
      rw [MvPolynomial.coeff_map] at hd
      obtain ⟨_, _, hv_eq⟩ :=
        paddedLayer_coeff_zero_outside P t (fun hz => hd (by rw [hz, map_zero])) hdv
      have hv_not : v ∉ τ.support := fun hm => ht v hm hv_eq
      dsimp only [φψ]; rw [ite_eq_right hv_not, add_zero]]
    induction P.paddedLayer t r s using MvPolynomial.induction_on with
    | C c => simp [algebraMap_eq]
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p v hp => rw [map_mul, map_mul, map_mul, map_mul, map_X, aeval_X, aeval_X, hp]
  have hM1_c : ∀ a : Fin 2, MvPolynomial.aeval φψ (M₁ iL a) = C (q₁ a) := fun a =>
    hlayer_c t₁ (fun v hm => by have := hτ_inMid v hm; omega) iL a
  have hM2_c : ∀ b : Fin 2, MvPolynomial.aeval φψ (M₂ b jR) = C (p₂ b) := fun b =>
    hlayer_c t₂ (fun v hm => by have := hτ_inMid v hm; omega) b jR
  let kill := MvPolynomial.aeval (R := F₁) fun u : Fin n =>
    if u ∈ τ.support then (X u : MvPolynomial (Fin n) F₁) else 0
  have hU_k : ∀ a b : Fin 2, MvPolynomial.aeval φψ (U a b) = kill (Ush a b) := fun a b => by
    simp only [U, Ush, shiftedFrozenInterval, PF₁, P.intervalProd_baseChange, Matrix.map_apply]
    induction P.intervalProd t₁.val (t₂.val - 1) a b using MvPolynomial.induction_on with
    | C r =>
      dsimp only [kill]
      rw [aeval_C, map_C, shiftFreeze, aeval_C, AlgHom.commutes,
        IsScalarTower.algebraMap_apply E F₁ (MvPolynomial (Fin n) F₁)]
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p v hp =>
      dsimp only [kill] at hp ⊢
      rw [map_mul, map_mul, map_mul, map_mul, map_X, aeval_X, shiftFreeze, aeval_X,
        ite_eq_right (Finset.notMem_empty v), map_add, aeval_X, aeval_C, algebraMap_eq,
        add_comm, hp]
      rfl
  have hkill_eq : MvPolynomial.aeval φψ ((M₁ * U * M₂) iL jR) = kill (applyDualMat Λ rowU) := by
    have hrhs : applyDualMat Λ rowU =
        ∑ b : Fin 2, (∑ a : Fin 2, C (q₁ a) * Ush a b) * C (p₂ b) := by
      refine MvPolynomial.ext _ _ fun d => ?_
      rw [coeff_applyDualMat]
      simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, rowU, matCoeff, Matrix.map_apply,
        Matrix.mul_apply, Matrix.of_apply, coeff_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_comm _ (C (p₂ b)), coeff_C_mul, mul_comm]; rfl
    rw [hrhs, map_sum]
    simp only [Matrix.mul_apply, map_sum, map_mul, hM1_c, hM2_c, hU_k, kill, aeval_C, algebraMap_eq]
  rw [hkill_eq] at hψ0
  have hc := coeff_kill_outside τ.support (applyDualMat Λ rowU) Finset.Subset.rfl
  rw [show MvPolynomial.aeval (fun i => if i ∈ τ.support then X i else 0) _ = 0 from hψ0] at hc
  exact hτ_ne hc.symm

/-! ### §3. Padded Interval Rank Preservation & Sharp Single-ROABP PIT (`K(1, 2) ≤ 2`) -/
private theorem prod_rank_one_of_list {E : Type*} [Field E] {n d : ℕ}
    (P : UnknownOrderROABP E n d 2) {α : Fin n → E} (hα : Function.Injective α)
    (t₀ : Fin (n + 2)) (rest : List (Fin (n + 2)))
    (hsort : (t₀ :: rest).Pairwise (fun a b => a.val < b.val))
    (hr1 : ∀ t ∈ t₀ :: rest, genericRank (P.paddedLayer t) = 1)
    (hmid : ∀ s : Fin (n + 2), t₀.val ≤ s.val →
      s.val ≤ ((t₀ :: rest).getLast (List.cons_ne_nil _ _)).val →
      s ∉ t₀ :: rest → genericRank (P.paddedLayer s) = 2)
    (hne : P.paddedIntervalProd t₀.val ((t₀ :: rest).getLast (List.cons_ne_nil _ _)).val ≠ 0) :
    ((P.paddedIntervalProd t₀.val ((t₀ :: rest).getLast (List.cons_ne_nil _ _)).val).map
      (MvPolynomial.aeval (svGenFrac α 2))).rank = 1 := by
  let F₂ := FractionRing (MvPolynomial (Fin 2 ⊕ Fin 2) E)
  let ev : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) E) → Matrix (Fin 2) (Fin 2) F₂ :=
    fun M => M.map (MvPolynomial.aeval (svGenFrac α 2))
  have hev_mul : ∀ A B, ev (A * B) = ev A * ev B := fun A B =>
    map_mul (RingHom.mapMatrix (MvPolynomial.aeval (svGenFrac α 2)).toRingHom) A B
  -- Unfold via direct induction on `rest` building a `List` of rank-1 matrices (Markov lemma).
  have hbuild : ∀ (a : Fin (n + 2)) (l : List (Fin (n + 2))),
      (a :: l).Pairwise (fun x y => x.val < y.val) →
      (∀ t ∈ a :: l, genericRank (P.paddedLayer t) = 1) → (∀ s : Fin (n + 2), a.val ≤ s.val →
        s.val ≤ ((a :: l).getLast (List.cons_ne_nil _ _)).val →
        s ∉ a :: l → genericRank (P.paddedLayer s) = 2) →
      P.paddedIntervalProd a.val ((a :: l).getLast (List.cons_ne_nil _ _)).val ≠ 0 →
      (ev (P.paddedIntervalProd a.val ((a :: l).getLast (List.cons_ne_nil _ _)).val)).rank = 1 := by
    intro a l
    have haux : ∀ (l : List (Fin (n + 2))) (a : Fin (n + 2)),
        (a :: l).Pairwise (fun x y => x.val < y.val) →
        (∀ t ∈ a :: l, genericRank (P.paddedLayer t) = 1) → (∀ s : Fin (n + 2), a.val ≤ s.val →
          s.val ≤ ((a :: l).getLast (List.cons_ne_nil _ _)).val →
          s ∉ a :: l → genericRank (P.paddedLayer s) = 2) →
        P.paddedIntervalProd a.val ((a :: l).getLast (List.cons_ne_nil _ _)).val ≠ 0 →
        ∃ M : List (Matrix (Fin 2) (Fin 2) F₂), M ≠ [] ∧
          M.prod = ev (P.paddedIntervalProd a.val ((a :: l).getLast (List.cons_ne_nil _ _)).val) ∧
          (∀ B ∈ M, B.rank = 1) ∧ (M.IsChain fun B C => (B * C).rank = 1) ∧
          (M.head! = ev (P.paddedLayer a)) := by
      intro l
      induction l with
      | nil =>
        intro a _ hr _ _
        refine ⟨[ev (P.paddedLayer a)], List.cons_ne_nil _ _, ?_, ?_, List.isChain_singleton _, rfl⟩
        · simp [P.paddedIntervalProd_singleton a]
        · intro B hB; rw [List.mem_singleton.mp hB]
          exact (paddedLayer_eval_sv2_rank P hα a).trans (hr a (List.mem_singleton_self a))
      | cons b bs ih =>
        intro a hs hr hm hne'
        have hab : a.val < b.val := (List.pairwise_cons.mp hs).left b (List.mem_cons_self ..)
        have hlast_eq : ((a :: b :: bs).getLast (List.cons_ne_nil _ _)) =
            (b :: bs).getLast (List.cons_ne_nil _ _) := rfl
        have hble : b.val ≤ ((b :: bs).getLast (List.cons_ne_nil _ _)).val := by
          cases bs with
          | nil => exact le_rfl
          | cons c cs =>
            have hmem := List.getLast_mem (List.cons_ne_nil c cs)
            exact ((List.pairwise_cons.mp (List.pairwise_cons.mp hs).right).left _ hmem).le
        have hne_tail : P.paddedIntervalProd b.val
            ((b :: bs).getLast (List.cons_ne_nil _ _)).val ≠ 0 := fun hz => hne' (by
          rw [hlast_eq, ← P.paddedIntervalProd_mul (m := b.val - 1) (by omega) (by omega),
            show b.val - 1 + 1 = b.val by omega, hz, Matrix.mul_zero])
        have hmid_ab : ∀ s : Fin (n + 2), a.val + 1 ≤ s.val → s.val ≤ b.val - 1 →
            genericRank (P.paddedLayer s) = 2 := fun s h1 h2 => hm s (by omega) (by omega)
          fun hmem => by
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · omega
            · rcases List.mem_cons.mp hmem' with rfl | hmem''
              · omega
              · have := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).right).left s hmem''
                omega
        obtain ⟨M, hMne, hMprod, hMr, hMch, hMhead⟩ := ih b (List.pairwise_cons.mp hs).right
          (fun t ht => hr t (List.mem_cons_of_mem a ht))
          (fun s h1 h2 hnot => hm s (by omega) h2 fun hmem => by
            rcases List.mem_cons.mp hmem with rfl | ht
            · omega
            · exact hnot ht) hne_tail
        cases M with
        | nil => exact absurd rfl hMne
        | cons C Cs =>
          dsimp only [List.head!_cons] at hMhead; subst hMhead
          let Uab := P.paddedIntervalProd (a.val + 1) (b.val - 1)
          have hU_unit : IsUnit (ev Uab) :=
            paddedIntervalProd_isUnit_of_all_rank_two P hα (by omega) hmid_ab
          have ha_r1 : (ev (P.paddedLayer a)).rank = 1 :=
            (paddedLayer_eval_sv2_rank P hα a).trans (hr a (List.mem_cons_self ..))
          have hb_r1 : (ev (P.paddedLayer b)).rank = 1 :=
            (paddedLayer_eval_sv2_rank P hα b).trans (hr b (by simp))
          have hne_ab : P.paddedIntervalProd a.val b.val ≠ 0 := fun hz => hne' (by
            rw [hlast_eq]
            by_cases hbl : b.val = ((b :: bs).getLast (List.cons_ne_nil _ _)).val
            · rw [← hbl]; exact hz
            · rw [← P.paddedIntervalProd_mul (m := b.val) hab.le (by omega), hz, Matrix.zero_mul])
          have hab_ev_ne : ev (P.paddedIntervalProd a.val b.val) ≠ 0 :=
            adj_pair_eval_sv2_ne_zero P hα hab (hr a (List.mem_cons_self ..)) (hr b (by simp))
              (fun s hs1 hs2 => hmid_ab ⟨s.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega))
              hne_ab
          have hprod_ab : ev (P.paddedLayer a) * (ev Uab * ev (P.paddedLayer b)) =
              ev (P.paddedIntervalProd a.val b.val) := by
            rw [← hev_mul, ← hev_mul, ← Matrix.mul_assoc]
            congr 1; rw [paddedIntervalProd_split_ends P hab]
            have hUe : Uab = P.intervalProd a.val (b.val - 1) :=
              P.paddedIntervalProd_eq_intervalProd (by omega)
            rw [hUe]
          have hpair_r1 : (ev (P.paddedLayer a) * (ev Uab * ev (P.paddedLayer b))).rank = 1 := by
            have hle : (ev (P.paddedLayer a) * (ev Uab * ev (P.paddedLayer b))).rank ≤ 1 :=
              (Matrix.rank_mul_le_left _ _).trans ha_r1.le
            have hne0 : (ev (P.paddedLayer a) * (ev Uab * ev (P.paddedLayer b))).rank ≠ 0 :=
              fun hz => hab_ev_ne (hprod_ab ▸ (rank_eq_zero_iff_eq_zero _).mp hz)
            omega
          refine ⟨ev (P.paddedLayer a) :: (ev Uab * ev (P.paddedLayer b)) :: Cs,
            List.cons_ne_nil _ _, ?_, ?_, ?_, rfl⟩
          · rw [List.prod_cons, List.prod_cons, Matrix.mul_assoc (ev Uab),
              show ev (P.paddedLayer b) * Cs.prod = (ev (P.paddedLayer b) :: Cs).prod from rfl,
              hMprod, ← hev_mul, ← hev_mul, hlast_eq]
            congr 1
            by_cases hadj : a.val + 1 = b.val
            · have hU1 : Uab = 1 := by
                rw [show Uab = P.intervalProd a.val (b.val - 1) from
                  P.paddedIntervalProd_eq_intervalProd (by omega), P.intervalProd_empty (by omega)]
              rw [hU1, Matrix.one_mul, ← P.paddedIntervalProd_singleton a,
                ← hadj, P.paddedIntervalProd_mul le_rfl (by omega)]
            · rw [← Matrix.mul_assoc, ← P.paddedIntervalProd_singleton a,
                P.paddedIntervalProd_mul le_rfl (by omega),
                show P.paddedIntervalProd b.val ((b :: bs).getLast (List.cons_ne_nil _ _)).val =
                  P.paddedIntervalProd (b.val - 1 + 1)
                    ((b :: bs).getLast (List.cons_ne_nil _ _)).val by
                      rw [show b.val - 1 + 1 = b.val by omega],
                P.paddedIntervalProd_mul (by omega) (by omega)]
          · intro X hX
            rcases List.mem_cons.mp hX with rfl | hX'
            · exact ha_r1
            · rcases List.mem_cons.mp hX' with rfl | hX''
              · exact (rank_eq_of_isUnit_mul_left hU_unit).trans hb_r1
              · exact hMr X (List.mem_cons_of_mem _ hX'')
          · rw [List.isChain_cons_cons]
            refine ⟨hpair_r1, ?_⟩
            cases Cs with
            | nil => exact List.isChain_singleton _
            | cons D Ds =>
              rw [List.isChain_cons_cons] at hMch ⊢; refine ⟨?_, hMch.right⟩
              rw [Matrix.mul_assoc]; exact (rank_eq_of_isUnit_mul_left hU_unit).trans hMch.left
    intro hs hr hm hne'; obtain ⟨M, hMne, hMprod, hMr, hMch, _⟩ := haux l a hs hr hm hne'
    rw [← hMprod]
    exact (rank_list_prod_eq_of_adjacent M hMne hMr (List.isChain_iff_getElem.mp hMch)).left
  exact hbuild t₀ rest hsort hr1 hmid hne

/-- **Width-2 padded interval rank preservation (all fields `F`):** Over **every** field `F` and
every field extension `E` equipped with an injective node map `α : Fin n → E`, the `2`-spike
division-free Shpilka–Volkovich generator `svGenFrac α 2` preserves the exact generic rank of
every padded interval `[p, q] ⊆ [0, n + 1]` (including boundary indices `0` and `n + 1`) of any
unknown-order width-2 ROABP `P`. -/
theorem intervalRankPreservation_svGen_two {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n d : ℕ} (P : UnknownOrderROABP F n d 2) {α : Fin n → E} (hα : Function.Injective α) :
    PreservesAllPaddedRanks (P.baseChange (E := E)) (svGenFrac α 2) := by
  classical
  set PE := P.baseChange (E := E); intro p q hpq hq
  refine le_antisymm (rank_aeval_le_genericRank_w2 _ _) ?_
  by_cases h0 : genericRank (PE.paddedIntervalProd p q) = 0
  · rw [h0]; exact Nat.zero_le _
  · have hno0 : ∀ t : Fin (n + 2), p ≤ t.val → t.val ≤ q → genericRank (PE.paddedLayer t) ≠ 0 :=
      fun t ht1 ht2 htz => h0 (by
        have hle : genericRank (PE.paddedIntervalProd p q) ≤ genericRank (PE.paddedLayer t) := by
          rw [← PE.paddedIntervalProd_singleton t]
          by_cases hpt : p = t.val <;> by_cases htq : t.val = q
          · rw [hpt, htq]
          · rw [hpt, ← PE.paddedIntervalProd_mul (m := t.val) le_rfl (by omega)]
            exact genericRank_le_of_mul_left _ _
          · rw [← htq, ← PE.paddedIntervalProd_mul (m := t.val - 1) (by omega) (by omega),
              show t.val - 1 + 1 = t.val by omega]
            exact genericRank_le_of_mul_right _ _
          · rw [← PE.paddedIntervalProd_mul (m := t.val) ht1 (by omega),
              ← PE.paddedIntervalProd_mul (m := t.val - 1) (by omega) (by omega),
              show t.val - 1 + 1 = t.val by omega]
            exact (genericRank_le_of_mul_left _ _).trans (genericRank_le_of_mul_right _ _)
        omega)
    set R1 : List (Fin (n + 2)) := (List.finRange (n + 2)).filter fun t =>
      decide (p ≤ t.val ∧ t.val ≤ q ∧ genericRank (PE.paddedLayer t) = 1)
    have hmem_R1 : ∀ t : Fin (n + 2), t ∈ R1 ↔
        p ≤ t.val ∧ t.val ≤ q ∧ genericRank (PE.paddedLayer t) = 1 := fun t => by
      simp [R1]
    have hr2_not_R1 : ∀ t : Fin (n + 2), p ≤ t.val → t.val ≤ q → t ∉ R1 →
        genericRank (PE.paddedLayer t) = 2 := fun t h1 h2 hnot => by
      have hne0 := hno0 t h1 h2
      have hne1 : genericRank (PE.paddedLayer t) ≠ 1 := fun h => hnot ((hmem_R1 t).mpr ⟨h1, h2, h⟩)
      have hle : genericRank (PE.paddedLayer t) ≤ 2 := rank_le_two _; omega
    cases hR1 : R1 with
    | nil =>
      have hu := paddedIntervalProd_isUnit_of_all_rank_two PE hα hq fun t h1 h2 =>
        hr2_not_R1 t h1 h2 (by rw [hR1]; simp)
      have hr2 : ((PE.paddedIntervalProd p q).map
          (MvPolynomial.aeval (svGenFrac α 2))).rank = 2 := (rank_two_iff_det_ne_zero _).mpr
          (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu))
      rw [hr2]; exact rank_le_two _
    | cons t₀ rest =>
      have hsort : (t₀ :: rest).Pairwise (fun a b => a.val < b.val) := by
        rw [← hR1]; exact List.Pairwise.filter _ (List.pairwise_lt_finRange (n + 2))
      have hgen_le1 : genericRank (PE.paddedIntervalProd p q) ≤ 1 := by
        have ht0 := (hmem_R1 t₀).mp (by rw [hR1]; exact List.mem_cons_self ..)
        rw [← ht0.right.right, ← PE.paddedIntervalProd_singleton t₀]
        by_cases hpt : p = t₀.val <;> by_cases htq : t₀.val = q
        · rw [hpt, htq]
        · rw [hpt, ← PE.paddedIntervalProd_mul (m := t₀.val) le_rfl (by omega)]
          exact genericRank_le_of_mul_left _ _
        · rw [← htq, ← PE.paddedIntervalProd_mul (m := t₀.val - 1) (by omega) (by omega),
            show t₀.val - 1 + 1 = t₀.val by omega]
          exact genericRank_le_of_mul_right _ _
        · rw [← PE.paddedIntervalProd_mul (m := t₀.val) ht0.left (by omega),
            ← PE.paddedIntervalProd_mul (m := t₀.val - 1) (by omega) (by omega),
            show t₀.val - 1 + 1 = t₀.val by omega]
          exact (genericRank_le_of_mul_left _ _).trans (genericRank_le_of_mul_right _ _)
      have hlast_mem := (hmem_R1 ((t₀ :: rest).getLast (List.cons_ne_nil _ _))).mp
        (by rw [hR1]; exact List.getLast_mem _)
      have ht0_mem := (hmem_R1 t₀).mp (by rw [hR1]; exact List.mem_cons_self ..)
      set tL := (t₀ :: rest).getLast (List.cons_ne_nil _ _)
      have ht0L : t₀.val ≤ tL.val := by
        cases rest with
        | nil => exact le_rfl
        | cons b bs =>
          exact ((List.pairwise_cons.mp hsort).left _ (List.getLast_mem (List.cons_ne_nil b bs))).le
      have hfull_ne : PE.paddedIntervalProd p q ≠ 0 :=
        fun hz => h0 ((genericRank_eq_zero_iff _).mpr hz)
      have hcore_ne : PE.paddedIntervalProd t₀.val tL.val ≠ 0 := fun hz => hfull_ne (by
        by_cases hp0 : p = t₀.val <;> by_cases hLq : tL.val = q
        · rwa [hp0, ← hLq]
        · rw [hp0, ← PE.paddedIntervalProd_mul (m := tL.val) ht0L (by omega), hz, Matrix.zero_mul]
        · rw [← hLq, ← PE.paddedIntervalProd_mul (m := t₀.val - 1) (by omega) (by omega),
            show t₀.val - 1 + 1 = t₀.val by omega, hz, Matrix.mul_zero]
        · rw [← PE.paddedIntervalProd_mul (m := tL.val) (by omega) (by omega),
            ← PE.paddedIntervalProd_mul (m := t₀.val - 1) (by omega) (by omega),
            show t₀.val - 1 + 1 = t₀.val by omega, hz, Matrix.mul_zero, Matrix.zero_mul])
      have hcore_r1 := prod_rank_one_of_list PE hα t₀ rest hsort
        (fun t ht => ((hmem_R1 t).mp (by rw [hR1]; exact ht)).right.right)
        (fun s h1 h2 hnot => hr2_not_R1 s (by omega) (by omega) (by rw [hR1]; exact hnot))
        hcore_ne
      have hev_mul : ∀ A B : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin n) E),
          (A * B).map (MvPolynomial.aeval (svGenFrac α 2)) =
            A.map (MvPolynomial.aeval (svGenFrac α 2)) *
              B.map (MvPolynomial.aeval (svGenFrac α 2)) := fun A B =>
        map_mul (RingHom.mapMatrix (MvPolynomial.aeval (svGenFrac α 2)).toRingHom) A B
      have huL : ∀ (hlt : p < t₀.val), IsUnit ((PE.paddedIntervalProd p (t₀.val - 1)).map
            (MvPolynomial.aeval (svGenFrac α 2))) := fun hlt =>
        paddedIntervalProd_isUnit_of_all_rank_two PE hα (by omega) fun s h1 h2 =>
          hr2_not_R1 s h1 (by omega) fun hmem => by
            rw [hR1] at hmem
            rcases List.mem_cons.mp hmem with rfl | hrest
            · omega
            · have := (List.pairwise_cons.mp hsort).left s hrest; omega
      have huR : ∀ (hlt : tL.val < q), IsUnit ((PE.paddedIntervalProd (tL.val + 1) q).map
            (MvPolynomial.aeval (svGenFrac α 2))) := fun hlt =>
        paddedIntervalProd_isUnit_of_all_rank_two PE hα hq fun s h1 h2 =>
          hr2_not_R1 s (by omega) h2 fun hmem => by
            rw [hR1] at hmem
            have hle_last : ∀ (l : List (Fin (n + 2))) (hne : l ≠ []),
                l.Pairwise (fun a b => a.val < b.val) → ∀ x ∈ l, x.val ≤ (l.getLast hne).val := by
              intro l
              induction l with
              | nil => intro h; exact absurd rfl h
              | cons a as ih =>
                intro _ hs x hx
                cases as with
                | nil => rw [List.mem_singleton.mp hx]; exact le_rfl
                | cons b bs =>
                  rcases List.mem_cons.mp hx with rfl | hxs
                  · exact ((List.pairwise_cons.mp hs).left _
                      (List.getLast_mem (List.cons_ne_nil b bs))).le
                  · exact ih (List.cons_ne_nil b bs) (List.pairwise_cons.mp hs).right x hxs
            have := hle_last (t₀ :: rest) (List.cons_ne_nil _ _) hsort s hmem; omega
      have hfull_r1 : ((PE.paddedIntervalProd p q).map
          (MvPolynomial.aeval (svGenFrac α 2))).rank = 1 := by
        by_cases hp0 : p = t₀.val <;> by_cases hLq : tL.val = q
        · rw [hp0, ← hLq]; exact hcore_r1
        · rw [hp0, ← PE.paddedIntervalProd_mul (m := tL.val) ht0L (by omega), hev_mul,
            rank_eq_of_isUnit_mul_right (huR (by omega))]
          exact hcore_r1
        · rw [← hLq, ← PE.paddedIntervalProd_mul (m := t₀.val - 1) (by omega) (by omega),
            show t₀.val - 1 + 1 = t₀.val by omega, hev_mul,
            rank_eq_of_isUnit_mul_left (huL (by omega))]
          exact hcore_r1
        · rw [← PE.paddedIntervalProd_mul (m := tL.val) (by omega) (by omega),
            ← PE.paddedIntervalProd_mul (m := t₀.val - 1) (by omega) (by omega),
            show t₀.val - 1 + 1 = t₀.val by omega, hev_mul, hev_mul,
            rank_eq_of_isUnit_mul_right (huR (by omega)),
            rank_eq_of_isUnit_mul_left (huL (by omega))]
          exact hcore_r1
      rw [hfull_r1]; exact hgen_le1

/-- **Sharp `K(1, 2) ≤ 2` formal hitting theorem (all fields `F`):** Every nonzero polynomial
computed by an unknown-order width-2 ROABP `P` over any field `F` remains nonzero after evaluating
at the `2`-spike division-free Shpilka–Volkovich generator `svGen α 2` over any field extension
`E` with injective node map `α : Fin n → E`. -/
theorem aeval_svGen_two_ne_zero_single_w2 {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n d : ℕ} (P : UnknownOrderROABP F n d 2) {α : Fin n → E} (hα : Function.Injective α)
    (hne : P.evalPoly ≠ 0) :
    MvPolynomial.aeval (svGen α 2) (MvPolynomial.map (algebraMap F E) P.evalPoly) ≠ 0 := by
  let R₂ := MvPolynomial (Fin 2 ⊕ Fin 2) E; let F₂ := FractionRing R₂
  have hpres := intervalRankPreservation_svGen_two P hα 0 (n + 1) (Nat.zero_le _) le_rfl
  set PE := P.baseChange (E := E)
  have hPE_ne : PE.evalPoly ≠ 0 := by
    rw [P.evalPoly_baseChange]
    exact fun h => hne (MvPolynomial.map_injective (algebraMap F E)
      (algebraMap F E).injective (by rwa [map_zero]))
  have hmat_ne : PE.paddedIntervalProd 0 (n + 1) ≠ 0 := fun h => hPE_ne (by
    have hc := congrFun (congrFun h 0) 0
    rwa [PE.paddedIntervalProd_full_apply 0 0, ite_eq_left ⟨rfl, rfl⟩] at hc)
  have hgr_ne : genericRank (PE.paddedIntervalProd 0 (n + 1)) ≠ 0 :=
    fun h => hmat_ne ((genericRank_eq_zero_iff _).mp h)
  have hev_ne : (PE.paddedIntervalProd 0 (n + 1)).map (MvPolynomial.aeval (svGenFrac α 2)) ≠ 0 :=
    fun h => hgr_ne (by rw [← hpres, h]; exact (rank_eq_zero_iff_eq_zero _).mpr rfl)
  intro hzero; apply hev_ne
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, PE.paddedIntervalProd_full_apply, Matrix.zero_apply]
  split_ifs
  · rw [P.evalPoly_baseChange]
    have hlift : ∀ f : MvPolynomial (Fin n) E, MvPolynomial.aeval (svGenFrac α 2) f =
        algebraMap R₂ F₂ (MvPolynomial.aeval (svGen α 2) f) := fun f => by
        induction f using MvPolynomial.induction_on with
        | C r => rw [aeval_C, aeval_C, IsScalarTower.algebraMap_apply E R₂ F₂, algebraMap_eq]
        | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
        | mul_X p v hp => rw [map_mul, map_mul, map_mul, aeval_X, aeval_X, hp]; rfl
    rw [hlift, hzero, map_zero]
  · exact map_zero _

/-- **Explicit deterministic polynomial-size black-box hitting set for single unknown-order width-2
ROABPs (all fields `F`):** Over any extension field `E` with injective `α : Fin n → E`,
`A.card ≥ D * (n - 1) + 1`, and `b` injective on `Finset.range (D + 1)`, the finite simplex set
`svHittingSet α 2 D A b` hits `sumROABPClass F n 1 d 2 D` with cardinality at most
`A.card ^ 2 * Nat.choose (D + 2) 2`. When `1 ≤ n`, `1 ≤ d`, `D ≤ n * d`, and
`A.card ≤ D * (n - 1) + 1`, the cardinality is at most `4 * n ^ 6 * d ^ 4`. -/
theorem isHittingSet_single_w2 {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n d D : ℕ} {α : Fin n → E} (hα : Function.Injective α)
    {A : Finset E} {b : ℕ → E}
    (hA : D * (n - 1) + 1 ≤ A.card) (hb : Set.InjOn b (Finset.range (D + 1))) :
    IsHittingSet (svHittingSet α 2 D A b)
      (MvPolynomial.map (algebraMap F E) '' sumROABPClass F n 1 d 2 D) ∧
    (svHittingSet α 2 D A b).card ≤ A.card ^ 2 * Nat.choose (D + 2) 2 := by
  refine ⟨isHittingSet_svHittingSet_of_aeval_ne_zero hA hb (fun _ hf => hf.right) ?_,
    card_svHittingSet_le α 2 D A b⟩
  rintro f ⟨⟨Ps, _, rfl⟩, _⟩ hf0; rw [Fin.sum_univ_one] at hf0 ⊢
  exact aeval_svGen_two_ne_zero_single_w2 (Ps 0) hα hf0

/-- Explicit `4 * n ^ 6 * d ^ 4` size-bounded hitting set existence given any injection
`enum : Fin (minFieldSize n D) → E` witnessing `|E| ≥ max(n, D + 1, D * (n - 1) + 1)`. -/
theorem exists_hittingSet_single_w2 {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n d D : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hD : D ≤ n * d)
    (enum : Fin (minFieldSize n D) → E) (henum : Function.Injective enum) :
    ∃ H : Finset (Fin n → E),
      IsHittingSet H (MvPolynomial.map (algebraMap F E) '' sumROABPClass F n 1 d 2 D) ∧
      H.card ≤ 4 * n ^ 6 * d ^ 4 := by
  obtain ⟨α, A, b, hα, hAc, hb⟩ := exists_grid_params_of_injective enum henum
  refine ⟨svHittingSet α 2 D A b, (isHittingSet_single_w2 hα hAc.ge hb).left, ?_⟩
  have hpoly := card_svHittingSet_poly_bound (K := 2) α A b hn hd hD hAc.le
  simpa only [show (2 : ℕ) ^ 2 = 4 from rfl, show 3 * 2 = 6 from rfl,
    show 2 * 2 = 4 from rfl] using hpoly

end Cslib.Circuits.Arithmetic.SumROABPPit
