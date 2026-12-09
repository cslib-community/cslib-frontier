/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.QuaternionicExpectation
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import CslibFrontier.Foundations.Algebra.Polynomial.RealStableBarrier
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quaternionic Lower-Root Interlacing Bounds

Establishes the quaternionic lower-root interlacing bound
`exists_quaternionic_interlacing_lambda_min_gt` (`λ_min > 1 - 2√(ε(1 - ε))`) via
`IsInterlacingFamily`, `expect_qdetCharPoly_eq_fold`, and the multivariate
`lower_shift_barrier` induction.

## Main results

* `Cslib.QuatMatrix.exists_support_minRoot_ge`: existence of a positive-probability support
  realization achieving `minRoot` at least that of the mixed characteristic polynomial.
* `Cslib.QuatMatrix.exists_quaternionic_interlacing_lambda_min_gt`: quaternionic lower-root
  interlacing bound (`1 - 2√(ε(1 - ε)) < λ_min`) for independent outer products `wᵢ wᵢ*`.
-/

public section

namespace Cslib.QuatMatrix

open _root_.Matrix Finset Polynomial MvPolynomial Cslib.RealStable Cslib.InterlacingFamilies
open scoped BigOperators ComplexOrder

section FoldRealRooted

private theorem isQuatHerm_posSemidef_avg {D M : ℕ} {ι : Fin M → Type*} [∀ i, Fintype (ι i)]
    (p : ∀ i, ι i → ℝ) (hp : ∀ i a, 0 ≤ p i a) (v : ∀ i, ι i → Fin D → Quaternion ℝ) (i : Fin M) :
    let H := ∑ a : ι i, p i a • quatOuter (v i a) (v i a)
    IsQuatHerm H ∧ (chiMat H).PosSemidef := by
  refine ⟨isQuatHerm_sum univ fun a _ => isQuatHerm_smul (p i a) (isQuatHerm_quatOuter _), ?_⟩
  rw [chiMat_sum]; refine Matrix.posSemidef_sum univ fun a _ => ?_
  rw [chiMat_smul]
  exact (chiMat_quatOuter_posSemidef (v i a)).smul (by rw [Complex.le_def]; simp [hp i a])

private theorem isTopX0_one_add_pderiv {D M : ℕ} {k : Fin (M + 1)} (hk : k ≠ 0)
    {p : MvPolynomial (Fin (M + 1)) ℝ} (hp : IsTopX0 D p) :
    IsTopX0 D (p + MvPolynomial.pderiv k p) := by
  obtain ⟨R, rfl, hR⟩ := hp
  have hpd : MvPolynomial.pderiv k (MvPolynomial.X 0 ^ D : MvPolynomial (Fin (M + 1)) ℝ) = 0 := by
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_apply, ite_eq_right hk.symm]
    simp
  refine ⟨R + MvPolynomial.pderiv k R, by rw [map_add, hpd, zero_add]; ring, fun m hm => ?_⟩
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hR m h
  · have hc : (MvPolynomial.pderiv k R).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp h
    rw [MvPolynomial.coeff_pderiv] at hc
    have h0 := hR _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hc))
    simpa [Finsupp.single_apply, hk.symm] using h0

private theorem isTopX0_foldr_one_add_pderiv {D M : ℕ} (l : List (Fin (M + 1)))
    (hl : ∀ k ∈ l, k ≠ 0) {p : MvPolynomial (Fin (M + 1)) ℝ} (hp : IsTopX0 D p) :
    IsTopX0 D (l.foldr (fun k q => q + MvPolynomial.pderiv k q) p) := by
  induction l with
  | nil => exact hp
  | cons k ks ih =>
    exact isTopX0_one_add_pderiv (hl k (by simp)) (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))

private theorem isRealStable_foldr_one_add_pderiv {N : ℕ} (l : List (Fin N))
    {p : MvPolynomial (Fin N) ℝ} (hp : p.IsRealStable) :
    (l.foldr (fun k q => q + MvPolynomial.pderiv k q) p).IsRealStable := by
  induction l with
  | nil => exact hp
  | cons _ _ ih => exact isRealStable_one_add_pderiv ih _

private theorem isRealRooted_negFlipPoly {D : ℕ} {p : Polynomial ℝ} (hp : IsRealRooted p)
    (hdeg : p.natDegree = D) :
    IsRealRooted (negFlipPoly D p) ∧ (negFlipPoly D p).natDegree = D := by
  obtain ⟨hm, hnd, hev⟩ := negFlipPoly_spec D hp.1 hdeg
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp.1 hp.2
  let sNeg : Multiset ℝ := p.roots.map Neg.neg
  have hfac : negFlipPoly D p = (sNeg.map fun a => Polynomial.X - Polynomial.C a).prod := by
    refine Polynomial.funext fun y => ?_
    conv_lhs => rw [hev, ← hprod]
    rw [Polynomial.eval_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map,
      Multiset.map_map, Multiset.map_map, ← hdeg, ← hp.2]
    simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    clear hp hdeg hm hnd hev hprod sNeg
    induction p.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
        Multiset.card_cons, pow_succ]
      linear_combination (-1 * (-y - a)) * ih
  have hrc : (negFlipPoly D p).roots.card = D := by
    rw [hfac, Polynomial.roots_multiset_prod_X_sub_C]
    dsimp only [sNeg]; rw [Multiset.card_map, hp.2, hdeg]
  exact ⟨⟨hm, hrc.trans hnd.symm⟩, hnd⟩

private theorem isRealRooted_negFlip_fold {D M : ℕ} {A₀ : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    (hA₀ : IsQuatHerm A₀) {H : Fin M → Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    (hH : ∀ i, IsQuatHerm (H i)) (hPSD : ∀ i, (chiMat (H i)).PosSemidef) :
    let q := negFlipPoly D (mvLine (listOneAddZero ((List.finRange M).map Fin.succ)
      (qdetMvPoly A₀ (Fin.cons 1 H))) 0 0)
    IsRealRooted q ∧ q.natDegree = D := by
  intro q
  let H' : Fin (M + 1) → Matrix (Fin D) (Fin D) (Quaternion ℝ) := Fin.cons 1 H
  have hH' : ∀ i : Fin (M + 1), IsQuatHerm (H' i) := Fin.cases (isQuatHerm_one D) hH
  have hPSD' : ∀ i : Fin (M + 1), (chiMat (H' i)).PosSemidef := fun i => by
    cases i using Fin.cases with
    | zero => dsimp only [H']; rw [Fin.cons_zero, chiMat_one]; exact .one
    | succ j => dsimp only [H']; rw [Fin.cons_succ]; exact hPSD j
  have hPD : (∑ i : Fin (M + 1), chiMat (H' i)).PosDef := by
    rw [Fin.sum_univ_succ]; dsimp only [H']; rw [Fin.cons_zero, chiMat_one]
    exact Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_sum univ fun i _ => hPSD i)
  have hl0 : ∀ k ∈ (List.finRange M).map Fin.succ, k ≠ 0 := fun k hk => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk; exact Fin.succ_ne_zero i
  let F := ((List.finRange M).map Fin.succ).foldr (fun k p => p + MvPolynomial.pderiv k p)
    (qdetMvPoly A₀ H')
  have hmv := mvLine_listOneAddZero_eq_foldr ((List.finRange M).map Fin.succ)
    ((List.nodup_finRange M).map fun _ _ h => Fin.succ_injective _ h) hl0 (qdetMvPoly A₀ H')
  have hFrs := isRealStable_foldr_one_add_pderiv ((List.finRange M).map Fin.succ)
    (isRealStable_qdetMvPoly hA₀ hH' hPSD' hPD).2.1
  obtain ⟨hFm, hFdeg⟩ := mvLine_zero_of_isTopX0
    (isTopX0_foldr_one_add_pderiv _ hl0 (isTopX0_qdetMvPoly_cons_one hA₀ hH))
  dsimp only [q]; rw [hmv]
  exact isRealRooted_negFlipPoly
    (isRealRooted_of_upperHalf_ne_zero hFm (mvLine_upperHalf_ne_zero hFrs 0 0 hFm.ne_zero)) hFdeg

end FoldRealRooted

section InterlacingDescent

private theorem prob_pos_sum_eq_one {α : Type*} [Fintype α] (prob : α → ℝ)
    (hnn : ∀ a, 0 ≤ prob a) (hsum : ∑ a : α, prob a = 1) :
    (∑ a : {a : α // 0 < prob a}, prob a.val = 1) ∧ Nonempty {a : α // 0 < prob a} := by
  classical
  have heq : ∑ a : {a : α // 0 < prob a}, prob a.val = ∑ a : α, prob a := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun a => 0 < prob a) (fun _ => by simp)]
    exact Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
      exact le_antisymm ha (hnn a)
  rw [heq, hsum]; refine ⟨rfl, ?_⟩
  by_contra hne; rw [not_nonempty_iff] at hne
  have h0 : ∑ a : {a : α // 0 < prob a}, prob a.val = 0 := Fintype.sum_empty _
  linarith

private def prefixExtEquiv {M r : ℕ} (S : Fin M → Type*) (hr : r < M)
    (τ : (j : Fin r) → S ⟨j.val, Nat.lt_trans j.isLt hr⟩) :
    S ⟨r, hr⟩ × ((j : {j : Fin M // r + 1 ≤ j.val}) → S j.val) ≃
      {g : (i : Fin M) → S i // ∀ j : Fin r, g ⟨j.val, Nat.lt_trans j.isLt hr⟩ = τ j} where
  toFun p := ⟨fun i => if h : i.val < r + 1 then extendPrefix hr τ p.fst ⟨i.val, h⟩
    else p.snd ⟨i, Nat.le_of_not_lt h⟩, fun j => by
      have hj1 : j.val < r + 1 := Nat.lt_succ_of_lt j.isLt
      simp only [hj1, ↓reduceDIte, extendPrefix, j.isLt]⟩
  invFun g := (g.val ⟨r, hr⟩, fun j => g.val j.val)
  left_inv p := by
    ext i
    · simp [extendPrefix]
    · have hi : ¬ i.val.val < r + 1 := by have := i.property; omega
      simp [hi]
  right_inv g := Subtype.ext <| funext fun i => by
    by_cases hlt : i.val < r
    · have h1 : i.val < r + 1 := by omega
      simp only [h1, ↓reduceDIte, extendPrefix, hlt]; exact (g.property ⟨i.val, hlt⟩).symm
    · by_cases heq : i.val = r
      · have h1 : i.val < r + 1 := by omega
        simp only [h1, ↓reduceDIte, extendPrefix, hlt]; subst heq; rfl
      · have h1 : ¬ i.val < r + 1 := by omega
        simp [h1]

private theorem prod_prefixExtEquiv {M r : ℕ} {S : Fin M → Type*} (hr : r < M)
    (w : (j : Fin M) → S j → ℝ) (τ : (j : Fin r) → S ⟨j.val, Nat.lt_trans j.isLt hr⟩)
    (β : S ⟨r, hr⟩ → ℝ) (p : (i : Fin M) → S i → ℝ) (a : S ⟨r, hr⟩)
    (rest : (j : {j : Fin M // r + 1 ≤ j.val}) → S j.val)
    (hp1 : ∀ j : Fin r, p ⟨j.val, Nat.lt_trans j.isLt hr⟩ (τ j) = 1)
    (hpr : p ⟨r, hr⟩ a = β a)
    (hp_hi : ∀ j : {j : Fin M // r + 1 ≤ j.val}, p j.val (rest j) = w j.val (rest j)) :
    ∏ i : Fin M, p i ((prefixExtEquiv S hr τ (a, rest)).val i) =
      β a * ∏ j : {j : Fin M // r + 1 ≤ j.val}, w j.val (rest j) := by
  let idxE : Unit ⊕ (Fin r ⊕ {j : Fin M // r + 1 ≤ j.val}) ≃ Fin M :=
    { toFun := fun s => match s with
        | .inl () => ⟨r, hr⟩
        | .inr (.inl j) => ⟨j.val, Nat.lt_trans j.isLt hr⟩
        | .inr (.inr j) => j.val
      invFun := fun i => if h' : i.val = r then .inl () else
        if h : i.val < r then .inr (.inl ⟨i.val, h⟩) else .inr (.inr ⟨i, by omega⟩)
      left_inv := fun s => by
        rcases s with ⟨⟨⟩⟩ | (j | j)
        · simp
        · simp [show j.val ≠ r by have := j.isLt; omega, j.isLt]
        · have hne : j.val.val ≠ r := by have := j.property; omega
          have hlt : ¬ j.val.val < r := by have := j.property; omega
          simp [hne, hlt]
      right_inv := fun i => by
        by_cases h' : i.val = r
        · simp [h', Fin.ext_iff]
        · by_cases h : i.val < r <;> simp [h', h] }
  rw [← Fintype.prod_equiv idxE _ _ fun _ => rfl, Fintype.prod_sum_type,
    Fintype.prod_sum_type, Fintype.prod_unique]
  have h0 : p (idxE (.inl default))
      ((prefixExtEquiv S hr τ (a, rest)).val (idxE (.inl default))) = β a := by
    change p ⟨r, hr⟩ ((prefixExtEquiv S hr τ (a, rest)).val ⟨r, hr⟩) = β a
    simpa [prefixExtEquiv, extendPrefix] using hpr
  have h1 : ∏ j : Fin r, p (idxE (.inr (.inl j)))
      ((prefixExtEquiv S hr τ (a, rest)).val (idxE (.inr (.inl j)))) = 1 :=
    Finset.prod_eq_one fun j _ => by
      change p ⟨j.val, Nat.lt_trans j.isLt hr⟩
        ((prefixExtEquiv S hr τ (a, rest)).val ⟨j.val, Nat.lt_trans j.isLt hr⟩) = 1
      rw [(prefixExtEquiv S hr τ (a, rest)).property j]; exact hp1 j
  have h2 : ∏ j : {j : Fin M // r + 1 ≤ j.val}, p (idxE (.inr (.inr j)))
      ((prefixExtEquiv S hr τ (a, rest)).val (idxE (.inr (.inr j)))) =
      ∏ j : {j : Fin M // r + 1 ≤ j.val}, w j.val (rest j) :=
    prod_congr rfl fun j _ => by
      have h3'' : ¬ j.val.val ≤ r := by have := j.property; omega
      change p j.val ((prefixExtEquiv S hr τ (a, rest)).val j.val) = w j.val (rest j)
      have heq : (prefixExtEquiv S hr τ (a, rest)).val j.val = rest j := by
        simp [prefixExtEquiv, h3'']
      rw [heq]; exact hp_hi j
  rw [h0, h1, h2, one_mul]

private theorem prefix_conv_eq_fold {D M : ℕ} (ι : Fin M → Type*) [∀ i, Fintype (ι i)]
    (prob : ∀ i, ι i → ℝ) (hnn : ∀ i a, 0 ≤ prob i a) (hsum : ∀ i, ∑ a : ι i, prob i a = 1)
    (vec : ∀ i, ι i → Fin D → Quaternion ℝ) (r : ℕ) (hr : r < M) :
    let S (j : Fin M) := {a : ι j // 0 < prob j a}
    let w (j : Fin M) (a : S j) := prob j a.val
    let f (σ : (j : Fin M) → S j) :=
      qdetCharPoly (∑ i : Fin M, quatOuter (vec i (σ i).val) (vec i (σ i).val))
    ∀ (τ : (j : Fin r) → S ⟨j.val, Nat.lt_trans j.isLt hr⟩) (β : S ⟨r, hr⟩ → ℝ),
      (∀ a, 0 ≤ β a) → ∑ a, β a = 1 →
      let q := ∑ a : S ⟨r, hr⟩, Polynomial.C (β a) *
        prefixAvgPoly S w f (Nat.succ_le_of_lt hr) (extendPrefix hr τ a)
      IsRealRooted q ∧ q.natDegree = D := by
  classical
  intro S w f τ β hβ_nn hβ_sum q
  have hw_sum (j : Fin M) : ∑ a : S j, w j a = 1 :=
    (prob_pos_sum_eq_one (prob j) (hnn j) (hsum j)).1
  let p (i : Fin M) (a : S i) : ℝ := if h : i.val < r then if a = τ ⟨i.val, h⟩ then 1 else 0
    else if h' : i.val = r then β ((Fin.ext h' : i = ⟨r, hr⟩) ▸ a) else w i a
  have hp_nn i a : 0 ≤ p i a := by
    dsimp only [p]; split_ifs; exacts [zero_le_one, le_rfl, hβ_nn _, hnn i a.val]
  have hp_sum i : ∑ a : S i, p i a = 1 := by
    dsimp only [p]; split_ifs with h h'
    · simp
    · subst h'; exact hβ_sum
    · exact hw_sum i
  let H (i : Fin M) := ∑ a : S i, p i a • quatOuter (vec i a.val) (vec i a.val)
  have hH i : IsQuatHerm (H i) := (isQuatHerm_posSemidef_avg p hp_nn (fun j a => vec j a.val) i).1
  have hPSD i : (chiMat (H i)).PosSemidef :=
    (isQuatHerm_posSemidef_avg p hp_nn (fun j a => vec j a.val) i).2
  have hexp := expect_qdetCharPoly_eq_fold (isQuatHerm_zero D) p hp_sum (fun i a => vec i a.val)
  have hreal := isRealRooted_negFlip_fold (isQuatHerm_zero D) hH hPSD
  suffices hpoly : q = ∑ g : (i : Fin M) → S i, (∏ i : Fin M, p i (g i)) •
      qdetCharPoly (0 + ∑ i : Fin M, quatOuter (vec i (g i).val) (vec i (g i).val)) by
    rw [hpoly, hexp]; exact hreal
  have hsub : ∑ g : (i : Fin M) → S i, (∏ i : Fin M, p i (g i)) • f g =
      ∑ g : {g : (i : Fin M) → S i // ∀ j : Fin r, g ⟨j.val, Nat.lt_trans j.isLt hr⟩ = τ j},
        (∏ i : Fin M, p i (g.val i)) • f g.val := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun g : (i : Fin M) → S i =>
      ∀ j : Fin r, g ⟨j.val, Nat.lt_trans j.isLt hr⟩ = τ j) (fun _ => by simp)
      (fun g => (∏ i : Fin M, p i (g i)) • f g)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun g _ hg => ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hg
    obtain ⟨j₀, hj₀⟩ := hg
    have hp0 :
        p ⟨j₀.val, Nat.lt_trans j₀.isLt hr⟩ (g ⟨j₀.val, Nat.lt_trans j₀.isLt hr⟩) = 0 := by
      dsimp only [p]; rw [dite_eq_left j₀.isLt, ite_eq_right hj₀]
    rw [Finset.prod_eq_zero (mem_univ ⟨j₀.val, Nat.lt_trans j₀.isLt hr⟩) hp0, zero_smul]
  simp_rw [zero_add]; dsimp only [q]
  rw [hsub, ← Equiv.sum_comp (prefixExtEquiv S hr τ), Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [prefixAvgPoly, Finset.mul_sum]; refine sum_congr rfl fun rest _ => ?_
  rw [← mul_assoc, ← map_mul, ← Polynomial.smul_eq_C_mul]
  refine congrArg (· • _) (prod_prefixExtEquiv hr w τ β p a rest
    (fun j => by simp [p, j.isLt]) (by simp [p]) (fun j => by
      have h1 : ¬ j.val.val < r := by have := j.property; omega
      have h2 : j.val.val ≠ r := by have := j.property; omega
      simp [p, h1, h2])).symm

private theorem expectedPoly_subtype_eq {D M : ℕ} (ι : Fin M → Type*) [∀ i, Fintype (ι i)]
    (prob : ∀ i, ι i → ℝ) (hnn : ∀ i a, 0 ≤ prob i a)
    (vec : ∀ i, ι i → Fin D → Quaternion ℝ) :
    let S (j : Fin M) := {a : ι j // 0 < prob j a}
    let w (j : Fin M) (a : S j) := prob j a.val
    let f (σ : (j : Fin M) → S j) :=
      qdetCharPoly (∑ i : Fin M, quatOuter (vec i (σ i).val) (vec i (σ i).val))
    expectedPoly S w f = ∑ g : (i : Fin M) → ι i, (∏ i : Fin M, prob i (g i)) •
      qdetCharPoly (∑ i : Fin M, quatOuter (vec i (g i)) (vec i (g i))) := by
  classical
  intro S w f
  let F : Finset ((i : Fin M) → ι i) := Finset.univ.filter fun g => ∀ i, 0 < prob i (g i)
  have hsub : ∑ g : (i : Fin M) → ι i, (∏ i : Fin M, prob i (g i)) •
      qdetCharPoly (∑ i : Fin M, quatOuter (vec i (g i)) (vec i (g i))) =
      ∑ g ∈ F, (∏ i : Fin M, prob i (g i)) •
        qdetCharPoly (∑ i : Fin M, quatOuter (vec i (g i)) (vec i (g i))) := by
    refine (Finset.sum_subset (Finset.subset_univ F) fun g _ hg => ?_).symm
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_lt] at hg
    obtain ⟨i₀, hi₀⟩ := hg
    rw [Finset.prod_eq_zero (mem_univ i₀) (le_antisymm hi₀ (hnn i₀ (g i₀))), zero_smul]
  rw [hsub, expectedPoly]; simp_rw [← Polynomial.smul_eq_C_mul]
  let e : ((i : Fin M) → S i) ≃ {g : (i : Fin M) → ι i // g ∈ F} :=
    { toFun := fun σ => ⟨fun i => (σ i).val, Finset.mem_filter.mpr ⟨mem_univ _, fun i =>
        (σ i).property⟩⟩
      invFun := fun g i => ⟨g.val i, (Finset.mem_filter.mp g.property).2 i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  symm
  rw [← Finset.sum_coe_sort F, ← Equiv.sum_comp e]; rfl

/-- Existence of a strictly positive-probability realization whose smallest quaternionic eigenvalue
is at least the smallest root of the expected characteristic polynomial. -/
theorem exists_support_minRoot_ge {D M : ℕ} (_hD : 0 < D) {ι : Fin M → Type*} [∀ i, Fintype (ι i)]
    (prob : ∀ i, ι i → ℝ) (hnn : ∀ i a, 0 ≤ prob i a) (hsum : ∀ i, ∑ a : ι i, prob i a = 1)
    (vec : ∀ i, ι i → Fin D → Quaternion ℝ) :
    ∃ g : (i : Fin M) → ι i, (∀ i, 0 < prob i (g i)) ∧
      minRoot (∑ f : (i : Fin M) → ι i, (∏ i : Fin M, prob i (f i)) •
        qdetCharPoly (∑ i : Fin M, quatOuter (vec i (f i)) (vec i (f i)))) ≤
      minRoot (qdetCharPoly (∑ i : Fin M, quatOuter (vec i (g i)) (vec i (g i)))) := by
  classical
  let S (j : Fin M) := {a : ι j // 0 < prob j a}
  let w (j : Fin M) (a : S j) := prob j a.val
  let f (σ : (j : Fin M) → S j) :=
    qdetCharPoly (∑ i : Fin M, quatOuter (vec i (σ i).val) (vec i (σ i).val))
  have hS_ne (j : Fin M) : Nonempty (S j) := (prob_pos_sum_eq_one (prob j) (hnn j) (hsum j)).2
  have hw_sum (j : Fin M) : ∑ a : S j, w j a = 1 :=
    (prob_pos_sum_eq_one (prob j) (hnn j) (hsum j)).1
  have hf_rr (σ : (j : Fin M) → S j) : IsRealRooted (f σ) ∧ (f σ).natDegree = D := by
    have hA : IsQuatHerm (∑ i : Fin M, quatOuter (vec i (σ i).val) (vec i (σ i).val)) :=
      isQuatHerm_sum univ fun i _ => isQuatHerm_quatOuter (vec i (σ i).val)
    exact ⟨(qdetCharPoly_spec hA).2.1, (qdetCharPoly_spec hA).2.2.1⟩
  have hfam : IsInterlacingFamily S w f D := by
    refine ⟨fun j a => a.property, hw_sum, hf_rr, fun r hr τ => ?_⟩
    let ps := fun a : S ⟨r, hr⟩ =>
      prefixAvgPoly S w f (Nat.succ_le_of_lt hr) (extendPrefix hr τ a)
    have hps_spec a : IsRealRooted (ps a) ∧ (ps a).natDegree = D := by
      have h1 := prefix_conv_eq_fold ι prob hnn hsum vec r hr τ (Pi.single a 1)
        (fun b => by by_cases h : b = a <;> simp [h]) (by simp)
      simpa [ps, Pi.single_apply] using h1
    have hne : Nonempty (S ⟨r, hr⟩) := hS_ne ⟨r, hr⟩
    rw [hasCommonInterlacer_iff_convex_isRealRooted ps (fun a => (hps_spec a).2)]
    intro α hα_nn hα_pos
    let β : S ⟨r, hr⟩ → ℝ := fun a => (∑ b, α b)⁻¹ * α a
    have heq : Polynomial.C (∑ b, α b)⁻¹ * ∑ a, Polynomial.C (α a) * ps a =
        ∑ a, Polynomial.C (β a) * ps a := by
      rw [Finset.mul_sum]; exact sum_congr rfl fun a _ => by simp [β, map_mul, mul_assoc]
    rw [heq]
    exact (prefix_conv_eq_fold ι prob hnn hsum vec r hr τ β
      (fun a => mul_nonneg (inv_nonneg.mpr hα_pos.le) (hα_nn a))
      (by simp only [β, ← Finset.mul_sum]; rw [inv_mul_cancel₀ hα_pos.ne'])).1
  obtain ⟨σ, hσ⟩ := hfam.exists_leaf_maxRoot_le_and_minRoot_ge.2
  rw [expectedPoly_subtype_eq ι prob hnn vec] at hσ
  exact ⟨fun i => (σ i).val, fun i => (σ i).property, hσ⟩

end InterlacingDescent

section BarrierLowering

private theorem sqrt_identities {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let Δ := 1 - Real.sqrt (ε / (1 - ε))
    let y_star := 1 - 2 * Real.sqrt (ε * (1 - ε))
    let t_star := Δ - y_star
    0 < Δ ∧ Δ < 1 ∧ 0 < t_star ∧ ε / t_star = (1 - Δ) / (Δ * (2 - Δ)) := by
  intro Δ y_star t_star
  set r := Real.sqrt (ε / (1 - ε))
  have h1ε : 0 < 1 - ε := by linarith
  have h12ε : 0 < 1 - 2 * ε := by linarith
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hε0 h1ε)
  have hr_sq : r ^ 2 = ε / (1 - ε) := Real.sq_sqrt (div_nonneg hε0.le h1ε.le)
  have hr_lt1 : r < 1 :=
    (Real.sqrt_lt' one_pos).mpr (by rw [one_pow, div_lt_one h1ε]; linarith)
  have hsqrt_eq : Real.sqrt (ε * (1 - ε)) = (1 - ε) * r := by
    rw [← Real.sqrt_sq (mul_nonneg h1ε.le hr_pos.le)]; congr 1
    rw [mul_pow, hr_sq]; field_simp [h1ε.ne']
  dsimp only [Δ, y_star, t_star]; rw [hsqrt_eq]
  have ht_eq : (1 - r) - (1 - 2 * ((1 - ε) * r)) = (1 - 2 * ε) * r := by ring
  refine ⟨by linarith, by linarith, by rw [ht_eq]; exact mul_pos h12ε hr_pos, ?_⟩
  have hden : (1 - r) * (2 - (1 - r)) = (1 - 2 * ε) / (1 - ε) := by
    rw [show (1 - r) * (2 - (1 - r)) = 1 - r ^ 2 by ring, hr_sq]
    field_simp [h1ε.ne']; ring
  have hε_eq : (1 - ε) * r ^ 2 = ε := by rw [hr_sq]; field_simp [h1ε.ne']
  rw [ht_eq, show 1 - (1 - r) = r by ring, hden, div_div_eq_mul_div,
    div_eq_div_iff (mul_ne_zero h12ε.ne' hr_pos.ne') h12ε.ne']
  calc ε * (1 - 2 * ε) = ((1 - ε) * r ^ 2) * (1 - 2 * ε) := by rw [hε_eq]
    _ = r * (1 - ε) * ((1 - 2 * ε) * r) := by ring

private theorem qdet_add_smul_sq_eq_prod {D M : ℕ}
    {H : Fin M → Matrix (Fin D) (Fin D) (Quaternion ℝ)} (hH : ∀ i, IsQuatHerm (H i))
    (hsum : ∑ i : Fin M, chiMat (H i) = 1) (t : ℝ) (j : Fin M) (s : ℝ) :
    let u : Fin M → ℝ := fun _ => t
    let P := mvLine (qdetMvPoly (0 : Matrix (Fin D) (Fin D) (Quaternion ℝ)) H) j u
    (P.eval (t + s)) ^ 2 = ∏ l : Fin (2 * D), (t + s * (hH j).isHermitian.eigenvalues l) := by
  intro u P
  let B := chiMat (H j)
  have hB : B.IsHermitian := (hH j).isHermitian
  let U : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ :=
    (hB.eigenvectorUnitary : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ)
  have hUUt : U * Uᴴ = 1 := Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hsp := hB.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hsp
  have hmat1 : (1 : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ) = U * diagonal (fun _ => 1) * Uᴴ := by
    rw [diagonal_one, Matrix.mul_one, hUUt]
  have hmat : (t : ℂ) • 1 + (s : ℂ) • B =
      U * diagonal (fun l => ((t + s * hB.eigenvalues l : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hmat1, hsp]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    change (t : ℂ) * (U a l * 1 * Uᴴ l b) + (s : ℂ) * (U a l * (hB.eigenvalues l : ℂ) * Uᴴ l b) =
      U a l * ((t + s * hB.eigenvalues l : ℝ) : ℂ) * Uᴴ l b
    push_cast; ring
  have hPs : ((P.eval (t + s) : ℝ) : ℂ) = qdet ((t : ℂ) • 1 + (s : ℂ) • B) := by
    rw [eval_mvLine, eval_qdetMvPoly (isQuatHerm_zero D) hH]
    congr 1; simp only [zero_add, chiMat_sum, chiMat_smul]
    have hfn i : (Function.update u j (t + s) i : ℂ) • chiMat (H i) =
        (t : ℂ) • chiMat (H i) + (if i = j then (s : ℂ) • chiMat (H i) else 0) := by
      by_cases hij : i = j
      · subst hij; simp [u, add_smul]
      · simp [hij, u]
    rw [sum_congr rfl fun i _ => hfn i, sum_add_distrib, ← Finset.smul_sum, hsum, sum_ite_eq']
    simp [B]
  have halt := alternating_add (alternating_smul (t : ℂ) (alternating_one (R := ℂ) D))
    (alternating_smul (s : ℂ) (stdSkew_mul_chiMat_alternating (hH j)))
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, hPs, qdet_sq_eq_det_of_alternating halt.1 halt.2, hmat, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_diagonal, mul_assoc, mul_comm (∏ l, _), ← mul_assoc,
    ← Matrix.det_mul, hUUt, Matrix.det_one, one_mul]
  push_cast; rfl

private theorem phi_trace_bound {D M : ℕ} (hD : 0 < D)
    {H : Fin M → Matrix (Fin D) (Fin D) (Quaternion ℝ)} (hH : ∀ i, IsQuatHerm (H i))
    (hsum : ∑ i : Fin M, chiMat (H i) = 1) {t : ℝ} (ht : 0 < t) (j : Fin M) :
    let f₀ := qdetMvPoly (0 : Matrix (Fin D) (Fin D) (Quaternion ℝ)) H
    let u : Fin M → ℝ := fun _ => t
    MvPolynomial.eval u (MvPolynomial.pderiv j f₀) / MvPolynomial.eval u f₀ =
      (chiMat (H j)).trace.re / (2 * t) := by
  intro f₀ u
  let P := mvLine f₀ j u
  have hPt : P.eval t = t ^ D := by
    apply Complex.ofReal_injective
    have hPs : ((P.eval t : ℝ) : ℂ) =
        qdet ((t : ℂ) • (1 : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ)) := by
      have hupd : Function.update u j t = u := Function.update_eq_self_iff.mpr rfl
      rw [show P = mvLine f₀ j u from rfl, eval_mvLine, hupd,
        eval_qdetMvPoly (isQuatHerm_zero D) hH]
      congr 1; simp [u, chiMat_sum, chiMat_smul, ← Finset.smul_sum, hsum]
    rw [hPs, qdet_smul_one, Complex.ofReal_pow]
  have hPder : P.derivative.eval t = MvPolynomial.eval u (MvPolynomial.pderiv j f₀) := by
    have hupd : Function.update u j t = u := Function.update_eq_self_iff.mpr rfl
    rw [show P = mvLine f₀ j u from rfl, derivative_mvLine, eval_mvLine, hupd]
  have hPeval : MvPolynomial.eval u f₀ = t ^ D := by
    rw [← hPt, show P = mvLine f₀ j u from rfl, eval_mvLine, Function.update_eq_self]
  let lhsFn : ℝ → ℝ := fun s => (P.eval (t + s)) ^ 2
  let rhsFn : ℝ → ℝ := fun s => ∏ l : Fin (2 * D), (t + s * (hH j).isHermitian.eigenvalues l)
  have hfn_eq : lhsFn = rhsFn := funext fun s => qdet_add_smul_sq_eq_prod hH hsum t j s
  have hg0 : HasDerivAt (fun s : ℝ => t + s) 1 (0 : ℝ) := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add t
  have hg1 : HasDerivAt (fun s : ℝ => P.eval (t + s)) (P.derivative.eval t) (0 : ℝ) := by
    simpa only [Function.comp_def, add_zero, mul_one] using
      (P.hasDerivAt (t + (0 : ℝ))).comp (0 : ℝ) hg0
  have hd_lhs : HasDerivAt lhsFn (2 * P.eval t * P.derivative.eval t) (0 : ℝ) := by
    convert hg1.mul hg1 using 1
    · ext s; simp [lhsFn, sq]
    · ring_nf
  have hf_d (l : Fin (2 * D)) : HasDerivAt (fun s : ℝ => t + s * (hH j).isHermitian.eigenvalues l)
      ((hH j).isHermitian.eigenvalues l) (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add t
  have hd_rhs : HasDerivAt rhsFn
      (∑ l : Fin (2 * D), t ^ (2 * D - 1) * (hH j).isHermitian.eigenvalues l) (0 : ℝ) := by
    convert HasDerivAt.fun_finsetProd (fun l _ => hf_d l) using 1
    refine sum_congr rfl fun l _ => ?_
    simp [Finset.prod_const, Finset.card_erase_of_mem (mem_univ l), Fintype.card_fin]
  have hderiv_eq := (hfn_eq ▸ hd_lhs).unique hd_rhs
  have htr : (chiMat (H j)).trace.re = ∑ l : Fin (2 * D), (hH j).isHermitian.eigenvalues l := by
    rw [(hH j).isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact sum_congr rfl fun l _ => Complex.ofReal_re _
  rw [← hPder, hPeval]
  have hpow : t ^ D * t ^ D = t ^ (2 * D - 1) * t := by
    rw [← pow_add, ← pow_succ, show D + D = 2 * D by ring, Nat.sub_add_cancel (by omega)]
  have h1 : 2 * t ^ D * P.derivative.eval t = t ^ (2 * D - 1) * (chiMat (H j)).trace.re := by
    rw [hPt] at hderiv_eq; simpa [htr, ← Finset.mul_sum] using hderiv_eq
  calc P.derivative.eval t / t ^ D
      = (2 * t ^ D * P.derivative.eval t) / (2 * (t ^ D * t ^ D)) := by field_simp [ht.ne']
    _ = (t ^ (2 * D - 1) * (chiMat (H j)).trace.re) / (2 * (t ^ (2 * D - 1) * t)) := by
          rw [h1, hpow]
    _ = (chiMat (H j)).trace.re / (2 * t) := by field_simp [ht.ne']

private theorem lower_shift_barrier_list {M : ℕ} {Δ s_bound : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (u : Fin M → ℝ) :
    ∀ (l : List (Fin M)), l.Nodup → ∀ (p : MvPolynomial (Fin M) ℝ),
      p.IsRealStable →
      (∀ v : Fin M → ℝ, (∀ i, u i ≤ v i) → 0 < MvPolynomial.eval v p) →
      (∀ j ∈ l, MvPolynomial.eval u (MvPolynomial.pderiv j p) / MvPolynomial.eval u p ≤ s_bound) →
      s_bound ≤ (1 - Δ) / (Δ * (2 - Δ)) →
      let g := l.foldr (fun k q => q + MvPolynomial.pderiv k q) p
      let u' : Fin M → ℝ := fun i => if i ∈ l then u i - Δ else u i
      g.IsRealStable ∧
        (∀ v : Fin M → ℝ, (∀ i, u' i ≤ v i) → 0 < MvPolynomial.eval v g) ∧
        ∀ j : Fin M, j ∉ l →
          MvPolynomial.eval u' (MvPolynomial.pderiv j g) / MvPolynomial.eval u' g ≤
            MvPolynomial.eval u (MvPolynomial.pderiv j p) / MvPolynomial.eval u p := by
  intro l hl
  induction l with
  | nil =>
    intro p hp hpos _ _
    exact ⟨hp, fun v hv => hpos v fun i => by simpa using hv i, fun _ _ => le_rfl⟩
  | cons k ks ih =>
    intro p hp hpos hs hs_b
    obtain ⟨hk_ks, hks_nd⟩ := List.nodup_cons.mp hl
    obtain ⟨hg_rs, hg_pos, hg_ld⟩ :=
      ih hks_nd p hp hpos (fun j hj => hs j (List.mem_cons_of_mem _ hj)) hs_b
    let g := ks.foldr (fun k q => q + MvPolynomial.pderiv k q) p
    let u₁ : Fin M → ℝ := fun i => if i ∈ ks then u i - Δ else u i
    have hsk : MvPolynomial.eval u₁ (MvPolynomial.pderiv k g) / MvPolynomial.eval u₁ g ≤
        (1 - Δ) / (Δ * (2 - Δ)) :=
      (hg_ld k hk_ks).trans ((hs k (by simp)).trans hs_b)
    obtain ⟨h1, h2, h3⟩ := lower_shift_barrier hg_rs k u₁ hΔ0 hΔ1 hg_pos hsk
    have hupd : Function.update u₁ k (u₁ k - Δ) =
        fun i => if i ∈ k :: ks then u i - Δ else u i := funext fun i => by
      by_cases hik : i = k
      · subst hik; simp [u₁, hk_ks]
      · simp [hik, u₁]
    rw [hupd] at h2 h3
    refine ⟨h1, h2, fun j hj => ?_⟩
    simp only [List.mem_cons, not_or] at hj
    exact (h3 j hj.1).trans (hg_ld j hj.2)

private theorem lift_qdetMvPoly_eq {D M : ℕ}
    {H : Fin M → Matrix (Fin D) (Fin D) (Quaternion ℝ)} (hH : ∀ i, IsQuatHerm (H i))
    (hsum : ∑ i : Fin M, chiMat (H i) = 1) (y : ℝ) :
    MvPolynomial.eval (Fin.cons (-y) (0 : Fin M → ℝ))
        (((List.finRange M).map Fin.succ).foldr (fun k q => q + MvPolynomial.pderiv k q)
          (qdetMvPoly (0 : Matrix (Fin D) (Fin D) (Quaternion ℝ)) (Fin.cons 1 H))) =
      MvPolynomial.eval (fun _ => -y) ((List.finRange M).foldr
        (fun k q => q + MvPolynomial.pderiv k q)
        (qdetMvPoly (0 : Matrix (Fin D) (Fin D) (Quaternion ℝ)) H)) := by
  let φ : MvPolynomial (Fin M) ℝ →ₐ[ℝ] MvPolynomial (Fin (M + 1)) ℝ :=
    MvPolynomial.aeval fun j => MvPolynomial.X 0 + MvPolynomial.X j.succ
  have hpd_φ (i : Fin M) (q : MvPolynomial (Fin M) ℝ) :
      MvPolynomial.pderiv i.succ (φ q) = φ (MvPolynomial.pderiv i q) := by
    induction q using MvPolynomial.induction_on with
    | C _ => simp [φ]
    | add _ _ hp hq => simp [map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hp,
        MvPolynomial.aeval_X]
      have hdx : MvPolynomial.pderiv i.succ (MvPolynomial.X 0 + MvPolynomial.X j.succ :
          MvPolynomial (Fin (M + 1)) ℝ) = if j = i then 1 else 0 := by
        simp only [map_add, MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero i).symm, zero_add,
          MvPolynomial.pderiv_X, Pi.single_apply]
        by_cases hji : j = i <;> simp [hji]
      rw [hdx, MvPolynomial.pderiv_X, Pi.single_apply]
      by_cases hji : j = i <;> simp [hji, φ]
  have hfold_φ : ∀ (ks : List (Fin M)) (q : MvPolynomial (Fin M) ℝ),
      (ks.map Fin.succ).foldr (fun k r => r + MvPolynomial.pderiv k r) (φ q) =
        φ (ks.foldr (fun k r => r + MvPolynomial.pderiv k r) q) := by
    intro ks; induction ks with
    | nil => intro _; rfl
    | cons k ks ih => intro q; rw [List.map_cons, List.foldr_cons, List.foldr_cons, ih, hpd_φ,
        ← map_add]
  have hev_φ (x : Fin (M + 1) → ℝ) (q : MvPolynomial (Fin M) ℝ) :
      MvPolynomial.eval x (φ q) = MvPolynomial.eval (fun i => x 0 + x i.succ) q := by
    induction q using MvPolynomial.induction_on with
    | C _ => simp [φ]
    | add _ _ hp hq => simp [map_add, hp, hq]
    | mul_X _ j hp => simp [φ, map_mul, hp]
  have hqdet : φ (qdetMvPoly 0 H) = qdetMvPoly 0 (Fin.cons 1 H) := by
    refine MvPolynomial.funext fun x => Complex.ofReal_injective ?_
    rw [hev_φ, eval_qdetMvPoly (isQuatHerm_zero D) hH,
      eval_qdetMvPoly (isQuatHerm_zero D) (Fin.cases (isQuatHerm_one D) hH)]
    congr 1; rw [Fin.sum_univ_succ]; simp only [zero_add, Fin.cons_zero, Fin.cons_succ,
      chiMat_add, chiMat_sum, chiMat_smul, chiMat_one]
    rw [← hsum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun i _ => by push_cast; rw [add_smul]
  rw [← hqdet, hfold_φ, hev_φ]
  exact congrArg (fun v => MvPolynomial.eval v _) (funext fun i => by simp)

private theorem neg_one_pow_mul_expected_pos {D M : ℕ} (hD : 0 < D)
    {ι : Fin M → Type*} [∀ i, Fintype (ι i)] (prob : ∀ i, ι i → ℝ) (hnn : ∀ i a, 0 ≤ prob i a)
    (hsum_prob : ∀ i, ∑ a : ι i, prob i a = 1) (vec : ∀ i, ι i → Fin D → Quaternion ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hsum : ∑ i : Fin M, ∑ a : ι i, prob i a • chiMat (quatOuter (vec i a) (vec i a)) = 1)
    (htr : ∀ i : Fin M, ∑ a : ι i, prob i a * (∑ d : Fin D, Quaternion.normSq (vec i a d)) ≤ ε)
    {y : ℝ} (hy : y ≤ 1 - 2 * Real.sqrt (ε * (1 - ε))) :
    0 < (-1 : ℝ) ^ D * (∑ f : (i : Fin M) → ι i, (∏ i : Fin M, prob i (f i)) •
      qdetCharPoly (∑ i : Fin M, quatOuter (vec i (f i)) (vec i (f i)))).eval y := by
  let H i := ∑ a : ι i, prob i a • quatOuter (vec i a) (vec i a)
  have hH i : IsQuatHerm (H i) := (isQuatHerm_posSemidef_avg prob hnn vec i).1
  have hPSD i : (chiMat (H i)).PosSemidef := (isQuatHerm_posSemidef_avg prob hnn vec i).2
  have hH_sum : ∑ i : Fin M, chiMat (H i) = 1 := by
    rw [← hsum]; refine sum_congr rfl fun i _ => ?_
    rw [chiMat_sum]; exact sum_congr rfl fun a _ => by rw [chiMat_smul]; rfl
  obtain ⟨hΔ0, hΔ1, ht_pos, hs_eq⟩ := sqrt_identities hε0 hε1
  let Δ := 1 - Real.sqrt (ε / (1 - ε)); let y_star := 1 - 2 * Real.sqrt (ε * (1 - ε))
  let t := Δ - y
  have ht_ge : Δ - y_star ≤ t := by dsimp only [t]; linarith
  have ht0 : 0 < t := lt_of_lt_of_le ht_pos ht_ge
  let f₀ := qdetMvPoly (0 : Matrix (Fin D) (Fin D) (Quaternion ℝ)) H
  have hf₀_rs :=
    (isRealStable_qdetMvPoly (isQuatHerm_zero D) hH hPSD (hH_sum ▸ Matrix.PosDef.one)).2.1
  have hf₀_pos : ∀ v : Fin M → ℝ, (∀ i, t ≤ v i) → 0 < MvPolynomial.eval v f₀ := fun v hv => by
    let Av := ∑ i : Fin M, v i • H i
    have hAv : IsQuatHerm Av := isQuatHerm_sum univ fun i _ => isQuatHerm_smul (v i) (hH i)
    have hPDv : (chiMat Av).PosDef := by
      have hmat : chiMat Av = (t : ℂ) • 1 + ∑ i : Fin M, ((v i - t : ℝ) : ℂ) • chiMat (H i) := by
        rw [← hH_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        simp only [Av, chiMat_sum, chiMat_smul]
        exact sum_congr rfl fun i _ => by push_cast; rw [← add_smul, add_sub_cancel]
      rw [hmat]; exact Matrix.PosDef.add_posSemidef (Matrix.PosDef.one.smul (by
        rw [Complex.lt_def]; simp [ht0])) (Matrix.posSemidef_sum univ fun i _ =>
        (hPSD i).smul (by rw [Complex.le_def]; simp [sub_nonneg.mpr (hv i)]))
    have hq := qdet_pos_of_posDef hAv hPDv; dsimp only [Av] at hq
    rw [← zero_add (∑ i, v i • H i), ← eval_qdetMvPoly (isQuatHerm_zero D) hH v,
      Complex.ofReal_re] at hq
    exact hq
  have hphi j : MvPolynomial.eval (fun _ => t) (MvPolynomial.pderiv j f₀) /
      MvPolynomial.eval (fun _ => t) f₀ ≤ ε / (Δ - y_star) := by
    rw [phi_trace_bound hD hH hH_sum ht0 j]
    have htrj : (chiMat (H j)).trace.re ≤ 2 * ε := by
      rw [chiMat_sum, Matrix.trace_sum, Complex.re_sum]
      calc ∑ a : ι j, (chiMat (prob j a • quatOuter (vec j a) (vec j a))).trace.re
          = 2 * ∑ a : ι j, prob j a * (∑ d : Fin D, Quaternion.normSq (vec j a d)) := by
              rw [Finset.mul_sum]; refine sum_congr rfl fun a _ => ?_
              rw [chiMat_smul, Matrix.trace_smul, chiMat_quatOuter_trace, smul_eq_mul,
                ← Complex.ofReal_mul, Complex.ofReal_re]; ring
        _ ≤ 2 * ε := by linarith [htr j]
    exact (div_le_div_of_nonneg_right htrj (by positivity)).trans
      (le_of_eq_of_le (mul_div_mul_left ε t two_ne_zero)
        (div_le_div_of_nonneg_left hε0.le ht_pos ht_ge))
  obtain ⟨_, hbar_pos, _⟩ := lower_shift_barrier_list hΔ0 hΔ1 (fun _ => t)
    (List.finRange M) (List.nodup_finRange M) f₀ hf₀_rs hf₀_pos (fun j _ => hphi j) hs_eq.le
  have hl0 : ∀ k ∈ (List.finRange M).map Fin.succ, k ≠ 0 := fun k hk => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk; exact Fin.succ_ne_zero i
  have hfold := mvLine_listOneAddZero_eq_foldr ((List.finRange M).map Fin.succ)
    ((List.nodup_finRange M).map fun _ _ h => Fin.succ_injective _ h) hl0
    (qdetMvPoly (0 : Matrix (Fin D) (Fin D) (Quaternion ℝ)) (Fin.cons 1 H))
  have hexp := expect_qdetCharPoly_eq_fold (isQuatHerm_zero D) prob hsum_prob vec
  simp only [zero_add] at hexp; rw [hfold] at hexp
  obtain ⟨hm, hnd⟩ := mvLine_zero_of_isTopX0
    (isTopX0_foldr_one_add_pderiv _ hl0 (isTopX0_qdetMvPoly_cons_one (isQuatHerm_zero D) hH))
  rw [hexp, (negFlipPoly_spec D hm hnd).2.2 y, eval_mvLine,
    show Function.update (0 : Fin (M + 1) → ℝ) 0 (-y) = Fin.cons (-y) (0 : Fin M → ℝ) from
      funext (Fin.cases (by simp) fun i => by simp),
    lift_qdetMvPoly_eq hH hH_sum y, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul]
  exact hbar_pos (fun _ => -y) fun _ => by simp only [List.mem_finRange, ↓reduceIte]; linarith

/-- **Quaternionic lower-root interlacing bound**: for independent finitely supported random
vectors `w₁, ..., w_M ∈ ℍ^D` satisfying `∑ᵢ 𝔼[χ(wᵢ wᵢ*)] = I_{2D}` and `𝔼[‖wᵢ‖₂²] ≤ ε < 1/2`,
there exists a positive-probability support realization with `λ_min > 1 - 2√(ε(1 - ε))`. -/
theorem exists_quaternionic_interlacing_lambda_min_gt {D M : ℕ} (hD : 0 < D)
    {ι : Fin M → Type*} [∀ i, Fintype (ι i)] (prob : ∀ i, ι i → ℝ) (hnn : ∀ i a, 0 ≤ prob i a)
    (hsum_prob : ∀ i, ∑ a : ι i, prob i a = 1) (vec : ∀ i, ι i → Fin D → Quaternion ℝ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hsum : ∑ i : Fin M, ∑ a : ι i, prob i a • chiMat (quatOuter (vec i a) (vec i a)) = 1)
    (htr : ∀ i : Fin M, ∑ a : ι i, prob i a * (∑ d : Fin D, Quaternion.normSq (vec i a d)) ≤ ε) :
    ∃ g : (i : Fin M) → ι i, (∀ i, 0 < prob i (g i)) ∧
      let A := ∑ i : Fin M, quatOuter (vec i (g i)) (vec i (g i))
      ∀ (hA : IsQuatHerm A) (k : Fin (2 * D)),
        1 - 2 * Real.sqrt (ε * (1 - ε)) < (hA.isHermitian).eigenvalues k := by
  obtain ⟨g, hg_pos, hg_min⟩ := exists_support_minRoot_ge hD prob hnn hsum_prob vec
  let H i := ∑ a : ι i, prob i a • quatOuter (vec i a) (vec i a)
  have hH i : IsQuatHerm (H i) := (isQuatHerm_posSemidef_avg prob hnn vec i).1
  have hPSD i : (chiMat (H i)).PosSemidef := (isQuatHerm_posSemidef_avg prob hnn vec i).2
  have hexp := expect_qdetCharPoly_eq_fold (isQuatHerm_zero D) prob hsum_prob vec
  simp only [zero_add] at hexp
  obtain ⟨hμ_rr, hμ_deg⟩ := hexp ▸ isRealRooted_negFlip_fold (isQuatHerm_zero D) hH hPSD
  let μ := ∑ f : (i : Fin M) → ι i, (∏ i : Fin M, prob i (f i)) •
    qdetCharPoly (∑ i : Fin M, quatOuter (vec i (f i)) (vec i (f i)))
  have hmin_lt : 1 - 2 * Real.sqrt (ε * (1 - ε)) < minRoot μ := by
    by_contra hle; push Not at hle
    have hpos := neg_one_pow_mul_expected_pos hD prob hnn hsum_prob vec hε0 hε1 hsum htr hle
    have hev0 : μ.eval (minRoot μ) = 0 := (Polynomial.mem_roots hμ_rr.1.ne_zero).mp
      (mem_roots_minRoot_and_maxRoot hμ_rr (by omega)).1
    rw [show μ.eval (minRoot μ) = 0 from hev0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  refine ⟨g, hg_pos, fun hA k => lt_of_lt_of_le (lt_of_lt_of_le hmin_lt hg_min) ?_⟩
  exact (minRoot_le_and_le_maxRoot ((qdetCharPoly_spec hA).2.2.2.2.1 k)).1

end BarrierLowering

end Cslib.QuatMatrix
