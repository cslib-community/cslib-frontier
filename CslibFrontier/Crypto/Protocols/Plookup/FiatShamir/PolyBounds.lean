/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Plookup.KZG
public import CslibFrontier.Crypto.Protocols.Plookup.SubgroupIOP
import CslibFrontier.Probability.PMF.PolynomialAgreement

/-!
# Bivariate and Four-Dimensional Polynomial Soundness Bounds for Plookup

Provides the bivariate `diffBG` degree/zero-measure lemmas and the 4-dimensional
`Fin 4 × Fin 3 × Fin 3` tensor slicing (`Tensor4`, `sliceV`, `sliceB`, `sliceG`, `evalTensor`,
`modTensor`, `aggSubTensor`, `aggModTensor`) used to bound adaptive Fiat–Shamir Plookup soundness
over all `24` challenge-query orders.

## Main definitions

* `Cslib.Crypto.Protocols.Plookup.diffBG`: bivariate Plookup mismatch polynomial `LHS - RHS`.
* `Cslib.Crypto.Protocols.Plookup.Tensor4`, `Cslib.Crypto.Protocols.Plookup.sliceV`,
  `Cslib.Crypto.Protocols.Plookup.sliceB`, `Cslib.Crypto.Protocols.Plookup.sliceG`,
  `Cslib.Crypto.Protocols.Plookup.evalTensor`, `Cslib.Crypto.Protocols.Plookup.modTensor`:
  4-round tensor slicing, evaluation, and quotient reduction.
* `Cslib.Crypto.Protocols.Plookup.aggSubTensor`, `Cslib.Crypto.Protocols.Plookup.aggModTensor`:
  aggregated Plookup subgroup polynomial minus `qPoly * (X ^ (d + 2) - 1)` expanded in
  `(v, β, γ)`.

## Main results

* `Cslib.Crypto.Protocols.Plookup.diffBG_ne_zero`,
  `Cslib.Crypto.Protocols.Plookup.diffBG_coeff_natDegree_le`,
  `Cslib.Crypto.Protocols.Plookup.toOuterMeasure_diffBG_beta_zero_le`,
  `Cslib.Crypto.Protocols.Plookup.toOuterMeasure_diffBG_gamma_zero_le`: univariate/bivariate
  `diffBG` escape bounds.
* `Cslib.Crypto.Protocols.Plookup.toOuterMeasure_sliceV_zero_le`,
  `Cslib.Crypto.Protocols.Plookup.toOuterMeasure_sliceB_zero_le`,
  `Cslib.Crypto.Protocols.Plookup.toOuterMeasure_sliceG_zero_le`,
  `Cslib.Crypto.Protocols.Plookup.toOuterMeasure_evalTensor_zero_le`,
  `Cslib.Crypto.Protocols.Plookup.aggModTensor_slice_ne_zero`: adaptive 4-coordinate
  Schwartz–Zippel nonvanishing and failure bounds.
-/

public section

namespace Cslib.Crypto.Protocols.Plookup

open Polynomial Probability
open scoped BigOperators ENNReal

section BivariateDiffBG

/-- Bivariate Plookup mismatch polynomial `plookupLHS f t - plookupRHS (plookupGlueS h₁ h₂)`. -/
@[expose] noncomputable def diffBG {q d : ℕ} (f : Fin (d + 1) → ZMod q)
    (t h₁ h₂ : Fin (d + 2) → ZMod q) : (ZMod q)[X][X] :=
  (C (1 + X)) ^ (d + 1) * (∏ i : Fin (d + 1), (X + C (C (f i)))) *
      (∏ j : Fin (d + 1), plookupPairPoly (t j.castSucc) (t j.succ)) -
    (∏ k : Fin ((d + 1) + d + 1),
      plookupPairPoly (plookupGlueS h₁ h₂ k.castSucc) (plookupGlueS h₁ h₂ k.succ))

theorem diffBG_eval₂ {q d : ℕ} {f : Fin (d + 1) → ZMod q} {t h₁ h₂ : Fin (d + 2) → ZMod q}
    (β γ : ZMod q) :
    (diffBG f t h₁ h₂).eval₂ (evalRingHom β) γ =
      plookupEvalLHS f t β γ - plookupEvalRHS (plookupGlueS h₁ h₂) β γ := by
  unfold diffBG plookupEvalLHS plookupEvalRHS
  change (eval₂RingHom (evalRingHom β) γ) _ = _
  simp only [map_sub, map_mul, map_pow, map_prod]
  congr 1
  · congr 1
    · congr 1
      · simp
      · exact Finset.prod_congr rfl fun _ _ => by simp
    · exact Finset.prod_congr rfl fun _ _ => eval₂_plookupPairPoly _ _ β γ
  · exact Finset.prod_congr rfl fun _ _ => eval₂_plookupPairPoly _ _ β γ

theorem diffBG_ne_zero {q d : ℕ} [Fact (Nat.Prime q)] (hqt : 4 * d + 4 < q)
    {f : Fin (d + 1) → ZMod q} {t : Fin (d + 2) → ZMod q}
    (hbad : ∃ i : Fin (d + 1), f i ∉ Set.range t)
    (h₁ h₂ : Fin (d + 2) → ZMod q) : diffBG f t h₁ h₂ ≠ 0 := fun h0 => by
  have hall : ∀ p : ZMod q × ZMod q,
      plookupEvalLHS f t p.1 p.2 = plookupEvalRHS (plookupGlueS h₁ h₂) p.1 p.2 := fun p => by
    have he := congrArg (fun P : (ZMod q)[X][X] => P.eval₂ (evalRingHom p.1) p.2) h0
    rw [diffBG_eval₂, eval₂_zero] at he
    exact sub_eq_zero.mp he
  have h1 : (PMF.uniformOfFintype (ZMod q × ZMod q)).toOuterMeasure
      {p : ZMod q × ZMod q |
        plookupEvalLHS f t p.1 p.2 = plookupEvalRHS (plookupGlueS h₁ h₂) p.1 p.2} = 1 := by
    rw [show {p : ZMod q × ZMod q |
        plookupEvalLHS f t p.1 p.2 = plookupEvalRHS (plookupGlueS h₁ h₂) p.1 p.2} = Set.univ from
      Set.eq_univ_iff_forall.mpr hall, PMF.toOuterMeasure_uniformOfFintype]
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  have hle := toOuterMeasure_plookupEval_eq_le hbad (plookupGlueS h₁ h₂)
  rw [h1, ZMod.card, ENNReal.le_div_iff_mul_le
      (Or.inl (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)), one_mul] at hle
  have hq : q ≤ 2 * (d + 1 + d + 1) := by exact_mod_cast hle
  omega

theorem eval_diffBG_at_gamma {q d : ℕ} {f : Fin (d + 1) → ZMod q} {t h₁ h₂ : Fin (d + 2) → ZMod q}
    (β γ : ZMod q) :
    ((diffBG f t h₁ h₂).eval₂ (RingHom.id (ZMod q)[X]) (C γ)).eval β =
      plookupEvalLHS f t β γ - plookupEvalRHS (plookupGlueS h₁ h₂) β γ := by
  rw [← diffBG_eval₂ β γ]
  induction diffBG f t h₁ h₂ using Polynomial.induction_on' with
  | add p r ihp ihr =>
      simp only [eval_add, eval₂_add]
      rw [ihp, ihr]
  | monomial n a => simp

private theorem bivProd_deg_le {ι R : Type*} [CommRing R] (S : Finset ι) (p : ι → R[X][X])
    {a b : ℕ} (ha : ∀ i, (p i).natDegree ≤ a) (hb : ∀ i k, ((p i).coeff k).natDegree ≤ b) :
    (∏ i ∈ S, p i).natDegree ≤ S.card * a ∧
      ∀ k, ((∏ i ∈ S, p i).coeff k).natDegree ≤ S.card * b := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨by simp, fun k => ?_⟩
      rw [Finset.prod_empty, coeff_one]
      split_ifs <;> simp
  | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
      refine ⟨natDegree_mul_le.trans (by
          have h1 := ha i
          have h2 := ih.1
          nlinarith),
        fun k => ?_⟩
      rw [coeff_mul]
      refine (natDegree_sum_le _ _).trans (Finset.sup_le fun x _ => ?_)
      refine natDegree_mul_le.trans ?_
      have h1 := hb i x.1
      have h2 := ih.2 x.2
      nlinarith

theorem diffBG_coeff_natDegree_le {q d : ℕ} (f : Fin (d + 1) → ZMod q)
    (t h₁ h₂ : Fin (d + 2) → ZMod q) :
    (diffBG f t h₁ h₂).natDegree ≤ 2 * d + 2 ∧
      ∀ k, ((diffBG f t h₁ h₂).coeff k).natDegree ≤ 2 * d + 2 := by
  have hx1 : (X : (ZMod q)[X][X]).natDegree ≤ 1 := natDegree_X_le
  have hx0 : (X : (ZMod q)[X]).natDegree ≤ 1 := natDegree_X_le
  have h1x : (1 + (X : (ZMod q)[X])).natDegree ≤ 1 :=
    (natDegree_add_le 1 X).trans (by simp [hx0])
  have hcx : ∀ (p : (ZMod q)[X]) (k : ℕ), ((X * C p).coeff k).natDegree ≤ p.natDegree := by
    intro p k
    cases k with
    | zero => simp
    | succ k =>
        rw [coeff_X_mul, coeff_C]
        split_ifs <;> simp
  have hcc : ∀ (p : (ZMod q)[X]) (k : ℕ), ((C p).coeff k).natDegree ≤ p.natDegree := by
    intro p k
    rw [coeff_C]
    split_ifs <;> simp
  have hp0 : ∀ a b : ZMod q, (plookupPairPoly a b).natDegree ≤ 1 := fun a b => by
    unfold plookupPairPoly
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le (natDegree_mul_le.trans (by simpa [natDegree_C] using hx1))
        (by simp [natDegree_C])))
      (natDegree_mul_le.trans (by simp [natDegree_C])))
  have hp1 : ∀ a b : ZMod q, ∀ k, ((plookupPairPoly a b).coeff k).natDegree ≤ 1 := by
    intro a b k
    rw [plookupPairPoly, coeff_add, coeff_add, ← map_mul]
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
      ((hcx (1 + X) k).trans h1x) ((hcc (C a) k).trans (by simp))))
      ((hcc (X * C b) k).trans (natDegree_mul_le.trans (by simp [hx0]))))
  have hT := bivProd_deg_le Finset.univ
    (fun j : Fin (d + 1) => plookupPairPoly (t j.castSucc) (t j.succ))
    (fun j => hp0 _ _) (fun j => hp1 _ _)
  have hS := bivProd_deg_le Finset.univ
    (fun k : Fin ((d + 1) + d + 1) =>
      plookupPairPoly (plookupGlueS h₁ h₂ k.castSucc) (plookupGlueS h₁ h₂ k.succ))
    (fun k => hp0 _ _) (fun k => hp1 _ _)
  have hF := bivProd_deg_le (a := 1) (b := 0) Finset.univ
    (fun i : Fin (d + 1) => X + C (C (f i)))
    (fun _ => (natDegree_add_le _ _).trans (by simp [hx1, natDegree_C]))
    (fun i k => by
      rw [coeff_add, coeff_X, coeff_C]
      split_ifs <;> simp)
  simp only [Finset.card_univ, Fintype.card_fin, mul_one, mul_zero] at hT hS hF
  have hP : (((C (1 + (X : (ZMod q)[X]))) ^ (d + 1) : (ZMod q)[X][X])).natDegree ≤ 0 ∧
      ∀ k, (((C (1 + (X : (ZMod q)[X]))) ^ (d + 1) : (ZMod q)[X][X]).coeff k).natDegree ≤
        d + 1 := by
    rw [← map_pow]
    refine ⟨(natDegree_C _).le, fun k => ?_⟩
    rw [coeff_C]
    split_ifs
    · exact natDegree_pow_le.trans ((Nat.mul_le_mul_left (d + 1) h1x).trans_eq (mul_one (d + 1)))
    · simp
  have hLdeg : ((C (1 + X)) ^ (d + 1) * (∏ i : Fin (d + 1), (X + C (C (f i)))) *
      (∏ j : Fin (d + 1), plookupPairPoly (t j.castSucc) (t j.succ))).natDegree ≤
      2 * d + 2 := by
    have h1 := natDegree_mul_le.trans (add_le_add hP.1 hF.1)
    have h2 := natDegree_mul_le.trans (add_le_add h1 hT.1)
    omega
  have hLcoeff : ∀ k, (((C (1 + X)) ^ (d + 1) * (∏ i : Fin (d + 1), (X + C (C (f i)))) *
      (∏ j : Fin (d + 1), plookupPairPoly (t j.castSucc) (t j.succ))).coeff k).natDegree ≤
      2 * d + 2 := fun k => by
    rw [mul_assoc, ← map_pow, coeff_C_mul]
    have hprodDeg : (((∏ i : Fin (d + 1), (X + C (C (f i)))) *
        (∏ j : Fin (d + 1), plookupPairPoly (t j.castSucc) (t j.succ))).coeff k).natDegree ≤
        d + 1 := by
      rw [coeff_mul]
      refine (natDegree_sum_le _ _).trans (Finset.sup_le fun x _ => ?_)
      exact natDegree_mul_le.trans ((add_le_add (hF.2 x.1) (hT.2 x.2)).trans (by rw [zero_add]))
    exact (natDegree_mul_le.trans (add_le_add
      (natDegree_pow_le.trans ((Nat.mul_le_mul_left (d + 1) h1x).trans_eq (mul_one (d + 1))))
      hprodDeg)).trans (by omega)
  refine ⟨(natDegree_sub_le _ _).trans (max_le hLdeg (by omega)), fun k => ?_⟩
  rw [diffBG, coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hLcoeff k) (by
    have hSk := hS.2 k
    omega))

theorem toOuterMeasure_diffBG_beta_zero_le {q d : ℕ} [Fact (Nat.Prime q)]
    {f : Fin (d + 1) → ZMod q} {t h₁ h₂ : Fin (d + 2) → ZMod q} (hne : diffBG f t h₁ h₂ ≠ 0) :
    (PMF.uniformOfFintype (ZMod q)).toOuterMeasure
        {β : ZMod q | (diffBG f t h₁ h₂).map (evalRingHom β) = 0} ≤
      ((2 * d + 2 : ℕ) : ℝ≥0∞) / q := by
  classical
  let k := (diffBG f t h₁ h₂).natDegree
  have hk0 : (diffBG f t h₁ h₂).coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  refine le_trans (PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq hk0
    ((diffBG_coeff_natDegree_le f t h₁ h₂).2 k) (by simp) fun β hβ => ?_) (by simp [ZMod.card])
  have hc := congrArg (fun p : (ZMod q)[X] => p.coeff k) hβ
  simpa [coeff_map] using hc

theorem toOuterMeasure_diffBG_gamma_zero_le {q d : ℕ} [Fact (Nat.Prime q)]
    (hqt : 2 * d + 2 < q) {f : Fin (d + 1) → ZMod q} {t h₁ h₂ : Fin (d + 2) → ZMod q}
    (hne : diffBG f t h₁ h₂ ≠ 0) :
    (PMF.uniformOfFintype (ZMod q)).toOuterMeasure
        {γ : ZMod q | (diffBG f t h₁ h₂).eval₂ (RingHom.id (ZMod q)[X]) (C γ) = 0} ≤
      ((2 * d + 2 : ℕ) : ℝ≥0∞) / q := by
  classical
  have hdeg := diffBG_coeff_natDegree_le f t h₁ h₂
  let k := (diffBG f t h₁ h₂).natDegree
  have hk0 : (diffBG f t h₁ h₂).coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hβ : ∃ β₀ : ZMod q, ((diffBG f t h₁ h₂).coeff k).eval β₀ ≠ 0 := by
    by_contra h
    push Not at h
    have hcard := Polynomial.card_roots' ((diffBG f t h₁ h₂).coeff k)
    have hsub : (Finset.univ : Finset (ZMod q)) ⊆
        ((diffBG f t h₁ h₂).coeff k).roots.toFinset := fun x _ =>
      Multiset.mem_toFinset.mpr ((mem_roots hk0).mpr (h x))
    have hle := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
    simp only [Finset.card_univ, ZMod.card] at hle
    have := hdeg.2 k
    omega
  obtain ⟨β₀, hβ0⟩ := hβ
  have hmap0 : (diffBG f t h₁ h₂).map (evalRingHom β₀) ≠ 0 := fun h0 => by
    have hc := congrArg (fun p : (ZMod q)[X] => p.coeff k) h0
    simp only [coeff_map, coe_evalRingHom, coeff_zero] at hc
    exact hβ0 hc
  refine le_trans (PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq hmap0
    (natDegree_map_le.trans hdeg.1) (by simp) fun γ hγ => ?_) (by simp [ZMod.card])
  simp only [Set.mem_ofPred_eq] at hγ ⊢
  rw [eval_zero, eval_map, diffBG_eval₂, ← eval_diffBG_at_gamma β₀ γ, hγ, eval_zero]

theorem toOuterMeasure_diffBG_eval_beta_le {q d : ℕ} [Fact (Nat.Prime q)]
    {f : Fin (d + 1) → ZMod q} {t h₁ h₂ : Fin (d + 2) → ZMod q} {β : ZMod q}
    (hne : (diffBG f t h₁ h₂).map (evalRingHom β) ≠ 0) :
    (PMF.uniformOfFintype (ZMod q)).toOuterMeasure
        {γ : ZMod q | plookupEvalLHS f t β γ = plookupEvalRHS (plookupGlueS h₁ h₂) β γ} ≤
      ((2 * d + 2 : ℕ) : ℝ≥0∞) / q := by
  refine le_trans (PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq hne
    (natDegree_map_le.trans (diffBG_coeff_natDegree_le f t h₁ h₂).1) (by simp) fun γ hγ => ?_)
    (by simp [ZMod.card])
  simp only [Set.mem_ofPred_eq, eval_map, diffBG_eval₂] at hγ ⊢
  rw [eval_zero]
  exact sub_eq_zero.mpr hγ

theorem toOuterMeasure_diffBG_eval_gamma_le {q d : ℕ} [Fact (Nat.Prime q)]
    {f : Fin (d + 1) → ZMod q} {t h₁ h₂ : Fin (d + 2) → ZMod q} {γ : ZMod q}
    (hne : (diffBG f t h₁ h₂).eval₂ (RingHom.id (ZMod q)[X]) (C γ) ≠ 0) :
    (PMF.uniformOfFintype (ZMod q)).toOuterMeasure
        {β : ZMod q | plookupEvalLHS f t β γ = plookupEvalRHS (plookupGlueS h₁ h₂) β γ} ≤
      ((2 * d + 2 : ℕ) : ℝ≥0∞) / q := by
  have hdeg : ((diffBG f t h₁ h₂).eval₂ (RingHom.id (ZMod q)[X]) (C γ)).natDegree ≤
      2 * d + 2 := by
    rw [eval₂_eq_sum]
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun k _ => ?_)
    dsimp only [Function.comp_def]
    rw [← map_pow]
    exact natDegree_mul_le.trans (by simpa using (diffBG_coeff_natDegree_le f t h₁ h₂).2 k)
  refine le_trans (PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq hne hdeg (by simp)
    fun β hβ => ?_) (by simp [ZMod.card])
  simp only [Set.mem_ofPred_eq, eval_diffBG_at_gamma] at hβ ⊢
  rw [eval_zero]
  exact sub_eq_zero.mpr hβ

end BivariateDiffBG

section Tensor4Slicing

/-- `4 × 3 × 3` polynomial/scalar tensor representing `(1, v, v², v³) ⊗ (1, β, β²) ⊗ (1, γ, γ²)`. -/
abbrev Tensor4 (R : Type*) := Fin 4 → Fin 3 → Fin 3 → R

/-- Collapse one coordinate of size `m` by evaluating at `x` into index `0`. -/
@[expose] def sliceVec {ι R : Type*} [CommRing R] {m : ℕ} (x : R) (g : ι → Fin m → R)
    (i : ι) (k : Fin m) : R :=
  if k.val = 0 then ∑ j : Fin m, g i j * x ^ j.val else 0

theorem toOuterMeasure_sliceVec_zero_le {ι F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hm : 1 ≤ m) {g : ι → Fin m → F} (hg : g ≠ 0) :
    (PMF.uniformOfFintype F).toOuterMeasure {x : F | sliceVec x g = 0} ≤
      ((m - 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  classical
  have hij : ∃ i j, g i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hg (funext fun i => funext fun j => h i j)
  obtain ⟨i, j, hij0⟩ := hij
  let P : F[X] := ∑ k : Fin m, C (g i k) * X ^ k.val
  have hP0 : P ≠ 0 := fun h0 => by
    have hc : P.coeff j.val = g i j := by
      simp [P, coeff_C_mul, Fin.val_inj]
    have hz : P.coeff j.val = 0 := by rw [h0, coeff_zero]
    exact hij0 (hc.symm.trans hz)
  have hPdeg : P.natDegree ≤ m - 1 := by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun k _ => ?_)
    exact natDegree_C_mul_X_pow_le (g i k) k.val |>.trans (Nat.le_sub_one_of_lt k.isLt)
  refine PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq hP0 hPdeg (by simp) fun x hx => ?_
  have he : sliceVec x g i ⟨0, hm⟩ = 0 := by
    have := congrFun (congrFun hx i) ⟨0, hm⟩
    simpa using this
  change (evalRingHom x) (∑ k : Fin m, C (g i k) * X ^ k.val) = eval x 0
  rw [map_sum, eval_zero]
  simpa only [sliceVec, ↓reduceIte, coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X] using he

/-- Contract the `v` coordinate of `T : Tensor4 R` at scalar/polynomial `v`. -/
@[expose] def sliceV {R : Type*} [CommRing R] (v : R) (T : Tensor4 R) : Tensor4 R :=
  fun i a b => sliceVec v (fun (p : Fin 3 × Fin 3) j => T j p.1 p.2) (a, b) i

/-- Contract the `β` coordinate of `T : Tensor4 R` at scalar/polynomial `β`. -/
@[expose] def sliceB {R : Type*} [CommRing R] (β : R) (T : Tensor4 R) : Tensor4 R :=
  fun i a b => sliceVec β (fun (p : Fin 4 × Fin 3) j => T p.1 j p.2) (i, b) a

/-- Contract the `γ` coordinate of `T : Tensor4 R` at scalar/polynomial `γ`. -/
@[expose] def sliceG {R : Type*} [CommRing R] (γ : R) (T : Tensor4 R) : Tensor4 R :=
  fun i a b => sliceVec γ (fun (p : Fin 4 × Fin 3) j => T p.1 p.2 j) (i, a) b

theorem sliceV_zero {R : Type*} [CommRing R] (v : R) : sliceV v (0 : Tensor4 R) = 0 := by
  ext i a b
  simp [sliceV, sliceVec]

theorem sliceB_zero {R : Type*} [CommRing R] (β : R) : sliceB β (0 : Tensor4 R) = 0 := by
  ext i a b
  simp [sliceB, sliceVec]

theorem sliceG_zero {R : Type*} [CommRing R] (γ : R) : sliceG γ (0 : Tensor4 R) = 0 := by
  ext i a b
  simp [sliceG, sliceVec]

theorem sliceV_sliceB_comm {R : Type*} [CommRing R] (v β : R) (T : Tensor4 R) :
    sliceV v (sliceB β T) = sliceB β (sliceV v T) := by
  ext i a b
  simp only [sliceV, sliceB, sliceVec]
  split_ifs with hi ha
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  · simp only [zero_mul, Finset.sum_const_zero]
  · simp only [zero_mul, Finset.sum_const_zero]
  · rfl

theorem sliceV_sliceG_comm {R : Type*} [CommRing R] (v γ : R) (T : Tensor4 R) :
    sliceV v (sliceG γ T) = sliceG γ (sliceV v T) := by
  ext i a b
  simp only [sliceV, sliceG, sliceVec]
  split_ifs with hi hb
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  · simp only [zero_mul, Finset.sum_const_zero]
  · simp only [zero_mul, Finset.sum_const_zero]
  · rfl

theorem sliceB_sliceG_comm {R : Type*} [CommRing R] (β γ : R) (T : Tensor4 R) :
    sliceB β (sliceG γ T) = sliceG γ (sliceB β T) := by
  ext i a b
  simp only [sliceB, sliceG, sliceVec]
  split_ifs with ha hb
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  · simp only [zero_mul, Finset.sum_const_zero]
  · simp only [zero_mul, Finset.sum_const_zero]
  · rfl

theorem toOuterMeasure_sliceV_zero_le {F : Type*} [Field F] [Fintype F]
    {T : Tensor4 F} (hT : T ≠ 0) :
    (PMF.uniformOfFintype F).toOuterMeasure {v : F | sliceV v T = 0} ≤
      (3 : ℝ≥0∞) / Fintype.card F := by
  have hg : (fun (p : Fin 3 × Fin 3) (j : Fin 4) => T j p.1 p.2) ≠ 0 := fun h0 =>
    hT (funext fun j => funext fun a => funext fun b => congrFun (congrFun h0 (a, b)) j)
  refine ((PMF.uniformOfFintype F).toOuterMeasure.mono fun v hv => ?_).trans
    (toOuterMeasure_sliceVec_zero_le (by omega) hg)
  ext ⟨a, b⟩ i
  exact congrFun (congrFun (congrFun hv i) a) b

theorem toOuterMeasure_sliceB_zero_le {F : Type*} [Field F] [Fintype F]
    {T : Tensor4 F} (hT : T ≠ 0) :
    (PMF.uniformOfFintype F).toOuterMeasure {β : F | sliceB β T = 0} ≤
      (2 : ℝ≥0∞) / Fintype.card F := by
  have hg : (fun (p : Fin 4 × Fin 3) (j : Fin 3) => T p.1 j p.2) ≠ 0 := fun h0 =>
    hT (funext fun i => funext fun j => funext fun b => congrFun (congrFun h0 (i, b)) j)
  refine ((PMF.uniformOfFintype F).toOuterMeasure.mono fun β hβ => ?_).trans
    (toOuterMeasure_sliceVec_zero_le (by omega) hg)
  ext ⟨i, b⟩ a
  exact congrFun (congrFun (congrFun hβ i) a) b

theorem toOuterMeasure_sliceG_zero_le {F : Type*} [Field F] [Fintype F]
    {T : Tensor4 F} (hT : T ≠ 0) :
    (PMF.uniformOfFintype F).toOuterMeasure {γ : F | sliceG γ T = 0} ≤
      (2 : ℝ≥0∞) / Fintype.card F := by
  have hg : (fun (p : Fin 4 × Fin 3) (j : Fin 3) => T p.1 p.2 j) ≠ 0 := fun h0 =>
    hT (funext fun i => funext fun a => funext fun j => congrFun (congrFun h0 (i, a)) j)
  refine ((PMF.uniformOfFintype F).toOuterMeasure.mono fun γ hγ => ?_).trans
    (toOuterMeasure_sliceVec_zero_le (by omega) hg)
  ext ⟨i, a⟩ b
  exact congrFun (congrFun (congrFun hγ i) a) b

/-- Evaluate every entry of a polynomial tensor `T : Tensor4 F[X]` at `ζ : F`. -/
@[expose] def evalTensor {F : Type*} [CommRing F] (ζ : F) (T : Tensor4 F[X]) : Tensor4 F :=
  fun i a b => (T i a b).eval ζ

/-- Reduce every entry of `T : Tensor4 F[X]` modulo monic `V : F[X]`. -/
@[expose] noncomputable def modTensor {F : Type*} [Field F] (V : F[X]) (T : Tensor4 F[X]) :
    Tensor4 F[X] :=
  fun i a b => T i a b %ₘ V

theorem evalTensor_zero {F : Type*} [CommRing F] (ζ : F) :
    evalTensor ζ (0 : Tensor4 F[X]) = 0 := by
  ext i a b
  simp [evalTensor]

theorem evalTensor_sliceV {F : Type*} [CommRing F] (ζ v : F) (T : Tensor4 F[X]) :
    evalTensor ζ (sliceV (C v) T) = sliceV v (evalTensor ζ T) := by
  ext i a b
  simp only [evalTensor, sliceV, sliceVec]
  split_ifs
  · change (evalRingHom ζ) (∑ j : Fin 4, T j a b * C v ^ j.val) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [coe_evalRingHom, eval_mul, eval_pow, eval_C]
  · simp only [eval_zero]

theorem evalTensor_sliceB {F : Type*} [CommRing F] (ζ β : F) (T : Tensor4 F[X]) :
    evalTensor ζ (sliceB (C β) T) = sliceB β (evalTensor ζ T) := by
  ext i a b
  simp only [evalTensor, sliceB, sliceVec]
  split_ifs
  · change (evalRingHom ζ) (∑ j : Fin 3, T i j b * C β ^ j.val) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [coe_evalRingHom, eval_mul, eval_pow, eval_C]
  · simp only [eval_zero]

theorem evalTensor_sliceG {F : Type*} [CommRing F] (ζ γ : F) (T : Tensor4 F[X]) :
    evalTensor ζ (sliceG (C γ) T) = sliceG γ (evalTensor ζ T) := by
  ext i a b
  simp only [evalTensor, sliceG, sliceVec]
  split_ifs
  · change (evalRingHom ζ) (∑ j : Fin 3, T i a j * C γ ^ j.val) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [coe_evalRingHom, eval_mul, eval_pow, eval_C]
  · simp only [eval_zero]

private theorem modByMonic_mul_C {F : Type*} [Field F] {V : F[X]} (hV : V.Monic)
    (p : F[X]) (c : F) : (p * C c) %ₘ V = (p %ₘ V) * C c := by
  by_cases hc : c = 0
  · subst hc
    simp
  · have hlt : ((p %ₘ V) * C c).degree < V.degree := by
      simpa only [degree_mul_C hc] using degree_modByMonic_lt p hV
    conv_lhs => rw [← modByMonic_add_div p V]
    rw [add_mul, mul_assoc, add_modByMonic,
      (modByMonic_eq_zero_iff_dvd hV).mpr (dvd_mul_right _ _), add_zero,
      (modByMonic_eq_self_iff hV).mpr hlt]

private theorem modTensor_sliceVec_sum {F : Type*} [Field F] {V : F[X]} (hV : V.Monic)
    {m : ℕ} (x : F) (g : Fin m → F[X]) :
    (∑ j : Fin m, g j * C x ^ j.val) %ₘ V = ∑ j : Fin m, (g j %ₘ V) * C x ^ j.val := by
  classical
  let s : Finset (Fin m) := Finset.univ
  change (∑ j ∈ s, g j * C x ^ j.val) %ₘ V = ∑ j ∈ s, (g j %ₘ V) * C x ^ j.val
  induction s using Finset.induction_on with
  | empty => simp [zero_modByMonic]
  | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, add_modByMonic, ih, ← map_pow,
        modByMonic_mul_C hV, map_pow]

theorem modTensor_sliceV {F : Type*} [Field F] {V : F[X]} (hV : V.Monic)
    (v : F) (T : Tensor4 F[X]) :
    modTensor V (sliceV (C v) T) = sliceV (C v) (modTensor V T) := by
  funext i a b
  simp only [modTensor, sliceV, sliceVec]
  split_ifs
  · exact modTensor_sliceVec_sum hV v fun j => T j a b
  · exact zero_modByMonic V

theorem modTensor_sliceB {F : Type*} [Field F] {V : F[X]} (hV : V.Monic)
    (β : F) (T : Tensor4 F[X]) :
    modTensor V (sliceB (C β) T) = sliceB (C β) (modTensor V T) := by
  funext i a b
  simp only [modTensor, sliceB, sliceVec]
  split_ifs
  · exact modTensor_sliceVec_sum hV β fun j => T i j b
  · exact zero_modByMonic V

theorem modTensor_sliceG {F : Type*} [Field F] {V : F[X]} (hV : V.Monic)
    (γ : F) (T : Tensor4 F[X]) :
    modTensor V (sliceG (C γ) T) = sliceG (C γ) (modTensor V T) := by
  funext i a b
  simp only [modTensor, sliceG, sliceVec]
  split_ifs
  · exact modTensor_sliceVec_sum hV γ fun j => T i a j
  · exact zero_modByMonic V

private def coeffTensor {F : Type*} [CommRing F] (k : ℕ) (T : Tensor4 F[X]) : Tensor4 F :=
  fun i a b => (T i a b).coeff k

theorem toOuterMeasure_sliceV_poly_zero_le {F : Type*} [Field F] [Fintype F]
    {T : Tensor4 F[X]} (hT : T ≠ 0) :
    (PMF.uniformOfFintype F).toOuterMeasure {v : F | sliceV (C v) T = 0} ≤
      (3 : ℝ≥0∞) / Fintype.card F := by
  have hk : ∃ k, coeffTensor k T ≠ 0 := by
    by_contra h
    push Not at h
    exact hT (funext fun i => funext fun a => funext fun b => by
      ext k
      exact congrFun (congrFun (congrFun (h k) i) a) b)
  obtain ⟨k, hk0⟩ := hk
  refine ((PMF.uniformOfFintype F).toOuterMeasure.mono fun v hv => ?_).trans
    (toOuterMeasure_sliceV_zero_le hk0)
  ext i a b
  have hc := congrArg (fun M : Tensor4 F[X] => (M i a b).coeff k) hv
  simp only [sliceV, sliceVec, coeffTensor, Pi.zero_apply, coeff_zero] at hc ⊢
  split_ifs with hi
  · simpa [hi, coeff_sum, ← map_pow, coeff_mul_C] using hc
  · rfl

theorem toOuterMeasure_sliceB_poly_zero_le {F : Type*} [Field F] [Fintype F]
    {T : Tensor4 F[X]} (hT : T ≠ 0) :
    (PMF.uniformOfFintype F).toOuterMeasure {β : F | sliceB (C β) T = 0} ≤
      (2 : ℝ≥0∞) / Fintype.card F := by
  have hk : ∃ k, coeffTensor k T ≠ 0 := by
    by_contra h
    push Not at h
    exact hT (funext fun i => funext fun a => funext fun b => by
      ext k
      exact congrFun (congrFun (congrFun (h k) i) a) b)
  obtain ⟨k, hk0⟩ := hk
  refine ((PMF.uniformOfFintype F).toOuterMeasure.mono fun β hβ => ?_).trans
    (toOuterMeasure_sliceB_zero_le hk0)
  ext i a b
  have hc := congrArg (fun M : Tensor4 F[X] => (M i a b).coeff k) hβ
  simp only [sliceB, sliceVec, coeffTensor, Pi.zero_apply, coeff_zero] at hc ⊢
  split_ifs with ha
  · simpa [ha, coeff_sum, ← map_pow, coeff_mul_C] using hc
  · rfl

theorem toOuterMeasure_sliceG_poly_zero_le {F : Type*} [Field F] [Fintype F]
    {T : Tensor4 F[X]} (hT : T ≠ 0) :
    (PMF.uniformOfFintype F).toOuterMeasure {γ : F | sliceG (C γ) T = 0} ≤
      (2 : ℝ≥0∞) / Fintype.card F := by
  have hk : ∃ k, coeffTensor k T ≠ 0 := by
    by_contra h
    push Not at h
    exact hT (funext fun i => funext fun a => funext fun b => by
      ext k
      exact congrFun (congrFun (congrFun (h k) i) a) b)
  obtain ⟨k, hk0⟩ := hk
  refine ((PMF.uniformOfFintype F).toOuterMeasure.mono fun γ hγ => ?_).trans
    (toOuterMeasure_sliceG_zero_le hk0)
  ext i a b
  have hc := congrArg (fun M : Tensor4 F[X] => (M i a b).coeff k) hγ
  simp only [sliceG, sliceVec, coeffTensor, Pi.zero_apply, coeff_zero] at hc ⊢
  split_ifs with hb
  · simpa [hb, coeff_sum, ← map_pow, coeff_mul_C] using hc
  · rfl

theorem toOuterMeasure_evalTensor_zero_le {F : Type*} [Field F] [Fintype F]
    {T : Tensor4 F[X]} (hT : T ≠ 0) {M : ℕ} (hdeg : ∀ i a b, (T i a b).natDegree ≤ M) :
    (PMF.uniformOfFintype F).toOuterMeasure {ζ : F | evalTensor ζ T = 0} ≤
      (M : ℝ≥0∞) / Fintype.card F := by
  classical
  have hij : ∃ i a b, T i a b ≠ 0 := by
    by_contra h
    push Not at h
    exact hT (funext fun i => funext fun a => funext fun b => h i a b)
  obtain ⟨i, a, b, hne⟩ := hij
  refine le_trans (PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq hne (hdeg i a b) (by simp)
    fun ζ hζ => ?_) (le_refl _)
  have he := congrFun (congrFun (congrFun hζ i) a) b
  simpa [evalTensor] using he

private noncomputable def fsLinF {F : Type*} [CommRing F] (fP : F[X]) : Fin 2 → Fin 2 → F[X] :=
  ![![fP, 1], ![fP, 1]]

private noncomputable def fsLinPair {F : Type*} [CommRing F] (p q : F[X]) :
    Fin 2 → Fin 2 → F[X] :=
  ![![p, 1], ![q, 1]]

private def mul22 {R : Type*} [Semiring R] (A B : Fin 2 → Fin 2 → R) : Fin 3 → Fin 3 → R :=
  fun i j => ∑ a₀ : Fin 2, ∑ a₁ : Fin 2, ∑ b₀ : Fin 2, ∑ b₁ : Fin 2,
    if a₀.val + a₁.val = i.val ∧ b₀.val + b₁.val = j.val then A a₀ b₀ * B a₁ b₁ else 0

private def eval22 {R : Type*} [CommRing R] (β γ : R) (A : Fin 2 → Fin 2 → R) : R :=
  ∑ a : Fin 2, ∑ b : Fin 2, A a b * β ^ a.val * γ ^ b.val

private def eval33 {R : Type*} [CommRing R] (β γ : R) (M : Fin 3 → Fin 3 → R) : R :=
  ∑ i : Fin 3, ∑ j : Fin 3, M i j * β ^ i.val * γ ^ j.val

private theorem eval33_mul22 {R : Type*} [CommRing R] (β γ : R) (A B : Fin 2 → Fin 2 → R) :
    eval33 β γ (mul22 A B) = eval22 β γ A * eval22 β γ B := by
  simp only [eval33, eval22, mul22, Fin.sum_univ_three, Fin.sum_univ_two, Fin.val_zero,
    Fin.val_one, Fin.val_two]
  norm_num
  ring

/-- `Tensor4 F[X]` encoding `plookupAggPoly - qP * (X ^ (d + 2) - 1)` in `(v, β, γ)`. -/
noncomputable def aggSubTensor {F : Type*} [Field F] (d : ℕ) (ω : F)
    (fP tP h₁P h₂P zP qP : F[X]) : Tensor4 F[X] :=
  let sX : F[X] := C ω * X
  let numM := mul22 (fsLinF fP) (fsLinPair tP (tP.comp sX))
  let denM := mul22 (fsLinPair h₁P (h₁P.comp sX)) (fsLinPair h₂P (h₂P.comp sX))
  fun i a b =>
    match i with
    | 0 => if a.val = 0 ∧ b.val = 0 then
        Lagrange.basis Finset.univ (plookupNodes d ω) 0 * (zP - 1) - qP * (X ^ (d + 2) - 1)
      else 0
    | 1 => (X - C (ω ^ (d + 1))) * (zP * numM a b - zP.comp sX * denM a b)
    | 2 => if a.val = 0 ∧ b.val = 0 then
        Lagrange.basis Finset.univ (plookupNodes d ω) (Fin.last (d + 1)) * (h₁P - h₂P.comp sX)
      else 0
    | 3 => if a.val = 0 ∧ b.val = 0 then
        Lagrange.basis Finset.univ (plookupNodes d ω) (Fin.last (d + 1)) * (zP - 1)
      else 0

/-- Modulo `X ^ (d + 2) - 1` tensor encoding the subgroup IOP failure condition. -/
noncomputable def aggModTensor {F : Type*} [Field F] (d : ℕ) (ω : F)
    (fP tP h₁P h₂P zP : F[X]) : Tensor4 F[X] :=
  modTensor (X ^ (d + 2) - 1) (aggSubTensor d ω fP tP h₁P h₂P zP 0)

theorem modTensor_aggSubTensor {F : Type*} [Field F] (d : ℕ) (ω : F)
    (fP tP h₁P h₂P zP qP : F[X]) :
    modTensor (X ^ (d + 2) - 1) (aggSubTensor d ω fP tP h₁P h₂P zP qP) =
      aggModTensor d ω fP tP h₁P h₂P zP := by
  funext i a b
  have hmon : (X ^ (d + 2) - (1 : F[X])).Monic := by
    rw [← C_1]
    exact monic_X_pow_sub_C 1 (by omega)
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    rcases i with ⟨k, hk⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  rcases hi with rfl | rfl | rfl | rfl
  · simp only [aggModTensor, modTensor, aggSubTensor]
    split_ifs
    · rw [sub_modByMonic, (modByMonic_eq_zero_iff_dvd hmon).mpr (dvd_mul_left _ _), sub_zero,
        zero_mul, sub_zero]
    · simp only [zero_modByMonic]
  · simp only [aggModTensor, modTensor, aggSubTensor]
  · simp only [aggModTensor, modTensor, aggSubTensor]
  · simp only [aggModTensor, modTensor, aggSubTensor]

private theorem sliceBG_aggSubTensor_row1 {F : Type*} [Field F] (d : ℕ) (ω β γ : F)
    (fP tP h₁P h₂P zP qP : F[X]) :
    sliceB (C β) (sliceG (C γ) (aggSubTensor d ω fP tP h₁P h₂P zP qP)) 1 0 0 =
      (X - C (ω ^ (d + 1))) *
        (zP * C (1 + β) * (C γ + fP) *
            (C (γ * (1 + β)) + tP + C β * tP.comp (C ω * X)) -
          zP.comp (C ω * X) *
            (C (γ * (1 + β)) + h₁P + C β * h₁P.comp (C ω * X)) *
            (C (γ * (1 + β)) + h₂P + C β * h₂P.comp (C ω * X))) := by
  have h1 : sliceB (C β) (sliceG (C γ) (aggSubTensor d ω fP tP h₁P h₂P zP qP)) 1 0 0 =
      (X - C (ω ^ (d + 1))) *
        (zP * eval33 (C β) (C γ) (mul22 (fsLinF fP) (fsLinPair tP (tP.comp (C ω * X)))) -
          zP.comp (C ω * X) * eval33 (C β) (C γ)
            (mul22 (fsLinPair h₁P (h₁P.comp (C ω * X))) (fsLinPair h₂P (h₂P.comp (C ω * X))))) := by
    simp only [sliceB, sliceG, sliceVec, aggSubTensor, Fin.val_zero, ↓reduceIte, eval33,
      Fin.sum_univ_three, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
    ring
  rw [h1, eval33_mul22, eval33_mul22]
  have hf : eval22 (C β) (C γ) (fsLinF fP) = C (1 + β) * (C γ + fP) := by
    simp only [eval22, fsLinF, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      map_add, map_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hp : ∀ p r : F[X], eval22 (C β) (C γ) (fsLinPair p r) =
      C (γ * (1 + β)) + p + C β * r := fun p r => by
    simp only [eval22, fsLinPair, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      map_mul, map_add, map_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hf, hp, hp, hp]
  ring

theorem natDegree_aggSubTensor_le {F : Type*} [Field F] {d D : ℕ} (ω : F) (hD : d + 1 ≤ D)
    {fP tP h₁P h₂P zP qP : F[X]} (hf : fP.natDegree ≤ D) (ht : tP.natDegree ≤ D)
    (hh₁ : h₁P.natDegree ≤ D) (hh₂ : h₂P.natDegree ≤ D) (hz : zP.natDegree ≤ D)
    (hq : qP.natDegree + (d + 2) ≤ 3 * D + 1) (i : Fin 4) (a b : Fin 3) :
    (aggSubTensor d ω fP tP h₁P h₂P zP qP i a b).natDegree ≤ 3 * D + 1 := by
  have hx1 : (C ω * X : F[X]).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
  have hcomp : ∀ p : F[X], p.natDegree ≤ D → (p.comp (C ω * X)).natDegree ≤ D := fun p hp =>
    natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hx1).trans (by simp [hp]))
  have hbas : ∀ k : Fin (d + 2),
      (Lagrange.basis Finset.univ (plookupNodes d ω) k).natDegree ≤ D := by
    intro k
    rw [Lagrange.basis]
    refine (natDegree_prod_le _ _).trans ?_
    have h1 : ∀ j : Fin (d + 2),
        (Lagrange.basisDivisor (plookupNodes d ω k) (plookupNodes d ω j)).natDegree ≤ 1 := by
      intro j
      by_cases he : plookupNodes d ω k = plookupNodes d ω j
      · rw [he, Lagrange.natDegree_basisDivisor_self]
        omega
      · rw [Lagrange.natDegree_basisDivisor_of_ne he]
    calc ∑ j ∈ Finset.univ.erase k,
          (Lagrange.basisDivisor (plookupNodes d ω k) (plookupNodes d ω j)).natDegree
        ≤ ∑ _j ∈ Finset.univ.erase k, 1 := Finset.sum_le_sum fun j _ => h1 j
      _ = (Finset.univ.erase k).card := by simp
      _ = d + 1 := by simp [Finset.card_erase_of_mem]
      _ ≤ D := hD
  have hmul : ∀ A B : Fin 2 → Fin 2 → F[X], (∀ u v, (A u v).natDegree ≤ D) →
      (∀ u v, (B u v).natDegree ≤ D) → (mul22 A B a b).natDegree ≤ 2 * D := by
    intro A B hA hB
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun a₀ _ =>
      (natDegree_sum_le _ _).trans (Finset.sup_le fun a₁ _ =>
      (natDegree_sum_le _ _).trans (Finset.sup_le fun b₀ _ =>
      (natDegree_sum_le _ _).trans (Finset.sup_le fun b₁ _ => ?_))))
    dsimp only [Function.comp_def]
    split_ifs
    · exact natDegree_mul_le.trans (by
        have ha' := hA a₀ b₀
        have hb' := hB a₁ b₁
        omega)
    · simp
  have h22f : ∀ u v, (fsLinF fP u v).natDegree ≤ D := fun u v => by
    rcases u with ⟨_ | _, _⟩ <;> rcases v with ⟨_ | _, _⟩ <;> simp [fsLinF, hf]
  have h22p : ∀ p q : F[X], p.natDegree ≤ D → q.natDegree ≤ D →
      ∀ u v, (fsLinPair p q u v).natDegree ≤ D := fun p q hp' hq' u v => by
    rcases u with ⟨_ | _, _⟩ <;> rcases v with ⟨_ | _, _⟩ <;> simp [fsLinPair, hp', hq']
  have ht' := hcomp tP ht
  have hh₁' := hcomp h₁P hh₁
  have hh₂' := hcomp h₂P hh₂
  have hz' := hcomp zP hz
  have hz1 : (zP - 1).natDegree ≤ D := (natDegree_sub_le zP 1).trans (max_le hz (by simp))
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    rcases i with ⟨k, hk⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  rcases hi with rfl | rfl | rfl | rfl
  · dsimp only [aggSubTensor]
    split_ifs
    · have h0 := hbas 0
      have hvan : (X ^ (d + 2) - (1 : F[X])).natDegree ≤ d + 2 := by
        rw [← C_1]
        exact (natDegree_X_pow_sub_C (a := (1 : F))).le
      exact (natDegree_sub_le _ _).trans (max_le
        ((natDegree_mul_le.trans (add_le_add h0 hz1)).trans (by omega))
        ((natDegree_mul_le.trans (add_le_add le_rfl hvan)).trans hq))
    · simp
  · dsimp only [aggSubTensor]
    have hnm := hmul _ _ h22f (h22p _ _ ht ht')
    have hdm := hmul _ _ (h22p _ _ hh₁ hh₁') (h22p _ _ hh₂ hh₂')
    have hlin : (X - C (ω ^ (d + 1))).natDegree ≤ 1 := (natDegree_sub_le X _).trans (by simp)
    have hsub : (zP * mul22 (fsLinF fP) (fsLinPair tP (tP.comp (C ω * X))) a b -
        zP.comp (C ω * X) *
          mul22 (fsLinPair h₁P (h₁P.comp (C ω * X)))
            (fsLinPair h₂P (h₂P.comp (C ω * X))) a b).natDegree ≤ 3 * D :=
      (natDegree_sub_le _ _).trans (max_le
        ((natDegree_mul_le.trans (add_le_add hz hnm)).trans (by omega))
        ((natDegree_mul_le.trans (add_le_add hz' hdm)).trans (by omega)))
    exact (natDegree_mul_le.trans (add_le_add hlin hsub)).trans (by omega)
  · dsimp only [aggSubTensor]
    split_ifs
    · have h0 := hbas (Fin.last (d + 1))
      exact (natDegree_mul_le.trans (add_le_add h0
        ((natDegree_sub_le _ _).trans (max_le hh₁ hh₂')))).trans (by omega)
    · simp
  · dsimp only [aggSubTensor]
    split_ifs
    · have h0 := hbas (Fin.last (d + 1))
      exact (natDegree_mul_le.trans (add_le_add h0 hz1)).trans (by omega)
    · simp

theorem natDegree_slice_le {F : Type*} [CommRing F] {T : Tensor4 F[X]} {M : ℕ}
    (hM : ∀ i a b, (T i a b).natDegree ≤ M) :
    (∀ v i a b, (sliceV (C v) T i a b).natDegree ≤ M) ∧
    (∀ β i a b, (sliceB (C β) T i a b).natDegree ≤ M) ∧
    (∀ γ i a b, (sliceG (C γ) T i a b).natDegree ≤ M) := by
  have hs : ∀ {m : ℕ} (x : F) (g : Fin m → F[X]), (∀ j, (g j).natDegree ≤ M) →
      (∑ j : Fin m, g j * C x ^ j.val).natDegree ≤ M := fun x g hg =>
    (natDegree_sum_le _ _).trans (Finset.sup_le fun j _ =>
      natDegree_mul_le.trans (by simpa [← map_pow] using hg j))
  refine ⟨fun v i a b => ?_, fun β i a b => ?_, fun γ i a b => ?_⟩
  · dsimp only [sliceV, sliceVec]
    split_ifs
    · exact hs _ _ fun j => hM _ _ _
    · simp
  · dsimp only [sliceB, sliceVec]
    split_ifs
    · exact hs _ _ fun j => hM _ _ _
    · simp
  · dsimp only [sliceG, sliceVec]
    split_ifs
    · exact hs _ _ fun j => hM _ _ _
    · simp

theorem evalTensor_slice_aggSubTensor {F : Type*} [Field F] (d : ℕ) (ω β γ v ζ : F)
    (fP tP h₁P h₂P zP qP : F[X]) :
    (plookupAggPoly d ω β γ v fP tP h₁P h₂P zP).eval ζ - qP.eval ζ * (ζ ^ (d + 2) - 1) =
      evalTensor ζ (sliceV (C v) (sliceB (C β) (sliceG (C γ)
        (aggSubTensor d ω fP tP h₁P h₂P zP qP)))) 0 0 0 := by
  have h1e := congrArg (eval ζ) (sliceBG_aggSubTensor_row1 d ω β γ fP tP h₁P h₂P zP qP)
  have h0 : sliceB (C β) (sliceG (C γ) (aggSubTensor d ω fP tP h₁P h₂P zP qP)) 0 0 0 =
      Lagrange.basis Finset.univ (plookupNodes d ω) 0 * (zP - 1) - qP * (X ^ (d + 2) - 1) := by
    simp only [sliceB, sliceG, sliceVec, aggSubTensor, Fin.sum_univ_three, Fin.val_zero,
      Fin.val_one, Fin.val_two, ↓reduceIte, pow_zero, pow_one, mul_one]
    simp
  have h2 : sliceB (C β) (sliceG (C γ) (aggSubTensor d ω fP tP h₁P h₂P zP qP)) 2 0 0 =
      Lagrange.basis Finset.univ (plookupNodes d ω) (Fin.last (d + 1)) *
        (h₁P - h₂P.comp (C ω * X)) := by
    simp only [sliceB, sliceG, sliceVec, aggSubTensor, Fin.sum_univ_three, Fin.val_zero,
      Fin.val_one, Fin.val_two, ↓reduceIte, pow_zero, pow_one, mul_one]
    simp
  have h3 : sliceB (C β) (sliceG (C γ) (aggSubTensor d ω fP tP h₁P h₂P zP qP)) 3 0 0 =
      Lagrange.basis Finset.univ (plookupNodes d ω) (Fin.last (d + 1)) * (zP - 1) := by
    simp only [sliceB, sliceG, sliceVec, aggSubTensor, Fin.sum_univ_three, Fin.val_zero,
      Fin.val_one, Fin.val_two, ↓reduceIte, pow_zero, pow_one, mul_one]
    simp
  rw [eval_plookupAggPoly]
  have hv1 : (1 : Fin 4).val = 1 := rfl
  have hv3 : (3 : Fin 4).val = 3 := rfl
  simp only [evalTensor, sliceV, sliceVec, Fin.val_zero, ↓reduceIte, Fin.sum_univ_four,
    hv1, Fin.val_two, hv3, pow_zero, mul_one, h0, h2, h3, eval_add, eval_mul, eval_pow, eval_C]
  rw [h1e]
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_comp]
  ring

private theorem evalEq_of_sliceBG_aggModTensor_eq_zero {q d : ℕ} [Fact (Nat.Prime q)]
    {ω : ZMod q} (hω : IsPrimitiveRoot ω (d + 2)) {fP tP h₁P h₂P zP : (ZMod q)[X]}
    {β γ : ZMod q}
    (h0 : sliceB (C β) (sliceG (C γ) (aggModTensor d ω fP tP h₁P h₂P zP)) = 0) :
    plookupEvalLHS (fun i : Fin (d + 1) => fP.eval (ω ^ i.val))
      (fun k : Fin (d + 2) => tP.eval (ω ^ k.val)) β γ =
      plookupEvalRHS (plookupGlueS (d := d) (fun k => h₁P.eval (ω ^ k.val))
        (fun k => h₂P.eval (ω ^ k.val))) β γ := by
  have hmon : (X ^ (d + 2) - (1 : (ZMod q)[X])).Monic := by
    rw [← C_1]
    exact monic_X_pow_sub_C 1 (by omega)
  unfold aggModTensor at h0
  rw [← modTensor_sliceG hmon, ← modTensor_sliceB hmon] at h0
  have hdvd : ∀ i : Fin 4,
      X ^ (d + 2) - 1 ∣ sliceB (C β) (sliceG (C γ) (aggSubTensor d ω fP tP h₁P h₂P zP 0)) i 0 0 :=
    fun i => (modByMonic_eq_zero_iff_dvd hmon).mp (congrFun (congrFun (congrFun h0 i) 0) 0)
  have hroot : ∀ i : Fin 4, ∀ k : Fin (d + 2),
      (sliceB (C β) (sliceG (C γ) (aggSubTensor d ω fP tP h₁P h₂P zP 0)) i 0 0).eval
        (ω ^ k.val) = 0 := fun i k => by
    obtain ⟨r, hr⟩ := hdvd i
    rw [hr, eval_mul, eval_sub, eval_pow, eval_X, eval_one, ← pow_mul, mul_comm k.val (d + 2),
      pow_mul, hω.pow_eq_one, one_pow, sub_self, zero_mul]
  refine plookupIOP_evalEq_of_subgroupCheck hω ((plookupSubgroupCheck_iff (zPoly := zP) hω).mpr ?_)
  have hinj : Set.InjOn (plookupNodes d ω) (Finset.univ : Finset (Fin (d + 2))) :=
    (plookupNodes_injective hω).injOn
  have hbas0 :
      (Lagrange.basis Finset.univ (plookupNodes d ω) 0).eval (ω ^ (0 : Fin (d + 2)).val) = 1 := by
    rw [← plookupNodes_apply d ω 0]
    exact Lagrange.eval_basis_self hinj (Finset.mem_univ 0)
  have hbasL :
      (Lagrange.basis Finset.univ (plookupNodes d ω) (Fin.last (d + 1))).eval (ω ^ (d + 1)) =
        1 := by
    rw [← show plookupNodes d ω (Fin.last (d + 1)) = ω ^ (d + 1) from
      plookupNodes_apply d ω (Fin.last (d + 1))]
    exact Lagrange.eval_basis_self hinj (Finset.mem_univ _)
  have hwrap : ω * ω ^ (d + 1) = 1 := by
    simpa [← pow_succ'] using hω.pow_eq_one
  refine ⟨?_, fun k => ?_, ?_, ?_⟩
  · have h := hroot 0 0
    have hs0 : sliceB (C β) (sliceG (C γ) (aggSubTensor d ω fP tP h₁P h₂P zP 0)) 0 0 0 =
        Lagrange.basis Finset.univ (plookupNodes d ω) 0 * (zP - 1) := by
      simp only [sliceB, sliceG, sliceVec, aggSubTensor, Fin.sum_univ_three, Fin.val_zero,
        Fin.val_one, Fin.val_two, ↓reduceIte, pow_zero, pow_one, mul_one]
      simp
    rw [hs0, eval_mul, eval_sub, eval_one, hbas0, one_mul, Fin.val_zero, pow_zero] at h
    exact sub_eq_zero.mp h
  · have h := hroot 1 k.castSucc
    rw [sliceBG_aggSubTensor_row1] at h
    simp only [eval_mul, eval_sub, eval_X, eval_C, eval_add, eval_comp] at h
    have hne : ω ^ k.castSucc.val - ω ^ (d + 1) ≠ 0 := fun h0 => by
      have hi := hω.pow_inj k.castSucc.isLt (by omega : d + 1 < d + 2) (sub_eq_zero.mp h0)
      exact Nat.ne_of_lt k.isLt (by simpa [Fin.val_castSucc] using hi)
    have hs : ω * ω ^ k.castSucc.val = ω ^ k.succ.val := by
      rw [← pow_succ', Fin.val_castSucc, Fin.val_succ]
    rw [hs] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hne)
  · have h := hroot 2 (Fin.last (d + 1))
    have hs2 : sliceB (C β) (sliceG (C γ) (aggSubTensor d ω fP tP h₁P h₂P zP 0)) 2 0 0 =
        Lagrange.basis Finset.univ (plookupNodes d ω) (Fin.last (d + 1)) *
          (h₁P - h₂P.comp (C ω * X)) := by
      simp only [sliceB, sliceG, sliceVec, aggSubTensor, Fin.sum_univ_three, Fin.val_zero,
        Fin.val_one, Fin.val_two, ↓reduceIte, pow_zero, pow_one, mul_one]
      simp
    rw [hs2, eval_mul, eval_sub, eval_comp, eval_mul, eval_C, eval_X,
      show ω ^ (Fin.last (d + 1) : Fin (d + 2)).val = ω ^ (d + 1) from rfl, hwrap, hbasL,
      one_mul] at h
    exact sub_eq_zero.mp h
  · have h := hroot 3 (Fin.last (d + 1))
    have hs3 : sliceB (C β) (sliceG (C γ) (aggSubTensor d ω fP tP h₁P h₂P zP 0)) 3 0 0 =
        Lagrange.basis Finset.univ (plookupNodes d ω) (Fin.last (d + 1)) * (zP - 1) := by
      simp only [sliceB, sliceG, sliceVec, aggSubTensor, Fin.sum_univ_three, Fin.val_zero,
        Fin.val_one, Fin.val_two, ↓reduceIte, pow_zero, pow_one, mul_one]
      simp
    rw [hs3, eval_mul, eval_sub, eval_one,
      show ω ^ (Fin.last (d + 1) : Fin (d + 2)).val = ω ^ (d + 1) from rfl, hbasL, one_mul] at h
    exact sub_eq_zero.mp h

private theorem exists_notMem_of_toOuterMeasure_lt_one {F : Type*} [Fintype F] [Nonempty F]
    {S : Set F} (h : (PMF.uniformOfFintype F).toOuterMeasure S < 1) : ∃ x : F, x ∉ S := by
  by_contra hAll
  push Not at hAll
  have hS : S = Set.univ := Set.eq_univ_iff_forall.mpr hAll
  have h1 : (PMF.uniformOfFintype F).toOuterMeasure S = 1 := by
    rw [hS, PMF.toOuterMeasure_uniformOfFintype]
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  rw [h1] at h
  exact lt_irrefl 1 h

theorem aggModTensor_slice_ne_zero {q d : ℕ} [Fact (Nat.Prime q)] (hqt : 4 * d + 4 < q)
    {ω : ZMod q} (hω : IsPrimitiveRoot ω (d + 2)) {fP tP h₁P h₂P zP : (ZMod q)[X]}
    (hviol : ∃ i : Fin (d + 1),
      fP.eval (ω ^ i.val) ∉ Set.range fun k : Fin (d + 2) => tP.eval (ω ^ k.val)) :
    let T := aggModTensor d ω fP tP h₁P h₂P zP
    let fV : Fin (d + 1) → ZMod q := fun i => fP.eval (ω ^ i.val)
    let tV : Fin (d + 2) → ZMod q := fun k => tP.eval (ω ^ k.val)
    let h₁V : Fin (d + 2) → ZMod q := fun k => h₁P.eval (ω ^ k.val)
    let h₂V : Fin (d + 2) → ZMod q := fun k => h₂P.eval (ω ^ k.val)
    T ≠ 0 ∧
      (∀ β, (diffBG fV tV h₁V h₂V).map (evalRingHom β) ≠ 0 → sliceB (C β) T ≠ 0) ∧
      (∀ γ, (diffBG fV tV h₁V h₂V).eval₂ (RingHom.id _) (C γ) ≠ 0 → sliceG (C γ) T ≠ 0) ∧
      (∀ β γ, plookupEvalLHS fV tV β γ ≠ plookupEvalRHS (plookupGlueS h₁V h₂V) β γ →
        sliceB (C β) (sliceG (C γ) T) ≠ 0) := by
  intro T fV tV h₁V h₂V
  have hne : diffBG fV tV h₁V h₂V ≠ 0 := diffBG_ne_zero hqt hviol h₁V h₂V
  have hlt : ((2 * d + 2 : ℕ) : ℝ≥0∞) / q < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
    exact Nat.cast_lt.mpr (by omega)
  have hBG : ∀ β γ, plookupEvalLHS fV tV β γ ≠ plookupEvalRHS (plookupGlueS h₁V h₂V) β γ →
      sliceB (C β) (sliceG (C γ) T) ≠ 0 := fun β γ hneq h0 =>
    hneq (evalEq_of_sliceBG_aggModTensor_eq_zero hω h0)
  have hB : ∀ β, (diffBG fV tV h₁V h₂V).map (evalRingHom β) ≠ 0 → sliceB (C β) T ≠ 0 :=
    fun β hb h0 => by
      obtain ⟨γ, hγ⟩ := exists_notMem_of_toOuterMeasure_lt_one
        ((toOuterMeasure_diffBG_eval_beta_le hb).trans_lt hlt)
      exact hBG β γ hγ (by rw [sliceB_sliceG_comm, h0, sliceG_zero])
  have hG : ∀ γ, (diffBG fV tV h₁V h₂V).eval₂ (RingHom.id _) (C γ) ≠ 0 →
      sliceG (C γ) T ≠ 0 := fun γ hg h0 => by
    obtain ⟨β, hβ⟩ := exists_notMem_of_toOuterMeasure_lt_one
      ((toOuterMeasure_diffBG_eval_gamma_le hg).trans_lt hlt)
    exact hBG β γ hβ (by rw [h0, sliceB_zero])
  have hT : T ≠ 0 := fun h0 => by
    obtain ⟨β, hβ⟩ := exists_notMem_of_toOuterMeasure_lt_one
      ((toOuterMeasure_diffBG_beta_zero_le hne).trans_lt hlt)
    exact hB β hβ (by rw [h0, sliceB_zero])
  exact ⟨hT, hB, hG, hBG⟩

theorem toOuterMeasure_eval_aggSub_zero_le {q d M : ℕ} [Fact (Nat.Prime q)]
    {S : Tensor4 (ZMod q)[X]} (hmod : modTensor (X ^ (d + 2) - 1) S ≠ 0)
    (hdeg : ∀ i a b, (S i a b).natDegree ≤ M) :
    (PMF.uniformOfFintype (ZMod q)).toOuterMeasure {ζ : ZMod q | evalTensor ζ S = 0} ≤
      (M : ℝ≥0∞) / q := by
  have hS0 : S ≠ 0 := fun h0 => hmod (by
    ext i a b
    simp [modTensor, h0, zero_modByMonic])
  simpa [ZMod.card] using toOuterMeasure_evalTensor_zero_le hS0 hdeg

end Tensor4Slicing

end Cslib.Crypto.Protocols.Plookup
