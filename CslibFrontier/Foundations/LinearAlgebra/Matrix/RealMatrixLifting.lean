/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.QuaternionicMatrix
public import Mathlib.Analysis.Matrix.Order

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Rank Spectral Padding and Direct-Sum Quaternionic Matrix Lifting

Provides the spectral decomposition, slack padding, and cyclic block-shift quaternionic lifting
machinery for arbitrary-rank real symmetric matrix signing:

1. **Low-rank PSD factorization & slack padding** (`exists_block_factor_of_posSemidef_rank_le`,
   `exists_slack_padding_rank_one`): decomposes `P ⪰ 0` of rank `≤ 4 * s` into `s * 4` outer
   products and pads `I - ∑ (P_e + Q_e)` with equal rank-`≤ 1` dummy pairs `P_d = Q_d`.
2. **Cyclic block-shift direct-sum quaternionic lift** (`directSumVec`,
   `directSumVec_normSq`, `directSumVec_expect_quatOuter`, `evenBlockVec`,
   `directSumVec_evenBlockQuad`): lifts `(a_{b, t})` into `ℍ^{s d'}` with deterministic norm
   `s ‖a‖_F²`, exact block-diagonal real expectation, and `evenBlockVec` recovery of `xᵀ P x`.

## Main definitions

* `Cslib.RealMatrixSigning.directSumVec`: cyclic block-shift quaternionic lift in `ℍ^{s d'}`.
* `Cslib.RealMatrixSigning.evenBlockVec`: block-`c` real vector embedding into `ℂ^{2 s d'}`.

## Main results

* `Cslib.RealMatrixSigning.exists_block_factor_of_posSemidef_rank_le`
* `Cslib.RealMatrixSigning.exists_slack_padding_rank_one`
* `Cslib.RealMatrixSigning.directSumVec_normSq`,
  `Cslib.RealMatrixSigning.directSumVec_expect_quatOuter`,
  `Cslib.RealMatrixSigning.evenBlockVec_normSq`,
  `Cslib.RealMatrixSigning.directSumVec_evenBlockQuad`
-/

public section

namespace Cslib.RealMatrixSigning

open _root_.Matrix Finset Cslib.QuatMatrix
open scoped BigOperators Matrix MatrixOrder ComplexOrder

section LowRankSpectralAndPadding

private theorem posSemidef_spectral_decomp {d' : ℕ} {P : Matrix (Fin d') (Fin d') ℝ}
    (hP : P.PosSemidef) :
    let U : Matrix (Fin d') (Fin d') ℝ :=
      (hP.isHermitian.eigenvectorUnitary : Matrix (Fin d') (Fin d') ℝ)
    P = ∑ k : Fin d', (hP.isHermitian.eigenvalues k) • vecMulVec (U.col k) (U.col k) ∧
      Uᵀ * U = 1 ∧ (∀ k, 0 ≤ hP.isHermitian.eigenvalues k) := by
  intro U
  have hsp := hP.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hsp
  have hUstar : star U = Uᵀ := by simp [Matrix.star_eq_conjTranspose]
  have hUtU : Uᵀ * U = 1 := hUstar ▸ Unitary.coe_star_mul_self hP.isHermitian.eigenvectorUnitary
  refine ⟨?_, hUtU, fun k => hP.eigenvalues_nonneg k⟩
  have hsp' : P = U * diagonal hP.isHermitian.eigenvalues * Uᵀ := by
    convert hsp using 1; simp [U, hUstar, RCLike.ofReal_real_eq_id]
  ext i j; conv_lhs => rw [hsp']
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    mem_univ, ↓reduceIte, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Matrix.col_apply,
    Matrix.transpose_apply, smul_eq_mul]
  exact sum_congr rfl fun k _ => by ring

private theorem col_dot_col_of_ortho {d' : ℕ} {U : Matrix (Fin d') (Fin d') ℝ}
    (hUtU : Uᵀ * U = 1) (j k : Fin d') : U.col j ⬝ᵥ U.col k = if j = k then 1 else 0 := by
  have h := congrFun (congrFun hUtU j) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
  simpa [dotProduct, Matrix.col_apply] using h

private theorem exists_sum_vecMulVec_nonzero_eigs {d' k : ℕ}
    {P : Matrix (Fin d') (Fin d') ℝ} (hP : P.PosSemidef) (hrank : P.rank ≤ k)
    {U : Matrix (Fin d') (Fin d') ℝ}
    (hdecomp : P = ∑ k : Fin d', (hP.isHermitian.eigenvalues k) • vecMulVec (U.col k) (U.col k))
    (hUtU : Uᵀ * U = 1) :
    (Finset.univ.filter fun i => hP.isHermitian.eigenvalues i ≠ 0).card ≤ k := by
  classical
  let S : Finset (Fin d') := Finset.univ.filter fun i => hP.isHermitian.eigenvalues i ≠ 0
  have hcol_li : LinearIndependent ℝ (fun i : S => U.col i.val) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hdot : (∑ j : S, c j • U.col j.val) ⬝ᵥ U.col i.val = 0 := by rw [hc, zero_dotProduct]
    have hunit (j : S) : U.col j.val ⬝ᵥ U.col i.val = if j = i then 1 else 0 := by
      by_cases hj : j = i
      · subst hj; simpa using col_dot_col_of_ortho hUtU j.val j.val
      · simpa [hj, fun h => hj (Subtype.ext h)] using col_dot_col_of_ortho hUtU j.val i.val
    rw [sum_dotProduct] at hdot
    simpa [smul_dotProduct, hunit, smul_eq_mul, mul_ite, Finset.sum_ite_eq', mem_univ] using hdot
  have hcol_mem (i : S) : U.col i.val ∈ LinearMap.range P.mulVecLin := by
    refine ⟨(hP.isHermitian.eigenvalues i.val)⁻¹ • U.col i.val, ?_⟩
    rw [Matrix.mulVecLin_apply]
    have hPmul := congrArg (· *ᵥ ((hP.isHermitian.eigenvalues i.val)⁻¹ • U.col i.val)) hdecomp
    rw [hPmul, Matrix.sum_mulVec]
    have hterm (m : Fin d') :
        ((hP.isHermitian.eigenvalues m • vecMulVec (U.col m) (U.col m)) *ᵥ
          ((hP.isHermitian.eigenvalues i.val)⁻¹ • U.col i.val)) =
          if m = i.val then U.col i.val else 0 := by
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul]; ext a
      have hd : (fun j => U.col m a * U.col m j) ⬝ᵥ U.col i.val =
          U.col m a * (U.col m ⬝ᵥ U.col i.val) := by
        simp [dotProduct, Finset.mul_sum, mul_assoc]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, vecMulVec_apply, hd,
        col_dot_col_of_ortho hUtU]
      split_ifs with hmi
      · subst hmi; rw [Matrix.col_apply, mul_one, ← mul_assoc,
          mul_inv_cancel₀ (mem_filter.mp i.property).2, one_mul]
      · simp
    exact (Finset.sum_congr rfl fun m _ => by convert hterm m).trans (by simp)
  have hle := Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hcol_mem))
  rw [finrank_span_eq_card hcol_li, Fintype.card_coe, Matrix.finrank_range_mulVecLin] at hle
  exact hle.trans hrank

private theorem exists_sum_vecMulVec_of_posSemidef_rank_le {d' k : ℕ}
    {P : Matrix (Fin d') (Fin d') ℝ} (hP : P.PosSemidef) (hrank : P.rank ≤ k) :
    ∃ u : Fin k → (Fin d' → ℝ), P = ∑ j : Fin k, vecMulVec (u j) (u j) := by
  classical
  obtain ⟨hdecomp, hUtU, heig⟩ := posSemidef_spectral_decomp hP
  let U : Matrix (Fin d') (Fin d') ℝ :=
    (hP.isHermitian.eigenvectorUnitary : Matrix (Fin d') (Fin d') ℝ)
  let S : Finset (Fin d') := Finset.univ.filter fun i => hP.isHermitian.eigenvalues i ≠ 0
  have hcard : Fintype.card S ≤ k := by
    simpa [Fintype.card_coe] using exists_sum_vecMulVec_nonzero_eigs hP hrank hdecomp hUtU
  let f : S → Fin k := fun i => Fin.castLE hcard (Fintype.equivFin S i)
  have hinj : Function.Injective f :=
    (Fin.castLE_injective hcard).comp (Fintype.equivFin S).injective
  let u : Fin k → (Fin d' → ℝ) := fun j =>
    if hj : ∃ i : S, f i = j then
      Real.sqrt (hP.isHermitian.eigenvalues hj.choose.val) • U.col hj.choose.val
    else 0
  refine ⟨u, ?_⟩
  have hsum_s :
      (∑ i : S, (hP.isHermitian.eigenvalues i.val) • vecMulVec (U.col i.val) (U.col i.val)) =
      ∑ j : Fin k, vecMulVec (u j) (u j) := by
    refine Fintype.sum_of_injective f hinj
      (fun i => (hP.isHermitian.eigenvalues i.val) • vecMulVec (U.col i.val) (U.col i.val))
      (fun j => vecMulVec (u j) (u j)) (fun j hj => by
        have hnf : ¬ ∃ i : S, f i = j := by simpa [Set.mem_range] using hj
        simp only [u, dite_eq_right hnf]; ext a b; simp [vecMulVec]) fun i => ?_
    have hex : ∃ i' : S, f i' = f i := ⟨i, rfl⟩
    dsimp only [u]; rw [dite_eq_left hex, hinj hex.choose_spec]
    ext a b; simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
    calc hP.isHermitian.eigenvalues i.val * (U.col i.val a * U.col i.val b)
        = (√(hP.isHermitian.eigenvalues i.val) * √(hP.isHermitian.eigenvalues i.val)) *
            (U.col i.val a * U.col i.val b) := by rw [Real.mul_self_sqrt (heig i.val)]
      _ = _ := by ring
  rw [← hsum_s, Finset.sum_coe_sort S fun i =>
    (hP.isHermitian.eigenvalues i) • vecMulVec (U.col i) (U.col i)]
  conv_lhs => rw [hdecomp]
  exact (Finset.sum_subset (subset_univ S) fun i _ hi => by
    simp [show hP.isHermitian.eigenvalues i = 0 by simpa [S] using hi]).symm

/-- Any real PSD matrix of rank `≤ 4 * s` decomposes into `s * 4` rank-`≤ 1` outer products
indexed by `(b, t) : Fin s × Fin 4`. -/
theorem exists_block_factor_of_posSemidef_rank_le {d' r s : ℕ} (hrs : r ≤ 4 * s)
    {P : Matrix (Fin d') (Fin d') ℝ} (hP : P.PosSemidef) (hrank : P.rank ≤ r) :
    ∃ a : Fin s → Fin 4 → (Fin d' → ℝ),
      P = ∑ b : Fin s, ∑ t : Fin 4, vecMulVec (a b t) (a b t) := by
  have hrs' : r ≤ s * 4 := by omega
  obtain ⟨u, hu⟩ := exists_sum_vecMulVec_of_posSemidef_rank_le hP (hrank.trans hrs')
  refine ⟨fun b t => u (finProdFinEquiv (b, t)), ?_⟩
  rw [hu, ← Fintype.sum_equiv finProdFinEquiv
    (fun x => vecMulVec (u (finProdFinEquiv x)) (u (finProdFinEquiv x)))
    (fun x => vecMulVec (u x) (u x)) (fun _ => rfl), Fintype.sum_prod_type]

private theorem slack_dummy_sum_and_trace {d' : ℕ} {Δ : Matrix (Fin d') (Fin d') ℝ}
    (hΔ : Δ.PosSemidef) {δ : ℝ} (hδ : 0 < δ) :
    let U : Matrix (Fin d') (Fin d') ℝ :=
      (hΔ.isHermitian.eigenvectorUnitary : Matrix (Fin d') (Fin d') ℝ)
    let cnt : Fin d' → ℕ := fun k => Nat.ceil (hΔ.isHermitian.eigenvalues k / δ)
    let dumP : (Σ k : Fin d', Fin (cnt k)) → Matrix (Fin d') (Fin d') ℝ := fun ⟨k, _⟩ =>
      (hΔ.isHermitian.eigenvalues k / (2 * (cnt k : ℝ))) • vecMulVec (U.col k) (U.col k)
    (∑ d, (dumP d + dumP d)) = Δ ∧
      (∀ d, (dumP d + dumP d).trace ≤ δ) ∧
      (∀ d, (dumP d).PosSemidef ∧ (dumP d).rank ≤ 1) := by
  intro U cnt dumP
  obtain ⟨hΔ_dec, hUtU, hΔ_eig⟩ := posSemidef_spectral_decomp hΔ
  have hv_dot (k : Fin d') : U.col k ⬝ᵥ U.col k = 1 := by
    have := col_dot_col_of_ortho hUtU k k
    simpa only [↓reduceIte] using this
  refine ⟨?_, fun d => ?_, fun d => ?_⟩
  · rw [Fintype.sum_sigma, hΔ_dec]
    refine sum_congr rfl fun k _ => ?_
    simp only [dumP, Finset.sum_const, card_univ, Fintype.card_fin, ← add_smul, smul_smul,
      ← Nat.cast_smul_eq_nsmul ℝ (cnt k)]
    by_cases hk0 : hΔ.isHermitian.eigenvalues k = 0
    · simp [hk0]
    · have hcnt : (cnt k : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ceil_pos.mpr
          (div_pos (lt_of_le_of_ne (hΔ_eig k) (Ne.symm hk0)) hδ)).ne'
      congr 1; field_simp; ring
  · simp only [dumP, ← add_smul, Matrix.trace_smul, Matrix.trace_vecMulVec, hv_dot,
      smul_eq_mul, mul_one]
    by_cases hk0 : hΔ.isHermitian.eigenvalues d.1 = 0
    · simp [hk0, hδ.le]
    · have hkpos : 0 < hΔ.isHermitian.eigenvalues d.1 := lt_of_le_of_ne (hΔ_eig d.1) (Ne.symm hk0)
      have hcnt : (0 : ℝ) < cnt d.1 := by exact_mod_cast Nat.ceil_pos.mpr (div_pos hkpos hδ)
      have hceil := (div_le_iff₀ hδ).mp (Nat.le_ceil (hΔ.isHermitian.eigenvalues d.1 / δ))
      rw [show hΔ.isHermitian.eigenvalues d.1 / (2 * (cnt d.1 : ℝ)) +
          hΔ.isHermitian.eigenvalues d.1 / (2 * (cnt d.1 : ℝ)) =
          hΔ.isHermitian.eigenvalues d.1 / (cnt d.1 : ℝ) by ring, div_le_iff₀ hcnt]
      linarith
  · have hv_psd : (vecMulVec (U.col d.1) (U.col d.1)).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star (U.col d.1)
    exact ⟨hv_psd.smul (div_nonneg (hΔ_eig d.1) (by positivity)),
      (Matrix.rank_smul_le _ _).trans (Matrix.rank_vecMulVec_le _ _)⟩

/-- Pad `∑ e, (P e + Q e) ≤ 1` with rank-`1` equal dummy pairs `P_d = Q_d` so the padded sum
equals `1`, while preserving `rank ≤ r` (`1 ≤ r`) and trace `≤ δ`. -/
theorem exists_slack_padding_rank_one {d' m' r : ℕ}
    (P Q : Fin m' → Matrix (Fin d') (Fin d') ℝ)
    (hP : ∀ e, (P e).PosSemidef) (hQ : ∀ e, (Q e).PosSemidef)
    (hPr : ∀ e, (P e).rank ≤ r) (hQr : ∀ e, (Q e).rank ≤ r) (hr : 1 ≤ r)
    (hsum : ∑ e : Fin m', (P e + Q e) ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (htr : ∀ e, (P e + Q e).trace ≤ δ) :
    ∃ (M_tot : ℕ) (inj : Fin m' ↪ Fin M_tot) (P' Q' : Fin M_tot → Matrix (Fin d') (Fin d') ℝ),
      (∀ e, P' (inj e) = P e ∧ Q' (inj e) = Q e) ∧
      (∀ i, i ∉ Set.range inj → P' i = Q' i) ∧
      (∀ i, (P' i).PosSemidef ∧ (Q' i).PosSemidef ∧ (P' i).rank ≤ r ∧ (Q' i).rank ≤ r) ∧
      (∑ i : Fin M_tot, (P' i + Q' i) = 1) ∧
      (∀ i, (P' i + Q' i).trace ≤ δ) := by
  classical
  let Δ := (1 : Matrix (Fin d') (Fin d') ℝ) - ∑ e : Fin m', (P e + Q e)
  have hΔ : Δ.PosSemidef := Matrix.le_iff.mp hsum
  obtain ⟨hsum_dum, htr_dum, hdum_psd⟩ := slack_dummy_sum_and_trace hΔ hδ
  let U : Matrix (Fin d') (Fin d') ℝ :=
    (hΔ.isHermitian.eigenvectorUnitary : Matrix (Fin d') (Fin d') ℝ)
  let cnt : Fin d' → ℕ := fun k => Nat.ceil (hΔ.isHermitian.eigenvalues k / δ)
  let Dummy := Σ k : Fin d', Fin (cnt k)
  let equiv : Fin m' ⊕ Dummy ≃ Fin (Fintype.card (Fin m' ⊕ Dummy)) := Fintype.equivFin _
  let dumP : Dummy → Matrix (Fin d') (Fin d') ℝ := fun ⟨k, _⟩ =>
    (hΔ.isHermitian.eigenvalues k / (2 * (cnt k : ℝ))) • vecMulVec (U.col k) (U.col k)
  let baseP := Sum.elim P dumP
  let baseQ := Sum.elim Q dumP
  let inj : Fin m' ↪ Fin (Fintype.card (Fin m' ⊕ Dummy)) :=
    Function.Embedding.inl.trans equiv.toEmbedding
  refine ⟨_, inj, fun i => baseP (equiv.symm i), fun i => baseQ (equiv.symm i),
    fun e => by simp [inj, baseP, baseQ], fun i hi => ?_, fun i => ?_, ?_, fun i => ?_⟩
  · rcases hsum_eq : equiv.symm i with e | d
    · exact False.elim (hi ⟨e, by simp [inj, ← hsum_eq]⟩)
    · simp [baseP, baseQ, hsum_eq]
  · rcases h : equiv.symm i with e | d <;> simp only [h, baseP, baseQ, Sum.elim_inl, Sum.elim_inr]
    · exact ⟨hP e, hQ e, hPr e, hQr e⟩
    · exact ⟨(hdum_psd d).1, (hdum_psd d).1, (hdum_psd d).2.trans hr, (hdum_psd d).2.trans hr⟩
  · rw [Fintype.sum_equiv equiv.symm _ (fun x => baseP x + baseQ x) (fun _ => rfl),
      Fintype.sum_sum_type]
    change (∑ x, (P x + Q x)) + (∑ x, (dumP x + dumP x)) = 1
    rw [hsum_dum]; exact add_sub_cancel _ _
  · rcases h : equiv.symm i with e | d <;> simp only [h, baseP, baseQ, Sum.elim_inl, Sum.elim_inr]
    · exact htr e
    · exact htr_dum d

end LowRankSpectralAndPadding

section DirectSumQuaternionicLift

private def quatBasis : Fin 4 → Quaternion ℝ :=
  ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

private theorem quatBasis_normSq (f : Fin 4 → ℝ) :
    Quaternion.normSq (∑ t : Fin 4, f t • quatBasis t) = ∑ t : Fin 4, f t ^ 2 := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp [quatBasis, Quaternion.normSq_def]; ring

private theorem quatBasis_mul_star_self (t : Fin 4) : quatBasis t * star (quatBasis t) = 1 := by
  fin_cases t <;> ext <;> simp [quatBasis]

private theorem quatBasis_mul_star_re (t₁ t₂ : Fin 4) :
    (quatBasis t₁ * star (quatBasis t₂)).re = if t₁ = t₂ then 1 else 0 := by
  fin_cases t₁ <;> fin_cases t₂ <;> simp [quatBasis]

private def signBool (b : Bool) : ℝ := if b then -1 else 1

private theorem signBool_sq (b : Bool) : signBool b ^ 2 = 1 := by
  cases b <;> simp [signBool]

private theorem quat_re_sum {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert _ _ h ih => simp [h, ih]

private theorem quat_coe_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ) :
    (∑ i ∈ s, (p i : Quaternion ℝ)) = ((∑ i ∈ s, p i : ℝ) : Quaternion ℝ) := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert _ _ h ih => simp [h, ih]

private theorem sum_signBool_mul {s : ℕ} (p₁ p₂ : Fin s × Fin 4) :
    ∑ σ : Fin s × Fin 4 → Bool, signBool (σ p₁) * signBool (σ p₂) =
      if p₁ = p₂ then ((2 ^ (4 * s) : ℕ) : ℝ) else 0 := by
  classical
  by_cases hp : p₁ = p₂
  · subst hp
    simp_rw [ite_true, ← sq, signBool_sq, Finset.sum_const, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_comm 4 s]
  · rw [ite_eq_right hp]
    refine Finset.sum_involution (fun σ _ => Function.update σ p₁ (!σ p₁))
      (fun σ _ => by
        rw [Function.update_self, Function.update_of_ne (Ne.symm hp)]
        cases σ p₁ <;> cases σ p₂ <;> simp [signBool])
      (fun σ _ _ h0 => by
        have h1 := congrFun h0 p₁; rw [Function.update_self] at h1
        cases hσ : σ p₁ <;> simp [hσ] at h1)
      (fun _ _ => mem_univ _)
      (fun σ _ => by ext q; by_cases hq : q = p₁ <;> simp [hq, Function.update_of_ne])

/-- Cyclic block-shift quaternionic lift in `ℍ^{s d'}` for `(a_{b, t})` at `(π, σ)`. -/
noncomputable def directSumVec {s d' : ℕ}
    (a : Fin s → Fin 4 → (Fin d' → ℝ)) (πσ : Fin s × (Fin s × Fin 4 → Bool))
    (k : Fin (s * d')) : Quaternion ℝ :=
  let ci := finProdFinEquiv.symm k
  let b := ci.1 - πσ.1
  Real.sqrt (s : ℝ) • ∑ t : Fin 4, (signBool (πσ.2 (b, t)) * a b t ci.2) • quatBasis t

/-- Deterministic Frobenius norm squared of `directSumVec`. -/
theorem directSumVec_normSq {s d' : ℕ} (hs : 0 < s) (a : Fin s → Fin 4 → (Fin d' → ℝ))
    (πσ : Fin s × (Fin s × Fin 4 → Bool)) :
    ∑ k : Fin (s * d'), Quaternion.normSq (directSumVec a πσ k) =
      (s : ℝ) * ∑ b : Fin s, ∑ t : Fin 4, ∑ i : Fin d', (a b t i) ^ 2 := by
  let _ : NeZero s := ⟨hs.ne'⟩
  have hprod : ∑ k : Fin (s * d'), Quaternion.normSq (directSumVec a πσ k) =
      ∑ ci : Fin s × Fin d', (s : ℝ) * ∑ t : Fin 4, (a (ci.1 - πσ.1) t ci.2) ^ 2 :=
    (Fintype.sum_equiv finProdFinEquiv.symm
      (fun k => Quaternion.normSq (directSumVec a πσ k))
      (fun ci => (s : ℝ) * ∑ t : Fin 4, (a (ci.1 - πσ.1) t ci.2) ^ 2) fun k => by
        dsimp only [directSumVec]
        rw [Quaternion.normSq_smul, Real.sq_sqrt (Nat.cast_nonneg s), quatBasis_normSq]
        congr 1; refine sum_congr rfl fun t _ => ?_; rw [mul_pow, signBool_sq, one_mul])
  rw [hprod, Fintype.sum_prod_type]
  dsimp only
  simp_rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight πσ.1)
    (fun c => ∑ i : Fin d', ∑ t : Fin 4, a (c - πσ.1) t i ^ 2)
    (fun b => ∑ t : Fin 4, ∑ i : Fin d', a b t i ^ 2) (fun c => Finset.sum_comm)

private theorem quat_star_smul (r : ℝ) (q : Quaternion ℝ) : star (r • q) = r • star q := by
  ext <;> simp

private theorem sum_signBool_mul_quatOuter_elem {s d' : ℕ} (hs : 0 < s)
    (a : Fin s → Fin 4 → (Fin d' → ℝ)) (k₁ k₂ : Fin (s * d')) (π : Fin s) :
    ∑ σ : Fin s × Fin 4 → Bool,
      directSumVec a (π, σ) k₁ * star (directSumVec a (π, σ) k₂) =
      let ci₁ := finProdFinEquiv.symm k₁; let ci₂ := finProdFinEquiv.symm k₂
      if ci₁.1 = ci₂.1 then
        ((2 ^ (4 * s) * s : ℕ) : ℝ) •
          ((∑ t : Fin 4, a (ci₁.1 - π) t ci₁.2 * a (ci₁.1 - π) t ci₂.2 : ℝ) : Quaternion ℝ)
      else 0 := by
  let _ : NeZero s := ⟨hs.ne'⟩
  set ci₁ := finProdFinEquiv.symm k₁; set ci₂ := finProdFinEquiv.symm k₂
  have hmul (σ : Fin s × Fin 4 → Bool) :
      directSumVec a (π, σ) k₁ * star (directSumVec a (π, σ) k₂) =
        ∑ t₁ : Fin 4, ∑ t₂ : Fin 4,
          (signBool (σ (ci₁.1 - π, t₁)) * signBool (σ (ci₂.1 - π, t₂))) •
            ((s : ℝ) * a (ci₁.1 - π) t₁ ci₁.2 * a (ci₂.1 - π) t₂ ci₂.2) •
              (quatBasis t₁ * star (quatBasis t₂)) := by
    dsimp only [directSumVec]
    rw [quat_star_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      Real.mul_self_sqrt (Nat.cast_nonneg s), star_sum, Finset.sum_mul, Finset.smul_sum]
    refine sum_congr rfl fun t₁ _ => ?_
    rw [Finset.mul_sum, Finset.smul_sum]
    refine sum_congr rfl fun t₂ _ => ?_
    rw [quat_star_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul,
      smul_smul]
    congr 1; dsimp only [ci₁, ci₂]; ring
  have hsum_σ :
      (∑ σ : Fin s × Fin 4 → Bool, directSumVec a (π, σ) k₁ * star (directSumVec a (π, σ) k₂)) =
      ∑ t₁ : Fin 4, ∑ t₂ : Fin 4,
        (∑ σ : Fin s × Fin 4 → Bool,
          signBool (σ (ci₁.1 - π, t₁)) * signBool (σ (ci₂.1 - π, t₂))) •
          ((s : ℝ) * a (ci₁.1 - π) t₁ ci₁.2 * a (ci₂.1 - π) t₂ ci₂.2) •
            (quatBasis t₁ * star (quatBasis t₂)) := by
    simp_rw [hmul]; rw [Finset.sum_comm]
    exact sum_congr rfl fun t₁ _ => by
      rw [Finset.sum_comm]; exact sum_congr rfl fun _ _ => (Finset.sum_smul).symm
  rw [hsum_σ]; simp_rw [sum_signBool_mul]
  by_cases hc : ci₁.1 = ci₂.1
  · have hterm (t₁ t₂ : Fin 4) :
        (if (ci₁.1 - π, t₁) = (ci₂.1 - π, t₂) then ((2 ^ (4 * s) : ℕ) : ℝ) else 0) •
          ((s : ℝ) * a (ci₁.1 - π) t₁ ci₁.2 * a (ci₂.1 - π) t₂ ci₂.2) •
            (quatBasis t₁ * star (quatBasis t₂)) =
        if t₂ = t₁ then ((2 ^ (4 * s) * s : ℕ) : ℝ) •
          ((a (ci₁.1 - π) t₁ ci₁.2 * a (ci₁.1 - π) t₁ ci₂.2 : ℝ) : Quaternion ℝ) else 0 := by
      by_cases h12 : t₂ = t₁
      · subst h12; simp only [hc, ite_true, quatBasis_mul_star_self, smul_smul]
        ext <;> simp [Nat.cast_mul]; ring
      · have hne : (ci₁.1 - π, t₁) ≠ (ci₂.1 - π, t₂) := fun h => h12 (congrArg Prod.snd h).symm
        simp [hne, h12]
    simp_rw [hterm, Finset.sum_ite_eq', mem_univ, ite_true, ← Finset.smul_sum, quat_coe_sum]
    simp [hc]
  · have hne (t₁ t₂ : Fin 4) : (ci₁.1 - π, t₁) ≠ (ci₂.1 - π, t₂) := fun h =>
      hc (sub_left_inj.mp (congrArg Prod.fst h))
    simp [hc, hne]

/-- Exact block-diagonal real expectation of `quatOuter (directSumVec a πσ)`. -/
theorem directSumVec_expect_quatOuter {s d' : ℕ} (hs : 0 < s)
    (a : Fin s → Fin 4 → (Fin d' → ℝ)) :
    ((s * 2 ^ (4 * s) : ℕ) : ℝ)⁻¹ • ∑ πσ : Fin s × (Fin s × Fin 4 → Bool),
        quatOuter (directSumVec a πσ) (directSumVec a πσ) =
      Matrix.of fun k₁ k₂ =>
        let ci₁ := finProdFinEquiv.symm k₁; let ci₂ := finProdFinEquiv.symm k₂
        if ci₁.1 = ci₂.1 then
          ((∑ b : Fin s, ∑ t : Fin 4, a b t ci₁.2 * a b t ci₂.2 : ℝ) : Quaternion ℝ)
        else 0 := by
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have h20 : ((2 ^ (4 * s) : ℕ) : ℝ) ≠ 0 := by positivity
  let _ : NeZero s := ⟨hs.ne'⟩
  apply Matrix.ext; intro k₁ k₂
  simp only [Matrix.smul_apply, Matrix.sum_apply, quatOuter, Matrix.of_apply, Fintype.sum_prod_type,
    sum_signBool_mul_quatOuter_elem hs]
  set ci₁ := finProdFinEquiv.symm k₁; set ci₂ := finProdFinEquiv.symm k₂
  by_cases hc : ci₁.1 = ci₂.1
  · simp only [hc, ite_true, ← Finset.smul_sum, smul_smul]
    have hsum_pi :
        (∑ π : Fin s, ((∑ t : Fin 4, a (ci₂.1 - π) t ci₁.2 * a (ci₂.1 - π) t ci₂.2 : ℝ) :
          Quaternion ℝ)) =
        ∑ b : Fin s, ((∑ t : Fin 4, a b t ci₁.2 * a b t ci₂.2 : ℝ) : Quaternion ℝ) :=
      Fintype.sum_equiv (Equiv.subLeft ci₂.1)
        (fun π => ((∑ t : Fin 4, a (ci₂.1 - π) t ci₁.2 * a (ci₂.1 - π) t ci₂.2 : ℝ) :
          Quaternion ℝ))
        (fun b => ((∑ t : Fin 4, a b t ci₁.2 * a b t ci₂.2 : ℝ) : Quaternion ℝ)) (fun _ => rfl)
    rw [hsum_pi, quat_coe_sum]
    ext <;> simp
    field_simp
  · simp [hc]

/-- Embed `x : Fin d' → ℝ` into block `c` of the even complex coordinates of `ℂ^{2 s d'}`. -/
@[expose] noncomputable def evenBlockVec {s d' : ℕ} (c : Fin s) (x : Fin d' → ℝ) :
    Fin (2 * (s * d')) → ℂ :=
  fun a => ∑ i : Fin d', if a = evenIdx (finProdFinEquiv (c, i)) then (x i : ℂ) else 0

private theorem evenBlockVec_eq_sum_single {s d' : ℕ} (c : Fin s) (x : Fin d' → ℝ) :
    evenBlockVec c x =
      ∑ i : Fin d', (x i : ℂ) • Pi.single (evenIdx (finProdFinEquiv (c, i))) (1 : ℂ) := by
  ext a; simp only [evenBlockVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    mul_ite, mul_one, mul_zero]

private theorem evenBlockVec_quad {s d' : ℕ} (c : Fin s) (x : Fin d' → ℝ)
    (M : Matrix (Fin (2 * (s * d'))) (Fin (2 * (s * d'))) ℂ) :
    star (evenBlockVec c x) ⬝ᵥ (M *ᵥ evenBlockVec c x) =
      ∑ i₁ : Fin d', ∑ i₂ : Fin d', (x i₁ : ℂ) *
        M (evenIdx (finProdFinEquiv (c, i₁))) (evenIdx (finProdFinEquiv (c, i₂))) *
          (x i₂ : ℂ) := by
  rw [evenBlockVec_eq_sum_single]
  have hsingle (idx idx' : Fin (2 * (s * d'))) :
      star (Pi.single idx (1 : ℂ)) ⬝ᵥ M.col idx' = M idx idx' := by
    have hs : star (Pi.single idx (1 : ℂ)) = (Pi.single idx (1 : ℂ) : Fin (2 * (s * d')) → ℂ) := by
      ext k; simp only [Pi.star_apply, Pi.single_apply]; split_ifs <;> simp
    rw [hs, single_dotProduct, one_mul, Matrix.col_apply]
  rw [star_sum, Matrix.mulVec_sum, sum_dotProduct]
  refine sum_congr rfl fun i₁ _ => ?_
  rw [dotProduct_sum]
  refine sum_congr rfl fun i₂ _ => ?_
  rw [star_smul, smul_dotProduct, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_smul,
    dotProduct_smul, Matrix.mulVec_single_one, hsingle, smul_eq_mul, smul_eq_mul]; ring

/-- Squared norm of `evenBlockVec c x` equals `x ⬝ᵥ x`. -/
theorem evenBlockVec_normSq {s d' : ℕ} (c : Fin s) (x : Fin d' → ℝ) :
    (star (evenBlockVec c x) ⬝ᵥ evenBlockVec c x).re = x ⬝ᵥ x := by
  have h := evenBlockVec_quad c x 1
  rw [Matrix.one_mulVec] at h
  rw [h, Complex.re_sum]; simp_rw [Complex.re_sum]; rw [dotProduct]
  refine sum_congr rfl fun i₁ _ => ?_
  have hinj : Function.Injective fun i : Fin d' => evenIdx (finProdFinEquiv (c, i)) := by
    intro a b hab
    have hval : (evenIdx (finProdFinEquiv (c, a))).val =
        (evenIdx (finProdFinEquiv (c, b))).val := congrArg Fin.val hab
    simp only [evenIdx, Fin.val_mk] at hval
    have h1 : finProdFinEquiv (c, a) = finProdFinEquiv (c, b) := Fin.ext (by omega)
    exact congrArg Prod.snd (finProdFinEquiv.injective h1)
  have hterm (i₂ : Fin d') :
      ((x i₁ : ℂ) * (1 : Matrix (Fin (2 * (s * d'))) (Fin (2 * (s * d'))) ℂ)
        (evenIdx (finProdFinEquiv (c, i₁))) (evenIdx (finProdFinEquiv (c, i₂))) *
        (x i₂ : ℂ)).re = if i₁ = i₂ then x i₁ * x i₂ else 0 := by
    by_cases h12 : i₁ = i₂
    · subst h12; simp
    · simp [hinj.ne h12, h12]
  simp_rw [hterm, Finset.sum_ite_eq, mem_univ]
  simp

private theorem directSumVec_evenBlockQuad_c {s d' : ℕ}
    (a : Fin s → Fin 4 → (Fin d' → ℝ)) (πσ : Fin s × (Fin s × Fin 4 → Bool))
    (c : Fin s) (x : Fin d' → ℝ) :
    (star (evenBlockVec c x) ⬝ᵥ
      (chiMat (quatOuter (directSumVec a πσ) (directSumVec a πσ)) *ᵥ evenBlockVec c x)).re =
      (s : ℝ) * ∑ t : Fin 4, (∑ i : Fin d', x i * a (c - πσ.1) t i) ^ 2 := by
  rw [evenBlockVec_quad, Complex.re_sum]; simp_rw [Complex.re_sum]
  have hre (i₁ i₂ : Fin d') :
      ((x i₁ : ℂ) * chiMat (quatOuter (directSumVec a πσ) (directSumVec a πσ))
        (evenIdx (finProdFinEquiv (c, i₁)))
        (evenIdx (finProdFinEquiv (c, i₂))) * (x i₂ : ℂ)).re =
      x i₁ * x i₂ * ((directSumVec a πσ (finProdFinEquiv (c, i₁)) *
        star (directSumVec a πσ (finProdFinEquiv (c, i₂)))).re) := by
    have hev : chiMat (quatOuter (directSumVec a πσ) (directSumVec a πσ))
        (evenIdx (finProdFinEquiv (c, i₁)))
        (evenIdx (finProdFinEquiv (c, i₂))) =
        quatC1 (directSumVec a πσ (finProdFinEquiv (c, i₁)) *
          star (directSumVec a πσ (finProdFinEquiv (c, i₂)))) := by
      simp [chiMat, evenIdx, quatOuter]; rfl
    rw [hev]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, quatC1]; ring
  have hqre (i₁ i₂ : Fin d') :
      (directSumVec a πσ (finProdFinEquiv (c, i₁)) *
        star (directSumVec a πσ (finProdFinEquiv (c, i₂)))).re =
      (s : ℝ) * ∑ t : Fin 4, a (c - πσ.1) t i₁ * a (c - πσ.1) t i₂ := by
    dsimp only [directSumVec]; simp_rw [finProdFinEquiv.symm_apply_apply]
    rw [quat_star_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Quaternion.re_smul,
      Quaternion.re_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Real.mul_self_sqrt (Nat.cast_nonneg s)]
    refine congrArg ((s : ℝ) * ·) ?_
    simp only [Finset.sum_mul, Finset.mul_sum, star_sum, quat_star_smul, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm]
    rw [quat_re_sum]
    refine sum_congr rfl fun t₁ _ => ?_
    rw [Quaternion.re_smul, quat_re_sum, Finset.sum_eq_single t₁ (fun t₂ _ hne => by
      rw [Quaternion.re_smul, quatBasis_mul_star_re, ite_eq_right hne, smul_zero])
      (fun h => absurd (mem_univ _) h)]
    rw [Quaternion.re_smul, quatBasis_mul_star_re, ite_eq_left rfl, smul_eq_mul, smul_eq_mul,
      mul_one]
    calc (signBool (πσ.2 (c - πσ.1, t₁)) * a (c - πσ.1) t₁ i₂) *
          (signBool (πσ.2 (c - πσ.1, t₁)) * a (c - πσ.1) t₁ i₁)
        = (signBool (πσ.2 (c - πσ.1, t₁)) ^ 2) * (a (c - πσ.1) t₁ i₁ * a (c - πσ.1) t₁ i₂) := by
          ring
      _ = _ := by rw [signBool_sq, one_mul]
  simp_rw [hre, hqre]
  calc ∑ i₁ : Fin d', ∑ i₂ : Fin d', x i₁ * x i₂ *
          ((s : ℝ) * ∑ t : Fin 4, a (c - πσ.1) t i₁ * a (c - πσ.1) t i₂)
      = ∑ i₁ : Fin d', ∑ t : Fin 4, ∑ i₂ : Fin d',
          (s : ℝ) * ((x i₁ * a (c - πσ.1) t i₁) * (x i₂ * a (c - πσ.1) t i₂)) := by
        refine sum_congr rfl fun i₁ _ => (sum_congr rfl fun i₂ _ => ?_).trans Finset.sum_comm
        rw [Finset.mul_sum, Finset.mul_sum]; exact sum_congr rfl fun t _ => by ring
    _ = (s : ℝ) * ∑ t : Fin 4, (∑ i : Fin d', x i * a (c - πσ.1) t i) ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum]; refine sum_congr rfl fun t _ => ?_
        simp only [sq, Finset.sum_mul, Finset.mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Summing the `evenBlockVec c x` quadratic form across all `s` blocks deterministically
recovers `s * (x ⬝ᵥ P x)` regardless of `(π, σ)`. -/
theorem directSumVec_evenBlockQuad {s d' : ℕ} (hs : 0 < s)
    (a : Fin s → Fin 4 → (Fin d' → ℝ)) (πσ : Fin s × (Fin s × Fin 4 → Bool))
    (x : Fin d' → ℝ) :
    ∑ c : Fin s, (star (evenBlockVec c x) ⬝ᵥ
        (chiMat (quatOuter (directSumVec a πσ) (directSumVec a πσ)) *ᵥ
          evenBlockVec c x)).re =
      (s : ℝ) * ∑ b : Fin s, ∑ t : Fin 4,
        x ⬝ᵥ (vecMulVec (a b t) (a b t) *ᵥ x) := by
  let _ : NeZero s := ⟨hs.ne'⟩
  simp_rw [directSumVec_evenBlockQuad_c a πσ _ x, ← Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.subRight πσ.1)
    (fun c => ∑ t : Fin 4, (∑ i : Fin d', x i * a (c - πσ.1) t i) ^ 2)
    (fun b => ∑ t : Fin 4, x ⬝ᵥ (vecMulVec (a b t) (a b t) *ᵥ x)) (fun c => ?_)
  refine sum_congr rfl fun t _ => ?_
  simp only [dotProduct, Matrix.mulVec, vecMulVec_apply, sq, Finset.sum_mul, Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by dsimp [Equiv.subRight]; ring

end DirectSumQuaternionicLift

end Cslib.RealMatrixSigning
