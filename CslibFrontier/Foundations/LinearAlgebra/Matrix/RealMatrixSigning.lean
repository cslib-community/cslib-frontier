/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

import CslibFrontier.Foundations.LinearAlgebra.Matrix.QuaternionicSigning
import CslibFrontier.Foundations.LinearAlgebra.Matrix.RealMatrixLifting
import CslibFrontier.Foundations.LinearAlgebra.Matrix.RealMatrixWhitening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arbitrary-Rank Real Symmetric Matrix Signing via Direct-Sum Quaternionic Lifting

Lifts real symmetric positive semidefinite pairs `(P_e, Q_e)` of arbitrary rank `r ≥ 1` onto
quaternionic space `ℍ^{s d'}` (`s = ⌈r / 4⌉`) via randomized cyclic block shifts and Walsh signs,
applies two-stage quaternionic lower-root interlacing and rank-two symplectic signing
(`exists_quaternionic_signing_lambda_max_lt`), and establishes the iterative Wachter bound
`θ^(r)(δ) = 2√(δ₂(1 - δ₂))` with `δ₂ = sδ / (1 - 2√(sδ(1 - sδ)))`.

## Main definitions

* `Cslib.RealMatrixSigning.wachterDelta2`: second-stage whitened trace parameter
  `s * δ / (1 - 2√(sδ(1 - sδ)))`.
* `Cslib.RealMatrixSigning.wachterBound`: iterative signing bound `2√(δ₂(1 - δ₂))`.

## Main results

* `Cslib.RealMatrixSigning.exists_real_signing_lambda_max_lt`: arbitrary-rank real symmetric
  matrix signing bound (`λ_max ≤ wachterBound s δ`, strict when `wachterDelta2 s δ < 1 / 2`).
* `Cslib.RealMatrixSigning.exists_real_signing_of_two_sqrt_le_half`: explicit strict Loewner
  bound `(t / √(1 - t)) • 1 - ∑ σ_e (P_e - Q_e) ≻ 0` when `t = 2√(sδ) ≤ 1 / 2`.
-/

public section

namespace Cslib.RealMatrixSigning

open _root_.Matrix Finset Cslib.QuatMatrix
open scoped BigOperators Matrix MatrixOrder ComplexOrder

section WachterParameters

/-- Second-stage whitened trace parameter `δ₂ = sδ / (1 - 2√(sδ(1 - sδ)))`. -/
@[expose] noncomputable def wachterDelta2 (s : ℕ) (δ : ℝ) : ℝ :=
  (s : ℝ) * δ / (1 - 2 * Real.sqrt ((s : ℝ) * δ * (1 - (s : ℝ) * δ)))

/-- Two-stage iterative Wachter signing bound `2√(δ₂(1 - δ₂))`. -/
@[expose] noncomputable def wachterBound (s : ℕ) (δ : ℝ) : ℝ :=
  2 * Real.sqrt (wachterDelta2 s δ * (1 - wachterDelta2 s δ))

end WachterParameters

section Stage1Helpers

private theorem quat_coe_sum_univ {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ x : ι, (f x : Quaternion ℝ)) = ((∑ x : ι, f x : ℝ) : Quaternion ℝ) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp | insert _ _ h ih => simp [h, ih]

private theorem stage1_expect_one_quat {d' m s : ℕ} (hs : 0 < s)
    {P Q : Fin m → Matrix (Fin d') (Fin d') ℝ} (hsum : ∑ e : Fin m, (P e + Q e) = 1)
    (a bvec : Fin m → Fin s → Fin 4 → (Fin d' → ℝ))
    (ha : ∀ e, P e = ∑ b, ∑ t, vecMulVec (a e b t) (a e b t))
    (hb : ∀ e, Q e = ∑ b, ∑ t, vecMulVec (bvec e b t) (bvec e b t)) :
    (∑ e : Fin m, ((s * 2 ^ (4 * s) : ℕ) : ℝ)⁻¹ •
        ∑ πσ, quatOuter (directSumVec (a e) πσ) (directSumVec (a e) πσ) +
      ∑ e : Fin m, ((s * 2 ^ (4 * s) : ℕ) : ℝ)⁻¹ •
        ∑ πσ, quatOuter (directSumVec (bvec e) πσ) (directSumVec (bvec e) πσ)) = 1 := by
  simp_rw [directSumVec_expect_quatOuter hs]; apply Matrix.ext; intro k₁ k₂
  set ci₁ := finProdFinEquiv.symm k₁; set ci₂ := finProdFinEquiv.symm k₂
  have hPe (e : Fin m) : ∑ b : Fin s, ∑ t : Fin 4, a e b t ci₁.2 * a e b t ci₂.2 =
      P e ci₁.2 ci₂.2 := by
    simpa [Matrix.sum_apply, vecMulVec_apply] using (congrFun (congrFun (ha e) ci₁.2) ci₂.2).symm
  have hQe (e : Fin m) : ∑ b : Fin s, ∑ t : Fin 4, bvec e b t ci₁.2 * bvec e b t ci₂.2 =
      Q e ci₁.2 ci₂.2 := by
    simpa [Matrix.sum_apply, vecMulVec_apply] using (congrFun (congrFun (hb e) ci₁.2) ci₂.2).symm
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.of_apply]
  change (∑ e, if ci₁.1 = ci₂.1 then ((∑ b, ∑ t, a e b t ci₁.2 * a e b t ci₂.2 : ℝ) :
      Quaternion ℝ) else 0) +
      (∑ e, if ci₁.1 = ci₂.1 then ((∑ b, ∑ t, bvec e b t ci₁.2 * bvec e b t ci₂.2 : ℝ) :
      Quaternion ℝ) else 0) = _
  by_cases hc : ci₁.1 = ci₂.1
  · simp_rw [hc, ite_true, hPe, hQe, ← Finset.sum_add_distrib]
    have h12 := congrFun (congrFun hsum ci₁.2) ci₂.2
    simp only [Matrix.sum_apply, Matrix.add_apply] at h12
    have hsum1 : (∑ e : Fin m, (((P e ci₁.2 ci₂.2 : ℝ) : Quaternion ℝ) +
        (Q e ci₁.2 ci₂.2 : ℝ))) = ((1 : Matrix (Fin d') (Fin d') ℝ) ci₁.2 ci₂.2 :
        Quaternion ℝ) := by
      calc _ = ∑ e : Fin m, ((P e ci₁.2 ci₂.2 + Q e ci₁.2 ci₂.2 : ℝ) : Quaternion ℝ) :=
            sum_congr rfl fun _ _ => by simp
        _ = _ := by rw [quat_coe_sum_univ (fun e => P e ci₁.2 ci₂.2 + Q e ci₁.2 ci₂.2), h12]
    rw [hsum1, Matrix.one_apply, Matrix.one_apply]
    by_cases hi : ci₁.2 = ci₂.2
    · simp [hi, finProdFinEquiv.symm.injective (Prod.ext hc hi)]
    · simp [hi, show k₁ ≠ k₂ from fun h => hi (congrArg Prod.snd (congrArg finProdFinEquiv.symm h))]
  · simp [hc, show k₁ ≠ k₂ from fun h => hc (congrArg Prod.fst (congrArg finProdFinEquiv.symm h))]

private theorem stage1_expect_one {d' m s : ℕ} (hs : 0 < s)
    {P Q : Fin m → Matrix (Fin d') (Fin d') ℝ} (hsum : ∑ e : Fin m, (P e + Q e) = 1)
    (a bvec : Fin m → Fin s → Fin 4 → (Fin d' → ℝ))
    (ha : ∀ e, P e = ∑ b, ∑ t, vecMulVec (a e b t) (a e b t))
    (hb : ∀ e, Q e = ∑ b, ∑ t, vecMulVec (bvec e b t) (bvec e b t)) :
    let vec : Fin (m + m) → Fin s × (Fin s × Fin 4 → Bool) → Fin (s * d') → Quaternion ℝ :=
      fun i => Sum.elim (fun e πσ => directSumVec (a e) πσ)
        (fun e πσ => directSumVec (bvec e) πσ) (finSumFinEquiv.symm i)
    ∑ i : Fin (m + m), ∑ πσ : Fin s × (Fin s × Fin 4 → Bool),
      ((s * 2 ^ (4 * s) : ℕ) : ℝ)⁻¹ • chiMat (quatOuter (vec i πσ) (vec i πσ)) = 1 := by
  intro vec
  let N_avg : ℕ := s * 2 ^ (4 * s)
  have hsplit : (∑ i : Fin (m + m), ∑ πσ, ((N_avg : ℝ)⁻¹) •
      chiMat (quatOuter (vec i πσ) (vec i πσ))) =
      chiMat (∑ e : Fin m, (N_avg : ℝ)⁻¹ • ∑ πσ, quatOuter (directSumVec (a e) πσ)
          (directSumVec (a e) πσ) +
        ∑ e : Fin m, (N_avg : ℝ)⁻¹ • ∑ πσ, quatOuter (directSumVec (bvec e) πσ)
          (directSumVec (bvec e) πσ)) := by
    rw [Fintype.sum_equiv finSumFinEquiv.symm
        (fun i => ∑ πσ, ((N_avg : ℝ)⁻¹) • chiMat (quatOuter (vec i πσ) (vec i πσ)))
        (fun x => ∑ πσ, ((N_avg : ℝ)⁻¹) • chiMat (quatOuter
          (Sum.elim (fun e πσ => directSumVec (a e) πσ)
            (fun e πσ => directSumVec (bvec e) πσ) x πσ)
          (Sum.elim (fun e πσ => directSumVec (a e) πσ)
            (fun e πσ => directSumVec (bvec e) πσ) x πσ))) (fun _ => rfl),
      Fintype.sum_sum_type, chiMat_add, chiMat_sum, chiMat_sum]
    congr 1 <;> refine sum_congr rfl fun e _ => ?_ <;>
      rw [chiMat_smul, chiMat_sum, Finset.smul_sum] <;> rfl
  rw [hsplit, stage1_expect_one_quat hs hsum a bvec ha hb, chiMat_one]

private theorem stage1_trace_avg_le {d' s : ℕ} (hs : 0 < s) (M : Matrix (Fin d') (Fin d') ℝ)
    (f : Fin s → Fin 4 → (Fin d' → ℝ)) (hf : M = ∑ b, ∑ t, vecMulVec (f b t) (f b t))
    {δ : ℝ} (hM_le : M.trace ≤ δ) :
    ∑ πσ : Fin s × (Fin s × Fin 4 → Bool), ((s * 2 ^ (4 * s) : ℕ) : ℝ)⁻¹ *
      (∑ j : Fin (s * d'), Quaternion.normSq (directSumVec f πσ j)) ≤ (s : ℝ) * δ := by
  let N_avg : ℕ := s * 2 ^ (4 * s)
  have hNpos : (0 : ℝ) < N_avg := by positivity
  have htr_f : (∑ b : Fin s, ∑ t : Fin 4, ∑ k : Fin d', (f b t k) ^ 2) = M.trace := by
    rw [hf]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply, vecMulVec_apply, sq]
    symm; rw [Finset.sum_comm]; exact sum_congr rfl fun _ _ => Finset.sum_comm
  have hconst (πσ) : ∑ j : Fin (s * d'), Quaternion.normSq (directSumVec f πσ j) =
      (s : ℝ) * M.trace := (directSumVec_normSq hs f πσ).trans (by rw [htr_f])
  have hcard : Fintype.card (Fin s × (Fin s × Fin 4 → Bool)) = N_avg := by
    simp [N_avg, mul_comm 4 s]
  calc _ = ((N_avg : ℝ)⁻¹) * ((N_avg : ℝ) * ((s : ℝ) * M.trace)) := by
          simp_rw [hconst, ← Finset.mul_sum, Finset.sum_const, card_univ, hcard, nsmul_eq_mul]
          rw [mul_left_comm (s : ℝ)]
    _ = (s : ℝ) * M.trace := by rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
    _ ≤ (s : ℝ) * δ := mul_le_mul_of_nonneg_left hM_le (Nat.cast_nonneg s)

private theorem stage1_evenBlockQuad_pm {d' s : ℕ} (hs : 0 < s)
    (P Q : Matrix (Fin d') (Fin d') ℝ) (a bvec : Fin s → Fin 4 → (Fin d' → ℝ))
    (ha : P = ∑ b, ∑ t, vecMulVec (a b t) (a b t))
    (hb : Q = ∑ b, ∑ t, vecMulVec (bvec b t) (bvec b t))
    (πσ₁ πσ₂ : Fin s × (Fin s × Fin 4 → Bool)) (x : Fin d' → ℝ) :
    ∑ c : Fin s, (star (evenBlockVec c x) ⬝ᵥ (chiMat (quatOuter (directSumVec a πσ₁)
        (directSumVec a πσ₁) + quatOuter (directSumVec bvec πσ₂)
        (directSumVec bvec πσ₂)) *ᵥ evenBlockVec c x)).re =
      (s : ℝ) * (x ⬝ᵥ ((P + Q) *ᵥ x)) ∧
    ∑ c : Fin s, (star (evenBlockVec c x) ⬝ᵥ (chiMat (quatOuter (directSumVec a πσ₁)
        (directSumVec a πσ₁) - quatOuter (directSumVec bvec πσ₂)
        (directSumVec bvec πσ₂)) *ᵥ evenBlockVec c x)).re =
      (s : ℝ) * (x ⬝ᵥ ((P - Q) *ᵥ x)) := by
  have hq (M : Matrix (Fin d') (Fin d') ℝ) (f : Fin s → Fin 4 → (Fin d' → ℝ))
      (hf : M = ∑ b, ∑ t, vecMulVec (f b t) (f b t)) :
      ∑ b : Fin s, ∑ t : Fin 4, x ⬝ᵥ (vecMulVec (f b t) (f b t) *ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
    rw [hf, Matrix.sum_mulVec, dotProduct_sum]
    exact sum_congr rfl fun b _ => by rw [Matrix.sum_mulVec, dotProduct_sum]
  have hq1 := (directSumVec_evenBlockQuad hs a πσ₁ x).trans (by rw [hq P a ha])
  have hq2 := (directSumVec_evenBlockQuad hs bvec πσ₂ x).trans (by rw [hq Q bvec hb])
  exact ⟨by rw [chiMat_add]; simp_rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
            rw [Finset.sum_add_distrib, hq1, hq2, ← mul_add, ← dotProduct_add, ← Matrix.add_mulVec],
    by rw [chiMat_sub]; simp_rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
       rw [Finset.sum_sub_distrib, hq1, hq2, ← mul_sub, ← dotProduct_sub, ← Matrix.sub_mulVec]⟩

private theorem isQuatHerm_eigenvalues_eq_of_eq {D : ℕ}
    {A B : Matrix (Fin D) (Fin D) (Quaternion ℝ)} (h : A = B)
    (hA : IsQuatHerm A) (hB : IsQuatHerm B) (k : Fin (2 * D)) :
    (hA.isHermitian).eigenvalues k = (hB.isHermitian).eigenvalues k := by
  subst h; rfl

private theorem card_stage1_space (s : ℕ) :
    Fintype.card (Fin s × (Fin s × Fin 4 → Bool)) = s * 2 ^ (4 * s) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm 4 s]

private theorem stage1_interlacing {d' m r s : ℕ} (hs : 0 < s) (hd' : 0 < d') (hrs : r ≤ 4 * s)
    {P Q : Fin m → Matrix (Fin d') (Fin d') ℝ}
    (hP : ∀ e, (P e).PosSemidef) (hQ : ∀ e, (Q e).PosSemidef)
    (hPr : ∀ e, (P e).rank ≤ r) (hQr : ∀ e, (Q e).rank ≤ r)
    (hsum : ∑ e : Fin m, (P e + Q e) = 1) {δ : ℝ} (hδ0 : 0 < δ) (hsδ : (s : ℝ) * δ < 1 / 2)
    (htr : ∀ e, (P e + Q e).trace ≤ δ) :
    ∃ (wP wM : Fin m → Fin (s * d') → Quaternion ℝ),
      (∀ e, ∑ j : Fin (s * d'), Quaternion.normSq (wP e j) = (s : ℝ) * (P e).trace ∧
            ∑ j : Fin (s * d'), Quaternion.normSq (wM e j) = (s : ℝ) * (Q e).trace) ∧
      (∀ e (x : Fin d' → ℝ),
        ∑ c : Fin s, (star (evenBlockVec c x) ⬝ᵥ
            (chiMat (quatOuter (wP e) (wP e) + quatOuter (wM e) (wM e)) *ᵥ
              evenBlockVec c x)).re = (s : ℝ) * (x ⬝ᵥ ((P e + Q e) *ᵥ x)) ∧
        ∑ c : Fin s, (star (evenBlockVec c x) ⬝ᵥ
            (chiMat (quatOuter (wP e) (wP e) - quatOuter (wM e) (wM e)) *ᵥ
              evenBlockVec c x)).re = (s : ℝ) * (x ⬝ᵥ ((P e - Q e) *ᵥ x))) ∧
      (let H_q := ∑ e : Fin m, (quatOuter (wP e) (wP e) + quatOuter (wM e) (wM e))
       ∃ hH : IsQuatHerm H_q, ∀ k : Fin (2 * (s * d')),
         1 - 2 * Real.sqrt ((s : ℝ) * δ * (1 - (s : ℝ) * δ)) < (hH.isHermitian).eigenvalues k) := by
  classical
  have hD : 0 < s * d' := Nat.mul_pos hs hd'
  choose a ha using fun e => exists_block_factor_of_posSemidef_rank_le hrs (hP e) (hPr e)
  choose bvec hb using fun e => exists_block_factor_of_posSemidef_rank_le hrs (hQ e) (hQr e)
  let N_avg : ℕ := s * 2 ^ (4 * s)
  have hNpos : (0 : ℝ) < N_avg := by positivity
  let vec : Fin (m + m) → Fin s × (Fin s × Fin 4 → Bool) → Fin (s * d') → Quaternion ℝ :=
    fun i => Sum.elim (fun e πσ => directSumVec (a e) πσ)
      (fun e πσ => directSumVec (bvec e) πσ) (finSumFinEquiv.symm i)
  have htr_avg (i : Fin (m + m)) :
      ∑ πσ : Fin s × (Fin s × Fin 4 → Bool), ((N_avg : ℝ)⁻¹) *
        (∑ j : Fin (s * d'), Quaternion.normSq (vec i πσ j)) ≤ (s : ℝ) * δ := by
    rcases hsp : finSumFinEquiv.symm i with e | e <;>
      simp only [vec, hsp, Sum.elim_inl, Sum.elim_inr]
    · exact stage1_trace_avg_le hs (P e) (a e) (ha e) (by
        have hq := (hQ e).trace_nonneg; have hpq := htr e; rw [Matrix.trace_add] at hpq; linarith)
    · exact stage1_trace_avg_le hs (Q e) (bvec e) (hb e) (by
        have hp := (hP e).trace_nonneg; have hpq := htr e; rw [Matrix.trace_add] at hpq; linarith)
  obtain ⟨g, -, hmin⟩ := exists_quaternionic_interlacing_lambda_min_gt hD
    (fun _ _ => ((N_avg : ℝ)⁻¹)) (fun _ _ => inv_nonneg.mpr hNpos.le)
    (fun _ => by rw [Finset.sum_const, card_univ, card_stage1_space, nsmul_eq_mul,
      mul_inv_cancel₀ hNpos.ne'])
    vec (mul_pos (Nat.cast_pos.mpr hs) hδ0) hsδ (stage1_expect_one hs hsum a bvec ha hb) htr_avg
  let wP (e : Fin m) := vec (finSumFinEquiv (Sum.inl e)) (g (finSumFinEquiv (Sum.inl e)))
  let wM (e : Fin m) := vec (finSumFinEquiv (Sum.inr e)) (g (finSumFinEquiv (Sum.inr e)))
  have hwP_eq (e : Fin m) : wP e = directSumVec (a e) (g (finSumFinEquiv (Sum.inl e))) := by
    dsimp only [wP, vec]; rw [finSumFinEquiv.symm_apply_apply]; rfl
  have hwM_eq (e : Fin m) : wM e = directSumVec (bvec e) (g (finSumFinEquiv (Sum.inr e))) := by
    dsimp only [wM, vec]; rw [finSumFinEquiv.symm_apply_apply]; rfl
  have hnorm_fn (M : Matrix (Fin d') (Fin d') ℝ) (f : Fin s → Fin 4 → (Fin d' → ℝ))
      (hf : M = ∑ b, ∑ t, vecMulVec (f b t) (f b t)) (πσ) :
      ∑ j : Fin (s * d'), Quaternion.normSq (directSumVec f πσ j) = (s : ℝ) * M.trace := by
    rw [directSumVec_normSq hs, hf]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply, vecMulVec_apply, sq]
    conv_rhs => rw [Finset.sum_comm]
    exact congrArg ((s : ℝ) * ·) (sum_congr rfl fun _ _ => Finset.sum_comm)
  refine ⟨wP, wM, fun e => ⟨by rw [hwP_eq]; exact hnorm_fn _ _ (ha e) _,
      by rw [hwM_eq]; exact hnorm_fn _ _ (hb e) _⟩, fun e x => by
      rw [hwP_eq, hwM_eq]; exact stage1_evenBlockQuad_pm hs (P e) (Q e) (a e) (bvec e)
        (ha e) (hb e) _ _ x, ?_⟩
  have hHq : (∑ e : Fin m, (quatOuter (wP e) (wP e) + quatOuter (wM e) (wM e))) =
      ∑ i : Fin (m + m), quatOuter (vec i (g i)) (vec i (g i)) := by
    let fsum : Fin m ⊕ Fin m → Matrix (Fin (s * d')) (Fin (s * d')) (Quaternion ℝ) :=
      fun x => quatOuter (vec (finSumFinEquiv x) (g (finSumFinEquiv x)))
        (vec (finSumFinEquiv x) (g (finSumFinEquiv x)))
    rw [Finset.sum_add_distrib, ← Fintype.sum_sum_type fsum]
    exact Fintype.sum_equiv finSumFinEquiv fsum _ fun _ => rfl
  have hH_raw : IsQuatHerm (∑ i : Fin (m + m), quatOuter (vec i (g i)) (vec i (g i))) :=
    isQuatHerm_sum univ fun _ _ => isQuatHerm_quatOuter _
  exact ⟨hHq ▸ hH_raw, fun k =>
    (isQuatHerm_eigenvalues_eq_of_eq hHq (hHq ▸ hH_raw) hH_raw k).symm ▸ hmin hH_raw k⟩

end Stage1Helpers

section Stage2AndMain

private theorem quat_vec_conj {D : ℕ} {R : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    (hR : IsQuatHerm R) (u w : Fin D → Quaternion ℝ) :
    quatOuter (R *ᵥ u) (R *ᵥ w) = R * quatOuter u w * R := by
  have hRl (a b : Fin D) : star (R a b) = R b a := by
    simpa [quatConjTrans] using congrFun (congrFun hR b) a
  ext1 i j
  simp only [quatOuter, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, star_sum,
    star_mul, Finset.sum_mul, Finset.mul_sum]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by
    rw [hRl]; simp only [mul_assoc]

private theorem quat_polarize {D : ℕ} {R : Matrix (Fin D) (Fin D) (Quaternion ℝ)}
    (hR : IsQuatHerm R) (x y : Fin D → Quaternion ℝ) :
    let u := (Real.sqrt 2)⁻¹ • (R *ᵥ (x + y))
    let v := (Real.sqrt 2)⁻¹ • (R *ᵥ (x - y))
    (quatOuter u u + quatOuter v v = R * (quatOuter x x + quatOuter y y) * R) ∧
      (quatOuter u v + quatOuter v u = R * (quatOuter x x - quatOuter y y) * R) := by
  intro u v
  have hs (r : ℝ) (q : Quaternion ℝ) : star (r • q) = r • star q := by ext <;> simp
  have hinv2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h1 : ∀ a b : Fin D → Quaternion ℝ,
      quatOuter ((Real.sqrt 2)⁻¹ • (R *ᵥ a)) ((Real.sqrt 2)⁻¹ • (R *ᵥ b)) =
        (1 / 2 : ℝ) • (R * quatOuter a b * R) := fun a b => by
    rw [← quat_vec_conj hR a b]; ext1 i j
    simp only [quatOuter, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, hs,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hinv2]
  have hadd_q : quatOuter (x + y) (x + y) + quatOuter (x - y) (x - y) =
      (2 : ℝ) • (quatOuter x x + quatOuter y y) := by
    ext1 i j
    simp only [quatOuter, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
      Pi.sub_apply, star_add, star_sub, add_mul, mul_add, sub_mul, mul_sub, two_smul]
    abel
  have hsub_q : quatOuter (x + y) (x - y) + quatOuter (x - y) (x + y) =
      (2 : ℝ) • (quatOuter x x - quatOuter y y) := by
    ext1 i j
    simp only [quatOuter, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Pi.add_apply, Pi.sub_apply, star_add, star_sub, add_mul, mul_add, sub_mul, mul_sub, two_smul]
    abel
  constructor <;> [rw [h1 (x + y) (x + y), h1 (x - y) (x - y), ← smul_add, ← Matrix.add_mul,
    ← Matrix.mul_add, hadd_q];
    rw [h1 (x + y) (x - y), h1 (x - y) (x + y), ← smul_add, ← Matrix.add_mul,
      ← Matrix.mul_add, hsub_q]] <;>
    · rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]; norm_num

private theorem quad_conj_cancel {D : ℕ} {χR : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ}
    (hR_herm : χR.IsHermitian) (hR_inv : χR.det ≠ 0) (X : Matrix (Fin (2 * D)) (Fin (2 * D)) ℂ)
    (v : Fin (2 * D) → ℂ) :
    let z := χR⁻¹ *ᵥ v
    star z ⬝ᵥ ((χR * X * χR) *ᵥ z) = star v ⬝ᵥ (X *ᵥ v) := by
  intro z
  have hzv : χR *ᵥ z = v := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv χR (isUnit_iff_ne_zero.mpr hR_inv), one_mulVec]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hzv, dotProduct_mulVec]
  have hstar : star z ᵥ* χR = star v := by
    calc star z ᵥ* χR = star z ᵥ* χRᴴ := by rw [hR_herm.eq]
      _ = star (χR *ᵥ z) := (Matrix.star_mulVec χR z).symm
      _ = star v := by rw [hzv]
  rw [hstar]

private theorem quadForm_pullback_evenBlock {d' s : ℕ} (hs : 0 < s)
    {M_real : Matrix (Fin d') (Fin d') ℝ} (hMh : M_real.IsHermitian)
    {H_q A_q : Matrix (Fin (s * d')) (Fin (s * d')) (Quaternion ℝ)}
    {R : Matrix (Fin (s * d')) (Fin (s * d')) (Quaternion ℝ)}
    (hR : IsQuatHerm R) (hR_pd : (chiMat R).PosDef) (hR_sq : chiMat R * chiMat H_q * chiMat R = 1)
    (hquadH : ∀ x : Fin d' → ℝ,
      ∑ c : Fin s, (star (evenBlockVec c x) ⬝ᵥ (chiMat H_q *ᵥ evenBlockVec c x)).re =
        (s : ℝ) * (x ⬝ᵥ x))
    (hquadA : ∀ x : Fin d' → ℝ,
      ∑ c : Fin s, (star (evenBlockVec c x) ⬝ᵥ (chiMat A_q *ᵥ evenBlockVec c x)).re =
        (s : ℝ) * (x ⬝ᵥ (M_real *ᵥ x)))
    {μ : ℝ} (hPSD : ((μ : ℂ) • 1 - chiMat (R * A_q * R)).PosSemidef) :
    (μ • 1 - M_real).PosSemidef ∧
      (((μ : ℂ) • 1 - chiMat (R * A_q * R)).PosDef → (μ • 1 - M_real).PosDef) := by
  have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hherm : (μ • (1 : Matrix (Fin d') (Fin d') ℝ) - M_real).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, star_trivial, hMh.eq]
  have hR_inv : (chiMat R).det ≠ 0 := hR_pd.det_pos.ne'
  let z_c (c : Fin s) (x : Fin d' → ℝ) : Fin (2 * (s * d')) → ℂ :=
    (chiMat R)⁻¹ *ᵥ evenBlockVec c x
  have hterm (x : Fin d' → ℝ) (c : Fin s) :
      (star (z_c c x) ⬝ᵥ (((μ : ℂ) • 1 - chiMat (R * A_q * R)) *ᵥ z_c c x)).re =
        μ * (star (evenBlockVec c x) ⬝ᵥ (chiMat H_q *ᵥ evenBlockVec c x)).re -
          (star (evenBlockVec c x) ⬝ᵥ (chiMat A_q *ᵥ evenBlockVec c x)).re := by
    have h1 : star (z_c c x) ⬝ᵥ z_c c x =
        star (evenBlockVec c x) ⬝ᵥ (chiMat H_q *ᵥ evenBlockVec c x) := by
      simpa only [hR_sq, Matrix.one_mulVec] using
        quad_conj_cancel hR.isHermitian hR_inv (chiMat H_q) (evenBlockVec c x)
    have h2 : star (z_c c x) ⬝ᵥ (chiMat (R * A_q * R) *ᵥ z_c c x) =
        star (evenBlockVec c x) ⬝ᵥ (chiMat A_q *ᵥ evenBlockVec c x) := by
      simpa only [← chiMat_mul] using
        quad_conj_cancel hR.isHermitian hR_inv (chiMat A_q) (evenBlockVec c x)
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, h1, h2]
  have hsum_eq (x : Fin d' → ℝ) :
      ∑ c : Fin s, (star (z_c c x) ⬝ᵥ (((μ : ℂ) • 1 - chiMat (R * A_q * R)) *ᵥ z_c c x)).re =
        (s : ℝ) * (x ⬝ᵥ ((μ • 1 - M_real) *ᵥ x)) := by
    simp_rw [hterm x, Finset.sum_sub_distrib, ← Finset.mul_sum, hquadH x, hquadA x]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]; ring
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x => ?_, fun hPD => ?_⟩
  · have hsum_nn : 0 ≤ ∑ c : Fin s,
        (star (z_c c x) ⬝ᵥ (((μ : ℂ) • 1 - chiMat (R * A_q * R)) *ᵥ z_c c x)).re :=
      Finset.sum_nonneg fun c _ => hPSD.re_dotProduct_nonneg (z_c c x)
    rw [hsum_eq] at hsum_nn
    simpa [star_trivial] using nonneg_of_mul_nonneg_right hsum_nn hspos
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx => ?_
    let c₀ : Fin s := ⟨0, hs⟩
    have hv0 : evenBlockVec c₀ x ≠ 0 := fun h0 => by
      have hn := evenBlockVec_normSq c₀ x
      rw [h0, dotProduct_zero, Complex.zero_re] at hn
      have hpos : 0 < x ⬝ᵥ x := by
        simpa using (Matrix.PosDef.one (n := Fin d')).dotProduct_mulVec_pos hx
      linarith
    have hz0 : z_c c₀ x ≠ 0 := fun h0 => hv0 (by
      have hzv : (chiMat R) *ᵥ z_c c₀ x = evenBlockVec c₀ x := by
        dsimp only [z_c]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hR_inv),
          one_mulVec]
      rw [h0, Matrix.mulVec_zero] at hzv; exact hzv.symm)
    have hsum_pos : 0 < ∑ c : Fin s,
        (star (z_c c x) ⬝ᵥ (((μ : ℂ) • 1 - chiMat (R * A_q * R)) *ᵥ z_c c x)).re := by
      rw [← Finset.add_sum_erase Finset.univ _ (mem_univ c₀)]
      exact add_pos_of_pos_of_nonneg (hPD.re_dotProduct_pos hz0)
        (Finset.sum_nonneg fun c _ => hPSD.re_dotProduct_nonneg _)
    rw [hsum_eq] at hsum_pos
    simpa [star_trivial] using pos_of_mul_pos_right hsum_pos hspos.le

private theorem stage2_uv_spec {d' m s : ℕ}
    {P Q : Fin m → Matrix (Fin d') (Fin d') ℝ} {δ c : ℝ} (hc_pos : 0 < c)
    (hc_eq : c = 1 - 2 * Real.sqrt ((s : ℝ) * δ * (1 - (s : ℝ) * δ)))
    (htr : ∀ e, (P e + Q e).trace ≤ δ)
    (wP wM : Fin m → Fin (s * d') → Quaternion ℝ)
    (hwnorm : ∀ e, ∑ j : Fin (s * d'), Quaternion.normSq (wP e j) = (s : ℝ) * (P e).trace ∧
          ∑ j : Fin (s * d'), Quaternion.normSq (wM e j) = (s : ℝ) * (Q e).trace)
    {R : Matrix (Fin (s * d')) (Fin (s * d')) (Quaternion ℝ)}
    (hR : IsQuatHerm R)
    (hR_sq : chiMat R * chiMat (∑ e : Fin m, (quatOuter (wP e) (wP e) + quatOuter (wM e) (wM e))) *
      chiMat R = 1)
    (hR_tr : ∀ A : Matrix (Fin (2 * (s * d'))) (Fin (2 * (s * d'))) ℂ, A.PosSemidef →
      (chiMat R * A * chiMat R).trace.re ≤ c⁻¹ * A.trace.re) :
    let u : Fin m → Fin (s * d') → Quaternion ℝ := fun e => (Real.sqrt 2)⁻¹ • (R *ᵥ (wP e + wM e))
    let v : Fin m → Fin (s * d') → Quaternion ℝ := fun e => (Real.sqrt 2)⁻¹ • (R *ᵥ (wP e - wM e))
    (∑ e : Fin m, chiMat (quatOuter (u e) (u e) + quatOuter (v e) (v e)) = 1) ∧
      (∀ e : Fin m, ∑ j : Fin (s * d'),
        (Quaternion.normSq (u e j) + Quaternion.normSq (v e j)) ≤ wachterDelta2 s δ) := by
  intro u v
  refine ⟨?_, fun e => ?_⟩
  · dsimp only [u, v]
    simp_rw [fun e => (quat_polarize hR (wP e) (wM e)).1, ← chiMat_sum, ← Matrix.sum_mul,
      ← Matrix.mul_sum]
    rw [chiMat_mul, chiMat_mul, hR_sq]
  · let Ae := chiMat (quatOuter (wP e) (wP e) + quatOuter (wM e) (wM e))
    have hAe_psd : Ae.PosSemidef := by
      dsimp only [Ae]; rw [chiMat_add]
      exact (chiMat_quatOuter_posSemidef _).add (chiMat_quatOuter_posSemidef _)
    have htr1 := hR_tr Ae hAe_psd
    have htrL : (chiMat R * Ae * chiMat R).trace.re =
        2 * ∑ j : Fin (s * d'), (Quaternion.normSq (u e j) + Quaternion.normSq (v e j)) := by
      dsimp only [Ae, u, v]
      rw [← chiMat_mul, ← chiMat_mul, ← (quat_polarize hR (wP e) (wM e)).1, chiMat_add,
        Matrix.trace_add, chiMat_quatOuter_trace, chiMat_quatOuter_trace, Complex.add_re]
      simp only [Complex.ofReal_re, Finset.sum_add_distrib, mul_add]
    have htrR : Ae.trace.re = 2 * ((s : ℝ) * (P e + Q e).trace) := by
      dsimp only [Ae]
      rw [chiMat_add, Matrix.trace_add, chiMat_quatOuter_trace, chiMat_quatOuter_trace,
        Complex.add_re]
      simp only [Complex.ofReal_re, (hwnorm e).1, (hwnorm e).2, Matrix.trace_add]; ring
    rw [htrL, htrR] at htr1
    have hle_tr : c⁻¹ * ((s : ℝ) * (P e + Q e).trace) ≤ wachterDelta2 s δ := by
      rw [wachterDelta2, div_eq_inv_mul, ← hc_eq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (htr e) (Nat.cast_nonneg s))
        (inv_nonneg.mpr hc_pos.le)
    linarith

private theorem stage2_quadA {d' m s : ℕ}
    {P Q : Fin m → Matrix (Fin d') (Fin d') ℝ}
    (wP wM : Fin m → Fin (s * d') → Quaternion ℝ) (σ : Fin m → ℝ)
    (hquadDiff : ∀ e (x : Fin d' → ℝ),
      ∑ c : Fin s, (star (evenBlockVec c x) ⬝ᵥ
          (chiMat (quatOuter (wP e) (wP e) - quatOuter (wM e) (wM e)) *ᵥ
            evenBlockVec c x)).re = (s : ℝ) * (x ⬝ᵥ ((P e - Q e) *ᵥ x)))
    (x : Fin d' → ℝ) :
    ∑ c : Fin s, (star (evenBlockVec c x) ⬝ᵥ (chiMat (∑ e : Fin m, σ e •
        (quatOuter (wP e) (wP e) - quatOuter (wM e) (wM e))) *ᵥ evenBlockVec c x)).re =
      (s : ℝ) * (x ⬝ᵥ ((∑ e : Fin m, σ e • (P e - Q e)) *ᵥ x)) := by
  simp only [chiMat_sum, chiMat_smul, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
    dotProduct_smul, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rw [Finset.sum_comm]
  have hte (e : Fin m) : ∑ c : Fin s, σ e * (star (evenBlockVec c x) ⬝ᵥ
      (chiMat (quatOuter (wP e) (wP e) - quatOuter (wM e) (wM e)) *ᵥ evenBlockVec c x)).re =
      (s : ℝ) * (σ e * (x ⬝ᵥ ((P e - Q e) *ᵥ x))) := by
    rw [← Finset.mul_sum, hquadDiff e x]; ring
  simp_rw [hte, ← Finset.mul_sum]

private theorem stage2_signing {d' m s : ℕ} (hs : 0 < s) (hd' : 0 < d')
    {P Q : Fin m → Matrix (Fin d') (Fin d') ℝ}
    (hPh : ∀ e, (P e).IsHermitian) (hQh : ∀ e, (Q e).IsHermitian)
    {δ : ℝ} (hδ0 : 0 < δ) (hsδ : (s : ℝ) * δ < 1 / 2) (hδ1 : wachterDelta2 s δ ≤ 1 / 2)
    (htr : ∀ e, (P e + Q e).trace ≤ δ)
    (wP wM : Fin m → Fin (s * d') → Quaternion ℝ)
    (hwnorm : ∀ e, ∑ j : Fin (s * d'), Quaternion.normSq (wP e j) = (s : ℝ) * (P e).trace ∧
          ∑ j : Fin (s * d'), Quaternion.normSq (wM e j) = (s : ℝ) * (Q e).trace)
    (hquadH : ∀ x : Fin d' → ℝ,
      ∑ c : Fin s, (star (evenBlockVec c x) ⬝ᵥ
          (chiMat (∑ e : Fin m, (quatOuter (wP e) (wP e) + quatOuter (wM e) (wM e))) *ᵥ
            evenBlockVec c x)).re = (s : ℝ) * (x ⬝ᵥ x))
    (hquadDiff : ∀ e (x : Fin d' → ℝ),
      ∑ c : Fin s, (star (evenBlockVec c x) ⬝ᵥ
          (chiMat (quatOuter (wP e) (wP e) - quatOuter (wM e) (wM e)) *ᵥ
            evenBlockVec c x)).re = (s : ℝ) * (x ⬝ᵥ ((P e - Q e) *ᵥ x)))
    {H_q : Matrix (Fin (s * d')) (Fin (s * d')) (Quaternion ℝ)}
    (hHq_eq : H_q = ∑ e : Fin m, (quatOuter (wP e) (wP e) + quatOuter (wM e) (wM e)))
    (hH_herm : IsQuatHerm H_q)
    (heig : ∀ k : Fin (2 * (s * d')),
      1 - 2 * Real.sqrt ((s : ℝ) * δ * (1 - (s : ℝ) * δ)) < (hH_herm.isHermitian).eigenvalues k) :
    ∃ σ : Fin m → ℝ, (∀ e, σ e = 1 ∨ σ e = -1) ∧
      let A := ∑ e : Fin m, σ e • (P e - Q e)
      (wachterBound s δ • 1 - A).PosSemidef ∧
        (wachterDelta2 s δ < 1 / 2 → (wachterBound s δ • 1 - A).PosDef) := by
  have hD : 0 < s * d' := Nat.mul_pos hs hd'
  subst hHq_eq
  have hsδ_pos : 0 < (s : ℝ) * δ := mul_pos (Nat.cast_pos.mpr hs) hδ0
  have hc_pos : 0 < 1 - 2 * Real.sqrt ((s : ℝ) * δ * (1 - (s : ℝ) * δ)) := by
    have h4 : 4 * ((s : ℝ) * δ * (1 - (s : ℝ) * δ)) < 1 := by nlinarith
    have hnn : 0 ≤ (s : ℝ) * δ * (1 - (s : ℝ) * δ) := by nlinarith
    nlinarith [Real.sq_sqrt hnn]
  obtain ⟨R, hR, hR_pd, hR_sq, hR_tr⟩ := exists_quat_inv_sqrt hH_herm hc_pos heig
  obtain ⟨hsum_uv, hnorm_uv⟩ := stage2_uv_spec hc_pos rfl htr wP wM hwnorm hR hR_sq hR_tr
  let u : Fin m → Fin (s * d') → Quaternion ℝ := fun e => (Real.sqrt 2)⁻¹ • (R *ᵥ (wP e + wM e))
  let v : Fin m → Fin (s * d') → Quaternion ℝ := fun e => (Real.sqrt 2)⁻¹ • (R *ᵥ (wP e - wM e))
  obtain ⟨σ, hσ, hsig⟩ := exists_quaternionic_signing_lambda_max_lt hD u v
    (div_pos hsδ_pos hc_pos) hδ1 hsum_uv hnorm_uv
  let A_q := ∑ e : Fin m, σ e • (quatOuter (wP e) (wP e) - quatOuter (wM e) (wM e))
  let B_q := ∑ e : Fin m, σ e • (quatOuter (u e) (v e) + quatOuter (v e) (u e))
  have hB_herm : IsQuatHerm B_q := isQuatHerm_sum univ fun e _ => isQuatHerm_smul (σ e) (by
    ext1 i j; simp only [quatConjTrans, Matrix.map_apply, Matrix.transpose_apply,
      Matrix.add_apply, quatOuter, Matrix.of_apply, star_add, star_mul, star_star]
    rw [add_comm])
  have hBq_eq : B_q = R * A_q * R := by
    dsimp only [B_q, A_q]; rw [Matrix.mul_sum, Matrix.sum_mul]
    exact sum_congr rfl fun e _ => by
      dsimp only [u, v]; rw [(quat_polarize hR (wP e) (wM e)).2, Matrix.mul_smul, Matrix.smul_mul]
  have hM_herm : (∑ e : Fin m, σ e • (P e - Q e)).IsHermitian :=
    Finset.sum_induction _ Matrix.IsHermitian (fun _ _ ha hb => ha.add hb) (by simp) fun e _ => by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, ((hPh e).sub (hQh e)).eq]
  obtain ⟨hres_psd, hres_pd⟩ := quadForm_pullback_evenBlock hs hM_herm hR hR_pd hR_sq hquadH
    (stage2_quadA wP wM σ hquadDiff)
    (hBq_eq ▸ sub_posSemidef_of_eigenvalues_le_complex hB_herm.isHermitian
      (fun k => (hsig hB_herm k).1))
  exact ⟨σ, hσ, hres_psd, fun hlt => hres_pd (hBq_eq ▸ sub_posDef_of_eigenvalues_lt_complex
    hB_herm.isHermitian fun k => (hsig hB_herm k).2 hlt)⟩

private theorem exists_real_signing_padded {d' m r s : ℕ} (hs : 0 < s) (hd' : 0 < d')
    (hrs : r ≤ 4 * s) {P Q : Fin m → Matrix (Fin d') (Fin d') ℝ}
    (hP : ∀ e, (P e).PosSemidef) (hQ : ∀ e, (Q e).PosSemidef)
    (hPr : ∀ e, (P e).rank ≤ r) (hQr : ∀ e, (Q e).rank ≤ r)
    (hsum : ∑ e : Fin m, (P e + Q e) = 1) {δ : ℝ} (hδ0 : 0 < δ) (hsδ : (s : ℝ) * δ < 1 / 2)
    (hδ1 : wachterDelta2 s δ ≤ 1 / 2) (htr : ∀ e, (P e + Q e).trace ≤ δ) :
    ∃ σ : Fin m → ℝ, (∀ e, σ e = 1 ∨ σ e = -1) ∧
      let A := ∑ e : Fin m, σ e • (P e - Q e)
      (wachterBound s δ • 1 - A).PosSemidef ∧
        (wachterDelta2 s δ < 1 / 2 → (wachterBound s δ • 1 - A).PosDef) := by
  obtain ⟨wP, wM, hwnorm, hquad, hH, heig⟩ :=
    stage1_interlacing hs hd' hrs hP hQ hPr hQr hsum hδ0 hsδ htr
  refine stage2_signing hs hd' (fun e => (hP e).isHermitian) (fun e => (hQ e).isHermitian)
    hδ0 hsδ hδ1 htr wP wM hwnorm (fun x => by
      simp only [chiMat_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      rw [Finset.sum_comm]; simp_rw [fun e => (hquad e x).1, ← Finset.mul_sum]
      rw [← dotProduct_sum, ← Matrix.sum_mulVec, hsum, Matrix.one_mulVec])
    (fun e x => (hquad e x).2) rfl hH heig

/-- **Arbitrary-rank real symmetric matrix signing bound**: given PSD pairs `(P_e, Q_e)` of rank
`≤ r` with `∑ (P_e + Q_e) ≤ 1` and `Tr(P_e + Q_e) ≤ δ`, lifting to `s ≥ ⌈r/4⌉` quaternionic
blocks yields `σ ∈ {±1}^m` with `λ_max(∑ σ_e (P_e - Q_e)) ≤ wachterBound s δ` (and strict
inequality whenever `wachterDelta2 s δ < 1 / 2`). -/
theorem exists_real_signing_lambda_max_lt {d' m r s : ℕ} (hr : 1 ≤ r)
    (hrs : r ≤ 4 * s) (P Q : Fin m → Matrix (Fin d') (Fin d') ℝ)
    (hP : ∀ e, (P e).PosSemidef) (hQ : ∀ e, (Q e).PosSemidef)
    (hPr : ∀ e, (P e).rank ≤ r) (hQr : ∀ e, (Q e).rank ≤ r)
    (hsum : ∑ e : Fin m, (P e + Q e) ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hsδ : (s : ℝ) * δ < 1 / 2)
    (hδ1 : wachterDelta2 s δ ≤ 1 / 2) (htr : ∀ e, (P e + Q e).trace ≤ δ) :
    ∃ σ : Fin m → ℝ, (∀ e, σ e = 1 ∨ σ e = -1) ∧
      let A := ∑ e : Fin m, σ e • (P e - Q e)
      ∀ (hA : A.IsHermitian) (k : Fin d'),
        hA.eigenvalues k ≤ wachterBound s δ ∧
          (wachterDelta2 s δ < 1 / 2 → hA.eigenvalues k < wachterBound s δ) := by
  have hs : 0 < s := by omega
  by_cases hd' : 0 < d'
  · obtain ⟨M_tot, inj, P', Q', hinj_eq, hdum_eq, hPQ', hsum', htr'⟩ :=
      exists_slack_padding_rank_one P Q hP hQ hPr hQr hr hsum hδ0 htr
    obtain ⟨σ', hσ', hPSD, hPD⟩ := exists_real_signing_padded hs hd' hrs
      (fun i => (hPQ' i).1) (fun i => (hPQ' i).2.1) (fun i => (hPQ' i).2.2.1)
      (fun i => (hPQ' i).2.2.2) hsum' hδ0 hsδ hδ1 htr'
    let σ : Fin m → ℝ := fun e => σ' (inj e)
    have hAeq : (∑ e : Fin m, σ e • (P e - Q e)) = ∑ i : Fin M_tot, σ' i • (P' i - Q' i) := by
      refine Fintype.sum_of_injective inj inj.injective
        (fun e => σ e • (P e - Q e)) (fun i => σ' i • (P' i - Q' i))
        (fun i hi => by rw [hdum_eq i hi, sub_self, smul_zero])
        (fun e => by dsimp only [σ]; rw [(hinj_eq e).1, (hinj_eq e).2])
    rw [← hAeq] at hPSD hPD
    refine ⟨σ, fun e => hσ' (inj e), fun hA k => ?_⟩
    have hkn : (⇑(hA.eigenvectorBasis k)) ⬝ᵥ (⇑(hA.eigenvectorBasis k)) = 1 := by
      have hst : star (⇑(hA.eigenvectorBasis k)) ⬝ᵥ (⇑(hA.eigenvectorBasis k)) = 1 := by
        rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
          inner_self_eq_norm_sq_to_K, hA.eigenvectorBasis.orthonormal.1 k]; simp
      simpa [star_trivial] using hst
    have hkv : (⇑(hA.eigenvectorBasis k)) ⬝ᵥ
        ((∑ e : Fin m, σ e • (P e - Q e)) *ᵥ ⇑(hA.eigenvectorBasis k)) =
        hA.eigenvalues k := by simpa using (hA.eigenvalues_eq k).symm
    have hnn := hPSD.dotProduct_mulVec_nonneg (⇑(hA.eigenvectorBasis k))
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      star_trivial, smul_eq_mul, hkn, mul_one, hkv] at hnn
    refine ⟨by linarith, fun hlt => ?_⟩
    have hpos := (hPD hlt).dotProduct_mulVec_pos
      (fun (h0 : (hA.eigenvectorBasis k : Fin d' → ℝ) = 0) => by simp [h0] at hkn)
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      star_trivial, smul_eq_mul, hkn, mul_one, hkv] at hpos
    linarith
  · exact ⟨fun _ => 1, fun _ => Or.inl rfl, fun _ k => Fin.elim0 ⟨k.val, by omega⟩⟩

private theorem two_sqrt_le_half_bounds {s : ℕ} {δ : ℝ} (hs : 0 < s) (hδ0 : 0 < δ)
    (ht : 2 * Real.sqrt ((s : ℝ) * δ) ≤ 1 / 2) :
    (s : ℝ) * δ < 1 / 2 ∧ wachterDelta2 s δ < 1 / 2 ∧
      wachterBound s δ < (2 * Real.sqrt ((s : ℝ) * δ)) /
        Real.sqrt (1 - 2 * Real.sqrt ((s : ℝ) * δ)) := by
  let x := (s : ℝ) * δ; let t := 2 * Real.sqrt x
  have hx0 : 0 < x := mul_pos (Nat.cast_pos.mpr hs) hδ0
  have ht0 : 0 < t := mul_pos two_pos (Real.sqrt_pos.mpr hx0)
  have hsq : t ^ 2 = 4 * x := by dsimp only [t]; rw [mul_pow, Real.sq_sqrt hx0.le]; norm_num
  have hx16 : x ≤ 1 / 16 := by nlinarith
  have hθ_lt : 2 * Real.sqrt (x * (1 - x)) < t := by
    have hsr := Real.sqrt_lt_sqrt (by nlinarith) (show x * (1 - x) < x by nlinarith)
    dsimp only [t]; linarith
  have hden_pos : 0 < 1 - t := by linarith
  have hδ2_pos : 0 < wachterDelta2 s δ := div_pos hx0 (by linarith)
  have hδ2_le : wachterDelta2 s δ ≤ x / (1 - t) :=
    div_le_div_of_nonneg_left hx0.le hden_pos (by linarith)
  have hδ2_lt : wachterDelta2 s δ < 1 / 2 := by
    have : x / (1 - t) ≤ 1 / 8 := (div_le_iff₀ hden_pos).mpr (by linarith)
    linarith
  have hwb_lt : wachterBound s δ < 2 * Real.sqrt (x / (1 - t)) := by
    have hsr := Real.sqrt_lt_sqrt (mul_nonneg hδ2_pos.le (by linarith))
      ((show wachterDelta2 s δ * (1 - wachterDelta2 s δ) < wachterDelta2 s δ by nlinarith).trans_le
        hδ2_le)
    dsimp only [wachterBound]; linarith
  exact ⟨by linarith, hδ2_lt, by rwa [Real.sqrt_div hx0.le, ← mul_div_assoc] at hwb_lt⟩

/-- **Explicit Loewner signing bound (`t = 2√(sδ) ≤ 1 / 2`)**: under `∑ (P_e + Q_e) ≤ 1`,
`Tr(P_e + Q_e) ≤ δ`, and `rank ≤ r ≤ 4s`, there exists `σ ∈ {±1}^m` satisfying
`(t / √(1 - t)) • 1 - ∑ σ_e (P_e - Q_e) ≻ 0`. -/
theorem exists_real_signing_of_two_sqrt_le_half {d' m r s : ℕ} (hr : 1 ≤ r)
    (hrs : r ≤ 4 * s) (P Q : Fin m → Matrix (Fin d') (Fin d') ℝ)
    (hP : ∀ e, (P e).PosSemidef) (hQ : ∀ e, (Q e).PosSemidef)
    (hPr : ∀ e, (P e).rank ≤ r) (hQr : ∀ e, (Q e).rank ≤ r)
    (hsum : ∑ e : Fin m, (P e + Q e) ≤ 1) {δ : ℝ} (hδ0 : 0 < δ)
    (ht : 2 * Real.sqrt ((s : ℝ) * δ) ≤ 1 / 2) (htr : ∀ e, (P e + Q e).trace ≤ δ) :
    ∃ σ : Fin m → ℝ, (∀ e, σ e = 1 ∨ σ e = -1) ∧
      let t := 2 * Real.sqrt ((s : ℝ) * δ)
      ((t / Real.sqrt (1 - t)) • (1 : Matrix (Fin d') (Fin d') ℝ) -
        ∑ e : Fin m, σ e • (P e - Q e)).PosDef := by
  have hs : 0 < s := by omega
  obtain ⟨hsδ, hδ2_lt, hwb_lt⟩ := two_sqrt_le_half_bounds hs hδ0 ht
  obtain ⟨σ, hσ, heig⟩ := exists_real_signing_lambda_max_lt hr hrs P Q hP hQ hPr hQr hsum
    hδ0 hsδ hδ2_lt.le htr
  have hA : (∑ e : Fin m, σ e • (P e - Q e)).IsHermitian :=
    Finset.sum_induction _ Matrix.IsHermitian (fun _ _ ha hb => ha.add hb) (by simp) fun e _ => by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
        ((hP e).isHermitian.sub (hQ e).isHermitian).eq]
  exact ⟨σ, hσ, sub_posDef_of_eigenvalues_lt_real hA fun k => ((heig hA k).2 hδ2_lt).trans hwb_lt⟩

end Stage2AndMain

end Cslib.RealMatrixSigning
