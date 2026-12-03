/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.LyapunovCertificate
public import CslibFrontier.Algorithms.LinearAlgebra.RatLTIInterconnection
public import CslibFrontier.Foundations.Analysis.ODE.AcyclicStability
import Mathlib.Data.List.GetD

/-!
# Instability certificates of cascades

A cascade `[[A₁, 0], [K, A₂]]` (stage 1 drives stage 2 through `K`) is unstable as soon as one
stage is (`LTISystem.not_isLyapunovStable_series`). This module transfers the certificates
`Cslib.LinearAlgebra.InstabilityCert` of a stage to the cascade, which lift differently in the two
positions. The certificate's condition is one matrix inequality on the whole state,
`-((A - ε • 1)ᵀ P + P (A - ε • 1)) ⪰ 0` with `x₀ᵀ P x₀ < 0`.

## Unstable upstream stage: zero padding

With `P = diag(P₁, 0)` the residual of the cascade is `diag(R₁, 0)`, where `R₁` is stage 1's
residual: the coupling `K` only meets the zero block of `P`. So the certificate of stage 1,
padded with zeros (`InstabilityCert.padUpstream`: the rate, `x₀ = (x₀₁, 0)` and the witness
`diag(L₁, 1)`, `diag(d₁, 0)`), is accepted for the rows of `RatLTI.series` and the padded matrix
`InstabilityCert.padUpstreamRows`, whenever stage 1's certificate is accepted
(`InstabilityCert.check_padUpstream`). No new certificate has to be searched for, and the kernel
need not check the padded one: the theorem says it would pass.

## Unstable downstream stage: the invariant subspace

`P = diag(0, P₂)` does **not** work in general: the residual has the off-diagonal blocks `P₂ K`
and `Kᵀ P₂` next to a zero block, so it is semidefinite only if `P₂ K = 0`
(`CslibFrontierTests.CascadeInstability` has a case where every certificate with this `P` is
rejected; `InstabilityCert.not_exists_check_of_quadForm_neg` turns a rational vector with a
negative residual form into such a rejection). Instability carries over as a theorem instead:
the states `(0, x₂)` are invariant, and the cascade's trajectory from them is stage 2's
(`Matrix.exp_smul_fromBlocks_zero₁₂_mulVec_sumElim_zero`), so the growth bound of stage 2's
certificate holds for the cascade with the same constant
(`InstabilityCert.sqrt_mul_exp_le_norm_series_right`). The same argument gives stage 1's growth
bound for the cascade from `(x₀₁, x₂)` for every `x₂`
(`InstabilityCert.sqrt_mul_exp_le_norm_series_left`), without a padded certificate. Loss of
Lyapunov or asymptotic stability passes to the cascade from either stage through
`LTISystem.not_isLyapunovStable_series` and `LTISystem.not_isAsymptoticallyStable_series`, and an
eigenvalue of either stage is one of the cascade (`LTISystem.mem_spectrum_series_A_iff`).

## Feedback

Feedback loops have no such rule: closing a loop around unstable parts may stabilize it, and
around stable parts destabilize it. Their instability is certified on the closed-loop
realization directly.

## Main definitions

* `Cslib.LinearAlgebra.InstabilityCert.padUpstreamRows`, `InstabilityCert.padUpstream`.

## Main results

* `Cslib.LinearAlgebra.InstabilityCert.check_padUpstream`: the padded certificate is accepted.
* `Cslib.LinearAlgebra.InstabilityCert.sqrt_mul_exp_le_norm_series_left`,
  `InstabilityCert.sqrt_mul_exp_le_norm_series_right`: a stage's growth bound for the cascade.
* `Cslib.LinearAlgebra.InstabilityCert.not_exists_check_of_quadForm_neg`: a rejection witness.
-/

public section

open Matrix Mathlib.Tactic.Matrix

namespace Cslib.LinearAlgebra

/-! ### List lemmas for the padded witness -/

/-- The rows `i, i + 1, …, i + k - 1` of an identity factor: row `i + a` is `i + a` zeros and a
`1`. -/
@[expose] def unitRowsFrom : ℕ → ℕ → List (List ℚ)
  | _, 0 => []
  | i, k + 1 => (List.replicate i 0 ++ [1]) :: unitRowsFrom (i + 1) k

private theorem length_unitRowsFrom (i k : ℕ) : (unitRowsFrom i k).length = k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [unitRowsFrom, ih]

private theorem unitLowerFrom_unitRowsFrom (i k : ℕ) :
    LDLCert.unitLowerFrom i (unitRowsFrom i k) = true := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [unitRowsFrom, LDLCert.unitLowerFrom, ih]

private theorem getD_unitRowsFrom {i k a : ℕ} (ha : a < k) :
    (unitRowsFrom i k).getD a [] = List.replicate (i + a) 0 ++ [1] := by
  induction k generalizing i a with
  | zero => omega
  | succ k ih =>
    rcases a with _ | a
    · simp [unitRowsFrom]
    · simp only [unitRowsFrom, List.getD_cons_succ]
      rw [ih (by omega)]
      congr 2
      omega

private theorem getD_replicate_append_one {i j : ℕ} :
    (List.replicate i (0 : ℚ) ++ [1]).getD j 0 = if j = i then 1 else 0 := by
  rcases lt_trichotomy j i with h | rfl | h
  · rw [List.getD_append _ _ _ _ (by simpa using h)]
    simp [List.getD_eq_getElem?_getD, h, h.ne]
  · rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_replicate, h.ne', ite_false]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    rfl

private theorem unitLowerFrom_append {i : ℕ} {l r : List (List ℚ)} :
    LDLCert.unitLowerFrom i (l ++ r) =
      (LDLCert.unitLowerFrom i l && LDLCert.unitLowerFrom (i + l.length) r) := by
  induction l generalizing i with
  | nil => simp [LDLCert.unitLowerFrom]
  | cons x l ih =>
    simp only [List.cons_append, LDLCert.unitLowerFrom, ih, List.length_cons, Bool.and_assoc]
    rw [show i + 1 + l.length = i + (l.length + 1) by omega]

private theorem length_of_unitLowerFrom {i : ℕ} {l : List (List ℚ)}
    (h : LDLCert.unitLowerFrom i l = true) {a : ℕ} (ha : a < l.length) :
    (l.getD a []).length = i + a + 1 := by
  induction l generalizing i a with
  | nil => simp at ha
  | cons x l ih =>
    simp only [LDLCert.unitLowerFrom, Bool.and_eq_true, beq_iff_eq] at h
    rcases a with _ | a
    · simpa using h.1.1
    · simp only [List.getD_cons_succ]
      rw [ih h.2 (by simpa using ha)]
      omega

/-- A list of `n₁` entries padded with `n₂` zeros reads as the vector `(v, 0)`. -/
private theorem ofList_append_replicate {n₁ n₂ : ℕ} {l : List ℚ} (hl : l.length = n₁) :
    ofList (n₁ + n₂) (l ++ List.replicate n₂ 0) =
      Sum.elim (ofList n₁ l) 0 ∘ finSumFinEquiv.symm := by
  funext i
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rcases s with a | b
  · rw [Sum.elim_inl, ofList_apply, ofList_apply, finSumFinEquiv_apply_left, Fin.val_castAdd,
      List.getD_append _ _ _ _ (by omega)]
  · rw [Sum.elim_inr, Pi.zero_apply, ofList_apply, finSumFinEquiv_apply_right, Fin.val_natAdd,
      List.getD_append_right _ _ _ _ (by omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl

/-! ### The padded certificate -/

namespace InstabilityCert

/-- The rows of `diag(P, 0)`, of size `n₁ + n₂`, with the states of the first stage first, as in
`RatLTI.series`. -/
@[expose] def padUpstreamRows (n₁ n₂ : ℕ) (P : List (List ℚ)) : List (List ℚ) :=
  (RowTable.ofMatrix ((fromBlocks (ofLists n₁ n₁ P) 0 0 (0 : Matrix (Fin n₂) (Fin n₂) ℚ)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm)).rows

/-- **The zero-padded certificate of an upstream stage**, for `P = diag(P₁, 0)`
(`padUpstreamRows`): the same rate, `x₀ = (x₀₁, 0)`, and the witness `diag(L₁, 1)`,
`diag(d₁, 0)` for the residual `diag(R₁, 0)`. -/
@[expose] def padUpstream (c : InstabilityCert) (n₁ n₂ : ℕ) : InstabilityCert where
  rate := c.rate
  x₀ := c.x₀ ++ List.replicate n₂ 0
  Q := ⟨c.Q.lower ++ unitRowsFrom n₁ n₂, c.Q.diag ++ List.replicate n₂ 0⟩

variable {n₁ n₂ m p q : ℕ}

private theorem isShape_ofMatrix {k : ℕ} (M : Matrix (Fin k) (Fin k) ℚ) :
    isShape k k (RowTable.ofMatrix M).rows = true :=
  (isShape_iff_wellFormed (RowTable.ofMatrix M)).2 (RowTable.wellFormed_ofMatrix M)

/-- The reindexing `Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂)` of square matrices, as an algebra
isomorphism. -/
private abbrev reix (n₁ n₂ : ℕ) :
    Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℚ ≃ₐ[ℚ] Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℚ :=
  reindexAlgEquiv ℚ ℚ finSumFinEquiv

private theorem reix_apply (M : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℚ) :
    reix n₁ n₂ M = M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl

private theorem reix_transpose (M : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℚ) :
    (reix n₁ n₂ M)ᵀ = reix n₁ n₂ Mᵀ := rfl

/-- The padded `L` factor reads as `diag(L₁, 1)`. -/
private theorem L_padUpstream {c : InstabilityCert} (hlen : c.Q.lower.length = n₁)
    (hl : LDLCert.unitLowerFrom 0 c.Q.lower = true) :
    (c.padUpstream n₁ n₂).Q.L (n₁ + n₂) = reix n₁ n₂ (fromBlocks (c.Q.L n₁) 0 0 1) := by
  ext i j
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective j
  simp only [reix_apply, submatrix_apply, Equiv.symm_apply_apply, padUpstream, LDLCert.L,
    ofLists_apply, ofList_apply]
  rcases s with a | a
  · have ha : (a : ℕ) < c.Q.lower.length := by omega
    have hr := length_of_unitLowerFrom hl ha
    rcases u with b | b
    · simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, fromBlocks_apply₁₁, ofLists_apply,
        ofList_apply, List.getD_append _ _ _ _ ha]
    · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
        Fin.val_natAdd, fromBlocks_apply₁₂, Matrix.zero_apply, List.getD_append _ _ _ _ ha]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
  · have ha : c.Q.lower.length ≤ n₁ + (a : ℕ) := by omega
    have hrow : (c.Q.lower ++ unitRowsFrom n₁ n₂).getD (n₁ + a) [] =
        List.replicate (n₁ + a) 0 ++ [1] := by
      rw [List.getD_append_right _ _ _ _ ha, hlen, Nat.add_sub_cancel_left,
        getD_unitRowsFrom a.is_lt]
    rcases u with b | b
    · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
        Fin.val_natAdd, fromBlocks_apply₂₁, Matrix.zero_apply, hrow, getD_replicate_append_one]
      split_ifs with h
      · omega
      · rfl
    · simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, fromBlocks_apply₂₂,
        Matrix.one_apply, hrow, getD_replicate_append_one, add_right_inj, Fin.val_inj]
      exact if_congr eq_comm rfl rfl

/-- **The zero-padded certificate is accepted.** If `c` is accepted for stage 1, with rows `A₁`
and `P₁`, then `c.padUpstream n₁ n₂` is accepted for the rows of the cascade `G₁.series G₂` and
`diag(P₁, 0)`, whatever stage 2 and the coupling are. -/
theorem check_padUpstream {c : InstabilityCert} {P : List (List ℚ)} {G₁ : RatLTI n₁ m p}
    (G₂ : RatLTI n₂ p q) (h : c.check n₁ G₁.A P = true) :
    (c.padUpstream n₁ n₂).check (n₁ + n₂) (G₁.series G₂).A (padUpstreamRows n₁ n₂ P) = true := by
  have hc := h
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨-, hPshape⟩, hPs⟩, hx⟩, hq⟩, hQ⟩, hd⟩ := hc
  have hPs' : (ofLists n₁ n₁ P)ᵀ = ofLists n₁ n₁ P := (transpose_eq_self_iff hPshape).1 hPs
  obtain ⟨⟨hlen, hdlen, hl⟩, hLd⟩ := LDLCert.eq_of_factorsLyapunovResidual hPs' hQ
  -- the cascade's matrices, reindexed
  set Pb : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℚ := fromBlocks (ofLists n₁ n₁ P) 0 0 0
  have hP' : ofLists (n₁ + n₂) (n₁ + n₂) (padUpstreamRows n₁ n₂ P) = reix n₁ n₂ Pb :=
    ofLists_rows_ofMatrix _
  obtain ⟨K, hA'⟩ : ∃ K, ofLists (n₁ + n₂) (n₁ + n₂) (G₁.series G₂).A =
      reix n₁ n₂ (fromBlocks (ofLists n₁ n₁ G₁.A) 0 K (ofLists n₂ n₂ G₂.A)) :=
    ⟨_, ofLists_rows_ofMatrix _⟩
  have hx' : ofList (n₁ + n₂) (c.padUpstream n₁ n₂).x₀ =
      Sum.elim (ofList n₁ c.x₀) 0 ∘ finSumFinEquiv.symm :=
    ofList_append_replicate hx
  have hd' : (c.padUpstream n₁ n₂).Q.d (n₁ + n₂) = Sum.elim (c.Q.d n₁) 0 ∘ finSumFinEquiv.symm :=
    ofList_append_replicate hdlen
  have hone : ((c.rate • 1 : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℚ)) =
      reix n₁ n₂ (fromBlocks (c.rate • 1) 0 0 (c.rate • 1)) := by
    rw [show fromBlocks (c.rate • 1) 0 0 (c.rate • 1) =
        c.rate • (1 : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℚ) by
      rw [← fromBlocks_one, fromBlocks_smul]; simp only [smul_zero], map_smul, map_one]
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨isShape_ofMatrix _, isShape_ofMatrix _⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- `diag(P₁, 0)` is symmetric
    refine (transpose_eq_self_iff (rows := padUpstreamRows n₁ n₂ P) (isShape_ofMatrix _)).2 ?_
    rw [hP', reix_transpose]
    simp only [Pb, fromBlocks_transpose, transpose_zero, hPs']
  · simp [padUpstream, hx]
  · -- the energy of `(x₀₁, 0)` is that of `x₀₁`
    rw [quadForm_eq, hx', hP', reix_apply, submatrix_mulVec_equiv, comp_equiv_symm_dotProduct,
      Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    rw [quadForm_eq] at hq
    convert hq using 1
    simp [Pb, fromBlocks_mulVec, Function.comp_assoc]
  · -- the residual is `diag(R₁, 0)`, factored by `diag(L₁, 1)` and `diag(d₁, 0)`
    refine LDLCert.factorsLyapunovResidual_of_eq (by simp [padUpstream, hlen,
      length_unitRowsFrom]) (by simp [padUpstream, hdlen])
      (by simp only [padUpstream, unitLowerFrom_append, hl, hlen, zero_add,
        unitLowerFrom_unitRowsFrom, Bool.and_self]) ?_
    rw [L_padUpstream hlen hl, hd', ofLists_lyapunovResidual, ofLists_shiftRows, hA', hP',
      show (c.padUpstream n₁ n₂).rate = c.rate from rfl, hone,
      ← submatrix_diagonal_equiv, ← reix_apply, ← map_sub, reix_transpose, reix_transpose,
      ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_neg]
    congr 1
    rw [ofLists_lyapunovResidual, ofLists_shiftRows] at hLd
    simp only [Pb, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero, add_zero,
      fromBlocks_transpose, transpose_zero, transpose_one, fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul] at hLd ⊢
    rw [hLd, show diagonal (Sum.elim (c.Q.d n₁) (0 : Fin n₂ → ℚ)) =
      fromBlocks (diagonal (c.Q.d n₁)) 0 0 0 by rw [← diagonal_zero, fromBlocks_diagonal]; rfl]
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  · simp only [padUpstream, List.all_append, Bool.and_eq_true, hd, true_and]
    simp

/-! ### Growth of the cascade -/

/-- **Stage 1's growth bound holds for the cascade.** If `c` is accepted for stage 1, the
trajectory of the cascade `G₁.series G₂` from `(x₀, x₂)`, for every `x₂`, satisfies stage 1's bound
`‖x t‖ ≥ √(-(x₀ᵀ P x₀) / ‖P‖) exp (ε t)`. -/
theorem sqrt_mul_exp_le_norm_series_left {c : InstabilityCert} {P : List (List ℚ)}
    {G₁ : RatLTI n₁ m p} (G₂ : RatLTI n₂ p q) (h : c.check n₁ G₁.A P = true)
    (x₂ : Fin n₂ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (-((fun i => ((ofList n₁ c.x₀ i : ℚ) : ℝ)) ⬝ᵥ
        (ofLists n₁ n₁ P).map ((↑) : ℚ → ℝ) *ᵥ (fun i => ((ofList n₁ c.x₀ i : ℚ) : ℝ))) /
        ‖toEuclideanCLM (𝕜 := ℝ) ((ofLists n₁ n₁ P).map ((↑) : ℚ → ℝ))‖) *
        Real.exp (c.rate * t) ≤
      ‖WithLp.toLp 2 (NormedSpace.exp (t • (G₁.toSystem.series G₂.toSystem).A) *ᵥ
        Sum.elim (fun i => ((ofList n₁ c.x₀ i : ℚ) : ℝ)) x₂)‖ :=
  (sqrt_mul_exp_le_norm_of_check h ht).trans
    (norm_exp_smul_mulVec_le_fromBlocks_zero₁₂ _ _ _ t _ x₂)

/-- **Stage 2's growth bound holds for the cascade.** If `c` is accepted for stage 2, the
trajectory of the cascade `G₁.series G₂` from `(0, x₀)` is stage 2's trajectory from `x₀`, and
satisfies its bound `‖x t‖ ≥ √(-(x₀ᵀ P x₀) / ‖P‖) exp (ε t)`. No certificate for the cascade is
involved: padding `P` to `diag(0, P)` fails in general. -/
theorem sqrt_mul_exp_le_norm_series_right {c : InstabilityCert} {P : List (List ℚ)}
    (G₁ : RatLTI n₁ m p) {G₂ : RatLTI n₂ p q} (h : c.check n₂ G₂.A P = true) {t : ℝ}
    (ht : 0 ≤ t) :
    Real.sqrt (-((fun i => ((ofList n₂ c.x₀ i : ℚ) : ℝ)) ⬝ᵥ
        (ofLists n₂ n₂ P).map ((↑) : ℚ → ℝ) *ᵥ (fun i => ((ofList n₂ c.x₀ i : ℚ) : ℝ))) /
        ‖toEuclideanCLM (𝕜 := ℝ) ((ofLists n₂ n₂ P).map ((↑) : ℚ → ℝ))‖) *
        Real.exp (c.rate * t) ≤
      ‖WithLp.toLp 2 (NormedSpace.exp (t • (G₁.toSystem.series G₂.toSystem).A) *ᵥ
        Sum.elim (0 : Fin n₁ → ℝ) (fun i => ((ofList n₂ c.x₀ i : ℚ) : ℝ)))‖ := by
  rw [LTISystem.series_A, norm_exp_smul_fromBlocks_zero₁₂_mulVec_sumElim_zero]
  exact sqrt_mul_exp_le_norm_of_check h ht

/-! ### Rejection witnesses -/

/-- **A rejection witness.** If the residual `-((A - ε • 1)ᵀ P + P (A - ε • 1))` of the rows `A`
and `P` has a negative quadratic form at a rational vector `v`, no instability certificate of
rate `ε` is accepted for `A` and `P`, whatever its `x₀` and witness. -/
theorem not_exists_check_of_quadForm_neg {n : ℕ} {A P : List (List ℚ)} {ε : ℚ} {v : List ℚ}
    (hv : quadForm n (lyapunovResidual n (shiftRows n ε A) P) v < 0) :
    ¬∃ c : InstabilityCert, c.rate = ε ∧ c.check n A P = true := by
  rintro ⟨c, rfl, h⟩
  have hR := (sound_of_check h).2
  rw [← map_ratCast_sub_smul_one, ← ofLists_shiftRows, ← LDLCert.map_lyapunovResidual] at hR
  rw [quadForm_eq] at hv
  have := hR.dotProduct_mulVec_nonneg (fun i => ((ofList n v i : ℚ) : ℝ))
  have hneg := dotProduct_mulVec_ratCast_neg hv
  simp only [star_trivial] at this
  linarith

end InstabilityCert

end Cslib.LinearAlgebra
