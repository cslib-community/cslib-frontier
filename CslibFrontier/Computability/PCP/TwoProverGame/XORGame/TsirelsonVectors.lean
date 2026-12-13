/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.Tsirelson
public import CslibFrontier.Foundations.Quantum.Clifford
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Tactic.SumRing

/-!
# Tsirelson's vector correspondence and dimension reduction

This module formalizes Tsirelson's characterization of binary-answer quantum correlations in terms
of real unit vectors ([Cirel'son][Cirelson1980];
[Cleve, Høyer, Toner, Watrous, §5.3, Theorem 4][CleveHoyerTonerWatrous2004]), together with the
general POVM contraction dilation and subspace-projection dimension reduction to `min(|S|, |T|)`.

## Main definitions

* `Cslib.PCP.QuantumStrategy.ofUnitVectors`: a projective strategy on `⌈m / 2⌉` shared EPR pairs
  whose correlations equal `⟪u s, v t⟫`.

## Main results

* `Cslib.PCP.tsirelson_vectors_of_observables`: `±1` observables on `ℂⁿ ⊗ ℂⁿ` yield unit vectors
  in `ℝ^(2n²)`.
* `Cslib.PCP.QuantumStrategy.exists_unit_vectors_correlation`: arbitrary binary-answer POVM
  strategies on unequal finite dimensions admit real unit-vector realizations.
* `Cslib.PCP.tsirelson_observables_of_vectors`: unit vectors in `ℝᵐ` yield `±1` observables on
  `⌈m / 2⌉` shared EPR pairs.
* `Cslib.PCP.tsirelson_iff`: equivalence between `±1` observable correlations and real
  unit-vector inner products.
* `Cslib.PCP.exists_unit_vectors_dim_min`: projection dimension reduction for unit-vector bilinear
  objectives to `min(|S|, |T|)`.

## References

* [B. S. Cirel'son, *Quantum generalizations of Bell's inequality*][Cirelson1980]
* [R. Cleve, P. Høyer, B. Toner, J. Watrous, *Consequences and limits of nonlocal
  strategies*][CleveHoyerTonerWatrous2004]
-/

public section

namespace Cslib.PCP

open Matrix Quantum Finset Real
open scoped Kronecker ComplexOrder

/-! ### Realification of complex `L²` vectors and contraction dilation -/

/-- Split a complex Euclidean vector `w ∈ ℂ^α` into real and imaginary coordinates in
`ℝ^(α × Bool)`. -/
private noncomputable def complexToRealLp {α : Type*} (w : EuclideanSpace ℂ α) :
    EuclideanSpace ℝ (α × Bool) :=
  WithLp.toLp 2 fun ib => bif ib.2 then (w.ofLp ib.1).im else (w.ofLp ib.1).re

private theorem inner_complexToRealLp {α : Type*} [Fintype α]
    (w₁ w₂ : EuclideanSpace ℂ α) :
    inner ℝ (complexToRealLp w₁) (complexToRealLp w₂) = (inner ℂ w₁ w₂).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [complexToRealLp, WithLp.ofLp_toLp, Bool.cond_true, Bool.cond_false,
    RCLike.inner_apply, conj_trivial, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem norm_complexToRealLp {α : Type*} [Fintype α] (w : EuclideanSpace ℂ α) :
    ‖complexToRealLp w‖ = ‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, inner_complexToRealLp]
  simp [sq]

private theorem reindex_euclideanSpace_norm {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (u : EuclideanSpace ℝ α) :
    ‖(WithLp.toLp 2 (u.ofLp ∘ e.symm) : EuclideanSpace ℝ β)‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp e.symm fun a => ‖u.ofLp a‖ ^ 2

private theorem reindex_euclideanSpace_inner {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (u v : EuclideanSpace ℝ α) :
    inner ℝ (WithLp.toLp 2 (u.ofLp ∘ e.symm) : EuclideanSpace ℝ β)
        (WithLp.toLp 2 (v.ofLp ∘ e.symm) : EuclideanSpace ℝ β) =
      inner ℝ u v := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Equiv.sum_comp e.symm fun a => inner ℝ (u.ofLp a) (v.ofLp a)

/-! ### Tsirelson's vector correspondence (CHTW §5.3, Theorem 4) -/

private theorem hermitian_quadForm_eq_ofReal_re {α : Type*} [Fintype α]
    {H : Matrix α α ℂ} (hH : H.IsHermitian) (x : α → ℂ) :
    star x ⬝ᵥ (H *ᵥ x) = ((star x ⬝ᵥ (H *ᵥ x)).re : ℂ) :=
  Complex.ext (Complex.ofReal_re _).symm <| by
    rw [Complex.ofReal_im, Matrix.isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex.mp hH x]

private theorem inner_kronecker_one_one_kronecker {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.IsHermitian) (ψ : ι × κ → ℂ) :
    inner ℂ (WithLp.toLp 2 ((A ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ) : EuclideanSpace ℂ (ι × κ))
        (WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ B) *ᵥ ψ) : EuclideanSpace ℂ (ι × κ)) =
      star ψ ⬝ᵥ ((A ⊗ₖ B) *ᵥ ψ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_kronecker, hA.eq,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **Tsirelson's correspondence, `(1) ⇒ (2)`** ([Cirel'son][Cirelson1980];
[Cleve, Høyer, Toner, Watrous, §5.3, Theorem 4][CleveHoyerTonerWatrous2004]): `±1` observables
`A_s, B_t` on `ℂ^ι` and a unit state `ψ ∈ ℂ^(ι × ι)` yield real unit vectors in
`ℝ^(2 |ι|²)` with `⟨ψ| A_s ⊗ B_t |ψ⟩ = ⟪u_s, v_t⟫`. -/
theorem tsirelson_vectors_of_observables {S T ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ (ι × ι)) (hψ : ‖ψ‖ = 1)
    (A : S → Matrix ι ι ℂ) (B : T → Matrix ι ι ℂ)
    (hA_herm : ∀ s, (A s).IsHermitian) (hA_sq : ∀ s, A s * A s = 1)
    (hB_herm : ∀ t, (B t).IsHermitian) (hB_sq : ∀ t, B t * B t = 1) :
    0 < 2 * Fintype.card ι ^ 2 ∧
      ∃ (u : S → EuclideanSpace ℝ (Fin (2 * Fintype.card ι ^ 2)))
        (v : T → EuclideanSpace ℝ (Fin (2 * Fintype.card ι ^ 2))),
        (∀ s, ‖u s‖ = 1) ∧ (∀ t, ‖v t‖ = 1) ∧
        ∀ s t, star ψ.ofLp ⬝ᵥ (((A s) ⊗ₖ (B t)) *ᵥ ψ.ofLp) = (inner ℝ (u s) (v t) : ℂ) := by
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr <| by
    by_contra h
    have : IsEmpty ι := not_nonempty_iff.mp h
    simp [EuclideanSpace.norm_eq] at hψ
  let γ (s : S) : EuclideanSpace ℂ (ι × ι) :=
    WithLp.toLp 2 (((A s) ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ ψ.ofLp)
  let δ (t : T) : EuclideanSpace ℂ (ι × ι) :=
    WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ (B t)) *ᵥ ψ.ofLp)
  have hγ_norm (s : S) : ‖γ s‖ = 1 :=
    (Cslib.ForMathlib.Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self (by
      rw [conjTranspose_kronecker, (hA_herm s).eq, conjTranspose_one, ← mul_kronecker_mul,
        hA_sq s, Matrix.mul_one, one_kronecker_one]) ψ).trans hψ
  have hδ_norm (t : T) : ‖δ t‖ = 1 :=
    (Cslib.ForMathlib.Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self (by
      rw [conjTranspose_kronecker, conjTranspose_one, (hB_herm t).eq, ← mul_kronecker_mul,
        Matrix.mul_one, hB_sq t, one_kronecker_one]) ψ).trans hψ
  let e : ((ι × ι) × Bool) ≃ Fin (2 * Fintype.card ι ^ 2) :=
    Fintype.equivFinOfCardEq <| by
      simp only [Fintype.card_prod, Fintype.card_bool]
      ring
  refine ⟨by positivity,
    fun s => WithLp.toLp 2 ((complexToRealLp (γ s)).ofLp ∘ e.symm),
    fun t => WithLp.toLp 2 ((complexToRealLp (δ t)).ofLp ∘ e.symm),
    fun s => (reindex_euclideanSpace_norm e _).trans ((norm_complexToRealLp _).trans (hγ_norm s)),
    fun t => (reindex_euclideanSpace_norm e _).trans ((norm_complexToRealLp _).trans (hδ_norm t)),
    fun s t => ?_⟩
  rw [reindex_euclideanSpace_inner, inner_complexToRealLp,
    inner_kronecker_one_one_kronecker (hA_herm s) ψ.ofLp]
  exact hermitian_quadForm_eq_ofReal_re (by
    rw [IsHermitian, conjTranspose_kronecker, (hA_herm s).eq, (hB_herm t).eq]) ψ.ofLp

namespace QuantumStrategy

private theorem kronecker_one_mulVec_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι ι ℂ) (v : ι × κ → ℂ) (i : ι) (k : κ) :
    ((M ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ v) (i, k) = (M *ᵥ fun j => v (j, k)) i := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem one_kronecker_mulVec_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (N : Matrix κ κ ℂ) (v : ι × κ → ℂ) (i : ι) (k : κ) :
    (((1 : Matrix ι ι ℂ) ⊗ₖ N) *ᵥ v) (i, k) = (N *ᵥ fun l => v (i, l)) k := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem norm_kronecker_one_mulVec_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {M : Matrix ι ι ℂ} (hM : (1 - Mᴴ * M).PosSemidef)
    (ψ : EuclideanSpace ℂ (ι × κ)) :
    ‖(WithLp.toLp 2 ((M ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ.ofLp) : EuclideanSpace ℂ (ι × κ))‖ ≤
      ‖ψ‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right,
    Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun k _ => ?_
  let ψk : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i => ψ.ofLp (i, k)
  have hslice : (∑ i : ι, ‖((WithLp.toLp 2
      ((M ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ.ofLp) : EuclideanSpace ℂ (ι × κ))).ofLp (i, k)‖ ^ 2) =
      ‖(WithLp.toLp 2 (M *ᵥ ψk.ofLp) : EuclideanSpace ℂ ι)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [ψk]
    rw [WithLp.ofLp_toLp, kronecker_one_mulVec_apply]
  rw [hslice, ← EuclideanSpace.norm_sq_eq ψk]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_toLp_mulVec_le_of_posSemidef hM ψk) 2

private theorem norm_pad_unit {α : Type*} [Fintype α] (v : EuclideanSpace ℝ α) (hv : ‖v‖ ≤ 1)
    (slot : Bool) :
    ‖(WithLp.toLp 2 (Sum.elim v.ofLp fun b : Bool =>
        if b = slot then Real.sqrt (1 - ‖v‖ ^ 2) else 0) : EuclideanSpace ℝ (α ⊕ Bool))‖ = 1 := by
  have hle1 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_bool]
  have hsum : (∑ x : α, ‖(WithLp.toLp 2 (Sum.elim v.ofLp fun b : Bool =>
      if b = slot then Real.sqrt (1 - ‖v‖ ^ 2) else 0) : EuclideanSpace ℝ (α ⊕ Bool)).ofLp
      (Sum.inl x)‖ ^ 2) = ‖v‖ ^ 2 := (EuclideanSpace.norm_sq_eq v).symm
  rw [hsum]
  cases slot <;>
    simp only [Sum.elim_inr, reduceCtorEq, ↓reduceIte, norm_zero,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith : 0 ≤ 1 - ‖v‖ ^ 2)] <;>
    ring

/-- Every quantum strategy with binary answers—even with non-projective POVMs and unequal local
dimensions—has its correlation table realized by real unit vectors. -/
theorem exists_unit_vectors_correlation {S T ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (strat : QuantumStrategy S T Bool Bool ι κ) :
    ∃ (M : ℕ) (_ : 0 < M) (u : S → EuclideanSpace ℝ (Fin M)) (v : T → EuclideanSpace ℝ (Fin M)),
      (∀ s, ‖u s‖ = 1) ∧ (∀ t, ‖v t‖ = 1) ∧
      ∀ s t, inner ℝ (u s) (v t) = strat.correlation s t := by
  let ψ := strat.state
  let A (s : S) := (strat.alice s).observable
  let B (t : T) := (strat.bob t).observable
  let γ (s : S) : EuclideanSpace ℂ (ι × κ) :=
    WithLp.toLp 2 ((A s ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ.ofLp)
  let δ (t : T) : EuclideanSpace ℂ (ι × κ) :=
    WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ B t) *ᵥ ψ.ofLp)
  have hγ_le (s : S) : ‖γ s‖ ≤ 1 :=
    (norm_kronecker_one_mulVec_le (by
      rw [(POVM.isHermitian_observable (strat.alice s)).eq]
      exact POVM.posSemidef_one_sub_observable_mul_self (strat.alice s)) ψ).trans_eq
      strat.norm_state
  have hδ_le (t : T) : ‖δ t‖ ≤ 1 := by
    let ψ' : EuclideanSpace ℂ (κ × ι) := WithLp.toLp 2 (ψ.ofLp ∘ Equiv.prodComm κ ι)
    let δ' : EuclideanSpace ℂ (κ × ι) := WithLp.toLp 2 ((B t ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ ψ'.ofLp)
    have hδ_eq : ‖δ t‖ = ‖δ'‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Equiv.sum_comp (Equiv.prodComm ι κ)]
      refine Finset.sum_congr rfl fun ⟨i, k⟩ _ => ?_
      simp only [δ, δ', ψ', Equiv.prodComm_apply, Prod.swap, Function.comp_apply,
        one_kronecker_mulVec_apply, kronecker_one_mulVec_apply]
    have hψ_eq : ‖ψ'‖ = ‖ψ‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp (Equiv.prodComm κ ι) fun p => ‖ψ.ofLp p‖ ^ 2
    exact (hδ_eq.trans_le (norm_kronecker_one_mulVec_le (by
      rw [(POVM.isHermitian_observable (strat.bob t)).eq]
      exact POVM.posSemidef_one_sub_observable_mul_self (strat.bob t)) ψ')).trans_eq
      (hψ_eq.trans strat.norm_state)
  let α' (s : S) := complexToRealLp (γ s)
  let β' (t : T) := complexToRealLp (δ t)
  let Pad := ((ι × κ) × Bool) ⊕ Bool
  let uPad (s : S) : EuclideanSpace ℝ Pad :=
    WithLp.toLp 2 (Sum.elim (α' s).ofLp fun b =>
      if b = false then Real.sqrt (1 - ‖α' s‖ ^ 2) else 0)
  let vPad (t : T) : EuclideanSpace ℝ Pad :=
    WithLp.toLp 2 (Sum.elim (β' t).ofLp fun b =>
      if b = true then Real.sqrt (1 - ‖β' t‖ ^ 2) else 0)
  let M := Fintype.card Pad
  let e : Pad ≃ Fin M := Fintype.equivFin Pad
  refine ⟨M, Fintype.card_pos_iff.mpr ⟨Sum.inr false⟩,
    fun s => WithLp.toLp 2 ((uPad s).ofLp ∘ e.symm),
    fun t => WithLp.toLp 2 ((vPad t).ofLp ∘ e.symm),
    fun s => (reindex_euclideanSpace_norm e _).trans
      (norm_pad_unit (α' s) ((norm_complexToRealLp _).trans_le (hγ_le s)) false),
    fun t => (reindex_euclideanSpace_norm e _).trans
      (norm_pad_unit (β' t) ((norm_complexToRealLp _).trans_le (hδ_le t)) true),
    fun s t => ?_⟩
  rw [reindex_euclideanSpace_inner, PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_bool]
  have hinl : (∑ x : (ι × κ) × Bool, inner ℝ ((uPad s).ofLp (Sum.inl x))
      ((vPad t).ofLp (Sum.inl x))) = inner ℝ (α' s) (β' t) :=
    (PiLp.inner_apply (α' s) (β' t)).symm
  rw [hinl]
  simp only [uPad, vPad, Sum.elim_inr, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
    RCLike.inner_apply, conj_trivial, mul_zero, zero_mul, add_zero]
  rw [inner_complexToRealLp, inner_kronecker_one_one_kronecker
    (POVM.isHermitian_observable (strat.alice s)) ψ.ofLp]
  rfl

/-- Synthesize a projective quantum strategy on `⌈m / 2⌉` shared EPR pairs whose correlations equal
the real inner products `⟪u s, v t⟫`. -/
@[expose] noncomputable def ofUnitVectors {S T : Type*} {m : ℕ}
    (u : S → EuclideanSpace ℝ (Fin m)) (hu : ∀ s, ‖u s‖ = 1)
    (v : T → EuclideanSpace ℝ (Fin m)) (hv : ∀ t, ‖v t‖ = 1) :
    QuantumStrategy S T Bool Bool (Fin ((m + 1) / 2) → Bool) (Fin ((m + 1) / 2) → Bool) where
  state := maxEntangled (Fin ((m + 1) / 2) → Bool)
  norm_state := norm_maxEntangled
  alice s := POVM.ofObservable (cliffordObservable (u s))
    (isHermitian_cliffordObservable (u s)) (cliffordObservable_mul_self (hu s))
  bob t := POVM.ofObservable (cliffordObservable (v t))ᵀ
    (isHermitian_transpose_cliffordObservable (v t)) (transpose_cliffordObservable_mul_self (hv t))

theorem correlation_ofUnitVectors {S T : Type*} {m : ℕ}
    (u : S → EuclideanSpace ℝ (Fin m)) (hu : ∀ s, ‖u s‖ = 1)
    (v : T → EuclideanSpace ℝ (Fin m)) (hv : ∀ t, ‖v t‖ = 1) (s : S) (t : T) :
    (ofUnitVectors u hu v hv).correlation s t = inner ℝ (u s) (v t) := by
  unfold correlation ofUnitVectors
  rw [POVM.observable_ofObservable, POVM.observable_ofObservable,
    star_maxEntangled_cliffordObservable (u s) (v t), Complex.ofReal_re]

end QuantumStrategy

/-- **Tsirelson's correspondence, `(2) ⇒ (1)`** ([Cirel'son][Cirelson1980];
[Cleve, Høyer, Toner, Watrous, §5.3, Theorem 4][CleveHoyerTonerWatrous2004]): real unit vectors in
`ℝ^m` yield `±1` observables in dimension `n = 2^⌈m / 2⌉` (`⌈m / 2⌉ = (m + 1) / 2`) and a
maximally entangled unit state realizing all inner products `⟪u_s, v_t⟫`. -/
theorem tsirelson_observables_of_vectors {S T : Type*} {m : ℕ}
    (u : S → EuclideanSpace ℝ (Fin m)) (hu : ∀ s, ‖u s‖ = 1)
    (v : T → EuclideanSpace ℝ (Fin m)) (hv : ∀ t, ‖v t‖ = 1) :
    let n := 2 ^ ((m + 1) / 2)
    0 < n ∧
      ∃ (ψ : EuclideanSpace ℂ (Fin n × Fin n))
        (A : S → Matrix (Fin n) (Fin n) ℂ) (B : T → Matrix (Fin n) (Fin n) ℂ),
        ‖ψ‖ = 1 ∧
        (∀ s, (A s).IsHermitian ∧ A s * A s = 1) ∧
        (∀ t, (B t).IsHermitian ∧ B t * B t = 1) ∧
        ∀ s t, star ψ.ofLp ⬝ᵥ (((A s) ⊗ₖ (B t)) *ᵥ ψ.ofLp) = (inner ℝ (u s) (v t) : ℂ) := by
  intro n
  let k := (m + 1) / 2
  let ι := Fin k → Bool
  have hcard : Fintype.card ι = n := by
    simp [ι, n, k]
  let e : ι ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let ψ : EuclideanSpace ℂ (Fin n × Fin n) :=
    WithLp.toLp 2 ((maxEntangled ι).ofLp ∘ (e.prodCongr e).symm)
  have hψ : ‖ψ‖ = 1 := by
    rw [EuclideanSpace.norm_eq, ← norm_maxEntangled (ι := ι), EuclideanSpace.norm_eq]
    congr 1
    exact Equiv.sum_comp (e.prodCongr e).symm fun p => ‖(maxEntangled ι).ofLp p‖ ^ 2
  let A (s : S) : Matrix (Fin n) (Fin n) ℂ :=
    submatrix (cliffordObservable (u s)) e.symm e.symm
  let B (t : T) : Matrix (Fin n) (Fin n) ℂ :=
    submatrix (cliffordObservable (v t))ᵀ e.symm e.symm
  refine ⟨by positivity, ψ, A, B, hψ, ?_, ?_, ?_⟩
  · intro s
    refine ⟨?_, ?_⟩
    · rw [IsHermitian, conjTranspose_submatrix, (isHermitian_cliffordObservable (u s)).eq]
    · dsimp only [A]
      rw [submatrix_mul_equiv _ _ e.symm e.symm e.symm, cliffordObservable_mul_self (hu s),
        submatrix_one_equiv]
  · intro t
    refine ⟨?_, ?_⟩
    · rw [IsHermitian, conjTranspose_submatrix,
        (isHermitian_transpose_cliffordObservable (v t)).eq]
    · dsimp only [B]
      rw [submatrix_mul_equiv _ _ e.symm e.symm e.symm,
        transpose_cliffordObservable_mul_self (hv t), submatrix_one_equiv]
  · intro s t
    have hkr : (A s ⊗ₖ B t) =
        submatrix ((cliffordObservable (u s)) ⊗ₖ (cliffordObservable (v t))ᵀ)
          (e.prodCongr e).symm (e.prodCongr e).symm := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      rfl
    rw [hkr]
    exact (star_dotProduct_submatrix_mulVec (e.prodCongr e)
      ((cliffordObservable (u s)) ⊗ₖ (cliffordObservable (v t))ᵀ) (maxEntangled ι).ofLp).trans
      (star_maxEntangled_cliffordObservable (u s) (v t))

/-- **Tsirelson's theorem** ([Cirel'son][Cirelson1980];
[Cleve, Høyer, Toner, Watrous, §5.3, Theorem 4][CleveHoyerTonerWatrous2004]): `c : S → T → ℝ` is
realized by `±1` observables on `ℂⁿ ⊗ ℂⁿ` if and only if it is realized by unit vectors in
`ℝᵐ`. -/
theorem tsirelson_iff {S T : Type*} (c : S → T → ℝ) :
    (∃ (n : ℕ) (_ : 0 < n) (ψ : EuclideanSpace ℂ (Fin n × Fin n))
        (A : S → Matrix (Fin n) (Fin n) ℂ) (B : T → Matrix (Fin n) (Fin n) ℂ),
        ‖ψ‖ = 1 ∧
        (∀ s, (A s).IsHermitian ∧ A s * A s = 1) ∧
        (∀ t, (B t).IsHermitian ∧ B t * B t = 1) ∧
        ∀ s t, star ψ.ofLp ⬝ᵥ (((A s) ⊗ₖ (B t)) *ᵥ ψ.ofLp) = (c s t : ℂ)) ↔
      (∃ (m : ℕ) (_ : 0 < m) (u : S → EuclideanSpace ℝ (Fin m))
        (v : T → EuclideanSpace ℝ (Fin m)),
        (∀ s, ‖u s‖ = 1) ∧ (∀ t, ‖v t‖ = 1) ∧ ∀ s t, inner ℝ (u s) (v t) = c s t) := by
  constructor
  · rintro ⟨n, _, ψ, A, B, hψ, hA, hB, hc⟩
    obtain ⟨hm, u, v, hu, hv, huv⟩ := tsirelson_vectors_of_observables ψ hψ A B
      (fun s => (hA s).1) (fun s => (hA s).2) (fun t => (hB t).1) (fun t => (hB t).2)
    refine ⟨2 * Fintype.card (Fin n) ^ 2, hm, u, v, hu, hv,
      fun s t => Complex.ofReal_injective ((huv s t).symm.trans (hc s t))⟩
  · rintro ⟨m, _, u, v, hu, hv, huv⟩
    obtain ⟨hn, ψ, A, B, hψ, hA, hB, hobs⟩ := tsirelson_observables_of_vectors u hu v hv
    exact ⟨2 ^ ((m + 1) / 2), hn, ψ, A, B, hψ, hA, hB,
      fun s t => (hobs s t).trans (congrArg _ (huv s t))⟩

/-! ### Subspace projection dimension reduction to `min(|S|, |T|)` -/

private noncomputable def padFin {r m : ℕ} (z : EuclideanSpace ℝ (Fin r)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun k : Fin m => if hk : k.val < r then z.ofLp ⟨k.val, hk⟩ else 0

private theorem inner_padFin {r m : ℕ} (hr : r ≤ m) (z₁ z₂ : EuclideanSpace ℝ (Fin r)) :
    inner ℝ (padFin z₁ : EuclideanSpace ℝ (Fin m)) (padFin z₂) = inner ℝ z₁ z₂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hsub :
      (∑ k ∈ Finset.univ.map (Fin.castLEEmb hr),
          inner ℝ ((padFin z₁ : EuclideanSpace ℝ (Fin m)).ofLp k) ((padFin z₂).ofLp k)) =
        ∑ k : Fin m,
          inner ℝ ((padFin z₁ : EuclideanSpace ℝ (Fin m)).ofLp k) ((padFin z₂).ofLp k) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk_not => ?_
    have hge : ¬ k.val < r := fun hlt =>
      hk_not (Finset.mem_map.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [padFin, hge]
  rw [← hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [padFin, j.isLt]

private theorem norm_padFin {r m : ℕ} (hr : r ≤ m) (z : EuclideanSpace ℝ (Fin r)) :
    ‖(padFin z : EuclideanSpace ℝ (Fin m))‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_padFin hr]

private theorem exists_unit_vectors_dim_le_right {S T : Type*} [Fintype S] [Fintype T]
    {m M : ℕ} (hm_pos : 0 < m) (hTm : Fintype.card T ≤ m)
    (W : S → T → ℝ)
    (u : S → EuclideanSpace ℝ (Fin M)) (hu : ∀ s, ‖u s‖ = 1)
    (v : T → EuclideanSpace ℝ (Fin M)) (hv : ∀ t, ‖v t‖ = 1) :
    ∃ (u' : S → EuclideanSpace ℝ (Fin m)) (v' : T → EuclideanSpace ℝ (Fin m)),
      (∀ s, ‖u' s‖ = 1) ∧ (∀ t, ‖v' t‖ = 1) ∧
      ∑ s : S, ∑ t : T, W s t * inner ℝ (u s) (v t) ≤
        ∑ s : S, ∑ t : T, W s t * inner ℝ (u' s) (v' t) := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin M)) := Submodule.span ℝ (Set.range v)
  let r := Module.finrank ℝ K
  have hcard_range : (Set.range v).toFinset.card ≤ Fintype.card T := by
    rw [Set.toFinset_range]
    exact Finset.card_image_le
  have hr : r ≤ m := (finrank_span_le_card (R := ℝ) (Set.range v)).trans (hcard_range.trans hTm)
  let e : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) := (stdOrthonormalBasis ℝ K).repr
  let proj (x : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin m) :=
    padFin (e (K.orthogonalProjectionOnto x))
  have hproj_norm_le (x : EuclideanSpace ℝ (Fin M)) : ‖proj x‖ ≤ ‖x‖ :=
    ((norm_padFin hr _).trans (e.norm_map _)).trans_le (K.norm_orthogonalProjectionOnto_apply_le x)
  have hproj_v (x : EuclideanSpace ℝ (Fin M)) (t : T) :
      inner ℝ (proj x) (proj (v t)) = inner ℝ x (v t) := by
    have hvt : v t ∈ K := Submodule.subset_span ⟨t, rfl⟩
    rw [inner_padFin hr, e.inner_map_map,
      K.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v t, hvt⟩]
    exact K.inner_orthogonalProjectionOnto_eq_of_mem_right ⟨v t, hvt⟩ x
  let v' (t : T) : EuclideanSpace ℝ (Fin m) := proj (v t)
  have hv' (t : T) : ‖v' t‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, hproj_v (v t) t, real_inner_self_eq_norm_sq, hv t]
  let w (s : S) : EuclideanSpace ℝ (Fin m) := ∑ t : T, W s t • v' t
  let d0 : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm_pos⟩ 1
  have hd0 : ‖d0‖ = 1 := by simp [d0]
  let u' (s : S) : EuclideanSpace ℝ (Fin m) := if w s = 0 then d0 else ‖w s‖⁻¹ • w s
  have hu' (s : S) : ‖u' s‖ = 1 := by
    dsimp only [u']
    split_ifs with hws
    · exact hd0
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hws)]
  refine ⟨u', v', hu', hv', Finset.sum_le_sum fun s _ => ?_⟩
  have hlhs : (∑ t : T, W s t * inner ℝ (u s) (v t)) = inner ℝ (proj (u s)) (w s) := by
    simp only [w, inner_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun t _ => by rw [hproj_v]
  have hrhs : (∑ t : T, W s t * inner ℝ (u' s) (v' t)) = inner ℝ (u' s) (w s) := by
    simp only [w, inner_sum, inner_smul_right]
  have hu'_ws : inner ℝ (u' s) (w s) = ‖w s‖ := by
    dsimp only [u']
    split_ifs with hws
    · simp [hws]
    · rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hws), one_mul]
  rw [hlhs, hrhs, hu'_ws]
  calc
    inner ℝ (proj (u s)) (w s) ≤ ‖proj (u s)‖ * ‖w s‖ := real_inner_le_norm _ _
    _ ≤ 1 * ‖w s‖ :=
      mul_le_mul_of_nonneg_right ((hproj_norm_le (u s)).trans_eq (hu s)) (norm_nonneg _)
    _ = ‖w s‖ := one_mul _

/-- Dimension reduction for unit-vector bilinear objectives: any inner-product objective
`∑ s, ∑ t, W s t * ⟪u s, v t⟫` for unit vectors in `ℝ^M` is achieved or exceeded by unit
vectors in `ℝ^(min(|S|, |T|))`. -/
theorem exists_unit_vectors_dim_min {S T : Type*} [Fintype S] [Nonempty S]
    [Fintype T] [Nonempty T] {M : ℕ} (W : S → T → ℝ)
    (u : S → EuclideanSpace ℝ (Fin M)) (hu : ∀ s, ‖u s‖ = 1)
    (v : T → EuclideanSpace ℝ (Fin M)) (hv : ∀ t, ‖v t‖ = 1) :
    let m := min (Fintype.card S) (Fintype.card T)
    ∃ (u' : S → EuclideanSpace ℝ (Fin m)) (v' : T → EuclideanSpace ℝ (Fin m)),
      (∀ s, ‖u' s‖ = 1) ∧ (∀ t, ‖v' t‖ = 1) ∧
      ∑ s : S, ∑ t : T, W s t * inner ℝ (u s) (v t) ≤
        ∑ s : S, ∑ t : T, W s t * inner ℝ (u' s) (v' t) := by
  intro m
  have hm_pos : 0 < m := lt_min Fintype.card_pos Fintype.card_pos
  rcases le_total (Fintype.card T) (Fintype.card S) with hTS | hST
  · have hm : Fintype.card T ≤ m := le_min hTS le_rfl
    exact exists_unit_vectors_dim_le_right hm_pos hm W u hu v hv
  · have hm : Fintype.card S ≤ m := le_min le_rfl hST
    obtain ⟨v', u', hv', hu', hle⟩ :=
      exists_unit_vectors_dim_le_right hm_pos hm (fun t s => W s t) v hv u hu
    refine ⟨u', v', hu', hv', ?_⟩
    have hswap1 : (∑ s : S, ∑ t : T, W s t * inner ℝ (u s) (v t)) =
        ∑ t : T, ∑ s : S, W s t * inner ℝ (v t) (u s) := by sum_ring [real_inner_comm]
    have hswap2 : (∑ t : T, ∑ s : S, W s t * inner ℝ (v' t) (u' s)) =
        ∑ s : S, ∑ t : T, W s t * inner ℝ (u' s) (v' t) := by sum_ring [real_inner_comm]
    exact (hswap1 ▸ hle).trans_eq hswap2

end Cslib.PCP
