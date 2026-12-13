/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.XORGameParallelRepetition.SDPBasic
import CslibFrontier.Computability.PCP.TwoProverGame.XORGameGrothendieck
import CslibFrontier.Tactic.SumRing

/-!
# Bipartite correlation SDP: strong duality and Kronecker multiplicativity

This file proves strong duality and exact Kronecker-product multiplicativity for the bipartite
correlation SDP defined in `XORGameParallelRepetition.SDPBasic`:

* `Cslib.PCP.TwoProverGame.sdpPrimalObj_le_bilinearOpt`: arbitrary-dimension unit-ball vectors are
  bounded by `bilinearOpt W` via Gram realization.
* `Cslib.PCP.TwoProverGame.exists_sdpDual_lt_of_gt`: Hahn–Banach separation on the compact
  convex trace-1 positive semidefinite slice produces dual certificates arbitrarily close to
  `bilinearOpt W`.
* `Cslib.PCP.TwoProverGame.exists_sdpDual_eq_bilinearOpt`: dual attainment at `bilinearOpt W`.
* `Cslib.PCP.TwoProverGame.bilinearOpt_kronecker`: exact multiplicativity
  `bilinearOpt (W₁ ⊗ₖ W₂) = bilinearOpt W₁ * bilinearOpt W₂`.

## References

* [R. Cleve, W. Slofstra, F. Unger, S. Upadhyay, *Perfect parallel repetition theorem for quantum
  XOR proof systems*][CleveSlofstraUngerUpadhyay2008]
-/

public section

namespace Cslib.PCP.TwoProverGame

open Matrix Finset Real
open scoped Kronecker MatrixOrder

section BilinearSDPDuality

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem sdpPrimalObj_le_bilinearOpt (W : Matrix X Y ℝ) {m : ℕ}
    (u : X → EuclideanSpace ℝ (Fin m)) (v : Y → EuclideanSpace ℝ (Fin m))
    (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ y, ‖v y‖ ≤ 1) :
    sdpPrimalObj W u v ≤ bilinearOpt W := by
  obtain ⟨u', v', hu', hv', hinner⟩ := exists_fin_unit_vectors_of_norm_le_one u v hu hv
  have hsum : sdpPrimalObj W u v = sdpPrimalObj W u' v' := by
    simp only [sdpPrimalObj_eq]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hinner x y]
  exact hsum ▸ sdpPrimalObj_unit_le_bilinearOpt W u' v' hu' hv'

private theorem isCompact_traceOne_posSemidef (ι : Type*) [Fintype ι] :
    let Bset : Set ((ι × ι) → ℝ) :=
      {Z | (Matrix.of fun i j => Z (i, j)).PosSemidef ∧ ∑ i : ι, Z (i, i) = 1}
    Convex ℝ Bset ∧ IsCompact Bset := by
  classical
  let toMat (Z : (ι × ι) → ℝ) : Matrix ι ι ℝ := Matrix.of fun i j => Z (i, j)
  let Bset : Set ((ι × ι) → ℝ) := {Z | (toMat Z).PosSemidef ∧ ∑ i : ι, Z (i, i) = 1}
  have hB_conv : Convex ℝ Bset := by
    rintro Z₁ ⟨h1_psd, h1_tr⟩ Z₂ ⟨h2_psd, h2_tr⟩ c d hc hd _
    refine ⟨?_, ?_⟩
    · have hmat : toMat (c • Z₁ + d • Z₂) = c • toMat Z₁ + d • toMat Z₂ := by
        ext i j
        simp [toMat]
      exact hmat ▸ (h1_psd.smul hc).add (h2_psd.smul hd)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        h1_tr, h2_tr]
      linarith
  have hB_closed : IsClosed Bset := by
    have hcont : Continuous toMat :=
      continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j)
    have htr : IsClosed {Z : (ι × ι) → ℝ | ∑ i : ι, Z (i, i) = 1} :=
      isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply (i, i))
        continuous_const
    exact (isClosed_setOfPred_posSemidef.preimage hcont).inter htr
  have hB_sub : Bset ⊆ Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1 := by
    rintro Z ⟨hZ_psd, hZ_tr⟩ ⟨i, j⟩ _
    have hdiag_le (k : ι) : Z (k, k) ≤ 1 :=
      hZ_tr ▸ Finset.single_le_sum (fun k' _ => hZ_psd.diag_nonneg (i := k')) (Finset.mem_univ k)
    have hnorm := hZ_psd.norm_apply_le_sqrt_mul_sqrt i j
    simp only [toMat, Matrix.of_apply, Real.norm_eq_abs, RCLike.re_to_real] at hnorm
    refine abs_le.mp (hnorm.trans ?_)
    simpa using mul_le_mul (Real.sqrt_le_one.mpr (hdiag_le i))
      (Real.sqrt_le_one.mpr (hdiag_le j)) (Real.sqrt_nonneg _) zero_le_one
  exact ⟨hB_conv, (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hB_closed hB_sub⟩

/-- **SDP strong duality (strictly separating above `β*(W)`)** via Hahn–Banach separation on the
compact convex trace-1 slice of the positive semidefinite cone: for every `t > bilinearOpt W`,
there exists a dual certificate `(a, b)` with `(∑ a + ∑ b) / 2 < t`. -/
theorem exists_sdpDual_lt_of_gt (W : Matrix X Y ℝ) {t : ℝ}
    (ht : bilinearOpt W < t) :
    ∃ (a : X → ℝ) (b : Y → ℝ), sdpDualFeasible W a b ∧ ((∑ x : X, a x) + ∑ y : Y, b y) / 2 < t := by
  classical
  have ht_pos : 0 < t := (bilinearOpt_nonneg W).trans_lt ht
  rcases isEmpty_or_nonempty (X ⊕ Y) with hE | hXY
  · refine ⟨0, 0, sdpDualFeasible_iff_eval_nonneg.mpr fun _ _ => ?_, by simpa using ht_pos⟩
    have : IsEmpty X := ⟨fun x => hE.elim (Sum.inl x)⟩
    have : IsEmpty Y := ⟨fun y => hE.elim (Sum.inr y)⟩
    simp
  have : Nonempty (X ⊕ Y) := hXY
  let ι := X ⊕ Y
  let toMat (Z : (ι × ι) → ℝ) : Matrix ι ι ℝ := Matrix.of fun i j => Z (i, j)
  let Bset : Set ((ι × ι) → ℝ) := {Z | (toMat Z).PosSemidef ∧ ∑ i : ι, Z (i, i) = 1}
  obtain ⟨hB_conv, hB_compact⟩ := isCompact_traceOne_posSemidef ι
  let Φ : ((ι × ι) → ℝ) →L[ℝ] ((ι → ℝ) × ℝ) :=
    { toFun := fun Z => (fun i => Z (i, i), ∑ x : X, ∑ y : Y, W x y * Z (Sum.inl x, Sum.inr y))
      map_add' := fun Z₁ Z₂ => by
        ext
        · simp
        · simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c Z => by
        ext
        · simp
        · sum_ring [Prod.smul_snd, RingHom.id_apply, smul_eq_mul, Pi.smul_apply]
      cont := Continuous.prodMk (continuous_pi fun i => continuous_apply (i, i)) <|
        continuous_finsetSum Finset.univ fun x _ =>
          continuous_finsetSum Finset.univ fun y _ =>
            continuous_const.mul (continuous_apply (Sum.inl x, Sum.inr y)) }
  let S : Set ((ι → ℝ) × ℝ) := Φ '' Bset
  have hS_conv : Convex ℝ S := hB_conv.linear_image Φ.toLinearMap
  have hS_compact : IsCompact S := hB_compact.image Φ.continuous
  have hS_closed : IsClosed S := hS_compact.isClosed
  let n : ℝ := Fintype.card ι
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  let q : (ι → ℝ) × ℝ := (fun _ => n⁻¹, t * n⁻¹)
  have hq_not : q ∉ S := by
    rintro ⟨Z, ⟨hZ_psd, _⟩, hΦZ⟩
    have hZ_diag (i : ι) : Z (i, i) = n⁻¹ := congrFun (congrArg Prod.fst hΦZ) i
    have hZ_obj : ∑ x : X, ∑ y : Y, W x y * Z (Sum.inl x, Sum.inr y) = t * n⁻¹ :=
      congrArg Prod.snd hΦZ
    let M : Matrix ι ι ℝ := n • toMat Z
    have hM_psd : M.PosSemidef := hZ_psd.smul hn_pos.le
    have hM_diag (i : ι) : M i i = 1 := by
      simp [M, toMat, hZ_diag i, mul_inv_cancel₀ hn_pos.ne']
    obtain ⟨u, v, hu, hv, huv⟩ := exists_fin_unit_vectors_of_posSemidef hM_psd hM_diag
    have hle : sdpPrimalObj W u v ≤ bilinearOpt W := sdpPrimalObj_unit_le_bilinearOpt W u v hu hv
    have hM_obj : sdpPrimalObj W u v = t := by
      have hmul : sdpPrimalObj W u v =
          n * ∑ x : X, ∑ y : Y, W x y * Z (Sum.inl x, Sum.inr y) := by
        rw [sdpPrimalObj_eq]
        sum_ring [M, toMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, huv]
      rw [hmul, hZ_obj, mul_comm t n⁻¹, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    linarith
  obtain ⟨f, s, hfS, hfq⟩ := geometric_hahn_banach_closed_point hS_conv hS_closed hq_not
  let c : ι → ℝ := fun i => f (Pi.single (M := fun _ => ℝ) i (1 : ℝ), 0)
  let α : ℝ := f (0, 1)
  have hf_eq (d : ι → ℝ) (r : ℝ) : f (d, r) = (∑ i : ι, c i * d i) + α * r := by
    have hsplit : (d, r) = (∑ i : ι, d i • (Pi.single (M := fun _ => ℝ) i (1 : ℝ), (0 : ℝ))) +
        r • ((0 : ι → ℝ), (1 : ℝ)) := by
      apply Prod.ext
      · ext j
        simp [Prod.fst_sum, Pi.single_apply]
      · simp [Prod.snd_sum]
    rw [hsplit, map_add, map_sum, map_smul, smul_eq_mul]
    simp only [map_smul, smul_eq_mul, c, α, mul_comm]
  let Z₀ : (ι × ι) → ℝ := fun p => if p.1 = p.2 then n⁻¹ else 0
  have hZ₀_mem : Z₀ ∈ Bset := by
    refine ⟨?_, ?_⟩
    · have hm : toMat Z₀ = n⁻¹ • (1 : Matrix ι ι ℝ) := by
        ext i j
        by_cases hij : i = j <;> simp [toMat, Z₀, hij]
      rw [hm]
      exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr hn_pos.le)
    · simp [Z₀, n]
  have hf0 := hfS (Φ Z₀) ⟨Z₀, hZ₀_mem, rfl⟩
  have hΦ0 : Φ Z₀ = (fun _ => n⁻¹, 0) := by
    apply Prod.ext
    · ext i
      simp [Φ, Z₀]
    · simp [Φ, Z₀]
  rw [hΦ0, hf_eq] at hf0
  rw [hf_eq] at hfq
  have hα_pos : 0 < α := by
    have hmul : 0 < α * (t * n⁻¹) := by linarith
    have htn : 0 < t * n⁻¹ := mul_pos ht_pos (inv_pos.mpr hn_pos)
    exact (mul_pos_iff_of_pos_right htn).mp hmul
  let m : ι → ℝ := fun i => (s - c i) / α
  let a : X → ℝ := fun x => 2 * m (Sum.inl x)
  let b : Y → ℝ := fun y => 2 * m (Sum.inr y)
  refine ⟨a, b, ?_, ?_⟩
  · refine sdpDualFeasible_iff_eval_nonneg.mpr fun f g => ?_
    let v : ι → ℝ := Sum.elim f g
    let nv : ℝ := ∑ i : ι, v i ^ 2
    have hnv_nn : 0 ≤ nv := Finset.sum_nonneg fun i _ => sq_nonneg _
    rcases hnv_nn.eq_or_lt with hnv0 | hnv_pos
    · have hv0 (i : ι) : v i = 0 := by
        have hi : v i ^ 2 ≤ 0 := (Finset.single_le_sum (fun k _ => sq_nonneg (v k))
          (Finset.mem_univ i)).trans hnv0.symm.le
        exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
      have hf0 : f = 0 := funext fun x => hv0 (Sum.inl x)
      have hg0 : g = 0 := funext fun y => hv0 (Sum.inr y)
      simp [hf0, hg0]
    · let Zv : (ι × ι) → ℝ := fun p => v p.1 * v p.2 / nv
      have hZv_mem : Zv ∈ Bset := by
        refine ⟨?_, ?_⟩
        · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨?_, fun w => ?_⟩
          · ext i j
            simp [toMat, Zv, mul_comm]
          · have hsq : star w ⬝ᵥ (toMat Zv *ᵥ w) = (∑ i : ι, v i * w i) ^ 2 / nv := by
              sum_ring [star_trivial, dotProduct, mulVec, toMat, Matrix.of_apply, Zv]
            rw [hsq]
            exact div_nonneg (sq_nonneg _) hnv_pos.le
        · simp only [Zv, ← sq, ← Finset.sum_div, nv, div_self hnv_pos.ne']
      have hfv := hfS (Φ Zv) ⟨Zv, hZv_mem, rfl⟩
      dsimp only [Φ, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk] at hfv
      rw [hf_eq] at hfv
      have hs_eq : s = ∑ i : ι, s * Zv (i, i) := by
        rw [← Finset.mul_sum, hZv_mem.2, mul_one]
      have hobj_lt : (∑ x : X, ∑ y : Y, W x y * Zv (Sum.inl x, Sum.inr y)) <
          ∑ i : ι, m i * Zv (i, i) := by
        have hmul : α * ∑ x : X, ∑ y : Y, W x y * Zv (Sum.inl x, Sum.inr y) <
            α * ∑ i : ι, m i * Zv (i, i) := by
          have hrhs : α * ∑ i : ι, m i * Zv (i, i) = ∑ i : ι, (s - c i) * Zv (i, i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [m]
            field_simp [hα_pos.ne']
          rw [hrhs]
          simp_rw [sub_mul, Finset.sum_sub_distrib, ← hs_eq]
          linarith
        exact lt_of_mul_lt_mul_left hmul hα_pos.le
      have hmul_nv := mul_lt_mul_of_pos_right hobj_lt hnv_pos
      have hlhs_nv : (∑ x : X, ∑ y : Y, W x y * Zv (Sum.inl x, Sum.inr y)) * nv =
          ∑ x : X, ∑ y : Y, W x y * f x * g y := by
        simp only [Finset.sum_mul, Zv, v, Sum.elim_inl, Sum.elim_inr]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        field_simp [hnv_pos.ne']
      have hrhs_nv : (∑ i : ι, m i * Zv (i, i)) * nv = ∑ i : ι, m i * v i ^ 2 := by
        simp only [Finset.sum_mul, Zv, sq]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp [hnv_pos.ne']
      rw [hlhs_nv, hrhs_nv, Fintype.sum_sum_type] at hmul_nv
      dsimp only [a, b, v, Sum.elim_inl, Sum.elim_inr] at hmul_nv ⊢
      have h2 : (∑ x : X, 2 * m (Sum.inl x) * f x ^ 2) +
          (∑ y : Y, 2 * m (Sum.inr y) * g y ^ 2) =
          2 * ((∑ x : X, m (Sum.inl x) * f x ^ 2) + ∑ y : Y, m (Sum.inr y) * g y ^ 2) := by
        sum_ring
      linarith
  · have hsum_ab : ((∑ x : X, a x) + ∑ y : Y, b y) / 2 = ∑ i : ι, m i := by
      rw [Fintype.sum_sum_type]
      sum_ring [a, b]
    rw [hsum_ab]
    have hsum_m : (∑ i : ι, m i) = (n * s - ∑ i : ι, c i) / α := by
      simp only [m, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, n]
    rw [hsum_m, div_lt_iff₀ hα_pos]
    have hfq_mul := mul_lt_mul_of_pos_right hfq hn_pos
    have hc_mul : ((∑ i : ι, c i * n⁻¹) + α * (t * n⁻¹)) * n = (∑ i : ι, c i) + α * t := by
      rw [add_mul, ← Finset.sum_mul]
      field_simp [hn_pos.ne']
    rw [hc_mul] at hfq_mul
    linarith

/-- **SDP strong duality with dual attainment** for bipartite correlation optimization: there exists
a dual certificate `(a, b)` achieving exact objective `bilinearOpt W`. -/
theorem exists_sdpDual_eq_bilinearOpt (W : Matrix X Y ℝ) :
    ∃ (a : X → ℝ) (b : Y → ℝ),
      sdpDualFeasible W a b ∧ ((∑ x : X, a x) + ∑ y : Y, b y) / 2 = bilinearOpt W := by
  classical
  let M : ℝ := 2 * (bilinearOpt W + 1)
  obtain ⟨a₀, b₀, h0_feas, h0_lt⟩ :=
    exists_sdpDual_lt_of_gt W (by linarith : bilinearOpt W < bilinearOpt W + 1)
  let D : Set ((X → ℝ) × (Y → ℝ)) :=
    {ab | sdpDualFeasible W ab.1 ab.2 ∧ (∑ x : X, ab.1 x) + ∑ y : Y, ab.2 y ≤ M}
  have hD_nonempty : D.Nonempty := ⟨(a₀, b₀), h0_feas, by linarith⟩
  have hD_closed : IsClosed D := by
    have hfeas : IsClosed {ab : (X → ℝ) × (Y → ℝ) | sdpDualFeasible W ab.1 ab.2} := by
      simp_rw [sdpDualFeasible_iff_eval_nonneg, Set.ofPred_forall]
      refine isClosed_iInter fun f => isClosed_iInter fun g => isClosed_le continuous_const ?_
      refine Continuous.sub (Continuous.add ?_ ?_) continuous_const
      · exact continuous_finsetSum Finset.univ fun x _ =>
          ((continuous_apply x).comp continuous_fst).mul continuous_const
      · exact continuous_finsetSum Finset.univ fun y _ =>
          ((continuous_apply y).comp continuous_snd).mul continuous_const
    have hbdd : IsClosed {ab : (X → ℝ) × (Y → ℝ) |
        (∑ x : X, ab.1 x) + ∑ y : Y, ab.2 y ≤ M} :=
      isClosed_le (Continuous.add
        (continuous_finsetSum Finset.univ fun x _ => (continuous_apply x).comp continuous_fst)
        (continuous_finsetSum Finset.univ fun y _ => (continuous_apply y).comp continuous_snd))
        continuous_const
    exact hfeas.inter hbdd
  have hD_compact : IsCompact D := by
    let box : Set ((X → ℝ) × (Y → ℝ)) :=
      (Set.pi Set.univ fun _ => Set.Icc 0 M) ×ˢ (Set.pi Set.univ fun _ => Set.Icc 0 M)
    have hbox : IsCompact box :=
      (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
    refine hbox.of_isClosed_subset hD_closed fun ⟨a, b⟩ ⟨hfeas, hsum⟩ => ?_
    have hA : ∑ x : X, a x ≤ M := by
      linarith [Finset.sum_nonneg (s := (Finset.univ : Finset Y)) fun y _ => hfeas.nonneg_right y]
    have hB : ∑ y : Y, b y ≤ M := by
      linarith [Finset.sum_nonneg (s := (Finset.univ : Finset X)) fun x _ => hfeas.nonneg_left x]
    refine ⟨fun x _ => ⟨hfeas.nonneg_left x, ?_⟩, fun y _ => ⟨hfeas.nonneg_right y, ?_⟩⟩
    · exact (Finset.single_le_sum (fun x' _ => hfeas.nonneg_left x') (Finset.mem_univ x)).trans hA
    · exact (Finset.single_le_sum (fun y' _ => hfeas.nonneg_right y') (Finset.mem_univ y)).trans hB
  let obj : (X → ℝ) × (Y → ℝ) → ℝ := fun ab => ((∑ x : X, ab.1 x) + ∑ y : Y, ab.2 y) / 2
  have hobj_cont : Continuous obj :=
    (Continuous.add
      (continuous_finsetSum Finset.univ fun x _ => (continuous_apply x).comp continuous_fst)
      (continuous_finsetSum Finset.univ fun y _ =>
        (continuous_apply y).comp continuous_snd)).div_const 2
  obtain ⟨⟨a, b⟩, ⟨hab_feas, _⟩, hmin⟩ :=
    hD_compact.exists_isMinOn hD_nonempty hobj_cont.continuousOn
  refine ⟨a, b, hab_feas, le_antisymm ?_ ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨a', b', h'_feas, h'_lt⟩ :=
      exists_sdpDual_lt_of_gt W (by linarith : bilinearOpt W < bilinearOpt W + ε)
    by_cases hM_le : (∑ x : X, a' x) + ∑ y : Y, b' y ≤ M
    · exact (isMinOn_iff.mp hmin (a', b') ⟨h'_feas, hM_le⟩).trans h'_lt.le
    · linarith [not_le.mp hM_le]
  · obtain ⟨u, v, hu, hv, hopt⟩ := exists_bilinearOpt_attained W
    rw [← hopt]
    exact sdpPrimalObj_le_sdpDual hab_feas u v (fun x => (hu x).le) (fun y => (hv y).le)

theorem bilinearOpt_submatrix {X' Y' : Type*} [Fintype X'] [Fintype Y']
    (W : Matrix X Y ℝ) (eX : X' ≃ X) (eY : Y' ≃ Y) :
    bilinearOpt (W.submatrix eX eY) = bilinearOpt W := by
  obtain ⟨u, v, hu, hv, hopt⟩ := exists_bilinearOpt_attained W
  obtain ⟨u', v', hu', hv', hopt'⟩ := exists_bilinearOpt_attained (W.submatrix eX eY)
  apply le_antisymm
  · rw [← hopt']
    have hsum : sdpPrimalObj (W.submatrix eX eY) u' v' =
        sdpPrimalObj W (fun x => u' (eX.symm x)) (fun y => v' (eY.symm y)) := by
      simp only [sdpPrimalObj_eq, Matrix.submatrix_apply]
      calc ∑ x' : X', ∑ y' : Y', W (eX x') (eY y') * inner ℝ (u' x') (v' y')
          = ∑ x' : X', ∑ y : Y, W (eX x') y * inner ℝ (u' x') (v' (eY.symm y)) :=
            Finset.sum_congr rfl fun x' _ =>
              Fintype.sum_equiv eY _ (fun y => W (eX x') y * inner ℝ (u' x') (v' (eY.symm y)))
                fun _ => by simp
        _ = ∑ x : X, ∑ y : Y, W x y * inner ℝ (u' (eX.symm x)) (v' (eY.symm y)) :=
            Fintype.sum_equiv eX _ _ fun _ => by simp
    rw [hsum]
    exact sdpPrimalObj_le_bilinearOpt W _ _ (fun x => (hu' _).le) (fun y => (hv' _).le)
  · rw [← hopt]
    have hsum : sdpPrimalObj W u v =
        sdpPrimalObj (W.submatrix eX eY) (fun x' => u (eX x')) (fun y' => v (eY y')) := by
      simp only [sdpPrimalObj_eq, Matrix.submatrix_apply]
      calc ∑ x : X, ∑ y : Y, W x y * inner ℝ (u x) (v y)
          = ∑ x' : X', ∑ y : Y, W (eX x') y * inner ℝ (u (eX x')) (v y) :=
            (Fintype.sum_equiv eX _ _ fun _ => rfl).symm
        _ = ∑ x' : X', ∑ y' : Y', W (eX x') (eY y') * inner ℝ (u (eX x')) (v (eY y')) :=
            Finset.sum_congr rfl fun x' _ => (Fintype.sum_equiv eY _ _ fun _ => rfl).symm
    rw [hsum]
    exact sdpPrimalObj_le_bilinearOpt (W.submatrix eX eY) _ _
      (fun x' => (hu _).le) (fun y' => (hv _).le)

/-- **Tensor-product multiplicativity of bipartite correlation optimization**:
`bilinearOpt (W₁ ⊗ₖ W₂) = bilinearOpt W₁ · bilinearOpt W₂` for any finite real matrices `W₁, W₂`
([Cleve, Slofstra, Unger, Upadhyay, §3][CleveSlofstraUngerUpadhyay2008]). -/
theorem bilinearOpt_kronecker {X₁ Y₁ X₂ Y₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
    (W₁ : Matrix X₁ Y₁ ℝ) (W₂ : Matrix X₂ Y₂ ℝ) :
    bilinearOpt (W₁ ⊗ₖ W₂) = bilinearOpt W₁ * bilinearOpt W₂ := by
  apply le_antisymm
  · obtain ⟨u, v, hu, hv, hopt⟩ := exists_bilinearOpt_attained (W₁ ⊗ₖ W₂)
    rw [← hopt]
    have hforall (ε : ℝ) (hε : 0 < ε) :
        sdpPrimalObj (W₁ ⊗ₖ W₂) u v ≤ (bilinearOpt W₁ + ε) * (bilinearOpt W₂ + ε) := by
      obtain ⟨a₁, b₁, h₁, hlt₁⟩ :=
        exists_sdpDual_lt_of_gt W₁ (by linarith : bilinearOpt W₁ < bilinearOpt W₁ + ε)
      obtain ⟨a₂, b₂, h₂, hlt₂⟩ :=
        exists_sdpDual_lt_of_gt W₂ (by linarith : bilinearOpt W₂ < bilinearOpt W₂ + ε)
      have ht₁ : 0 < bilinearOpt W₁ + ε := by linarith [bilinearOpt_nonneg W₁]
      obtain ⟨a₁', b₁', h₁', ha₁', hb₁'⟩ := exists_balanced_sdpDual h₁ hlt₁.le
      obtain ⟨a₂', b₂', h₂', ha₂', hb₂'⟩ := exists_balanced_sdpDual h₂ hlt₂.le
      have hkr : sdpDualFeasible (W₁ ⊗ₖ W₂) (fun x => a₁' x.1 * a₂' x.2)
          (fun y => b₁' y.1 * b₂' y.2) := h₁'.kronecker h₂'
      have hweak := sdpPrimalObj_le_sdpDual hkr u v (fun x => (hu x).le) (fun y => (hv y).le)
      have ha_sum : (∑ x : X₁ × X₂, a₁' x.1 * a₂' x.2) ≤
          (bilinearOpt W₁ + ε) * (bilinearOpt W₂ + ε) := by
        rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum]
        exact mul_le_mul ha₁' ha₂'
          (Finset.sum_nonneg fun x₂ _ => h₂'.nonneg_left x₂) ht₁.le
      have hb_sum : (∑ y : Y₁ × Y₂, b₁' y.1 * b₂' y.2) ≤
          (bilinearOpt W₁ + ε) * (bilinearOpt W₂ + ε) := by
        rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum]
        exact mul_le_mul hb₁' hb₂'
          (Finset.sum_nonneg fun y₂ _ => h₂'.nonneg_right y₂) ht₁.le
      linarith
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    let S := bilinearOpt W₁ + bilinearOpt W₂
    have hS : 0 ≤ S := add_nonneg (bilinearOpt_nonneg W₁) (bilinearOpt_nonneg W₂)
    let ε := min 1 (δ / (S + 1))
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ (by linarith))
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hε_le2 : ε * (S + 1) ≤ δ := (le_div_iff₀ (by linarith : 0 < S + 1)).mp (min_le_right _ _)
    have h := hforall ε hε_pos
    nlinarith [mul_le_mul_of_nonneg_left hε_le1 hε_pos.le]
  · obtain ⟨u₁, v₁, hu₁, hv₁, hopt₁⟩ := exists_bilinearOpt_attained W₁
    obtain ⟨u₂, v₂, hu₂, hv₂, hopt₂⟩ := exists_bilinearOpt_attained W₂
    let d₁ := Fintype.card (X₁ ⊕ Y₁)
    let d₂ := Fintype.card (X₂ ⊕ Y₂)
    let e : (Fin d₁ × Fin d₂) ≃ Fin (d₁ * d₂) := Fintype.equivFinOfCardEq (by simp)
    let tens (a : EuclideanSpace ℝ (Fin d₁)) (b : EuclideanSpace ℝ (Fin d₂)) :
        EuclideanSpace ℝ (Fin (d₁ * d₂)) :=
      WithLp.toLp 2 fun k => a.ofLp (e.symm k).1 * b.ofLp (e.symm k).2
    have htens_inner (a₁ b₁ : EuclideanSpace ℝ (Fin d₁)) (a₂ b₂ : EuclideanSpace ℝ (Fin d₂)) :
        inner ℝ (tens a₁ a₂) (tens b₁ b₂) = inner ℝ a₁ b₁ * inner ℝ a₂ b₂ := by
      rw [PiLp.inner_apply, Fintype.sum_equiv e.symm _
        (fun p => (a₁.ofLp p.1 * a₂.ofLp p.2) * (b₁.ofLp p.1 * b₂.ofLp p.2)) (fun k => by
          simp [tens, RCLike.inner_apply, conj_trivial]
          ring)]
      sum_ring [Fintype.sum_prod_type, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have htens_norm {a : EuclideanSpace ℝ (Fin d₁)} {b : EuclideanSpace ℝ (Fin d₂)}
        (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖tens a b‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
        htens_inner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha, hb, one_pow,
        mul_one]
    let u (x : X₁ × X₂) := tens (u₁ x.1) (u₂ x.2)
    let v (y : Y₁ × Y₂) := tens (v₁ y.1) (v₂ y.2)
    have hle := sdpPrimalObj_le_bilinearOpt (W₁ ⊗ₖ W₂) u v
      (fun x => (htens_norm (hu₁ x.1) (hu₂ x.2)).le)
      (fun y => (htens_norm (hv₁ y.1) (hv₂ y.2)).le)
    have hmul : sdpPrimalObj (W₁ ⊗ₖ W₂) u v =
        sdpPrimalObj W₁ u₁ v₁ * sdpPrimalObj W₂ u₂ v₂ := by
      simp only [sdpPrimalObj_eq, u, v, htens_inner]
      exact sum_kronecker_mul W₁ W₂ (fun x₁ y₁ => inner ℝ (u₁ x₁) (v₁ y₁))
        (fun x₂ y₂ => inner ℝ (u₂ x₂) (v₂ y₂))
    rw [hmul, hopt₁, hopt₂] at hle
    exact hle

end BilinearSDPDuality

end Cslib.PCP.TwoProverGame
