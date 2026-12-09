/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Subspace Compression and Log-Determinant Minimization for Integer PSD Matrices

Implements the extremal subspace compression and log-determinant minimization framework for
integer positive semidefinite matrices: given nonzero integer PSD matrices `B₁, …, Bₘ`
in `ℤ^{d × d}`, extracts an extremal nonempty subset `S ⊆ Fin m` maximizing `|S| / dim W(S)`
(with minimal `d' = dim W(S)`), compresses onto an orthonormal basis `Q : ℝ^{d × d'}` of `W(S)`,
and develops the spectral/Abel-summation KKT machinery needed for `ExtremalPSDKkt` and
`ExtremalPSDBalance`.

## Main definitions

* `Cslib.Matrix.psdRangeSub`: span of the ranges of `(B e).map Int.cast` over `e ∈ T`.
* `Cslib.Matrix.SubspaceGap`: gap inequality hypothesis on proper nonzero subspaces of `W(S)`.
* `Cslib.Matrix.ExtremalPSDData`: compressed coordinate data `(S, d', Q, B', X*, p)` with `p > 0`,
  `∑ e ∈ S, p e • B' e = X*⁻¹`, and the subspace gap inequality.

## Main results

* `Cslib.Matrix.exists_extremal_subset_gap`: extracts an extremal nonempty subset `S ⊆ Fin m`
  with minimal `d' = finrank ℝ W(S)` satisfying `SubspaceGap B S`.
* `Cslib.Matrix.exists_orthonormal_compression`: constructs an orthonormal basis `Q` of `W(S)`
  and verifies `B'_e ⪰ 0`, `B'_e ≠ 0` (`e ∈ S`), and `∑_{e ∈ S} B'_e ≻ 0`.
* `Cslib.Matrix.hasDerivAt_log_det_add_smul`, `Cslib.Matrix.abel_sum_identity`: log-determinant
  derivative and Abel summation identity used in `ExtremalPSDKkt` and `ExtremalPSDBalance`.
-/

public section

namespace Cslib.Matrix

open _root_.Matrix Finset Filter Topology
open scoped BigOperators Matrix RealInnerProductSpace

section ExtremalSubspace

/-- Subspace `∑_{e ∈ T} range (B_e : Matrix (Fin d) (Fin d) ℝ)` in `Fin d → ℝ`. -/
@[expose] noncomputable def psdRangeSub {d m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℤ)
    (T : Finset (Fin m)) : Submodule ℝ (Fin d → ℝ) :=
  ⨆ e ∈ T, LinearMap.range ((B e).map (Int.cast : ℤ → ℝ)).mulVecLin

private theorem finrank_psdRangeSub_bounds {d m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (hNe : ∀ e, B e ≠ 0) {T : Finset (Fin m)} (hT : T.Nonempty) :
    1 ≤ Module.finrank ℝ (psdRangeSub B T) ∧ Module.finrank ℝ (psdRangeSub B T) ≤ d := by
  have hle : Module.finrank ℝ (psdRangeSub B T) ≤ d :=
    (Submodule.finrank_le _).trans_eq (by simp)
  obtain ⟨e, he⟩ := hT
  have hex : ∃ i j : Fin d, B e i j ≠ 0 := by
    by_contra h0; push Not at h0; apply hNe e; ext i j; exact h0 i j
  obtain ⟨i, j, hij⟩ := hex
  let w : Fin d → ℝ := ((B e).map (Int.cast : ℤ → ℝ)) *ᵥ Pi.single j 1
  have hw0 : w ≠ 0 := fun hw => by
    have hi := congrFun hw i
    simp [w, hij] at hi
  have h1 : 1 ≤ Module.finrank ℝ (Submodule.span ℝ {w}) := by
    rw [finrank_span_singleton hw0]
  have hw_mem : Submodule.span ℝ {w} ≤ psdRangeSub B T :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (le_biSup (fun x => LinearMap.range ((B x).map (Int.cast : ℤ → ℝ)).mulVecLin) he
        ⟨Pi.single j 1, rfl⟩))
  exact ⟨h1.trans (Submodule.finrank_mono hw_mem), hle⟩

open Classical in
private theorem gap_of_min_finrank {d m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (hNe : ∀ e, B e ≠ 0) {S : Finset (Fin m)} (hSne : S.Nonempty)
    (score : Finset (Fin m) → ℚ) (M_max : ℚ) (hS_score : score S = M_max)
    (hmax : ∀ T : Finset (Fin m), T.Nonempty → score T ≤ M_max)
    (hmin : ∀ T : Finset (Fin m), T.Nonempty → score T = M_max →
      Module.finrank ℝ (psdRangeSub B S) ≤ Module.finrank ℝ (psdRangeSub B T))
    (hscore_def : ∀ T, score T = (T.card : ℚ) / (Module.finrank ℝ (psdRangeSub B T) : ℚ))
    {U : Submodule ℝ (Fin d → ℝ)} (hUpos : 0 < Module.finrank ℝ U)
    (hUlt : Module.finrank ℝ U < Module.finrank ℝ (psdRangeSub B S)) :
    let S_U := S.filter fun e => LinearMap.range ((B e).map (Int.cast : ℤ → ℝ)).mulVecLin ≤ U
    (1 : ℝ) / (Module.finrank ℝ (psdRangeSub B S) * S.card) ≤
      (Module.finrank ℝ U : ℝ) / Module.finrank ℝ (psdRangeSub B S) - (S_U.card : ℝ) / S.card := by
  intro S_U
  set d' := Module.finrank ℝ (psdRangeSub B S); set r := Module.finrank ℝ U
  obtain ⟨hd'_pos, _⟩ := finrank_psdRangeSub_bounds hNe hSne
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  have hdp : (0 : ℝ) < d' := by exact_mod_cast hd'_pos
  by_cases hSU : S_U.Nonempty
  · have hsubU : psdRangeSub B S_U ≤ U :=
      iSup₂_le fun e he => (mem_filter.mp he).2
    have hdim_lt : Module.finrank ℝ (psdRangeSub B S_U) < d' :=
      (Submodule.finrank_mono hsubU).trans_lt hUlt
    have hscore_lt : score S_U < score S := by
      rw [hS_score]
      exact lt_of_le_of_ne (hmax S_U hSU) fun heq => not_le.mpr hdim_lt (hmin S_U hSU heq)
    have hrat : (S_U.card : ℚ) / (r : ℚ) < (S.card : ℚ) / (d' : ℚ) := by
      rw [← hscore_def S]
      refine lt_of_le_of_lt ?_ hscore_lt
      rw [hscore_def S_U]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (by exact_mod_cast (finrank_psdRangeSub_bounds hNe hSU).1)
        (by exact_mod_cast Submodule.finrank_mono hsubU)
    have hcross : (S_U.card : ℤ) * (d' : ℤ) < (S.card : ℤ) * (r : ℤ) := by
      rw [div_lt_div_iff₀ (by exact_mod_cast hUpos) (by exact_mod_cast hd'_pos)] at hrat
      exact_mod_cast hrat
    have hgap : (1 : ℝ) ≤ (S.card : ℝ) * r - (S_U.card : ℝ) * d' := by
      exact_mod_cast (by omega : (1 : ℤ) ≤ (S.card : ℤ) * r - S_U.card * d')
    rw [div_sub_div _ _ hdp.ne' hSpos.ne', one_div, inv_eq_one_div,
      div_le_div_iff_of_pos_right (mul_pos hdp hSpos)]
    linarith [hgap]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSU, card_empty, Nat.cast_zero, zero_div, sub_zero,
      div_le_div_iff₀ (mul_pos hdp hSpos) hdp]
    have h1r : (1 : ℝ) ≤ r := by exact_mod_cast hUpos
    have h1S : (1 : ℝ) ≤ S.card := by exact_mod_cast hSne.card_pos
    have hprod : (1 : ℝ) ≤ r * S.card := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hprod hdp.le]

open Classical in
/-- Gap inequality hypothesis on proper nonzero subspaces of `psdRangeSub B S`. -/
abbrev SubspaceGap {d m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℤ) (S : Finset (Fin m)) :
    Prop :=
  ∀ U : Submodule ℝ (Fin d → ℝ), U ≤ psdRangeSub B S → 0 < Module.finrank ℝ U →
    Module.finrank ℝ U < Module.finrank ℝ (psdRangeSub B S) →
    let S_U := S.filter fun e => LinearMap.range ((B e).map (Int.cast : ℤ → ℝ)).mulVecLin ≤ U
    (1 : ℝ) / (Module.finrank ℝ (psdRangeSub B S) * S.card) ≤
      (Module.finrank ℝ U : ℝ) / Module.finrank ℝ (psdRangeSub B S) - (S_U.card : ℝ) / S.card

open Classical in
theorem exists_extremal_subset_gap {d m : ℕ} (hm : 1 ≤ m)
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ} (hNe : ∀ e, B e ≠ 0) :
    ∃ S : Finset (Fin m), S.Nonempty ∧
      ((Module.finrank ℝ (psdRangeSub B S) : ℝ) / S.card ≤ (d : ℝ) / m) ∧
      SubspaceGap B S := by
  let nonemp : Finset (Finset (Fin m)) := Finset.univ.filter Finset.Nonempty
  have hne : nonemp.Nonempty := ⟨{⟨0, hm⟩}, mem_filter.mpr ⟨mem_univ _, singleton_nonempty _⟩⟩
  let score : Finset (Fin m) → ℚ := fun T =>
    (T.card : ℚ) / (Module.finrank ℝ (psdRangeSub B T) : ℚ)
  let M_max : ℚ := nonemp.sup' hne score
  let best : Finset (Finset (Fin m)) := nonemp.filter fun T => score T = M_max
  have hbest_ne : best.Nonempty := by
    obtain ⟨T, hTm, hTeq⟩ := Finset.exists_mem_eq_sup' hne score
    exact ⟨T, mem_filter.mpr ⟨hTm, hTeq.symm⟩⟩
  obtain ⟨S, hSbest, hSmin⟩ := best.exists_min_image
    (fun T => Module.finrank ℝ (psdRangeSub B T)) hbest_ne
  have hSne : S.Nonempty := (mem_filter.mp (mem_filter.mp hSbest).1).2
  have hS_score : score S = M_max := (mem_filter.mp hSbest).2
  obtain ⟨hd'_pos, _⟩ := finrank_psdRangeSub_bounds hNe hSne
  refine ⟨S, hSne, ?_, fun U _ hUpos hUlt =>
    gap_of_min_finrank hNe hSne score M_max hS_score
      (fun T hT => Finset.le_sup' score (mem_filter.mpr ⟨mem_univ _, hT⟩))
      (fun T hT heq => hSmin T (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hT⟩, heq⟩))
      (fun _ => rfl) hUpos hUlt⟩
  have huniv_mem : (Finset.univ : Finset (Fin m)) ∈ nonemp :=
    mem_filter.mpr ⟨mem_univ _, ⟨⟨0, hm⟩, mem_univ _⟩⟩
  obtain ⟨hd_univ_pos, hd_univ_le⟩ := finrank_psdRangeSub_bounds hNe ⟨⟨0, hm⟩, mem_univ _⟩
  have hle_score : score Finset.univ ≤ score S := hS_score ▸ Finset.le_sup' score huniv_mem
  dsimp only [score] at hle_score; rw [card_univ, Fintype.card_fin] at hle_score
  have hle_r : (m : ℝ) / (Module.finrank ℝ (psdRangeSub B Finset.univ) : ℝ) ≤
      (S.card : ℝ) / (Module.finrank ℝ (psdRangeSub B S) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr hle_score
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hdp : (0 : ℝ) < Module.finrank ℝ (psdRangeSub B S) := by exact_mod_cast hd'_pos
  have hdup : (0 : ℝ) < Module.finrank ℝ (psdRangeSub B Finset.univ) := by
    exact_mod_cast hd_univ_pos
  have h1 : (Module.finrank ℝ (psdRangeSub B S) : ℝ) / S.card ≤
      (Module.finrank ℝ (psdRangeSub B Finset.univ) : ℝ) / m := by
    rw [div_le_div_iff₀ hSpos hmpos]; rw [div_le_div_iff₀ hdup hdp] at hle_r; linarith
  exact h1.trans (div_le_div_of_nonneg_right (by exact_mod_cast hd_univ_le) hmpos.le)

end ExtremalSubspace

section CompressionAndKKT

theorem abs_entry_le_trace_of_posSemidef {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) (i j : Fin n) :
    |X i j| ≤ X.trace := by
  have hd : ∀ k : Fin n, 0 ≤ X k k := fun k => by simpa using hX.diag_nonneg
  have hsymm : X j i = X i j := by simpa using congrFun (congrFun hX.1.eq i) j
  have hq (t : ℝ) : 0 ≤ X i i * t ^ 2 + 2 * X i j * t + X j j := by
    have h0 := hX.dotProduct_mulVec_nonneg (t • Pi.single i 1 + Pi.single j 1)
    have hp (a b : Fin n) : Pi.single a (1 : ℝ) ⬝ᵥ (X *ᵥ Pi.single b 1) = X a b := by
      rw [Matrix.mulVec_single_one, single_dotProduct, one_mul, col_apply]
    simp only [star_trivial, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hp, hsymm] at h0
    linarith
  have hsq : (X i j) ^ 2 ≤ X i i * X j j := by
    by_cases hii : X i i = 0
    · by_cases hij : X i j = 0
      · simp [hii, hij]
      · have h0 := hq (-(X j j + 1) / (2 * X i j))
        rw [hii, zero_mul, zero_add] at h0
        have h2 : 2 * X i j * (-(X j j + 1) / (2 * X i j)) = -(X j j + 1) := by field_simp [hij]
        linarith
    · have h0 := hq (-X i j / X i i)
      have hpos : 0 < X i i := lt_of_le_of_ne (hd i) (Ne.symm hii)
      have := mul_le_mul_of_nonneg_left h0 hpos.le
      field_simp [hii] at this
      linarith
  have hij_le : |X i j| ≤ (X i i + X j j) / 2 := by
    rw [abs_le]
    have h1 : (X i i + X j j) ^ 2 - 4 * (X i j) ^ 2 ≥ 0 := by nlinarith [sq_nonneg (X i i - X j j)]
    constructor <;> nlinarith [hd i, hd j]
  have htr : X i i + X j j ≤ 2 * X.trace := by
    by_cases h : i = j
    · subst h
      have hle : X i i ≤ X.trace := Finset.single_le_sum (fun k _ => hd k) (mem_univ i)
      linarith
    · have hle : X i i + X j j ≤ X.trace := by
        simpa only [Matrix.trace, Matrix.diag_apply] using
          Finset.add_le_sum (fun k _ => hd k) (mem_univ i) (mem_univ j) h
      have htr0 : 0 ≤ X.trace := Finset.sum_nonneg fun k _ => hd k
      linarith
  linarith

private theorem hasDerivAt_det_one_add_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • A).det) A.trace 0 := by
  let term : Equiv.Perm (Fin n) → ℝ → ℝ := fun σ t =>
    ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i + t * A (σ i) i)
  have hdet (t : ℝ) : (1 + t • A).det = ∑ σ : Equiv.Perm (Fin n), term σ t := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [term, Units.smul_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hderiv_id : HasDerivAt (term 1) A.trace 0 := by
    have hprod : term 1 = fun t => ∏ i : Fin n, (1 + t * A i i) := by
      funext t; simp [term, Equiv.Perm.sign_one, Matrix.one_apply]
    rw [hprod]
    have h := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i t => 1 + t * A i i)
      (f' := fun i => A i i) (x := (0 : ℝ)) fun i _ =>
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const (A i i))).congr_deriv (by ring)
    simpa [Matrix.trace] using h
  have hderiv_ne (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1) : HasDerivAt (term σ) 0 0 := by
    obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin n, σ i₁ ≠ i₁ := by
      by_contra hall; push Not at hall; exact hσ (Equiv.Perm.ext hall)
    let p : Fin n → ℝ → ℝ := fun i t => (1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i + t * A (σ i) i
    have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := p)
      (f' := fun i => A (σ i) i) (x := (0 : ℝ)) fun i _ =>
      ((hasDerivAt_const (0 : ℝ) _).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const _)).congr_deriv
        (by ring)
    have hp1 : p i₁ 0 = 0 := by simp [p, Matrix.one_apply, hi₁]
    have hp2 : p (σ i₁) 0 = 0 := by
      simp [p, Matrix.one_apply, show σ (σ i₁) ≠ σ i₁ from fun h => hi₁ (σ.injective h)]
    have hzero : ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, p j 0) * A (σ i) i = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [mul_eq_zero]; left
      by_cases hi : i = i₁
      · exact Finset.prod_eq_zero (mem_erase.mpr ⟨hi ▸ hi₁, mem_univ _⟩) hp2
      · exact Finset.prod_eq_zero (mem_erase.mpr ⟨Ne.symm hi, mem_univ _⟩) hp1
    exact (hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)).congr_deriv
      (by simp only [smul_eq_mul, hzero, mul_zero])
  have hrest : HasDerivAt (fun t => ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)), term σ t)
      0 0 := by
    have h := HasDerivAt.sum (u := Finset.univ.erase (1 : Equiv.Perm (Fin n)))
      (fun σ hσ => hderiv_ne σ (Finset.mem_erase.mp hσ).1)
    have h1 : HasDerivAt (∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)), term σ) 0 0 := by
      simpa only [Finset.sum_const_zero] using h
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t => (Finset.sum_apply t _ term).symm)
  have hsum := hderiv_id.fun_add hrest
  rw [add_zero] at hsum
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [hdet t, ← Finset.add_sum_erase Finset.univ (fun σ => term σ t) (Finset.mem_univ 1)]

theorem hasDerivAt_log_det_add_smul {n : ℕ} {X H : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) :
    HasDerivAt (fun t : ℝ => Real.log (X + t • H).det) (X⁻¹ * H).trace 0 := by
  let A : Matrix (Fin n) (Fin n) ℝ := X⁻¹ * H
  have hdet_mul (t : ℝ) : (X + t • H).det = X.det * (1 + t • A).det := by
    have heq : X + t • H = X * (1 + t • A) := by
      rw [mul_add, mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv X (isUnit_iff_ne_zero.mpr hX.det_pos.ne'), one_mul]
    rw [heq, Matrix.det_mul]
  have hlog1 : HasDerivAt (fun t : ℝ => Real.log (1 + t • A).det) A.trace 0 := by
    simpa [div_one] using (hasDerivAt_det_one_add_smul A).log (by simp)
  have hlogX := (hasDerivAt_const 0 (Real.log X.det)).fun_add hlog1
  rw [zero_add] at hlogX
  refine hlogX.congr_of_eventuallyEq ?_
  have hcont : Continuous fun t : ℝ => (1 + t • A).det := by fun_prop
  filter_upwards [hcont.continuousAt.eventually
    (lt_mem_nhds (by simp : (0 : ℝ) < (1 + (0 : ℝ) • A).det))] with t ht
  rw [hdet_mul t, Real.log_mul hX.det_pos.ne' ht.ne']

theorem sum_range_sub_fin {d' : ℕ} (b : Fin d' → ℝ) (k : Fin d') :
    b k - b ⟨0, Nat.pos_of_ne_zero (Fin.pos k).ne'⟩ =
      ∑ r : Fin (d' - 1), if r.val < k.val then
        b ⟨r.val + 1, by have := r.isLt; omega⟩ - b ⟨r.val, by have := r.isLt; omega⟩ else 0 := by
  have hd' : 1 ≤ d' := Nat.pos_of_ne_zero (Fin.pos k).ne'
  have hk : k.val < d' := k.isLt
  have hsum : ∀ (n : ℕ) (hn : n ≤ d' - 1),
      (∑ r : Fin (d' - 1), if r.val < n then
        b ⟨r.val + 1, by have := r.isLt; omega⟩ - b ⟨r.val, by have := r.isLt; omega⟩ else 0) =
        b ⟨n, by omega⟩ - b ⟨0, hd'⟩ := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hprev := ih (by omega)
      let r₀ : Fin (d' - 1) := ⟨n, by omega⟩
      have hsplit :
          (∑ r : Fin (d' - 1), if r.val < n + 1 then
              b ⟨r.val + 1, by have := r.isLt; omega⟩ - b ⟨r.val, by have := r.isLt; omega⟩
            else 0) -
            (∑ r : Fin (d' - 1), if r.val < n then
              b ⟨r.val + 1, by have := r.isLt; omega⟩ - b ⟨r.val, by have := r.isLt; omega⟩
            else 0) = b ⟨n + 1, by omega⟩ - b ⟨n, by omega⟩ := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r₀]
        · simp [r₀]
        · intro r _ hne
          have hrn : r.val ≠ n := fun h => hne (Fin.ext h)
          by_cases hlt : r.val < n <;> simp [hlt, show r.val < n + 1 ↔ r.val < n by omega]
        · intro h; exact absurd (mem_univ r₀) h
      linarith
  simpa using (hsum k.val (by omega)).symm

private theorem abel_sum_terms_eq {d' m : ℕ} (hd' : 1 ≤ d') (S : Finset (Fin m))
    (b : Fin d' → ℝ) (idx : Fin m → Fin d') :
    ∑ e ∈ S, b (idx e) = S.card * b ⟨0, hd'⟩ +
      ∑ r : Fin (d' - 1), (b ⟨r.val + 1, by omega⟩ - b ⟨r.val, by omega⟩) *
        ((S.filter fun e => r.val < (idx e).val).card : ℝ) ∧
    ∑ j : Fin d', b j = d' * b ⟨0, hd'⟩ +
      ∑ r : Fin (d' - 1), (b ⟨r.val + 1, by omega⟩ - b ⟨r.val, by omega⟩) *
        (d' - (r.val + 1) : ℝ) := by
  have hb0 (k : Fin d') : b k = b ⟨0, hd'⟩ +
      ∑ r : Fin (d' - 1), if r.val < k.val then
        b ⟨r.val + 1, by omega⟩ - b ⟨r.val, by omega⟩ else 0 := by
    have := sum_range_sub_fin b k; linarith
  refine ⟨?_, ?_⟩
  · conv_lhs => arg 2; ext e; rw [hb0 (idx e)]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  · conv_lhs => arg 2; ext j; rw [hb0 j]
    rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun r _ => ?_
    have hcard : (Finset.univ.filter fun j : Fin d' => r.val < j.val).card = d' - (r.val + 1) := by
      have heq : (Finset.univ.filter fun j : Fin d' => r.val < j.val) =
          (Finset.Ico (r.val + 1) d').attach.image
            fun x => ⟨x.val, (Finset.mem_Ico.mp x.property).2⟩ := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists, mem_Ico]
        exact ⟨fun h => ⟨j.val, ⟨h, j.isLt⟩, rfl⟩, fun ⟨v, ⟨hv1, _⟩, heq⟩ => heq ▸ hv1⟩
      rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Nat.card_Ico]
    rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul, mul_comm,
      Nat.cast_sub (by omega : r.val + 1 ≤ d')]
    push_cast; ring

theorem abel_sum_identity {d' m : ℕ} (hd' : 1 ≤ d') (S : Finset (Fin m)) (hS : S.Nonempty)
    (b : Fin d' → ℝ) (idx : Fin m → Fin d') :
    (∑ e ∈ S, b (idx e)) / S.card - (∑ j : Fin d', b j) / d' =
      ∑ r : Fin (d' - 1), (b ⟨r.val + 1, by omega⟩ - b ⟨r.val, by omega⟩) *
        (((r.val + 1 : ℝ) / d') -
          ((S.filter fun e => (idx e).val ≤ r.val).card : ℝ) / S.card) := by
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hdpos : (0 : ℝ) < d' := by exact_mod_cast hd'
  obtain ⟨hL, hR⟩ := abel_sum_terms_eq hd' S b idx
  rw [hL, hR, add_div, add_div, mul_div_cancel_left₀ _ hSpos.ne',
    mul_div_cancel_left₀ _ hdpos.ne', Finset.sum_div, Finset.sum_div,
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 : (d' - (r.val + 1 : ℝ)) / d' = 1 - (r.val + 1 : ℝ) / d' := by
    rw [sub_div, div_self hdpos.ne']
  have hc : (S.filter fun e => r.val < (idx e).val).card +
      (S.filter fun e => (idx e).val ≤ r.val).card = S.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
    congr 1; ext e; simp only [mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left,
      fun h => if hlt : r.val < (idx e).val then Or.inl ⟨h, hlt⟩ else Or.inr ⟨h, by omega⟩⟩
  have hsumc : ((S.filter fun e => r.val < (idx e).val).card : ℝ) =
      S.card - ((S.filter fun e => (idx e).val ≤ r.val).card : ℝ) := by
    have : ((S.filter fun e => r.val < (idx e).val).card : ℝ) +
        ((S.filter fun e => (idx e).val ≤ r.val).card : ℝ) = S.card := by exact_mod_cast hc
    linarith
  rw [mul_div_assoc, mul_div_assoc, ← mul_sub, h1, hsumc, sub_div, div_self hSpos.ne']
  ring

private theorem conj_eq_of_ortho {d d' m : ℕ}
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (hPSD : ∀ e, ((B e).map (Int.cast : ℤ → ℝ)).PosSemidef)
    {S : Finset (Fin m)} {Q : Matrix (Fin d) (Fin d') ℝ}
    (hQproj : ∀ w ∈ psdRangeSub B S, Q *ᵥ (Qᵀ *ᵥ w) = w) (e : Fin m) (he : e ∈ S) :
    (B e).map (Int.cast : ℤ → ℝ) = Q * (Qᵀ * (B e).map Int.cast * Q) * Qᵀ := by
  have hcol (v : Fin d → ℝ) : Q *ᵥ (Qᵀ *ᵥ ((B e).map (Int.cast : ℤ → ℝ) *ᵥ v)) =
      (B e).map (Int.cast : ℤ → ℝ) *ᵥ v :=
    hQproj _ (le_biSup (fun x => LinearMap.range ((B x).map (Int.cast : ℤ → ℝ)).mulVecLin) he
      ⟨v, rfl⟩)
  have hleft : Q * Qᵀ * (B e).map (Int.cast : ℤ → ℝ) = (B e).map (Int.cast : ℤ → ℝ) := by
    ext i j
    calc (Q * Qᵀ * (B e).map (Int.cast : ℤ → ℝ)) i j
        = ((Q * Qᵀ * (B e).map (Int.cast : ℤ → ℝ)) *ᵥ Pi.single j 1) i := by
          rw [Matrix.mulVec_single_one, col_apply]
      _ = (Q *ᵥ (Qᵀ *ᵥ ((B e).map (Int.cast : ℤ → ℝ) *ᵥ Pi.single j 1))) i := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = ((B e).map (Int.cast : ℤ → ℝ) *ᵥ Pi.single j 1) i := congrFun (hcol (Pi.single j 1)) i
      _ = (B e).map (Int.cast : ℤ → ℝ) i j := by rw [Matrix.mulVec_single_one, col_apply]
  have hsymR : ((B e).map (Int.cast : ℤ → ℝ))ᵀ = (B e).map Int.cast := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (hPSD e).isHermitian.eq
  have hright : (B e).map (Int.cast : ℤ → ℝ) * (Q * Qᵀ) = (B e).map (Int.cast : ℤ → ℝ) := by
    have := congrArg Matrix.transpose hleft
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsymR] at this
  calc (B e).map (Int.cast : ℤ → ℝ)
      = (Q * Qᵀ) * ((B e).map Int.cast * (Q * Qᵀ)) := by rw [hright, hleft]
    _ = Q * (Qᵀ * (B e).map Int.cast * Q) * Qᵀ := by simp only [Matrix.mul_assoc]

private theorem sum_conj_posDef_of_ortho {d d' m : ℕ}
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (hPSD : ∀ e, ((B e).map (Int.cast : ℤ → ℝ)).PosSemidef)
    {S : Finset (Fin m)} {Q : Matrix (Fin d) (Fin d') ℝ}
    (hQo : Qᵀ * Q = 1) (hQmem : ∀ v : Fin d' → ℝ, Q *ᵥ v ∈ psdRangeSub B S)
    (hBe_conj : ∀ e ∈ S,
      (B e).map (Int.cast : ℤ → ℝ) = Q * (Qᵀ * (B e).map Int.cast * Q) * Qᵀ)
    (hB'_psd : ∀ e, (Qᵀ * (B e).map (Int.cast : ℤ → ℝ) * Q).PosSemidef) :
    (∑ e ∈ S, Qᵀ * (B e).map (Int.cast : ℤ → ℝ) * Q).PosDef := by
  have hpsdSum : (∑ e ∈ S, Qᵀ * (B e).map (Int.cast : ℤ → ℝ) * Q).PosSemidef :=
    posSemidef_sum S fun e _ => hB'_psd e
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsdSum.isHermitian fun v hv => ?_
  rw [star_trivial, Matrix.sum_mulVec, dotProduct_sum]
  have hnonneg (e : Fin m) : 0 ≤ v ⬝ᵥ ((Qᵀ * (B e).map Int.cast * Q) *ᵥ v) := by
    simpa using (hB'_psd e).dotProduct_mulVec_nonneg v
  refine lt_of_le_of_ne (Finset.sum_nonneg fun e _ => hnonneg e) (Ne.symm fun hsum0 => ?_)
  have heach : ∀ e ∈ S, v ⬝ᵥ ((Qᵀ * (B e).map Int.cast * Q) *ᵥ v) = 0 := fun e he =>
    (Finset.sum_eq_zero_iff_of_nonneg fun e' _ => hnonneg e').mp hsum0 e he
  let dotMap : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w => (Q *ᵥ v) ⬝ᵥ w
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun c x => by simp [dotProduct_smul] }
  have hker : psdRangeSub B S ≤ LinearMap.ker dotMap := by
    refine iSup₂_le fun e he => LinearMap.range_le_iff_comap.mpr (eq_top_iff.mpr fun u _ => ?_)
    rw [Submodule.mem_comap, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    change (Q *ᵥ v) ⬝ᵥ ((B e).map (Int.cast : ℤ → ℝ) *ᵥ u) = 0
    have hBe_zero := (hB'_psd e).dotProduct_mulVec_zero_iff.mp (heach e he)
    have hQtv : Qᵀ *ᵥ (Q *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hQo, one_mulVec]
    have hBv : (B e).map (Int.cast : ℤ → ℝ) *ᵥ (Q *ᵥ v) = 0 :=
      calc (B e).map (Int.cast : ℤ → ℝ) *ᵥ (Q *ᵥ v)
          = (Q * (Qᵀ * (B e).map Int.cast * Q) * Qᵀ) *ᵥ (Q *ᵥ v) :=
            congrArg (· *ᵥ (Q *ᵥ v)) (hBe_conj e he)
        _ = (Q * (Qᵀ * (B e).map Int.cast * Q)) *ᵥ (Qᵀ *ᵥ (Q *ᵥ v)) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = (Q * (Qᵀ * (B e).map Int.cast * Q)) *ᵥ v := by rw [hQtv]
        _ = Q *ᵥ ((Qᵀ * (B e).map Int.cast * Q) *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hBe_zero, Matrix.mulVec_zero]
    have hsym := (hPSD e).isHermitian.star_dotProduct_mulVec_comm u (Q *ᵥ v)
    simp only [star_trivial] at hsym
    rw [← hsym, hBv, dotProduct_zero]
  have hself : (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = 0 := hker (hQmem v)
  have hQv_eq := dotProduct_self_eq_zero.mp hself
  apply hv; rw [← one_mulVec v, ← hQo, ← Matrix.mulVec_mulVec, hQv_eq, Matrix.mulVec_zero]

private theorem submodule_orthonormal_matrix {d : ℕ} (W : Submodule ℝ (Fin d → ℝ)) :
    let d' := Module.finrank ℝ W
    ∃ Q : Matrix (Fin d) (Fin d') ℝ,
      Qᵀ * Q = 1 ∧ (∀ v : Fin d' → ℝ, Q *ᵥ v ∈ W) ∧
      (∀ w ∈ W, Q *ᵥ (Qᵀ *ᵥ w) = w) := by
  intro d'
  let toLpLin : (Fin d → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
  let W_eucl : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := W.map toLpLin.toLinearMap
  let b : OrthonormalBasis (Fin d') ℝ W_eucl :=
    (stdOrthonormalBasis ℝ W_eucl).reindex (finCongr (toLpLin.finrank_map_eq W))
  let Q : Matrix (Fin d) (Fin d') ℝ := Matrix.of fun i j => (b j).val.ofLp i
  have hQo : Qᵀ * Q = 1 := by
    ext j k; rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ i : Fin d, Qᵀ j i * Q i k = inner ℝ (b j).val (b k).val := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp [Q, mul_comm]
    rw [hsum, show inner ℝ (b j).val (b k).val = inner ℝ (b j) (b k) from rfl,
      orthonormal_iff_ite.mp b.orthonormal j k]
  have hQmem : ∀ v : Fin d' → ℝ, Q *ᵥ v ∈ W := fun v => by
    obtain ⟨w, hwW, hweq⟩ := Submodule.mem_map.mp
      (Submodule.sum_mem W_eucl fun j _ => Submodule.smul_mem _ _ (b j).property :
        (∑ j : Fin d', v j • (b j).val) ∈ W_eucl)
    have hEq : Q *ᵥ v = w := by
      have hw' : w = toLpLin.symm (∑ j : Fin d', v j • (b j).val) := by
        simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] using
          congrArg toLpLin.symm hweq
      rw [hw', map_sum]; ext i
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Q, of_apply, mul_comm (v _)]; rfl
    exact hEq ▸ hwW
  have hQproj : ∀ w ∈ W, Q *ᵥ (Qᵀ *ᵥ w) = w := fun w hwW => by
    let wE : W_eucl := ⟨toLpLin w, Submodule.mem_map.mpr ⟨w, hwW, rfl⟩⟩
    have hrepr := congrArg (fun z : W_eucl => toLpLin.symm z.val) (b.sum_repr' wE)
    have hcoord (j : Fin d') : inner ℝ (b j) wE = (Qᵀ *ᵥ w) j := by
      change inner ℝ (b j).val (toLpLin w) = _
      rw [PiLp.inner_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun k _ => by simp [Q, toLpLin, mul_comm]
    simp_rw [hcoord, Submodule.coe_sum, SetLike.val_smul] at hrepr
    have hsum : toLpLin.symm (∑ x : Fin d', (Qᵀ *ᵥ w) x • (b x).val) = Q *ᵥ (Qᵀ *ᵥ w) := by
      rw [map_sum]; ext i
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Q, of_apply, toLpLin]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]; rfl
    exact hsum.symm.trans (hrepr.trans (toLpLin.symm_apply_apply w))
  exact ⟨Q, hQo, hQmem, hQproj⟩

theorem exists_orthonormal_compression {d m : ℕ}
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (hPSD : ∀ e, ((B e).map (Int.cast : ℤ → ℝ)).PosSemidef) (hNe : ∀ e, B e ≠ 0)
    {S : Finset (Fin m)} :
    let W := psdRangeSub B S
    let d' := Module.finrank ℝ W
    ∃ Q : Matrix (Fin d) (Fin d') ℝ,
      Qᵀ * Q = 1 ∧
      (∀ v : Fin d' → ℝ, Q *ᵥ v ∈ W) ∧
      (∀ w ∈ W, Q *ᵥ (Qᵀ *ᵥ w) = w) ∧
      (∀ e ∈ S, (B e).map (Int.cast : ℤ → ℝ) = Q * (Qᵀ * (B e).map Int.cast * Q) * Qᵀ) ∧
      (∀ e, (Qᵀ * (B e).map Int.cast * Q).PosSemidef) ∧
      (∀ e ∈ S, Qᵀ * (B e).map (Int.cast : ℤ → ℝ) * Q ≠ 0) ∧
      (∑ e ∈ S, Qᵀ * (B e).map (Int.cast : ℤ → ℝ) * Q).PosDef := by
  intro W d'
  obtain ⟨Q, hQo, hQmem, hQproj⟩ := submodule_orthonormal_matrix W
  have hBe_conj := conj_eq_of_ortho hPSD hQproj
  have hB'_psd (e : Fin m) : (Qᵀ * (B e).map (Int.cast : ℤ → ℝ) * Q).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      (hPSD e).mul_mul_conjTranspose_same Qᵀ
  have hB'_ne : ∀ e ∈ S, Qᵀ * (B e).map (Int.cast : ℤ → ℝ) * Q ≠ 0 := fun e he h0 => by
    have heq := hBe_conj e he
    rw [h0, Matrix.mul_zero, Matrix.zero_mul] at heq
    apply hNe e; ext i j
    have hij := congrFun (congrFun heq i) j
    rw [Matrix.zero_apply, Matrix.map_apply] at hij
    exact_mod_cast hij
  exact ⟨Q, hQo, hQmem, hQproj, hBe_conj, hB'_psd, hB'_ne,
    sum_conj_posDef_of_ortho hPSD hQo hQmem hBe_conj hB'_psd⟩

open Classical in
/-- Orthonormal subspace compression and balanced KKT witness data for nonzero integer PSD
matrices `B : Fin m → Matrix (Fin d) (Fin d) ℤ`. -/
structure ExtremalPSDData {d m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℤ) where
  /-- Nonempty extremal subset `S ⊆ Fin m` maximizing `|S| / dim W(S)` with minimal `d'`. -/
  S : Finset (Fin m)
  /-- Nonemptiness of `S`. -/
  S_nonempty : S.Nonempty
  /-- Dimension `d' = finrank ℝ W(S) ∈ [1, d]`. -/
  d' : ℕ
  /-- Positivity of `d'`. -/
  d'_pos : 1 ≤ d'
  /-- Exact equality `d' = Module.finrank ℝ (psdRangeSub B S)`. -/
  d'_eq : d' = Module.finrank ℝ (psdRangeSub B S)
  /-- Extremality bound `d' / |S| ≤ d / m`. -/
  stretch_le : (d' : ℝ) / S.card ≤ (d : ℝ) / m
  /-- Orthonormal basis matrix `Q : ℝ^{d × d'}` with columns spanning `W(S)`. -/
  Q : Matrix (Fin d) (Fin d') ℝ
  /-- Orthonormality `Qᵀ * Q = 1`. -/
  Q_ortho : Qᵀ * Q = 1
  /-- Column-space inclusion `Q *ᵥ v ∈ W(S)`. -/
  Q_mem_range : ∀ v : Fin d' → ℝ, Q *ᵥ v ∈ psdRangeSub B S
  /-- Projection identity `Q *ᵥ (Qᵀ *ᵥ w) = w` for `w ∈ W(S)`. -/
  Q_proj_eq : ∀ w ∈ psdRangeSub B S, Q *ᵥ (Qᵀ *ᵥ w) = w
  /-- Compressed matrices `B'_e = Qᵀ * B_e * Q` in `ℝ^{d' × d'}`. -/
  B' : Fin m → Matrix (Fin d') (Fin d') ℝ
  /-- Definition of `B'_e`. -/
  B'_def : ∀ e, B' e = Qᵀ * (B e).map Int.cast * Q
  /-- Exact reconstruction `B_e = Q * B'_e * Qᵀ` for `e ∈ S`. -/
  B_eq_conj : ∀ e ∈ S, (B e).map (Int.cast : ℤ → ℝ) = Q * B' e * Qᵀ
  /-- Each compressed matrix `B'_e` is positive semidefinite. -/
  B'_posSemidef : ∀ e, (B' e).PosSemidef
  /-- For `e ∈ S`, `B'_e ≠ 0`. -/
  B'_ne_zero : ∀ e ∈ S, B' e ≠ 0
  /-- Positive balancing weights `p e` supported on `S`. -/
  p : Fin m → ℝ
  /-- Strict positivity of `p e` for `e ∈ S`. -/
  p_pos : ∀ e ∈ S, 0 < p e
  /-- Vanishing of `p e` outside `S`. -/
  p_zero : ∀ e ∉ S, p e = 0
  /-- Weighted balanced matrix `B* = ∑_{e ∈ S} p_e • B'_e`. -/
  Bstar' : Matrix (Fin d') (Fin d') ℝ
  /-- Formula for `B*`. -/
  Bstar'_eq : Bstar' = ∑ e ∈ S, p e • B' e
  /-- `B*` is positive definite on `ℝ^{d'}`. -/
  Bstar'_posDef : Bstar'.PosDef
  /-- Primal minimizer `X* = (B*)⁻¹` with `det X* = 1`. -/
  Xstar : Matrix (Fin d') (Fin d') ℝ
  /-- `X*` is positive definite. -/
  Xstar_posDef : Xstar.PosDef
  /-- Determinant normalization `det X* = 1`. -/
  Xstar_det : Xstar.det = 1
  /-- Inverse duality `X*⁻¹ = B*`. -/
  Xstar_inv_eq : Xstar⁻¹ = Bstar'
  /-- Objective comparison `∑ log Tr(X* B'_e) ≤ ∑ log Tr(B'_e)`. -/
  obj_le_id : (∑ e ∈ S, Real.log (Xstar * B' e).trace) ≤ ∑ e ∈ S, Real.log (B' e).trace
  /-- Isotropic leverage equality `p_e Tr((B*)⁻¹ B'_e) = d' / |S|`. -/
  leverage_eq : ∀ e ∈ S, p e * (Bstar'⁻¹ * B' e).trace = (d' : ℝ) / S.card
  /-- Extremal subspace gap inequality for proper nonzero subspaces `U < W(S)`. -/
  gap_ineq : ∀ U : Submodule ℝ (Fin d → ℝ), U ≤ psdRangeSub B S →
    0 < Module.finrank ℝ U → Module.finrank ℝ U < d' →
    let S_U := S.filter fun e => LinearMap.range ((B e).map (Int.cast : ℤ → ℝ)).mulVecLin ≤ U
    (1 : ℝ) / (d' * S.card) ≤ (Module.finrank ℝ U : ℝ) / d' - (S_U.card : ℝ) / S.card

attribute [nolint simpNF] ExtremalPSDData.mk.injEq ExtremalPSDData.mk.sizeOf_spec

end CompressionAndKKT

end Cslib.Matrix
