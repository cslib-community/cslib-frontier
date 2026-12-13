/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ExtremalPSDSubspace

import CslibFrontier.Foundations.LinearAlgebra.Matrix.ExtremalPSDKkt
import CslibFrontier.Foundations.LinearAlgebra.Matrix.ExtremalPSDLattice
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Integer PSD Subspace Existence and Weight-Ratio Balance Bound

Proves existence and single-exponential leverage balance for extremal compressed integer PSD data.

## Main results

* `Cslib.Matrix.exists_extremalPSDData`: assembles `ExtremalPSDData B` from subspace
  compression, sublevel compactness, and KKT stationarity (`d' = 1` and `d' ≥ 2`).
* `Cslib.Matrix.extremalPSDData_weight_ratio_le`: proves the single-exponential weight-ratio
  bound `E.p e₁ / E.p e₂ ≤ (d * K₁) ^ (2 * d * m + 3 * d + 3)`.
-/

public section

namespace Cslib.Matrix

open _root_.Matrix Finset
open scoped BigOperators Matrix

section Existence

private noncomputable def extremalPSDData_dim1 {d m : ℕ}
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ} {S : Finset (Fin m)} (hSne : S.Nonempty)
    (hd1 : Module.finrank ℝ (psdRangeSub B S) = 1)
    (hstretch : (Module.finrank ℝ (psdRangeSub B S) : ℝ) / S.card ≤ (d : ℝ) / m)
    {Q : Matrix (Fin d) (Fin (Module.finrank ℝ (psdRangeSub B S))) ℝ}
    (hQo : Qᵀ * Q = 1) (hQmem : ∀ v, Q *ᵥ v ∈ psdRangeSub B S)
    (hQproj : ∀ w ∈ psdRangeSub B S, Q *ᵥ (Qᵀ *ᵥ w) = w)
    (hBe_conj : ∀ e ∈ S, (B e).map (Int.cast : ℤ → ℝ) = Q * (Qᵀ * (B e).map Int.cast * Q) * Qᵀ)
    (hB'_psd : ∀ e, (Qᵀ * (B e).map (Int.cast : ℤ → ℝ) * Q).PosSemidef)
    (hB'_ne : ∀ e ∈ S, Qᵀ * (B e).map (Int.cast : ℤ → ℝ) * Q ≠ 0) :
    ExtremalPSDData B := by
  classical
  let d' := Module.finrank ℝ (psdRangeSub B S)
  let B' : Fin m → Matrix (Fin d') (Fin d') ℝ := fun e => Qᵀ * (B e).map Int.cast * Q
  let p : Fin m → ℝ := fun e => if e ∈ S then ((S.card : ℝ) * (B' e).trace)⁻¹ else 0
  have hmat1 (M : Matrix (Fin d') (Fin d') ℝ) : M = M.trace • (1 : Matrix (Fin d') (Fin d') ℝ) := by
    ext i j; have hij : i = j := Fin.ext (by omega)
    have htr : M.trace = M i i := by
      rw [Matrix.trace, Finset.sum_eq_single i (fun k _ hk => absurd (Fin.ext (by omega)) hk)
        (fun h => absurd (mem_univ i) h)]; rfl
    subst hij; simp [htr]
  have htr_pos (e : Fin m) (he : e ∈ S) : 0 < (B' e).trace := by
    simpa using trace_mul_pos_of_posDef (Matrix.PosDef.one (n := Fin d')) (hB'_psd e)
      (hB'_ne e he)
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  have hBstar_eq : (∑ e ∈ S, p e • B' e) = (1 : Matrix (Fin d') (Fin d') ℝ) := by
    calc ∑ e ∈ S, p e • B' e
        = ∑ _e ∈ S, (S.card : ℝ)⁻¹ • (1 : Matrix (Fin d') (Fin d') ℝ) :=
          Finset.sum_congr rfl fun e he => by
            dsimp only [p]; rw [ite_eq_left he]
            conv_lhs => rhs; rw [hmat1 (B' e)]
            rw [smul_smul]; congr 1
            rw [_root_.mul_inv_rev, mul_comm ((B' e).trace)⁻¹, mul_assoc,
              inv_mul_cancel₀ (htr_pos e he).ne', mul_one]
      _ = (S.card : ℝ) • ((S.card : ℝ)⁻¹ • (1 : Matrix (Fin d') (Fin d') ℝ)) := by
            rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ S.card]
      _ = 1 := by rw [smul_smul, mul_inv_cancel₀ hSpos.ne', one_smul]
  refine ⟨S, hSne, d', by omega, rfl, hstretch, Q, hQo, hQmem, hQproj, B', fun _ => rfl,
    hBe_conj, hB'_psd, hB'_ne, p, fun e he => ?_, fun e he => ite_eq_right he,
    ∑ e ∈ S, p e • B' e, rfl, hBstar_eq ▸ Matrix.PosDef.one, 1, Matrix.PosDef.one, Matrix.det_one,
    inv_one.trans hBstar_eq.symm, le_of_eq (by simp), fun e he => ?_, fun U hU h0 hlt => ?_⟩
  · dsimp only [p]; rw [ite_eq_left he]; exact inv_pos.mpr (mul_pos hSpos (htr_pos e he))
  · rw [hBstar_eq, inv_one, Matrix.one_mul]; dsimp only [p]; rw [ite_eq_left he]
    rw [_root_.mul_inv_rev, mul_comm ((B' e).trace)⁻¹, mul_assoc,
      inv_mul_cancel₀ (htr_pos e he).ne', mul_one, show d' = 1 from hd1, Nat.cast_one, one_div]
  · exact absurd (by omega : False) False.elim

private noncomputable def extremalPSDData_dimGe2 {d m : ℕ}
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ} {S : Finset (Fin m)} (hSne : S.Nonempty)
    (hd2 : 2 ≤ Module.finrank ℝ (psdRangeSub B S))
    (hstretch : (Module.finrank ℝ (psdRangeSub B S) : ℝ) / S.card ≤ (d : ℝ) / m)
    {Q : Matrix (Fin d) (Fin (Module.finrank ℝ (psdRangeSub B S))) ℝ}
    (hQo : Qᵀ * Q = 1) (hQmem : ∀ v, Q *ᵥ v ∈ psdRangeSub B S)
    (hQproj : ∀ w ∈ psdRangeSub B S, Q *ᵥ (Qᵀ *ᵥ w) = w)
    (hBe_conj : ∀ e ∈ S, (B e).map (Int.cast : ℤ → ℝ) = Q * (Qᵀ * (B e).map Int.cast * Q) * Qᵀ)
    (hB'_psd : ∀ e, (Qᵀ * (B e).map (Int.cast : ℤ → ℝ) * Q).PosSemidef)
    (hB'_ne : ∀ e ∈ S, Qᵀ * (B e).map (Int.cast : ℤ → ℝ) * Q ≠ 0)
    (hgap : SubspaceGap B S) : ExtremalPSDData B := by
  classical
  let d' := Module.finrank ℝ (psdRangeSub B S)
  let B' : Fin m → Matrix (Fin d') (Fin d') ℝ := fun e => Qᵀ * (B e).map Int.cast * Q
  let K := {X : Matrix (Fin d') (Fin d') ℝ | X.PosDef ∧ X.det = 1 ∧ objF S B' X ≤ objF S B' 1}
  have hKc := isCompact_sublevel hd2 hSne rfl hQo hQmem hQproj hBe_conj B' (fun _ => rfl)
    hB'_psd hB'_ne hgap
  have h1K : (1 : Matrix (Fin d') (Fin d') ℝ) ∈ K := ⟨Matrix.PosDef.one, Matrix.det_one, le_rfl⟩
  have hFcont : ContinuousOn (objF S B') K :=
    (continuousOn_objF S B' hB'_psd hB'_ne).mono fun _ h => h.1
  let Xstar := Classical.choose (hKc.exists_isMinOn ⟨1, h1K⟩ hFcont)
  have hXspec := Classical.choose_spec (hKc.exists_isMinOn ⟨1, h1K⟩ hFcont)
  have hXK : Xstar ∈ K := hXspec.1
  have hXmin : ∀ X, X.PosDef → X.det = 1 → objF S B' Xstar ≤ objF S B' X := fun X hXpd hXdet => by
    by_cases hle : objF S B' X ≤ objF S B' 1
    · exact hXspec.2 ⟨hXpd, hXdet, hle⟩
    · exact hXK.2.2.trans (lt_of_not_ge hle).le
  have hkkt := kkt_stationarity S hSne B' hB'_psd hB'_ne Xstar hXK.1 hXK.2.1 hXmin
  let p : Fin m → ℝ := fun e => if e ∈ S then (d' : ℝ) / (S.card * (Xstar * B' e).trace) else 0
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  have hdpos : (0 : ℝ) < d' := by exact_mod_cast (by omega : 0 < d')
  have hBstar_eq : (∑ e ∈ S, p e • B' e) = Xstar⁻¹ := by
    calc ∑ e ∈ S, p e • B' e
        = (d' : ℝ) • ((S.card : ℝ)⁻¹ • ∑ e ∈ S, ((Xstar * B' e).trace)⁻¹ • B' e) := by
          rw [Finset.smul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun e he => by
            dsimp only [p]; rw [ite_eq_left he, smul_smul, smul_smul]; congr 1
            rw [div_eq_mul_inv, _root_.mul_inv_rev, mul_comm ((Xstar * B' e).trace)⁻¹, mul_assoc]
      _ = (d' : ℝ) • ((d' : ℝ)⁻¹ • Xstar⁻¹) := congrArg ((d' : ℝ) • ·) hkkt
      _ = Xstar⁻¹ := by rw [smul_smul, mul_inv_cancel₀ hdpos.ne', one_smul]
  have hinv_inv : (∑ e ∈ S, p e • B' e)⁻¹ = Xstar := by
    rw [hBstar_eq]
    let _ : Invertible Xstar := invertibleOfIsUnitDet Xstar (isUnit_iff_ne_zero.mpr (by
      rw [hXK.2.1]; exact one_ne_zero))
    exact Matrix.inv_inv_of_invertible Xstar
  have hobj_le : (∑ e ∈ S, Real.log (Xstar * B' e).trace) ≤ ∑ e ∈ S, Real.log (B' e).trace := by
    have h := hXK.2.2; simp only [objF, Matrix.one_mul] at h
    exact (div_le_div_iff_of_pos_right hSpos).mp h
  refine ⟨S, hSne, d', by omega, rfl, hstretch, Q, hQo, hQmem, hQproj, B', fun _ => rfl,
    hBe_conj, hB'_psd, hB'_ne, p, fun e he => ?_, fun e he => ite_eq_right he,
    ∑ e ∈ S, p e • B' e, rfl, hBstar_eq ▸ hXK.1.inv, Xstar, hXK.1, hXK.2.1,
    hBstar_eq.symm, hobj_le, fun e he => ?_, fun U hU h0 hlt => hgap U hU h0 hlt⟩
  · have htr := trace_mul_pos_of_posDef hXK.1 (hB'_psd e) (hB'_ne e he)
    dsimp only [p]; rw [ite_eq_left he]; exact div_pos hdpos (mul_pos hSpos htr)
  · rw [hinv_inv]; dsimp only [p]; rw [ite_eq_left he]
    have htr := (trace_mul_pos_of_posDef hXK.1 (hB'_psd e) (hB'_ne e he)).ne'
    rw [div_eq_mul_inv, _root_.mul_inv_rev, mul_comm ((Xstar * B' e).trace)⁻¹, mul_assoc,
      mul_assoc, mul_comm (S.card : ℝ)⁻¹, ← mul_assoc, inv_mul_cancel₀ htr, mul_one,
      ← div_eq_mul_inv]

/-- Existence of `ExtremalPSDData B` for any nonempty family of nonzero integer PSD matrices. -/
theorem exists_extremalPSDData {d m : ℕ} (hm : 1 ≤ m)
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (hPSD : ∀ e, ((B e).map (Int.cast : ℤ → ℝ)).PosSemidef) (hNe : ∀ e, B e ≠ 0) :
    Nonempty (ExtremalPSDData B) := by
  obtain ⟨S, hSne, hstretch, hgap⟩ := exists_extremal_subset_gap hm hNe
  have hd'_pos : 1 ≤ Module.finrank ℝ (psdRangeSub B S) := by
    obtain ⟨e₀, he₀⟩ := hSne
    have hnz : ∃ i k, B e₀ i k ≠ 0 := by
      by_contra h0; push Not at h0; exact hNe e₀ (Matrix.ext h0)
    obtain ⟨i, k, hik⟩ := hnz
    let w := (B e₀).map (Int.cast : ℤ → ℝ) *ᵥ Pi.single k 1
    have hne : w ≠ 0 := fun h0 => hik (by
      have hi := congrFun h0 i
      dsimp only [w] at hi; rw [Matrix.mulVec_single_one] at hi
      simpa [Matrix.map_apply] using hi)
    have hmem : Submodule.span ℝ {w} ≤ psdRangeSub B S := Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (Submodule.mem_iSup_of_mem e₀
        (Submodule.mem_iSup_of_mem he₀ ⟨Pi.single k 1, rfl⟩)))
    exact (finrank_span_singleton (K := ℝ) hne).symm ▸ Submodule.finrank_mono hmem
  obtain ⟨Q, hQo, hQmem, hQproj, hBe_conj, hB'_psd, hB'_ne, _⟩ :=
    exists_orthonormal_compression hPSD hNe (S := S)
  rcases eq_or_lt_of_le hd'_pos with hd1 | hd2
  · exact ⟨extremalPSDData_dim1 hSne hd1.symm hstretch hQo hQmem hQproj hBe_conj hB'_psd hB'_ne⟩
  · exact ⟨extremalPSDData_dimGe2 hSne hd2 hstretch hQo hQmem hQproj hBe_conj hB'_psd hB'_ne hgap⟩

end Existence

section RatioBound

open Classical in
private noncomputable def subPrefix {d m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (E : ExtremalPSDData B) (g : Fin E.d' → (Fin d → ℤ)) (r : ℕ) : Submodule ℝ (Fin d → ℝ) :=
  Submodule.span ℝ (Set.range fun t : Fin r =>
    if h : t.val < E.d' then (fun i => (g ⟨t.val, h⟩ i : ℝ)) else 0)

private theorem subPrefix_finrank {d m : ℕ} {B : Fin m → Matrix (Fin d) (Fin d) ℤ}
    (E : ExtremalPSDData B) (g : Fin E.d' → (Fin d → ℤ))
    (hgLI : LinearIndependent ℝ (fun j : Fin E.d' => (fun i => (g j i : ℝ))))
    {r : ℕ} (hr : r ≤ E.d') :
    Module.finrank ℝ (subPrefix E g r) = r := by
  have heq :
      (fun t : Fin r => if h : t.val < E.d' then (fun i => (g ⟨t.val, h⟩ i : ℝ)) else 0) =
      (fun j : Fin E.d' => (fun i => (g j i : ℝ))) ∘
        fun t : Fin r => ⟨t.val, t.isLt.trans_le hr⟩ := by
    ext t i; dsimp only [Function.comp_apply]
    simp only [t.isLt.trans_le hr, ↓reduceDIte]
  rw [subPrefix, heq, finrank_span_eq_card (hgLI.comp _ fun a b h =>
    Fin.ext (by simpa using congrArg Fin.val h)), Fintype.card_fin]

private theorem xNormSq_col_le_trace {d m K₁ : ℕ}
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ} (E : ExtremalPSDData B) {e : Fin m} (he : e ∈ E.S)
    (hK : ∀ i j, |B e i j| ≤ K₁) (k : Fin d) :
    xNormSq E ((B e).map (Int.cast : ℤ → ℝ) *ᵥ Pi.single k 1) ≤
      (d * K₁ : ℝ) * (E.Xstar * E.B' e).trace := by
  have hsum_le : xNormSq E ((B e).map (Int.cast : ℤ → ℝ) *ᵥ Pi.single k 1) ≤
      (E.Xstar * (E.B' e * E.B' e)).trace := by
    rw [← sum_xNormSq_col_eq E he]
    exact Finset.single_le_sum (fun j _ => xNormSq_nonneg E
      ((B e).map (Int.cast : ℤ → ℝ) *ᵥ Pi.single j 1)) (mem_univ k)
  have hBtr : (E.B' e).trace ≤ (d * K₁ : ℝ) := by
    have htr : (E.B' e).trace = ((B e).map (Int.cast : ℤ → ℝ)).trace := by
      calc (E.B' e).trace = (E.B' e * (E.Qᵀ * E.Q)).trace := by rw [E.Q_ortho, Matrix.mul_one]
        _ = (E.Q * (E.B' e * E.Qᵀ)).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (E.B' e * E.Qᵀ) E.Q]
        _ = ((B e).map (Int.cast : ℤ → ℝ)).trace := by rw [← Matrix.mul_assoc, ← E.B_eq_conj e he]
    rw [htr]
    exact (Finset.sum_le_sum fun i _ => (abs_le.mp (by
      simpa using (Int.cast_le (R := ℝ)).mpr (hK i i))).2).trans_eq (by simp)
  have hpsd_diff : ((d * K₁ : ℝ) • E.B' e - E.B' e * E.B' e).PosSemidef := by
    rw [show (d * K₁ : ℝ) • E.B' e - E.B' e * E.B' e =
        ((d * K₁ : ℝ) - (E.B' e).trace) • E.B' e + ((E.B' e).trace • E.B' e - E.B' e * E.B' e) by
      rw [sub_smul]; abel]
    exact ((E.B'_posSemidef e).smul (sub_nonneg.mpr hBtr)).add
      (sq_le_trace_smul_of_posSemidef (E.B'_posSemidef e))
  have htr_ge := E.Xstar_posDef.posSemidef.trace_mul_nonneg hpsd_diff
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at htr_ge
  linarith

private theorem exists_min_greedy_idx {d m K₁ : ℕ}
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ} (E : ExtremalPSDData B)
    (g : Fin E.d' → (Fin d → ℤ)) (hgG : ∀ j, g j ∈ gsetOf E)
    (hgLI : LinearIndependent ℝ (fun j : Fin E.d' => (fun i => (g j i : ℝ))))
    (hgMin : ∀ (j : Fin E.d') (w : Fin d → ℤ), w ∈ gsetOf E →
      (fun i => (w i : ℝ)) ∉ Submodule.span ℝ (Set.range fun t : Fin j.val =>
        (fun i => (g ⟨t.val, t.isLt.trans j.isLt⟩ i : ℝ))) →
      xNormSq E (fun i => (g j i : ℝ)) ≤ xNormSq E (fun i => (w i : ℝ)))
    (hK : ∀ e ∈ E.S, ∀ i j, |B e i j| ≤ K₁) :
    ∃ idx : Fin m → Fin E.d',
      (∀ e ∈ E.S, ∀ r : Fin (E.d' - 1), (idx e).val ≤ r.val ↔
        LinearMap.range ((B e).map (Int.cast : ℤ → ℝ)).mulVecLin ≤ subPrefix E g (r.val + 1)) ∧
      (∀ e ∈ E.S, xNormSq E (fun i => (g (idx e) i : ℝ)) ≤
        (d * K₁ : ℝ) * (E.Xstar * E.B' e).trace) := by
  classical
  have hfull : subPrefix E g E.d' = psdRangeSub B E.S := by
    rw [subPrefix, show (fun t : Fin E.d' => if h : t.val < E.d' then
        (fun i => (g ⟨t.val, h⟩ i : ℝ)) else 0) = fun t i => (g t i : ℝ) from by
      ext t i; simp [t.isLt]]
    exact Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j =>
      (gset_span_eq E).1 (g j) (hgG j)))
      (by rw [finrank_span_eq_card hgLI, Fintype.card_fin, E.d'_eq])
  let P_e (e : Fin m) := Finset.univ.filter fun j : Fin E.d' =>
    LinearMap.range ((B e).map (Int.cast : ℤ → ℝ)).mulVecLin ≤ subPrefix E g (j.val + 1)
  have hPe (e : Fin m) (he : e ∈ E.S) : (P_e e).Nonempty := ⟨⟨E.d' - 1, Nat.sub_lt E.d'_pos
    Nat.one_pos⟩, mem_filter.mpr ⟨mem_univ _, by
      rw [show (E.d' - 1) + 1 = E.d' from Nat.sub_add_cancel E.d'_pos, hfull]
      exact le_biSup (fun x => LinearMap.range ((B x).map (Int.cast : ℤ → ℝ)).mulVecLin) he⟩⟩
  let idx (e : Fin m) : Fin E.d' := if he : e ∈ E.S then (P_e e).min' (hPe e he) else ⟨0, E.d'_pos⟩
  have hsub_mono {a b : ℕ} (hab : a ≤ b) : subPrefix E g a ≤ subPrefix E g b :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun t =>
      Submodule.subset_span ⟨⟨t.val, t.isLt.trans_le hab⟩, rfl⟩)
  refine ⟨idx, fun e he r => ?_, fun e he => ?_⟩
  · have hidx : idx e = (P_e e).min' (hPe e he) := dite_eq_left he
    exact ⟨fun hle => (mem_filter.mp ((P_e e).min'_mem (hPe e he))).2.trans
      (hsub_mono (by rw [← hidx]; exact Nat.succ_le_succ hle)), fun hle => by
      have hm := Finset.min'_le (P_e e) ⟨r.val, by omega⟩ (mem_filter.mpr ⟨mem_univ _, hle⟩)
      rw [← hidx] at hm; exact Fin.mk_le_mk.mp hm⟩
  · have hnot : ¬ LinearMap.range ((B e).map (Int.cast : ℤ → ℝ)).mulVecLin ≤
        subPrefix E g (idx e).val := by
      by_cases h0 : (idx e).val = 0
      · rw [h0, show subPrefix E g 0 = ⊥ from eq_bot_iff.mpr (Submodule.span_le.mpr
          (Set.range_subset_iff.mpr fun t => Fin.elim0 t))]; intro hle
        exact E.B'_ne_zero e he (by
          rw [E.B'_def, show B e = 0 from Matrix.ext fun i k => by
            simpa [Matrix.mulVec_single_one] using congrFun ((Submodule.mem_bot ℝ).mp
              (hle ⟨Pi.single k 1, rfl⟩)) i]; ext; simp)
      · have hidx : idx e = (P_e e).min' (hPe e he) := dite_eq_left he
        have hm : (⟨(idx e).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (idx e).isLt⟩ :
            Fin E.d') ∉ P_e e := fun h => by
          have hm_le := Finset.min'_le _ _ h; rw [← hidx] at hm_le
          have hm_val : (idx e).val ≤ (idx e).val - 1 := Fin.mk_le_mk.mp hm_le; omega
        simpa only [P_e, mem_filter, mem_univ, true_and, show (idx e).val - 1 + 1 = (idx e).val by
          omega] using hm
    obtain ⟨k, hk⟩ : ∃ k : Fin d, (B e).map (Int.cast : ℤ → ℝ) *ᵥ Pi.single k 1 ∉
        subPrefix E g (idx e).val := by
      by_contra hall; push Not at hall; refine hnot ?_; rintro y ⟨x, rfl⟩
      rw [Matrix.mulVecLin_apply, show x = ∑ k, x k • Pi.single k (1 : ℝ) from by
        ext i; simp [Finset.sum_apply, Pi.single_apply], Matrix.mulVec_sum]
      exact Submodule.sum_mem _ fun k _ => by
        rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ (hall k)
    let w : Fin d → ℤ := fun i => B e i k
    have hweq : (fun i => (w i : ℝ)) = (B e).map (Int.cast : ℤ → ℝ) *ᵥ Pi.single k 1 := by
      ext i; rw [Matrix.mulVec_single_one]; simp [w, Matrix.map_apply]
    have hwG : w ∈ gsetOf E := mem_filter.mpr ⟨mem_image.mpr
      ⟨(e, k), mem_product.mpr ⟨he, mem_univ k⟩, rfl⟩, fun hw0 => hk (by
        rw [← hweq, hw0]; simp only [Pi.zero_apply, Int.cast_zero]; exact Submodule.zero_mem _)⟩
    have hsp : Submodule.span ℝ (Set.range fun t : Fin (idx e).val =>
        (fun i => (g ⟨t.val, t.isLt.trans (idx e).isLt⟩ i : ℝ))) = subPrefix E g (idx e).val :=
      congrArg (Submodule.span ℝ) <| Set.ext fun _ =>
        ⟨fun ⟨t, ht⟩ => ⟨t, by simpa [t.isLt.trans (idx e).isLt] using ht⟩,
          fun ⟨t, ht⟩ => ⟨t, by simpa [t.isLt.trans (idx e).isLt] using ht⟩⟩
    exact (hgMin (idx e) w hwG (by rw [hsp, hweq]; exact hk)).trans
      (hweq ▸ xNormSq_col_le_trace E he (hK e he) k)

private theorem greedy_avg_log_le {d m K₁ : ℕ}
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ} (E : ExtremalPSDData B)
    (b : Fin E.d' → ℝ) (idx : Fin m → Fin E.d')
    (hidx_le : ∀ e ∈ E.S, b (idx e) ≤ Real.log (E.Xstar * E.B' e).trace + Real.log (d * K₁ : ℝ))
    (hK : ∀ e ∈ E.S, ∀ i j, |B e i j| ≤ K₁) :
    (∑ e ∈ E.S, b (idx e)) / E.S.card ≤ 2 * Real.log (d * K₁ : ℝ) := by
  have hBtr_le (e : Fin m) (he : e ∈ E.S) : (E.B' e).trace ≤ (d * K₁ : ℝ) := by
    have htr : (E.B' e).trace = ((B e).map (Int.cast : ℤ → ℝ)).trace := by
      calc (E.B' e).trace = (E.B' e * (E.Qᵀ * E.Q)).trace := by rw [E.Q_ortho, Matrix.mul_one]
        _ = ((B e).map (Int.cast : ℤ → ℝ)).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (E.B' e * E.Qᵀ) E.Q,
              ← Matrix.mul_assoc, ← E.B_eq_conj e he]
    rw [htr]
    exact (Finset.sum_le_sum fun i _ => (abs_le.mp (by
      simpa using (Int.cast_le (R := ℝ)).mpr (hK e he i i))).2).trans_eq (by simp)
  have hSpos : (0 : ℝ) < E.S.card := by exact_mod_cast E.S_nonempty.card_pos
  have h1 : ∑ e ∈ E.S, b (idx e) ≤
      (∑ e ∈ E.S, Real.log (E.Xstar * E.B' e).trace) + E.S.card * Real.log (d * K₁ : ℝ) := by
    simpa [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum hidx_le
  have h2 : ∑ e ∈ E.S, Real.log (E.B' e).trace ≤ E.S.card * Real.log (d * K₁ : ℝ) :=
    (Finset.sum_le_sum fun e he => Real.log_le_log
      (lt_of_le_of_ne (E.B'_posSemidef e).trace_nonneg
        fun h => E.B'_ne_zero e he ((E.B'_posSemidef e).trace_eq_zero_iff.mp h.symm))
      (hBtr_le e he)).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  have h3 : (∑ e ∈ E.S, b (idx e)) / E.S.card ≤
      ((∑ e ∈ E.S, Real.log (E.B' e).trace) + E.S.card * Real.log (d * K₁ : ℝ)) / E.S.card :=
    div_le_div_of_nonneg_right (h1.trans (add_le_add E.obj_le_id le_rfl)) hSpos.le
  exact h3.trans ((div_le_iff₀ hSpos).mpr (by linarith))

open Classical in
private theorem greedy_abel_step {d m : ℕ}
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ} (E : ExtremalPSDData B)
    (g : Fin E.d' → (Fin d → ℤ)) (hgG : ∀ j, g j ∈ gsetOf E)
    (hgLI : LinearIndependent ℝ (fun j : Fin E.d' => (fun i => (g j i : ℝ))))
    (b : Fin E.d' → ℝ) (hb_mono : Monotone b) (idx : Fin m → Fin E.d')
    (hidx_iff : ∀ e ∈ E.S, ∀ r : Fin (E.d' - 1), (idx e).val ≤ r.val ↔
      LinearMap.range ((B e).map (Int.cast : ℤ → ℝ)).mulVecLin ≤ subPrefix E g (r.val + 1))
    (r : Fin (E.d' - 1)) :
    (b ⟨r.val + 1, Nat.add_lt_of_lt_sub r.isLt⟩ -
      b ⟨r.val, Nat.lt_of_lt_pred r.isLt⟩) / (E.d' * E.S.card) ≤
      (b ⟨r.val + 1, Nat.add_lt_of_lt_sub r.isLt⟩ -
        b ⟨r.val, Nat.lt_of_lt_pred r.isLt⟩) *
        (((r.val + 1 : ℝ) / E.d') -
          ((E.S.filter fun e => (idx e).val ≤ r.val).card : ℝ) / E.S.card) := by
  let U := subPrefix E g (r.val + 1)
  have hUle : U ≤ psdRangeSub B E.S := Submodule.span_le.mpr (Set.range_subset_iff.mpr fun t => by
    split_ifs with h
    · exact (gset_span_eq E).1 (g ⟨t.val, h⟩) (hgG _)
    · exact Submodule.zero_mem _)
  have hUdim : Module.finrank ℝ U = r.val + 1 :=
    subPrefix_finrank E g hgLI (Nat.le_of_lt (Nat.add_lt_of_lt_sub r.isLt))
  have hgap := E.gap_ineq U hUle (by rw [hUdim]; exact Nat.succ_pos _)
    (by rw [hUdim]; exact Nat.add_lt_of_lt_sub r.isLt)
  rw [hUdim, Nat.cast_add, Nat.cast_one] at hgap
  have hS_eq : (E.S.filter fun e => (idx e).val ≤ r.val) =
      E.S.filter fun e => LinearMap.range ((B e).map (Int.cast : ℤ → ℝ)).mulVecLin ≤ U := by
    ext e; simp only [mem_filter]
    exact ⟨fun ⟨he, hle⟩ => ⟨he, (hidx_iff e he r).mp hle⟩,
      fun ⟨he, hle⟩ => ⟨he, (hidx_iff e he r).mpr hle⟩⟩
  rw [hS_eq, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr (hb_mono (Fin.mk_le_mk.mpr (Nat.le_succ _))))

private theorem greedy_balance_gap {d m K₁ : ℕ} (hd : 1 ≤ d) (hK₁ : 1 ≤ K₁)
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ} (E : ExtremalPSDData B)
    (g : Fin E.d' → (Fin d → ℤ)) (hgG : ∀ j, g j ∈ gsetOf E)
    (hgLI : LinearIndependent ℝ (fun j : Fin E.d' => (fun i => (g j i : ℝ))))
    (hgMono : Monotone fun j => xNormSq E fun i => (g j i : ℝ))
    (hgMin : ∀ (j : Fin E.d') (w : Fin d → ℤ), w ∈ gsetOf E →
      (fun i => (w i : ℝ)) ∉ Submodule.span ℝ (Set.range fun t : Fin j.val =>
        (fun i => (g ⟨t.val, t.isLt.trans j.isLt⟩ i : ℝ))) →
      xNormSq E (fun i => (g j i : ℝ)) ≤ xNormSq E (fun i => (w i : ℝ)))
    (hK : ∀ e ∈ E.S, ∀ i j, |B e i j| ≤ K₁) :
    xNormSq E (fun i => (g ⟨E.d' - 1, Nat.sub_lt E.d'_pos Nat.one_pos⟩ i : ℝ)) /
      xNormSq E (fun i => (g ⟨0, E.d'_pos⟩ i : ℝ)) ≤ (d * K₁ : ℝ) ^ (2 * d * m) ∧
    ∀ e ∈ E.S, xNormSq E (fun i => (g ⟨0, E.d'_pos⟩ i : ℝ)) ≤
      (d * K₁ : ℝ) * (E.Xstar * E.B' e).trace := by
  classical
  have : NeZero E.d' := ⟨Nat.ne_of_gt E.d'_pos⟩
  obtain ⟨idx, hidx_iff, hidx_tr⟩ := exists_min_greedy_idx E g hgG hgLI hgMin hK
  have hxpos (j : Fin E.d') : 0 < xNormSq E (fun i => (g j i : ℝ)) :=
    xNormSq_pos E ((gset_span_eq E).1 (g j) (hgG j)) (fun h0 => hgLI.ne_zero j (by simpa using h0))
  refine ⟨?_, fun e he => (hgMono (Fin.zero_le (idx e))).trans (hidx_tr e he)⟩
  have hdK1 : (1 : ℝ) ≤ d * K₁ := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have : (1 : ℝ) ≤ K₁ := by exact_mod_cast hK₁
    nlinarith
  by_cases hd1 : E.d' = 1
  · have heq : (⟨E.d' - 1, Nat.sub_lt E.d'_pos Nat.one_pos⟩ : Fin E.d') = ⟨0, E.d'_pos⟩ :=
      Fin.ext (by omega)
    rw [heq, div_self (hxpos _).ne']; exact one_le_pow₀ hdK1
  have hd2 : 2 ≤ E.d' := by have := E.d'_pos; omega
  let b : Fin E.d' → ℝ := fun j => Real.log (xNormSq E fun i => (g j i : ℝ))
  have hb_mono : Monotone b := fun i j hij => Real.log_le_log (hxpos i) (hgMono hij)
  have havg_le := greedy_avg_log_le E b idx (fun e he => by
    have htr :=
      trace_mul_pos_of_posDef E.Xstar_posDef (E.B'_posSemidef e) (E.B'_ne_zero e he)
    rw [add_comm, ← Real.log_mul (by positivity) htr.ne']
    exact Real.log_le_log (hxpos _) (hidx_tr e he)) hK
  have hsum_j : 0 ≤ (∑ j : Fin E.d', b j) / E.d' := div_nonneg
    (sum_log_xNormSq_nonneg E g (fun j => (gset_span_eq E).1 (g j) (hgG j)) hgLI)
    (Nat.cast_nonneg _)
  have htele : (∑ r : Fin (E.d' - 1), (b ⟨r.val + 1, by omega⟩ - b ⟨r.val, by omega⟩)) =
      b ⟨E.d' - 1, Nat.sub_lt E.d'_pos Nat.one_pos⟩ - b ⟨0, E.d'_pos⟩ := by
    have h1 : (∑ r : Fin (E.d' - 1), (b ⟨r.val + 1, by omega⟩ - b ⟨r.val, by omega⟩)) =
        ∑ r : Fin (E.d' - 1), if r.val < E.d' - 1 then
          b ⟨r.val + 1, by omega⟩ - b ⟨r.val, by omega⟩ else 0 :=
      Finset.sum_congr rfl fun r _ => by simp [r.isLt]
    rw [h1, ← sum_range_sub_fin b ⟨E.d' - 1, Nat.sub_lt E.d'_pos Nat.one_pos⟩]
  have hdiff_le : b ⟨E.d' - 1, Nat.sub_lt E.d'_pos Nat.one_pos⟩ - b ⟨0, E.d'_pos⟩ ≤
      (2 * d * m : ℕ) * Real.log (d * K₁ : ℝ) := by
    have hds_pos : (0 : ℝ) < (E.d' : ℝ) * E.S.card := mul_pos (by exact_mod_cast E.d'_pos)
      (by exact_mod_cast E.S_nonempty.card_pos)
    have hstep1 : (b ⟨E.d' - 1, Nat.sub_lt E.d'_pos Nat.one_pos⟩ - b ⟨0, E.d'_pos⟩) /
        (E.d' * E.S.card) ≤ 2 * Real.log (d * K₁ : ℝ) := by
      rw [← htele, Finset.sum_div]
      exact (Finset.sum_le_sum fun r _ =>
        greedy_abel_step E g hgG hgLI b hb_mono idx hidx_iff r).trans
        (by rw [← abel_sum_identity E.d'_pos E.S E.S_nonempty b idx]; linarith)
    have hds_le : (E.d' : ℝ) * E.S.card ≤ (d * m : ℝ) := mul_le_mul
      (by exact_mod_cast E.d'_eq ▸ (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))
      (by exact_mod_cast (Finset.card_le_univ E.S).trans_eq (Fintype.card_fin m))
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h1 := (div_le_iff₀ hds_pos).mp hstep1
    have h2 :
        2 * Real.log (d * K₁ : ℝ) * (E.d' * E.S.card) ≤ 2 * Real.log (d * K₁ : ℝ) * (d * m) :=
      mul_le_mul_of_nonneg_left hds_le (mul_nonneg (by positivity) (Real.log_nonneg hdK1))
    refine h1.trans (h2.trans_eq (by push_cast; ring))
  have hexp := Real.exp_le_exp.mpr hdiff_le
  rw [Real.exp_sub, Real.exp_log (hxpos _), Real.exp_log (hxpos _), Real.exp_natCast_mul,
    Real.exp_log (by linarith)] at hexp
  exact hexp

private theorem tr_upper_bound {d m K₁ : ℕ}
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ} (E : ExtremalPSDData B)
    {g : Fin E.d' → (Fin d → ℤ)} (hgG : ∀ j, g j ∈ gsetOf E)
    (hgLI : LinearIndependent ℝ (fun j : Fin E.d' => (fun i => (g j i : ℝ))))
    (hgMono : Monotone fun j => xNormSq E fun i => (g j i : ℝ))
    (hK : ∀ e ∈ E.S, ∀ i j, |B e i j| ≤ K₁)
    (hKB : ∀ u ∈ gsetOf E, ∀ i, |u i| ≤ K₁) {e₂ : Fin m} (he₂ : e₂ ∈ E.S) :
    (E.Xstar * E.B' e₂).trace ≤
      (d * K₁ : ℝ) ^ (d - 1) * (d : ℝ) * (E.d' : ℝ) ^ 2 * ((E.d' : ℝ) * (K₁ : ℝ) ^ 2) ^ E.d' *
        xNormSq E (fun i => (g ⟨E.d' - 1, Nat.sub_lt E.d'_pos Nat.one_pos⟩ i : ℝ)) := by
  have hB2_psd : ((B e₂).map (Int.cast : ℤ → ℝ)).PosSemidef := by
    rw [E.B_eq_conj e₂ he₂]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      (E.B'_posSemidef e₂).mul_mul_conjTranspose_same E.Q
  have hsq_psd : ((d * K₁ : ℝ) ^ (d - 1) • (E.B' e₂ * E.B' e₂) - E.B' e₂).PosSemidef := by
    have hconj := (posSemidef_le_pow_sq_of_int hB2_psd
      (hK e₂ he₂)).mul_mul_conjTranspose_same E.Qᵀ
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at hconj
    have heqSq : E.Qᵀ * ((B e₂).map (Int.cast : ℤ → ℝ) * (B e₂).map Int.cast) * E.Q =
        E.B' e₂ * E.B' e₂ := by
      rw [E.B_eq_conj e₂ he₂]
      calc E.Qᵀ * (E.Q * E.B' e₂ * E.Qᵀ * (E.Q * E.B' e₂ * E.Qᵀ)) * E.Q
          = (E.Qᵀ * E.Q) * (E.B' e₂ * ((E.Qᵀ * E.Q) * (E.B' e₂ * (E.Qᵀ * E.Q)))) := by
            simp only [Matrix.mul_assoc]
        _ = E.B' e₂ * E.B' e₂ := by simp only [E.Q_ortho, Matrix.one_mul, Matrix.mul_one]
    have hfinal : E.Qᵀ * ((d * K₁ : ℝ) ^ (d - 1) •
        ((B e₂).map (Int.cast : ℤ → ℝ) * (B e₂).map Int.cast) -
        (B e₂).map (Int.cast : ℤ → ℝ)) * E.Q =
        (d * K₁ : ℝ) ^ (d - 1) • (E.B' e₂ * E.B' e₂) - E.B' e₂ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← E.B'_def e₂, heqSq]
    exact hfinal ▸ by simpa [Matrix.mul_assoc] using hconj
  have h1 := E.Xstar_posDef.posSemidef.trace_mul_nonneg hsq_psd
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    ← sum_xNormSq_col_eq E he₂] at h1
  have hcol (k : Fin d) : xNormSq E ((B e₂).map (Int.cast : ℤ → ℝ) *ᵥ Pi.single k 1) ≤
      (E.d' : ℝ) ^ 2 * ((E.d' : ℝ) * (K₁ : ℝ) ^ 2) ^ E.d' *
        xNormSq E (fun i => (g ⟨E.d' - 1, Nat.sub_lt E.d'_pos Nat.one_pos⟩ i : ℝ)) := by
    let w : Fin d → ℤ := fun i => B e₂ i k
    have hw : (fun i => (w i : ℝ)) = (B e₂).map (Int.cast : ℤ → ℝ) *ᵥ Pi.single k 1 := by
      ext i; rw [Matrix.mulVec_single_one]; simp [w, Matrix.map_apply]
    rw [← hw]; by_cases hw0 : w = 0
    · rw [hw0]; simp only [Pi.zero_apply, Int.cast_zero]
      have hz : xNormSq E (fun _ : Fin d => (0 : ℝ)) = 0 := by
        simp [xNormSq, show (fun _ : Fin d => (0 : ℝ)) = 0 from rfl, Matrix.mulVec_zero]
      rw [hz]; exact mul_nonneg (by positivity) (xNormSq_nonneg E _)
    · exact cramer_xNormSq_le E hgG hgLI hgMono (mem_filter.mpr ⟨mem_image.mpr
        ⟨(e₂, k), mem_product.mpr ⟨he₂, mem_univ k⟩, rfl⟩, hw0⟩) hKB
  have hsum : ∑ k : Fin d, xNormSq E ((B e₂).map (Int.cast : ℤ → ℝ) *ᵥ Pi.single k 1) ≤
      (d : ℝ) * ((E.d' : ℝ) ^ 2 * ((E.d' : ℝ) * (K₁ : ℝ) ^ 2) ^ E.d' *
        xNormSq E (fun i => (g ⟨E.d' - 1, Nat.sub_lt E.d'_pos Nat.one_pos⟩ i : ℝ))) :=
    (Finset.sum_le_sum fun k _ => hcol k).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hh : (E.Xstar * E.B' e₂).trace ≤ (d * K₁ : ℝ) ^ (d - 1) *
      ∑ k : Fin d, xNormSq E ((B e₂).map (Int.cast : ℤ → ℝ) *ᵥ Pi.single k 1) := by linarith
  exact hh.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring))

/-- Explicit single-exponential weight-ratio bound for `ExtremalPSDData B`. -/
theorem extremalPSDData_weight_ratio_le {d m K₁ : ℕ}
    {B : Fin m → Matrix (Fin d) (Fin d) ℤ} (E : ExtremalPSDData B)
    (hK : ∀ e ∈ E.S, ∀ i j, |B e i j| ≤ K₁) :
    ∀ e₁ ∈ E.S, ∀ e₂ ∈ E.S, E.p e₁ / E.p e₂ ≤ (d * K₁ : ℝ) ^ (2 * d * m + 3 * d + 3) := by
  have hd_le : E.d' ≤ d := E.d'_eq ▸ (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
  have hd : 1 ≤ d := E.d'_pos.trans hd_le
  have hK₁ : 1 ≤ K₁ := by
    obtain ⟨e₀, he₀⟩ := E.S_nonempty
    have ⟨i₀, j₀, hij⟩ : ∃ i j, B e₀ i j ≠ 0 := by
      by_contra h0; push Not at h0; refine E.B'_ne_zero e₀ he₀ ?_
      rw [E.B'_def, show B e₀ = 0 from Matrix.ext h0]; ext; simp
    have h1 := Int.one_le_abs hij; have h2 := hK e₀ he₀ i₀ j₀; omega
  obtain ⟨g, hgG, hgLI, hgMono, hgMin⟩ := exists_greedy_prefix E E.d' le_rfl
  obtain ⟨hgap_ratio, h0le⟩ := greedy_balance_gap hd hK₁ E g hgG hgLI hgMono hgMin hK
  have hg0_pos : 0 < xNormSq E (fun i => (g ⟨0, E.d'_pos⟩ i : ℝ)) := xNormSq_pos E
    ((gset_span_eq E).1 _ (hgG _)) (fun h0 => hgLI.ne_zero ⟨0, E.d'_pos⟩ (by simpa using h0))
  have hdr : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hKr : (1 : ℝ) ≤ K₁ := Nat.one_le_cast.mpr hK₁
  have hKB : ∀ u ∈ gsetOf E, ∀ i, |u i| ≤ K₁ := fun u hu i => by
    obtain ⟨p, hp, hpeq⟩ := mem_image.mp (mem_filter.mp hu).1
    simpa [← hpeq] using hK p.1 (mem_product.mp hp).1 i p.2
  have hBstar_inv : E.Bstar'⁻¹ = E.Xstar := by
    let _ : Invertible E.Xstar := invertibleOfIsUnitDet E.Xstar
      (isUnit_iff_ne_zero.mpr (E.Xstar_det ▸ one_ne_zero))
    rw [← E.Xstar_inv_eq]; exact Matrix.inv_inv_of_invertible E.Xstar
  intro e₁ he₁ e₂ he₂
  have htr2_le := tr_upper_bound E hgG hgLI hgMono hK hKB he₂
  have htr1_pos : 0 < (E.Xstar * E.B' e₁).trace :=
    trace_mul_pos_of_posDef E.Xstar_posDef (E.B'_posSemidef e₁) (E.B'_ne_zero e₁ he₁)
  have hratio_eq : E.p e₁ / E.p e₂ = (E.Xstar * E.B' e₂).trace / (E.Xstar * E.B' e₁).trace := by
    have h1 := E.leverage_eq e₁ he₁; have h2 := E.leverage_eq e₂ he₂
    rw [hBstar_inv] at h1 h2; exact (div_eq_div_iff (E.p_pos e₂ he₂).ne' htr1_pos.ne').mpr
      (by linarith)
  have htr1_ge : (d * K₁ : ℝ)⁻¹ * xNormSq E (fun i => (g ⟨0, E.d'_pos⟩ i : ℝ)) ≤
      (E.Xstar * E.B' e₁).trace := by
    rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < d * K₁)]; exact h0le e₁ he₁
  have hfrac : E.p e₁ / E.p e₂ ≤ (d * K₁ : ℝ) ^ d * ((d : ℝ) * (E.d' : ℝ) ^ 2 *
      ((E.d' : ℝ) * (K₁ : ℝ) ^ 2) ^ E.d') * (xNormSq E (fun i => (g ⟨E.d' - 1,
      Nat.sub_lt E.d'_pos Nat.one_pos⟩ i : ℝ)) / xNormSq E (fun i => (g ⟨0, E.d'_pos⟩ i : ℝ))) := by
    rw [hratio_eq, show (d * K₁ : ℝ) ^ d = (d * K₁ : ℝ) ^ (d - 1) * (d * K₁ : ℝ) by
      rw [← pow_succ, Nat.sub_add_cancel hd]]
    have hnum_le := mul_le_mul_of_nonneg_right htr2_le (by positivity : 0 ≤ (d * K₁ : ℝ))
    exact ((div_le_div_of_nonneg_left (trace_mul_pos_of_posDef E.Xstar_posDef
      (E.B'_posSemidef e₂) (E.B'_ne_zero e₂ he₂)).le (by positivity) htr1_ge).trans_eq
      (by rw [← div_div, div_inv_eq_mul])).trans ((div_le_div_of_nonneg_right hnum_le
      hg0_pos.le).trans_eq (by ring))
  have hmid : (d : ℝ) * (E.d' : ℝ) ^ 2 * ((E.d' : ℝ) * (K₁ : ℝ) ^ 2) ^ E.d' ≤
      (d * K₁ : ℝ) ^ (3 + 2 * d) := by
    have h1 : (E.d' : ℝ) ≤ d := by exact_mod_cast hd_le
    have hdk : (d : ℝ) ≤ d * K₁ := by nlinarith
    have hdp_r : (E.d' : ℝ) ≤ d * K₁ := h1.trans hdk
    have hk_sq : (E.d' : ℝ) * (K₁ : ℝ) ^ 2 ≤ (d * K₁ : ℝ) ^ 2 := by
      have h2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      calc (E.d' : ℝ) * (K₁ : ℝ) ^ 2 ≤ (d : ℝ) * (K₁ : ℝ) ^ 2 := by gcongr
        _ ≤ (d : ℝ) ^ 2 * (K₁ : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ = (d * K₁ : ℝ) ^ 2 := by ring
    exact (mul_le_mul (mul_le_mul hdk (pow_le_pow_left₀ (Nat.cast_nonneg _) hdp_r 2)
      (sq_nonneg _) (by positivity)) ((pow_le_pow_left₀ (by positivity) hk_sq _).trans
      (pow_le_pow_right₀ (by nlinarith) hd_le)) (by positivity)
      (by positivity)).trans_eq (by rw [← pow_mul]; ring)
  refine hfrac.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hmid (by positivity)) hgap_ratio
    (div_nonneg (xNormSq_nonneg E _) hg0_pos.le) (by positivity)).trans_eq ?_)
  rw [← pow_add, ← pow_add]; congr 1; omega
end RatioBound
end Cslib.Matrix
