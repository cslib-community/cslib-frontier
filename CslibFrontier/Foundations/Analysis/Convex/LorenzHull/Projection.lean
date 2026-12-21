/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Convex.LorenzHull.GridHalfplane
import CslibFrontier.Foundations.Analysis.Convex.LorenzHull.PolygonGeometry

/-!
# Piecewise-Affine Euclidean Projection onto Probability Lorenz Polygons

Formalizes the piecewise-affine Euclidean projection core of Lemma 4 in Steinberger and Zhang
([SteinbergerZhang2026], Section 5, pp. 4–5): for every probability Lorenz polygon `L`, there exist
coefficient functions `lam : Fin L.gens.length → ℝ² → [0, 1]` representing `L.euclidProj` such that
every threshold set `{t | u ≤ lam j t}` is a union of at most `6 * L.gens.length` convex regions,
each defined by at most `4` affine half-plane inequalities.

## Main results

* `Cslib.Analysis.Convex.LorenzHull.exists_piecewiseAffine_lorenzProj`: Lemma 4 piecewise-affine
  projection decomposition handling both non-degenerate polygons and degenerate diagonal segments
  (Section 5, pp. 4–5).

## References

* [J. Steinberger and Z. Zhang, *Products of Distinguisher Hulls*][SteinbergerZhang2026],
  arXiv:2611.26169v2 [cs.CC], 22 November 2026, Section 5, Lemma 4, pp. 4–5.
-/

public section

open scoped BigOperators
open Cslib.Probability

namespace Cslib.Analysis.Convex.LorenzHull

private abbrev PolyReg (K : ℕ) := Fin (2 * K) ⊕ Fin (2 * K) ⊕ Fin (2 * K)

private noncomputable def polyCenter : ℝ × ℝ := (1 / 2, 1 / 2)

private noncomputable def polyDm (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) : ℝ :=
  dot2 (polyNormOut W m) (polyVert W m - polyCenter)

private def polyEm (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) : ℝ :=
  dot2 (polyEdge W m) (polyEdge W m)

private noncomputable def polyAlphaFun (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) :
    AffineFun :=
  let q := polyVert W (polyNext W.gens.length W.one_le_gens_length m) - polyCenter
  ⟨q.2 / polyDm W m, -q.1 / polyDm W m, (-polyCenter.1 * q.2 + polyCenter.2 * q.1) / polyDm W m⟩

private noncomputable def polyBetaFun (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) :
    AffineFun :=
  let p := polyVert W m - polyCenter
  ⟨-p.2 / polyDm W m, p.1 / polyDm W m, (polyCenter.1 * p.2 - polyCenter.2 * p.1) / polyDm W m⟩

private noncomputable def polyGammaFun (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) :
    AffineFun :=
  let n := polyNormOut W m
  let v := polyVert W m
  ⟨-n.1 / polyDm W m, -n.2 / polyDm W m, dot2 n v / polyDm W m⟩

private noncomputable def polySFun (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) :
    AffineFun :=
  let e := polyEdge W m
  let v := polyVert W m
  ⟨e.1 / polyEm W m, e.2 / polyEm W m, -dot2 v e / polyEm W m⟩

private noncomputable def polyOneSubSFun (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) :
    AffineFun :=
  let f := polySFun W m
  ⟨-f.a, -f.b, 1 - f.c⟩

private def polyNormOutFun (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) : AffineFun :=
  let n := polyNormOut W m
  let v := polyVert W m
  ⟨n.1, n.2, -dot2 n v⟩

private def polyConePrevFun (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) : AffineFun :=
  let ep := polyEdge W (polyPrev W.gens.length W.one_le_gens_length m)
  let v := polyVert W m
  ⟨ep.1, ep.2, -dot2 v ep⟩

private def polyConeCurrFun (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) : AffineFun :=
  let e := polyEdge W m
  let v := polyVert W m
  ⟨-e.1, -e.2, dot2 v e⟩

private noncomputable def polyRegHps (W : LorenzPolygon) :
    PolyReg W.gens.length → List AffineHalfplane
  | .inl m => [(polyAlphaFun W m).toHalfplane, (polyBetaFun W m).toHalfplane,
      (polyGammaFun W m).toHalfplane]
  | .inr (.inl m) => [(polyNormOutFun W m).toHalfplane, (polySFun W m).toHalfplane,
      (polyOneSubSFun W m).toHalfplane]
  | .inr (.inr m) => [(polyConePrevFun W m).toHalfplane, (polyConeCurrFun W m).toHalfplane]

private noncomputable def polyRegFun (W : LorenzPolygon) :
    PolyReg W.gens.length → Fin W.gens.length → AffineFun
  | .inl m, i => AffineFun.linComb3 (polyAlphaFun W m) (polyBetaFun W m) (polyGammaFun W m)
      (polyVCoeff W.gens.length m i)
      (polyVCoeff W.gens.length (polyNext W.gens.length W.one_le_gens_length m) i) (1 / 2)
  | .inr (.inl m), i => AffineFun.linComb3 (polyOneSubSFun W m) (polySFun W m) (AffineFun.const 0)
      (polyVCoeff W.gens.length m i)
      (polyVCoeff W.gens.length (polyNext W.gens.length W.one_le_gens_length m) i) 0
  | .inr (.inr m), i => AffineFun.const (polyVCoeff W.gens.length m i)

private def polyRegMem (W : LorenzPolygon) (reg : PolyReg W.gens.length) (t : ℝ × ℝ) : Prop :=
  ∀ h ∈ polyRegHps W reg, h.mem t

private theorem polyRegMem_tri_iff (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) (t : ℝ × ℝ) :
    polyRegMem W (.inl m) t ↔
      0 ≤ (polyAlphaFun W m).eval t ∧ 0 ≤ (polyBetaFun W m).eval t ∧
        0 ≤ (polyGammaFun W m).eval t := by
  simp only [polyRegMem, polyRegHps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, AffineFun.toHalfplane, AffineHalfplane.mem, AffineFun.eval]

private theorem polyRegMem_strip_iff (W : LorenzPolygon) (m : Fin (2 * W.gens.length))
    (t : ℝ × ℝ) :
    polyRegMem W (.inr (.inl m)) t ↔
      0 ≤ (polyNormOutFun W m).eval t ∧ 0 ≤ (polySFun W m).eval t ∧
        0 ≤ (polyOneSubSFun W m).eval t := by
  simp only [polyRegMem, polyRegHps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, AffineFun.toHalfplane, AffineHalfplane.mem, AffineFun.eval]

private theorem polyRegMem_cone_iff (W : LorenzPolygon) (m : Fin (2 * W.gens.length))
    (t : ℝ × ℝ) :
    polyRegMem W (.inr (.inr m)) t ↔
      0 ≤ (polyConePrevFun W m).eval t ∧ 0 ≤ (polyConeCurrFun W m).eval t := by
  simp only [polyRegMem, polyRegHps, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, AffineFun.toHalfplane, AffineHalfplane.mem, AffineFun.eval]

private theorem polyAlphaFun_eval (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) (t : ℝ × ℝ) :
    (polyAlphaFun W m).eval t =
      det2 (t - polyCenter) (polyVert W (polyNext W.gens.length W.one_le_gens_length m) -
        polyCenter) / polyDm W m := by
  simp only [polyAlphaFun, AffineFun.eval, det2_def, Prod.fst_sub, Prod.snd_sub]; ring

private theorem polyBetaFun_eval (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) (t : ℝ × ℝ) :
    (polyBetaFun W m).eval t = det2 (polyVert W m - polyCenter) (t - polyCenter) / polyDm W m := by
  simp only [polyBetaFun, AffineFun.eval, det2_def, Prod.fst_sub, Prod.snd_sub]; ring

private theorem polyGammaFun_eval (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) (t : ℝ × ℝ) :
    (polyGammaFun W m).eval t = -dot2 (polyNormOut W m) (t - polyVert W m) / polyDm W m := by
  simp only [polyGammaFun, AffineFun.eval, dot2_def, Prod.fst_sub, Prod.snd_sub]; ring

private theorem polySFun_eval (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) (t : ℝ × ℝ) :
    (polySFun W m).eval t = dot2 (t - polyVert W m) (polyEdge W m) / polyEm W m := by
  simp only [polySFun, AffineFun.eval, dot2_def, Prod.fst_sub, Prod.snd_sub]; ring

private theorem polyOneSubSFun_eval (W : LorenzPolygon) (m : Fin (2 * W.gens.length))
    (t : ℝ × ℝ) :
    (polyOneSubSFun W m).eval t = 1 - (polySFun W m).eval t := by
  simp only [polyOneSubSFun, AffineFun.eval]; ring

private theorem polyNormOutFun_eval (W : LorenzPolygon) (m : Fin (2 * W.gens.length))
    (t : ℝ × ℝ) :
    (polyNormOutFun W m).eval t = dot2 (polyNormOut W m) (t - polyVert W m) := by
  simp only [polyNormOutFun, AffineFun.eval, dot2_def, Prod.fst_sub, Prod.snd_sub]; ring

private theorem polyConePrevFun_eval (W : LorenzPolygon) (m : Fin (2 * W.gens.length))
    (t : ℝ × ℝ) :
    (polyConePrevFun W m).eval t =
      dot2 (t - polyVert W m) (polyEdge W (polyPrev W.gens.length W.one_le_gens_length m)) := by
  simp only [polyConePrevFun, AffineFun.eval, dot2_def, Prod.fst_sub, Prod.snd_sub]; ring

private theorem polyConeCurrFun_eval (W : LorenzPolygon) (m : Fin (2 * W.gens.length))
    (t : ℝ × ℝ) :
    (polyConeCurrFun W m).eval t = -dot2 (t - polyVert W m) (polyEdge W m) := by
  simp only [polyConeCurrFun, AffineFun.eval, dot2_def, Prod.fst_sub, Prod.snd_sub]; ring

private theorem polyVert_next_coords (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_nz : ∀ i : Fin W.gens.length, W.gens[i] ≠ (0, 0))
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) :
    (polyVert W (polyNext W.gens.length W.one_le_gens_length m)).1 =
        (polyVert W m).1 + (polyEdge W m).1 ∧
      (polyVert W (polyNext W.gens.length W.one_le_gens_length m)).2 =
        (polyVert W m).2 + (polyEdge W m).2 := by
  have he := (poly_geom_basics W hK hW_nz hW_lt).2.1 m
  constructor
  · have := congrArg Prod.fst he; simp only [Prod.fst_sub] at this; linarith
  · have := congrArg Prod.snd he; simp only [Prod.snd_sub] at this; linarith

private theorem poly_seg_comb_eq (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_nz : ∀ i : Fin W.gens.length, W.gens[i] ≠ (0, 0))
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) (s : ℝ) :
    (∑ i : Fin W.gens.length,
      ((1 - s) * polyVCoeff W.gens.length m i +
        s * polyVCoeff W.gens.length (polyNext W.gens.length W.one_le_gens_length m) i) •
          W.gens[i]) =
      polyVert W m + s • polyEdge W m := by
  have hexp : ∀ i : Fin W.gens.length,
      ((1 - s) * polyVCoeff W.gens.length m i +
        s * polyVCoeff W.gens.length (polyNext W.gens.length W.one_le_gens_length m) i) •
          W.gens[i] =
      (1 - s) • (polyVCoeff W.gens.length m i • W.gens[i]) +
      s • (polyVCoeff W.gens.length (polyNext W.gens.length W.one_le_gens_length m) i •
        W.gens[i]) := fun i => by rw [add_smul, smul_smul, smul_smul]
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.smul_sum]
  change (1 - s) • polyVert W m +
    s • polyVert W (polyNext W.gens.length W.one_le_gens_length m) = _
  obtain ⟨h1, h2⟩ := polyVert_next_coords W hK hW_nz hW_lt m
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    h1, h2] <;> ring

private theorem poly_bary_identities (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_nz : ∀ i : Fin W.gens.length, W.gens[i] ≠ (0, 0))
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) :
    det2 (polyVert W m - polyCenter)
        (polyVert W (polyNext W.gens.length W.one_le_gens_length m) - polyCenter) = polyDm W m ∧
    (∀ t, (polyAlphaFun W m).eval t + (polyBetaFun W m).eval t + (polyGammaFun W m).eval t = 1) ∧
    (∀ t, (polyAlphaFun W m).eval t • polyVert W m +
      (polyBetaFun W m).eval t • polyVert W (polyNext W.gens.length W.one_le_gens_length m) +
      (polyGammaFun W m).eval t • polyCenter = t) := by
  have hDm_pos : 0 < polyDm W m := (poly_geom_basics W hK hW_nz hW_lt).2.2.2.1 m
  obtain ⟨h1, h2⟩ := polyVert_next_coords W hK hW_nz hW_lt m
  have hdet : det2 (polyVert W m - polyCenter)
      (polyVert W (polyNext W.gens.length W.one_le_gens_length m) - polyCenter) = polyDm W m := by
    simp only [polyDm, polyNormOut, det2_def, dot2_def, Prod.fst_sub, Prod.snd_sub, h1, h2]; ring
  have hsum : ∀ t, (polyAlphaFun W m).eval t + (polyBetaFun W m).eval t +
      (polyGammaFun W m).eval t = 1 := fun t => by
    rw [polyAlphaFun_eval, polyBetaFun_eval, polyGammaFun_eval, ← add_div, ← add_div,
      div_eq_one_iff_eq hDm_pos.ne']
    simp only [polyDm, polyNormOut, det2_def, dot2_def, Prod.fst_sub, Prod.snd_sub, h1, h2]; ring
  refine ⟨hdet, hsum, fun t => ?_⟩
  have hγ : (polyGammaFun W m).eval t =
      1 - det2 (t - polyCenter)
            (polyVert W (polyNext W.gens.length W.one_le_gens_length m) - polyCenter) / polyDm W m -
      det2 (polyVert W m - polyCenter) (t - polyCenter) / polyDm W m := by
    rw [← polyAlphaFun_eval, ← polyBetaFun_eval]; linarith [hsum t]
  rw [polyAlphaFun_eval, polyBetaFun_eval, hγ]
  have hne := hDm_pos.ne'
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, det2_def, Prod.fst_sub,
      Prod.snd_sub] at hdet ⊢
    field_simp [hne]
    linear_combination (t.1 - polyCenter.1) * hdet
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, det2_def, Prod.fst_sub,
      Prod.snd_sub] at hdet ⊢
    field_simp [hne]
    linear_combination (t.2 - polyCenter.2) * hdet

private theorem poly_reg_tri_sum (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_nz : ∀ i : Fin W.gens.length, W.gens[i] ≠ (0, 0))
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) (t : ℝ × ℝ) :
    ∑ i, (polyRegFun W (.inl m) i).eval t • W.gens[i] = t := by
  have hexp : ∀ i : Fin W.gens.length,
      (polyRegFun W (.inl m) i).eval t • W.gens[i] =
        (polyAlphaFun W m).eval t • (polyVCoeff W.gens.length m i • W.gens[i]) +
        (polyBetaFun W m).eval t •
          (polyVCoeff W.gens.length (polyNext W.gens.length W.one_le_gens_length m) i • W.gens[i]) +
        (polyGammaFun W m).eval t • ((1 / 2 : ℝ) • W.gens[i]) := fun i => by
    dsimp only [polyRegFun]; rw [AffineFun.linComb3_eval]
    ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.smul_sum]
  have ho : (1 / 2 : ℝ) • ∑ x : Fin W.gens.length, W.gens[x] = polyCenter := by
    rw [W.sum_fin_gens]
    ext <;> simp only [polyCenter, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one]
  rw [ho]
  exact (poly_bary_identities W hK hW_nz hW_lt m).2.2 t

private theorem poly_reg_strip_sum (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_nz : ∀ i : Fin W.gens.length, W.gens[i] ≠ (0, 0))
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) (t : ℝ × ℝ) :
    ∑ i, (polyRegFun W (.inr (.inl m)) i).eval t • W.gens[i] =
      polyVert W m + (polySFun W m).eval t • polyEdge W m := by
  rw [← poly_seg_comb_eq W hK hW_nz hW_lt m ((polySFun W m).eval t)]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [polyRegFun]
  rw [AffineFun.linComb3_eval, polyOneSubSFun_eval]
  simp only [AffineFun.const, AffineFun.eval]
  congr 1
  ring

private theorem poly_cone_dot_ident (W : LorenzPolygon) (m : Fin (2 * W.gens.length))
    (u v : ℝ × ℝ) :
    det2 (polyEdge W (polyPrev W.gens.length W.one_le_gens_length m)) (polyEdge W m) *
        dot2 u v =
      dot2 u (polyEdge W (polyPrev W.gens.length W.one_le_gens_length m)) *
        dot2 (polyNormOut W m) v +
      (-dot2 u (polyEdge W m)) *
        dot2 (polyNormOut W (polyPrev W.gens.length W.one_le_gens_length m)) v := by
  have hdec := poly_cone_decomp (polyEdge W (polyPrev W.gens.length W.one_le_gens_length m))
    (polyEdge W m) u
  have hfst := congrArg Prod.fst hdec
  have hsnd := congrArg Prod.snd hdec
  unfold polyNormOut
  simp only [dot2_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hfst hsnd ⊢
  linear_combination v.1 * hfst + v.2 * hsnd

private theorem poly_reg_sound (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_nz : ∀ i : Fin W.gens.length, W.gens[i] ≠ (0, 0))
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (reg : PolyReg W.gens.length) (t : ℝ × ℝ) (hmem : polyRegMem W reg t) :
    (∀ i, 0 ≤ (polyRegFun W reg i).eval t ∧ (polyRegFun W reg i).eval t ≤ 1) ∧
    ∑ i, (polyRegFun W reg i).eval t • W.gens[i] = W.euclidProj t := by
  have hbasics := poly_geom_basics W hK hW_nz hW_lt
  rcases reg with m | m | m
  · obtain ⟨hα, hβ, hγ⟩ := (polyRegMem_tri_iff W m t).mp hmem
    have hsum1 := (poly_bary_identities W hK hW_nz hW_lt m).2.1 t
    have hIcc : ∀ i,
        0 ≤ (polyRegFun W (.inl m) i).eval t ∧ (polyRegFun W (.inl m) i).eval t ≤ 1 := fun i => by
      dsimp only [polyRegFun]; rw [AffineFun.linComb3_eval]
      have h1 := polyVCoeff_mem_Icc W.gens.length m i
      have h2 := polyVCoeff_mem_Icc W.gens.length (polyNext W.gens.length W.one_le_gens_length m) i
      exact ⟨by nlinarith, by nlinarith⟩
    have hpt := poly_reg_tri_sum W hK hW_nz hW_lt m t
    exact ⟨hIcc, by rw [hpt, W.euclidProj_eq_self_of_mem (hpt ▸ W.sum_smul_mem_hull hIcc)]⟩
  · obtain ⟨hno, hs0, h1s⟩ := (polyRegMem_strip_iff W m t).mp hmem
    rw [polyNormOutFun_eval] at hno
    rw [polyOneSubSFun_eval] at h1s
    have hIcc : ∀ i, 0 ≤ (polyRegFun W (.inr (.inl m)) i).eval t ∧
        (polyRegFun W (.inr (.inl m)) i).eval t ≤ 1 := fun i => by
      dsimp only [polyRegFun]; rw [AffineFun.linComb3_eval, polyOneSubSFun_eval]
      have h0 : (AffineFun.const 0).eval t = 0 := by
        simp only [AffineFun.const, AffineFun.eval, zero_mul, add_zero]
      rw [h0]
      have h1 := polyVCoeff_mem_Icc W.gens.length m i
      have h2 := polyVCoeff_mem_Icc W.gens.length (polyNext W.gens.length W.one_le_gens_length m) i
      exact ⟨by nlinarith, by nlinarith⟩
    set p := ∑ i, (polyRegFun W (.inr (.inl m)) i).eval t • W.gens[i]
    have hp_eq : p = polyVert W m + (polySFun W m).eval t • polyEdge W m :=
      poly_reg_strip_sum W hK hW_nz hW_lt m t
    have hEm_pos : 0 < polyEm W m := hbasics.2.2.2.2.1 m
    have htp : t - p =
        (dot2 (polyNormOut W m) (t - polyVert W m) / polyEm W m) • polyNormOut W m := by
      rw [hp_eq, polySFun_eval]
      have hne := hEm_pos.ne'
      ext
      · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp [hne]
        simp only [polyEm, polyNormOut, dot2_def, Prod.fst_sub, Prod.snd_sub]
        ring
      · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp [hne]
        simp only [polyEm, polyNormOut, dot2_def, Prod.fst_sub, Prod.snd_sub]
        ring
    refine ⟨hIcc, (W.euclidProj_eq_of_dot2_le (W.sum_smul_mem_hull hIcc) fun r hr => ?_).symm⟩
    have hnr : dot2 (polyNormOut W m) (r - p) = dot2 (polyNormOut W m) (r - polyVert W m) := by
      rw [hp_eq]; unfold polyNormOut
      simp only [dot2_def, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]; ring
    have hdot_eq : dot2 (t - p) (r - p) =
        (dot2 (polyNormOut W m) (t - polyVert W m) / polyEm W m) *
          dot2 (polyNormOut W m) (r - p) := by
      rw [htp]; simp only [dot2_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [hdot_eq, hnr]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hno hEm_pos.le) (hbasics.2.2.1 m r hr)
  · obtain ⟨hcp, hcc⟩ := (polyRegMem_cone_iff W m t).mp hmem
    rw [polyConePrevFun_eval] at hcp
    rw [polyConeCurrFun_eval] at hcc
    have hval : ∀ i, (polyRegFun W (.inr (.inr m)) i).eval t =
        polyVCoeff W.gens.length m i := fun i => by
      simp only [polyRegFun, AffineFun.const, AffineFun.eval, zero_mul, add_zero, zero_add]
    have hIcc : ∀ i, 0 ≤ (polyRegFun W (.inr (.inr m)) i).eval t ∧
        (polyRegFun W (.inr (.inr m)) i).eval t ≤ 1 := fun i => by
      rw [hval i]; exact polyVCoeff_mem_Icc W.gens.length m i
    have hp_eq : ∑ i, (polyRegFun W (.inr (.inr m)) i).eval t • W.gens[i] = polyVert W m := by
      simp_rw [hval]; rfl
    refine ⟨hIcc, ?_⟩
    rw [hp_eq]
    refine (W.euclidProj_eq_of_dot2_le (hbasics.1 m) fun r hr => ?_).symm
    have hle_p : dot2 (polyNormOut W (polyPrev W.gens.length W.one_le_gens_length m))
        (r - polyVert W m) ≤ 0 := by
      rw [polyNormOut_prev_sub_vert_eq W hK hW_nz hW_lt m r]
      exact hbasics.2.2.1 (polyPrev W.gens.length W.one_le_gens_length m) r hr
    refine nonpos_of_mul_nonpos_right ?_ (hbasics.2.2.2.2.2 m)
    rw [poly_cone_dot_ident W m (t - polyVert W m) (r - polyVert W m)]
    nlinarith [hbasics.2.2.1 m r hr]

private theorem eq_zero_of_det2_ne_zero_dots {a b x : ℝ × ℝ}
    (hdet : det2 a b ≠ 0) (ha : dot2 (a.2, -a.1) x = 0) (hb : dot2 (b.2, -b.1) x = 0) :
    x = (0, 0) := by
  simp only [dot2_def, det2_def] at hdet ha hb
  have h1 : (a.1 * b.2 - a.2 * b.1) * x.1 = 0 := by linear_combination a.1 * hb - b.1 * ha
  have h2 : (a.1 * b.2 - a.2 * b.1) * x.2 = 0 := by linear_combination a.2 * hb - b.2 * ha
  exact Prod.ext ((mul_eq_zero.mp h1).resolve_left hdet) ((mul_eq_zero.mp h2).resolve_left hdet)

private theorem poly_reg_cover_interior (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_nz : ∀ i : Fin W.gens.length, W.gens[i] ≠ (0, 0))
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    {t : ℝ × ℝ} (ht : t ∈ W.hull) :
    ∃ m : Fin (2 * W.gens.length), polyRegMem W (.inl m) t := by
  have hbasics := poly_geom_basics W hK hW_nz hW_lt
  have hKpos : 0 < W.gens.length := W.one_le_gens_length
  by_cases hto : t = polyCenter
  · subst hto
    refine ⟨⟨0, by omega⟩, (polyRegMem_tri_iff W ⟨0, by omega⟩ polyCenter).mpr ?_⟩
    have hα0 : (polyAlphaFun W ⟨0, by omega⟩).eval polyCenter = 0 := by
      rw [polyAlphaFun_eval]
      simp only [sub_self, det2_def, Prod.fst_zero, Prod.snd_zero, zero_mul, sub_self, zero_div]
    have hβ0 : (polyBetaFun W ⟨0, by omega⟩).eval polyCenter = 0 := by
      rw [polyBetaFun_eval]
      simp only [sub_self, det2_def, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_self, zero_div]
    have hsum := (poly_bary_identities W hK hW_nz hW_lt ⟨0, by omega⟩).2.1 polyCenter
    exact ⟨by linarith, by linarith, by linarith⟩
  · let ratio : Fin (2 * W.gens.length) → ℝ := fun m =>
      dot2 (polyNormOut W m) (t - polyCenter) / polyDm W m
    obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image Finset.univ ratio
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    set lamM := ratio m
    have hDm_pos : ∀ m', 0 < polyDm W m' := hbasics.2.2.2.1
    have hlam_le1 : lamM ≤ 1 := by
      have hle := hbasics.2.2.1 m t ht
      have hrel : dot2 (polyNormOut W m) (t - polyCenter) =
          dot2 (polyNormOut W m) (t - polyVert W m) + polyDm W m := by
        simp only [polyDm, dot2_def, Prod.fst_sub, Prod.snd_sub]; ring
      exact (div_le_one (hDm_pos m)).mpr (by linarith)
    have hlam_pos : 0 < lamM := by
      by_contra hle
      have h0 : ∀ m' : Fin (2 * W.gens.length), dot2 (polyNormOut W m') (t - polyCenter) ≤ 0 := by
        intro m'
        have hrm := (hm_max m' (Finset.mem_univ _)).trans (not_lt.mp hle)
        have hmul := (div_le_iff₀ (hDm_pos m')).mp hrm
        linarith
      have h0eq : ∀ k : Fin W.gens.length,
          dot2 (polyNormOut W ⟨k.val, by omega⟩) (t - polyCenter) = 0 := by
        intro k
        have h1 := h0 ⟨k.val, by omega⟩
        have h2 := h0 ⟨W.gens.length + k.val, by omega⟩
        have hopp : polyNormOut W ⟨W.gens.length + k.val, by omega⟩ =
            -polyNormOut W ⟨k.val, by omega⟩ := by
          unfold polyNormOut polyEdge
          have hnot : ¬(W.gens.length + k.val < W.gens.length) := by omega
          simp only [k.isLt, hnot, ↓reduceDIte]
          have hge : (W.gens[W.gens.length + k.val - W.gens.length]'(by omega)) =
              W.gens[k.val]'k.isLt := by congr 1; omega
          rw [hge]; ext <;> simp only [Prod.fst_neg, Prod.snd_neg, neg_neg]
        rw [hopp] at h2
        simp only [dot2_def, Prod.fst_neg, Prod.snd_neg] at h1 h2 ⊢; linarith
      have heq0 := h0eq ⟨0, hKpos⟩
      have heq1 := h0eq ⟨1, by omega⟩
      unfold polyNormOut polyEdge at heq0 heq1
      have h1lt : 1 < W.gens.length := by omega
      simp only [hKpos, h1lt, ↓reduceDIte] at heq0 heq1
      have hdet := (hW_lt ⟨0, hKpos⟩ ⟨1, h1lt⟩ (Fin.mk_lt_mk.mpr (by omega))).ne'
      have hsub0 := eq_zero_of_det2_ne_zero_dots hdet heq0 heq1
      exact hto (Prod.ext (sub_eq_zero.mp (congrArg Prod.fst hsub0))
        (sub_eq_zero.mp (congrArg Prod.snd hsub0)))
    let q : ℝ × ℝ := polyCenter + lamM⁻¹ • (t - polyCenter)
    have hq_hull : q ∈ W.hull := by
      rw [poly_hull_iff_normOut W hK hW_nz hW_lt]
      intro m'
      have hrm : dot2 (polyNormOut W m') (t - polyCenter) ≤ lamM * polyDm W m' :=
        (div_le_iff₀ (hDm_pos m')).mp (hm_max m' (Finset.mem_univ _))
      have hrel : dot2 (polyNormOut W m') (q - polyVert W m') =
          lamM⁻¹ * dot2 (polyNormOut W m') (t - polyCenter) - polyDm W m' := by
        simp only [q, polyDm, dot2_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hrel]
      have hmul : lamM⁻¹ * dot2 (polyNormOut W m') (t - polyCenter) ≤ polyDm W m' := by
        calc lamM⁻¹ * dot2 (polyNormOut W m') (t - polyCenter)
            ≤ lamM⁻¹ * (lamM * polyDm W m') :=
              mul_le_mul_of_nonneg_left hrm (inv_nonneg.mpr hlam_pos.le)
          _ = polyDm W m' := by rw [← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]
      linarith
    have hq_bd : dot2 (polyNormOut W m) (q - polyVert W m) = 0 := by
      have hrel : dot2 (polyNormOut W m) (q - polyVert W m) =
          lamM⁻¹ * dot2 (polyNormOut W m) (t - polyCenter) - polyDm W m := by
        simp only [q, polyDm, dot2_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have hdot_eq : dot2 (polyNormOut W m) (t - polyCenter) = lamM * polyDm W m :=
        (eq_div_iff (hDm_pos m).ne').mp rfl |>.symm
      rw [hrel, hdot_eq, ← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul, sub_self]
    rcases hq_hull with ⟨cq, hcq, hq_eq⟩
    obtain ⟨⟨s, hs0, hs1, hcq_seg⟩, _⟩ :=
      poly_boundary_unique W hK hW_nz hW_lt m hcq (hq_eq ▸ hq_bd)
    have hq_seg : q = (1 - s) • polyVert W m +
        s • polyVert W (polyNext W.gens.length hKpos m) := by
      rw [hq_eq]
      have hexp : ∀ i : Fin W.gens.length, cq i • W.gens[i] =
          (1 - s) • (polyVCoeff W.gens.length m i • W.gens[i]) +
          s • (polyVCoeff W.gens.length (polyNext W.gens.length hKpos m) i • W.gens[i]) := fun i =>
        by rw [hcq_seg i, add_smul, smul_smul, smul_smul]
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.smul_sum]; rfl
    have ht_bary : t - polyCenter = (lamM * (1 - s)) • (polyVert W m - polyCenter) +
        (lamM * s) • (polyVert W (polyNext W.gens.length hKpos m) - polyCenter) := by
      have hqt : t - polyCenter = lamM • (q - polyCenter) := by
        ext <;> simp only [q, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [hlam_pos.ne'] <;> ring
      rw [hqt, hq_seg]
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    have hbary := poly_bary_identities W hK hW_nz hW_lt m
    have hα_val : (polyAlphaFun W m).eval t = lamM * (1 - s) := by
      rw [polyAlphaFun_eval, ht_bary]
      have hnum : det2 ((lamM * (1 - s)) • (polyVert W m - polyCenter) +
          (lamM * s) • (polyVert W (polyNext W.gens.length hKpos m) - polyCenter))
          (polyVert W (polyNext W.gens.length hKpos m) - polyCenter) =
          lamM * (1 - s) * polyDm W m := by
        rw [← hbary.1]
        simp only [det2_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hnum, mul_div_cancel_right₀ _ (hDm_pos m).ne']
    have hβ_val : (polyBetaFun W m).eval t = lamM * s := by
      rw [polyBetaFun_eval, ht_bary]
      have hnum : det2 (polyVert W m - polyCenter)
          ((lamM * (1 - s)) • (polyVert W m - polyCenter) +
          (lamM * s) • (polyVert W (polyNext W.gens.length hKpos m) - polyCenter)) =
          lamM * s * polyDm W m := by
        rw [← hbary.1]
        simp only [det2_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hnum, mul_div_cancel_right₀ _ (hDm_pos m).ne']
    have hγ_val : (polyGammaFun W m).eval t = 1 - lamM := by linarith [hbary.2.1 t]
    refine ⟨m, (polyRegMem_tri_iff W m t).mpr ⟨?_, ?_, ?_⟩⟩
    · rw [hα_val]; nlinarith
    · rw [hβ_val]; nlinarith
    · rw [hγ_val]; linarith

private theorem poly_reg_cover_exterior (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_nz : ∀ i : Fin W.gens.length, W.gens[i] ≠ (0, 0))
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    {t : ℝ × ℝ} (ht : t ∉ W.hull) :
    ∃ reg : PolyReg W.gens.length, polyRegMem W reg t := by
  have hbasics := poly_geom_basics W hK hW_nz hW_lt
  have hKpos : 0 < W.gens.length := W.one_le_gens_length
  set p := W.euclidProj t
  have hp_mem : p ∈ W.hull := W.euclidProj_mem t
  have htp_ne : t - p ≠ (0, 0) := fun h0 =>
    ht ((Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h0))
      (sub_eq_zero.mp (congrArg Prod.snd h0))).symm ▸ hp_mem)
  have hvar : ∀ r ∈ W.hull, dot2 (t - p) (r - p) ≤ 0 :=
    (LorenzPolygon.isMin_euclidDistSq_iff_dot2_le W.convex_hull hp_mem).mp (W.euclidProj_isMin t)
  rcases poly_dir_region W hK hW_nz hW_lt htp_ne with ⟨m, c, hc, huc⟩ | ⟨m, h1, h2⟩
  · have hp_bd : dot2 (polyNormOut W m) (p - polyVert W m) = 0 := by
      have hle1 := hbasics.2.2.1 m p hp_mem
      have hle2 := hvar (polyVert W m) (hbasics.1 m)
      rw [huc] at hle2
      simp only [dot2_def, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at hle1 hle2 ⊢
      nlinarith
    rcases hp_mem with ⟨cp, hcp, hp_eq⟩
    obtain ⟨⟨s, hs0, hs1, hcp_seg⟩, _⟩ :=
      poly_boundary_unique W hK hW_nz hW_lt m hcp (hp_eq ▸ hp_bd)
    have hp_seg : p = polyVert W m + s • polyEdge W m := by
      rw [hp_eq, ← poly_seg_comb_eq W hK hW_nz hW_lt m s]
      exact Finset.sum_congr rfl fun i _ => by rw [hcp_seg i]
    have ht_eq : t - polyVert W m = s • polyEdge W m + c • polyNormOut W m := by
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · have h1' := congrArg Prod.fst huc
        have h2' := congrArg Prod.fst hp_seg
        simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1' h2'; linarith
      · have h1' := congrArg Prod.snd huc
        have h2' := congrArg Prod.snd hp_seg
        simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h1' h2'; linarith
    have hEm_pos : 0 < polyEm W m := hbasics.2.2.2.2.1 m
    have hs_eq : (polySFun W m).eval t = s := by
      rw [polySFun_eval, ht_eq]
      have hnum : dot2 (s • polyEdge W m + c • polyNormOut W m) (polyEdge W m) =
          s * polyEm W m := by
        unfold polyEm polyNormOut
        simp only [dot2_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hnum, mul_div_cancel_right₀ _ hEm_pos.ne']
    have hno_pos : 0 ≤ (polyNormOutFun W m).eval t := by
      rw [polyNormOutFun_eval, ht_eq]
      have hnum : dot2 (polyNormOut W m) (s • polyEdge W m + c • polyNormOut W m) =
          c * polyEm W m := by
        unfold polyEm polyNormOut
        simp only [dot2_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hnum]; exact mul_nonneg hc.le hEm_pos.le
    refine ⟨.inr (.inl m), (polyRegMem_strip_iff W m t).mpr ⟨hno_pos, by linarith, ?_⟩⟩
    rw [polyOneSubSFun_eval]; linarith
  · have hp_eq_v : p = polyVert W m := by
      have hdet_pos := hbasics.2.2.2.2.2 m
      have hle_m := hbasics.2.2.1 m p hp_mem
      have hle_p :
          dot2 (polyNormOut W (polyPrev W.gens.length hKpos m)) (p - polyVert W m) ≤ 0 := by
        rw [polyNormOut_prev_sub_vert_eq W hK hW_nz hW_lt m p]
        exact hbasics.2.2.1 (polyPrev W.gens.length hKpos m) p hp_mem
      have hdot_le : dot2 (t - p) (polyVert W m - p) ≤ 0 := hvar (polyVert W m) (hbasics.1 m)
      have hmul := poly_cone_dot_ident W m (t - p) (p - polyVert W m)
      have hge0 : 0 ≤ dot2 (t - p) (p - polyVert W m) := by
        simp only [dot2_def, Prod.fst_sub, Prod.snd_sub] at hdot_le ⊢; linarith
      have heq_m : dot2 (polyNormOut W m) (p - polyVert W m) = 0 := by nlinarith
      have heq_p :
          dot2 (polyNormOut W (polyPrev W.gens.length hKpos m)) (p - polyVert W m) = 0 := by
        nlinarith
      have hsub0 := eq_zero_of_det2_ne_zero_dots hdet_pos.ne' heq_p heq_m
      exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst hsub0))
        (sub_eq_zero.mp (congrArg Prod.snd hsub0))
    refine ⟨.inr (.inr m), (polyRegMem_cone_iff W m t).mpr ⟨?_, ?_⟩⟩
    · rw [polyConePrevFun_eval, ← hp_eq_v]; exact h1.le
    · rw [polyConeCurrFun_eval, ← hp_eq_v]; linarith

private theorem poly_reg_cover (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_nz : ∀ i : Fin W.gens.length, W.gens[i] ≠ (0, 0))
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j]) (t : ℝ × ℝ) :
    ∃ reg : PolyReg W.gens.length, polyRegMem W reg t := by
  by_cases ht : t ∈ W.hull
  · obtain ⟨m, hm⟩ := poly_reg_cover_interior W hK hW_nz hW_lt ht
    exact ⟨.inl m, hm⟩
  · exact poly_reg_cover_exterior W hK hW_nz hW_lt ht

private theorem poly_reg_ray_boundary (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_nz : ∀ i : Fin W.gens.length, W.gens[i] ≠ (0, 0))
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    {t : ℝ × ℝ} (hto : t ≠ polyCenter) (m : Fin (2 * W.gens.length))
    (hm : polyRegMem W (.inl m) t) (hγpos : 0 < (polyGammaFun W m).eval t) :
    ∃ (s : ℝ), 0 < s ∧ s < 1 ∧ (polyGammaFun W m).eval t = 1 - s ∧
      let q := polyCenter + s⁻¹ • (t - polyCenter)
      q ∈ W.hull ∧ dot2 (polyNormOut W m) (q - polyVert W m) = 0 ∧
      ∃ cq : Fin W.gens.length → ℝ, (∀ i, 0 ≤ cq i ∧ cq i ≤ 1) ∧
        ∑ i, cq i • W.gens[i] = q ∧
        ∀ i, (polyRegFun W (.inl m) i).eval t = s * cq i + (1 - s) * (1 / 2) := by
  have hDm_pos : 0 < polyDm W m := (poly_geom_basics W hK hW_nz hW_lt).2.2.2.1 m
  obtain ⟨hα, hβ, _⟩ := (polyRegMem_tri_iff W m t).mp hm
  have hbary := poly_bary_identities W hK hW_nz hW_lt m
  have hsum := hbary.2.1 t
  set s := (polyAlphaFun W m).eval t + (polyBetaFun W m).eval t
  have hs_lt1 : s < 1 := by linarith
  have hs_pos : 0 < s := by
    rcases (add_nonneg hα hβ).eq_or_lt with h0 | hp
    · exfalso
      have hα0 : (polyAlphaFun W m).eval t = 0 := by linarith
      have hβ0 : (polyBetaFun W m).eval t = 0 := by linarith
      have hγ1 : (polyGammaFun W m).eval t = 1 := by linarith
      have hpt := hbary.2.2 t
      rw [hα0, hβ0, hγ1, zero_smul, zero_smul, one_smul, add_zero, zero_add] at hpt
      exact hto hpt.symm
    · exact hp
  let cq : Fin W.gens.length → ℝ := fun i =>
    ((polyAlphaFun W m).eval t / s) * polyVCoeff W.gens.length m i +
    ((polyBetaFun W m).eval t / s) *
      polyVCoeff W.gens.length (polyNext W.gens.length W.one_le_gens_length m) i
  have hcq_Icc : ∀ i, 0 ≤ cq i ∧ cq i ≤ 1 := fun i => by
    have h1 := polyVCoeff_mem_Icc W.gens.length m i
    have h2 := polyVCoeff_mem_Icc W.gens.length (polyNext W.gens.length W.one_le_gens_length m) i
    have ha1 : 0 ≤ (polyAlphaFun W m).eval t / s := div_nonneg hα hs_pos.le
    have hb1 : 0 ≤ (polyBetaFun W m).eval t / s := div_nonneg hβ hs_pos.le
    have hab : (polyAlphaFun W m).eval t / s + (polyBetaFun W m).eval t / s = 1 := by
      rw [← add_div, div_self hs_pos.ne']
    exact ⟨by nlinarith, by nlinarith⟩
  have hcq_sum : ∑ i, cq i • W.gens[i] = polyCenter + s⁻¹ • (t - polyCenter) := by
    have h1 : ∑ i, cq i • W.gens[i] =
        ((polyAlphaFun W m).eval t / s) • polyVert W m +
        ((polyBetaFun W m).eval t / s) •
          polyVert W (polyNext W.gens.length W.one_le_gens_length m) := by
      have hexp : ∀ i : Fin W.gens.length, cq i • W.gens[i] =
          ((polyAlphaFun W m).eval t / s) • (polyVCoeff W.gens.length m i • W.gens[i]) +
          ((polyBetaFun W m).eval t / s) •
            (polyVCoeff W.gens.length (polyNext W.gens.length W.one_le_gens_length m) i •
              W.gens[i]) := fun i => by dsimp only [cq]; rw [add_smul, smul_smul, smul_smul]
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.smul_sum]; rfl
    rw [h1]
    have hpt := hbary.2.2 t
    have hγe : (polyGammaFun W m).eval t = 1 - s := by linarith
    rw [hγe] at hpt
    ext
    · have hx := congrArg Prod.fst hpt
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub] at hx ⊢
      field_simp [hs_pos.ne']; linarith
    · have hy := congrArg Prod.snd hpt
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_sub] at hy ⊢
      field_simp [hs_pos.ne']; linarith
  have hq_bd :
      dot2 (polyNormOut W m) ((polyCenter + s⁻¹ • (t - polyCenter)) - polyVert W m) = 0 := by
    have h1 : dot2 (polyNormOut W m) (t - polyVert W m) = -(1 - s) * polyDm W m := by
      have hge := polyGammaFun_eval W m t
      have hγe : (polyGammaFun W m).eval t = 1 - s := by linarith
      rw [hγe] at hge
      have := (eq_div_iff hDm_pos.ne').mp hge
      linarith
    have hrel : dot2 (polyNormOut W m) ((polyCenter + s⁻¹ • (t - polyCenter)) - polyVert W m) =
        s⁻¹ * (dot2 (polyNormOut W m) (t - polyVert W m) + (1 - s) * polyDm W m) := by
      simp only [polyDm, dot2_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp [hs_pos.ne']; ring
    rw [hrel, h1]; ring
  refine ⟨s, hs_pos, hs_lt1, by linarith, hcq_sum ▸ W.sum_smul_mem_hull hcq_Icc, hq_bd,
    cq, hcq_Icc, hcq_sum, fun i => ?_⟩
  dsimp only [polyRegFun, cq]
  rw [AffineFun.linComb3_eval]
  have hγe : (polyGammaFun W m).eval t = 1 - s := by linarith
  rw [hγe]; field_simp [hs_pos.ne']

private theorem poly_ray_scale_not_lt (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_nz : ∀ i : Fin W.gens.length, W.gens[i] ≠ (0, 0))
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    {t : ℝ × ℝ} {m : Fin (2 * W.gens.length)} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hlt : s₁ < s₂) (hq₁ : polyCenter + s₁⁻¹ • (t - polyCenter) ∈ W.hull)
    (hq₂_bd : dot2 (polyNormOut W m) ((polyCenter + s₂⁻¹ • (t - polyCenter)) - polyVert W m) = 0) :
    False := by
  have hbasics := poly_geom_basics W hK hW_nz hW_lt
  have hq₂_le := hbasics.2.2.1 m (polyCenter + s₁⁻¹ • (t - polyCenter)) hq₁
  have hrel : dot2 (polyNormOut W m) ((polyCenter + s₁⁻¹ • (t - polyCenter)) - polyVert W m) =
      (s₂ / s₁) * dot2 (polyNormOut W m) ((polyCenter + s₂⁻¹ • (t - polyCenter)) - polyVert W m) +
      (s₂ / s₁ - 1) * polyDm W m := by
    simp only [polyDm, dot2_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp [hs₁.ne', hs₂.ne']; ring
  rw [hrel, hq₂_bd, mul_zero, zero_add] at hq₂_le
  have hgt1 : 1 < s₂ / s₁ := (one_lt_div hs₁).mpr hlt
  have hDm : 0 < polyDm W m := hbasics.2.2.2.1 m
  nlinarith

private theorem poly_reg_agree (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_nz : ∀ i : Fin W.gens.length, W.gens[i] ≠ (0, 0))
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (reg₁ reg₂ : PolyReg W.gens.length) (t : ℝ × ℝ)
    (h1 : polyRegMem W reg₁ t) (h2 : polyRegMem W reg₂ t) (i : Fin W.gens.length) :
    (polyRegFun W reg₁ i).eval t = (polyRegFun W reg₂ i).eval t := by
  have hbasics := poly_geom_basics W hK hW_nz hW_lt
  have hbd_pt : ∀ reg, polyRegMem W reg t →
      (∃ m, dot2 (polyNormOut W m) (W.euclidProj t - polyVert W m) = 0) ∨
      (∃ m, reg = .inl m ∧ 0 < (polyGammaFun W m).eval t) := by
    intro reg hmem
    rcases reg with m | m | m
    · obtain ⟨_, _, hγ⟩ := (polyRegMem_tri_iff W m t).mp hmem
      rcases hγ.eq_or_lt with h0 | hpos
      · left
        refine ⟨m, ?_⟩
        have hpt := poly_reg_tri_sum W hK hW_nz hW_lt m t
        have ht_in : t ∈ W.hull :=
          hpt ▸ W.sum_smul_mem_hull (poly_reg_sound W hK hW_nz hW_lt (.inl m) t hmem).1
        rw [W.euclidProj_eq_self_of_mem ht_in]
        rw [polyGammaFun_eval] at h0
        have := (div_eq_zero_iff.mp h0.symm).resolve_right (hbasics.2.2.2.1 m).ne'
        linarith
      · exact Or.inr ⟨m, rfl, hpos⟩
    · left
      refine ⟨m, ?_⟩
      rw [← (poly_reg_sound W hK hW_nz hW_lt (.inr (.inl m)) t hmem).2,
        poly_reg_strip_sum W hK hW_nz hW_lt m t]
      unfold polyNormOut
      simp only [dot2_def, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]; ring
    · left
      refine ⟨m, ?_⟩
      rw [← (poly_reg_sound W hK hW_nz hW_lt (.inr (.inr m)) t hmem).2]
      have hp_eq : ∑ j, (polyRegFun W (.inr (.inr m)) j).eval t • W.gens[j] = polyVert W m :=
        Finset.sum_congr rfl fun j _ => by
          simp only [polyRegFun, AffineFun.const, AffineFun.eval, zero_mul, add_zero, zero_add]
      rw [hp_eq, sub_self]
      simp only [dot2_def, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]
  have hs1 := poly_reg_sound W hK hW_nz hW_lt reg₁ t h1
  have hs2 := poly_reg_sound W hK hW_nz hW_lt reg₂ t h2
  rcases hbd_pt reg₁ h1 with ⟨m, hmbd⟩ | ⟨m₁, rfl, hγ₁⟩
  · exact (congrFun ((poly_boundary_unique W hK hW_nz hW_lt m hs1.1
      (hs1.2.symm ▸ hmbd)).2 _ hs2.1 (hs2.2.trans hs1.2.symm)) i).symm
  · rcases hbd_pt reg₂ h2 with ⟨m, hmbd⟩ | ⟨m₂, rfl, hγ₂⟩
    · exact congrFun ((poly_boundary_unique W hK hW_nz hW_lt m hs2.1
        (hs2.2.symm ▸ hmbd)).2 _ hs1.1 (hs1.2.trans hs2.2.symm)) i
    · by_cases hto : t = polyCenter
      · subst hto
        have hγeq : ∀ m, (polyAlphaFun W m).eval polyCenter = 0 ∧
            (polyBetaFun W m).eval polyCenter = 0 ∧ (polyGammaFun W m).eval polyCenter = 1 := by
          intro m
          have hα0 : (polyAlphaFun W m).eval polyCenter = 0 := by
            rw [polyAlphaFun_eval]
            simp only [sub_self, det2_def, Prod.fst_zero, Prod.snd_zero, zero_mul, sub_self,
              zero_div]
          have hβ0 : (polyBetaFun W m).eval polyCenter = 0 := by
            rw [polyBetaFun_eval]
            simp only [sub_self, det2_def, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_self,
              zero_div]
          have hsum := (poly_bary_identities W hK hW_nz hW_lt m).2.1 polyCenter
          exact ⟨hα0, hβ0, by linarith⟩
        dsimp only [polyRegFun]
        rw [AffineFun.linComb3_eval, AffineFun.linComb3_eval,
          (hγeq m₁).1, (hγeq m₁).2.1, (hγeq m₁).2.2, (hγeq m₂).1, (hγeq m₂).2.1, (hγeq m₂).2.2]
        ring
      · obtain ⟨s₁, hs₁0, _, _, hq₁_hull, hq₁_bd, cq₁, hcq₁_Icc, hcq₁_sum, hval₁⟩ :=
          poly_reg_ray_boundary W hK hW_nz hW_lt hto m₁ h1 hγ₁
        obtain ⟨s₂, hs₂0, _, _, hq₂_hull, hq₂_bd, cq₂, hcq₂_Icc, hcq₂_sum, hval₂⟩ :=
          poly_reg_ray_boundary W hK hW_nz hW_lt hto m₂ h2 hγ₂
        have hs_eq : s₁ = s₂ := by
          rcases lt_trichotomy s₁ s₂ with hlt | heq | hgt
          · exact False.elim (poly_ray_scale_not_lt W hK hW_nz hW_lt hs₁0 hs₂0 hlt hq₁_hull hq₂_bd)
          · exact heq
          · exact False.elim (poly_ray_scale_not_lt W hK hW_nz hW_lt hs₂0 hs₁0 hgt hq₂_hull hq₁_bd)
        subst hs_eq
        have hcq_eq := (poly_boundary_unique W hK hW_nz hW_lt m₁ hcq₁_Icc
          (hcq₁_sum.symm ▸ hq₁_bd)).2 cq₂ hcq₂_Icc (hcq₂_sum.trans hcq₁_sum.symm)
        rw [hval₁ i, hval₂ i, hcq_eq]

private theorem exists_piecewiseAffine_lorenzProj_one (W : LorenzPolygon)
    (hK1 : W.gens.length = 1) :
    ∃ lam : Fin W.gens.length → (ℝ × ℝ) → ℝ,
      (∀ j t, 0 ≤ lam j t ∧ lam j t ≤ 1) ∧
      (∀ t, ∑ j, lam j t • W.gens[j] = W.euclidProj t) ∧
      ∀ j (u : ℝ), ∃ rep : RegionHalfplaneRep,
        rep.regions.length ≤ 6 * W.gens.length ∧
        (∀ hs ∈ rep.regions, hs.length ≤ 4) ∧
        ∀ t, u ≤ lam j t ↔ rep.mem t := by
  have hKpos : 0 < W.gens.length := W.one_le_gens_length
  have hW_eq : ∀ j : Fin W.gens.length, W.gens[j] = (1, 1) := fun j => by
    have hsum := W.sum_fin_gens
    rw [Finset.sum_eq_single j (fun i _ hi => absurd (Fin.ext (by omega)) hi)
      (fun h => absurd (Finset.mem_univ j) h)] at hsum
    exact hsum
  let lam : Fin W.gens.length → (ℝ × ℝ) → ℝ := fun _ t => min 1 (max 0 ((t.1 + t.2) / 2))
  refine ⟨lam, fun _ t => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩, fun t => ?_,
    fun _ u => ?_⟩
  · have hj0 : Fin W.gens.length := ⟨0, hKpos⟩
    have hsum_lam : ∑ j : Fin W.gens.length, lam j t • W.gens[j] = (lam hj0 t, lam hj0 t) := by
      rw [Finset.sum_eq_single hj0 (fun i _ hi => absurd (Fin.ext (by omega)) hi)
        (fun h => absurd (Finset.mem_univ _) h), hW_eq hj0]
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one]
    rw [hsum_lam]
    refine (W.euclidProj_eq_of_dot2_le ?_ ?_).symm
    · rw [← hsum_lam]
      exact W.sum_smul_mem_hull fun _ => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
    · rintro r ⟨c, hc, rfl⟩
      have hr_eq : ∑ i : Fin W.gens.length, c i • W.gens[i] = (c hj0, c hj0) := by
        rw [Finset.sum_eq_single hj0 (fun i _ hi => absurd (Fin.ext (by omega)) hi)
          (fun h => absurd (Finset.mem_univ _) h), hW_eq hj0]
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one]
      rw [hr_eq]
      simp only [dot2_def, Prod.fst_sub, Prod.snd_sub, lam]
      rcases le_total ((t.1 + t.2) / 2) 0 with h0 | h0
      · rw [max_eq_left h0, min_eq_right zero_le_one]; nlinarith [(hc hj0).1]
      · rcases le_total 1 ((t.1 + t.2) / 2) with h1 | h1
        · rw [max_eq_right h0, min_eq_left h1]; nlinarith [(hc hj0).2]
        · rw [max_eq_right h0, min_eq_right h1]; linarith
  · by_cases hu0 : u ≤ 0
    · refine ⟨⟨[[⟨0, 0, 1⟩]]⟩, by simp only [List.length_singleton]; omega,
        fun hs hhs => by
          simp only [List.mem_singleton] at hhs; subst hhs
          simp only [List.length_singleton]; omega,
        fun t => ?_⟩
      simp only [RegionHalfplaneRep.mem, List.mem_singleton, exists_eq_left, forall_eq,
        AffineHalfplane.mem, zero_mul, zero_add, zero_le_one, iff_true, lam]
      exact hu0.trans (le_min zero_le_one (le_max_left _ _))
    · by_cases hu1 : u ≤ 1
      · refine ⟨⟨[[⟨1 / 2, 1 / 2, -u⟩]]⟩, by simp only [List.length_singleton]; omega,
          fun hs hhs => by
            simp only [List.mem_singleton] at hhs; subst hhs
            simp only [List.length_singleton]; omega,
          fun t => ?_⟩
        simp only [RegionHalfplaneRep.mem, List.mem_singleton, exists_eq_left, forall_eq,
          AffineHalfplane.mem, lam, le_min_iff, le_max_iff]
        exact ⟨fun ⟨_, hmax⟩ => by rcases hmax with h | h <;> linarith,
          fun h => ⟨hu1, Or.inr (by linarith)⟩⟩
      · refine ⟨⟨[]⟩, by simp only [List.length_nil]; omega,
          fun _ h => by simp only [List.not_mem_nil] at h, fun t => ?_⟩
        simp only [RegionHalfplaneRep.mem, List.not_mem_nil, false_and, exists_false, iff_false,
          not_le, lam]
        exact (min_le_left _ _).trans_lt (lt_of_not_ge hu1)

private theorem exists_piecewiseAffine_lorenzProj_strict (W : LorenzPolygon)
    (hW_nz : ∀ i : Fin W.gens.length, W.gens[i] ≠ (0, 0))
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j]) :
    ∃ lam : Fin W.gens.length → (ℝ × ℝ) → ℝ,
      (∀ j t, 0 ≤ lam j t ∧ lam j t ≤ 1) ∧
      (∀ t, ∑ j, lam j t • W.gens[j] = W.euclidProj t) ∧
      ∀ j (u : ℝ), ∃ rep : RegionHalfplaneRep,
        rep.regions.length ≤ 6 * W.gens.length ∧
        (∀ hs ∈ rep.regions, hs.length ≤ 4) ∧
        ∀ t, u ≤ lam j t ↔ rep.mem t := by
  have hKpos : 0 < W.gens.length := W.one_le_gens_length
  by_cases hK1 : W.gens.length = 1
  · exact exists_piecewiseAffine_lorenzProj_one W hK1
  · have hK2 : 2 ≤ W.gens.length := by omega
    have hcover : ∀ t : ℝ × ℝ, ∃ reg : PolyReg W.gens.length, polyRegMem W reg t :=
      poly_reg_cover W hK2 hW_nz hW_lt
    let lam : Fin W.gens.length → (ℝ × ℝ) → ℝ := fun i t =>
      (polyRegFun W (Classical.choose (hcover t)) i).eval t
    have hlam_eq : ∀ reg t, polyRegMem W reg t → ∀ i, lam i t = (polyRegFun W reg i).eval t :=
      fun reg t hmem i =>
        poly_reg_agree W hK2 hW_nz hW_lt _ reg t (Classical.choose_spec (hcover t)) hmem i
    let allRegs : List (PolyReg W.gens.length) :=
      (List.finRange (2 * W.gens.length)).map Sum.inl ++
      (List.finRange (2 * W.gens.length)).map (Sum.inr ∘ Sum.inl) ++
      (List.finRange (2 * W.gens.length)).map (Sum.inr ∘ Sum.inr)
    have hallRegs_mem : ∀ reg, reg ∈ allRegs := by
      intro reg
      rcases reg with m | m | m
      · exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩))
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩))
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩)
    have hallRegs_len : allRegs.length = 6 * W.gens.length := by
      simp only [allRegs, List.length_append, List.length_map, List.length_finRange]
      omega
    refine ⟨lam,
      fun i t => (poly_reg_sound W hK2 hW_nz hW_lt _ t (Classical.choose_spec (hcover t))).1 i,
      fun t => (poly_reg_sound W hK2 hW_nz hW_lt _ t (Classical.choose_spec (hcover t))).2,
      fun i u => ?_⟩
    let rep : RegionHalfplaneRep :=
      ⟨allRegs.map fun reg => polyRegHps W reg ++ [(polyRegFun W reg i).geHalfplane u]⟩
    refine ⟨rep, by simp only [rep, List.length_map, hallRegs_len, le_rfl], fun hs hhs => ?_,
      fun t => ?_⟩
    · rcases List.mem_map.mp hhs with ⟨reg, _, rfl⟩
      rcases reg with m | m | m <;>
        simp only [polyRegHps, List.length_append, List.length_cons, List.length_nil] <;> omega
    · constructor
      · intro hu
        let reg := Classical.choose (hcover t)
        have hmem := Classical.choose_spec (hcover t)
        refine ⟨polyRegHps W reg ++ [(polyRegFun W reg i).geHalfplane u],
          List.mem_map.mpr ⟨reg, hallRegs_mem reg, rfl⟩, fun h hh => ?_⟩
        rcases List.mem_append.mp hh with hh1 | hh2
        · exact hmem h hh1
        · simp only [List.mem_singleton] at hh2
          subst hh2
          change 0 ≤ (polyRegFun W reg i).a * t.1 + (polyRegFun W reg i).b * t.2 +
            ((polyRegFun W reg i).c - u)
          have hval : (polyRegFun W reg i).eval t = lam i t := rfl
          unfold AffineFun.eval at hval
          linarith
      · rintro ⟨hs, hhs, ht_hs⟩
        rcases List.mem_map.mp hhs with ⟨reg, _, rfl⟩
        have hmem : polyRegMem W reg t := fun h hh => ht_hs h (List.mem_append_left _ hh)
        have hge := ht_hs ((polyRegFun W reg i).geHalfplane u)
          (List.mem_append_right _ (List.mem_singleton.mpr rfl))
        change 0 ≤ (polyRegFun W reg i).a * t.1 + (polyRegFun W reg i).b * t.2 +
          ((polyRegFun W reg i).c - u) at hge
        rw [hlam_eq reg t hmem i]
        unfold AffineFun.eval
        linarith

/-- Lemma 4 (Piecewise-affine projection coefficients, [SteinbergerZhang2026], Section 5,
pp. 4–5): for every probability Lorenz polygon `L`, there exist coefficient functions
`lam : Fin L.gens.length → ℝ² → [0, 1]` representing the Euclidean projection `L.euclidProj`
such that every threshold `{t | u ≤ lam j t}` is a union of at most `6 * L.gens.length` regions,
each defined by at most `4` affine half-plane inequalities. -/
theorem exists_piecewiseAffine_lorenzProj (L : LorenzPolygon) :
    ∃ lam : Fin L.gens.length → (ℝ × ℝ) → ℝ,
      (∀ j t, 0 ≤ lam j t ∧ lam j t ≤ 1) ∧
      (∀ t, ∑ j, lam j t • L.gens[j] = L.euclidProj t) ∧
      ∀ j (u : ℝ), ∃ rep : RegionHalfplaneRep,
        rep.regions.length ≤ 6 * L.gens.length ∧
        (∀ hs ∈ rep.regions, hs.length ≤ 4) ∧
        ∀ t, u ≤ lam j t ↔ rep.mem t := by
  classical
  obtain ⟨W, cls, hW_len, hW_hull, hW_nz, hW_lt, hcls_none, hcls_sum⟩ :=
    exists_strictSlope_equiv_lorenzPolygon L
  obtain ⟨μ, hμ_Icc, hμ_proj, hμ_rep⟩ :=
    exists_piecewiseAffine_lorenzProj_strict W hW_nz hW_lt
  have hproj_eq : ∀ t, W.euclidProj t = L.euclidProj t := fun t => by
    refine (L.euclidProj_eq_of_isMin (hW_hull ▸ W.euclidProj_mem t) fun r hr => ?_).symm
    exact W.euclidProj_isMin t r (hW_hull.symm ▸ hr)
  let lam : Fin L.gens.length → (ℝ × ℝ) → ℝ := fun j t =>
    match cls j with
    | none => 0
    | some k => μ k t
  refine ⟨lam, fun j t => ?_, fun t => ?_, fun j u => ?_⟩
  · dsimp only [lam]
    cases h : cls j
    · exact ⟨le_rfl, zero_le_one⟩
    · exact hμ_Icc _ t
  · rw [← hproj_eq t, ← hμ_proj t]
    have hsplit : ∀ k : Fin W.gens.length,
        μ k t • W.gens[k] =
          ∑ j : Fin L.gens.length, if cls j = some k then μ k t • L.gens[j] else (0, 0) := by
      intro k
      rw [← hcls_sum k, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rfl
      · simp only [Prod.mk_zero_zero, smul_zero]
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [lam]
    cases h : cls j with
    | none =>
      rw [zero_smul, hcls_none j h]
      refine (Finset.sum_eq_zero fun k _ => ?_).symm
      simp only [reduceCtorEq, ↓reduceIte]; rfl
    | some k =>
      rw [Finset.sum_eq_single k
        (fun k' _ hk' => by simp only [Option.some.injEq, hk'.symm, ↓reduceIte]; rfl)
        (fun hmem => absurd (Finset.mem_univ k) hmem)]
      simp only [↓reduceIte]
  · dsimp only [lam]
    cases h : cls j with
    | none =>
      have h1 : 1 ≤ L.gens.length := L.one_le_gens_length
      refine ⟨⟨[[⟨0, 0, -u⟩]]⟩, by simp only [List.length_singleton]; omega,
        fun hs hhs => by
          simp only [List.mem_singleton] at hhs; subst hhs
          simp only [List.length_singleton]; omega,
        fun t => ?_⟩
      simp only [RegionHalfplaneRep.mem, List.mem_singleton, exists_eq_left, forall_eq,
        AffineHalfplane.mem, zero_mul, zero_add]
      exact ⟨fun hu => by linarith, fun hu => by linarith⟩
    | some k =>
      obtain ⟨rep, hlen, h4, hiff⟩ := hμ_rep k u
      exact ⟨rep, hlen.trans (by omega), h4, hiff⟩

end Cslib.Analysis.Convex.LorenzHull
