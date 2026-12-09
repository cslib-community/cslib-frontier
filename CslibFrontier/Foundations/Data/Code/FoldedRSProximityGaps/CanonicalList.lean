/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Defs

import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.GeneralizedSingleton
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.GWLinearSystem
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.SymbolicGW
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Canonical Correlated-Agreement List Finiteness and Generalized-Singleton Size Bound

Finiteness and sharp generalized-Singleton cardinality bound for the canonical correlated-agreement
list `canonicalList P u t` of multiplicative Folded Reed–Solomon (FRS) codes, obtained by lifting
the symbolic Guruswami–Wang lower-triangular linear system to
`FractionRing (MvPolynomial (Fin ℓ) F)` and applying `frs_weighted_generalized_singleton`.

## Main results

* `Cslib.Code.FoldedRSProximityGaps.MStar_gwDMax_lt_t`: under the Guruswami–Wang threshold
  condition `gwD0 n k s r ≤ (s - r + 1) * t`, the sharp constant `MStar k s (gwDMax k r)` is
  strictly below `t`.
* `Cslib.Code.FoldedRSProximityGaps.frs_canonical_list_card_bound`: `canonicalList P u t` is
  finite with cardinality at most `(P.D.card - MStar P.k P.s (gwDMax P.k r)) / (t - MStar ...)`.
-/

public section

namespace Cslib.Code.FoldedRSProximityGaps

open scoped BigOperators
open Polynomial MvPolynomial Finset Matrix

/-- Under the Guruswami–Wang threshold condition `gwD0 n k s r ≤ (s - r + 1) * t`,
`MStar k s (gwDMax k r) < t`. -/
theorem MStar_gwDMax_lt_t {n k s r t : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (hr1 : 1 ≤ r) (hrs : r ≤ s)
    (hkn : k - 1 ≤ n * (s - r + 1)) (htlo : gwD0 n k s r ≤ (s - r + 1) * t) :
    MStar k s (gwDMax k r) < (t : ℝ) := by
  obtain ⟨_, hD0_ge_k, _, _⟩ := gw_params_arith hk hr1 hrs hkn
  have ht1 : 1 ≤ t := by
    by_contra h0
    push Not at h0
    have h0' : t = 0 := by omega
    rw [h0', mul_zero] at htlo
    omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  unfold MStar
  split_ifs with h0
  · exact ht_pos
  · have hd1 : 1 ≤ gwDMax k r := by omega
    have hst : k ≤ s * t := by
      have h1 : (s - r + 1) * t ≤ s * t := Nat.mul_le_mul_right t (by omega)
      omega
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    have hd_le_r1 : gwDMax k r ≤ r - 1 := Nat.min_le_left _ _
    have hds : gwDMax k r ≤ s := hd_le_r1.trans (by omega)
    have hden_pos : (0 : ℝ) < (s : ℝ) - (gwDMax k r : ℝ) + 1 := by
      have h1R : (gwDMax k r : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hds
      linarith
    apply max_lt
    · rw [div_lt_iff₀ hs_pos]
      have hstR : (k : ℝ) ≤ (s : ℝ) * (t : ℝ) := by exact_mod_cast hst
      linarith
    · rw [div_lt_iff₀ hden_pos]
      have hmul_le : (s - r + 1) * t ≤ (s - gwDMax k r + 1) * t :=
        Nat.mul_le_mul_right t (by omega)
      have hk_lt : k - gwDMax k r < (s - gwDMax k r + 1) * t := by omega
      have hk_le : gwDMax k r ≤ k := Nat.min_le_right _ _
      have h1R : ((k - gwDMax k r : ℕ) : ℝ) < (((s - gwDMax k r + 1) * t : ℕ) : ℝ) := by
        exact_mod_cast hk_lt
      push_cast [Nat.cast_sub hk_le, Nat.cast_sub hds] at h1R
      linarith

/-- Abstract-field helper for `frs_canonical_list_card_bound` (avoids unfolding `FractionRing`). -/
private theorem frs_canonical_list_card_bound_over_field
    {F K : Type*} [Field F] [DecidableEq F] [Field K]
    {ℓ p Δ r t : ℕ} (P : FRSParams F) (Φ : PolyFamily F ℓ p Δ)
    (hr1 : 1 ≤ r) (hrs : r ≤ P.s) (hkn : P.k - 1 ≤ P.D.card * (P.s - r + 1))
    (htlo : gwD0 P.D.card P.k P.s r ≤ (P.s - r + 1) * t) (hthi : t ≤ P.D.card)
    (u : Fin (p + 1) → P.D → Fin P.s → F)
    (ιR : MvPolynomial (Fin ℓ) F →+* K) (hιR_inj : Function.Injective ιR) :
    ∃ Lfin : Finset (Fin (p + 1) → F[X]), (Lfin : Set _) = canonicalList P u t ∧
      (Lfin.card : ℝ) ≤
        ((P.D.card : ℝ) - MStar P.k P.s (gwDMax P.k r)) /
          ((t : ℝ) - MStar P.k P.s (gwDMax P.k r)) := by
  classical
  let ιF : F →+* K := ιR.comp MvPolynomial.C
  have hιF_inj : Function.Injective ιF := fun _ _ h =>
    MvPolynomial.C_injective (Fin ℓ) F (hιR_inj h)
  have hMlt : MStar P.k P.s (gwDMax P.k r) < (t : ℝ) :=
    MStar_gwDMax_lt_t P.hs P.hk hr1 hrs hkn htlo
  have hden_pos : 0 < (t : ℝ) - MStar P.k P.s (gwDMax P.k r) := sub_pos.mpr hMlt
  have hbound_nn : 0 ≤ ((P.D.card : ℝ) - MStar P.k P.s (gwDMax P.k r)) /
      ((t : ℝ) - MStar P.k P.s (gwDMax P.k r)) := by
    apply div_nonneg _ (le_of_lt hden_pos)
    have htnR : (t : ℝ) ≤ (P.D.card : ℝ) := Nat.cast_le.mpr hthi
    linarith
  obtain ⟨a, e, he_lt, _, ha0_ge, hasucc_ge, _, he_nz, hid⟩ :=
    symbolic_gw_interpolation P Φ hr1 hrs hkn u
  let Ghat : (Fin (p + 1) → F[X]) → K[X] := fun g =>
    ∑ b : Fin (p + 1), Polynomial.C (ιR (Φ.φ b)) * (g b).map ιF
  have hGhat_inj : Function.Injective Ghat := by
    intro g1 g2 heq
    funext b
    ext n
    have hcoeff := congrArg (fun q : K[X] => q.coeff n) heq
    have h1 : ∀ g : Fin (p + 1) → F[X], (Ghat g).coeff n =
        ιR (∑ b' : Fin (p + 1), ((g b').coeff n) • Φ.φ b') := fun g => by
      change (Polynomial.lcoeff K n)
        (∑ b' : Fin (p + 1), Polynomial.C (ιR (Φ.φ b')) * (g b').map ιF) = _
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_map,
        MvPolynomial.smul_eq_C_mul, map_mul]
      change ιR (Φ.φ b') * ιR (MvPolynomial.C ((g b').coeff n)) =
        ιR (MvPolynomial.C ((g b').coeff n)) * ιR (Φ.φ b')
      ring
    rw [h1 g1, h1 g2] at hcoeff
    have hsub : ∑ b' : Fin (p + 1), ((g1 b').coeff n - (g2 b').coeff n) • Φ.φ b' = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
      exact hιR_inj hcoeff
    exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp Φ.lindep) _ hsub b)
  have hGhat_deg : ∀ g ∈ canonicalList P u t, Ghat g ∈ Polynomial.degreeLT K P.k := by
    intro g hg
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [Polynomial.mem_degreeLT]
    calc (Polynomial.C (ιR (Φ.φ b)) * (g b).map ιF).degree
        ≤ (Polynomial.C (ιR (Φ.φ b))).degree + ((g b).map ιF).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + (g b).degree := add_le_add Polynomial.degree_C_le Polynomial.degree_map_le
      _ < P.k := by
          rw [zero_add]
          exact Polynomial.mem_degreeLT.mp (hg.left b)
  have hGhat_agr : ∀ g ∈ canonicalList P u t, ∀ α ∈ corrAgreeSet P u g, ∀ j : Fin P.s,
      (Ghat g).eval (ιF (P.γ ^ (j : ℕ) * (α : F))) = ιR (symWord P Φ u α j) := by
    intro g _ α hα j
    simp only [Ghat, poly_eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      symWord, map_sum, map_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    have hgb := congrFun ((Finset.mem_filter.mp hα).right b) j
    simp only [frsEval] at hgb
    rw [← map_mul ιF, poly_eval_map_hom, hgb]
    rfl
  let LK : Matrix (Fin P.k) (Fin P.k) K := (gwSymbolicMatrix P a e).map ιR
  have hLK_entry : ∀ i u_idx : Fin P.k, LK i u_idx =
      if (u_idx : ℕ) ≤ (i : ℕ) then
        ∑ j : Fin r, ιR (a j.succ (e + (i : ℕ) - (u_idx : ℕ))) *
          ιR (MvPolynomial.C ((P.γ ^ (j : ℕ)) ^ (u_idx : ℕ)))
      else 0 := fun i u_idx => by
    simp only [LK, Matrix.map_apply, gwSymbolicMatrix]
    split_ifs with h
    · simp only [map_sum, map_mul]
    · exact map_zero ιR
  have hlin_K : ∀ g ∈ canonicalList P u t,
      (∀ i : Fin P.k,
        ∑ u_idx : Fin P.k, LK i u_idx * (Ghat g).coeff (u_idx : ℕ) = -ιR (a 0 (e + (i : ℕ)))) ∧
      ((∀ j : Fin r, a j.succ e = 0) → ιR (a 0 e) = 0) := by
    intro g hg
    have hres := gw_linear_system_of_agree P Φ hr1 hrs hkn htlo u a e he_lt ha0_ge hasucc_ge hid
      ιR hιF_inj (Ghat g) (hGhat_deg g hg) (corrAgreeSet P u g) hg.right (hGhat_agr g hg)
    refine ⟨fun i => ?_, hres.right⟩
    simpa only [hLK_entry] using hres.left i
  by_cases hsubA : ∀ j : Fin r, a j.succ e = 0
  · have ha0_ne : a 0 e ≠ 0 := by
      obtain ⟨j, hj⟩ := he_nz
      induction j using Fin.cases with
      | zero => exact hj
      | succ j' => exact absurd (hsubA j') hj
    have hempty : canonicalList P u t = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro g hg
      exact ha0_ne (hιR_inj ((hlin_K g hg).right hsubA |>.trans (map_zero ιR).symm))
    exact ⟨∅, by simp [hempty], by simpa using hbound_nn⟩
  · push Not at hsubA
    obtain ⟨Igood, d, hIgood_card, hd_le_dmax, hIgood_diag⟩ :=
      gw_symbolic_good_indices P a e hsubA
    have hLK_tri : ∀ i j : Fin P.k, (i : ℕ) < (j : ℕ) → LK i j = 0 := fun i j hij => by
      simp only [LK, Matrix.map_apply, gwSymbolicMatrix_isLowerTriangular P a e hij, map_zero]
    have hLK_diag : ∀ i ∈ Igood, LK i i ≠ 0 := fun i hi h0 =>
      hIgood_diag i hi (hιR_inj (h0.trans (map_zero ιR).symm))
    have hVker_dim : Module.finrank K (gwRowKer LK Igood) = d :=
      (gw_good_lower_tri_kernel_finrank LK Igood hIgood_card hLK_tri hLK_diag).right
    let PK : FRSParams K :=
      { s := P.s
        k := P.k
        γ := ιF P.γ
        D := P.D.image ιF
        hs := P.hs
        hk := P.hk
        hγ := fun h0 => P.hγ (hιF_inj (h0.trans (map_zero ιF).symm))
        hD := P.hD.image ιF
        hpow := fun _ _ h => P.hpow (hιF_inj (by simpa only [map_pow] using h))
        horb := fun p1 p2 h => by
          obtain ⟨α1, hα1, heq1⟩ := Finset.mem_image.mp p1.fst.property
          obtain ⟨α2, hα2, heq2⟩ := Finset.mem_image.mp p2.fst.property
          have h1 : ιF (P.γ ^ (p1.snd : ℕ) * α1) = ιF (P.γ ^ (p2.snd : ℕ) * α2) := by
            simpa only [map_mul, map_pow, heq1, heq2] using h
          have hinj :=
            P.horb (a₁ := (⟨α1, hα1⟩, p1.snd)) (a₂ := (⟨α2, hα2⟩, p2.snd)) (hιF_inj h1)
          have hfst : α1 = α2 := congrArg (fun x : P.D × Fin P.s => (x.fst : F)) hinj
          have hsnd : p1.snd = p2.snd := congrArg (fun x : P.D × Fin P.s => x.snd) hinj
          exact Prod.ext (Subtype.ext (by rw [← heq1, ← heq2, hfst])) hsnd
        hzero := fun h0 => by
          obtain ⟨α, hα, heq⟩ := Finset.mem_image.mp h0
          have hα0 : α = 0 := hιF_inj (heq.trans (map_zero ιF).symm)
          exact P.hzero (hα0 ▸ hα) }
    have hPK_card : PK.D.card = P.D.card := Finset.card_image_of_injective _ hιF_inj
    let preD : PK.D → P.D := fun β =>
      ⟨Classical.choose (Finset.mem_image.mp β.property),
        (Classical.choose_spec (Finset.mem_image.mp β.property)).left⟩
    have hpreD_eq : ∀ β : PK.D, ιF (preD β : F) = (β : K) :=
      fun β => (Classical.choose_spec (Finset.mem_image.mp β.property)).right
    have hpreD_ι : ∀ α : P.D, preD ⟨ιF (α : F), Finset.mem_image_of_mem ιF α.property⟩ = α :=
      fun α => Subtype.ext (hιF_inj (hpreD_eq ⟨ιF (α : F), Finset.mem_image_of_mem ιF α.property⟩))
    let wK : PK.D → Fin PK.s → K := fun β j => ιR (symWord P Φ u (preD β) j)
    have hfin_bound : ∀ F0 : Finset (Fin (p + 1) → F[X]),
        (F0 : Set _) ⊆ canonicalList P u t →
        (F0.card : ℝ) ≤
          ((P.D.card : ℝ) - MStar P.k P.s (gwDMax P.k r)) /
            ((t : ℝ) - MStar P.k P.s (gwDMax P.k r)) := by
      intro F0 hF0_sub
      by_cases hne : F0.Nonempty
      · let LsetK : Finset K[X] := F0.image Ghat
        have hLsetK_card : LsetK.card = F0.card := Finset.card_image_of_injective _ hGhat_inj
        have hLsetK_ne : LsetK.Nonempty := hne.image Ghat
        have hLsetK_deg : ∀ q ∈ LsetK, q ∈ Polynomial.degreeLT K PK.k := by
          intro q hq
          obtain ⟨g, hgF0, rfl⟩ := Finset.mem_image.mp hq
          exact hGhat_deg g (hF0_sub hgF0)
        have hvspan_le : vectorSpan K (LsetK : Set K[X]) ≤ gwRowKer LK Igood := by
          rw [vectorSpan_def, Submodule.span_le]
          rintro _ ⟨q1, hq1, q2, hq2, rfl⟩
          obtain ⟨g1, hg1, rfl⟩ := Finset.mem_image.mp hq1
          obtain ⟨g2, hg2, rfl⟩ := Finset.mem_image.mp hq2
          refine ⟨?_, (Polynomial.degreeLT K P.k).sub_mem
            (hGhat_deg g1 (hF0_sub hg1)) (hGhat_deg g2 (hF0_sub hg2))⟩
          change gwRowLinearMap LK Igood (Ghat g1 - Ghat g2) = 0
          rw [map_sub, sub_eq_zero]
          funext i
          change ∑ u_idx : Fin P.k, LK i.val u_idx * (Ghat g1).coeff (u_idx : ℕ) =
            ∑ u_idx : Fin P.k, LK i.val u_idx * (Ghat g2).coeff (u_idx : ℕ)
          rw [(hlin_K g1 (hF0_sub hg1)).left i.val, (hlin_K g2 (hF0_sub hg2)).left i.val]
        have hdegLT := degreeLT_finiteDimensional K P.k
        have : FiniteDimensional K (Polynomial.degreeLT K P.k) := hdegLT.left
        have : FiniteDimensional K (gwRowKer LK Igood) := FiniteDimensional.of_injective
          (Submodule.inclusion (inf_le_right : gwRowKer LK Igood ≤ Polynomial.degreeLT K P.k))
          (Submodule.inclusion_injective _)
        have haff_le_d : affDim K LsetK ≤ d := by
          rw [← hVker_dim]
          exact Submodule.finrank_mono hvspan_le
        have haff_le_dmax : affDim K LsetK ≤ gwDMax P.k r := haff_le_d.trans hd_le_dmax
        have hdmax_k : gwDMax P.k r ≤ P.k := Nat.min_le_right _ _
        have hdmax_s : gwDMax P.k r ≤ P.s := (Nat.min_le_left _ _).trans (by omega)
        have hsing := frs_weighted_generalized_singleton PK LsetK hLsetK_ne hLsetK_deg
          (haff_le_dmax.trans hdmax_s) (fun _ => 1) (fun _ => ⟨by norm_num, le_rfl⟩) wK
        have hsum_agr_ge :
            (F0.card : ℝ) * (t : ℝ) ≤ ∑ q ∈ LsetK, frsWeightedAgr PK (fun _ => 1) wK q := by
          rw [Finset.sum_image fun _ _ _ _ h => hGhat_inj h]
          calc (F0.card : ℝ) * (t : ℝ)
              = ∑ _g ∈ F0, (t : ℝ) := by simp
            _ ≤ ∑ g ∈ F0, frsWeightedAgr PK (fun _ => 1) wK (Ghat g) := by
                refine Finset.sum_le_sum fun g hg => ?_
                simp only [frsWeightedAgr, Finset.sum_const, nsmul_eq_mul, mul_one]
                let liftD : P.D → PK.D := fun α =>
                  ⟨ιF (α : F), Finset.mem_image_of_mem ιF α.property⟩
                have hlift_inj : Function.Injective liftD := fun _ _ h =>
                  Subtype.ext (hιF_inj (congrArg Subtype.val h))
                have hsub_agr : (corrAgreeSet P u g).image liftD ⊆ frsAgreeSet PK wK (Ghat g) := by
                  intro β hβ
                  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ
                  rw [frsAgreeSet, Finset.mem_filter]
                  refine ⟨Finset.mem_univ _, funext fun j => ?_⟩
                  simp only [frsEval, PK, liftD, wK, hpreD_ι α, ← map_pow ιF, ← map_mul ιF]
                  exact hGhat_agr g (hF0_sub hg) α hα j
                have hcard_ge : t ≤ (frsAgreeSet PK wK (Ghat g)).card :=
                  (hF0_sub hg).right.trans <|
                    (Finset.card_image_of_injective _ hlift_inj).symm.trans_le
                      (Finset.card_le_card hsub_agr)
                exact_mod_cast hcard_ge
        have hbiU_le :
            (∑ _α ∈ LsetK.biUnion (fun q => frsAgreeSet PK wK q), (1 : ℝ)) ≤ (P.D.card : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          have h1 : (LsetK.biUnion fun q => frsAgreeSet PK wK q).card ≤ PK.D.card :=
            (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
          rw [hPK_card] at h1
          exact_mod_cast h1
        have hM_mono : MStar P.k P.s (affDim K LsetK) ≤ MStar P.k P.s (gwDMax P.k r) :=
          MStar_mono P.hs haff_le_dmax hdmax_k hdmax_s
        have hF0_ge1 : (1 : ℝ) ≤ (F0.card : ℝ) := by exact_mod_cast hne.card_pos
        rw [hLsetK_card] at hsing
        have hcomb : (F0.card : ℝ) * (t : ℝ) ≤
            (P.D.card : ℝ) + ((F0.card : ℝ) - 1) * MStar P.k P.s (gwDMax P.k r) := by
          have h1 := mul_le_mul_of_nonneg_left hM_mono (by linarith : 0 ≤ (F0.card : ℝ) - 1)
          linarith
        rw [le_div_iff₀ hden_pos]
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        simpa using hbound_nn
    have hfin : (canonicalList P u t).Finite := by
      by_contra hinf
      let N : ℕ := Nat.floor (((P.D.card : ℝ) - MStar P.k P.s (gwDMax P.k r)) /
        ((t : ℝ) - MStar P.k P.s (gwDMax P.k r))) + 1
      obtain ⟨F0, hF0_sub, hF0_card⟩ := Set.Infinite.exists_subset_card_eq hinf N
      have hle := hfin_bound F0 hF0_sub
      rw [hF0_card] at hle
      have hgt : (((P.D.card : ℝ) - MStar P.k P.s (gwDMax P.k r)) /
          ((t : ℝ) - MStar P.k P.s (gwDMax P.k r))) < (N : ℝ) := by
        simpa [N] using Nat.lt_floor_add_one _
      linarith
    exact ⟨hfin.toFinset, hfin.coe_toFinset, hfin_bound hfin.toFinset (by rw [hfin.coe_toFinset])⟩

/-- Finiteness and generalized-Singleton size bound on the canonical correlated-agreement list
`canonicalList P u t`. -/
theorem frs_canonical_list_card_bound {F : Type*} [Field F] [DecidableEq F]
    {ℓ p Δ r t : ℕ} (P : FRSParams F) (Φ : PolyFamily F ℓ p Δ)
    (hr1 : 1 ≤ r) (hrs : r ≤ P.s) (hkn : P.k - 1 ≤ P.D.card * (P.s - r + 1))
    (htlo : gwD0 P.D.card P.k P.s r ≤ (P.s - r + 1) * t) (hthi : t ≤ P.D.card)
    (u : Fin (p + 1) → P.D → Fin P.s → F) :
    ∃ Lfin : Finset (Fin (p + 1) → F[X]), (Lfin : Set _) = canonicalList P u t ∧
      (Lfin.card : ℝ) ≤
        ((P.D.card : ℝ) - MStar P.k P.s (gwDMax P.k r)) /
          ((t : ℝ) - MStar P.k P.s (gwDMax P.k r)) :=
  frs_canonical_list_card_bound_over_field (K := FractionRing (MvPolynomial (Fin ℓ) F))
    P Φ hr1 hrs hkn htlo hthi u (algebraMap _ _) (IsFractionRing.injective _ _)

end Cslib.Code.FoldedRSProximityGaps
