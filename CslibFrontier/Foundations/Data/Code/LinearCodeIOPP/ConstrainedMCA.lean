/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
import CslibFrontier.Foundations.Data.Code.Johnson
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CoreEngine
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.WeightedCurveMCA
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Interleaved Johnson List Bound and Constrained Curve MCA

Proves the alphabet-independent interleaved Johnson list-size bound (Proposition 3) by reusing
`Cslib.Code.card_mul_sub_le_of_le_card_of_card_inter_le`, and combines it with weighted curve MCA
(`weighted_mca_curve_linear`) to establish constrained / out-of-domain curve correlated agreement
(Theorem 4) for arbitrary linear constraint maps `Φ : (ι → F) →ₗ[F] V`.

## Main results

* `Cslib.Code.LinearCodeIOPP.interleaved_johnson_list_bound`: alphabet-independent Johnson
  list-size bound `|T| ≤ johnsonListBound n d e` for interleaved linear codes.
* `Cslib.Code.LinearCodeIOPP.constrained_mca_curve_linear`: out-of-domain / linearly constrained
  degree-`r` curve correlated agreement with additive exception overhead `r * johnsonListBound`.

## References

* [S. M. Johnson, *A new upper bound for error-correcting codes*][Johnson1962]
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- **Proposition 3 (Alphabet-Independent Interleaved Johnson List-Size Bound).**
For every linear code `C` with `d ≤ minDist C` and every `e ≤ n` strictly inside the Johnson
bound `(1 - e/n)^2 > 1 - d/n`, any finite family `T` of distinct `κ`-tuples of codewords in `C`
having correlated agreement within `e` of `u : κ → ι → F` has size at most
`johnsonListBound n d e`. -/
theorem interleaved_johnson_list_bound
    {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ] [DecidableEq F]
    {C : Submodule F (ι → F)} {d e : ℕ}
    (hn : 0 < Fintype.card ι) (hd : 0 < d) (hdn : d ≤ Fintype.card ι)
    (he : e ≤ Fintype.card ι) (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (hη₂ : 0 < (1 - (e : ℝ) / Fintype.card ι) ^ 2 - (1 - (d : ℝ) / Fintype.card ι))
    (u : κ → ι → F) (T : Finset (κ → ι → F))
    (hT : ∀ v ∈ T, IsCorrAgree C e u v) :
    (T.card : ℝ) ≤ johnsonListBound (Fintype.card ι) d e := by
  classical
  have _ := hd
  set n := Fintype.card ι
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let agreeSet : (κ → ι → F) → Finset ι := fun v => Finset.univ.filter (fun i => ∀ j, u j i = v j i)
  have ha : ∀ v ∈ T, n - e ≤ (agreeSet v).card := by
    intro v hv
    have hcompl : (agreeSet v).card +
        (Finset.univ.filter (fun i : ι => ∃ j, u j i ≠ v j i)).card = n := by
      simpa only [agreeSet, n, not_forall, Finset.card_univ] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
          (p := fun i : ι => ∀ j, u j i = v j i)
    have hdis := (hT v hv).2
    omega
  have ht : ∀ v ∈ T, ∀ w ∈ T, v ≠ w → (agreeSet v ∩ agreeSet w).card ≤ n - d := by
    intro v hv w hw hvw
    have hex : ∃ j, v j ≠ w j := by
      by_contra hall
      push Not at hall
      exact hvw (funext hall)
    rcases hex with ⟨j₀, hj₀⟩
    have hdiff_mem : v j₀ - w j₀ ∈ C := C.sub_mem ((hT v hv).1 j₀) ((hT w hw).1 j₀)
    have hd_le : d ≤ hammingDist (v j₀ - w j₀) 0 :=
      le_hammingDist_zero_of_le_minDist hmin hdiff_mem (sub_ne_zero.mpr hj₀)
    have hsub : agreeSet v ∩ agreeSet w ⊆
        Finset.univ.filter (fun i : ι => (v j₀ - w j₀) i = (0 : ι → F) i) := by
      intro i hi
      rcases Finset.mem_inter.mp hi with ⟨hiv, hiw⟩
      have hv_eq := (Finset.mem_filter.mp hiv).2 j₀
      have hw_eq := (Finset.mem_filter.mp hiw).2 j₀
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [Pi.sub_apply, Pi.zero_apply, ← hv_eq, ← hw_eq, sub_self]⟩
    have hcompl := card_filter_eq_add_hammingDist (v j₀ - w j₀) 0
    have hle := Finset.card_le_card hsub
    omega
  have hnat := card_mul_sub_le_of_le_card_of_card_inter_le T agreeSet ha ht
  have hgap_nat : n * (n - d) ≤ (n - e) ^ 2 := by
    have h1 : (n : ℝ) * ((n : ℝ) - (d : ℝ)) < ((n : ℝ) - (e : ℝ)) ^ 2 := by
      have hmul := mul_pos hη₂ (sq_pos_of_pos hn_pos)
      have hident : ((1 - (e : ℝ) / n) ^ 2 - (1 - (d : ℝ) / n)) * (n : ℝ) ^ 2 =
          ((n : ℝ) - (e : ℝ)) ^ 2 - (n : ℝ) * ((n : ℝ) - (d : ℝ)) := by
        field_simp [hn_pos.ne']
      linarith
    have h2 : ((n * (n - d) : ℕ) : ℝ) < (((n - e) ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hdn, Nat.cast_sub he]
      exact h1
    exact le_of_lt (Nat.cast_lt.mp h2)
  have hreal : (T.card : ℝ) * (((n - e : ℕ) : ℝ) ^ 2 - (n : ℝ) * ((n - d : ℕ) : ℝ)) ≤
      (n : ℝ) * ((n - e - (n - d) : ℕ) : ℝ) := by
    have hcast : ((T.card * ((n - e) ^ 2 - n * (n - d)) : ℕ) : ℝ) ≤
        ((n * ((n - e) - (n - d)) : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_sub hgap_nat, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul] at hcast
    exact hcast
  have hdiff_le : ((n - e - (n - d) : ℕ) : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (by omega : n - e - (n - d) ≤ d)
  have hmul_le : (T.card : ℝ) * (((n : ℝ) - (e : ℝ)) ^ 2 - (n : ℝ) * ((n : ℝ) - (d : ℝ))) ≤
      (n : ℝ) * (d : ℝ) := by
    rw [Nat.cast_sub he, Nat.cast_sub hdn] at hreal
    have hnd_le : (n : ℝ) * ((n - e - (n - d) : ℕ) : ℝ) ≤ (n : ℝ) * (d : ℝ) :=
      mul_le_mul_of_nonneg_left hdiff_le hn_pos.le
    linarith
  unfold johnsonListBound
  rw [le_div_iff₀ hη₂]
  have hdiv : (T.card : ℝ) * ((1 - (e : ℝ) / n) ^ 2 - (1 - (d : ℝ) / n)) * (n : ℝ) ^ 2 ≤
      ((d : ℝ) / n) * (n : ℝ) ^ 2 := by
    have hL : (T.card : ℝ) * ((1 - (e : ℝ) / n) ^ 2 - (1 - (d : ℝ) / n)) * (n : ℝ) ^ 2 =
        (T.card : ℝ) * (((n : ℝ) - (e : ℝ)) ^ 2 - (n : ℝ) * ((n : ℝ) - (d : ℝ))) := by
      field_simp [hn_pos.ne']
    have hR : ((d : ℝ) / n) * (n : ℝ) ^ 2 = (n : ℝ) * (d : ℝ) := by
      field_simp [hn_pos.ne']
    linarith
  exact le_of_mul_le_mul_right hdiv (sq_pos_of_pos hn_pos)

/-- **Theorem 4 (Constrained / Out-of-Domain Curve Correlated Agreement).**
For any linear constraint map `Φ : (ι → F) →ₗ[F] V` and target tuple `y : Fin (r + 1) → V`,
under `(1 - e/n)^(r + 2) > 1 - d/n`, either there exists a correlated tuple `v` simultaneously
satisfying `Φ (v j) = y j` for all `j`, or every finite set `S ⊆ F` of challenges `β` admitting
`c ∈ C` within `e` of `curveEval u β` with `Φ c = ∑ β^j · y j` has cardinality at most
`curveMcaBound n d r 1 (n - e) + r · johnsonListBound n d e`. -/
theorem constrained_mca_curve_linear
    {F ι V : Type*} [Field F] [Fintype ι] [DecidableEq F]
    [AddCommGroup V] [Module F V]
    {C : Submodule F (ι → F)} {d e r : ℕ}
    (hn : 0 < Fintype.card ι) (hd : 0 < d) (hdn : d ≤ Fintype.card ι)
    (hr : 1 ≤ r) (he : e ≤ Fintype.card ι) (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (hη : 0 < (1 - (e : ℝ) / Fintype.card ι) ^ (r + 2) - (1 - (d : ℝ) / Fintype.card ι))
    (Φ : (ι → F) →ₗ[F] V) (u : Fin (r + 1) → ι → F) (y : Fin (r + 1) → V)
    (S : Finset F)
    (hS : ∀ β ∈ S, ∃ c ∈ C, hammingDist (curveEval u β) c ≤ e ∧
      Φ c = ∑ j : Fin (r + 1), β ^ (j : ℕ) • y j)
    (hno : ¬ ∃ v : Fin (r + 1) → ι → F, IsCorrAgree C e u v ∧ ∀ j, Φ (v j) = y j) :
    (S.card : ℝ) ≤
      curveMcaBound (Fintype.card ι) d r 1 (Fintype.card ι - e) +
        (r : ℝ) * johnsonListBound (Fintype.card ι) d e := by
  classical
  let S_exp := S.filter (fun β => ∃ v : Fin (r + 1) → ι → F,
    IsCorrAgree C e u v ∧ Φ (curveEval v β) = ∑ j : Fin (r + 1), β ^ (j : ℕ) • y j)
  let S_unexp := S \ S_exp
  have hS_split : S.card = S_unexp.card + S_exp.card := by
    have hsub : S_exp ⊆ S := Finset.filter_subset _ _
    have hle : S_exp.card ≤ S.card := Finset.card_le_card hsub
    have hsd : S_unexp.card = S.card - S_exp.card := Finset.card_sdiff_of_subset hsub
    omega
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hn
  have hη' : 0 < (((Fintype.card ι - e : ℕ) : ℝ) / ((1 : ℕ) * Fintype.card ι)) ^ (r + 2) -
      (1 - (d : ℝ) / Fintype.card ι) := by
    have hsub : ((Fintype.card ι - e : ℕ) : ℝ) / ((1 : ℕ) * Fintype.card ι) =
        1 - (e : ℝ) / Fintype.card ι := by
      rw [Nat.cast_sub he, Nat.cast_one, one_mul]; field_simp [hn_pos.ne']
    rw [hsub]; exact hη
  have hUnexp_le : (S_unexp.card : ℝ) ≤
      curveMcaBound (Fintype.card ι) d r 1 (Fintype.card ι - e) := by
    refine weighted_mca_curve_linear hn hd hdn hr one_pos (by omega) hmin
      (fun _ => 1) (fun _ => le_rfl) hη' u S_unexp (fun β hβ => ?_)
    have hβS : β ∈ S := (Finset.mem_sdiff.mp hβ).1
    have hβnot : β ∉ S_exp := (Finset.mem_sdiff.mp hβ).2
    rcases hS β hβS with ⟨c, hcC, hdist, hΦc⟩
    refine ⟨c, hcC, ?_, fun v hv hceq => ?_⟩
    · have hcompl := wtAgree_one_add_hammingDist (curveEval u β) c
      omega
    · exact hβnot (Finset.mem_filter.mpr ⟨hβS, v, isCorrAgree_of_wt_one he hv, hceq ▸ hΦc⟩)
  have hS_exp_wit : ∀ β ∈ S_exp, ∃ v : Fin (r + 1) → ι → F,
      IsCorrAgree C e u v ∧ Φ (curveEval v β) = ∑ j : Fin (r + 1), β ^ (j : ℕ) • y j :=
    fun β hβ => (Finset.mem_filter.mp hβ).2
  choose v_wit hv_corr hv_Φ using hS_exp_wit
  let T : Finset (Fin (r + 1) → ι → F) := S_exp.attach.image (fun p => v_wit p.val p.property)
  have hT_corr : ∀ v ∈ T, IsCorrAgree C e u v := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨⟨β, hβ⟩, _, rfl⟩
    exact hv_corr β hβ
  have hfiber_le : ∀ v ∈ T,
      (S_exp.filter (fun β =>
        Φ (curveEval v β) = ∑ j : Fin (r + 1), β ^ (j : ℕ) • y j)).card ≤ r := by
    intro v hv
    have hvcorr := hT_corr v hv
    have hex_ne : ∃ j, Φ (v j) ≠ y j := by
      by_contra hall
      push Not at hall
      exact hno ⟨v, hvcorr, hall⟩
    rcases hex_ne with ⟨j₀, hj₀⟩
    have hdiff_ne : Φ (v j₀) - y j₀ ≠ 0 := sub_ne_zero.mpr hj₀
    have hex_dual : ∃ ψ : V →ₗ[F] F, ψ (Φ (v j₀) - y j₀) ≠ 0 := by
      let b := Module.Basis.ofVectorSpace F V
      have hne_rep : b.repr (Φ (v j₀) - y j₀) ≠ 0 := by
        intro h0
        exact hdiff_ne (b.repr.injective (by simpa only [map_zero] using h0))
      have hex_idx : ∃ idx, b.repr (Φ (v j₀) - y j₀) idx ≠ 0 := by
        by_contra h
        push Not at h
        exact hne_rep (Finsupp.ext h)
      rcases hex_idx with ⟨idx, hidx⟩
      exact ⟨b.coord idx, hidx⟩
    rcases hex_dual with ⟨ψ, hψ⟩
    let uψ : Fin (r + 1) → Unit → F := fun j _ => ψ (Φ (v j))
    let vψ : Fin (r + 1) → Unit → F := fun j _ => ψ (y j)
    have hneψ : ∃ j, uψ j () ≠ vψ j () :=
      ⟨j₀, fun heq => hψ (by rw [map_sub, sub_eq_zero]; exact heq)⟩
    have hsub : S_exp.filter
        (fun β => Φ (curveEval v β) = ∑ j : Fin (r + 1), β ^ (j : ℕ) • y j) ⊆
        S_exp.filter (fun β => curveEval uψ β () = curveEval vψ β ()) := by
      intro β hβ
      rcases Finset.mem_filter.mp hβ with ⟨hβS, hβeq⟩
      refine Finset.mem_filter.mpr ⟨hβS, ?_⟩
      have hcv : curveEval v β = ∑ j : Fin (r + 1), β ^ (j : ℕ) • v j := by
        ext i
        simp only [curveEval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hL : ψ (Φ (curveEval v β)) = curveEval uψ β () := by
        rw [hcv, map_sum, map_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [map_smul, map_smul, smul_eq_mul]
      have hR : ψ (∑ j : Fin (r + 1), β ^ (j : ℕ) • y j) = curveEval vψ β () := by
        rw [map_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [map_smul, smul_eq_mul]
      rw [← hL, ← hR, hβeq]
    exact le_trans (Finset.card_le_card hsub)
      (card_agree_at_disagree_coord_le uψ vψ () hneψ S_exp)
  have hS_exp_le : S_exp.card ≤ r * T.card := by
    have hsub : S_exp ⊆ T.biUnion (fun v =>
        S_exp.filter (fun β => Φ (curveEval v β) = ∑ j : Fin (r + 1), β ^ (j : ℕ) • y j)) := by
      intro β hβ
      refine Finset.mem_biUnion.mpr ⟨v_wit β hβ, ?_, Finset.mem_filter.mpr ⟨hβ, hv_Φ β hβ⟩⟩
      exact Finset.mem_image.mpr ⟨⟨β, hβ⟩, Finset.mem_attach _ _, rfl⟩
    calc S_exp.card
        ≤ (T.biUnion (fun v => S_exp.filter
            (fun β => Φ (curveEval v β) = ∑ j : Fin (r + 1), β ^ (j : ℕ) • y j))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ v ∈ T, (S_exp.filter
            (fun β => Φ (curveEval v β) = ∑ j : Fin (r + 1), β ^ (j : ℕ) • y j)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ T, r := Finset.sum_le_sum hfiber_le
      _ = r * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hη₂ : 0 < (1 - (e : ℝ) / Fintype.card ι) ^ 2 - (1 - (d : ℝ) / Fintype.card ι) := by
    have h1me_nn : 0 ≤ 1 - (e : ℝ) / Fintype.card ι := by
      have : (e : ℝ) / Fintype.card ι ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr he)
      linarith
    have h1me_le1 : 1 - (e : ℝ) / Fintype.card ι ≤ 1 := by
      have : 0 ≤ (e : ℝ) / Fintype.card ι := by positivity
      linarith
    have hpow : (1 - (e : ℝ) / Fintype.card ι) ^ (r + 2) ≤
        (1 - (e : ℝ) / Fintype.card ι) ^ 2 := by
      rw [pow_add]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h1me_nn h1me_le1)
    linarith
  have hT_le := interleaved_johnson_list_bound hn hd hdn he hmin hη₂ u T hT_corr
  have hS_exp_real : (S_exp.card : ℝ) ≤ (r : ℝ) * johnsonListBound (Fintype.card ι) d e := by
    calc (S_exp.card : ℝ) ≤ (r : ℝ) * (T.card : ℝ) := by exact_mod_cast hS_exp_le
      _ ≤ (r : ℝ) * johnsonListBound (Fintype.card ι) d e :=
          mul_le_mul_of_nonneg_left hT_le (Nat.cast_nonneg r)
  have hS_real : (S.card : ℝ) = (S_unexp.card : ℝ) + (S_exp.card : ℝ) := by
    exact_mod_cast hS_split
  linarith

end Cslib.Code.LinearCodeIOPP
