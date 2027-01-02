/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.RazSafra.Hyperplane
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.Combinatorics.SetFamily.PairwiseIntersection
import CslibFrontier.Foundations.Data.Code.Johnson
import CslibFrontier.Foundations.Data.Code.RazSafra.HyperplaneClique
import CslibFrontier.Foundations.Data.Finset.SumSubadd
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-dimensional Raz–Safra low-degree test soundness

Formalizes `PlaneTable`, the shared real-threshold Johnson bound, arbitrary-dimension pruned-core
clique extraction, and intermediate three-dimensional (`m = 3`) base soundness theorems for the
Raz–Safra subconstant-error low-degree test (intermediate infrastructure for the arbitrary-dimension
Raz–Safra low-degree test; intermediate arguments adapted from R. Raz and S. Safra, Proc. 29th ACM
STOC 1997, pp. 475–484, DOI 10.1145/258533.258641; D. Moshkovitz and R. Raz, J. ACM 57(5),
Art. 29, 2010, DOI 10.1145/1754399.1754402; ECCC TR08-071, Section 3.3 p. 19, Section 10.1
Theorem 18 p. 72 noting Raz–Safra [30], and Appendix B Theorem 21 pp. 134–135).

## Main definitions

* `Cslib.Code.RazSafra.PlaneTable`: table assigning a degree-`≤ d` function to every affine plane,
  together with `PlaneTable.Consistent` and `PlaneTable.AgreesWith`.

## Main results

* `Cslib.Code.RazSafra.card_heavy_mul_le_of_card_inter_le`: shared real-threshold Johnson bound
  for families of dense agreement sets with bounded pairwise intersections.
* `Cslib.Code.RazSafra.exists_clique_of_badPairs_le`: pruned-core clique extraction in any
  dimension `k + 3`.
* `Cslib.Code.RazSafra.sum_consistent_le_of_badPairs_gt`: degree-splitting consistency bound in
  any dimension `k + 3`.
* `Cslib.Code.RazSafra.threeDim_hyperplane_residual_consistent_le`: residual consistency bound on
  hyperplanes in `F ^ 3` outside all `τ`-heavy degree-`≤ d` polynomials.
* `Cslib.Code.RazSafra.threeDim_planeVsPlane_soundness`: 3D plane-vs-plane soundness with
  `10 * √((d + 1) / |F|)` error.
* `Cslib.Code.RazSafra.threeDim_pointVsPlane_list_error`: 3D point-vs-plane list-decoding error
  bound `(θ + 4 * ((d + 1) / |F|) ^ (1 / 4))`.
* `Cslib.Code.RazSafra.threeDim_pointVsPlane_soundness`: 3D single-polynomial point-vs-plane
  soundness with `5 * ((d + 1) / |F|) ^ (1 / 4)` error.

## References

* R. Raz and S. Safra, *A Sub-Constant Error-Probability Low-Degree Test, and a Sub-Constant
  Error-Probability PCP Characterization of NP*, Proc. 29th ACM STOC (1997), pp. 475–484,
  DOI 10.1145/258533.258641.
* D. Moshkovitz and R. Raz, *Two-Query PCP with Subconstant Error*, J. ACM 57(5), Art. 29 (2010),
  DOI 10.1145/1754399.1754402; ECCC Report TR08-071 (2008), Section 3.3 (p. 19), Section 10.1
  Theorem 18 (p. 72, noting Raz–Safra [30]), and Appendix B Theorem 21 (pp. 134–135).
* Directly imports `CslibFrontier/Foundations/Data/Code/RazSafra/Hyperplane.lean` (Samuel
  Schlesinger), `CslibFrontier/Foundations/Data/Code/RazSafra/HyperplaneClique.lean` (Samuel
  Schlesinger), `CslibFrontier/Foundations/Data/Code/Johnson.lean` (Samuel Schlesinger, Christian
  Reitwiessner), `CslibFrontier/Foundations/Combinatorics/SetFamily/PairwiseIntersection.lean`
  (Christian Reitwiessner, Samuel Schlesinger),
  `CslibFrontier/Foundations/Data/Finset/SumSubadd.lean` (Samuel Schlesinger, Phillipp Schoppmann),
  `CslibFrontier/Tactic/FinsetCard.lean` (Samuel Schlesinger),
  `CslibFrontier/Tactic/LinarithCast.lean` (Samuel Schlesinger), and `CslibFrontier/Init.lean`
  (Samuel Schlesinger).
-/

public section

namespace Cslib.Code.RazSafra

open Finset MvPolynomial Cslib.Code Cslib.LinearAlgebra Cslib.ForMathlib.Finset
open scoped BigOperators Matrix

/-! ### Plane tables -/

section PlaneTableDefs

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}

/-- A plane table assigning a degree-`≤ d` function to every affine plane in `F ^ m`. -/
structure PlaneTable (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m d : ℕ) where
  /-- Function assigned to each affine plane. -/
  eval : AffinePlane F m → (Fin m → F) → F
  /-- Each plane entry has total degree at most `d`. -/
  isDegLe : ∀ P, IsDegLeOnFlat P d (eval P)

/-- Two plane entries are consistent if they agree on every point of `P₁ ∩ P₂`. -/
def PlaneTable.Consistent (T : PlaneTable F m d) (P₁ P₂ : AffinePlane F m) : Prop :=
  ∀ x ∈ P₁.points ∩ P₂.points, T.eval P₁ x = T.eval P₂ x

/-- Defining equivalence for `PlaneTable.Consistent`. -/
@[simp, scoped grind =]
theorem PlaneTable.consistent_iff (T : PlaneTable F m d) (P₁ P₂ : AffinePlane F m) :
    T.Consistent P₁ P₂ ↔ ∀ x ∈ P₁.points ∩ P₂.points, T.eval P₁ x = T.eval P₂ x := by rfl

instance (T : PlaneTable F m d) (P₁ P₂ : AffinePlane F m) : Decidable (T.Consistent P₁ P₂) :=
  decidable_of_iff _ (T.consistent_iff P₁ P₂).symm

/-- `T.eval P` agrees with a global function `g` on every point of `P`. -/
def PlaneTable.AgreesWith (T : PlaneTable F m d) (P : AffinePlane F m) (g : (Fin m → F) → F) :
    Prop :=
  ∀ x ∈ P.points, T.eval P x = g x

/-- Defining equivalence for `PlaneTable.AgreesWith`. -/
@[simp, scoped grind =]
theorem PlaneTable.agreesWith_iff (T : PlaneTable F m d) (P : AffinePlane F m)
    (g : (Fin m → F) → F) : T.AgreesWith P g ↔ ∀ x ∈ P.points, T.eval P x = g x := by rfl

instance (T : PlaneTable F m d) (P : AffinePlane F m) (g : (Fin m → F) → F) :
    Decidable (T.AgreesWith P g) :=
  decidable_of_iff _ (T.agreesWith_iff P g).symm

end PlaneTableDefs

/-! ### Shared real-threshold Johnson bound and three-dimensional base soundness -/

section ThreeDimBase

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k d : ℕ}

/-- **Real-threshold Johnson bound.** If each `g ∈ L` has an agreement set `S g ⊆ ι` of size at
least `τ * |ι|`, distinct members meet in at most `(d / q) * |ι|` elements, and
`r * d ≤ τ ^ 2 * q`, then `#L * ((r - 1) * τ) ≤ r`. -/
theorem card_heavy_mul_le_of_card_inter_le {κ ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (L : Finset κ) (S : κ → Finset ι) {d q r : ℕ} (hq : 0 < q) {τ : ℝ}
    (hrd : (r : ℝ) * (d : ℝ) ≤ τ ^ 2 * (q : ℝ))
    (hS_ge : ∀ g ∈ L, τ * (Fintype.card ι : ℝ) ≤ (#(S g) : ℝ))
    (hS_inter : ∀ g₁ ∈ L, ∀ g₂ ∈ L, g₁ ≠ g₂ → q * #(S g₁ ∩ S g₂) ≤ d * Fintype.card ι) :
    (#L : ℝ) * (((r - 1 : ℕ) : ℝ) * τ) ≤ (r : ℝ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  by_cases hτ : 0 < τ
  swap
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_gt hτ))).trans
      (Nat.cast_nonneg _)
  set N := Fintype.card ι
  set a := Nat.ceil (τ * (N : ℝ))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  have ha : τ * (N : ℝ) ≤ (a : ℝ) := Nat.le_ceil _
  have ha_pos : (0 : ℝ) < a := lt_of_lt_of_le (by positivity) ha
  have hsub := card_mul_sub_le_of_le_card_of_card_inter_le L S (a := a) (t := d * N / q)
    (fun g hg => Nat.ceil_le.mpr (hS_ge g hg))
    (fun g₁ h₁ g₂ h₂ hne => (Nat.le_div_iff_mul_le hq).mpr (by
      rw [mul_comm]
      exact hS_inter g₁ h₁ g₂ h₂ hne))
  have hrt : r * (N * (d * N / q)) ≤ a ^ 2 := by
    refine Nat.le_of_mul_le_mul_left ?_ hq
    calc q * (r * (N * (d * N / q))) = r * N * (q * (d * N / q)) := by ring
      _ ≤ r * N * (d * N) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ = r * d * N ^ 2 := by ring
      _ ≤ q * a ^ 2 := by
          have hsq : (τ * (N : ℝ)) ^ 2 ≤ (a : ℝ) ^ 2 := by
            have : 0 ≤ τ * (N : ℝ) := by positivity
            nlinarith
          have hreal : ((r : ℝ) * (d : ℝ)) * (N : ℝ) ^ 2 ≤ (q : ℝ) * (a : ℝ) ^ 2 :=
            (mul_le_mul_of_nonneg_right hrd (sq_nonneg _)).trans
              ((by ring : τ ^ 2 * (q : ℝ) * (N : ℝ) ^ 2 = (q : ℝ) * (τ * (N : ℝ)) ^ 2) ▸
                mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
          exact_mod_cast hreal
  have hra : (r - 1) * a ^ 2 ≤ r * (a ^ 2 - N * (d * N / q)) := by
    have hle : N * (d * N / q) ≤ a ^ 2 := (Nat.le_mul_of_pos_left _ hr).trans hrt
    zify [Nat.one_le_of_lt hr, hle] at hrt ⊢
    nlinarith
  have hmul : (#L : ℝ) * (((r - 1 : ℕ) : ℝ) * (a : ℝ) ^ 2) ≤ (r : ℝ) * (N : ℝ) * (a : ℝ) := by
    have hnat : #L * ((r - 1) * a ^ 2) ≤ r * N * a := by
      calc #L * ((r - 1) * a ^ 2) ≤ #L * (r * (a ^ 2 - N * (d * N / q))) :=
            Nat.mul_le_mul_left _ hra
        _ = r * (#L * (a ^ 2 - N * (d * N / q))) := by ring
        _ ≤ r * (N * (a - d * N / q)) := Nat.mul_le_mul_left r hsub
        _ ≤ r * (N * a) := Nat.mul_le_mul_left r (Nat.mul_le_mul_left N (Nat.sub_le _ _))
        _ = r * N * a := by ring
    exact_mod_cast hnat
  have hdiv : (#L : ℝ) * (((r - 1 : ℕ) : ℝ) * (a : ℝ)) ≤ (r : ℝ) * (N : ℝ) :=
    le_of_mul_le_mul_right (by linarith) ha_pos
  have hfin : (#L : ℝ) * (((r - 1 : ℕ) : ℝ) * τ) * (N : ℝ) ≤ (r : ℝ) * (N : ℝ) := by
    calc (#L : ℝ) * (((r - 1 : ℕ) : ℝ) * τ) * (N : ℝ)
        = (#L : ℝ) * (((r - 1 : ℕ) : ℝ) * (τ * (N : ℝ))) := by ring
      _ ≤ (#L : ℝ) * (((r - 1 : ℕ) : ℝ) * (a : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _))
            (Nat.cast_nonneg _)
      _ ≤ (r : ℝ) * (N : ℝ) := hdiv
  exact le_of_mul_le_mul_right hfin hN_pos

private theorem exists_disjoint_cover {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (G : ι → Finset α) :
    ∃ D : ι → Finset α, (∀ i ∈ s, D i ⊆ G i) ∧
      (s : Set ι).PairwiseDisjoint D ∧ s.biUnion D = s.biUnion G := by
  classical
  obtain ⟨B, hB_le, hB_sup, hB_disj⟩ := Fintype.exists_disjointed_le fun i : s => G i.val
  let D i := if hi : i ∈ s then B ⟨i, hi⟩ else ∅
  refine ⟨D, fun i hi => by simpa [D, hi] using hB_le ⟨i, hi⟩, fun i hi j hj hij => by
      simpa [Function.onFun, D, mem_coe.mp hi, mem_coe.mp hj] using
        hB_disj (ne_of_apply_ne Subtype.val hij), Finset.ext fun x => by
    rw [mem_biUnion, ← (show (∃ i, ∃ hi : i ∈ s, x ∈ B ⟨i, hi⟩) ↔ x ∈ s.biUnion G by
      simpa [mem_sup, Subtype.exists, mem_biUnion] using Finset.ext_iff.mp hB_sup x)]
    exact ⟨fun ⟨i, hi, hx⟩ => ⟨i, hi, by simpa [D, hi] using hx⟩,
      fun ⟨i, hi, hx⟩ => ⟨i, hi, by simpa [D, hi] using hx⟩⟩⟩

omit [DecidableEq F] in
private theorem one_lt_two_mul_sqrt_of_lt_two_mul_add_two (h : Fintype.card F < 2 * d + 2) :
    1 < 2 * Real.sqrt ((d + 1 : ℝ) / (Fintype.card F : ℝ)) ∧
      1 < 2 * Real.sqrt (Real.sqrt ((d + 1 : ℝ) / (Fintype.card F : ℝ))) := by
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hgt : (1 / 2 : ℝ) < (d + 1 : ℝ) / (Fintype.card F : ℝ) := by
    rw [div_lt_div_iff₀ (by norm_num) hq_pos]
    cast_linarith [h]
  have h1 : (1 : ℝ) < 2 * Real.sqrt ((d + 1 : ℝ) / (Fintype.card F : ℝ)) := by
    have hsq : (1 : ℝ) ^ 2 < (2 * Real.sqrt ((d + 1 : ℝ) / (Fintype.card F : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    nlinarith [Real.sqrt_nonneg ((d + 1 : ℝ) / (Fintype.card F : ℝ))]
  have h2 : (1 : ℝ) < 2 * Real.sqrt (Real.sqrt ((d + 1 : ℝ) / (Fintype.card F : ℝ))) := by
    have hsq : (1 : ℝ) ^ 2 <
        (2 * Real.sqrt (Real.sqrt ((d + 1 : ℝ) / (Fintype.card F : ℝ)))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
      linarith
    nlinarith [Real.sqrt_nonneg (Real.sqrt ((d + 1 : ℝ) / (Fintype.card F : ℝ)))]
  exact ⟨h1, h2⟩

/-- **Pruned-core clique extraction.** In any dimension `k + 3`, if `S` carries degree-`≤ d`
functions `h` with at most `#S ^ 2 / 16` inconsistent ordered pairs and `2 * (d + 1) * N < q * #S`,
then the pruned core `S' ⊆ S` has `3 * #S ≤ 4 * #S'` and is an exact consistent clique. -/
theorem exists_clique_of_badPairs_le (S : Finset (AffineHyperplane F (k + 3)))
    (h : AffineHyperplane F (k + 3) → (Fin (k + 3) → F) → F)
    (hdeg : ∀ H ∈ S, IsDegLeOnHyperplane H d (h H))
    (hbad : 16 * (∑ u ∈ S, #{v ∈ S | ¬ ∀ x ∈ u.points ∩ v.points, h u x = h v x}) ≤ #S ^ 2)
    (hsize : 2 * (d + 1) * Fintype.card (AffineHyperplane F (k + 3)) < Fintype.card F * #S) :
    ∃ S' ⊆ S, 3 * #S ≤ 4 * #S' ∧
      ∀ H₁ ∈ S', ∀ H₂ ∈ S', ∀ x ∈ H₁.points ∩ H₂.points, h H₁ x = h H₂ x := by
  classical
  let Cons (u v : AffineHyperplane F (k + 3)) : Prop := ∀ x ∈ u.points ∩ v.points, h u x = h v x
  let S' := S.filter fun u => 4 * #{v ∈ S | ¬ Cons u v} ≤ #S
  let Bad := S.filter fun u => #S < 4 * #{v ∈ S | ¬ Cons u v}
  have hS_pos : 0 < #S := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) hsize)
  have hBad_card : 4 * #Bad ≤ #S := by
    have h1 : 4 * (#Bad * #S) ≤ #S * #S := by
      calc 4 * (#Bad * #S) = ∑ _u ∈ Bad, 4 * #S := by rw [sum_const, smul_eq_mul]; ring
        _ ≤ ∑ u ∈ Bad, 16 * #{v ∈ S | ¬ Cons u v} := Finset.sum_le_sum fun u hu => by
            have := (mem_filter.mp hu).2
            omega
        _ ≤ 16 * ∑ u ∈ S, #{v ∈ S | ¬ Cons u v} := by
            rw [← mul_sum]
            exact Nat.mul_le_mul_left 16 (Finset.sum_le_sum_of_subset (filter_subset _ S))
        _ ≤ #S * #S := by rw [← sq]; exact hbad
    exact Nat.le_of_mul_le_mul_right (by linarith) hS_pos
  have hpart : #S' + #Bad = #S := by
    simpa only [S', Bad, not_le] using
      card_filter_add_card_filter_not (s := S) (p := fun u => 4 * #{v ∈ S | ¬ Cons u v} ≤ #S)
  refine ⟨S', filter_subset _ S, by omega, fun u hu v hv => ?_⟩
  by_contra hnc
  have hdis : ∃ x ∈ u.points ∩ v.points, h u x ≠ h v x := by
    push Not at hnc
    exact hnc
  let Com := S.filter fun w => Cons u w ∧ Cons v w
  have hCom_ge : #S ≤ 2 * #Com := by
    have hu4 := (mem_filter.mp hu).2
    have hv4 := (mem_filter.mp hv).2
    rw [show Com = S.filter (Cons u) ∩ S.filter (Cons v) from filter_and ..]
    rw [show (S.filter fun w => ¬ Cons u w) = S \ S.filter (Cons u) from filter_not ..] at hu4
    rw [show (S.filter fun w => ¬ Cons v w) = S \ S.filter (Cons v) from filter_not ..] at hv4
    finset_card
  have hCom_le : Fintype.card F * #Com ≤ (d + 1) * Fintype.card (AffineHyperplane F (k + 3)) :=
    (Nat.mul_le_mul_left _ (card_le_card fun w hw => by
      simp only [Com, mem_filter, mem_univ, true_and] at hw ⊢
      intro x hx
      have hx12 := mem_inter.mp (mem_inter.mp hx).1
      have hx3 := (mem_inter.mp hx).2
      exact (hw.2.1 x (mem_inter.mpr ⟨hx12.1, hx3⟩)).trans
        (hw.2.2 x (mem_inter.mpr ⟨hx12.2, hx3⟩)).symm)).trans
      (card_agreeOn_inter_hyperplanes_le
        (hdeg u (filter_subset _ S hu)) (hdeg v (filter_subset _ S hv)) hdis)
  have hmul := Nat.mul_le_mul_left (Fintype.card F) hCom_ge
  linarith

private theorem card_hyperplanes_agree_two_reedMuller_le {g₁ g₂ : (Fin (k + 3) → F) → F}
    (hg₁ : g₁ ∈ reedMuller F (k + 3) d) (hg₂ : g₂ ∈ reedMuller F (k + 3) d) (hne : g₁ ≠ g₂) :
    Fintype.card F * #{H : AffineHyperplane F (k + 3) | ∀ x ∈ H.points, g₁ x = g₂ x} ≤
      d * Fintype.card (AffineHyperplane F (k + 3)) := by
  set q := Fintype.card F
  have hq1 : 1 < q := Fintype.one_lt_card
  let S := univ.filter fun H : AffineHyperplane F (k + 3) => ∀ x ∈ H.points, g₁ x = g₂ x
  let A := univ.filter fun x : Fin (k + 3) → F => g₁ x = g₂ x
  have hdc : #S * q ^ (k + 2) * (q - 1) ≤ #A * (q ^ (k + 3) - 1) := by
    have h1 : #S * q ^ (k + 2) = ∑ H ∈ S, #(A ∩ H.points) := by
      rw [← smul_eq_mul, ← sum_const]
      refine Finset.sum_congr rfl fun H hH => ?_
      rw [inter_eq_right.mpr fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hH).2 x hx⟩,
        H.card_points]
    rw [h1, sum_card_inter_hyperplane A S, sum_mul]
    refine (Finset.sum_le_sum fun x _ => (Nat.mul_le_mul_right (q - 1)
      (card_le_card fun H hH => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hH).2⟩)).trans
      (card_hyperplanes_through_point_mul x).le).trans (by rw [sum_const, smul_eq_mul])
  have hA : #A ≤ d * q ^ (k + 2) := card_reedMuller_eq_le hg₁ hg₂ hne
  have hmul : (q * #S) * (q ^ (k + 2) * (q - 1)) ≤
      (d * Fintype.card (AffineHyperplane F (k + 3))) * (q ^ (k + 2) * (q - 1)) := by
    calc (q * #S) * (q ^ (k + 2) * (q - 1)) = q * (#S * q ^ (k + 2) * (q - 1)) := by ring
      _ ≤ q * (#A * (q ^ (k + 3) - 1)) := Nat.mul_le_mul_left q hdc
      _ ≤ q * ((d * q ^ (k + 2)) * (q ^ (k + 3) - 1)) :=
          Nat.mul_le_mul_left q (Nat.mul_le_mul_right _ hA)
      _ = d * (q * (q ^ (k + 3) - 1)) * q ^ (k + 2) := by ring
      _ = (d * Fintype.card (AffineHyperplane F (k + 3))) * (q ^ (k + 2) * (q - 1)) := by
          rw [← card_affineHyperplane_mul]
          ring
  exact Nat.le_of_mul_le_mul_right hmul
    (Nat.mul_pos (pow_pos Fintype.card_pos _) (Nat.sub_pos_of_lt hq1))

private theorem exists_heavy_hyperplane_cover
    (T : PlaneTable F 3 d) {c : ℝ} (hc : 2 ≤ c ^ 2) :
    let q := Fintype.card F
    let N := Fintype.card (AffineHyperplane F 3)
    let τ : ℝ := c * Real.sqrt ((d + 1 : ℝ) / q)
    let C (g : (Fin 3 → F) → F) := univ.filter fun H : AffineHyperplane F 3 =>
      ∀ x ∈ H.points, T.eval H.toPlane x = g x
    (∀ H, IsDegLeOnHyperplane H d (T.eval H.toPlane)) ∧
    ∃ Gbig : Finset ((Fin 3 → F) → F),
      (∀ g, g ∈ Gbig ↔ g ∈ reedMuller F 3 d ∧ τ * N ≤ (#(C g) : ℝ)) ∧
      (#Gbig : ℝ) * τ ≤ 2 ∧
      ∃ D : ((Fin 3 → F) → F) → Finset (AffineHyperplane F 3),
      ∃ U : Finset (AffineHyperplane F 3),
        (∀ g ∈ Gbig, D g ⊆ C g) ∧ (Gbig : Set ((Fin 3 → F) → F)).PairwiseDisjoint D ∧
        (∀ H ∈ U, ∀ g ∈ reedMuller F 3 d, τ * N ≤ (#(C g) : ℝ) →
          ¬ ∀ x ∈ H.points, T.eval H.toPlane x = g x) ∧
        (∀ H : AffineHyperplane F 3, H ∈ U ∨ ∃ g ∈ Gbig, H ∈ D g) := by
  classical
  intro q N τ C
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  have : Nonempty (AffineHyperplane F 3) := Fintype.card_pos_iff.mp (card_affineHyperplane_pos 2)
  let Gbig := univ.filter fun g : (Fin 3 → F) → F => g ∈ reedMuller F 3 d ∧ τ * N ≤ (#(C g) : ℝ)
  have h2d : ((2 : ℕ) : ℝ) * (d : ℝ) ≤ τ ^ 2 * (q : ℝ) := by
    have hsq : τ ^ 2 * (q : ℝ) = c ^ 2 * (d + 1 : ℝ) := by
      simp only [τ, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d + 1 : ℝ) / q)]
      field_simp [hq_pos.ne']
    rw [hsq]
    norm_num
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hcard : (#Gbig : ℝ) * τ ≤ 2 := by
    simpa using card_heavy_mul_le_of_card_inter_le Gbig C (d := d) (q := q) (r := 2)
      Fintype.card_pos h2d (fun g hg => (mem_filter.mp hg).2.2)
      (fun g₁ h₁ g₂ h₂ hne => (Nat.mul_le_mul_left q (card_le_card fun H hH => by
        rcases mem_inter.mp hH with ⟨hH₁, hH₂⟩
        exact mem_filter.mpr ⟨mem_univ _, fun x hx =>
          ((mem_filter.mp hH₁).2 x hx).symm.trans ((mem_filter.mp hH₂).2 x hx)⟩)).trans
        (card_hyperplanes_agree_two_reedMuller_le (mem_filter.mp h₁).2.1
          (mem_filter.mp h₂).2.1 hne))
  obtain ⟨D, hD_sub, hD_disj, hD_union⟩ := exists_disjoint_cover Gbig C
  let U := univ.filter fun H : AffineHyperplane F 3 =>
    ∀ g ∈ reedMuller F 3 d, τ * N ≤ (#(C g) : ℝ) → ¬ ∀ x ∈ H.points, T.eval H.toPlane x = g x
  refine ⟨fun H => (isDegLeOnFlat_toPlane_iff H d (T.eval H.toPlane)).mp (T.isDegLe H.toPlane),
    Gbig, fun g => by simp [Gbig], hcard, D, U, hD_sub, hD_disj, fun H hH => (mem_filter.mp hH).2,
    fun H => ?_⟩
  by_cases hH : H ∈ Gbig.biUnion D
  · exact Or.inr (mem_biUnion.mp hH)
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _, fun g hrm hge hag => hH <| hD_union ▸
      mem_biUnion.mpr ⟨g, mem_filter.mpr ⟨mem_univ _, hrm, hge⟩, mem_filter.mpr ⟨mem_univ _, hag⟩⟩⟩)

/-- If `h H₂` does not agree with `g ∈ reedMuller F (k + 3) d` on `H₂`, then at most
`((d + 1) / |F|) * N` hyperplanes `H₁` agreeing with `g` are consistent with `H₂`. -/
theorem card_hyperplanes_consistent_with_non_agree_le
    (h : AffineHyperplane F (k + 3) → (Fin (k + 3) → F) → F)
    {g : (Fin (k + 3) → F) → F} (hg : g ∈ reedMuller F (k + 3) d)
    {H₂ : AffineHyperplane F (k + 3)} (hdeg₂ : IsDegLeOnHyperplane H₂ d (h H₂))
    (hne : ¬ ∀ x ∈ H₂.points, h H₂ x = g x) :
    Fintype.card F * #{H₁ : AffineHyperplane F (k + 3) |
        (∀ x ∈ H₁.points, h H₁ x = g x) ∧
        (∀ x ∈ H₁.points ∩ H₂.points, h H₁ x = h H₂ x)} ≤
      (d + 1) * Fintype.card (AffineHyperplane F (k + 3)) := by
  set q := Fintype.card F
  have hq1 : 1 < q := Fintype.one_lt_card
  let S₁ := univ.filter fun H₁ : AffineHyperplane F (k + 3) =>
    (∀ x ∈ H₁.points, h H₁ x = g x) ∧ (∀ x ∈ H₁.points ∩ H₂.points, h H₁ x = h H₂ x)
  let Spar := S₁.filter fun H₁ => H₁.normal = H₂.normal
  let Snon := S₁.filter fun H₁ => H₁.normal ≠ H₂.normal
  have hpar_le : #Spar ≤ q := card_filter_normal_eq_le S₁ H₂.normal
  let A₂ := H₂.points.filter fun x => h H₂ x = g x
  have hA₂_le : #A₂ ≤ d * q ^ (k + 1) := by
    by_contra hgt
    push Not at hgt
    exact hne (eqOn_hyperplane_of_card_agree_gt hdeg₂ (isDegLeOnHyperplane_of_mem_reedMuller hg H₂)
      hgt)
  have hnon_le : #Snon * (q - 1) ≤ d * (q ^ (k + 3) - 1) := by
    have hdc : #Snon * q ^ (k + 1) * (q - 1) ≤ #A₂ * (q ^ (k + 3) - 1) := by
      have h1 : #Snon * q ^ (k + 1) = ∑ H₁ ∈ Snon, #(A₂ ∩ H₁.points) := by
        rw [← smul_eq_mul, ← sum_const]
        refine Finset.sum_congr rfl fun H₁ hH₁ => ?_
        have hsub : H₂.points ∩ H₁.points = A₂ ∩ H₁.points := by
          ext x
          simp only [A₂, mem_inter, mem_filter]
          exact ⟨fun ⟨hx2, hx1⟩ => ⟨⟨hx2, ((mem_filter.mp (mem_filter.mp hH₁).1).2.2 x
            (mem_inter.mpr ⟨hx1, hx2⟩)).symm.trans ((mem_filter.mp (mem_filter.mp hH₁).1).2.1 x
              hx1)⟩, hx1⟩, fun ⟨⟨hx2, _⟩, hx1⟩ => ⟨hx2, hx1⟩⟩
        rw [← hsub, H₂.card_inter_of_normal_ne (mem_filter.mp hH₁).2.symm]
      rw [h1, sum_card_inter_hyperplane A₂ Snon, sum_mul]
      refine (Finset.sum_le_sum fun x _ => (Nat.mul_le_mul_right (q - 1)
        (card_le_card fun H₁ hH₁ => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hH₁).2⟩)).trans
        (card_hyperplanes_through_point_mul x).le).trans (by rw [sum_const, smul_eq_mul])
    exact Nat.le_of_mul_le_mul_right (by
      calc #Snon * (q - 1) * q ^ (k + 1) = #Snon * q ^ (k + 1) * (q - 1) := by ring
        _ ≤ #A₂ * (q ^ (k + 3) - 1) := hdc
        _ ≤ (d * q ^ (k + 1)) * (q ^ (k + 3) - 1) := Nat.mul_le_mul_right _ hA₂_le
        _ = d * (q ^ (k + 3) - 1) * q ^ (k + 1) := by ring) (pow_pos Fintype.card_pos _)
  have hpart : #Spar + #Snon = #S₁ := card_filter_add_card_filter_not _
  have hq2 : q * (q - 1) ≤ q ^ (k + 3) - 1 := by
    have hq3 : q ^ 3 ≤ q ^ (k + 3) := Nat.pow_le_pow_right Fintype.card_pos (Nat.le_add_left 3 k)
    zify [hq1.le, one_le_pow₀ hq1.le] at hq3 ⊢
    nlinarith [sq_nonneg (q : ℤ)]
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.sub_pos_of_lt hq1)
  rw [Nat.mul_assoc (d + 1), card_affineHyperplane_mul]
  calc (q * #S₁) * (q - 1) = q * (#Spar * (q - 1) + #Snon * (q - 1)) := by rw [← hpart]; ring
    _ ≤ q * (q * (q - 1) + d * (q ^ (k + 3) - 1)) :=
        Nat.mul_le_mul_left q (Nat.add_le_add (Nat.mul_le_mul_right _ hpar_le) hnon_le)
    _ ≤ q * ((q ^ (k + 3) - 1) + d * (q ^ (k + 3) - 1)) :=
        Nat.mul_le_mul_left q (Nat.add_le_add_right hq2 _)
    _ = (d + 1) * (q * (q ^ (k + 3) - 1)) := by ring

private theorem sum_badPairs_hyperplane_le (h : AffineHyperplane F (k + 3) → (Fin (k + 3) → F) → F)
    (U : Finset (AffineHyperplane F (k + 3)))
    (hdeg : ∀ H ∈ U, IsDegLeOnHyperplane H d (h H)) :
    let Cons (u v : AffineHyperplane F (k + 3)) : Prop := ∀ x ∈ u.points ∩ v.points, h u x = h v x
    Fintype.card F *
        (∑ H₀ ∈ U, ∑ u ∈ U.filter (Cons H₀), #{v ∈ U.filter (Cons H₀) | ¬ Cons u v}) ≤
      (d + 1) * Fintype.card (AffineHyperplane F (k + 3)) ^ 3 := by
  classical
  intro Cons
  set q := Fintype.card F
  set N := Fintype.card (AffineHyperplane F (k + 3))
  have hsym (a b : AffineHyperplane F (k + 3)) : Cons a b ↔ Cons b a :=
    ⟨fun hab x hx => (hab x (inter_comm b.points a.points ▸ hx)).symm,
      fun hba x hx => (hba x (inter_comm a.points b.points ▸ hx)).symm⟩
  have hsw : (∑ H₀ ∈ U, ∑ u ∈ U.filter (Cons H₀), #{v ∈ U.filter (Cons H₀) | ¬ Cons u v}) =
      ∑ u ∈ U, ∑ v ∈ U, if ¬ Cons u v then #{H₀ ∈ U | Cons u H₀ ∧ Cons v H₀} else 0 := by
    have h1 : ∀ H₀ ∈ U, (∑ u ∈ U.filter (Cons H₀), #{v ∈ U.filter (Cons H₀) | ¬ Cons u v}) =
        ∑ u ∈ U, ∑ v ∈ U, if Cons H₀ u ∧ Cons H₀ v ∧ ¬ Cons u v then 1 else 0 := fun H₀ _ => by
      simp only [card_filter, sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs with hu
      · refine Finset.sum_congr rfl fun v _ => ?_
        change (if Cons H₀ v then if ¬Cons u v then 1 else 0 else 0) = _
        split_ifs <;> simp_all
      · exact (Finset.sum_eq_zero fun v _ => by simp [hu]).symm
    rw [Finset.sum_congr rfl h1, sum_comm]
    refine Finset.sum_congr rfl fun u _ => (sum_comm (s := U)).trans <|
      Finset.sum_congr rfl fun v _ => ?_
    by_cases hnc : Cons u v
    · simp [hnc]
    · simp only [hnc, not_false_eq_true, ite_true, and_true, card_filter, hsym _ u, hsym _ v]
  rw [hsw, mul_sum]
  have hterm (u : AffineHyperplane F (k + 3)) (hu : u ∈ U)
      (v : AffineHyperplane F (k + 3)) (hv : v ∈ U) :
      q * (if ¬ Cons u v then #{H₀ ∈ U | Cons u H₀ ∧ Cons v H₀} else 0) ≤ (d + 1) * N := by
    by_cases hcon : Cons u v
    · simp [hcon]
    · simp only [hcon, not_false_eq_true, ite_true]
      have hdis : ∃ x ∈ u.points ∩ v.points, h u x ≠ h v x := by
        unfold Cons at hcon
        push Not at hcon
        exact hcon
      exact (Nat.mul_le_mul_left q (card_le_card fun H₀ hH₀ =>
        mem_filter.mpr ⟨mem_univ _, fun x hx => by
          have hx12 := mem_inter.mp (mem_inter.mp hx).1
          exact ((mem_filter.mp hH₀).2.1 x (mem_inter.mpr ⟨hx12.1, (mem_inter.mp hx).2⟩)).trans
            ((mem_filter.mp hH₀).2.2 x (mem_inter.mpr ⟨hx12.2, (mem_inter.mp hx).2⟩)).symm⟩)).trans
        (card_agreeOn_inter_hyperplanes_le (hdeg u hu) (hdeg v hv) hdis)
  refine ((Finset.sum_le_sum (g := fun _ => ∑ _v ∈ U, (d + 1) * N) fun u hu => (mul_sum ..).trans_le
    (Finset.sum_le_sum fun v hv => hterm u hu v hv)).trans ?_).trans_eq (by ring :
      N * (N * ((d + 1) * N)) = (d + 1) * N ^ 3)
  simp only [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul (card_le_univ U) (Nat.mul_le_mul_right _ (card_le_univ U))

/-- General degree-splitting bound in dimension `k + 3`: if every hyperplane in `U` with at least
`(4 / 3) * τ * N` consistent neighbors has `deg ^ 2 < 16 * badPairs`, then total consistent pairs
in `U × U` are at most `((4 / 3) * τ + (12 / τ) * ((d + 1) / |F|)) * N ^ 2`. -/
theorem sum_consistent_le_of_badPairs_gt
    (h : AffineHyperplane F (k + 3) → (Fin (k + 3) → F) → F)
    (U : Finset (AffineHyperplane F (k + 3)))
    (hdeg : ∀ H ∈ U, IsDegLeOnHyperplane H d (h H)) {τ : ℝ} (hτ_pos : 0 < τ)
    (hbad_gt : ∀ H₀ ∈ U,
      4 * τ * (Fintype.card (AffineHyperplane F (k + 3)) : ℝ) ≤
        3 * (#{H ∈ U | ∀ x ∈ H₀.points ∩ H.points, h H₀ x = h H x} : ℝ) →
      (#{H ∈ U | ∀ x ∈ H₀.points ∩ H.points, h H₀ x = h H x} : ℝ) ^ 2 <
        16 * ((∑ u ∈ U.filter (fun H => ∀ x ∈ H₀.points ∩ H.points, h H₀ x = h H x),
          #{v ∈ U.filter (fun H => ∀ x ∈ H₀.points ∩ H.points, h H₀ x = h H x) |
            ¬ ∀ x ∈ u.points ∩ v.points, h u x = h v x} : ℕ) : ℝ)) :
    let N := Fintype.card (AffineHyperplane F (k + 3))
    ((∑ H₁ ∈ U, #{H₂ ∈ U | ∀ x ∈ H₁.points ∩ H₂.points, h H₁ x = h H₂ x} : ℕ) : ℝ) ≤
      ((4 / 3) * τ + (12 / τ) * ((d + 1 : ℝ) / (Fintype.card F : ℝ))) * (N : ℝ) ^ 2 := by
  classical
  intro N
  set q := Fintype.card F
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (card_affineHyperplane_pos (k + 2))
  let Cons (u v : AffineHyperplane F (k + 3)) : Prop := ∀ x ∈ u.points ∩ v.points, h u x = h v x
  let nb (H₀ : AffineHyperplane F (k + 3)) := U.filter fun H => Cons H₀ H
  let bad (H₀ : AffineHyperplane F (k + 3)) := ∑ u ∈ nb H₀, #{v ∈ nb H₀ | ¬ Cons u v}
  let Usmall := U.filter fun H₀ => 3 * (#(nb H₀) : ℝ) < 4 * τ * N
  let Ubig := U.filter fun H₀ => 4 * τ * N ≤ 3 * (#(nb H₀) : ℝ)
  have hsum_bad : (q : ℝ) * (∑ H₀ ∈ U, (bad H₀ : ℝ)) ≤ (d + 1 : ℝ) * (N : ℝ) ^ 3 := by
    exact_mod_cast sum_badPairs_hyperplane_le h U hdeg
  have hsplit : (∑ H₀ ∈ U, (#(nb H₀) : ℝ)) =
      (∑ H₀ ∈ Usmall, (#(nb H₀) : ℝ)) + (∑ H₀ ∈ Ubig, (#(nb H₀) : ℝ)) := by
    simpa only [Usmall, Ubig, not_lt] using
      (sum_filter_add_sum_filter_not (s := U) (f := fun H₀ => (#(nb H₀) : ℝ))
        (p := fun H₀ => 3 * (#(nb H₀) : ℝ) < 4 * τ * N)).symm
  have hsmall_le : (∑ H₀ ∈ Usmall, (#(nb H₀) : ℝ)) ≤ (4 / 3) * τ * (N : ℝ) ^ 2 :=
    (Finset.sum_le_sum (g := fun _ => (4 / 3) * τ * (N : ℝ)) fun H₀ hH₀ => by
      linarith [(mem_filter.mp hH₀).2]).trans <|
      (by rw [sum_const, nsmul_eq_mul] : ∑ _H₀ ∈ Usmall, (4 / 3) * τ * (N : ℝ) = _).trans_le
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ Usmall))
          (by positivity)).trans_eq (by ring))
  have hbig_le : (∑ H₀ ∈ Ubig, (#(nb H₀) : ℝ)) ≤ (12 / τ) * ((d + 1 : ℝ) / q) * (N : ℝ) ^ 2 := by
    have hmul1 : ((4 / 3) * τ * N) * (∑ H₀ ∈ Ubig, (#(nb H₀) : ℝ)) ≤
        16 * ((d + 1 : ℝ) / q) * (N : ℝ) ^ 3 := by
      calc _ = ∑ H₀ ∈ Ubig, ((4 / 3) * τ * N) * (#(nb H₀) : ℝ) := mul_sum ..
        _ ≤ ∑ H₀ ∈ Ubig, (#(nb H₀) : ℝ) ^ 2 := Finset.sum_le_sum fun H₀ hH₀ => by
            nlinarith [(mem_filter.mp hH₀).2, Nat.cast_nonneg (α := ℝ) (#(nb H₀))]
        _ ≤ ∑ H₀ ∈ Ubig, 16 * (bad H₀ : ℝ) := Finset.sum_le_sum fun H₀ hH₀ =>
            (hbad_gt H₀ (mem_filter.mp hH₀).1 (mem_filter.mp hH₀).2).le
        _ ≤ 16 * ∑ H₀ ∈ U, (bad H₀ : ℝ) := by
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (filter_subset _ U) fun _ _ _ => Nat.cast_nonneg _) (by positivity)
        _ ≤ 16 * ((d + 1 : ℝ) / q) * (N : ℝ) ^ 3 := by
            have hdiv : (∑ H₀ ∈ U, (bad H₀ : ℝ)) ≤ ((d + 1 : ℝ) / q) * (N : ℝ) ^ 3 :=
              (div_mul_eq_mul_div (d + 1 : ℝ) (q : ℝ) _).symm ▸
                (le_div_iff₀ hq_pos).mpr (by linarith)
            linarith
    rw [← mul_le_mul_iff_right₀ (show (0 : ℝ) < (4 / 3) * τ * N by positivity)]
    exact hmul1.trans_eq (by
      field_simp [hτ_pos.ne']
      ring)
  push_cast
  rw [hsplit]
  linarith

/-- **3D residual consistency bound.** On any subset `U` of hyperplanes in `F ^ 3` disjoint from
all degree-`≤ d` trivariate polynomials agreeing with at least `τ * N` hyperplanes in `U`
(`τ > 0`), at most `((4/3) * τ + (12/τ) * ((d + 1) / |F|)) * N ^ 2` pairs in `U × U` are
consistent. -/
theorem threeDim_hyperplane_residual_consistent_le
    (h : AffineHyperplane F 3 → (Fin 3 → F) → F)
    (U : Finset (AffineHyperplane F 3))
    (hdeg : ∀ H ∈ U, IsDegLeOnHyperplane H d (h H))
    {τ : ℝ} (hτ0 : 0 < τ)
    (hU : ∀ H ∈ U, ∀ g ∈ reedMuller F 3 d,
      τ * (Fintype.card (AffineHyperplane F 3) : ℝ) ≤
        (#{H' ∈ U | ∀ x ∈ H'.points, h H' x = g x} : ℝ) →
      ¬ ∀ x ∈ H.points, h H x = g x) :
    let N := Fintype.card (AffineHyperplane F 3)
    ((∑ H₁ ∈ U, #{H₂ ∈ U | ∀ x ∈ H₁.points ∩ H₂.points, h H₁ x = h H₂ x} : ℕ) : ℝ) ≤
      ((4 / 3) * τ + (12 / τ) * ((d + 1 : ℝ) / (Fintype.card F : ℝ))) * (N : ℝ) ^ 2 := by
  classical
  set q := Fintype.card F
  set N := Fintype.card (AffineHyperplane F 3)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hτ : 2 * (d + 1 : ℝ) ≤ τ * q
  swap
  · have htriv :
        ((∑ H₁ ∈ U, #{H₂ ∈ U | ∀ x ∈ H₁.points ∩ H₂.points, h H₁ x = h H₂ x} : ℕ) : ℝ) ≤
        (N : ℝ) ^ 2 := by
      exact_mod_cast
        (Finset.sum_le_sum fun _ _ => (card_filter_le _ _).trans (card_le_univ U)).trans
          (by
            rw [sum_const, smul_eq_mul, sq]
            exact Nat.mul_le_mul_right _ (card_le_univ U))
    have hbig : 1 ≤ (12 / τ) * ((d + 1 : ℝ) / q) := by
      rw [div_mul_div_comm, one_le_div (mul_pos hτ0 hq_pos)]
      linarith
    exact htriv.trans (by nlinarith [sq_nonneg (N : ℝ)])
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (card_affineHyperplane_pos 2)
  refine sum_consistent_le_of_badPairs_gt (k := 0) h U hdeg hτ0 ?_
  intro H₀ _ h43
  set nb := U.filter fun H => ∀ x ∈ H₀.points ∩ H.points, h H₀ x = h H x
  by_contra hle
  have hbad_nat : 16 * (∑ u ∈ nb, #{v ∈ nb | ¬ ∀ x ∈ u.points ∩ v.points, h u x = h v x}) ≤
      #nb ^ 2 := by exact_mod_cast le_of_not_gt hle
  have hsize : 2 * (d + 1) * N < q * #nb := by
    have hreal : (2 * (d + 1) * N : ℝ) < (q : ℝ) * #nb := by
      have h1 : (2 * (d + 1 : ℝ)) * N ≤ τ * q * N := by nlinarith
      nlinarith
    exact_mod_cast hreal
  obtain ⟨S', hS'_sub, hS'_card, hS'_cons⟩ := exists_clique_of_badPairs_le (k := 0) nb h
    (fun H hH => hdeg H (filter_subset _ U hH)) hbad_nat hsize
  have hS'_τ : τ * N ≤ (#S' : ℝ) := by cast_linarith [hS'_card]
  have hS'_clique : (2 * d + 2) * N ≤ q * #S' := by
    have hreal : (2 * d + 2 : ℝ) * N ≤ (q : ℝ) * #S' := by nlinarith
    exact_mod_cast hreal
  obtain ⟨g, hg_rm, hg_eq⟩ := exists_reedMuller_eq_on_hyperplane_clique (k := 0) S' h
    hS'_clique (fun H hH => hdeg H (filter_subset _ U (hS'_sub hH))) hS'_cons
  obtain ⟨H₁, hH₁⟩ := card_pos.mp (show 0 < #S' by exact_mod_cast (by nlinarith : (0 : ℝ) < #S'))
  have hC_ge : τ * N ≤ (#{H' ∈ U | ∀ x ∈ H'.points, h H' x = g x} : ℝ) :=
    hS'_τ.trans (Nat.cast_le.mpr (card_le_card fun H hH =>
      mem_filter.mpr ⟨filter_subset _ U (hS'_sub hH), hg_eq H hH⟩))
  exact hU H₁ (filter_subset _ U (hS'_sub hH₁)) g hg_rm hC_ge (hg_eq H₁ hH₁)

/-- Equivalence between `AffinePlane F 3` and `AffineHyperplane F 3` agreement counts. -/
theorem card_plane_agreesWith_eq_hyperplane (T : PlaneTable F 3 d) (g : (Fin 3 → F) → F) :
    #{P : AffinePlane F 3 | T.AgreesWith P g} =
      #{H : AffineHyperplane F 3 | ∀ x ∈ H.points, T.eval H.toPlane x = g x} :=
  card_bij (fun P _ => affinePlaneThreeEquivHyperplane P)
    (fun P hP => mem_filter.mpr ⟨mem_univ _, fun x hx => by
      simpa using (PlaneTable.agreesWith_iff ..).mp (mem_filter.mp hP).2 x
        (affinePlaneThreeEquivHyperplane_points P ▸ hx)⟩)
    (fun _ _ _ _ heq => affinePlaneThreeEquivHyperplane.injective heq)
    (fun H hH => ⟨H.toPlane, mem_filter.mpr ⟨mem_univ _, (PlaneTable.agreesWith_iff ..).mpr
      fun x hx => (mem_filter.mp hH).2 x (AffineHyperplane.toPlane_points H ▸ hx)⟩, by simp⟩)

private theorem div_mul_sqrt_mul_self {a c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    (a / (c * Real.sqrt x)) * x = (a / c) * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · have hcp : 0 < c * Real.sqrt x := mul_pos hc (Real.sqrt_pos.mpr hpos)
    refine mul_right_cancel₀ hcp.ne' ?_
    rw [div_mul_eq_mul_div, mul_comm _ (c * Real.sqrt x), mul_div_cancel₀ _ hcp.ne',
      show (a / c) * Real.sqrt x * (c * Real.sqrt x) = a * (Real.sqrt x * Real.sqrt x) by
        field_simp [hc.ne'], Real.mul_self_sqrt hx]

private theorem sum_plane_consistent_eq_hyperplane (T : PlaneTable F 3 d) :
    (∑ P₁ : AffinePlane F 3, #{P₂ : AffinePlane F 3 | T.Consistent P₁ P₂}) =
      ∑ H₁ : AffineHyperplane F 3, #{H₂ : AffineHyperplane F 3 |
        ∀ x ∈ H₁.points ∩ H₂.points, T.eval H₁.toPlane x = T.eval H₂.toPlane x} :=
  Fintype.sum_equiv affinePlaneThreeEquivHyperplane _ _ fun P₁ =>
    Finset.card_equiv affinePlaneThreeEquivHyperplane fun P₂ => by
      simp only [mem_filter, mem_univ, true_and, PlaneTable.consistent_iff,
        affinePlaneThreeEquivHyperplane_points, affinePlaneThreeEquivHyperplane_toPlane]

private theorem hyperplane_consistent_partition_le
    (h : AffineHyperplane F 3 → (Fin 3 → F) → F)
    (Gbig : Finset ((Fin 3 → F) → F))
    (D : ((Fin 3 → F) → F) → Finset (AffineHyperplane F 3))
    (U : Finset (AffineHyperplane F 3))
    (hD_disj : (Gbig : Set ((Fin 3 → F) → F)).PairwiseDisjoint D)
    (hcover : ∀ H : AffineHyperplane F 3, H ∈ U ∨ ∃ g ∈ Gbig, H ∈ D g) :
    let Cons (H₁ H₂ : AffineHyperplane F 3) : Prop := ∀ x ∈ H₁.points ∩ H₂.points, h H₁ x = h H₂ x
    let C (g : (Fin 3 → F) → F) := univ.filter fun H : AffineHyperplane F 3 =>
      ∀ x ∈ H.points, h H x = g x
    (∑ H₁ : AffineHyperplane F 3, #{H₂ : AffineHyperplane F 3 | Cons H₁ H₂}) ≤
      (∑ g ∈ Gbig, #(D g) * #(C g)) +
      (∑ g ∈ Gbig, ∑ H₁ ∈ D g, #{H₂ : AffineHyperplane F 3 | H₂ ∉ C g ∧ Cons H₁ H₂}) +
      (∑ g ∈ Gbig, ∑ H₁ ∈ U, #{H₂ ∈ D g | Cons H₁ H₂}) +
      (∑ H₁ ∈ U, #{H₂ ∈ U | Cons H₁ H₂}) := by
  classical
  intro Cons C
  have hcov (H : AffineHyperplane F 3) : H ∈ U ∪ Gbig.biUnion D :=
    (hcover H).elim (mem_union_left _) fun ⟨g, hg, hD⟩ =>
      mem_union_right _ (mem_biUnion.mpr ⟨g, hg, hD⟩)
  have h1 := ((Finset.sum_le_sum_of_subset (s := univ) (f := fun H₁ => #{H₂ | Cons H₁ H₂})
    fun H _ => hcov H).trans (Finset.sum_union_le_of_nonneg fun _ _ => Nat.zero_le _)).trans_eq
    (congrArg _ (Finset.sum_biUnion hD_disj))
  have h2 := ((Finset.sum_le_sum (s := U) (f := fun H₁ => #{H₂ | Cons H₁ H₂})
    fun H₁ _ => (card_le_card (t := (U ∪ Gbig.biUnion D).filter (Cons H₁))
      fun H₂ h => mem_filter.mpr ⟨hcov H₂, (mem_filter.mp h).2⟩).trans <|
      (filter_union (Cons H₁) U (Gbig.biUnion D) ▸ card_union_le _ _)).trans_eq
    Finset.sum_add_distrib).trans_eq (congrArg _ <| (Finset.sum_congr rfl fun H₁ _ =>
      show #{H₂ ∈ Gbig.biUnion D | Cons H₁ H₂} = ∑ g ∈ Gbig, #{H₂ ∈ D g | Cons H₁ H₂} by
        simp only [card_filter, Finset.sum_biUnion hD_disj]).trans sum_comm)
  have h3 := (Finset.sum_le_sum (s := Gbig) fun g _ => (Finset.sum_le_sum (s := D g)
    (f := fun H₁ => #{H₂ | Cons H₁ H₂}) (g := fun H₁ => #(C g) + #{H₂ | H₂ ∉ C g ∧ Cons H₁ H₂})
    fun H₁ _ => by
      rw [show (univ.filter fun H₂ => H₂ ∉ C g ∧ Cons H₁ H₂) = (univ.filter (Cons H₁)) \ C g from
        Finset.ext fun _ => by simp [and_comm]]
      finset_card).trans_eq (by rw [sum_add_distrib, sum_const, smul_eq_mul])).trans_eq
    Finset.sum_add_distrib
  linarith [h1, h2, h3]

omit [Fintype F] in
private theorem exists_max_reedMuller_hyperplane_agree
    (C : ((Fin 3 → F) → F) → Finset (AffineHyperplane F 3))
    (Gbig : Finset ((Fin 3 → F) → F)) (hGbig : ∀ g ∈ Gbig, g ∈ reedMuller F 3 d) :
    ∃ g₀ ∈ reedMuller F 3 d, ∀ g ∈ Gbig, #(C g) ≤ #(C g₀) := by
  rcases Gbig.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, mem_reedMuller.mpr ⟨0, by simp, funext fun _ => by simp⟩,
      fun g hg => absurd hg (notMem_empty g)⟩
  · obtain ⟨g₀, hg₀, hmax⟩ := Finset.exists_max_image Gbig (fun g => #(C g)) hne
    exact ⟨g₀, hGbig g₀ hg₀, hmax⟩

private theorem sum_consistent_cross_heavy_le
    (h : AffineHyperplane F 3 → (Fin 3 → F) → F)
    (hdeg : ∀ H, IsDegLeOnHyperplane H d (h H)) {τ : ℝ} (hτ_pos : 0 < τ)
    (Gbig : Finset ((Fin 3 → F) → F))
    (D : ((Fin 3 → F) → F) → Finset (AffineHyperplane F 3))
    (U : Finset (AffineHyperplane F 3))
    (hGbig_rm : ∀ g ∈ Gbig, g ∈ reedMuller F 3 d) (hGbig_card : (#Gbig : ℝ) * τ ≤ 2)
    (hD_sub : ∀ g ∈ Gbig, ∀ H ∈ D g, ∀ x ∈ H.points, h H x = g x)
    (hU_disj : ∀ g ∈ Gbig, ∀ H ∈ U, ¬ ∀ x ∈ H.points, h H x = g x) :
    let q := Fintype.card F
    let N := Fintype.card (AffineHyperplane F 3)
    let C (g : (Fin 3 → F) → F) := univ.filter fun H : AffineHyperplane F 3 =>
      ∀ x ∈ H.points, h H x = g x
    let Cons (H₁ H₂ : AffineHyperplane F 3) : Prop := ∀ x ∈ H₁.points ∩ H₂.points, h H₁ x = h H₂ x
    (∑ g ∈ Gbig, ((∑ H₁ ∈ D g, #{H₂ : AffineHyperplane F 3 | H₂ ∉ C g ∧ Cons H₁ H₂} : ℕ) : ℝ)) +
      (∑ g ∈ Gbig, ((∑ H₁ ∈ U, #{H₂ ∈ D g | Cons H₁ H₂} : ℕ) : ℝ)) ≤
      (4 / τ) * ((d + 1 : ℝ) / q) * (N : ℝ) ^ 2 := by
  intro q N C Cons
  have hcross (g : (Fin 3 → F) → F) (hg : g ∈ Gbig) :
      ((∑ H₁ ∈ D g, #{H₂ : AffineHyperplane F 3 | H₂ ∉ C g ∧ Cons H₁ H₂} : ℕ) : ℝ) ≤
        ((d + 1 : ℝ) / q) * (N : ℝ) ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    norm_cast
    rw [show ∑ H₁ ∈ D g, #{H₂ | H₂ ∉ C g ∧ Cons H₁ H₂} =
        ∑ H₂ ∈ univ.filter (· ∉ C g), #{H₁ ∈ D g | Cons H₁ H₂} by
      simp only [card_filter, sum_filter]
      rw [sum_comm]
      exact Finset.sum_congr rfl fun H₂ _ => by by_cases h2 : H₂ ∉ C g <;> simp [h2],
      mul_comm, mul_sum]
    refine (Finset.sum_le_sum fun H₂ hH₂ => (Nat.mul_le_mul_left q (card_le_card fun H₁ hH₁ =>
      mem_filter.mpr ⟨mem_univ _, hD_sub g hg H₁ (mem_filter.mp hH₁).1,
        (mem_filter.mp hH₁).2⟩)).trans (card_hyperplanes_consistent_with_non_agree_le h
        (hGbig_rm g hg) (hdeg H₂) (by simpa [C] using (mem_filter.mp hH₂).2))).trans ?_
    rw [sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (card_le_univ _)).trans_eq (by ring)
  have hcrossU (g : (Fin 3 → F) → F) (hg : g ∈ Gbig) :
      ((∑ H₁ ∈ U, #{H₂ ∈ D g | Cons H₁ H₂} : ℕ) : ℝ) ≤ ((d + 1 : ℝ) / q) * (N : ℝ) ^ 2 :=
    (Nat.cast_le.mpr ((show ∑ H₁ ∈ U, #{H₂ ∈ D g | Cons H₁ H₂} = ∑ H₂ ∈ D g, #{H₁ ∈ U | Cons H₁ H₂}
      by simpa only [card_filter] using sum_comm).trans_le <| Finset.sum_le_sum fun H₂ _ =>
      card_le_card fun H₁ hH₁ => mem_filter.mpr ⟨mem_univ _,
        fun hC => hU_disj g hg H₁ (mem_filter.mp hH₁).1 (mem_filter.mp hC).2,
        fun x hx => ((mem_filter.mp hH₁).2 x (inter_comm H₁.points H₂.points ▸ hx)).symm⟩)).trans
      (hcross g hg)
  exact ((add_le_add (Finset.sum_le_sum hcross) (Finset.sum_le_sum hcrossU)).trans_eq
    (by rw [sum_const, nsmul_eq_mul, ← mul_two, mul_assoc])).trans
    ((mul_le_mul_of_nonneg_right ((le_div_iff₀ hτ_pos).mpr hGbig_card)
      (by positivity)).trans_eq (by ring))

/-- **3D plane-vs-plane soundness.** For any `PlaneTable F 3 d`, there exists a global
`g ∈ reedMuller F 3 d` explaining all plane-vs-plane consistency up to
`10 * √((d + 1) / |F|) * N ^ 2`. -/
theorem threeDim_planeVsPlane_soundness (T : PlaneTable F 3 d) :
    ∃ g ∈ reedMuller F 3 d,
      ((∑ P₁ : AffinePlane F 3, #{P₂ : AffinePlane F 3 | T.Consistent P₁ P₂} : ℕ) : ℝ) ≤
        (#{P : AffinePlane F 3 | T.AgreesWith P g} : ℝ) *
          (Fintype.card (AffinePlane F 3) : ℝ) +
        10 * Real.sqrt ((d + 1 : ℝ) / (Fintype.card F : ℝ)) *
          (Fintype.card (AffinePlane F 3) : ℝ) ^ 2 := by
  classical
  by_cases hdq : 2 * d + 2 ≤ Fintype.card F
  swap
  · refine ⟨0, mem_reedMuller.mpr ⟨0, by simp, funext fun _ => by simp⟩, ?_⟩
    cast_nlinarith [(Finset.sum_le_sum (s := univ) fun P₁ _ =>
        card_le_univ {P₂ : AffinePlane F 3 | T.Consistent P₁ P₂}).trans_eq
        (show _ = Fintype.card (AffinePlane F 3) ^ 2 by simp [sq]),
      (one_lt_two_mul_sqrt_of_lt_two_mul_add_two (Nat.lt_of_not_ge hdq)).1,
      sq_nonneg (Fintype.card (AffinePlane F 3) : ℝ),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) #{P : AffinePlane F 3 | T.AgreesWith P 0})
        (Nat.cast_nonneg (Fintype.card (AffinePlane F 3)))]
  set q := Fintype.card F
  set N := Fintype.card (AffineHyperplane F 3)
  obtain ⟨hdeg, Gbig, hGbig_mem, hGbig_card, D, U, hD_sub, hD_disj, hU_mem, hcover⟩ :=
    exists_heavy_hyperplane_cover T (c := 4) (by norm_num)
  let C (g : (Fin 3 → F) → F) := univ.filter fun H : AffineHyperplane F 3 =>
    ∀ x ∈ H.points, T.eval H.toPlane x = g x
  set τ : ℝ := 4 * Real.sqrt ((d + 1 : ℝ) / q)
  obtain ⟨g₀, hg₀_rm, hg₀_max⟩ :=
    exists_max_reedMuller_hyperplane_agree C Gbig fun g hg => ((hGbig_mem g).mp hg).1
  have hres := threeDim_hyperplane_residual_consistent_le (fun H => T.eval H.toPlane) U
    (fun H _ => hdeg H) (by positivity : 0 < τ) fun H hH g hg hge => hU_mem H hH g hg
      (hge.trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (subset_univ U)))))
  have hsum_cr := sum_consistent_cross_heavy_le (fun H => T.eval H.toPlane) hdeg (by positivity)
    Gbig D U (fun g hg => ((hGbig_mem g).mp hg).1) hGbig_card
    (fun g hg H hH => (mem_filter.mp (hD_sub g hg hH)).2)
    (fun g hg H hH => hU_mem H hH g ((hGbig_mem g).mp hg).1 ((hGbig_mem g).mp hg).2)
  have herr_num : (4 / 3) * τ + (12 / τ) * ((d + 1 : ℝ) / q) + (4 / τ) * ((d + 1 : ℝ) / q) ≤
      10 * Real.sqrt ((d + 1 : ℝ) / q) := by
    have h4 (a : ℝ) := @div_mul_sqrt_mul_self a 4 ((d + 1 : ℝ) / q) (by norm_num) (by positivity)
    simp only [τ, h4]
    linarith [Real.sqrt_nonneg ((d + 1 : ℝ) / q)]
  refine ⟨g₀, hg₀_rm, ?_⟩
  rw [sum_plane_consistent_eq_hyperplane, card_plane_agreesWith_eq_hyperplane,
    Fintype.card_congr affinePlaneThreeEquivHyperplane]
  have hpart := (hyperplane_consistent_partition_le (fun H => T.eval H.toPlane) Gbig D U hD_disj
    hcover).trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      ((Finset.sum_le_sum fun g hg => Nat.mul_le_mul_left _ (hg₀_max g hg)).trans <|
        (by rw [← sum_mul, card_biUnion hD_disj] : _ = #(Gbig.biUnion D) * #(C g₀)).trans_le
          ((Nat.mul_le_mul_right #(C g₀) (card_le_univ _)).trans_eq (mul_comm _ _))) _) _) _)
  dsimp only [C, τ, q, N] at hres hsum_cr hpart herr_num ⊢
  cast_nlinarith [hpart, mul_le_mul_of_nonneg_right herr_num (sq_nonneg (N : ℝ))]

private theorem card_inter_agree_three_le
    {h₁ h₂ : (Fin 3 → F) → F} {H₁ H₂ : AffineHyperplane F 3}
    (hd₁ : IsDegLeOnHyperplane H₁ d h₁) (hd₂ : IsDegLeOnHyperplane H₂ d h₂) :
    #{x ∈ H₁.points ∩ H₂.points | h₁ x = h₂ x} ≤
      (if H₁ = H₂ then Fintype.card F ^ 2 else 0) +
      (if ∀ x ∈ H₁.points ∩ H₂.points, h₁ x = h₂ x then Fintype.card F else 0) + d := by
  classical
  by_cases heq : H₁ = H₂
  · subst heq
    have := (card_filter_le H₁.points (fun x => h₁ x = h₂ x)).trans H₁.card_points.le
    rw [inter_self, ite_eq_left_iff.mpr fun h => (h rfl).elim]
    omega
  · by_cases hcon : ∀ x ∈ H₁.points ∩ H₂.points, h₁ x = h₂ x
    · rw [ite_eq_right_iff.mpr fun h => (heq h).elim,
        ite_eq_left_iff.mpr fun h => (h hcon).elim, zero_add]
      by_cases hn : H₁.normal = H₂.normal
      · simp [Finset.disjoint_iff_inter_eq_empty.mp (H₁.disjoint_of_normal_eq hn heq)]
      · exact ((card_filter_le _ _).trans (by simpa using (H₁.card_inter_of_normal_ne hn).le)).trans
          (Nat.le_add_right _ d)
    · rw [ite_eq_right_iff.mpr fun h => (heq h).elim,
        ite_eq_right_iff.mpr fun h => (hcon h).elim, zero_add, zero_add]
      have hn : H₁.normal ≠ H₂.normal := fun hn =>
        hcon fun x hx => (Finset.disjoint_left.mp (H₁.disjoint_of_normal_eq hn heq)
          (mem_inter.mp hx).1 (mem_inter.mp hx).2).elim
      have hdis : ∃ x ∈ H₁.points ∩ H₂.points, h₁ x ≠ h₂ x := by
        push Not at hcon
        exact hcon
      simpa using card_agree_on_interHyperplane_le (k := 0) hn hd₁ hd₂ hdis

private theorem threeDim_pointPlane_sq_arith (hdq : 2 * d + 2 ≤ Fintype.card F) {W2 : ℝ}
    (hw2 : W2 ≤ (Fintype.card (AffineHyperplane F 3) : ℝ) * (Fintype.card F : ℝ) ^ 2 +
      (Fintype.card F : ℝ) * (8 * Real.sqrt ((d + 1 : ℝ) / (Fintype.card F : ℝ)) *
        (Fintype.card (AffineHyperplane F 3) : ℝ) ^ 2) +
      (d : ℝ) * (Fintype.card (AffineHyperplane F 3) : ℝ) ^ 2) :
    (Fintype.card F : ℝ) ^ 3 * W2 ≤
      (3 * Real.sqrt (Real.sqrt ((d + 1 : ℝ) / Fintype.card F)) *
        (Fintype.card (AffineHyperplane F 3) : ℝ) * (Fintype.card F : ℝ) ^ 2) ^ 2 := by
  set q := Fintype.card F
  set N := Fintype.card (AffineHyperplane F 3)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq3N : (q : ℝ) ^ 3 ≤ N := by exact_mod_cast pow_le_card_affineHyperplane (F := F) 2
  have hdq_le1 : (d + 1 : ℝ) / q ≤ Real.sqrt ((d + 1 : ℝ) / q) := by
    have hqd : 2 * (d : ℝ) + 2 ≤ q := by exact_mod_cast hdq
    have h1 : (d + 1 : ℝ) / q ≤ 1 := (div_le_one hq_pos).mpr (by linarith)
    exact le_of_sq_le_sq
      (by rw [Real.sq_sqrt (by positivity)]
          nlinarith [show (0 : ℝ) ≤ (d + 1 : ℝ) / q by positivity])
      (Real.sqrt_nonneg _)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have h1 : (q : ℝ) ^ 3 * ((N : ℝ) * (q : ℝ) ^ 2) ≤ (N : ℝ) ^ 2 * (q : ℝ) ^ 3 := by
    cast_nlinarith [Fintype.card_pos (α := F),
      mul_le_mul_of_nonneg_right (show (q : ℝ) ^ 2 ≤ N by
        cast_nlinarith [Fintype.card_pos (α := F), sq_nonneg (q : ℝ)])
        (show (0 : ℝ) ≤ (N : ℝ) * (q : ℝ) ^ 3 by positivity)]
  have h2 : ((d + 1 : ℝ) / q) * (N : ℝ) ^ 2 * (q : ℝ) ^ 4 =
      (d + 1 : ℝ) * (N : ℝ) ^ 2 * (q : ℝ) ^ 3 := by field_simp [hq_pos.ne']
  nlinarith [mul_le_mul_of_nonneg_left hw2 (pow_nonneg hq_pos.le 3),
    mul_le_mul_of_nonneg_right hdq_le1 (show (0 : ℝ) ≤ (N : ℝ) ^ 2 * (q : ℝ) ^ 4 by positivity)]

private theorem threeDim_pointPlane_residual_error_le
    (h : AffineHyperplane F 3 → (Fin 3 → F) → F) (f : (Fin 3 → F) → F)
    (hdeg : ∀ H, IsDegLeOnHyperplane H d (h H)) (hdq : 2 * d + 2 ≤ Fintype.card F)
    (U : Finset (AffineHyperplane F 3))
    (hU : ∀ H ∈ U, ∀ g ∈ reedMuller F 3 d,
      (3 * Real.sqrt ((d + 1 : ℝ) / (Fintype.card F : ℝ))) *
          (Fintype.card (AffineHyperplane F 3) : ℝ) ≤
        (#{H' : AffineHyperplane F 3 | ∀ x ∈ H'.points, h H' x = g x} : ℝ) →
      ¬ ∀ x ∈ H.points, h H x = g x) :
    ((∑ H ∈ U, #{x ∈ H.points | h H x = f x} : ℕ) : ℝ) ≤
      3 * Real.sqrt (Real.sqrt ((d + 1 : ℝ) / Fintype.card F)) *
        (Fintype.card (AffineHyperplane F 3) : ℝ) * (Fintype.card F : ℝ) ^ 2 := by
  classical
  set q := Fintype.card F
  set N := Fintype.card (AffineHyperplane F 3)
  set τ : ℝ := 3 * Real.sqrt ((d + 1 : ℝ) / q)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  let B (H : AffineHyperplane F 3) := H.points.filter fun x => h H x = f x
  let Cons (H₁ H₂ : AffineHyperplane F 3) : Prop := ∀ x ∈ H₁.points ∩ H₂.points, h H₁ x = h H₂ x
  have hcs_nat : (∑ H ∈ U, #(B H)) ^ 2 ≤
      q ^ 3 * ∑ H₁ ∈ U, ∑ H₂ ∈ U, #{x ∈ H₁.points ∩ H₂.points | h H₁ x = h H₂ x} := by
    have h0 := sq_sum_card_le_card_mul_sum_sum_card_inter U B (U := univ) (fun _ _ => subset_univ _)
    rw [card_univ, Fintype.card_fun, Fintype.card_fin] at h0
    exact h0.trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun H₁ _ =>
      Finset.sum_le_sum fun H₂ _ => card_le_card fun x hx => by
        simp only [B, mem_inter, mem_filter] at hx ⊢
        exact ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2.trans hx.2.2.symm⟩))
  have hw2_nat : ∑ H₁ ∈ U, ∑ H₂ ∈ U, #{x ∈ H₁.points ∩ H₂.points | h H₁ x = h H₂ x} ≤
      N * q ^ 2 + q * (∑ H₁ ∈ U, #{H₂ ∈ U | Cons H₁ H₂}) + d * N ^ 2 := by
    refine (Finset.sum_le_sum fun H₁ _ => Finset.sum_le_sum fun H₂ _ =>
      card_inter_agree_three_le (hdeg H₁) (hdeg H₂)).trans ?_
    simp only [sum_add_distrib, sum_ite_eq, sum_const, smul_eq_mul]
    rw [Finset.sum_congr rfl fun H₁ (h₁ : H₁ ∈ U) => ite_eq_left_iff.mpr fun hn => (hn h₁).elim,
      sum_const, smul_eq_mul,
      show (∑ H₁ ∈ U, ∑ H₂ ∈ U, if Cons H₁ H₂ then q else 0) =
        q * ∑ H₁ ∈ U, #{H₂ ∈ U | Cons H₁ H₂} from by
        rw [mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by rw [card_filter, mul_sum]; simp [mul_ite]]
    have hU_le : #U ≤ N := card_le_univ U
    nlinarith [Nat.mul_le_mul hU_le hU_le]
  have hres := threeDim_hyperplane_residual_consistent_le h U (fun H _ => hdeg H)
    (by positivity : 0 < τ) fun H hH g hg hge => hU H hH g hg
      (hge.trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (subset_univ U)))))
  have hres_num : (4 / 3) * τ + (12 / τ) * ((d + 1 : ℝ) / q) = 8 * Real.sqrt ((d + 1 : ℝ) / q) := by
    rw [show τ = 3 * Real.sqrt ((d + 1 : ℝ) / q) from rfl,
      div_mul_sqrt_mul_self (by norm_num) (by positivity)]
    ring
  have hw2_r : ((∑ H₁ ∈ U, ∑ H₂ ∈ U, #{x ∈ H₁.points ∩ H₂.points | h H₁ x = h H₂ x} : ℕ) : ℝ) ≤
      (N : ℝ) * (q : ℝ) ^ 2 + (q : ℝ) * (8 * Real.sqrt ((d + 1 : ℝ) / q) * (N : ℝ) ^ 2) +
        (d : ℝ) * (N : ℝ) ^ 2 := by
    dsimp only [Cons, q, N, τ] at hres hres_num ⊢
    cast_nlinarith [hw2_nat, mul_le_mul_of_nonneg_left (hres_num ▸ hres) hq_pos.le]
  exact le_of_sq_le_sq ((by exact_mod_cast hcs_nat : ((∑ H ∈ U, #(B H) : ℕ) : ℝ) ^ 2 ≤ _).trans
    (threeDim_pointPlane_sq_arith hdq hw2_r)) (by positivity)

private theorem threeDim_pointPlane_mixing_term_le (g f : (Fin 3 → F) → F)
    (Dg : Finset (AffineHyperplane F 3)) :
    let q := Fintype.card F
    ((∑ H ∈ Dg, #{x ∈ H.points | g x = f x} : ℕ) : ℝ) ≤
      (#{x : Fin 3 → F | g x = f x} : ℝ) / (q : ℝ) * (#Dg : ℝ) +
        Real.sqrt ((q : ℝ) ^ 5 * (#Dg : ℝ)) := by
  intro q
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  let Ag := univ.filter fun x : Fin 3 → F => g x = f x
  have heq : ∑ H ∈ Dg, #{x ∈ H.points | g x = f x} = ∑ H ∈ Dg, #(Ag ∩ H.points) :=
    Finset.sum_congr rfl fun H _ => congrArg card (by ext x; simp [Ag, and_comm])
  rw [heq]
  have hmix : (((∑ H ∈ Dg, #(Ag ∩ H.points) : ℕ) : ℝ) * q - (#Ag : ℝ) * #Dg) ^ 2 ≤
      (#Ag : ℝ) * (#Dg : ℝ) * (q : ℝ) ^ 4 := pointHyperplane_mixing (m := 1) Ag Dg
  have hAg_le : (#Ag : ℝ) ≤ (q : ℝ) ^ 3 := by
    have : #Ag ≤ q ^ 3 := (card_le_univ Ag).trans (by simp [q])
    exact_mod_cast this
  have hsq : (((∑ H ∈ Dg, #(Ag ∩ H.points) : ℕ) : ℝ) * q - (#Ag : ℝ) * #Dg) ^ 2 ≤
      ((q : ℝ) * Real.sqrt ((q : ℝ) ^ 5 * #Dg)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hm := mul_le_mul_of_nonneg_right hAg_le
      (show (0 : ℝ) ≤ (#Dg : ℝ) * (q : ℝ) ^ 4 by positivity)
    linarith [show (q : ℝ) ^ 3 * ((#Dg : ℝ) * (q : ℝ) ^ 4) =
      (q : ℝ) ^ 2 * ((q : ℝ) ^ 5 * (#Dg : ℝ)) by ring]
  have hlin : ((∑ H ∈ Dg, #(Ag ∩ H.points) : ℕ) : ℝ) * q - (#Ag : ℝ) * #Dg ≤
      q * Real.sqrt ((q : ℝ) ^ 5 * #Dg) := le_of_sq_le_sq hsq (by positivity)
  rw [← mul_le_mul_iff_right₀ hq_pos]
  calc q * ((∑ H ∈ Dg, #(Ag ∩ H.points) : ℕ) : ℝ)
      ≤ (#Ag : ℝ) * #Dg + q * Real.sqrt ((q : ℝ) ^ 5 * #Dg) := by linarith
    _ = q * ((#Ag : ℝ) / q * #Dg + Real.sqrt ((q : ℝ) ^ 5 * #Dg)) := by
        field_simp [hq_pos.ne']

private theorem threeDim_pointPlane_mixing_sum_le
    {M : Finset ((Fin 3 → F) → F)} {D : ((Fin 3 → F) → F) → Finset (AffineHyperplane F 3)}
    (f : (Fin 3 → F) → F) (hD_disj : (M : Set ((Fin 3 → F) → F)).PairwiseDisjoint D)
    (hM : (#M : ℝ) * (3 * Real.sqrt ((d + 1 : ℝ) / (Fintype.card F : ℝ))) ≤ 2) :
    let q := Fintype.card F
    let N := Fintype.card (AffineHyperplane F 3)
    ∑ g ∈ M, ((∑ H ∈ D g, #{x ∈ H.points | g x = f x} : ℕ) : ℝ) ≤
      (∑ g ∈ M, (#{x : Fin 3 → F | g x = f x} : ℝ) / (q : ℝ) * (#(D g) : ℝ)) +
        Real.sqrt (Real.sqrt ((d + 1 : ℝ) / q)) * (N : ℝ) * (q : ℝ) ^ 2 := by
  intro q N
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  have hcs : (∑ g ∈ M, Real.sqrt ((q : ℝ) ^ 5 * #(D g))) ^ 2 ≤
      (#M : ℝ) * ∑ g ∈ M, (Real.sqrt ((q : ℝ) ^ 5 * #(D g))) ^ 2 := sq_sum_le_card_mul_sum_sq
  have hsumD : ∑ g ∈ M, (#(D g) : ℝ) ≤ N := by
    have : ∑ g ∈ M, #(D g) ≤ N := (card_biUnion hD_disj).symm ▸ card_le_univ _
    exact_mod_cast this
  have hs1 : ∑ g ∈ M, (Real.sqrt ((q : ℝ) ^ 5 * #(D g))) ^ 2 ≤ (q : ℝ) ^ 5 * N := by
    calc ∑ g ∈ M, (Real.sqrt ((q : ℝ) ^ 5 * #(D g))) ^ 2
        = (q : ℝ) ^ 5 * ∑ g ∈ M, (#(D g) : ℝ) := by
          rw [Finset.sum_congr rfl fun _ _ => Real.sq_sqrt (by positivity), ← mul_sum]
      _ ≤ (q : ℝ) ^ 5 * N := mul_le_mul_of_nonneg_left hsumD (by positivity)
  have hq2_le : (2 : ℝ) * (q : ℝ) ^ 2 ≤ 3 * (d + 1 : ℝ) * N := by
    have hq3N : q ^ 3 ≤ N := pow_le_card_affineHyperplane 2
    cast_nlinarith [hq3N, Fintype.one_lt_card (α := F), sq_nonneg (q : ℝ)]
  have hM_mul : (#M : ℝ) * ((q : ℝ) ^ 5 * N) ≤
      (Real.sqrt (Real.sqrt ((d + 1 : ℝ) / q)) * (N : ℝ) * (q : ℝ) ^ 2) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
    have hsr : 0 < Real.sqrt ((d + 1 : ℝ) / q) := by positivity
    rw [← mul_le_mul_iff_left₀ (show (0 : ℝ) < 3 * Real.sqrt ((d + 1 : ℝ) / q) by positivity)]
    have hsq_eq : Real.sqrt ((d + 1 : ℝ) / q) * Real.sqrt ((d + 1 : ℝ) / q) = (d + 1 : ℝ) / q :=
      Real.mul_self_sqrt (by positivity)
    calc (#M : ℝ) * ((q : ℝ) ^ 5 * N) * (3 * Real.sqrt ((d + 1 : ℝ) / q))
        = ((#M : ℝ) * (3 * Real.sqrt ((d + 1 : ℝ) / q))) * ((q : ℝ) ^ 5 * N) := by ring
      _ ≤ 2 * ((q : ℝ) ^ 5 * N) := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = (2 * (q : ℝ) ^ 2) * ((q : ℝ) ^ 3 * N) := by ring
      _ ≤ (3 * (d + 1 : ℝ) * N) * ((q : ℝ) ^ 3 * N) :=
          mul_le_mul_of_nonneg_right hq2_le (by positivity)
      _ = 3 * ((d + 1 : ℝ) / q) * (N : ℝ) ^ 2 * (q : ℝ) ^ 4 := by field_simp [hq_pos.ne']
      _ = Real.sqrt ((d + 1 : ℝ) / q) * (N : ℝ) ^ 2 * ((q : ℝ) ^ 2) ^ 2 *
            (3 * Real.sqrt ((d + 1 : ℝ) / q)) := by
          rw [show Real.sqrt ((d + 1 : ℝ) / q) * (N : ℝ) ^ 2 * ((q : ℝ) ^ 2) ^ 2 *
              (3 * Real.sqrt ((d + 1 : ℝ) / q)) =
              3 * (Real.sqrt ((d + 1 : ℝ) / q) * Real.sqrt ((d + 1 : ℝ) / q)) *
                (N : ℝ) ^ 2 * (q : ℝ) ^ 4 by ring, hsq_eq]
  have hsum_err : (∑ g ∈ M, Real.sqrt ((q : ℝ) ^ 5 * #(D g))) ≤
      Real.sqrt (Real.sqrt ((d + 1 : ℝ) / q)) * (N : ℝ) * (q : ℝ) ^ 2 :=
    le_of_sq_le_sq (hcs.trans ((mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg _)).trans hM_mul))
      (by positivity)
  exact (Finset.sum_le_sum fun g _ => threeDim_pointPlane_mixing_term_le g f (D g)).trans
    (by rw [sum_add_distrib]; linarith)

private theorem sum_plane_residual_agree_eq_hyperplane (T : PlaneTable F 3 d) (f : (Fin 3 → F) → F)
    (L : Finset ((Fin 3 → F) → F)) :
    (∑ P ∈ univ.filter (fun P : AffinePlane F 3 => ∀ g ∈ L, ¬ T.AgreesWith P g),
        #{x ∈ P.points | T.eval P x = f x}) =
      ∑ H ∈ univ.filter (fun H : AffineHyperplane F 3 =>
          ∀ g ∈ L, ¬ ∀ x ∈ H.points, T.eval H.toPlane x = g x),
        #{x ∈ H.points | T.eval H.toPlane x = f x} :=
  Finset.sum_bij (fun P _ => affinePlaneThreeEquivHyperplane P)
    (fun P hP => mem_filter.mpr ⟨mem_univ _, fun g hg hag => (mem_filter.mp hP).2 g hg
      ((PlaneTable.agreesWith_iff ..).mpr fun x hx => by
        simpa using hag x ((affinePlaneThreeEquivHyperplane_points P).symm ▸ hx))⟩)
    (fun _ _ _ _ heq => affinePlaneThreeEquivHyperplane.injective heq)
    (fun H hH => ⟨H.toPlane, mem_filter.mpr ⟨mem_univ _, fun g hg hag => (mem_filter.mp hH).2 g hg
      fun x hx => (PlaneTable.agreesWith_iff ..).mp hag x (AffineHyperplane.toPlane_points H ▸ hx)⟩,
      by simp⟩)
    (fun P _ => congrArg card (Finset.ext fun x => by
      simp [affinePlaneThreeEquivHyperplane_points]))

private theorem sum_low_agree_div_q_mul_card_le (f : (Fin 3 → F) → F)
    (M : Finset ((Fin 3 → F) → F))
    (D : ((Fin 3 → F) → F) → Finset (AffineHyperplane F 3)) {θ : ℝ} (hθ : 0 ≤ θ)
    (hD_disj : (M : Set ((Fin 3 → F) → F)).PairwiseDisjoint D)
    (hM_lt : ∀ g ∈ M, (#{x : Fin 3 → F | g x = f x} : ℝ) ≤ θ * (Fintype.card F : ℝ) ^ 3) :
    let q := Fintype.card F
    let NH := Fintype.card (AffineHyperplane F 3)
    ∑ g ∈ M, (#{x : Fin 3 → F | g x = f x} : ℝ) / q * (#(D g) : ℝ) ≤
      θ * (NH : ℝ) * (q : ℝ) ^ 2 := by
  intro q NH
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  have hsumD : ∑ g ∈ M, (#(D g) : ℝ) ≤ NH := by
    exact_mod_cast (card_biUnion hD_disj).symm ▸ card_le_univ (M.biUnion D)
  calc ∑ g ∈ M, (#{x : Fin 3 → F | g x = f x} : ℝ) / q * #(D g)
      ≤ ∑ g ∈ M, (θ * (q : ℝ) ^ 2) * #(D g) := Finset.sum_le_sum fun g hg =>
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hq_pos).mpr (by linarith [hM_lt g hg]))
          (Nat.cast_nonneg _)
    _ = (θ * (q : ℝ) ^ 2) * ∑ g ∈ M, (#(D g) : ℝ) := (mul_sum ..).symm
    _ ≤ (θ * (q : ℝ) ^ 2) * NH := mul_le_mul_of_nonneg_left hsumD (by positivity)
    _ = θ * (NH : ℝ) * (q : ℝ) ^ 2 := by ring

/-- **3D point-vs-plane list-decoding error bound.** For `T : PlaneTable F 3 d`, `f`,
and `θ ≥ 0`, there exists a finite list `L` of global degree-`≤ d` polynomials agreeing with `f`
on `≥ θ * |F| ^ 3` points (every such polynomial lies in `L`) whose residual point-plane
agreement error is at most `(θ + 4 * ((d + 1) / |F|) ^ (1 / 4)) * N * q ^ 2`. -/
theorem threeDim_pointVsPlane_list_error (T : PlaneTable F 3 d) (f : (Fin 3 → F) → F)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    let q := Fintype.card F
    let N := Fintype.card (AffinePlane F 3)
    ∃ L : Finset ((Fin 3 → F) → F),
      (∀ g, g ∈ L ↔ g ∈ reedMuller F 3 d ∧ θ * (q : ℝ) ^ 3 ≤ (#{x : Fin 3 → F | g x = f x} : ℝ)) ∧
      ((∑ P ∈ univ.filter (fun P : AffinePlane F 3 => ∀ g ∈ L, ¬ T.AgreesWith P g),
          #{x ∈ P.points | T.eval P x = f x} : ℕ) : ℝ) ≤
        (θ + 4 * Real.sqrt (Real.sqrt ((d + 1 : ℝ) / q))) * (N : ℝ) * (q : ℝ) ^ 2 := by
  classical
  intro q N
  let L := univ.filter fun g : (Fin 3 → F) → F =>
    g ∈ reedMuller F 3 d ∧ θ * (q : ℝ) ^ 3 ≤ (#{x : Fin 3 → F | g x = f x} : ℝ)
  refine ⟨L, fun g => by simp [L], ?_⟩
  by_cases hdq : 2 * d + 2 ≤ q
  swap
  · have htriv : ((∑ P ∈ univ.filter (fun P : AffinePlane F 3 => ∀ g ∈ L, ¬ T.AgreesWith P g),
        #{x ∈ P.points | T.eval P x = f x} : ℕ) : ℝ) ≤ (N : ℝ) * (q : ℝ) ^ 2 := by
      exact_mod_cast (Finset.sum_le_sum fun (P : AffinePlane F 3) _ =>
        (card_filter_le _ _).trans P.card_points.le).trans
        (by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_le_univ _))
    have h2 := (one_lt_two_mul_sqrt_of_lt_two_mul_add_two (Nat.lt_of_not_ge hdq)).2
    exact htriv.trans (by nlinarith [show (0 : ℝ) ≤ (N : ℝ) * (q : ℝ) ^ 2 by positivity])
  set NH := Fintype.card (AffineHyperplane F 3)
  have hN_eq : N = NH := Fintype.card_congr affinePlaneThreeEquivHyperplane
  obtain ⟨hdeg, Gbig, hGbig_mem, hGbig_card, D, U, hD_sub, hD_disj, hU_mem, hcover⟩ :=
    exists_heavy_hyperplane_cover T (c := 3) (by norm_num)
  have hM_disj : ((Gbig \ L : Finset _) : Set _).PairwiseDisjoint D := hD_disj.subset sdiff_subset
  have hM_card : (#(Gbig \ L) : ℝ) * (3 * Real.sqrt ((d + 1 : ℝ) / q)) ≤ 2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset))
      (by positivity)).trans hGbig_card
  let ResH := univ.filter fun H : AffineHyperplane F 3 =>
    ∀ g ∈ L, ¬ ∀ x ∈ H.points, T.eval H.toPlane x = g x
  have hsplit : ∑ H ∈ ResH, #{x ∈ H.points | T.eval H.toPlane x = f x} ≤
      (∑ H ∈ U, #{x ∈ H.points | T.eval H.toPlane x = f x}) +
      ∑ g ∈ Gbig \ L, ∑ H ∈ D g, #{x ∈ H.points | g x = f x} := by
    have hRes_sub : ResH ⊆ U ∪ (Gbig \ L).biUnion D := fun H hH => (hcover H).elim
      (mem_union_left _) fun ⟨g, hg, hHD⟩ => mem_union_right _ (mem_biUnion.mpr ⟨g, mem_sdiff.mpr
        ⟨hg, fun hgL => (mem_filter.mp hH).2 g hgL (mem_filter.mp (hD_sub g hg hHD)).2⟩, hHD⟩)
    refine (Finset.sum_le_sum_of_subset hRes_sub).trans
      ((Finset.sum_union_le_of_nonneg fun _ _ => Nat.zero_le _).trans ?_)
    rw [Finset.sum_biUnion hM_disj]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun H hH =>
      (congrArg card (filter_congr fun x hx => by
        rw [(mem_filter.mp (hD_sub g (mem_sdiff.mp hg).1 hH)).2 x hx])).le) _
  have hM_main := sum_low_agree_div_q_mul_card_le f (Gbig \ L) D hθ hM_disj fun g hg =>
    le_of_not_gt fun hgt => (mem_sdiff.mp hg).2 (mem_filter.mpr
      ⟨mem_univ _, ((hGbig_mem g).mp (mem_sdiff.mp hg).1).1, hgt.le⟩)
  rw [sum_plane_residual_agree_eq_hyperplane, hN_eq]
  have hmix := threeDim_pointPlane_mixing_sum_le f hM_disj hM_card
  have hU_err := threeDim_pointPlane_residual_error_le (fun H => T.eval H.toPlane) f hdeg hdq U
    hU_mem
  cast_linarith [hsplit]

private theorem threeDim_pointPlane_overlap_sum_le (f : (Fin 3 → F) → F)
    (hdq : 2 * d + 2 ≤ Fintype.card F) (Gbig : Finset ((Fin 3 → F) → F))
    (D : ((Fin 3 → F) → F) → Finset (AffineHyperplane F 3)) {mMax : ℕ}
    (hGbig_rm : ∀ g ∈ Gbig, g ∈ reedMuller F 3 d)
    (hD_disj : (Gbig : Set ((Fin 3 → F) → F)).PairwiseDisjoint D)
    (hD_le : ∀ g ∈ Gbig, #(D g) ≤ mMax)
    (hGbig_card : (#Gbig : ℝ) * (3 * Real.sqrt ((d + 1 : ℝ) / (Fintype.card F : ℝ))) ≤ 2) :
    ∑ g ∈ Gbig, (#{x : Fin 3 → F | g x = f x} : ℝ) / (Fintype.card F : ℝ) * (#(D g) : ℝ) ≤
      (mMax : ℝ) * (Fintype.card F : ℝ) ^ 2 +
        Real.sqrt (Real.sqrt ((d + 1 : ℝ) / Fintype.card F)) *
          (Fintype.card (AffineHyperplane F 3) : ℝ) * (Fintype.card F : ℝ) ^ 2 := by
  classical
  set q := Fintype.card F
  set NH := Fintype.card (AffineHyperplane F 3)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  let A (g : (Fin 3 → F) → F) := univ.filter fun x : Fin 3 → F => g x = f x
  obtain ⟨B, hB_sub, hB_disj, hB_union⟩ := exists_disjoint_cover Gbig A
  have hsumB : ∑ g ∈ Gbig, (#(B g) : ℝ) ≤ (q : ℝ) ^ 3 := by
    exact_mod_cast (card_biUnion hB_disj).symm ▸ (card_le_univ _).trans (by simp [q])
  have hsumD : ∑ g ∈ Gbig, (#(D g) : ℝ) ≤ NH := by
    exact_mod_cast (card_biUnion hD_disj).symm ▸ card_le_univ (Gbig.biUnion D)
  have hpart1 : ∑ g ∈ Gbig, (#(B g) : ℝ) / q * #(D g) ≤ (mMax : ℝ) * (q : ℝ) ^ 2 :=
    ((Finset.sum_le_sum fun g hg => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hD_le g hg))
      (by positivity)).trans_eq (by rw [← sum_mul, ← sum_div])).trans <|
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsumB hq_pos.le)
        (by positivity)).trans_eq (by field_simp [hq_pos.ne'])
  have hpart2 : (#Gbig : ℝ) * (d : ℝ) * q * NH ≤
      Real.sqrt (Real.sqrt ((d + 1 : ℝ) / q)) * (NH : ℝ) * (q : ℝ) ^ 2 := by
    have hle_sqrt : Real.sqrt ((d + 1 : ℝ) / q) ≤ Real.sqrt (Real.sqrt ((d + 1 : ℝ) / q)) :=
      le_of_sq_le_sq (by
        rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        nlinarith [Real.sqrt_nonneg ((d + 1 : ℝ) / q), Real.sqrt_le_one.mpr
          ((div_le_one hq_pos).mpr (show (d + 1 : ℝ) ≤ q by cast_linarith [hdq]))])
        (Real.sqrt_nonneg _)
    have h1 : (#Gbig : ℝ) * ((d : ℝ) / q) ≤ Real.sqrt ((d + 1 : ℝ) / q) :=
      le_of_mul_le_mul_right (by
        rw [mul_right_comm, mul_left_comm (Real.sqrt _), Real.mul_self_sqrt (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hGbig_card (show (0 : ℝ) ≤ (d : ℝ) / q by positivity),
          div_le_div_of_nonneg_right (show (d : ℝ) ≤ d + 1 by linarith) hq_pos.le,
          show (0 : ℝ) ≤ (d + 1 : ℝ) / q by positivity])
        (show (0 : ℝ) < 3 * Real.sqrt ((d + 1 : ℝ) / q) by positivity)
    exact ((mul_le_mul_of_nonneg_right (h1.trans hle_sqrt)
      (show (0 : ℝ) ≤ (NH : ℝ) * (q : ℝ) ^ 2 by positivity)).trans_eq (by ring)).trans_eq'
      (by field_simp [hq_pos.ne'])
  have hcov_card (g : (Fin 3 → F) → F) (hg : g ∈ Gbig) : #(A g) ≤ #(B g) + #Gbig * d * q ^ 2 :=
    (card_le_card (t := B g ∪ (Gbig.erase g).biUnion fun g' => A g ∩ A g') fun x hx =>
      if hB : x ∈ B g then mem_union_left _ hB else by
        obtain ⟨g', hg', hxB'⟩ := mem_biUnion.mp (hB_union ▸ mem_biUnion.mpr ⟨g, hg, hx⟩)
        exact mem_union_right _ (mem_biUnion.mpr ⟨g', mem_erase.mpr
          ⟨fun heq => hB (heq ▸ hxB'), hg'⟩, mem_inter.mpr ⟨hx, hB_sub g' hg' hxB'⟩⟩)).trans <|
      (card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le.trans <|
        (Finset.sum_le_sum (g := fun _ => d * q ^ 2) fun g' hg' =>
          (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _,
            (mem_filter.mp (mem_inter.mp hx).1).2.trans
              (mem_filter.mp (mem_inter.mp hx).2).2.symm⟩).trans
            (card_reedMuller_eq_le (hGbig_rm g hg) (hGbig_rm g' (mem_of_mem_erase hg'))
              (ne_of_mem_erase hg').symm)).trans <| by
          rw [sum_const, smul_eq_mul, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card_erase_le)) _)
  have hsplit_sum := (Finset.sum_le_sum
    (g := fun g => (#(B g) : ℝ) / q * #(D g) + (#Gbig : ℝ) * (d : ℝ) * q * #(D g)) fun g hg =>
    (mul_le_mul_of_nonneg_right (show (#(A g) : ℝ) / q ≤ (#(B g) : ℝ) / q +
        (#Gbig : ℝ) * (d : ℝ) * q from (div_le_iff₀ hq_pos).mpr (by
        rw [add_mul, div_mul_cancel₀ _ hq_pos.ne']
        cast_linarith [hcov_card g hg])) (Nat.cast_nonneg _)).trans_eq (add_mul ..)).trans_eq
    (by rw [sum_add_distrib, ← mul_sum])
  dsimp only [A] at hsplit_sum
  nlinarith [mul_le_mul_of_nonneg_left hsumD
    (show (0 : ℝ) ≤ (#Gbig : ℝ) * (d : ℝ) * q by positivity)]

/-- **3D single-polynomial point-vs-plane soundness.** For any `PlaneTable F 3 d` and point
function `f : (Fin 3 → F) → F`, there exists `g ∈ reedMuller F 3 d` explaining point-plane
agreement up to `5 * ((d + 1) / |F|) ^ (1 / 4) * N * q ^ 2`. -/
theorem threeDim_pointVsPlane_soundness (T : PlaneTable F 3 d) (f : (Fin 3 → F) → F) :
    ∃ g ∈ reedMuller F 3 d,
      ((∑ P : AffinePlane F 3, #{x ∈ P.points | T.eval P x = f x} : ℕ) : ℝ) ≤
        (#{P : AffinePlane F 3 | T.AgreesWith P g} : ℝ) * (Fintype.card F : ℝ) ^ 2 +
        5 * Real.sqrt (Real.sqrt ((d + 1 : ℝ) / (Fintype.card F : ℝ))) *
          (Fintype.card (AffinePlane F 3) : ℝ) * (Fintype.card F : ℝ) ^ 2 := by
  classical
  set q := Fintype.card F
  by_cases hdq : 2 * d + 2 ≤ q
  swap
  · refine ⟨0, mem_reedMuller.mpr ⟨0, by simp, funext fun _ => by simp⟩, ?_⟩
    have htriv : (∑ P : AffinePlane F 3, #{x ∈ P.points | T.eval P x = f x}) ≤
        Fintype.card (AffinePlane F 3) * q ^ 2 :=
      (Finset.sum_le_sum fun P _ => (card_filter_le _ _).trans P.card_points.le).trans_eq
        (by simp [q])
    have h2 := (one_lt_two_mul_sqrt_of_lt_two_mul_add_two (Nat.lt_of_not_ge hdq)).2
    cast_nlinarith [htriv, show (0 : ℝ) ≤ (Fintype.card (AffinePlane F 3) : ℝ) * (q : ℝ) ^ 2 by
      positivity, mul_nonneg (Nat.cast_nonneg (α := ℝ) #{P : AffinePlane F 3 | T.AgreesWith P 0})
      (sq_nonneg (q : ℝ))]
  obtain ⟨hdeg, Gbig, hGbig_mem, hGbig_card, D, U, hD_sub, hD_disj, hU_mem, hcover⟩ :=
    exists_heavy_hyperplane_cover T (c := 3) (by norm_num)
  obtain ⟨g₀, hg₀_rm, hg₀_max⟩ := exists_max_reedMuller_hyperplane_agree
    (fun g => univ.filter fun H : AffineHyperplane F 3 => ∀ x ∈ H.points, T.eval H.toPlane x = g x)
    Gbig fun g hg => ((hGbig_mem g).mp hg).1
  have htot : (∑ H : AffineHyperplane F 3, #{x ∈ H.points | T.eval H.toPlane x = f x}) ≤
      (∑ H ∈ U, #{x ∈ H.points | T.eval H.toPlane x = f x}) +
      ∑ g ∈ Gbig, ∑ H ∈ D g, #{x ∈ H.points | g x = f x} := by
    refine (Finset.sum_le_sum_of_subset fun H _ => (hcover H).elim (mem_union_left _)
      fun ⟨g, hg, hHD⟩ => mem_union_right _ (mem_biUnion.mpr ⟨g, hg, hHD⟩)).trans
      ((Finset.sum_union_le_of_nonneg fun _ _ => Nat.zero_le _).trans ?_)
    rw [Finset.sum_biUnion hD_disj]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun H hH =>
      (congrArg card (filter_congr fun x hx => by
        rw [(mem_filter.mp (hD_sub g hg hH)).2 x hx])).le) _
  have hmain := threeDim_pointPlane_overlap_sum_le f hdq Gbig D
    (fun g hg => ((hGbig_mem g).mp hg).1) hD_disj
    (fun g hg => (card_le_card (hD_sub g hg)).trans (hg₀_max g hg)) hGbig_card
  have hmix := threeDim_pointPlane_mixing_sum_le f hD_disj hGbig_card
  have hU_err := threeDim_pointPlane_residual_error_le (fun H => T.eval H.toPlane) f hdeg hdq U
    hU_mem
  refine ⟨g₀, hg₀_rm, ?_⟩
  rw [Fintype.sum_equiv affinePlaneThreeEquivHyperplane _ (fun H =>
      #{x ∈ H.points | T.eval H.toPlane x = f x}) (fun P => congrArg card (Finset.ext fun x => by
        simp [affinePlaneThreeEquivHyperplane_points])),
    card_plane_agreesWith_eq_hyperplane, Fintype.card_congr affinePlaneThreeEquivHyperplane]
  cast_linarith [htot]

-- Non-vacuous concrete witness invoking `threeDim_planeVsPlane_soundness` with error `< 1`.
private example :
    ∃ p : ℕ, ∃ _ : Fact (Nat.Prime p),
      10 * Real.sqrt (((1 : ℕ) + 1 : ℝ) / (Fintype.card (ZMod p) : ℝ)) < 1 ∧
      ∃ T : PlaneTable (ZMod p) 3 1, ∃ g ∈ reedMuller (ZMod p) 3 1,
        ((∑ P₁ : AffinePlane (ZMod p) 3, #{P₂ : AffinePlane (ZMod p) 3 | T.Consistent P₁ P₂} : ℕ) :
            ℝ) ≤
          (#{P : AffinePlane (ZMod p) 3 | T.AgreesWith P g} : ℝ) *
            (Fintype.card (AffinePlane (ZMod p) 3) : ℝ) +
          10 * Real.sqrt (((1 : ℕ) + 1 : ℝ) / (Fintype.card (ZMod p) : ℝ)) *
            (Fintype.card (AffinePlane (ZMod p) 3) : ℝ) ^ 2 := by
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes 201
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let T : PlaneTable (ZMod p) 3 1 :=
    ⟨fun _ _ => 0, fun P => isDegLeOnFlat_of_mem_reedMuller
      (mem_reedMuller.mpr ⟨0, by simp, funext fun _ => by simp⟩) P⟩
  refine ⟨p, ⟨hp⟩, ?_, T, threeDim_planeVsPlane_soundness T⟩
  rw [ZMod.card]
  have hp_r : (201 : ℝ) ≤ p := by exact_mod_cast hp_ge
  have hsq : (10 * Real.sqrt (((1 : ℕ) + 1 : ℝ) / (p : ℝ))) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity),
      show (10 : ℝ) ^ 2 * (((1 : ℕ) + 1 : ℝ) / (p : ℝ)) = 200 / (p : ℝ) by norm_num; ring,
      one_pow, div_lt_one (by linarith)]
    linarith
  nlinarith [Real.sqrt_nonneg (((1 : ℕ) + 1 : ℝ) / (p : ℝ))]

end ThreeDimBase

end Cslib.Code.RazSafra
