/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.Algebra.CompletedMeasurement
public import CslibFrontier.Foundations.Quantum.Algebra.SuccessfulAgreement
public import Mathlib.Algebra.BigOperators.Expect

/-!
# Agreement restricted to successful outcomes

A projective measurement with failure can be compared with a commuting
projective measurement by multiplying the latter's effects by the success
projection. A separate estimate controls expressions with the complementary
failure projection when the opposing effects have a positive common upper bound.
-/

public section

namespace Cslib.Quantum

open Finset
open scoped BigOperators Real

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

namespace Measurement

variable {α : Type*} [Fintype α]

/-- Successful outcomes are fixed by multiplication by the success projection. -/
theorem IsProjective.successfulEffect_mul_some (P : Measurement (Option α) A)
    (hp : P.IsProjective) (a : α) :
    P.successfulEffect * P.effect (some a) = P.effect (some a) := by
  rw [successfulEffect, sum_mul, sum_eq_single a
    (fun b _ hb => hp.mul_eq_zero fun h => hb (Option.some.inj h)) (by simp), hp]

theorem IsProjective.successfulEffect_mul_self (P : Measurement (Option α) A)
    (hp : P.IsProjective) :
    P.successfulEffect * P.successfulEffect = P.successfulEffect := by
  rw [successfulEffect, mul_sum]
  exact sum_congr rfl fun a _ => hp.successfulEffect_mul_some P a

/-- Gating the second measurement by the first measurement's success projection makes
its squared state distance from the successful outcomes exactly twice their mismatch. -/
theorem sum_norm_sub_success_mul_sq_eq (φ : AlgState A)
    (P : Measurement (Option α) A) (Q : Measurement α A)
    (hp : P.IsProjective) (hq : Q.IsProjective)
    (hc : ∀ a b, Commute (P.effect a) (Q.effect b)) :
    (∑ a, φ.norm (P.effect (some a) - P.successfulEffect * Q.effect a) ^ 2) =
      2 * successfulMismatch φ P Q := by
  let G := P.successfulEffect
  have h (a : α) : φ.norm (P.effect (some a) - G * Q.effect a) ^ 2 =
      (φ (P.effect (some a))).re + (φ (G * Q.effect a)).re -
        2 * (φ (P.effect (some a) * Q.effect a)).re := by
    let E := P.effect (some a)
    let B := Q.effect a
    have hGQ : Commute G B := Commute.sum_left _ _ _ fun _ _ => hc _ _
    have hPG : Commute E G :=
      (Commute.sum_left _ _ _ fun b _ => hp.commute_effect (some b) (some a)).symm
    have hE : star E = E := (P.nonneg _).isSelfAdjoint.star_eq
    have hGB : star (G * B) = G * B := by
      rw [star_mul, P.successfulEffect_mem_Icc.1.isSelfAdjoint.star_eq,
        (Q.nonneg a).isSelfAdjoint.star_eq, ← hGQ.eq]
    have hEGB : E * (G * B) = E * B := by
      rw [← mul_assoc, hPG.eq, hp.successfulEffect_mul_some P a]
    have hGBE : G * B * E = E * B := by
      rw [mul_assoc, ← (hc (some a) a).eq, ← mul_assoc, hp.successfulEffect_mul_some P a]
    have hGBsq : G * B * (G * B) = G * B := calc
      _ = G * (B * G) * B := by simp only [mul_assoc]
      _ = G * (G * B) * B := by rw [← hGQ.eq]
      _ = (G * G) * (B * B) := by simp only [mul_assoc]
      _ = _ := by rw [hp.successfulEffect_mul_self P, show B * B = B from hq a]
    change φ.norm (E - G * B) ^ 2 = _
    rw [AlgState.norm_sq, star_sub, hE, hGB, sub_mul, mul_sub, mul_sub,
      show E * E = E from hp _, hEGB, hGBE, hGBsq]
    simp only [map_sub, Complex.sub_re]; ring
  change (∑ a, φ.norm (P.effect (some a) - G * Q.effect a) ^ 2) = _
  simp only [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← Complex.re_sum, ← map_sum,
    Q.sum_effect, mul_one, successfulMismatch, mul_sub, map_sub, Complex.sub_re]
  simp only [G, successfulEffect, map_sum, Complex.re_sum]; ring

private lemma sum_some_mul_successfulEffect_mul_le {β : Type*} [Fintype β]
    (P : Measurement (Option α) A) (hp : P.IsProjective) (N : Measurement (Option β) A) :
    (∑ a : α, P.effect (some a) * N.successfulEffect * P.effect (some a)) ≤ 1 :=
  (sum_le_sum fun a _ => by
    simpa only [mul_one, hp (some a)] using
      (P.nonneg (some a)).isSelfAdjoint.conjugate_le_conjugate N.successfulEffect_mem_Icc.2).trans
    P.successfulEffect_mem_Icc.2

private lemma star_mul_self_le_one {J : A} (hJ : J ∈ Set.Icc (0 : A) 1) : star J * J ≤ 1 :=
  hJ.1.isSelfAdjoint.star_eq.symm ▸ (mul_self_le_self_of_nonneg_of_le_one hJ.1 hJ.2).trans hJ.2

/-- Products of successful projections of two measurements form a subnormalized family. -/
theorem sum_successful_product_sq_le {β : Type*} [Fintype β]
    (P : Measurement (Option α) A) (N : Measurement (Option β) A)
    (hp : P.IsProjective) (hn : N.IsProjective) :
    (∑ a : β, ∑ g : α, star (P.effect (some g) * N.effect (some a)) *
      (P.effect (some g) * N.effect (some a))) ≤ 1 := by
  have he (a : β) (g : α) :
      star (P.effect (some g) * N.effect (some a)) * (P.effect (some g) * N.effect (some a)) =
        N.effect (some a) * P.effect (some g) * N.effect (some a) := by
    simp only [star_mul, (P.nonneg _).isSelfAdjoint.star_eq,
      (N.nonneg _).isSelfAdjoint.star_eq, ← mul_assoc]
    rw [mul_assoc (N.effect (some a)), hp]
  simpa only [he, ← sum_mul, ← mul_sum, successfulEffect] using
    sum_some_mul_successfulEffect_mul_le N hn P

/-- Sandwiching by the successful projections does not amplify a replacement on the
right. The bound uses one squared norm per outcome of the replaced operator family. -/
theorem abs_sum_successful_sandwich_mul_le {β : Type*} [Fintype β]
    (φ : AlgState A) (P : Measurement (Option α) A) (N : Measurement (Option β) A)
    (hp : P.IsProjective) (D : β → A) :
    |∑ a, ∑ b, (φ (P.effect (some a) * N.effect (some b) * P.effect (some a) * D b)).re| ≤
      √(∑ b, φ.norm (D b) ^ 2) := by
  let X (b : β) := ∑ a : α, P.effect (some a) * N.effect (some b) * P.effect (some a)
  have hX₀ (b : β) : 0 ≤ X b := sum_nonneg fun a _ => by
    simpa only [(P.nonneg (some a)).isSelfAdjoint.star_eq] using
      star_right_conjugate_nonneg (N.nonneg (some b)) (P.effect (some a))
  have hXsum : (∑ b, X b) ≤ 1 := by
    rw [sum_comm]
    simpa only [X, ← sum_mul, ← mul_sum, successfulEffect] using
      sum_some_mul_successfulEffect_mul_le P hp N
  have hX : (∑ b, φ.norm (X b) ^ 2) ≤ 1 :=
    (sum_le_sum (g := fun b => (φ (X b)).re) fun b _ => by
      rw [AlgState.norm_sq, (hX₀ b).isSelfAdjoint.star_eq]
      exact φ.re_apply_mono (mul_self_le_self_of_nonneg_of_le_one (hX₀ b)
        ((single_le_sum (fun i _ => hX₀ i) (mem_univ b)).trans hXsum))).trans
      (by simpa only [← Complex.re_sum, ← map_sum] using φ.re_apply_le_one hXsum)
  rw [sum_comm]
  simpa only [(hX₀ _).isSelfAdjoint.star_eq, X, sum_mul, map_sum, Complex.re_sum] using
    φ.abs_sum_re_star_mul_le_of_normalized X D hX

/-- A sum of matching successful effects of commuting measurements is a positive
contraction. -/
theorem sum_successful_matching_mem_Icc (P : Measurement (Option α) A)
    (B : Measurement α A) (hPB : ∀ a, Commute (P.effect (some a)) (B.effect a)) :
    (∑ a, P.effect (some a) * B.effect a) ∈ Set.Icc (0 : A) 1 := by
  refine ⟨sum_nonneg fun a _ => (hPB a).mul_nonneg (P.nonneg _) (B.nonneg _),
    (sum_le_sum fun a _ => ?_).trans P.successfulEffect_mem_Icc.2⟩
  rw [← sub_nonneg, ← mul_one_sub]
  exact ((Commute.one_right (P.effect (some a))).sub_right (hPB a)).mul_nonneg
    (P.nonneg _) (sub_nonneg.mpr (B.effect_le_one a))

/-- Multiplying the successful projections by a positive contraction gives the
normalization needed for replacement on either side of the product. -/
theorem sum_norm_mul_some_effect_sq_le_one (φ : AlgState A)
    (P : Measurement (Option α) A) (hp : P.IsProjective) (J : A) (hJ : J ∈ Set.Icc (0 : A) 1) :
    (∑ a, φ.norm (J * P.effect (some a)) ^ 2) ≤ 1 := by
  refine (sum_le_sum fun a _ => pow_le_pow_left₀ (φ.norm_nonneg _)
    (φ.norm_mul_le_of_star_mul_self_le_one (star_mul_self_le_one hJ) _) _).trans ?_
  simpa only [mul_one, AlgState.norm_one, one_pow] using sum_norm_some_effect_mul_sq_le φ P hp 1

/-- A positive contraction on the right also normalizes the family of products. -/
theorem sum_norm_some_effect_mul_sq_le_one (φ : AlgState A)
    (P : Measurement (Option α) A) (hp : P.IsProjective) (J : A) (hJ : J ∈ Set.Icc (0 : A) 1) :
    (∑ a, φ.norm (P.effect (some a) * J) ^ 2) ≤ 1 :=
  (sum_norm_some_effect_mul_sq_le φ P hp J).trans
    (AlgState.norm_sq φ J ▸ φ.re_apply_le_one (star_mul_self_le_one hJ))

/-- Swapping the order of two point effects in a product with a positive contraction costs
at most the square root of their pair commutator defect. Projectivity of the preceding
measurements bounds the normalization of the coefficients. -/
theorem abs_sum_mul_pointOrder_sub_le {β : Type*} [Fintype β]
    (φ : AlgState A) (P : Measurement (Option α) A) (N : Measurement (Option β) A)
    (hp : P.IsProjective) (hn : N.IsProjective) (B : Measurement α A) (C : Measurement β A)
    (J : A) (hJ : J ∈ Set.Icc (0 : A) 1) :
    |(∑ a, ∑ b, (φ (P.effect (some a) * N.effect (some b) * J *
        (B.effect a * C.effect b))).re) -
      (∑ a, ∑ b, (φ (P.effect (some a) * N.effect (some b) * J *
        (C.effect b * B.effect a))).re)| ≤ √(pairCommutatorDefect φ B C) := by
  let X (z : α × β) := J * (N.effect (some z.2) * P.effect (some z.1))
  let D (z : α × β) := B.effect z.1 * C.effect z.2 - C.effect z.2 * B.effect z.1
  have hX : (∑ z, φ.norm (X z) ^ 2) ≤ 1 := by
    rw [Fintype.sum_prod_type]
    calc _ ≤ ∑ a : α, ∑ b : β, φ.norm (N.effect (some b) * P.effect (some a)) ^ 2 :=
          sum_le_sum fun a _ => sum_le_sum fun b _ => pow_le_pow_left₀ (φ.norm_nonneg _)
            (φ.norm_mul_le_of_star_mul_self_le_one (star_mul_self_le_one hJ) _) _
      _ ≤ ∑ a : α, φ.norm (P.effect (some a)) ^ 2 :=
        sum_le_sum fun a _ =>
          sum_norm_some_effect_mul_sq_le φ N hn (P.effect (some a))
      _ ≤ 1 := by
          simpa only [mul_one, AlgState.norm_one, one_pow] using
            sum_norm_some_effect_mul_sq_le φ P hp 1
  simpa only [X, D, Fintype.sum_prod_type, star_mul, (P.nonneg _).isSelfAdjoint.star_eq,
    (N.nonneg _).isSelfAdjoint.star_eq, hJ.1.isSelfAdjoint.star_eq, ← mul_assoc,
    mul_sub, map_sub, Complex.sub_re, sum_sub_distrib, pairCommutatorDefect] using
    φ.abs_sum_re_star_mul_le_of_normalized X D hX

/-- Swapping point effects after multiplication by the failure projection. -/
theorem abs_sum_failure_pointOrder_sub_le {β : Type*} [Fintype β]
    (φ : AlgState A) (P : Measurement (Option α) A) (N : Measurement (Option β) A)
    (hp : P.IsProjective) (hn : N.IsProjective) (B : Measurement α A) (C : Measurement β A) :
    |(∑ a, ∑ b, (φ (P.effect (some a) * N.effect (some b) * P.effect none *
        (B.effect a * C.effect b))).re) -
      (∑ a, ∑ b, (φ (P.effect (some a) * N.effect (some b) * P.effect none *
        (C.effect b * B.effect a))).re)| ≤ √(pairCommutatorDefect φ B C) :=
  abs_sum_mul_pointOrder_sub_le φ P N hp hn B C (P.effect none)
    ⟨P.nonneg none, P.effect_le_one none⟩

end Measurement

/-- A common upper bound for the middle operators controls the sum of conjugates
by the failure projection and a normalized family. -/
theorem sum_failure_conjugate_le {ι : Type*} [Fintype ι] (K H : ι → A) (F Z : A)
    (hF : IsSelfAdjoint F) (hFsq : F * F = F) (hK : ∑ i, star (K i) * K i ≤ 1)
    (hZ : 0 ≤ Z) (hle : ∀ i, H i ≤ Z) (hKZ : ∀ i, Commute (K i) Z) (hFZ : Commute F Z) :
    (∑ i, star (K i * F) * H i * (K i * F)) ≤ F * Z := by
  refine (sum_le_sum fun i _ => star_left_conjugate_le_conjugate (hle i) (K i * F)).trans ?_
  have hf : F * (∑ i, star (K i) * K i) * F ≤ F := by
    simpa only [hF.star_eq, mul_one, hFsq] using star_right_conjugate_le_conjugate hK F
  have hsumc : Commute (∑ i, star (K i) * K i) Z :=
    Commute.sum_left _ _ _ fun i _ =>
      (show Commute (star (K i)) Z by
        simpa only [hZ.isSelfAdjoint.star_eq] using (hKZ i).star_star).mul_left (hKZ i)
  have hprod := Commute.mul_nonneg (sub_nonneg.mpr hf) hZ
    (hFZ.sub_left ((hFZ.mul_left hsumc).mul_left hFZ))
  have hterm (i : ι) : star (K i * F) * Z * (K i * F) = F * (star (K i) * K i) * F * Z := by
    simp only [star_mul, hF.star_eq, mul_assoc, (hKZ i).symm.left_comm F, ← hFZ.eq]
  simpa only [sub_mul, sub_nonneg, hterm, ← sum_mul, ← mul_sum] using hprod

/-- A common majorant for contracting effects bounds the error from removing a
commuting success projection. The operators `K` need only satisfy the indicated
sum-of-squares bound. -/
theorem AlgState.abs_sum_failure_mul_le {ι : Type*} [Fintype ι] (φ : AlgState A)
    (K H : ι → A) (F Z : A) (hF : IsSelfAdjoint F) (hFsq : F * F = F)
    (hK : ∑ i, star (K i) * K i ≤ 1)
    (hH : ∀ i, H i ∈ Set.Icc (0 : A) 1) (hZ : 0 ≤ Z) (hle : ∀ i, H i ≤ Z)
    (hKH : ∀ i, Commute (K i) (H i)) (hKZ : ∀ i, Commute (K i) Z)
    (hFH : ∀ i, Commute F (H i)) (hFZ : Commute F Z) :
    |∑ i, (φ (star (K i) * K i * F * H i)).re| ≤ √((φ (F * Z)).re) := by
  let X (i : ι) := K i * F
  have hnormK : (∑ i, φ.norm (K i) ^ 2) ≤ 1 := by
    simpa only [AlgState.norm_sq, ← Complex.re_sum, ← map_sum] using φ.re_apply_le_one hK
  have hnorm : (∑ i, φ.norm (X i * H i) ^ 2) ≤ (φ (F * Z)).re := by
    refine (sum_le_sum (g := fun i => (φ (star (X i) * Z * X i)).re) fun i _ => ?_).trans (by
      simpa only [← Complex.re_sum, ← map_sum] using φ.re_apply_mono
        (sum_failure_conjugate_le K (fun _ => Z) F Z hF hFsq hK hZ (fun _ => le_rfl) hKZ hFZ))
    rw [AlgState.norm_sq, ((hKH i).mul_left (hFH i)).eq, star_mul, (hH i).1.isSelfAdjoint.star_eq,
      mul_assoc, ← mul_assoc (H i)]
    simpa only [mul_assoc] using φ.re_apply_mono (star_left_conjugate_le_conjugate
      ((mul_self_le_self_of_nonneg_of_le_one (hH i).1 (hH i).2).trans (hle i)) (X i))
  simpa only [X, ← mul_assoc] using
    (φ.abs_sum_re_star_mul_le_of_normalized K (fun i => X i * H i) hnormK).trans
      (Real.sqrt_le_sqrt hnorm)

namespace Measurement

variable {α : Type*} [Fintype α]

/-- Replacing a sandwiched successful effect by an arbitrary family `C` changes the bilinear
sum by at most the root summed squared state norm of the difference. -/
theorem abs_sum_sandwich_replace_le (φ : AlgState A)
    (P N : Measurement (Option α) A) (hp : P.IsProjective) (C : α → A) :
    |(∑ a : α, ∑ b : α, (φ (P.effect (some a) * N.effect (some b) *
      P.effect (some a) * N.effect (some b))).re) -
      (∑ a : α, ∑ b : α, (φ (P.effect (some a) * N.effect (some b) *
        P.effect (some a) * C b)).re)| ≤
      √(∑ b : α, φ.norm (N.effect (some b) - C b) ^ 2) := by
  simpa only [mul_sub, map_sub, Complex.sub_re, sum_sub_distrib] using
    abs_sum_successful_sandwich_mul_le φ P N hp (fun b => N.effect (some b) - C b)

/-- Replacing a sandwiched effect by a gated commuting measurement `B` and dropping the inner
`P` projection costs at most the gated state distance of `P` to `B`. -/
theorem abs_sum_matching_replace_le (φ : AlgState A)
    (P N : Measurement (Option α) A) (hp : P.IsProjective)
    (B C : Measurement α A)
    (hPC : ∀ a b, Commute (P.effect a) (C.effect b))
    (hNC : ∀ a b, Commute (N.effect a) (C.effect b)) :
    |(∑ a : α, ∑ b : α, (φ (P.effect (some a) * N.effect (some b) *
      P.effect (some a) * C.effect b)).re) -
      (∑ a : α, ∑ b : α, (φ (P.effect (some a) * N.effect (some b) *
        P.successfulEffect * (C.effect b * B.effect a))).re)| ≤
      √(∑ a : α, φ.norm (P.effect (some a) - P.successfulEffect * B.effect a) ^ 2) := by
  let J := ∑ b : α, N.effect (some b) * C.effect b
  have hJ := sum_successful_matching_mem_Icc N C fun b => hNC _ b
  have hGC (b : α) : Commute P.successfulEffect (C.effect b) :=
    Commute.sum_left _ _ _ fun a _ => hPC _ b
  have h := φ.abs_sum_re_star_mul_le_of_normalized
    (fun a => J * P.effect (some a)) (fun a => P.effect (some a) - P.successfulEffect * B.effect a)
    (sum_norm_mul_some_effect_sq_le_one φ P hp J hJ)
  have hs (a : α) : star (J * P.effect (some a)) = P.effect (some a) * J := by
    rw [star_mul, (P.nonneg (some a)).isSelfAdjoint.star_eq, hJ.1.isSelfAdjoint.star_eq]
  simp only [hs, mul_sub, map_sub, Complex.sub_re, sum_sub_distrib] at h
  simp only [J, mul_sum, sum_mul, map_sum, Complex.re_sum] at h
  simpa only [mul_assoc, (hPC _ _).eq, (hGC _).symm.left_comm] using h

/-- Dropping the matching `B` factor from a product of two measurements costs at most the gated
state distance of `P` to `B`. -/
theorem abs_sum_matching_drop_le (φ : AlgState A)
    (P N : Measurement (Option α) A) (hp : P.IsProjective)
    (B C : Measurement α A)
    (hPB : ∀ a b, Commute (P.effect a) (B.effect b))
    (hNB : ∀ a b, Commute (N.effect a) (B.effect b))
    (hNC : ∀ a b, Commute (N.effect a) (C.effect b)) :
    |(∑ a : α, ∑ b : α, (φ (P.effect (some a) * N.effect (some b) *
      (B.effect a * C.effect b))).re) -
      (∑ a : α, ∑ b : α, (φ (P.effect (some a) * N.effect (some b) * C.effect b)).re)| ≤
      √(∑ a : α, φ.norm (P.effect (some a) - P.successfulEffect * B.effect a) ^ 2) := by
  let J := ∑ b : α, N.effect (some b) * C.effect b
  have hJ := sum_successful_matching_mem_Icc N C fun b => hNC _ b
  have h := φ.abs_sum_re_star_mul_le_of_normalized_right
    (fun a => P.effect (some a) - P.successfulEffect * B.effect a) (fun a => P.effect (some a) * J)
    (sum_norm_some_effect_mul_sq_le_one φ P hp J hJ)
  have hsa (a : α) :
      star (P.effect (some a) - P.successfulEffect * B.effect a) *
        P.effect (some a) = P.effect (some a) - P.effect (some a) * B.effect a := by
    rw [star_sub, star_mul, (P.nonneg _).isSelfAdjoint.star_eq,
      P.successfulEffect_mem_Icc.1.isSelfAdjoint.star_eq, (B.nonneg _).isSelfAdjoint.star_eq,
      sub_mul, hp, mul_assoc, hp.successfulEffect_mul_some, ← (hPB _ _).eq]
  simp only [← mul_assoc, hsa, sub_mul, map_sub, Complex.sub_re, sum_sub_distrib, J, mul_sum,
    map_sum, Complex.re_sum] at h
  rw [abs_sub_comm]
  simpa only [mul_assoc, (hNB _ _).symm.left_comm] using h

/-- Dropping the right measurement factor `C` costs at most the gated state distance of `N` to `C`.
-/
theorem abs_sum_right_drop_le (φ : AlgState A)
    (P N : Measurement (Option α) A) (hn : N.IsProjective) (C : Measurement α A) :
    |(∑ a : α, ∑ b : α, (φ (P.effect (some a) * N.effect (some b) * C.effect b)).re) -
      (∑ a : α, ∑ b : α, (φ (P.effect (some a) * N.effect (some b))).re)| ≤
      √(∑ b : α, φ.norm (N.effect (some b) - N.successfulEffect * C.effect b) ^ 2) := by
  have h := φ.abs_sum_re_star_mul_le_of_normalized
    (fun b => N.effect (some b) * P.successfulEffect)
    (fun b => N.effect (some b) - N.successfulEffect * C.effect b)
    (sum_norm_some_effect_mul_sq_le_one φ N hn _
      P.successfulEffect_mem_Icc)
  have hnG (b : α) : N.effect (some b) * N.successfulEffect = N.effect (some b) :=
    (Commute.sum_left _ _ _ fun a _ => hn.commute_effect (some a) (some b)).symm.eq.trans
      (hn.successfulEffect_mul_some N b)
  have he (b : α) : star (N.effect (some b) * P.successfulEffect) *
      (N.effect (some b) - N.successfulEffect * C.effect b) =
      P.successfulEffect * N.effect (some b) -
        P.successfulEffect * (N.effect (some b) * C.effect b) := by
    rw [star_mul, (N.nonneg (some b)).isSelfAdjoint.star_eq,
      P.successfulEffect_mem_Icc.1.isSelfAdjoint.star_eq, mul_sub, mul_assoc,
      hn (some b), mul_assoc, ← mul_assoc (N.effect (some b)), hnG]
  rw [abs_sub_comm, sum_comm (f := fun a b : α =>
    (φ (P.effect (some a) * N.effect (some b) * C.effect b)).re),
    sum_comm (f := fun a b : α => (φ (P.effect (some a) * N.effect (some b))).re)]
  simp only [he, map_sub, Complex.sub_re, sum_sub_distrib] at h
  simpa only [successfulEffect, sum_mul, map_sum, Complex.re_sum, mul_assoc] using h

/-- Replacing `N` on the left by a commuting copy `R` allows moving `N` across `P` at cost
`2 √(successfulCopyDefect φ N R)`. -/
theorem abs_sum_sandwich_copy_le (φ : AlgState A)
    (P N R : Measurement (Option α) A) (hn : N.IsProjective)
    (hPR : ∀ a b, Commute (P.effect a) (R.effect b))
    (hNR : ∀ a b, Commute (N.effect a) (R.effect b)) :
    |(∑ a : α, ∑ b : α, (φ (P.effect (some a) * N.effect (some b))).re) -
      (∑ a : α, ∑ b : α, (φ (N.effect (some b) * P.effect (some a) * N.effect (some b))).re)| ≤
      2 * √(successfulCopyDefect φ N R) := by
  let G := P.successfulEffect
  let q (b : α) := N.effect (some b)
  let r (b : α) := R.effect (some b)
  have hG := P.successfulEffect_mem_Icc
  have hqr (b : α) : Commute (G * q b) (r b) :=
    (Commute.sum_left _ _ _ fun a _ => hPR (some a) (some b)).mul_left (hNR (some b) (some b))
  have hd (b : α) : star (q b - r b) = q b - r b := by
    simp only [q, r, star_sub, (N.nonneg _).isSelfAdjoint.star_eq,
      (R.nonneg _).isSelfAdjoint.star_eq]
  have h1 : |(∑ b : α, (φ (G * q b)).re) - ∑ b : α, (φ (r b * (G * q b))).re| ≤
      √(successfulCopyDefect φ N R) := by
    have h := φ.abs_sum_re_star_mul_le_of_normalized (fun b => q b * G)
      (fun b => q b - r b) (sum_norm_some_effect_mul_sq_le_one φ N hn G hG)
    have hterm (b : α) : star (q b * G) * (q b - r b) = G * q b - r b * (G * q b) := by
      rw [star_mul, hG.1.isSelfAdjoint.star_eq, (N.nonneg (some b)).isSelfAdjoint.star_eq,
        mul_sub, mul_assoc G (q b) (q b), show q b * q b = q b from hn _, (hqr b).eq]
    simpa only [hterm, map_sub, Complex.sub_re, sum_sub_distrib,
      successfulCopyDefect, q, r] using h
  have h2 : |(∑ b : α, (φ (r b * (G * q b))).re) - ∑ b : α, (φ (q b * (G * q b))).re| ≤
      √(successfulCopyDefect φ N R) := by
    have h := φ.abs_sum_re_star_mul_le_of_normalized_right
      (fun b => q b - r b) (fun b => G * q b)
      (sum_norm_mul_some_effect_sq_le_one φ N hn G hG)
    rw [abs_sub_comm]
    simpa only [hd, sub_mul, map_sub, Complex.sub_re, sum_sub_distrib,
      successfulCopyDefect, q, r] using h
  have hh := (abs_sub_le (∑ b, (φ (G * q b)).re)
    (∑ b, (φ (r b * (G * q b))).re) (∑ b, (φ (q b * (G * q b))).re)).trans
      ((add_le_add h1 h2).trans_eq (two_mul _).symm)
  rw [sum_comm (f := fun a b : α => (φ (P.effect (some a) * N.effect (some b))).re),
    sum_comm (f := fun a b : α =>
      (φ (N.effect (some b) * P.effect (some a) * N.effect (some b))).re)]
  simpa only [G, q, successfulEffect, mul_sum, sum_mul, map_sum,
    Complex.re_sum, mul_assoc] using hh

/-- Expansion of the mean successful pair commutator defect across a family of projective
completed measurements. -/
theorem mean_successfulPairDefect_eq {X : Type*} [Fintype X]
    (φ : AlgState A) (P : X → Measurement (Option α) A) (hP : ∀ u, (P u).IsProjective) :
    (𝔼 u, 𝔼 v, successfulPairDefect φ (P u) (P v)) =
      2 * ((𝔼 u, 𝔼 v, ∑ a : α, ∑ b : α, (φ
        ((P v).effect (some b) * (P u).effect (some a) * (P v).effect (some b))).re) -
       (𝔼 u, 𝔼 v, ∑ a : α, ∑ b : α, (φ
        ((P u).effect (some a) * (P v).effect (some b) *
          (P u).effect (some a) * (P v).effect (some b))).re)) := by
  let p (u : X) (a : α) := (P u).effect (some a)
  have hterm (u v : X) (a b : α) :
      φ.norm (p u a * p v b - p v b * p u a) ^ 2 =
        (φ (p v b * p u a * p v b)).re + (φ (p u a * p v b * p u a)).re -
          ((φ (p u a * p v b * p u a * p v b)).re +
            (φ (p v b * p u a * p v b * p u a)).re) := by
    have hs (w : X) (c : α) : star (p w c) = p w c :=
      ((P w).nonneg _).isSelfAdjoint.star_eq
    have hp (w : X) (c : α) : p w c * p w c = p w c := hP w _
    rw [AlgState.norm_sq, star_sub, star_mul, star_mul, hs, hs, sub_mul, mul_sub, mul_sub]
    simp only [mul_assoc, ← mul_assoc (p u a) (p u a), ← mul_assoc (p v b) (p v b),
      hp, map_sub, Complex.sub_re]
    simp only [← mul_assoc]
    ring
  let mean (f : X → X → α → α → ℝ) := 𝔼 u, 𝔼 v, ∑ a : α, ∑ b : α, f u v a b
  have hswap (f : X → X → α → α → ℝ) :
      mean (fun u v a b => f v u b a) = mean f :=
    (expect_comm univ univ _).trans
      (expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => sum_comm)
  change mean (fun u v a b => φ.norm (p u a * p v b - p v b * p u a) ^ 2) = _
  have hs1 := hswap fun u v a b => (φ (p v b * p u a * p v b)).re
  have hs2 := hswap fun u v a b => (φ (p u a * p v b * p u a * p v b)).re
  simp only [hterm, mean, sum_add_distrib, sum_sub_distrib, expect_add_distrib,
    expect_sub_distrib] at hs1 hs2 ⊢
  linarith

end Measurement

end Cslib.Quantum
