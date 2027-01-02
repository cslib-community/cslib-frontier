/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPolyCommit.Defs

/-!
# Algebraic Completeness, Schwartz-Zippel Batching Error, and 1-SDH Extraction

Proves the pairing-algebra foundations for `Cslib.Crypto.AIROM.SaltedPolyCommit`:

* Commitment and opening linearity (`polyCommit_setup`, `polyCommit_sum_smul`,
  `polyQuotient_mul_X_sub_C`, `polyOpen_sum_smul`).
* Exact single-point and multi-point batch opening completeness (`polyVerify_polyOpen`,
  `polyBatchVerify_polyBatchOpen`).
* Discrepancy decomposition (`polyBatchVerify_eq_true_iff_sum_discrepancy_eq_zero`) and
  single-pairing equivalence for common evaluation points (`polyBatchVerify_const_points`).
* Algebraic Schwartz-Zippel batching error bound (`card_polyBatchVerify_true_le`,
  `prob_polyBatchVerify_true_le`, `card_batchEvalCheck_true_le`): whenever any individual opening
  claim is false, at most `m` challenges `gamma : F` satisfy the batched check (even over an
  arbitrary `F`-vector space `GT`, without requiring `dim GT = 1`).
* Algebraic 1-SDH trapdoor extraction (`extractTrapdoor_of_singleEvalEquivocation`) from any valid
  single-opening evaluation equivocation under an honest SRS.
-/

namespace Cslib.Crypto.AIROM.SaltedPolyCommit

open Polynomial Cslib.Probability
open scoped BigOperators ENNReal Probability

section LinearityAndCompleteness

variable {F G₁ G₂ Gₜ : Type} [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- Under an honest SRS with trapdoor `tau`, committing to a polynomial of degree at most `d`
evaluates it in the exponent: `polyCommit srs f = f.eval tau * g1`. -/
public theorem polyCommit_setup {d : ℕ} (g₁ : G₁) (g₂ : G₂) (τ : F)
    {f : Polynomial F} (hf : f.natDegree ≤ d) :
    polyCommit (PolyCommitSrs.setup g₁ g₂ d τ) f = f.eval τ • g₁ := by
  have hsum : (∑ i : Fin (d + 1), f.coeff i.val • (τ ^ i.val) • g₁) =
      (∑ i : Fin (d + 1), f.coeff i.val * τ ^ i.val) • g₁ := by
    simp only [smul_smul, ← Finset.sum_smul]
  simp only [polyCommit, PolyCommitSrs.setup]
  rw [hsum, Fin.sum_univ_eq_sum_range (fun i => f.coeff i * τ ^ i),
    ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf)]

omit [AddCommGroup G₂] [Module F G₂] in
/-- `polyCommit` preserves zero. -/
public theorem polyCommit_zero {d : ℕ} (srs : PolyCommitSrs G₁ G₂ d) :
    polyCommit srs (0 : Polynomial F) = 0 := by
  simp only [polyCommit, coeff_zero, zero_smul, Finset.sum_const_zero]

omit [AddCommGroup G₂] [Module F G₂] in
/-- `polyCommit` preserves addition. -/
public theorem polyCommit_add {d : ℕ} (srs : PolyCommitSrs G₁ G₂ d) (f g : Polynomial F) :
    polyCommit srs (f + g) = polyCommit srs f + polyCommit srs g := by
  simp only [polyCommit, coeff_add, add_smul, Finset.sum_add_distrib]

omit [AddCommGroup G₂] [Module F G₂] in
/-- `polyCommit` preserves scalar multiplication. -/
public theorem polyCommit_smul {d : ℕ} (srs : PolyCommitSrs G₁ G₂ d) (c : F) (f : Polynomial F) :
    polyCommit srs (c • f) = c • polyCommit srs f := by
  simp only [polyCommit, smul_eq_C_mul, coeff_C_mul, ← smul_smul, Finset.smul_sum]

omit [AddCommGroup G₂] [Module F G₂] in
/-- `polyCommit` preserves arbitrary finite linear combinations. -/
public theorem polyCommit_sum_smul {ι : Type*} {d : ℕ} (s : Finset ι)
    (srs : PolyCommitSrs G₁ G₂ d) (r : ι → F) (p : ι → Polynomial F) :
    polyCommit srs (∑ i ∈ s, r i • p i) = ∑ i ∈ s, r i • polyCommit srs (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyCommit_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, polyCommit_add, polyCommit_smul, ih, Finset.sum_insert ha]

/-- Fundamental KZG quotient identity: `polyQuotient f z * (X - C z) = f - C (f.eval z)`. -/
public theorem polyQuotient_mul_X_sub_C (f : Polynomial F) (z : F) :
    polyQuotient f z * (X - C z) = f - C (f.eval z) := by
  rw [polyQuotient, mul_comm]
  exact EuclideanDomain.mul_div_cancel Polynomial.X_sub_C_dvd_sub_C_eval

/-- Opening quotient does not increase degree above `d`. -/
public theorem polyQuotient_natDegree_le {f : Polynomial F} {z : F} {d : ℕ}
    (hf : f.natDegree ≤ d) : (polyQuotient f z).natDegree ≤ d := by
  by_cases hq : polyQuotient f z = 0
  · simp [hq]
  · have hmul := natDegree_mul hq (Polynomial.X_sub_C_ne_zero z)
    rw [polyQuotient_mul_X_sub_C, natDegree_X_sub_C] at hmul
    have hsub : (f - C (f.eval z)).natDegree ≤ d :=
      (natDegree_sub_le f (C (f.eval z))).trans (by simp [hf])
    omega

/-- `polyQuotient` preserves finite linear combinations at a common point `z`. -/
public theorem polyQuotient_sum_smul {ι : Type*} (s : Finset ι) (r : ι → F)
    (p : ι → Polynomial F) (z : F) :
    polyQuotient (∑ i ∈ s, r i • p i) z = ∑ i ∈ s, r i • polyQuotient (p i) z := by
  apply mul_right_cancel₀ (Polynomial.X_sub_C_ne_zero z)
  rw [polyQuotient_mul_X_sub_C, Finset.sum_mul]
  have hrhs : ∑ i ∈ s, r i • polyQuotient (p i) z * (X - C z) =
      ∑ i ∈ s, r i • (p i - C ((p i).eval z)) :=
    Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc, polyQuotient_mul_X_sub_C]
  rw [hrhs]
  have heval : (∑ i ∈ s, r i • p i).eval z = ∑ i ∈ s, r i * (p i).eval z := by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [smul_eq_C_mul]
  rw [heval]
  simp only [smul_sub, Finset.sum_sub_distrib, smul_eq_C_mul, map_sum, map_mul]

omit [AddCommGroup G₂] [Module F G₂] in
/-- `polyOpen` preserves finite linear combinations at a common point `z`. -/
public theorem polyOpen_sum_smul {ι : Type*} {d : ℕ} (s : Finset ι)
    (srs : PolyCommitSrs G₁ G₂ d) (r : ι → F) (p : ι → Polynomial F) (z : F) :
    polyOpen srs (∑ i ∈ s, r i • p i) z = ∑ i ∈ s, r i • polyOpen srs (p i) z := by
  simp only [polyOpen, polyQuotient_sum_smul, polyCommit_sum_smul]

/-- Single-point KZG completeness: under an honest setup, every degree-`<= d` polynomial opens
and verifies at every point `z : F`. -/
public theorem polyVerify_polyOpen [DecidableEq Gₜ]
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) {d : ℕ} (τ : F)
    {f : Polynomial F} (hf : f.natDegree ≤ d) (z : F) :
    let srs := PolyCommitSrs.setup g₁ g₂ d τ
    polyVerify e g₁ g₂ srs (polyCommit srs f) z (f.eval z) (polyOpen srs f z) = true := by
  intro srs
  have hq : (polyQuotient f z).eval τ * (τ - z) = f.eval τ - f.eval z := by
    simpa [eval_mul, eval_sub, eval_X, eval_C] using
      congrArg (Polynomial.eval τ) (polyQuotient_mul_X_sub_C f z)
  have hc := polyCommit_setup g₁ g₂ τ hf
  have hqo := polyCommit_setup g₁ g₂ τ (polyQuotient_natDegree_le (z := z) hf)
  change decide (e (polyCommit (PolyCommitSrs.setup g₁ g₂ d τ) f - f.eval z • g₁) g₂ =
    e (polyCommit (PolyCommitSrs.setup g₁ g₂ d τ) (polyQuotient f z)) (τ • g₂ - z • g₂)) = true
  rw [decide_eq_true_eq, hc, hqo, ← sub_smul, ← sub_smul, map_smul, LinearMap.smul_apply,
    map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm, hq]

/-- A single claim fails `polyVerify` iff its target-group discrepancy is nonzero. -/
public theorem polyVerify_eq_true_iff_discrepancy_eq_zero [DecidableEq Gₜ]
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) {d : ℕ}
    (srs : PolyCommitSrs G₁ G₂ d) (c : G₁) (z y : F) (π : G₁) :
    polyVerify e g₁ g₂ srs c z y π = true ↔
      batchDiscrepancy e g₁ g₂ srs c z y π = 0 := by
  simp [polyVerify, batchDiscrepancy, sub_eq_zero]

/-- Two-pairing batch verification equals checking that the random linear combination of the
individual target-group discrepancies vanishes. -/
public theorem polyBatchVerify_eq_true_iff_sum_discrepancy_eq_zero [DecidableEq Gₜ]
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) {d m : ℕ}
    (srs : PolyCommitSrs G₁ G₂ d) (stmt : BatchStatement G₁ F m) (γ : F) :
    polyBatchVerify e g₁ g₂ srs stmt γ = true ↔
      ∑ i : Fin m, γ ^ i.val •
        batchDiscrepancy e g₁ g₂ srs
          (stmt.commits i) (stmt.points i) (stmt.evals i) (stmt.proofs i) = 0 := by
  have hdiff :
      e (∑ i : Fin m,
          γ ^ i.val • (stmt.commits i - stmt.evals i • g₁ + stmt.points i • stmt.proofs i)) g₂ -
        e (polyBatchProof stmt.proofs γ) srs.g2Tau =
      ∑ i : Fin m, γ ^ i.val •
        batchDiscrepancy e g₁ g₂ srs
          (stmt.commits i) (stmt.points i) (stmt.evals i) (stmt.proofs i) := by
    simp only [polyBatchProof, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      map_add, LinearMap.add_apply, map_sub, batchDiscrepancy, ← Finset.sum_sub_distrib, ← smul_sub]
    refine Finset.sum_congr rfl fun i _ => congrArg (γ ^ i.val • ·) ?_
    abel
  unfold polyBatchVerify
  rw [decide_eq_true_eq, ← sub_eq_zero, hdiff]

/-- Batch KZG completeness: an honestly opened batch passes `polyBatchVerify` for every
challenge `gamma : F`. -/
public theorem polyBatchVerify_polyBatchOpen [DecidableEq Gₜ]
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) {d m : ℕ} (τ : F)
    (polys : Fin m → Polynomial F) (hdeg : ∀ i, (polys i).natDegree ≤ d)
    (points : Fin m → F) (γ : F) :
    let srs := PolyCommitSrs.setup g₁ g₂ d τ
    polyBatchVerify e g₁ g₂ srs (polyBatchOpen srs polys points) γ = true := by
  intro srs
  rw [polyBatchVerify_eq_true_iff_sum_discrepancy_eq_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := (polyVerify_eq_true_iff_discrepancy_eq_zero e g₁ g₂ srs
    (polyCommit srs (polys i)) (points i) ((polys i).eval (points i))
    (polyOpen srs (polys i) (points i))).mp (polyVerify_polyOpen e g₁ g₂ τ (hdeg i) (points i))
  simp [polyBatchOpen, hi]

/-- When all claims share a single evaluation point `z`, the 2-pairing batch verification check
reduces to a single `polyVerify` call on the combined commitment, evaluation, and proof. -/
public theorem polyBatchVerify_const_points [DecidableEq Gₜ]
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) {d m : ℕ}
    (srs : PolyCommitSrs G₁ G₂ d) (commits : Fin m → G₁) (z : F)
    (evals : Fin m → F) (proofs : Fin m → G₁) (γ : F) :
    polyBatchVerify e g₁ g₂ srs ⟨commits, fun _ => z, evals, proofs⟩ γ =
      polyVerify e g₁ g₂ srs (polyBatchCommit commits γ) z (polyBatchEval evals γ)
        (polyBatchProof proofs γ) := by
  have h1 : polyBatchVerify e g₁ g₂ srs ⟨commits, fun _ => z, evals, proofs⟩ γ = true ↔
      polyVerify e g₁ g₂ srs (polyBatchCommit commits γ) z (polyBatchEval evals γ)
        (polyBatchProof proofs γ) = true := by
    rw [polyBatchVerify_eq_true_iff_sum_discrepancy_eq_zero,
      polyVerify_eq_true_iff_discrepancy_eq_zero]
    have hrew :
        batchDiscrepancy e g₁ g₂ srs (polyBatchCommit commits γ) z (polyBatchEval evals γ)
          (polyBatchProof proofs γ) =
        ∑ i : Fin m, γ ^ i.val •
          batchDiscrepancy e g₁ g₂ srs (commits i) z (evals i) (proofs i) := by
      simp only [batchDiscrepancy, polyBatchCommit, polyBatchEval, polyBatchProof,
        Finset.sum_smul, ← Finset.sum_sub_distrib, map_sum, LinearMap.sum_apply,
        map_smul, LinearMap.smul_apply, mul_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_sub (γ ^ i.val), map_smul, LinearMap.smul_apply, ← smul_sub]
    rw [hrew]
  exact Bool.eq_iff_iff.mpr h1

end LinearityAndCompleteness

/-! ### Algebraic Schwartz-Zippel Batching Error and 1-SDH Extraction -/

section SoundnessAlgebra

variable {F G₁ G₂ Gₜ : Type} [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ]

private theorem card_roots_power_sum_le {m : ℕ} (c : Fin m → F) {i₀ : Fin m} (hi₀ : c i₀ ≠ 0)
    [Fintype F] [DecidableEq F] :
    (Finset.univ.filter fun γ : F => ∑ i : Fin m, γ ^ i.val * c i = 0).card ≤ m := by
  let P : Polynomial F := ∑ i : Fin m, C (c i) * X ^ i.val
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc : P.coeff i₀.val = 0 := by simp [h0]
    have hce : P.coeff i₀.val = c i₀ := by
      change (Polynomial.lcoeff F i₀.val) P = c i₀
      simp only [P, map_sum, Polynomial.lcoeff_apply, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne
        simp [Ne.symm (Fin.val_ne_of_ne hne)]
      · intro h
        exact absurd (Finset.mem_univ _) h
    exact hi₀ (hce ▸ hc)
  have hdeg : P.natDegree ≤ m := by
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le m, fun i _ => ?_⟩
    exact (natDegree_C_mul_X_pow_le (c i) i.val).trans i.isLt.le
  have hsub : (Finset.univ.filter fun γ : F => ∑ i : Fin m, γ ^ i.val * c i = 0) ⊆
      P.roots.toFinset := by
    intro γ hγ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
    have hev : P.eval γ = ∑ i : Fin m, γ ^ i.val * c i := by
      rw [← Polynomial.coe_evalRingHom]
      simp only [P, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, eval_C, eval_X]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hev, hγ]
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg))

/-- **Algebraic Schwartz-Zippel error for random-linear-combination polynomial evaluations.**
If `evals i0 != (polys i0).eval (points i0)` for some `i0`, then at most `m` challenges `gamma : F`
satisfy `sum_i gamma ^ i * ((polys i).eval (points i) - evals i) = 0`. -/
public theorem card_batchEvalCheck_true_le [Fintype F] [DecidableEq F] {m : ℕ}
    (polys : Fin m → Polynomial F) (points evals : Fin m → F)
    (hbad : ∃ i : Fin m, (polys i).eval (points i) ≠ evals i) :
    (Finset.univ.filter fun γ : F =>
      ∑ i : Fin m, γ ^ i.val * ((polys i).eval (points i) - evals i) = 0).card ≤ m := by
  obtain ⟨i₀, hi₀⟩ := hbad
  exact card_roots_power_sum_le (fun i => (polys i).eval (points i) - evals i)
    (sub_ne_zero.mpr hi₀)

/-- **Algebraic Schwartz-Zippel batching error for 2-pairing KZG batch verification.**
Whenever at least one individual claim in `stmt` fails `polyVerify`, at most `m` challenges
`gamma : F` satisfy `polyBatchVerify e g1 g2 srs stmt gamma = true`. Holds over any `F`-vector
space `GT` without assuming `dim GT = 1`. -/
public theorem card_polyBatchVerify_true_le [Fintype F] [DecidableEq Gₜ]
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) {d m : ℕ}
    (srs : PolyCommitSrs G₁ G₂ d) (stmt : BatchStatement G₁ F m)
    (hbad : batchHasFalse e g₁ g₂ srs stmt = true) :
    (Finset.univ.filter fun γ : F => polyBatchVerify e g₁ g₂ srs stmt γ = true).card ≤ m := by
  classical
  rw [batchHasFalse, decide_eq_true_eq] at hbad
  obtain ⟨i₀, hi₀⟩ := hbad
  let Δ : Fin m → Gₜ := fun i =>
    batchDiscrepancy e g₁ g₂ srs (stmt.commits i) (stmt.points i) (stmt.evals i) (stmt.proofs i)
  have hΔ_ne : Δ i₀ ≠ 0 := fun h0 => by
    have ht := (polyVerify_eq_true_iff_discrepancy_eq_zero e g₁ g₂ srs
      (stmt.commits i₀) (stmt.points i₀) (stmt.evals i₀) (stmt.proofs i₀)).mpr h0
    simp [ht] at hi₀
  let b := Module.Basis.ofVectorSpace F Gₜ
  have hrep_ne : b.repr (Δ i₀) ≠ 0 := fun h0 => hΔ_ne (b.repr.injective (by simpa using h0))
  obtain ⟨j, hj⟩ : ∃ j, b.coord j (Δ i₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hrep_ne (Finsupp.ext fun j => hall j)
  have hsub : (Finset.univ.filter fun γ : F => polyBatchVerify e g₁ g₂ srs stmt γ = true) ⊆
      Finset.univ.filter fun γ : F => ∑ i : Fin m, γ ^ i.val * b.coord j (Δ i) = 0 := by
    intro γ hγ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
    rw [polyBatchVerify_eq_true_iff_sum_discrepancy_eq_zero] at hγ
    have := congrArg (b.coord j) hγ
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using this
  exact (Finset.card_le_card hsub).trans (card_roots_power_sum_le (fun i => b.coord j (Δ i)) hj)

/-- Uniform-challenge probability corollary of `card_polyBatchVerify_true_le`:
whenever `batchHasFalse` holds, a uniform `gamma <- F` passes `polyBatchVerify` with probability
at most `m / |F|`. -/
public theorem prob_polyBatchVerify_true_le [Fintype F] [DecidableEq Gₜ]
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) {d m : ℕ}
    (srs : PolyCommitSrs G₁ G₂ d) (stmt : BatchStatement G₁ F m)
    (hbad : batchHasFalse e g₁ g₂ srs stmt = true) :
    Pr[ProbComp.eval (do
      let γ ← $ᵗ F
      return polyBatchVerify e g₁ g₂ srs stmt γ)] ≤ (m : ℝ) / (Fintype.card F : ℝ) := by
  have heq : Pr[ProbComp.eval (do
      let γ ← $ᵗ F
      return polyBatchVerify e g₁ g₂ srs stmt γ)] =
      ((Finset.univ.filter fun γ : F => polyBatchVerify e g₁ g₂ srs stmt γ = true).card : ℝ) /
        (Fintype.card F : ℝ) := by
    rw [ProbComp.probability_bind, ProbComp.eval_uniform]
    simp only [ProbComp.eval_pure, PMF.pure_apply, PMF.uniformOfFintype_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [← Finset.mul_sum, div_eq_inv_mul]
    congr 1
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun γ _ => ?_
    cases polyBatchVerify e g₁ g₂ srs stmt γ <;> simp
  rw [heq]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast card_polyBatchVerify_true_le e g₁ g₂ srs stmt hbad)
    (Nat.cast_nonneg _)

/-- **Algebraic 1-SDH trapdoor extraction from single-opening evaluation equivocation.**
Given two accepting single openings `(y1, pi1)` and `(y2, pi2)` of the same commitment `c` at point
`z` with `y1 != y2` under an honest SRS with trapdoor `tau`, if `k |-> k * g1` is surjective and
both `k |-> k * g1` and `k |-> k * e g1 g2` are injective, then `tau != z` and
`(y2 - y1)^(-1) * (pi1 - pi2) = (tau - z)^(-1) * g1`. -/
public theorem extractTrapdoor_of_singleEvalEquivocation [DecidableEq F] [DecidableEq Gₜ]
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) {d : ℕ} (τ : F)
    (hg₁_surj : Function.Surjective fun k : F => k • g₁)
    (hg₁_inj : Function.Injective fun k : F => k • g₁)
    (hgt_inj : Function.Injective fun k : F => k • e g₁ g₂)
    (out : SingleEvalOutput G₁ F)
    (h : isSingleEvalEquivocation e g₁ g₂ (PolyCommitSrs.setup g₁ g₂ d τ) out = true) :
    τ ≠ out.point ∧
      (out.eval₂ - out.eval₁)⁻¹ • (out.proof₁ - out.proof₂) = (τ - out.point)⁻¹ • g₁ := by
  simp only [isSingleEvalEquivocation, Bool.and_eq_true, polyVerify] at h
  obtain ⟨⟨hne, h1⟩, h2⟩ := h
  have hne' : out.eval₁ ≠ out.eval₂ := of_decide_eq_true hne
  have h1' : e (out.commit - out.eval₁ • g₁) g₂ =
      e out.proof₁ (τ • g₂ - out.point • g₂) := by
    simpa only [PolyCommitSrs.setup] using of_decide_eq_true h1
  have h2' : e (out.commit - out.eval₂ • g₁) g₂ =
      e out.proof₂ (τ • g₂ - out.point • g₂) := by
    simpa only [PolyCommitSrs.setup] using of_decide_eq_true h2
  obtain ⟨α, hα⟩ := hg₁_surj (out.proof₁ - out.proof₂)
  dsimp only at hα
  have hsub : e ((out.commit - out.eval₁ • g₁) - (out.commit - out.eval₂ • g₁)) g₂ =
      e (out.proof₁ - out.proof₂) (τ • g₂ - out.point • g₂) := by
    rw [map_sub, LinearMap.sub_apply, h1', h2', ← LinearMap.sub_apply, ← map_sub]
  have hel : (out.commit - out.eval₁ • g₁) - (out.commit - out.eval₂ • g₁) =
      (out.eval₂ - out.eval₁) • g₁ := by
    rw [sub_smul]
    abel
  have hgr : τ • g₂ - out.point • g₂ = (τ - out.point) • g₂ := (sub_smul τ out.point g₂).symm
  rw [hel, hgr, ← hα, map_smul, LinearMap.smul_apply, map_smul, map_smul,
    LinearMap.smul_apply, smul_smul] at hsub
  have hsc : out.eval₂ - out.eval₁ = (τ - out.point) * α := hgt_inj hsub
  have hrel : (τ - out.point) • (out.proof₁ - out.proof₂) = (out.eval₂ - out.eval₁) • g₁ := by
    rw [← hα, smul_smul, ← hsc]
  have hdv : out.eval₂ - out.eval₁ ≠ 0 := sub_ne_zero.mpr hne'.symm
  have ht : τ - out.point ≠ 0 := fun h0 => by
    rw [h0, zero_smul] at hrel
    exact hdv (hg₁_inj (by simpa using hrel.symm))
  have hα_eq : α = (out.eval₂ - out.eval₁) * (τ - out.point)⁻¹ := by
    rw [hsc, mul_comm (τ - out.point) α, mul_assoc, mul_inv_cancel₀ ht, mul_one]
  refine ⟨sub_ne_zero.mp ht, ?_⟩
  rw [← hα, smul_smul, hα_eq, ← mul_assoc, inv_mul_cancel₀ hdv, one_mul]

end SoundnessAlgebra

end Cslib.Crypto.AIROM.SaltedPolyCommit
