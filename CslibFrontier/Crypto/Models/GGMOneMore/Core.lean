/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GenericGroup.SymbolicTable
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Span.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Probability.PMF.Uniform

/-!
# Shared algebraic and Schwartz-Zippel primitives for adaptive one-more GGM lower bounds

This module provides the shared affine-subspace, multivariate-polynomial rank, and Schwartz-Zippel
helpers used by the adaptive Generic Group Model (GGM) lower bounds in `GGMOneMore.OMDL` and
`GGMOneMore.GapDH` (building on `GenericGroup.SymbolicTable` for `AffForm`, `affEval`, `affComb`,
tabulation, and key-table representation):

1. **Affine solution subspaces (`affSol`, `affEquiv`, `affIsConst`, `AffIndep`):** for prime `q`,
   any affine form `K` that is non-constant on `affSol C` (which automatically implies `affSol C`
   is nonempty) partitions `affSol C` into `q` equal-sized fibers via an explicit translation
   bijection (`affSol_fiber_card_eq`, `card_affSol_cons_mul`). Consequently, an independent list
   `C` of `r` linear constraints has `|affSol C| * q ^ r = q ^ k` (`card_affSol_mul_pow`), any two
   inequivalent affine forms agree on at most a `1 / q` fraction of `affSol C`
   (`card_affSol_filter_eq_le`), and a uniform draw from `affSol C` disintegrates exactly into a
   uniform scalar `y : ZMod q` followed by a uniform draw from `affSol ((K, y) :: C)`
   (`Internal.uniform_affSol_bind_disintegrate`).
2. **Multivariate polynomial rank and Schwartz-Zippel bounds (`GapPoly`, `gapCoeffYX`):**
   for One-More Gap-DH, every symbolic group element is represented as a polynomial in
   `MvPolynomial (Option (Fin k)) (ZMod q)` where `none` is the secret exponent `sk` and `some i`
   is the `i`-th challenge exponent `x i`. The linear map `gapCoeffYX` extracts the coefficient
   vector of the bilinear monomials `Y * X_i`. If a list `S` of at most `d` vectors spans
   `gapCoeffYX (Q r)` for `d + 1` outputs `Q r` paired with pairwise distinct challenge indices
   `idx r`, then at least one output satisfies `Q r != Y * X_{idx r}`
   (`exists_ne_Y_mul_X_of_span_le`), and Schwartz-Zippel bounds the vanishing probability of any
   nonzero multivariate polynomial of total degree at most `D` over `ZMod q` by `D / q`
   (`Internal.toOuterMeasure_uniform_mvPoly_eq_zero_le`).

## Main definitions

* `Cslib.Crypto.Models.GGMOneMore.affSol`, `Cslib.Crypto.Models.GGMOneMore.affEquiv`,
  `Cslib.Crypto.Models.GGMOneMore.affIsConst`, `Cslib.Crypto.Models.GGMOneMore.AffIndep`:
  linear constraint systems and affine solution subspaces over `ZMod q`.
* `Cslib.Crypto.Models.GGMOneMore.GapPoly`, `Cslib.Crypto.Models.GGMOneMore.gapVarY`,
  `Cslib.Crypto.Models.GGMOneMore.gapVarX`, `Cslib.Crypto.Models.GGMOneMore.gapCoeffYX`:
  symbolic polynomials and bilinear-monomial coefficient extractor for One-More Gap-DH.

## Main results

* `Cslib.Crypto.Models.GGMOneMore.card_affSol_cons_mul`,
  `Cslib.Crypto.Models.GGMOneMore.card_affSol_mul_pow`,
  `Cslib.Crypto.Models.GGMOneMore.card_affSol_filter_eq_le`: exact fiber-splitting, cardinality,
  and collision counting bounds on affine solution subspaces over `ZMod q`.
* `Cslib.Crypto.Models.GGMOneMore.exists_ne_Y_mul_X_of_span_le`: rank obstruction for One-More
  Gap-DH polynomials.
-/

public section

namespace Cslib.Crypto.Models.GGMOneMore

open Cslib Cslib.Crypto.GenericGroup Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Affine solution subspaces over `ZMod q` -/

section AffineSubspaces

variable {k q : ℕ}

/-- The affine solution set of a list of linear constraints `(K, y)` (requiring `affEval x K = y`).
-/
@[expose] def affSol [NeZero q] (C : List (AffForm (Fin k) q × ZMod q)) :
    Finset (Fin k → ZMod q) :=
  Finset.univ.filter fun x => ∀ c ∈ C, affEval x c.1 = c.2

/-- Two affine forms are equivalent modulo `C` when they agree on every point of `affSol C`. -/
@[expose] def affEquiv [NeZero q] (C : List (AffForm (Fin k) q × ZMod q))
    (K₁ K₂ : AffForm (Fin k) q) : Prop :=
  ∀ x ∈ affSol C, affEval x K₁ = affEval x K₂

instance [NeZero q] (C : List (AffForm (Fin k) q × ZMod q)) (K₁ K₂ : AffForm (Fin k) q) :
    Decidable (affEquiv C K₁ K₂) := by
  unfold affEquiv; infer_instance

/-- An affine form `K` is constant modulo `C` when all points of `affSol C` evaluate `K` to the
same scalar. -/
@[expose] def affIsConst [NeZero q] (C : List (AffForm (Fin k) q × ZMod q))
    (K : AffForm (Fin k) q) : Prop :=
  ∃ c : ZMod q, ∀ x ∈ affSol C, affEval x K = c

instance [NeZero q] (C : List (AffForm (Fin k) q × ZMod q)) (K : AffForm (Fin k) q) :
    Decidable (affIsConst C K) := by
  unfold affIsConst; infer_instance

/-- Inductive independence predicate on a constraint list `C`: each newly prepended constraint
`(K, y)` is non-constant on the solution set of the tail. -/
@[expose] def AffIndep [NeZero q] : List (AffForm (Fin k) q × ZMod q) → Prop
  | [] => True
  | (K, _) :: C => AffIndep C ∧ ¬ affIsConst C K

theorem affSol_nil [NeZero q] : affSol (k := k) (q := q) [] = Finset.univ := by
  ext x; simp [affSol]

theorem affSol_cons [NeZero q] (C : List (AffForm (Fin k) q × ZMod q)) (K : AffForm (Fin k) q)
    (y : ZMod q) :
    affSol ((K, y) :: C) = (affSol C).filter fun x => affEval x K = y := by
  ext x
  simp only [affSol, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
    forall_eq_or_imp, and_comm]

private theorem affSol_nonempty_of_not_affIsConst [NeZero q]
    {C : List (AffForm (Fin k) q × ZMod q)} {K : AffForm (Fin k) q}
    (hnc : ¬ affIsConst C K) : (affSol C).Nonempty := by
  by_contra h
  exact hnc ⟨0, fun x hx => absurd ⟨x, hx⟩ h⟩

private theorem affEval_add_smul (x v : Fin k → ZMod q) (t : ZMod q) (K : AffForm (Fin k) q) :
    affEval (x + t • v) K = affEval x K + t * ∑ i, K.coeff i * v i := by
  simp only [affEval, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    mul_left_comm (K.coeff _) t, ← Finset.mul_sum]
  ring

private theorem affEval_sub_eq_sum (x₁ x₂ : Fin k → ZMod q) (K : AffForm (Fin k) q) :
    affEval x₂ K - affEval x₁ K = ∑ i, K.coeff i * (x₂ - x₁) i := by
  simp only [affEval, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

private theorem exists_dir_of_not_affIsConst [NeZero q] {C : List (AffForm (Fin k) q × ZMod q)}
    {K : AffForm (Fin k) q} (hnc : ¬ affIsConst C K) :
    ∃ v : Fin k → ZMod q,
      (∀ c ∈ C, ∑ i, c.1.coeff i * v i = 0) ∧ ∑ i, K.coeff i * v i ≠ 0 := by
  obtain ⟨x₁, hx₁⟩ := affSol_nonempty_of_not_affIsConst hnc
  have hne_const : ¬ ∀ x ∈ affSol C, affEval x K = affEval x₁ K :=
    fun h => hnc ⟨affEval x₁ K, h⟩
  push Not at hne_const
  obtain ⟨x₂, hx₂, hdiff⟩ := hne_const
  refine ⟨x₂ - x₁, fun c hc => ?_, ?_⟩
  · rw [← affEval_sub_eq_sum]
    simp only [affSol, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    rw [hx₂ c hc, hx₁ c hc, sub_self]
  · rw [← affEval_sub_eq_sum]
    exact sub_ne_zero.mpr hdiff

/-- If `K` is non-constant on `affSol C` over prime `q`, then every two fibers
`affSol ((K, y1) :: C)` and `affSol ((K, y2) :: C)` have the same cardinality. -/
theorem affSol_fiber_card_eq [NeZero q] (hq : q.Prime) {C : List (AffForm (Fin k) q × ZMod q)}
    {K : AffForm (Fin k) q} (hnc : ¬ affIsConst C K) (y₁ y₂ : ZMod q) :
    (affSol ((K, y₁) :: C)).card = (affSol ((K, y₂) :: C)).card := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨v, hvC, hvK⟩ := exists_dir_of_not_affIsConst hnc
  let s : ZMod q := ∑ i, K.coeff i * v i
  have hs : s ≠ 0 := hvK
  let shift (a b : ZMod q) (x : Fin k → ZMod q) : Fin k → ZMod q := x + ((b - a) * s⁻¹) • v
  have hmaps (a b : ZMod q) : ∀ x ∈ affSol ((K, a) :: C), shift a b x ∈ affSol ((K, b) :: C) := by
    intro x hx
    rw [affSol_cons, Finset.mem_filter] at hx ⊢
    refine ⟨?_, ?_⟩
    · simp only [affSol, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro c hc
      rw [affEval_add_smul, hvC c hc, mul_zero, add_zero, hx.1 c hc]
    · rw [affEval_add_smul, hx.2, mul_assoc, inv_mul_cancel₀ hs, mul_one, add_sub_cancel]
  refine Finset.card_bij (fun x _ => shift y₁ y₂ x) (hmaps y₁ y₂) ?_ ?_
  · intro x₁ _ x₂ _ h
    have h' : x₁ + ((y₂ - y₁) * s⁻¹) • v = x₂ + ((y₂ - y₁) * s⁻¹) • v := h
    exact add_right_cancel h'
  · intro y hy
    refine ⟨shift y₂ y₁ y, hmaps y₂ y₁ y hy, ?_⟩
    simp only [shift, add_assoc, ← add_smul]
    have hzero : (y₁ - y₂) * s⁻¹ + (y₂ - y₁) * s⁻¹ = 0 := by ring
    rw [hzero, zero_smul, add_zero]

/-- Fiber-splitting identity: if `K` is non-constant on `affSol C`, then
`q * (affSol ((K, y) :: C)).card = (affSol C).card`. -/
theorem card_affSol_cons_mul [NeZero q] (hq : q.Prime) {C : List (AffForm (Fin k) q × ZMod q)}
    {K : AffForm (Fin k) q} (hnc : ¬ affIsConst C K) (y : ZMod q) :
    q * (affSol ((K, y) :: C)).card = (affSol C).card := by
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun x => affEval x K)
    (s := affSol C) (t := (Finset.univ : Finset (ZMod q))) (fun _ _ => Finset.mem_univ _)
  have heq : ∀ y' ∈ (Finset.univ : Finset (ZMod q)),
      ((affSol C).filter fun x => affEval x K = y').card = (affSol ((K, y) :: C)).card := by
    intro y' _
    rw [← affSol_cons]
    exact affSol_fiber_card_eq hq hnc y' y
  rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hsum
  exact hsum.symm

/-- Every fiber of a non-constant affine form on `affSol C` is nonempty. -/
theorem affSol_cons_nonempty [NeZero q] (hq : q.Prime) {C : List (AffForm (Fin k) q × ZMod q)}
    {K : AffForm (Fin k) q} (hnc : ¬ affIsConst C K) (y : ZMod q) :
    (affSol ((K, y) :: C)).Nonempty := by
  have hne := affSol_nonempty_of_not_affIsConst hnc
  rw [← Finset.ne_empty_iff_nonempty]
  intro hemp
  have h := card_affSol_cons_mul hq hnc y
  rw [hemp, Finset.card_empty, mul_zero] at h
  exact (Finset.card_pos.mpr hne).ne' h.symm

/-- An independent constraint list `C` satisfies `(affSol C).card * q ^ C.length = q ^ k`. -/
theorem card_affSol_mul_pow [NeZero q] (hq : q.Prime) :
    ∀ C : List (AffForm (Fin k) q × ZMod q), AffIndep C →
      (affSol C).card * q ^ C.length = q ^ k
  | [], _ => by
      simp [affSol_nil, ZMod.card]
  | (K, y) :: C, ⟨hC, hnc⟩ => by
      have ih := card_affSol_mul_pow hq C hC
      have hmul := card_affSol_cons_mul hq hnc y
      calc (affSol ((K, y) :: C)).card * q ^ ((K, y) :: C).length
          = (q * (affSol ((K, y) :: C)).card) * q ^ C.length := by
              rw [List.length_cons, pow_succ]
              ring
        _ = (affSol C).card * q ^ C.length := by rw [hmul]
        _ = q ^ k := ih

/-- An independent constraint list `C` has nonempty solution set. -/
theorem affSol_nonempty_of_affIndep [NeZero q] (hq : q.Prime)
    {C : List (AffForm (Fin k) q × ZMod q)} (hC : AffIndep C) : (affSol C).Nonempty := by
  rw [← Finset.card_pos]
  have h := card_affSol_mul_pow hq C hC
  by_contra h0
  rw [Nat.eq_zero_of_not_pos h0, zero_mul] at h
  exact (pow_pos hq.pos k).ne' h.symm

/-- An independent constraint list in `k` variables has length at most `k`. -/
theorem length_le_of_affIndep [NeZero q] (hq : q.Prime)
    {C : List (AffForm (Fin k) q × ZMod q)} (hC : AffIndep C) : C.length ≤ k := by
  have h := card_affSol_mul_pow hq C hC
  have hpos : 0 < (affSol C).card := Finset.card_pos.mpr (affSol_nonempty_of_affIndep hq hC)
  have hle : q ^ C.length ≤ q ^ k := by
    calc q ^ C.length = 1 * q ^ C.length := (one_mul _).symm
      _ ≤ (affSol C).card * q ^ C.length := Nat.mul_le_mul_right _ hpos
      _ = q ^ k := h
  exact (Nat.pow_le_pow_iff_right hq.one_lt).mp hle

/-- Two affine forms that are inequivalent on `affSol C` agree on at most a `1 / q` fraction of
`affSol C`. -/
theorem card_affSol_filter_eq_le [NeZero q] (hq : q.Prime) {C : List (AffForm (Fin k) q × ZMod q)}
    {K₁ K₂ : AffForm (Fin k) q} (hnequiv : ¬ affEquiv C K₁ K₂) :
    q * ((affSol C).filter fun x => affEval x K₁ = affEval x K₂).card ≤ (affSol C).card := by
  let D : AffForm (Fin k) q := ⟨K₁.coeff - K₂.coeff, K₁.const - K₂.const⟩
  have hD (x : Fin k → ZMod q) : affEval x D = affEval x K₁ - affEval x K₂ := by
    simp only [D, affEval, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  have hfilt : ((affSol C).filter fun x => affEval x K₁ = affEval x K₂) =
      affSol ((D, 0) :: C) := by
    rw [affSol_cons]
    ext x
    simp only [Finset.mem_filter, hD, sub_eq_zero]
  rw [hfilt]
  by_cases hc : affIsConst C D
  · obtain ⟨c, hc⟩ := hc
    have hc0 : c ≠ 0 := by
      intro h0
      apply hnequiv
      intro x hx
      exact sub_eq_zero.mp ((hD x).symm.trans ((hc x hx).trans h0))
    have hemp : affSol ((D, 0) :: C) = ∅ := by
      rw [affSol_cons, Finset.filter_eq_empty_iff]
      intro x hx heq
      exact hc0 ((hc x hx).symm.trans heq)
    simp [hemp]
  · exact (card_affSol_cons_mul hq hc 0).le

end AffineSubspaces

/-! ### Multivariate polynomials and rank obstruction for One-More Gap-DH -/

section GapPolynomials

variable {k q : ℕ}

/-- Symbolic polynomial over `ZMod q` in secret exponent `Y = X none` and challenge exponents
`X_i = X (some i)`. -/
abbrev GapPoly (k q : ℕ) : Type := MvPolynomial (Option (Fin k)) (ZMod q)

/-- Secret-key indeterminate `Y`. -/
@[expose] noncomputable def gapVarY : GapPoly k q := MvPolynomial.X none

/-- `i`-th challenge indeterminate `X_i`. -/
@[expose] noncomputable def gapVarX (i : Fin k) : GapPoly k q := MvPolynomial.X (some i)

/-- The monomial `Y * X_i`. -/
@[expose] noncomputable def gapMonomYX (i : Fin k) : Option (Fin k) →₀ ℕ :=
  Finsupp.single none 1 + Finsupp.single (some i) 1

/-- Linear map extracting the vector of `Y * X_i` coefficients from a `GapPoly k q`. -/
@[expose] noncomputable def gapCoeffYX (P : GapPoly k q) : Fin k → ZMod q :=
  fun i => P.coeff (gapMonomYX i)

@[simp] theorem gapCoeffYX_C (c : ZMod q) : gapCoeffYX (k := k) (MvPolynomial.C c) = 0 := by
  ext i
  simp only [gapCoeffYX, Pi.zero_apply, MvPolynomial.coeff_C]
  split_ifs with h
  · exfalso
    have h0 := congrArg (fun f : Option (Fin k) →₀ ℕ => f none) h
    simp [gapMonomYX] at h0
  · rfl

@[simp] theorem gapCoeffYX_Y : gapCoeffYX (k := k) (q := q) gapVarY = 0 := by
  ext i
  simp only [gapCoeffYX, gapVarY, Pi.zero_apply, MvPolynomial.X, MvPolynomial.coeff_monomial]
  split_ifs with h
  · exfalso
    have h0 := congrArg (fun f : Option (Fin k) →₀ ℕ => f (some i)) h
    simp [gapMonomYX] at h0
  · rfl

@[simp] theorem gapCoeffYX_X (j : Fin k) : gapCoeffYX (k := k) (q := q) (gapVarX j) = 0 := by
  ext i
  simp only [gapCoeffYX, gapVarX, Pi.zero_apply, MvPolynomial.X, MvPolynomial.coeff_monomial]
  split_ifs with h
  · exfalso
    have h0 := congrArg (fun f : Option (Fin k) →₀ ℕ => f none) h
    simp [gapMonomYX] at h0
  · rfl

theorem gapCoeffYX_add (P₁ P₂ : GapPoly k q) :
    gapCoeffYX (P₁ + P₂) = gapCoeffYX P₁ + gapCoeffYX P₂ := by
  ext i
  simp [gapCoeffYX]

theorem gapCoeffYX_C_mul (c : ZMod q) (P : GapPoly k q) :
    gapCoeffYX (MvPolynomial.C c * P) = c • gapCoeffYX P := by
  ext i
  simp [gapCoeffYX]

theorem gapCoeffYX_Y_mul_X (j : Fin k) :
    gapCoeffYX (k := k) (q := q) (gapVarY * gapVarX j) = Pi.single j 1 := by
  ext i
  have hmul : (gapVarY : GapPoly k q) * gapVarX j = MvPolynomial.monomial (gapMonomYX j) 1 := by
    simp [gapVarY, gapVarX, gapMonomYX, MvPolynomial.X]
  rw [gapCoeffYX, hmul, MvPolynomial.coeff_monomial]
  by_cases hij : i = j
  · subst hij; simp
  · rw [Pi.single_eq_of_ne hij, ite_eq_right]
    intro heq
    exfalso
    have h0 := congrArg (fun f : Option (Fin k) →₀ ℕ => f (some j)) heq
    simp [gapMonomYX, hij] at h0

/-- **Rank obstruction for One-More Gap-DH:** if `S` has at most `d` vectors in `Fin k -> ZMod q`
and every `gapCoeffYX (Q r)` lies in `Submodule.span (ZMod q) S.toFinset`, then for any
injective index map `idx : Fin (d + 1) -> Fin k`, at least one output `Q r` differs from
`Y * X_{idx r}`. -/
theorem exists_ne_Y_mul_X_of_span_le (hq : q.Prime) {d : ℕ}
    {S : List (Fin k → ZMod q)} (hS : S.length ≤ d)
    {idx : Fin (d + 1) → Fin k} (hidx : Function.Injective idx)
    {Q : Fin (d + 1) → GapPoly k q}
    (hQ : ∀ r, gapCoeffYX (Q r) ∈ Submodule.span (ZMod q) (S.toFinset : Set (Fin k → ZMod q))) :
    ∃ r : Fin (d + 1), Q r ≠ gapVarY * gapVarX (idx r) := by
  have : Fact q.Prime := ⟨hq⟩
  by_contra hAll
  push Not at hAll
  let V : Submodule (ZMod q) (Fin k → ZMod q) :=
    Submodule.span (ZMod q) (S.toFinset : Set (Fin k → ZMod q))
  let v : Fin (d + 1) → V := fun r =>
    ⟨Pi.single (idx r) (1 : ZMod q), by
      have hr := hQ r
      rwa [hAll r, gapCoeffYX_Y_mul_X] at hr⟩
  have hv_indep : LinearIndependent (ZMod q) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc r₀
    have h0 := congrArg (fun w : V => w.val (idx r₀)) hc
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, Submodule.coe_sum, Finset.sum_apply,
      SetLike.val_smul, Pi.smul_apply, smul_eq_mul, v] at h0
    rw [Finset.sum_eq_single r₀
      (fun r _ hne => by simp [Pi.single_eq_of_ne (hidx.ne hne).symm])
      (fun h => absurd (Finset.mem_univ r₀) h)] at h0
    simpa using h0
  have hcard_le : d + 1 ≤ Module.finrank (ZMod q) V := by
    simpa [Fintype.card_fin] using hv_indep.fintype_card_le_finrank
  have hrank_le : Module.finrank (ZMod q) V ≤ d := by
    refine (finrank_span_le_card (S.toFinset : Set (Fin k → ZMod q))).trans ?_
    have hcard_eq : (S.toFinset : Set (Fin k → ZMod q)).toFinset = S.toFinset := by
      ext x; simp
    rw [hcard_eq]
    exact (List.toFinset_card_le S).trans hS
  omega

end GapPolynomials

/-! ### Internal probability and Schwartz-Zippel helpers -/

namespace Internal

variable {k q : ℕ}

/-- Uniform disintegration of `affSol C` along a non-constant affine form `K`: sampling `x`
uniformly from `affSol C` and passing `(affEval x K, x)` to `f` equals sampling `y` uniformly from
`ZMod q` and then `x` uniformly from `affSol ((K, y) :: C)`. -/
theorem uniform_affSol_bind_disintegrate [NeZero q] (hq : q.Prime)
    {C : List (AffForm (Fin k) q × ZMod q)} {K : AffForm (Fin k) q} {α : Type}
    (hne : (affSol C).Nonempty) (hnc : ¬ affIsConst C K)
    (f : ZMod q → (Fin k → ZMod q) → PMF α) :
    (PMF.uniformOfFinset (affSol C) hne).bind (fun x => f (affEval x K) x) =
      (PMF.uniformOfFintype (ZMod q)).bind fun y =>
        (PMF.uniformOfFinset (affSol ((K, y) :: C)) (affSol_cons_nonempty hq hnc y)).bind
          fun x => f y x := by
  ext a
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, ZMod.card]
  have hpart : ∀ x : Fin k → ZMod q,
      PMF.uniformOfFinset (affSol C) hne x * f (affEval x K) x a =
        ∑' y : ZMod q, (q : ℝ≥0∞)⁻¹ *
          (PMF.uniformOfFinset (affSol ((K, y) :: C)) (affSol_cons_nonempty hq hnc y) x *
            f y x a) := by
    intro x
    rw [tsum_fintype]
    by_cases hx : x ∈ affSol C
    · rw [Finset.sum_eq_single (affEval x K)]
      · have hx' : x ∈ affSol ((K, affEval x K) :: C) := by
          rw [affSol_cons, Finset.mem_filter]; exact ⟨hx, rfl⟩
        have hmul := card_affSol_cons_mul hq hnc (affEval x K)
        have hinv : (q : ℝ≥0∞)⁻¹ * ((affSol ((K, affEval x K) :: C)).card : ℝ≥0∞)⁻¹ =
            ((affSol C).card : ℝ≥0∞)⁻¹ := by
          rw [← ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hq.ne_zero))
            (Or.inl (ENNReal.natCast_ne_top q)), ← Nat.cast_mul, hmul]
        simp only [PMF.uniformOfFinset_apply, hx, hx', ↓reduceIte, ← mul_assoc, hinv]
      · intro y _ hy
        have hnot : x ∉ affSol ((K, y) :: C) := by
          rw [affSol_cons, Finset.mem_filter]; exact fun h => hy h.2.symm
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [PMF.uniformOfFinset_apply, hx, ↓reduceIte, zero_mul]
      symm
      refine Finset.sum_eq_zero fun y _ => ?_
      have hnot : x ∉ affSol ((K, y) :: C) := by
        rw [affSol_cons, Finset.mem_filter]; exact fun h => hx h.1
      simp [hnot]
  rw [tsum_congr hpart, tsum_comm]
  exact tsum_congr fun y => ENNReal.tsum_mul_left

/-- Under uniform sampling from nonempty `affSol C`, two inequivalent affine forms agree with
probability at most `1 / q`. -/
theorem toOuterMeasure_uniform_affSol_eval_eq_le [NeZero q] (hq : q.Prime)
    {C : List (AffForm (Fin k) q × ZMod q)} (hne : (affSol C).Nonempty)
    {K₁ K₂ : AffForm (Fin k) q} (hnequiv : ¬ affEquiv C K₁ K₂) :
    (PMF.uniformOfFinset (affSol C) hne).toOuterMeasure
      {x | affEval x K₁ = affEval x K₂} ≤ 1 / (q : ℝ≥0∞) := by
  rw [PMF.toOuterMeasure_uniformOfFinset, ← div_eq_mul_inv]
  have hcard := card_affSol_filter_eq_le hq hnequiv
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hc0 : ((affSol C).card : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
  rw [div_eq_mul_inv (1 : ℝ≥0∞), one_mul, ENNReal.div_le_iff hc0 (ENNReal.natCast_ne_top _)]
  calc (((affSol C).filter fun x => affEval x K₁ = affEval x K₂).card : ℝ≥0∞)
      = (q : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞) *
          (((affSol C).filter fun x => affEval x K₁ = affEval x K₂).card : ℝ≥0∞)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hq0 (ENNReal.natCast_ne_top q), one_mul]
    _ ≤ (q : ℝ≥0∞)⁻¹ * ((affSol C).card : ℝ≥0∞) := by
          gcongr
          exact_mod_cast hcard

/-- Under uniform sampling of `z : sigma -> ZMod q`, any nonzero multivariate polynomial of total
degree at most `D` vanishes with probability at most `D / q`. -/
theorem toOuterMeasure_uniform_mvPoly_eq_zero_le {σ : Type*} [Fintype σ] [DecidableEq σ]
    [NeZero q] (hq : q.Prime) {D : ℕ} {P : MvPolynomial σ (ZMod q)} (hP : P ≠ 0)
    (hdeg : P.totalDegree ≤ D) :
    (PMF.uniformOfFintype (σ → ZMod q)).toOuterMeasure
      {z | MvPolynomial.eval z P = 0} ≤ (D : ℝ≥0∞) / q := by
  have : Fact q.Prime := ⟨hq⟩
  have hsz_nat := Cslib.ForMathlib.MvPolynomial.mul_card_filter_eval_eq_zero_piFinset_le (qA := q)
    hP hdeg (fun _ : σ => (Finset.univ : Finset (ZMod q))) (fun _ => by simp [ZMod.card])
  simp only [Fintype.piFinset_univ, Finset.card_univ, Fintype.card_fun, ZMod.card] at hsz_nat
  rw [PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fun, ZMod.card, Nat.cast_pow]
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hpow0 : (q : ℝ≥0∞) ^ Fintype.card σ ≠ 0 := pow_ne_zero _ hq0
  have hpowt : (q : ℝ≥0∞) ^ Fintype.card σ ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top q)
  have hsz : (q : ℝ≥0∞) * ((Finset.univ.filter fun z : σ → ZMod q =>
      MvPolynomial.eval z P = 0).card : ℝ≥0∞) ≤ (D : ℝ≥0∞) * (q : ℝ≥0∞) ^ Fintype.card σ := by
    exact_mod_cast hsz_nat
  rw [← div_eq_mul_inv, ENNReal.div_le_iff hpow0 hpowt, div_eq_mul_inv]
  calc ((Finset.univ.filter fun z : σ → ZMod q => MvPolynomial.eval z P = 0).card : ℝ≥0∞)
      = (q : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞) *
          ((Finset.univ.filter fun z : σ → ZMod q =>
            MvPolynomial.eval z P = 0).card : ℝ≥0∞)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hq0 (ENNReal.natCast_ne_top q), one_mul]
    _ ≤ (q : ℝ≥0∞)⁻¹ * ((D : ℝ≥0∞) * (q : ℝ≥0∞) ^ Fintype.card σ) := mul_le_mul_right hsz _
    _ = (D : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞) ^ Fintype.card σ := by ring

end Internal

end Cslib.Crypto.Models.GGMOneMore
