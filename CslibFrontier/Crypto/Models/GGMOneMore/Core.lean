/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.GenericGroup.Basic
public import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Dimension.Finrank
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PMFSwap

/-!
# Shared algebraic and oracle primitives for adaptive one-more GGM lower bounds

This module provides the shared algebraic, rank, Schwartz-Zippel, and stateful-oracle helpers used
by the adaptive Generic Group Model (GGM) lower bounds in `GGMOneMore.OMDL` and
`GGMOneMore.GapDH`:

1. **Affine forms and solution subspaces (`AffForm`, `affEval`, `affSol`, `affEquiv`,
   `affIsConst`, `AffIndep`):** for prime `q`, any affine form `K` that is non-constant on a
   nonempty affine solution set `affSol C` partitions `affSol C` into `q` equal-sized fibers via
   an explicit translation bijection (`affSol_fiber_card_eq`, `card_affSol_cons_mul`). Consequently,
   an independent list `C` of `r` linear constraints has `|affSol C| * q ^ r = q ^ k`
   (`card_affSol_mul_pow`), any two inequivalent affine forms agree on at most a `1 / q` fraction
   of `affSol C` (`card_affSol_filter_eq_le`), and a uniform draw from `affSol C` disintegrates
   exactly into a uniform scalar `y : ZMod q` followed by a uniform draw from
   `affSol ((K, y) :: C)` (`Internal.uniform_affSol_bind_disintegrate`).
2. **Multivariate polynomial rank and Schwartz-Zippel bounds (`GapPoly`, `gapEv`, `gapCoeffYX`):**
   for One-More Gap-DH, every symbolic group element is represented as a polynomial in
   `MvPolynomial (Option (Fin k)) (ZMod q)` where `none` is the secret exponent `sk` and `some i`
   is the `i`-th challenge exponent `x i`. The linear map `gapCoeffYX` extracts the coefficient
   vector of the bilinear monomials `Y * X_i`. If a list `S` of at most `d` vectors spans
   `gapCoeffYX (Q r)` for `d + 1` outputs `Q r` paired with pairwise distinct challenge indices
   `idx r`, then at least one output satisfies `Q r != Y * X_{idx r}`
   (`exists_ne_Y_mul_X_of_span_le`), and Schwartz-Zippel bounds the vanishing probability of any
   nonzero polynomial of total degree at most `D` by `D / q` (`card_filter_gapEv_eq_zero_le`).
3. **Shared oracle-tabulation and relabeling helpers (`Internal`):** `tabulateM`,
   `map_bind_eq_of_step`, `map_run_tabulateM`, `partialInv_comp_perm`, and `draw`.

## Main definitions

* `Cslib.Crypto.Models.GGMOneMore.AffForm`, `Cslib.Crypto.Models.GGMOneMore.affEval`,
  `Cslib.Crypto.Models.GGMOneMore.affComb`, `Cslib.Crypto.Models.GGMOneMore.affSol`,
  `Cslib.Crypto.Models.GGMOneMore.affEquiv`, `Cslib.Crypto.Models.GGMOneMore.affIsConst`,
  `Cslib.Crypto.Models.GGMOneMore.AffIndep`: affine forms and linear constraint systems over
  `ZMod q`.
* `Cslib.Crypto.Models.GGMOneMore.GapPoly`, `Cslib.Crypto.Models.GGMOneMore.gapEv`,
  `Cslib.Crypto.Models.GGMOneMore.gapVarY`, `Cslib.Crypto.Models.GGMOneMore.gapVarX`,
  `Cslib.Crypto.Models.GGMOneMore.gapCoeffYX`: symbolic polynomials and bilinear-monomial
  coefficient extractor for One-More Gap-DH.

## Main results

* `Cslib.Crypto.Models.GGMOneMore.card_affSol_cons_mul`,
  `Cslib.Crypto.Models.GGMOneMore.card_affSol_mul_pow`,
  `Cslib.Crypto.Models.GGMOneMore.card_affSol_filter_eq_le`: exact fiber-splitting, cardinality,
  and collision counting bounds on affine solution subspaces over `ZMod q`.
* `Cslib.Crypto.Models.GGMOneMore.exists_ne_Y_mul_X_of_span_le`,
  `Cslib.Crypto.Models.GGMOneMore.card_filter_gapEv_eq_zero_le`: rank obstruction and
  Schwartz-Zippel zero-count bound for One-More Gap-DH polynomials.
-/

public section

namespace Cslib.Crypto.Models.GGMOneMore

open Cslib Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Affine forms and affine solution subspaces over `ZMod q` -/

section AffineSubspaces

variable {k q : ℕ}

/-- An affine form `sum_i a_i X_i + b` in `k` variables over `ZMod q`. -/
abbrev AffForm (k q : ℕ) : Type := (Fin k → ZMod q) × ZMod q

/-- Evaluate the affine form `K = (a, b)` at `x : Fin k -> ZMod q`. -/
@[expose] def affEval (x : Fin k → ZMod q) (K : AffForm k q) : ZMod q :=
  ∑ i, K.1 i * x i + K.2

/-- Linear combination `c1 * K1 + c2 * K2` of two affine forms. -/
@[expose] def affComb (c₁ : ZMod q) (K₁ : AffForm k q) (c₂ : ZMod q) (K₂ : AffForm k q) :
    AffForm k q :=
  (c₁ • K₁.1 + c₂ • K₂.1, c₁ * K₁.2 + c₂ * K₂.2)

@[simp] theorem affEval_zero_left (x : Fin k → ZMod q) (b : ZMod q) :
    affEval x (0, b) = b := by
  simp [affEval]

theorem affEval_comb (x : Fin k → ZMod q) (c₁ c₂ : ZMod q) (K₁ K₂ : AffForm k q) :
    affEval x (affComb c₁ K₁ c₂ K₂) = c₁ * affEval x K₁ + c₂ * affEval x K₂ := by
  simp only [affEval, affComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

/-- The affine solution set of a list of linear constraints `(K, y)` (requiring `affEval x K = y`).
-/
@[expose] def affSol [NeZero q] (C : List (AffForm k q × ZMod q)) : Finset (Fin k → ZMod q) :=
  Finset.univ.filter fun x => ∀ c ∈ C, affEval x c.1 = c.2

/-- Two affine forms are equivalent modulo `C` when they agree on every point of `affSol C`. -/
@[expose] def affEquiv [NeZero q] (C : List (AffForm k q × ZMod q))
    (K₁ K₂ : AffForm k q) : Prop :=
  ∀ x ∈ affSol C, affEval x K₁ = affEval x K₂

instance [NeZero q] (C : List (AffForm k q × ZMod q)) (K₁ K₂ : AffForm k q) :
    Decidable (affEquiv C K₁ K₂) := by
  unfold affEquiv; infer_instance

/-- An affine form `K` is constant modulo `C` when all points of `affSol C` evaluate `K` to the
same scalar. -/
@[expose] def affIsConst [NeZero q] (C : List (AffForm k q × ZMod q)) (K : AffForm k q) : Prop :=
  ∃ c : ZMod q, ∀ x ∈ affSol C, affEval x K = c

instance [NeZero q] (C : List (AffForm k q × ZMod q)) (K : AffForm k q) :
    Decidable (affIsConst C K) := by
  unfold affIsConst; infer_instance

/-- Inductive independence predicate on a constraint list `C`: each newly prepended constraint
`(K, y)` is non-constant on the solution set of the tail. -/
@[expose] def AffIndep [NeZero q] : List (AffForm k q × ZMod q) → Prop
  | [] => True
  | (K, _) :: C => AffIndep C ∧ ¬ affIsConst C K

theorem affSol_nil [NeZero q] : affSol (k := k) (q := q) [] = Finset.univ := by
  ext x; simp [affSol]

theorem affSol_cons [NeZero q] (C : List (AffForm k q × ZMod q)) (K : AffForm k q) (y : ZMod q) :
    affSol ((K, y) :: C) = (affSol C).filter fun x => affEval x K = y := by
  ext x
  simp only [affSol, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
    forall_eq_or_imp, and_comm]

private theorem affEval_add_smul (x v : Fin k → ZMod q) (t : ZMod q) (K : AffForm k q) :
    affEval (x + t • v) K = affEval x K + t * ∑ i, K.1 i * v i := by
  simp only [affEval, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    mul_left_comm (K.1 _) t, ← Finset.mul_sum]
  ring

private theorem affEval_sub_eq_sum (x₁ x₂ : Fin k → ZMod q) (K : AffForm k q) :
    affEval x₂ K - affEval x₁ K = ∑ i, K.1 i * (x₂ - x₁) i := by
  simp only [affEval, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

private theorem exists_dir_of_not_affIsConst [NeZero q] {C : List (AffForm k q × ZMod q)}
    {K : AffForm k q} (hne : (affSol C).Nonempty) (hnc : ¬ affIsConst C K) :
    ∃ v : Fin k → ZMod q,
      (∀ c ∈ C, ∑ i, c.1.1 i * v i = 0) ∧ ∑ i, K.1 i * v i ≠ 0 := by
  obtain ⟨x₁, hx₁⟩ := hne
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

/-- If `K` is non-constant on a nonempty `affSol C` over prime `q`, then every two fibers
`affSol ((K, y1) :: C)` and `affSol ((K, y2) :: C)` have the same cardinality. -/
theorem affSol_fiber_card_eq [NeZero q] (hq : q.Prime) {C : List (AffForm k q × ZMod q)}
    {K : AffForm k q} (hne : (affSol C).Nonempty) (hnc : ¬ affIsConst C K) (y₁ y₂ : ZMod q) :
    (affSol ((K, y₁) :: C)).card = (affSol ((K, y₂) :: C)).card := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨v, hvC, hvK⟩ := exists_dir_of_not_affIsConst hne hnc
  let s : ZMod q := ∑ i, K.1 i * v i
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

/-- Fiber-splitting identity: if `K` is non-constant on nonempty `affSol C`, then
`q * (affSol ((K, y) :: C)).card = (affSol C).card`. -/
theorem card_affSol_cons_mul [NeZero q] (hq : q.Prime) {C : List (AffForm k q × ZMod q)}
    {K : AffForm k q} (hne : (affSol C).Nonempty) (hnc : ¬ affIsConst C K) (y : ZMod q) :
    q * (affSol ((K, y) :: C)).card = (affSol C).card := by
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun x => affEval x K)
    (s := affSol C) (t := (Finset.univ : Finset (ZMod q))) (fun _ _ => Finset.mem_univ _)
  have heq : ∀ y' ∈ (Finset.univ : Finset (ZMod q)),
      ((affSol C).filter fun x => affEval x K = y').card = (affSol ((K, y) :: C)).card := by
    intro y' _
    rw [← affSol_cons]
    exact affSol_fiber_card_eq hq hne hnc y' y
  rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hsum
  exact hsum.symm

/-- Every fiber of a non-constant affine form on a nonempty `affSol C` is nonempty. -/
theorem affSol_cons_nonempty [NeZero q] (hq : q.Prime) {C : List (AffForm k q × ZMod q)}
    {K : AffForm k q} (hne : (affSol C).Nonempty) (hnc : ¬ affIsConst C K) (y : ZMod q) :
    (affSol ((K, y) :: C)).Nonempty := by
  rw [← Finset.ne_empty_iff_nonempty]
  intro hemp
  have h := card_affSol_cons_mul hq hne hnc y
  rw [hemp, Finset.card_empty, mul_zero] at h
  exact (Finset.card_pos.mpr hne).ne' h.symm

/-- An independent constraint list `C` satisfies `(affSol C).card * q ^ C.length = q ^ k`. -/
theorem card_affSol_mul_pow [NeZero q] (hq : q.Prime) :
    ∀ C : List (AffForm k q × ZMod q), AffIndep C →
      (affSol C).card * q ^ C.length = q ^ k
  | [], _ => by
      simp [affSol_nil, ZMod.card]
  | (K, y) :: C, ⟨hC, hnc⟩ => by
      have ih := card_affSol_mul_pow hq C hC
      have hne : (affSol C).Nonempty := by
        rw [← Finset.card_pos]
        by_contra h0
        have hcz : (affSol C).card = 0 := Nat.eq_zero_of_not_pos h0
        rw [hcz, zero_mul] at ih
        exact (pow_pos hq.pos k).ne' ih.symm
      have hmul := card_affSol_cons_mul hq hne hnc y
      calc (affSol ((K, y) :: C)).card * q ^ ((K, y) :: C).length
          = (q * (affSol ((K, y) :: C)).card) * q ^ C.length := by
              rw [List.length_cons, pow_succ]
              ring
        _ = (affSol C).card * q ^ C.length := by rw [hmul]
        _ = q ^ k := ih

/-- An independent constraint list `C` has nonempty solution set. -/
theorem affSol_nonempty_of_affIndep [NeZero q] (hq : q.Prime)
    {C : List (AffForm k q × ZMod q)} (hC : AffIndep C) : (affSol C).Nonempty := by
  rw [← Finset.card_pos]
  have h := card_affSol_mul_pow hq C hC
  by_contra h0
  rw [Nat.eq_zero_of_not_pos h0, zero_mul] at h
  exact (pow_pos hq.pos k).ne' h.symm

/-- An independent constraint list in `k` variables has length at most `k`. -/
theorem length_le_of_affIndep [NeZero q] (hq : q.Prime)
    {C : List (AffForm k q × ZMod q)} (hC : AffIndep C) : C.length ≤ k := by
  have h := card_affSol_mul_pow hq C hC
  have hpos : 0 < (affSol C).card := Finset.card_pos.mpr (affSol_nonempty_of_affIndep hq hC)
  have hle : q ^ C.length ≤ q ^ k := by
    calc q ^ C.length = 1 * q ^ C.length := (one_mul _).symm
      _ ≤ (affSol C).card * q ^ C.length := Nat.mul_le_mul_right _ hpos
      _ = q ^ k := h
  exact (Nat.pow_le_pow_iff_right hq.one_lt).mp hle

/-- Two affine forms that are inequivalent on a nonempty `affSol C` agree on at most a `1 / q`
fraction of `affSol C`. -/
theorem card_affSol_filter_eq_le [NeZero q] (hq : q.Prime) {C : List (AffForm k q × ZMod q)}
    (hne : (affSol C).Nonempty) {K₁ K₂ : AffForm k q} (hnequiv : ¬ affEquiv C K₁ K₂) :
    q * ((affSol C).filter fun x => affEval x K₁ = affEval x K₂).card ≤ (affSol C).card := by
  let D : AffForm k q := (K₁.1 - K₂.1, K₁.2 - K₂.2)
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
  · exact (card_affSol_cons_mul hq hne hc 0).le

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

/-- Evaluate a `GapPoly k q` at secret key `sk` and challenge vector `x`. -/
@[expose] noncomputable def gapEv (sk : ZMod q) (x : Fin k → ZMod q) (P : GapPoly k q) : ZMod q :=
  MvPolynomial.eval (Option.elim' sk x) P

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

/-- Division-free Schwartz-Zippel zero-count bound for nonzero `GapPoly k q` of total degree at
most `D`. -/
theorem card_filter_gapEv_eq_zero_le [NeZero q] (hq : q.Prime) {D : ℕ} {P : GapPoly k q}
    (hP : P ≠ 0) (hdeg : P.totalDegree ≤ D) :
    q * (Finset.univ.filter fun z : Option (Fin k) → ZMod q => MvPolynomial.eval z P = 0).card ≤
      D * q ^ (k + 1) := by
  have : Fact q.Prime := ⟨hq⟩
  have hsz := Cslib.ForMathlib.MvPolynomial.mul_card_filter_eval_eq_zero_piFinset_le (qA := q)
    hP hdeg (fun _ : Option (Fin k) => (Finset.univ : Finset (ZMod q)))
    (fun _ => by simp [ZMod.card])
  simpa [Fintype.piFinset_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_option,
    ZMod.card] using hsz

end GapPolynomials

/-! ### Internal probability, tabulation, and relabeling plumbing -/

namespace Internal

open OracleComp

variable {k q : ℕ}

/-- Uniform disintegration of `affSol C` along a non-constant affine form `K`: sampling `x`
uniformly from `affSol C` and passing `(affEval x K, x)` to `f` equals sampling `y` uniformly from
`ZMod q` and then `x` uniformly from `affSol ((K, y) :: C)`. -/
theorem uniform_affSol_bind_disintegrate [NeZero q] (hq : q.Prime)
    {C : List (AffForm k q × ZMod q)} {K : AffForm k q} {α : Type}
    (hne : (affSol C).Nonempty) (hnc : ¬ affIsConst C K)
    (f : ZMod q → (Fin k → ZMod q) → PMF α) :
    (PMF.uniformOfFinset (affSol C) hne).bind (fun x => f (affEval x K) x) =
      (PMF.uniformOfFintype (ZMod q)).bind fun y =>
        (PMF.uniformOfFinset (affSol ((K, y) :: C)) (affSol_cons_nonempty hq hne hnc y)).bind
          fun x => f y x := by
  ext a
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, ZMod.card]
  have hpart : ∀ x : Fin k → ZMod q,
      PMF.uniformOfFinset (affSol C) hne x * f (affEval x K) x a =
        ∑' y : ZMod q, (q : ℝ≥0∞)⁻¹ *
          (PMF.uniformOfFinset (affSol ((K, y) :: C)) (affSol_cons_nonempty hq hne hnc y) x *
            f y x a) := by
    intro x
    rw [tsum_fintype]
    by_cases hx : x ∈ affSol C
    · rw [Finset.sum_eq_single (affEval x K)]
      · have hx' : x ∈ affSol ((K, affEval x K) :: C) := by
          rw [affSol_cons, Finset.mem_filter]; exact ⟨hx, rfl⟩
        have hmul := card_affSol_cons_mul hq hne hnc (affEval x K)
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
    {C : List (AffForm k q × ZMod q)} (hne : (affSol C).Nonempty)
    {K₁ K₂ : AffForm k q} (hnequiv : ¬ affEquiv C K₁ K₂) :
    (PMF.uniformOfFinset (affSol C) hne).toOuterMeasure
      {x | affEval x K₁ = affEval x K₂} ≤ 1 / (q : ℝ≥0∞) := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have hsum' : ∑ x : Fin k → ZMod q,
      Set.indicator {x | affEval x K₁ = affEval x K₂}
        (PMF.uniformOfFinset (affSol C) hne) x =
      (((affSol C).filter fun x => affEval x K₁ = affEval x K₂).card : ℝ≥0∞) *
        ((affSol C).card : ℝ≥0∞)⁻¹ := by
    calc ∑ x : Fin k → ZMod q,
          Set.indicator {x | affEval x K₁ = affEval x K₂}
            (PMF.uniformOfFinset (affSol C) hne) x
        = ∑ x : Fin k → ZMod q,
            if x ∈ (affSol C).filter fun x => affEval x K₁ = affEval x K₂
            then ((affSol C).card : ℝ≥0∞)⁻¹ else 0 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases h1 : affEval x K₁ = affEval x K₂ <;> by_cases h2 : x ∈ affSol C <;>
                simp [Set.indicator, PMF.uniformOfFinset_apply, h1, h2]
      _ = (((affSol C).filter fun x => affEval x K₁ = affEval x K₂).card : ℝ≥0∞) *
            ((affSol C).card : ℝ≥0∞)⁻¹ := by
              rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum', ← div_eq_mul_inv]
  have hcard := card_affSol_filter_eq_le hq hne hnequiv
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

/-- Under uniform sampling of `z : Option (Fin k) -> ZMod q`, any nonzero `GapPoly k q` of total
degree at most `D` vanishes with probability at most `D / q`. -/
theorem toOuterMeasure_uniform_gapPoly_eq_zero_le [NeZero q] (hq : q.Prime) {D : ℕ}
    {P : GapPoly k q} (hP : P ≠ 0) (hdeg : P.totalDegree ≤ D) :
    (PMF.uniformOfFintype (Option (Fin k) → ZMod q)).toOuterMeasure
      {z | MvPolynomial.eval z P = 0} ≤ (D : ℝ≥0∞) / q := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have hsum : ∑ z : Option (Fin k) → ZMod q,
      Set.indicator {z | MvPolynomial.eval z P = 0}
        (PMF.uniformOfFintype (Option (Fin k) → ZMod q)) z =
      ((Finset.univ.filter fun z : Option (Fin k) → ZMod q =>
        MvPolynomial.eval z P = 0).card : ℝ≥0∞) * ((q : ℝ≥0∞) ^ (k + 1))⁻¹ := by
    calc ∑ z : Option (Fin k) → ZMod q,
          Set.indicator {z | MvPolynomial.eval z P = 0}
            (PMF.uniformOfFintype (Option (Fin k) → ZMod q)) z
        = ∑ z : Option (Fin k) → ZMod q,
            if z ∈ Finset.univ.filter fun z : Option (Fin k) → ZMod q =>
              MvPolynomial.eval z P = 0
            then ((q : ℝ≥0∞) ^ (k + 1))⁻¹ else 0 := by
              refine Finset.sum_congr rfl fun z _ => ?_
              by_cases hz : MvPolynomial.eval z P = 0 <;>
                simp [Set.indicator, PMF.uniformOfFintype_apply,
                  Fintype.card_option, ZMod.card, hz]
      _ = ((Finset.univ.filter fun z : Option (Fin k) → ZMod q =>
            MvPolynomial.eval z P = 0).card : ℝ≥0∞) * ((q : ℝ≥0∞) ^ (k + 1))⁻¹ := by
              rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hpow0 : (q : ℝ≥0∞) ^ (k + 1) ≠ 0 := pow_ne_zero _ hq0
  have hpowt : (q : ℝ≥0∞) ^ (k + 1) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top q)
  have hsz : (q : ℝ≥0∞) * ((Finset.univ.filter fun z : Option (Fin k) → ZMod q =>
      MvPolynomial.eval z P = 0).card : ℝ≥0∞) ≤ (D : ℝ≥0∞) * (q : ℝ≥0∞) ^ (k + 1) := by
    exact_mod_cast card_filter_gapEv_eq_zero_le hq hP hdeg
  rw [← div_eq_mul_inv, ENNReal.div_le_iff hpow0 hpowt, div_eq_mul_inv]
  calc ((Finset.univ.filter fun z : Option (Fin k) → ZMod q =>
        MvPolynomial.eval z P = 0).card : ℝ≥0∞)
      = (q : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞) *
          ((Finset.univ.filter fun z : Option (Fin k) → ZMod q =>
            MvPolynomial.eval z P = 0).card : ℝ≥0∞)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hq0 (ENNReal.natCast_ne_top q), one_mul]
    _ ≤ (q : ℝ≥0∞)⁻¹ * ((D : ℝ≥0∞) * (q : ℝ≥0∞) ^ (k + 1)) := mul_le_mul_right hsz _
    _ = (D : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞) ^ (k + 1) := by ring

/-- Draw uniformly from a finset `s : Finset (ZMod q)`, or uniformly from `ZMod q` if `s` is empty.
-/
@[expose] noncomputable def draw [NeZero q] (s : Finset (ZMod q)) : PMF (ZMod q) :=
  if h : s.Nonempty then PMF.uniformOfFinset s h else PMF.uniformOfFintype (ZMod q)

/-- Run `act key` for each `key` in a list and return the resulting lookup table (`0` off-list). -/
@[expose] def tabulateM {I K R : Type} {spec : OracleSpec I} [DecidableEq K] [Zero R]
    (act : K → OracleComp spec R) : List K → OracleComp spec (K → R)
  | [] => pure 0
  | key :: l => do
    let r ← act key
    let t ← tabulateM act l
    return Function.update t key r

theorem isCostBounded_tabulateM {I K R : Type} {spec : OracleSpec I} [DecidableEq K] [Zero R]
    {cost : I → ℕ} {c : ℕ} {act : K → OracleComp spec R}
    (hact : ∀ key, OracleComp.IsCostBounded cost (act key) c) (l : List K) :
    OracleComp.IsCostBounded cost (tabulateM act l) (l.length * c) := by
  induction l with
  | nil => simpa [tabulateM] using OracleComp.IsCostBounded.pure (cost := cost) (0 : K → R) 0
  | cons key l ih =>
    exact ((hact key).bind fun _ => ih.bind_pure).mono (by simp [Nat.succ_mul]; omega)

theorem interpret_tabulateM_pure {I K R : Type} {spec : OracleSpec I} [DecidableEq K] [Zero R]
    (h : (i : I) → PMF (spec i)) (act : K → OracleComp spec R) (g : K → R)
    (hact : ∀ key, OracleComp.interpret h (act key) = PMF.pure (g key)) (l : List K) :
    OracleComp.interpret h (tabulateM act l) =
      PMF.pure fun key => if key ∈ l then g key else 0 := by
  induction l with
  | nil => simp only [tabulateM, OracleComp.interpret_pure, List.not_mem_nil, ite_false]; rfl
  | cons key l ih =>
    simp only [tabulateM, interp_norm, pmf_norm, hact, ih]
    congr 1 with k' : 1
    by_cases hk : k' = key <;> simp [hk]

theorem map_bind_eq_of_step {A A' B B' σ σ' : Type} (φ : A → A') (ψ : B → B')
    (r : σ → σ') (I : σ → Prop) {m : PMF (A × σ)} {m' : PMF (A' × σ')}
    (hm : m.map (fun x => (φ x.1, r x.2)) = m') (hI : ∀ a s, (a, s) ∈ m.support → I s)
    (f : A × σ → PMF (B × σ)) (f' : A' × σ' → PMF (B' × σ'))
    (hf : ∀ a s, I s → (f (a, s)).map (fun x => (ψ x.1, r x.2)) = f' (φ a, r s)) :
    (m.bind f).map (fun x => (ψ x.1, r x.2)) = m'.bind f' := by
  rw [PMF.map_bind, ← hm, PMF.bind_map]
  exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun x hx => hf x.1 x.2 (hI x.1 x.2 hx)

theorem map_run_tabulateM {I I' K R R' Q Q' : Type} {spec : OracleSpec I}
    {spec' : OracleSpec I'} [DecidableEq K] [Zero R] [Zero R']
    (h : (i : I) → StateT Q PMF (spec i)) (h' : (i : I') → StateT Q' PMF (spec' i))
    (act : K → OracleComp spec R) (act' : K → OracleComp spec' R') (φ : R → R') (hφ : φ 0 = 0)
    (r : Q → Q') (I : Q → Prop)
    (hpres : ∀ i s, I s → ∀ a s', (a, s') ∈ (h i s).support → I s')
    (hstep : ∀ key s, I s → ((OracleComp.interpret h (act key)).run s).map
      (fun x => (φ x.1, r x.2)) = (OracleComp.interpret h' (act' key)).run (r s))
    (l : List K) (s : Q) (hs : I s) :
    ((OracleComp.interpret h (tabulateM act l)).run s).map (fun x => (fun k => φ (x.1 k), r x.2)) =
      (OracleComp.interpret h' (tabulateM act' l)).run (r s) := by
  induction l generalizing s with
  | nil => simp [tabulateM, interp_norm, pmf_norm, Pi.zero_def, hφ]
  | cons key l ih =>
    simp only [tabulateM, interp_norm, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure]
    exact map_bind_eq_of_step φ (fun (t : K → R) k => φ (t k)) r I (hstep key s hs)
      (OracleComp.run_interpret_invariant h I hpres (act key) s hs) _ _
      fun a s₁ hs₁ => map_bind_eq_of_step (fun (t : K → R) k => φ (t k))
        (fun (t : K → R) k => φ (t k)) r I (ih s₁ hs₁)
        (OracleComp.run_interpret_invariant h I hpres _ s₁ hs₁) _ _ fun t s₂ _ => by
          rw [PMF.pure_map]
          congr 2 with k'
          by_cases hk : k' = key <;> simp [hk]

theorem partialInv_comp_perm {S : Type} (j : ZMod q ↪ S) (σ : Equiv.Perm (ZMod q)) (ℓ : S) :
    Function.partialInv (fun β => j (σ β)) ℓ = (Function.partialInv j ℓ).map σ.symm := by
  have hj : Function.IsPartialInv j (Function.partialInv j) := j.injective.isPartialInv
  have hjσ : Function.IsPartialInv (fun β => j (σ β)) (Function.partialInv fun β => j (σ β)) :=
    (j.injective.comp σ.injective).isPartialInv
  cases h : Function.partialInv j ℓ with
  | some x =>
    rw [Option.map_some]
    exact (hjσ _ _).mpr (by simpa using (hj x ℓ).mp h)
  | none =>
    rw [Option.map_none]
    by_contra hne
    obtain ⟨β, hβ⟩ := Option.ne_none_iff_exists'.mp hne
    have := (hj (σ β) ℓ).mpr ((hjσ β ℓ).mp hβ)
    simp [h] at this

end Internal

end Cslib.Crypto.Models.GGMOneMore
