/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RingTheory.AlgebraicIndependent.Jacobian
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Real Fewnomial Simplex and Circuit Bounds, Bivariate Trinomials, and Kushnirenko Counterexamples

This module formalizes elementary, Sard-free degree-independent zero bounds and matching extremal
polynomial systems on the positive orthant `ℝ_{>0}^n`:

1. **Gale logarithmic master functions and Bihan fewnomial circuits:** Every non-stationary 1D
   Gale logarithmic master function on the positivity chamber of `n + 1` affine forms has at most
   `n + 1` zeros. By logarithmic Gale duality, `n` real-exponent fewnomials in `n` positive
   variables supported on `n + 1` (simplex) or `n + 2` (circuit) monomials have at most `1` or
   `n + 1` Jacobian-nondegenerate common zeros in `ℝ_{>0}^n`, independent of all exponents and
   degrees, and `n + 1` is attained with equality for every `n ≥ 1` in `MvPolynomial (Fin n) ℝ`.
2. **Bivariate real trinomials and Kushnirenko's conjecture:** Every identically-nonzero 3-term
   Beta trinomial on `(0, 1)` and every pair of real-exponent trinomials in `ℝ_{>0}^2` has at most
   `5` nondegenerate common zeros. The degree-`6` Dickenstein–Rojas–Rusek–Shih system attains
   exact equality `5 > (3 - 1)^2 = 4`, lifting by decoupled block sums to
   `5 ^ (n / 2) * 2 ^ (n % 2) > 2 ^ n` nondegenerate positive zeros in `MvPolynomial (Fin n) ℝ`
   for every `n ≥ 2`.

**REFEREE WATCH:** Requires mandatory independent human mathematician referee review before
any external citation or novelty claim.

AI-agent assisted formalization; NOT human peer review.

## Main definitions

* `MvPolynomial.fewnomialJacMatrix`: formal Jacobian matrix on `ℝ_{>0}^n` of a real-exponent
  fewnomial system.
* `MvPolynomial.drrsTrinomialSys`: the explicit degree-`6` bivariate trinomial system
  `X₀^6 + (44/31) X₁^3 - X₁`, `X₁^6 + (44/31) X₀^3 - X₀`.

## Main results

* `MvPolynomial.ncard_zeros_galeLogMaster_le`: `≤ n + 1` zero bound for non-stationary 1D Gale
  logarithmic master functions on open positivity chambers.
* `MvPolynomial.ncard_nondegPosZeros_fewnomialSimplex_le`: `≤ 1` nondegenerate positive zero bound
  for `n × (n + 1)` real-exponent fewnomial simplex systems.
* `MvPolynomial.ncard_nondegPosZeros_fewnomialCircuit_le`: `≤ n + 1` nondegenerate positive zero
  bound for `n × (n + 2)` real-exponent fewnomial circuit systems.
* `MvPolynomial.ncard_nondegPosZeros_mvPolyCircuit_le`: degree-independent `≤ n + 1` nondegenerate
  positive zero bound for `MvPolynomial (Fin n) ℝ` systems supported on `≤ n + 2` monomials.
* `MvPolynomial.exists_mvPolyCircuit_nondegPosZeros_eq`: exact `= n + 1` attainment in
  `MvPolynomial (Fin n) ℝ` for every `n ≥ 1`.
* `MvPolynomial.ncard_zeros_betaTrinomial_le`: sharp `≤ 5` zero bound for identically-nonzero
  real-exponent Beta trinomials on `(0, 1)`.
* `MvPolynomial.ncard_nondegPosZeros_bivariateTrinomials_le`: sharp `≤ 5` nondegenerate positive
  zero bound for bivariate real-exponent trinomial systems in `ℝ_{>0}^2`.
* `MvPolynomial.drrsTrinomialSys_nondegPosZeros_eq_five`: exact `= 5` nondegenerate positive zeros
  for `drrsTrinomialSys`.
* `MvPolynomial.exists_mvPolyTrinomialSys_nondegPosZeros_eq`: existence of `n` trinomials in
  `MvPolynomial (Fin n) ℝ` with `5 ^ (n / 2) * 2 ^ (n % 2) > 2 ^ n` nondegenerate positive zeros
  for every `n ≥ 2`.

## References

* A. G. Khovanskii, *Dokl. Akad. Nauk SSSR* 1980 [exact locator not verified offline].
* F. Bihan, *J. London Math. Soc.* 2007 [exact locator not verified offline].
* B. Haas, *Beiträge Algebra Geom.* 2002 [exact locator not verified offline].
* T.-Y. Li, J. M. Rojas, and X. Wang, *Discrete Comput. Geom.* 2003
  [exact locator not verified offline].
* A. Dickenstein, J. M. Rojas, K. Rusek, and J. Shih, *Moscow Math. J.* 2007
  [exact locator not verified offline].
-/

public section

namespace MvPolynomial

open Finset
open scoped BigOperators

/-- Formal Jacobian matrix on `ℝ_{>0}^n` of a real-exponent fewnomial system. -/
@[expose] noncomputable def fewnomialJacMatrix {n q : ℕ}
    (Cmat : Fin n → Fin q → ℝ) (α : Fin q → Fin n → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i r =>
    ∑ j : Fin q, Cmat i j * α j r * (x r)⁻¹ * ∏ s : Fin n, (x s) ^ (α j s)

private noncomputable def galeDerivPoly {n : ℕ} (a b w : Fin (n + 1) → ℝ) : Polynomial ℝ :=
  ∑ j : Fin (n + 1), Polynomial.C (w j * a j) *
    ∏ i ∈ Finset.univ.erase j, (Polynomial.C (b i) + Polynomial.C (a i) * Polynomial.X)

private lemma galeDerivPoly_eval {n : ℕ} (a b w : Fin (n + 1) → ℝ) (t : ℝ)
    (ht : ∀ j : Fin (n + 1), 0 < b j + a j * t) :
    Polynomial.eval t (galeDerivPoly a b w) =
      (∏ i : Fin (n + 1), (b i + a i * t)) *
        ∑ j : Fin (n + 1), w j * a j / (b j + a j * t) := by
  unfold galeDerivPoly
  rw [← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    ← Polynomial.coe_evalRingHom, map_prod]
  have hprod :
      (∏ i ∈ Finset.univ.erase j,
          (Polynomial.evalRingHom t) (Polynomial.C (b i) + Polynomial.C (a i) * Polynomial.X)) =
        ∏ i ∈ Finset.univ.erase j, (b i + a i * t) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
  rw [hprod]
  have herase :
      (b j + a j * t) * ∏ i ∈ Finset.univ.erase j, (b i + a i * t) =
        ∏ i : Fin (n + 1), (b i + a i * t) :=
    Finset.mul_prod_erase Finset.univ (fun i => b i + a i * t) (Finset.mem_univ j)
  have hne : b j + a j * t ≠ 0 := ne_of_gt (ht j)
  rw [← herase, mul_comm (b j + a j * t),
    mul_assoc (∏ i ∈ Finset.univ.erase j, (b i + a i * t)),
    mul_div_cancel₀ (w j * a j) hne]
  ring

private lemma galeDerivPoly_natDegree_le {n : ℕ} (a b w : Fin (n + 1) → ℝ) :
    (galeDerivPoly a b w).natDegree ≤ n := by
  unfold galeDerivPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le n, fun j _ => ?_⟩
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hlin : ∀ i ∈ Finset.univ.erase j,
      (Polynomial.C (b i) + Polynomial.C (a i) * Polynomial.X).natDegree ≤ 1 := by
    intro i _
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    rw [Polynomial.natDegree_C, Nat.zero_max]
    exact (Polynomial.natDegree_mul_le).trans (by
      rw [Polynomial.natDegree_C, zero_add]
      exact Polynomial.natDegree_X_le)
  refine (Finset.sum_le_sum hlin).trans ?_
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right, le_refl]

private lemma card_le_natDegree_of_eval_eq_zero (Q : Polynomial ℝ) (hQ : Q ≠ 0)
    (R : Finset ℝ) (hR : ∀ x ∈ R, Polynomial.eval x Q = 0) :
    R.card ≤ Q.natDegree := by
  have hle : R.val ≤ Q.roots := by
    refine (Multiset.le_iff_subset R.nodup).mpr fun x hx => ?_
    rw [Polynomial.mem_roots hQ]
    exact hR x (Finset.mem_def.mpr hx)
  exact (Multiset.card_le_card hle).trans (Polynomial.card_roots' Q)

private lemma hasDerivAt_galeLogMaster {n : ℕ} (a b w : Fin (n + 1) → ℝ) (c t : ℝ)
    (ht : ∀ j : Fin (n + 1), 0 < b j + a j * t) :
    HasDerivAt (fun s => c + ∑ j : Fin (n + 1), w j * Real.log (b j + a j * s))
      (∑ j : Fin (n + 1), w j * a j / (b j + a j * t)) t := by
  have hsum : HasDerivAt (fun s => ∑ j : Fin (n + 1), w j * Real.log (b j + a j * s))
      (∑ j : Fin (n + 1), w j * a j / (b j + a j * t)) t := by
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))),
        HasDerivAt (fun s => w j * Real.log (b j + a j * s))
          (w j * a j / (b j + a j * t)) t := by
      intro j _
      have hlin : HasDerivAt (fun s => b j + a j * s) (a j) t := by
        simpa using ((hasDerivAt_id t).const_mul (a j)).const_add (b j)
      have hlog := hlin.log (ne_of_gt (ht j))
      convert hlog.const_mul (w j) using 1
      ring
    exact HasDerivAt.fun_sum hterm
  simpa using hsum.const_add c

private lemma pos_chamber_mem_of_Icc {n : ℕ} {a b : Fin (n + 1) → ℝ} {u v t : ℝ}
    (hu : ∀ j, 0 < b j + a j * u) (hv : ∀ j, 0 < b j + a j * v)
    (ht : t ∈ Set.Icc u v) (j : Fin (n + 1)) :
    0 < b j + a j * t := by
  rcases ht with ⟨htu, htv⟩
  rcases le_total 0 (a j) with ha | ha
  · nlinarith [hu j]
  · nlinarith [hv j]

private lemma finite_and_ncard_le_of_forall_finset_card_le {α : Type*} {Z : Set α} {k : ℕ}
    (h : ∀ F : Finset α, (↑F : Set α) ⊆ Z → F.card ≤ k) :
    Z.Finite ∧ Z.ncard ≤ k := by
  have hfin : Z.Finite := by
    by_contra hinf
    rw [Set.not_finite] at hinf
    obtain ⟨F, hFZ, hFcard⟩ := hinf.exists_subset_card_eq (k + 1)
    have hle := h F hFZ
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card Z hfin]
  exact h hfin.toFinset (by rw [Set.Finite.coe_toFinset])

/-- On the open positivity chamber of `n + 1` affine forms, any non-stationary logarithmic master
function has at most `n + 1` zeros (after Bihan, *J. London Math. Soc.* 2007 [exact locator not
verified offline]). -/
theorem ncard_zeros_galeLogMaster_le {n : ℕ} (a b w : Fin (n + 1) → ℝ) (c : ℝ)
    (hstat : ∃ t₀ : ℝ, (∀ j, 0 < b j + a j * t₀) ∧
      ∑ j : Fin (n + 1), w j * a j / (b j + a j * t₀) ≠ 0) :
    let Z := {t : ℝ | (∀ j, 0 < b j + a j * t) ∧
      c + ∑ j : Fin (n + 1), w j * Real.log (b j + a j * t) = 0}
    Z.Finite ∧ Z.ncard ≤ n + 1 := by
  intro Z
  let Φ : ℝ → ℝ := fun t => c + ∑ j : Fin (n + 1), w j * Real.log (b j + a j * t)
  let dΦ : ℝ → ℝ := fun t => ∑ j : Fin (n + 1), w j * a j / (b j + a j * t)
  let Q := galeDerivPoly a b w
  have hQ_ne : Q ≠ 0 := by
    obtain ⟨t₀, ht₀_pos, ht₀_ne⟩ := hstat
    intro hQ0
    have hev : Polynomial.eval t₀ Q =
        (∏ i : Fin (n + 1), (b i + a i * t₀)) * dΦ t₀ :=
      galeDerivPoly_eval a b w t₀ ht₀_pos
    rw [hQ0, Polynomial.eval_zero] at hev
    have hprod_pos : 0 < ∏ i : Fin (n + 1), (b i + a i * t₀) :=
      Finset.prod_pos fun i _ => ht₀_pos i
    exact mul_ne_zero (ne_of_gt hprod_pos) ht₀_ne hev.symm
  refine finite_and_ncard_le_of_forall_finset_card_le fun F hFZ => ?_
  by_contra hlt
  have hcard_le : n + 2 ≤ F.card := by omega
  obtain ⟨G, hGF, hGcard⟩ := Finset.exists_subset_card_eq hcard_le
  let g := G.orderEmbOfFin hGcard
  have hgZ : ∀ k : Fin (n + 2), g k ∈ Z := fun k => hFZ (hGF (G.orderEmbOfFin_mem hGcard k))
  have hex : ∀ s : Fin (n + 1),
      ∃ ξ ∈ Set.Ioo (g s.castSucc) (g s.succ), dΦ ξ = 0 := by
    intro s
    have hlt_s : g s.castSucc < g s.succ := g.strictMono Fin.castSucc_lt_succ
    rcases hgZ s.castSucc with ⟨hu_pos, hu_zero⟩
    rcases hgZ s.succ with ⟨hv_pos, hv_zero⟩
    have hderiv : ∀ t ∈ Set.Icc (g s.castSucc) (g s.succ), HasDerivAt Φ (dΦ t) t :=
      fun t ht => hasDerivAt_galeLogMaster a b w c t (pos_chamber_mem_of_Icc hu_pos hv_pos ht)
    have hcont : ContinuousOn Φ (Set.Icc (g s.castSucc) (g s.succ)) :=
      fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    have heq : Φ (g s.castSucc) = Φ (g s.succ) := hu_zero.trans hv_zero.symm
    exact exists_hasDerivAt_eq_zero hlt_s hcont heq
      (fun t ht => hderiv t (Set.Ioo_subset_Icc_self ht))
  let ξ : Fin (n + 1) → ℝ := fun s => Classical.choose (hex s)
  have hξ_spec : ∀ s : Fin (n + 1),
      ξ s ∈ Set.Ioo (g s.castSucc) (g s.succ) ∧ dΦ (ξ s) = 0 :=
    fun s => Classical.choose_spec (hex s)
  have hξ_mono : StrictMono ξ := by
    intro s₁ s₂ hs
    have hle : s₁.succ ≤ s₂.castSucc := hs
    rcases hξ_spec s₁ with ⟨⟨_, hξ₁_hi⟩, _⟩
    rcases hξ_spec s₂ with ⟨⟨hξ₂_lo, _⟩, _⟩
    exact lt_of_lt_of_le hξ₁_hi (le_trans (g.strictMono.monotone hle) (le_of_lt hξ₂_lo))
  let R : Finset ℝ := Finset.univ.map ⟨ξ, hξ_mono.injective⟩
  have hR_roots : ∀ x ∈ R, Polynomial.eval x Q = 0 := by
    intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨s, _, rfl⟩ := hx
    simp only [Function.Embedding.coeFn_mk]
    rcases hgZ s.castSucc with ⟨hu_pos, _⟩
    rcases hgZ s.succ with ⟨hv_pos, _⟩
    rcases hξ_spec s with ⟨hξ_mem, hξ_zero⟩
    have hpos_s : ∀ j, 0 < b j + a j * ξ s :=
      pos_chamber_mem_of_Icc hu_pos hv_pos (Set.Ioo_subset_Icc_self hξ_mem)
    change Polynomial.eval (ξ s) (galeDerivPoly a b w) = 0
    rw [galeDerivPoly_eval a b w (ξ s) hpos_s]
    change (∏ i : Fin (n + 1), (b i + a i * ξ s)) * dΦ (ξ s) = 0
    rw [hξ_zero, mul_zero]
  have hR_le := (card_le_natDegree_of_eval_eq_zero Q hQ_ne R hR_roots).trans
    (galeDerivPoly_natDegree_le a b w)
  have hR_card : R.card = n + 1 := by
    simp only [R, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  omega

private noncomputable def fewnomialMonom {n q : ℕ}
    (α : Fin q → Fin n → ℝ) (j : Fin q) (x : Fin n → ℝ) : ℝ :=
  ∏ r : Fin n, (x r) ^ (α j r)

private lemma fewnomialMonom_pos {n q : ℕ} (α : Fin q → Fin n → ℝ) (j : Fin q)
    {x : Fin n → ℝ} (hx : ∀ r, 0 < x r) :
    0 < fewnomialMonom α j x :=
  Finset.prod_pos fun r _ => Real.rpow_pos_of_pos (hx r) (α j r)

private lemma fewnomialMonom_succ_eq {n m : ℕ} (α : Fin (m + 1) → Fin n → ℝ)
    (j : Fin m) {x : Fin n → ℝ} (hx : ∀ r, 0 < x r) :
    fewnomialMonom α j.succ x =
      fewnomialMonom α 0 x *
        Real.exp (∑ r : Fin n, (α j.succ r - α 0 r) * Real.log (x r)) := by
  have hexp : ∀ k : Fin (m + 1),
      fewnomialMonom α k x = Real.exp (∑ r : Fin n, α k r * Real.log (x r)) := by
    intro k
    unfold fewnomialMonom
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Real.rpow_def_of_pos (hx r), mul_comm]
  rw [hexp j.succ, hexp 0, ← Real.exp_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

private lemma fewnomial_sum_eq_mul_add_mulVec {n m : ℕ}
    (Cmat : Fin n → Fin (m + 1) → ℝ) (α : Fin (m + 1) → Fin n → ℝ)
    {x : Fin n → ℝ} (hx : ∀ r, 0 < x r) (i : Fin n) :
    let M : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i' j => Cmat i' j.succ
    let B : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun j r => α j.succ r - α 0 r
    let y : Fin m → ℝ := fun j => Real.exp (B.mulVec (fun r => Real.log (x r)) j)
    (∑ j : Fin (m + 1), Cmat i j * fewnomialMonom α j x) =
      fewnomialMonom α 0 x * (Cmat i 0 + M.mulVec y i) := by
  intro M B y
  rw [Fin.sum_univ_succ]
  have htail :
      (∑ j : Fin m, Cmat i j.succ * fewnomialMonom α j.succ x) =
        fewnomialMonom α 0 x * M.mulVec y i := by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hm := fewnomialMonom_succ_eq α j hx
    have hy : y j = Real.exp (∑ r : Fin n, (α j.succ r - α 0 r) * Real.log (x r)) := by
      simp only [y, B, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [hm, ← hy]
    simp only [M, Matrix.of_apply]
    ring
  rw [htail]
  ring

private lemma fewnomialJacMatrix_eq_at_zero {n m : ℕ}
    (Cmat : Fin n → Fin (m + 1) → ℝ) (α : Fin (m + 1) → Fin n → ℝ)
    {x : Fin n → ℝ} (hx : ∀ r, 0 < x r)
    (hzero : ∀ i, ∑ j : Fin (m + 1), Cmat i j * fewnomialMonom α j x = 0) :
    let M : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j => Cmat i j.succ
    let B : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun j r => α j.succ r - α 0 r
    let y : Fin m → ℝ := fun j => Real.exp (B.mulVec (fun r => Real.log (x r)) j)
    fewnomialJacMatrix Cmat α x =
      fewnomialMonom α 0 x •
        ((M * Matrix.diagonal y * B) * Matrix.diagonal fun r => (x r)⁻¹) := by
  intro M B y
  ext i r
  have hz := hzero i
  have hsub :
      (∑ j : Fin (m + 1), Cmat i j * α j r * (x r)⁻¹ * fewnomialMonom α j x) =
        ∑ j : Fin (m + 1),
          Cmat i j * (α j r - α 0 r) * (x r)⁻¹ * fewnomialMonom α j x := by
    have hmul0 :
        α 0 r * (x r)⁻¹ * (∑ j : Fin (m + 1), Cmat i j * fewnomialMonom α j x) = 0 := by
      rw [hz, mul_zero]
    rw [Finset.mul_sum] at hmul0
    have hdiff :
        (∑ j : Fin (m + 1), Cmat i j * α j r * (x r)⁻¹ * fewnomialMonom α j x) -
          ∑ j : Fin (m + 1), α 0 r * (x r)⁻¹ * (Cmat i j * fewnomialMonom α j x) =
        ∑ j : Fin (m + 1),
          Cmat i j * (α j r - α 0 r) * (x r)⁻¹ * fewnomialMonom α j x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    linarith
  change (∑ j : Fin (m + 1), Cmat i j * α j r * (x r)⁻¹ * fewnomialMonom α j x) = _
  rw [hsub, Fin.sum_univ_succ]
  have h0 : Cmat i 0 * (α 0 r - α 0 r) * (x r)⁻¹ * fewnomialMonom α 0 x = 0 := by ring
  rw [h0, zero_add, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal]
  have hm := fewnomialMonom_succ_eq α j hx
  have hy : y j = Real.exp (∑ s : Fin n, (α j.succ s - α 0 s) * Real.log (x s)) := by
    simp only [y, B, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [hm, ← hy]
  simp only [M, B, Matrix.of_apply]
  ring

private lemma fewnomialJacMatrix_det_ne_zero_iff {n m : ℕ}
    (Cmat : Fin n → Fin (m + 1) → ℝ) (α : Fin (m + 1) → Fin n → ℝ)
    {x : Fin n → ℝ} (hx : ∀ r, 0 < x r)
    (hzero : ∀ i, ∑ j : Fin (m + 1), Cmat i j * fewnomialMonom α j x = 0) :
    let M : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j => Cmat i j.succ
    let B : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun j r => α j.succ r - α 0 r
    let y : Fin m → ℝ := fun j => Real.exp (B.mulVec (fun r => Real.log (x r)) j)
    (fewnomialJacMatrix Cmat α x).det ≠ 0 ↔ (M * Matrix.diagonal y * B).det ≠ 0 := by
  intro M B y
  rw [fewnomialJacMatrix_eq_at_zero Cmat α hx hzero, Matrix.det_smul, Matrix.det_mul,
    Matrix.det_diagonal, Fintype.card_fin]
  have hm_pos : 0 < fewnomialMonom α 0 x := fewnomialMonom_pos α 0 hx
  have hpow_ne : fewnomialMonom α 0 x ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hm_pos)
  have hinv_ne : (∏ r : Fin n, (x r)⁻¹) ≠ 0 :=
    ne_of_gt (Finset.prod_pos fun r _ => inv_pos.mpr (hx r))
  constructor
  · intro hdet h0
    rw [h0, zero_mul, mul_zero] at hdet
    exact hdet rfl
  · intro hdet
    exact mul_ne_zero hpow_ne (mul_ne_zero hdet hinv_ne)

/-- `n` real-exponent fewnomials in `n` positive variables supported on `n + 1` real exponent
vectors have at most `1` Jacobian-nondegenerate common zero in `ℝ_{>0}^n`. -/
theorem ncard_nondegPosZeros_fewnomialSimplex_le {n : ℕ} (hn : 1 ≤ n)
    (Cmat : Fin n → Fin (n + 1) → ℝ) (α : Fin (n + 1) → Fin n → ℝ) :
    let Z := {x : Fin n → ℝ | (∀ r, 0 < x r) ∧
      (∀ i, ∑ j : Fin (n + 1), Cmat i j * ∏ r : Fin n, (x r) ^ (α j r) = 0) ∧
      (fewnomialJacMatrix Cmat α x).det ≠ 0}
    Z.Finite ∧ Z.ncard ≤ 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  let m := k + 1
  change
    let Z := {x : Fin m → ℝ | (∀ r, 0 < x r) ∧
      (∀ i, ∑ j : Fin (m + 1), Cmat i j * fewnomialMonom α j x = 0) ∧
      (fewnomialJacMatrix Cmat α x).det ≠ 0}
    Z.Finite ∧ Z.ncard ≤ 1
  intro Z
  have hsub : Z.Subsingleton := by
    intro x₁ hx₁ x₂ hx₂
    rcases hx₁ with ⟨hx₁_pos, hx₁_zero, hx₁_det⟩
    rcases hx₂ with ⟨hx₂_pos, hx₂_zero, _⟩
    let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => Cmat i j.succ
    let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j r => α j.succ r - α 0 r
    let u₁ : Fin m → ℝ := fun r => Real.log (x₁ r)
    let u₂ : Fin m → ℝ := fun r => Real.log (x₂ r)
    let y₁ : Fin m → ℝ := fun j => Real.exp (B.mulVec u₁ j)
    let y₂ : Fin m → ℝ := fun j => Real.exp (B.mulVec u₂ j)
    have hJ₁ : (M * Matrix.diagonal y₁ * B).det ≠ 0 :=
      (fewnomialJacMatrix_det_ne_zero_iff Cmat α hx₁_pos hx₁_zero).mp hx₁_det
    rw [Matrix.det_mul, Matrix.det_mul] at hJ₁
    have hM_det : M.det ≠ 0 := fun h0 => hJ₁ (by rw [h0, zero_mul, zero_mul])
    have hB_det : B.det ≠ 0 := fun h0 => hJ₁ (by rw [h0, mul_zero])
    have hMy : M.mulVec (y₁ - y₂) = 0 := by
      ext i
      rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply]
      have heq₁ := fewnomial_sum_eq_mul_add_mulVec Cmat α hx₁_pos i
      have heq₂ := fewnomial_sum_eq_mul_add_mulVec Cmat α hx₂_pos i
      rw [hx₁_zero i] at heq₁
      rw [hx₂_zero i] at heq₂
      have hc₁ : Cmat i 0 + M.mulVec y₁ i = 0 :=
        (mul_eq_zero.mp heq₁.symm).resolve_left (ne_of_gt (fewnomialMonom_pos α 0 hx₁_pos))
      have hc₂ : Cmat i 0 + M.mulVec y₂ i = 0 :=
        (mul_eq_zero.mp heq₂.symm).resolve_left (ne_of_gt (fewnomialMonom_pos α 0 hx₂_pos))
      linarith
    have hy_eq : y₁ = y₂ := sub_eq_zero.mp ((Matrix.mulVec_injective_iff_isUnit (A := M)).mpr
        ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM_det))
        (by rw [hMy, Matrix.mulVec_zero]))
    have hBu : B.mulVec (u₁ - u₂) = 0 := by
      ext j
      rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply]
      have hyj : Real.exp (B.mulVec u₁ j) = Real.exp (B.mulVec u₂ j) := congr_fun hy_eq j
      linarith [Real.exp_injective hyj]
    have hu_eq : u₁ = u₂ := sub_eq_zero.mp ((Matrix.mulVec_injective_iff_isUnit (A := B)).mpr
        ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hB_det))
        (by rw [hBu, Matrix.mulVec_zero]))
    ext r
    have hur : Real.log (x₁ r) = Real.log (x₂ r) := congr_fun hu_eq r
    rw [← Real.exp_log (hx₁_pos r), ← Real.exp_log (hx₂_pos r), hur]
  refine ⟨hsub.finite, ?_⟩
  rcases hsub.eq_empty_or_singleton with hZ | ⟨x₀, hZ⟩
  · rw [hZ]
    simp only [Set.ncard_empty, Nat.zero_le]
  · rw [hZ]
    simp only [Set.ncard_singleton, le_refl]

/-- **Zero-Sard Bihan `n + 1` real-exponent fewnomial circuit theorem in `ℝ_{>0}^n`:** `n` real
fewnomials in `n` positive variables supported on `n + 2` real exponent vectors have at most
`n + 1` Jacobian-nondegenerate common zeros in `ℝ_{>0}^n`, completely independent of the exponents
(after Khovanskii 1980 and Bihan, *J. London Math. Soc.* 2007 [exact locators not verified
offline]). -/
theorem ncard_nondegPosZeros_fewnomialCircuit_le {n : ℕ} (hn : 1 ≤ n)
    (Cmat : Fin n → Fin (n + 2) → ℝ) (α : Fin (n + 2) → Fin n → ℝ) :
    let Z := {x : Fin n → ℝ | (∀ r, 0 < x r) ∧
      (∀ i, ∑ j : Fin (n + 2), Cmat i j * ∏ r : Fin n, (x r) ^ (α j r) = 0) ∧
      (fewnomialJacMatrix Cmat α x).det ≠ 0}
    Z.Finite ∧ Z.ncard ≤ n + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  let m := k + 1
  change
    let Z := {x : Fin m → ℝ | (∀ r, 0 < x r) ∧
      (∀ i, ∑ j : Fin ((m + 1) + 1), Cmat i j * fewnomialMonom α j x = 0) ∧
      (fewnomialJacMatrix Cmat α x).det ≠ 0}
    Z.Finite ∧ Z.ncard ≤ m + 1
  intro Z
  by_cases hZ : Z.Nonempty
  · obtain ⟨x₀, hx₀_pos, hx₀_zero, hx₀_det⟩ := hZ
    let M : Matrix (Fin m) (Fin (m + 1)) ℝ := Matrix.of fun i j => Cmat i j.succ
    let B : Matrix (Fin (m + 1)) (Fin m) ℝ := Matrix.of fun j r => α j.succ r - α 0 r
    let u₀ : Fin m → ℝ := fun r => Real.log (x₀ r)
    let b : Fin (m + 1) → ℝ := fun j => Real.exp (B.mulVec u₀ j)
    have hb_pos : ∀ j, 0 < b j := fun j => Real.exp_pos _
    let D₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.diagonal b
    let J₀ : Matrix (Fin m) (Fin m) ℝ := M * D₀ * B
    have hJ₀_det : J₀.det ≠ 0 :=
      (fewnomialJacMatrix_det_ne_zero_iff Cmat α hx₀_pos hx₀_zero).mp hx₀_det
    have hB_inj : Function.Injective B.mulVecLin := by
      intro v₁ v₂ hv
      have hsub : B.mulVec (v₁ - v₂) = 0 := by
        rw [Matrix.mulVec_sub, sub_eq_zero]
        exact hv
      have hJsub : J₀.mulVec (v₁ - v₂) = 0 := by
        change ((M * D₀) * B).mulVec (v₁ - v₂) = 0
        rw [← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_zero]
      exact sub_eq_zero.mp ((Matrix.mulVec_injective_iff_isUnit (A := J₀)).mpr
        ((Matrix.isUnit_iff_isUnit_det J₀).mpr (isUnit_iff_ne_zero.mpr hJ₀_det))
        (by rw [hJsub, Matrix.mulVec_zero]))
    have hM_surj : Function.Surjective M.mulVecLin := by
      intro z
      have hu : IsUnit J₀.det := isUnit_iff_ne_zero.mpr hJ₀_det
      refine ⟨(D₀ * B).mulVec (J₀⁻¹.mulVec z), ?_⟩
      change M.mulVec ((D₀ * B).mulVec (J₀⁻¹.mulVec z)) = z
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv J₀ hu, Matrix.one_mulVec]
    have hkerM_dim : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
      rw [LinearMap.range_eq_top.mpr hM_surj, finrank_top, Module.finrank_fin_fun,
        Module.finrank_fin_fun] at hrn
      omega
    obtain ⟨⟨a, ha_ker⟩, ha_ne', ha_span'⟩ := finrank_eq_one_iff'.mp hkerM_dim
    have ha_ne : a ≠ 0 := fun h0 => ha_ne' (Subtype.ext h0)
    have ha_span : ∀ z ∈ LinearMap.ker M.mulVecLin, ∃ t : ℝ, z = t • a := fun z hz =>
      let ⟨t, ht⟩ := ha_span' ⟨z, hz⟩; ⟨t, (congr_arg Subtype.val ht).symm⟩
    have hkerBt_ne : LinearMap.ker B.transpose.mulVecLin ≠ ⊥ := by
      intro hbot
      have hrn := LinearMap.finrank_range_add_finrank_ker B.transpose.mulVecLin
      have hle : Module.finrank ℝ (LinearMap.range B.transpose.mulVecLin) ≤ m := by
        simpa [Module.finrank_fin_fun] using
          Submodule.finrank_le (LinearMap.range B.transpose.mulVecLin)
      rw [hbot, finrank_bot, Module.finrank_fin_fun] at hrn
      omega
    obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerBt_ne
    let φ : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun z => ∑ j : Fin (m + 1), w j * z j
        map_add' := fun z₁ z₂ => by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c z => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring }
    have hφ_surj : Function.Surjective φ := by
      have hex_j : ∃ j : Fin (m + 1), w j ≠ 0 := by
        by_contra hall
        exact hw_ne (funext fun j => Classical.not_not.mp fun hj => hall ⟨j, hj⟩)
      obtain ⟨j₀, hj₀⟩ := hex_j
      intro c
      refine ⟨fun j => if j = j₀ then c / w j₀ else 0, ?_⟩
      change ∑ j : Fin (m + 1), w j * (if j = j₀ then c / w j₀ else 0) = c
      rw [Finset.sum_eq_single j₀]
      · simp only [↓reduceIte]
        exact mul_div_cancel₀ c hj₀
      · intro j _ hne
        simp only [hne, ↓reduceIte, mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ j₀))
    have hrangeB_le : LinearMap.range B.mulVecLin ≤ LinearMap.ker φ := by
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker]
      change ∑ j : Fin (m + 1), w j * B.mulVec v j = 0
      have hBt : B.transpose.mulVec w = 0 := LinearMap.mem_ker.mp hw_ker
      calc
        (∑ j : Fin (m + 1), w j * B.mulVec v j) =
            ∑ j : Fin (m + 1), ∑ r : Fin m, w j * (B j r * v r) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        _ = ∑ r : Fin m, (∑ j : Fin (m + 1), B.transpose r j * w j) * v r := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.transpose_apply]
          ring
        _ = ∑ r : Fin m, B.transpose.mulVec w r * v r := rfl
        _ = 0 := by simp only [hBt, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    have hrangeB_eq : LinearMap.range B.mulVecLin = LinearMap.ker φ := by
      have hdim_rangeB : Module.finrank ℝ (LinearMap.range B.mulVecLin) = m := by
        have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
        rw [LinearMap.ker_eq_bot.mpr hB_inj, finrank_bot, add_zero,
          Module.finrank_fin_fun] at hrn
        exact hrn
      have hdim_kerφ : Module.finrank ℝ (LinearMap.ker φ) = m := by
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self,
          Module.finrank_fin_fun] at hrn
        omega
      exact Submodule.eq_of_le_of_finrank_eq hrangeB_le (hdim_rangeB.trans hdim_kerφ.symm)
    have hstat : ∃ t₀ : ℝ, (∀ j, 0 < b j + a j * t₀) ∧
        ∑ j : Fin (m + 1), w j * a j / (b j + a j * t₀) ≠ 0 := by
      refine ⟨0, fun j => by simpa only [mul_zero, add_zero] using hb_pos j, ?_⟩
      intro hsum0
      let z : Fin (m + 1) → ℝ := fun j => a j / b j
      have hz_ker : z ∈ LinearMap.ker φ := by
        rw [LinearMap.mem_ker]
        change ∑ j : Fin (m + 1), w j * (a j / b j) = 0
        convert hsum0 using 2 with j
        ring
      rw [← hrangeB_eq, LinearMap.mem_range] at hz_ker
      obtain ⟨v, hv⟩ := hz_ker
      have hv_ne : v ≠ 0 := by
        intro hv0
        have hz0 : z = 0 := by
          rw [← hv, hv0, map_zero]
        apply ha_ne
        ext j
        have hzj : a j / b j = 0 := congr_fun hz0 j
        exact (div_eq_zero_iff.mp hzj).resolve_right (ne_of_gt (hb_pos j))
      have hDBv : (D₀ * B).mulVec v = a := by
        ext j
        rw [← Matrix.mulVec_mulVec]
        have hBv : B.mulVec v = z := hv
        rw [hBv]
        simp only [D₀, Matrix.mulVec_diagonal, z]
        exact mul_div_cancel₀ (a j) (ne_of_gt (hb_pos j))
      have hJ₀v : J₀.mulVec v = 0 := by
        change ((M * D₀) * B).mulVec v = 0
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hDBv]
        exact LinearMap.mem_ker.mp ha_ker
      exact hv_ne ((Matrix.mulVec_injective_iff_isUnit (A := J₀)).mpr
        ((Matrix.isUnit_iff_isUnit_det J₀).mpr (isUnit_iff_ne_zero.mpr hJ₀_det))
        (by rw [hJ₀v, Matrix.mulVec_zero]))
    let ZΦ : Set ℝ := {t : ℝ | (∀ j, 0 < b j + a j * t) ∧
      (0 : ℝ) + ∑ j : Fin (m + 1), w j * Real.log (b j + a j * t) = 0}
    rcases ncard_zeros_galeLogMaster_le a b w 0 hstat with ⟨hZΦ_fin, hZΦ_le⟩
    have hex_t : ∀ x : Z, ∃ t : ℝ,
        ∀ j : Fin (m + 1),
          Real.exp (B.mulVec (fun r => Real.log (x.val r)) j) = b j + a j * t := by
      intro x
      rcases x.property with ⟨hx_pos, hx_zero, _⟩
      let yx : Fin (m + 1) → ℝ := fun j => Real.exp (B.mulVec (fun r => Real.log (x.val r)) j)
      have hker_yx : yx - b ∈ LinearMap.ker M.mulVecLin := by
        rw [LinearMap.mem_ker]
        ext i
        change M.mulVec (yx - b) i = 0
        rw [Matrix.mulVec_sub, Pi.sub_apply]
        have heq₁ := fewnomial_sum_eq_mul_add_mulVec Cmat α hx_pos i
        have heq₀ := fewnomial_sum_eq_mul_add_mulVec Cmat α hx₀_pos i
        rw [hx_zero i] at heq₁
        rw [hx₀_zero i] at heq₀
        have hc₁ : Cmat i 0 + M.mulVec yx i = 0 :=
          (mul_eq_zero.mp heq₁.symm).resolve_left (ne_of_gt (fewnomialMonom_pos α 0 hx_pos))
        have hc₀ : Cmat i 0 + M.mulVec b i = 0 :=
          (mul_eq_zero.mp heq₀.symm).resolve_left (ne_of_gt (fewnomialMonom_pos α 0 hx₀_pos))
        linarith
      obtain ⟨t, ht⟩ := ha_span (yx - b) hker_yx
      refine ⟨t, fun j => ?_⟩
      have htj : yx j - b j = t * a j := congr_fun ht j
      linarith
    let τ : Z → ZΦ := fun x =>
      ⟨Classical.choose (hex_t x), by
        have ht := Classical.choose_spec (hex_t x)
        refine ⟨fun j => ?_, ?_⟩
        · rw [← ht j]
          exact Real.exp_pos _
        · rw [zero_add]
          have hlog :
              (∑ j : Fin (m + 1), w j * Real.log (b j + a j * Classical.choose (hex_t x))) =
                φ (B.mulVec fun r => Real.log (x.val r)) := by
            change _ = ∑ j : Fin (m + 1), w j * B.mulVec (fun r => Real.log (x.val r)) j
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← ht j, Real.log_exp]
          rw [hlog]
          have hmem : B.mulVec (fun r => Real.log (x.val r)) ∈ LinearMap.ker φ := by
            rw [← hrangeB_eq]
            exact ⟨fun r => Real.log (x.val r), rfl⟩
          exact LinearMap.mem_ker.mp hmem⟩
    have hτ_inj : Function.Injective τ := by
      intro x₁ x₂ hτ
      have ht₁ := Classical.choose_spec (hex_t x₁)
      have ht₂ := Classical.choose_spec (hex_t x₂)
      have hval : (τ x₁).val = (τ x₂).val := congr_arg Subtype.val hτ
      have hBu :
          B.mulVecLin (fun r => Real.log (x₁.val r)) =
            B.mulVecLin (fun r => Real.log (x₂.val r)) := by
        ext j
        apply Real.exp_injective
        change Real.exp (B.mulVec (fun r => Real.log (x₁.val r)) j) =
          Real.exp (B.mulVec (fun r => Real.log (x₂.val r)) j)
        rw [ht₁ j, ht₂ j]
        change b j + a j * (τ x₁).val = b j + a j * (τ x₂).val
        rw [hval]
      have hu_eq := hB_inj hBu
      rcases x₁.property with ⟨hx₁_pos, _, _⟩
      rcases x₂.property with ⟨hx₂_pos, _, _⟩
      apply Subtype.ext
      ext r
      have hur : Real.log (x₁.val r) = Real.log (x₂.val r) := congr_fun hu_eq r
      rw [← Real.exp_log (hx₁_pos r), ← Real.exp_log (hx₂_pos r), hur]
    have : Finite ZΦ := hZΦ_fin
    have : Finite Z := Finite.of_injective τ hτ_inj
    have hZ_fin : Z.Finite := Set.toFinite Z
    refine ⟨hZ_fin, ?_⟩
    rw [Set.ncard_def Z]
    rw [Set.ncard_def ZΦ] at hZΦ_le
    exact (Nat.card_le_card_of_injective τ hτ_inj).trans hZΦ_le
  · rw [Set.not_nonempty_iff_eq_empty] at hZ
    rw [hZ]
    exact ⟨Set.finite_empty, by simp only [Set.ncard_empty, Nat.zero_le]⟩

private lemma eval_monomial_eq_rpow_prod {n : ℕ} (d : Fin n →₀ ℕ) (c : ℝ) (x : Fin n → ℝ) :
    eval x (monomial d c) = c * ∏ r : Fin n, (x r) ^ (d r : ℝ) := by
  rw [eval_monomial, Finsupp.prod]
  congr 1
  have hsub :
      (∏ r ∈ d.support, x r ^ d r) = ∏ r : Fin n, x r ^ d r := by
    refine Finset.prod_subset (Finset.subset_univ d.support) fun r _ hr => ?_
    rw [Finsupp.mem_support_iff, not_not] at hr
    rw [hr, pow_zero]
  rw [hsub]
  refine Finset.prod_congr rfl fun r _ => ?_
  exact (Real.rpow_natCast (x r) (d r)).symm

private lemma eval_pderiv_monomial_eq_rpow {n : ℕ} (d : Fin n →₀ ℕ) (c : ℝ) (r : Fin n)
    {x : Fin n → ℝ} (hx : ∀ s, 0 < x s) :
    eval x (pderiv r (monomial d c)) =
      c * (d r : ℝ) * (x r)⁻¹ * ∏ s : Fin n, (x s) ^ (d s : ℝ) := by
  have hmul :
      x r * eval x (pderiv r (monomial d c)) =
        (d r : ℝ) * eval x (monomial d c) := by
    calc
      x r * eval x (pderiv r (monomial d c))
          = eval x (X r * pderiv r (monomial d c)) := by
            rw [map_mul, eval_X]
      _ = eval x (d r • monomial d c) := by
            rw [X_mul_pderiv_monomial]
      _ = (d r : ℝ) * eval x (monomial d c) := by
            rw [map_nsmul, nsmul_eq_mul]
  rw [eval_monomial_eq_rpow_prod d c x] at hmul
  have hne : x r ≠ 0 := ne_of_gt (hx r)
  calc
    eval x (pderiv r (monomial d c))
        = (x r)⁻¹ * (x r * eval x (pderiv r (monomial d c))) := by
          field_simp [hne]
    _ = (x r)⁻¹ * ((d r : ℝ) * (c * ∏ s : Fin n, (x s) ^ (d s : ℝ))) := by
          rw [hmul]
    _ = c * (d r : ℝ) * (x r)⁻¹ * ∏ s : Fin n, (x s) ^ (d s : ℝ) := by
          ring

/-- **Degree-independent `n + 1` positive zero bound for `MvPolynomial` circuits:** holds for
arbitrary polynomial degrees whenever the joint monomial support across `P 0, …, P (n - 1)` is
contained in a finset `S` of cardinality at most `n + 2`. -/
theorem ncard_nondegPosZeros_mvPolyCircuit_le {n : ℕ} (hn : 1 ≤ n)
    (P : Fin n → MvPolynomial (Fin n) ℝ)
    (S : Finset (Fin n →₀ ℕ)) (hsupp : ∀ i, (P i).support ⊆ S) (hcard : S.card ≤ n + 2) :
    let Z := {x : Fin n → ℝ | (∀ r, 0 < x r) ∧ (∀ i, eval x (P i) = 0) ∧
      ((jacobianMatrix P).map (eval x)).det ≠ 0}
    Z.Finite ∧ Z.ncard ≤ n + 1 := by
  classical
  let e : S ≃ Fin S.card := S.equivFin
  let dOf : Fin (n + 2) → (Fin n →₀ ℕ) := fun j =>
    if hj : j.val < S.card then (e.symm ⟨j.val, hj⟩).val else 0
  let Cmat : Fin n → Fin (n + 2) → ℝ := fun i j =>
    if hj : j.val < S.card then (P i).coeff (e.symm ⟨j.val, hj⟩).val else 0
  let α : Fin (n + 2) → Fin n → ℝ := fun j r => (dOf j r : ℝ)
  have hPi_sum : ∀ i : Fin n, P i = ∑ d ∈ S, monomial d ((P i).coeff d) := by
    intro i
    conv_lhs => rw [as_sum (P i)]
    refine Finset.sum_subset (hsupp i) fun d _ hd => ?_
    rw [notMem_support_iff] at hd
    rw [hd, monomial_zero]
  have hsum_eq : ∀ (f : (Fin n →₀ ℕ) → ℝ) (i : Fin n),
      (∑ d ∈ S, (P i).coeff d * f d) =
        ∑ j : Fin (n + 2), Cmat i j * f (dOf j) := by
    intro f i
    let emb : Fin S.card ↪ Fin (n + 2) := Fin.castLEEmb hcard
    have hsplit :
        (∑ j : Fin (n + 2), Cmat i j * f (dOf j)) =
          ∑ j ∈ Finset.univ.map emb, Cmat i j * f (dOf j) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
      have hnot : ¬ j.val < S.card := by
        intro hlt
        apply hj
        rw [Finset.mem_map]
        exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp only [Cmat, hnot, ↓reduceDIte, zero_mul]
    rw [hsplit, Finset.sum_map]
    have hcoe :
        (∑ d ∈ S, (P i).coeff d * f d) = ∑ s : S, (P i).coeff s.val * f s.val :=
      (Finset.sum_coe_sort S fun d => (P i).coeff d * f d).symm
    rw [hcoe, ← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (emb k).val < S.card := k.isLt
    have hemb : (⟨(emb k).val, hk⟩ : Fin S.card) = k := Fin.ext rfl
    simp only [Cmat, dOf, hk, ↓reduceDIte, hemb]
  have heval_eq : ∀ (x : Fin n → ℝ) (i : Fin n),
      eval x (P i) = ∑ j : Fin (n + 2), Cmat i j * ∏ r : Fin n, (x r) ^ (α j r) := by
    intro x i
    rw [hPi_sum i, map_sum]
    have h1 :
        (∑ d ∈ S, eval x (monomial d ((P i).coeff d))) =
          ∑ d ∈ S, (P i).coeff d * ∏ r : Fin n, (x r) ^ (d r : ℝ) := by
      refine Finset.sum_congr rfl fun d _ => eval_monomial_eq_rpow_prod d ((P i).coeff d) x
    rw [h1]
    exact hsum_eq (fun d => ∏ r : Fin n, (x r) ^ (d r : ℝ)) i
  have hjac_eq : ∀ {x : Fin n → ℝ}, (∀ r, 0 < x r) →
      (jacobianMatrix P).map (eval x) = fewnomialJacMatrix Cmat α x := by
    intro x hx
    ext i r
    simp only [Matrix.map_apply, jacobianMatrix, fewnomialJacMatrix, Matrix.of_apply]
    rw [hPi_sum i, map_sum, map_sum]
    have h1 :
        (∑ d ∈ S, eval x (pderiv r (monomial d ((P i).coeff d)))) =
          ∑ d ∈ S, (P i).coeff d *
            ((d r : ℝ) * (x r)⁻¹ * ∏ s : Fin n, (x s) ^ (d s : ℝ)) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [eval_pderiv_monomial_eq_rpow d ((P i).coeff d) r hx]
      ring
    rw [h1, hsum_eq (fun d => (d r : ℝ) * (x r)⁻¹ * ∏ s : Fin n, (x s) ^ (d s : ℝ)) i]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [α]
    ring
  have hZ_eq :
      {x : Fin n → ℝ | (∀ r, 0 < x r) ∧ (∀ i, eval x (P i) = 0) ∧
        ((jacobianMatrix P).map (eval x)).det ≠ 0} =
      {x : Fin n → ℝ | (∀ r, 0 < x r) ∧
        (∀ i, ∑ j : Fin (n + 2), Cmat i j * ∏ r : Fin n, (x r) ^ (α j r) = 0) ∧
        (fewnomialJacMatrix Cmat α x).det ≠ 0} := by
    ext x
    constructor
    · rintro ⟨hx_pos, hx_zero, hx_det⟩
      refine ⟨hx_pos, fun i => ?_, ?_⟩
      · rw [← heval_eq x i]
        exact hx_zero i
      · rw [← hjac_eq hx_pos]
        exact hx_det
    · rintro ⟨hx_pos, hx_zero, hx_det⟩
      refine ⟨hx_pos, fun i => ?_, ?_⟩
      · rw [heval_eq x i]
        exact hx_zero i
      · rw [hjac_eq hx_pos]
        exact hx_det
  change
    let Z := {x : Fin n → ℝ | (∀ r, 0 < x r) ∧ (∀ i, eval x (P i) = 0) ∧
      ((jacobianMatrix P).map (eval x)).det ≠ 0}
    Z.Finite ∧ Z.ncard ≤ n + 1
  intro Z
  rw [show Z = _ from hZ_eq]
  exact ncard_nondegPosZeros_fewnomialCircuit_le hn Cmat α

private structure ScaleCascade (k : ℕ) where
  w : Fin (k + 1) → ℤ
  b : Fin (k + 1) → ℝ
  c : ℝ
  t : Fin (k + 2) → ℝ
  hw0 : w 0 = 1
  hw1 : ∀ hk : 1 ≤ k, w ⟨1, Nat.lt_succ_of_le hk⟩ = -2
  hb0 : b 0 = 1
  hb_mono : StrictMono b
  ht0 : 0 ≤ t 0
  ht_mono : StrictMono t
  hsign : ∀ ν : Fin (k + 1),
    (c + ∑ j : Fin (k + 1), (w j : ℝ) * Real.log (b j + t ν.castSucc)) *
      (c + ∑ j : Fin (k + 1), (w j : ℝ) * Real.log (b j + t ν.succ)) < 0

private lemma mul_pos_of_abs_sub_lt_abs {x y : ℝ} (h : |x - y| < |y|) : 0 < x * y := by
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy] at h
    have hy_pos : 0 < y := lt_of_le_of_lt (abs_nonneg _) h
    have hx_pos : 0 < x := by linarith [(abs_lt.mp h).1]
    exact mul_pos hx_pos hy_pos
  · rw [abs_of_neg hy] at h
    have hx_neg : x < 0 := by linarith [(abs_lt.mp h).2]
    exact mul_pos_of_neg_of_neg hx_neg hy

private lemma mul_neg_of_same_sign {x₁ y₁ x₂ y₂ : ℝ}
    (h₁ : 0 < x₁ * y₁) (h₂ : 0 < x₂ * y₂) (hy : y₁ * y₂ < 0) :
    x₁ * x₂ < 0 := by
  have hprod : 0 < (x₁ * x₂) * (y₁ * y₂) := by
    calc
      0 < (x₁ * y₁) * (x₂ * y₂) := mul_pos h₁ h₂
      _ = (x₁ * x₂) * (y₁ * y₂) := by ring
  by_contra hge
  have hle : (x₁ * x₂) * (y₁ * y₂) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt hge) (le_of_lt hy)
  linarith

private noncomputable def scaleCascadeZero : ScaleCascade 0 where
  w := fun _ => 1
  b := fun _ => 1
  c := -Real.log 2
  t := fun i => if i.val = 0 then 0 else 2
  hw0 := rfl
  hw1 := fun hk => absurd hk (by omega)
  hb0 := rfl
  hb_mono := fun i j hij => absurd hij (by omega)
  ht0 := by norm_num
  ht_mono := by
    intro i j hij
    have hi : i.val = 0 := by omega
    have hj : j.val ≠ 0 := by omega
    simp only [hi, hj, ↓reduceIte]
    norm_num
  hsign := by
    intro ν
    have hν : ν = 0 := Fin.ext (by omega)
    subst hν
    have hsum1 :
        (∑ j : Fin (0 + 1), ((1 : ℤ) : ℝ) *
          Real.log ((1 : ℝ) + if (0 : Fin (0 + 1)).castSucc.val = 0 then 0 else 2)) = 0 := by
      rw [Fin.sum_univ_one]
      simp only [Int.cast_one, one_mul, Fin.val_castSucc, Fin.val_zero, ↓reduceIte,
        add_zero, Real.log_one]
    have hsum2 :
        (∑ j : Fin (0 + 1), ((1 : ℤ) : ℝ) *
          Real.log ((1 : ℝ) + if (0 : Fin (0 + 1)).succ.val = 0 then 0 else 2)) =
          Real.log (1 + 2) := by
      rw [Fin.sum_univ_one]
      simp only [Int.cast_one, one_mul, Fin.val_succ, Fin.val_zero, zero_add, one_ne_zero,
        ↓reduceIte]
    rw [hsum1, hsum2, add_zero]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog23 : Real.log 2 < Real.log (1 + 2) := Real.log_lt_log (by norm_num) (by norm_num)
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

private noncomputable def scaleCascadeSucc (k : ℕ) (sc : ScaleCascade k) :
    ScaleCascade (k + 1) := by
  let Φ : ℝ → ℝ := fun s => sc.c + ∑ j : Fin (k + 1), (sc.w j : ℝ) * Real.log (sc.b j + s)
  have hΦ_ne : ∀ m : Fin (k + 2), Φ (sc.t m) ≠ 0 := by
    intro m
    rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨ν, rfl⟩
    · intro h0
      have hs := sc.hsign 0
      change Φ (sc.t (0 : Fin (k + 1)).castSucc) * Φ (sc.t (0 : Fin (k + 1)).succ) < 0 at hs
      have hcast : (0 : Fin (k + 1)).castSucc = 0 := rfl
      rw [hcast, h0, zero_mul] at hs
      exact lt_irrefl 0 hs
    · intro h0
      have hs := sc.hsign ν
      change Φ (sc.t ν.castSucc) * Φ (sc.t ν.succ) < 0 at hs
      rw [h0, mul_zero] at hs
      exact lt_irrefl 0 hs
  let tLast : ℝ := sc.t (Fin.last (k + 1))
  let bLast : ℝ := sc.b (Fin.last k)
  let W : ℤ := ∑ j : Fin (k + 1), sc.w j
  let wNew : ℤ := if 0 < Φ tLast then -(|W| + 1) else |W| + 1
  have hwNew_abs_pos : 0 < |(wNew : ℝ)| := by
    have hwNew_ne : wNew ≠ 0 := by
      dsimp only [wNew]
      split_ifs <;> · have := abs_nonneg W; omega
    exact abs_pos.mpr (Int.cast_ne_zero.mpr hwNew_ne)
  let η : ℝ := Finset.univ.inf' Finset.univ_nonempty fun m : Fin (k + 2) => |Φ (sc.t m)|
  have hη_pos : 0 < η :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun m _ => abs_pos.mpr (hΦ_ne m)
  have ht_nonneg : ∀ m : Fin (k + 2), 0 ≤ sc.t m := fun m =>
    le_trans sc.ht0 (sc.ht_mono.monotone (Fin.zero_le m))
  have ht_le_last : ∀ m : Fin (k + 2), sc.t m ≤ tLast := fun m =>
    sc.ht_mono.monotone (Fin.le_last m)
  have hb_ge_one : ∀ j : Fin (k + 1), 1 ≤ sc.b j := fun j => by
    rw [← sc.hb0]
    exact sc.hb_mono.monotone (Fin.zero_le j)
  let bNew : ℝ := max (bLast + 1) (2 * |(wNew : ℝ)| * (tLast + 1) / η + 1)
  have hbLast_ge_one : 1 ≤ bLast := hb_ge_one (Fin.last k)
  have hbNew_gt_last : bLast < bNew := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hbNew_pos : 0 < bNew := by linarith
  let w' : Fin (k + 2) → ℤ := fun j =>
    if hj : j.val < k + 1 then sc.w ⟨j.val, hj⟩ else wNew
  let b' : Fin (k + 2) → ℝ := fun j =>
    if hj : j.val < k + 1 then sc.b ⟨j.val, hj⟩ else bNew
  let c' : ℝ := sc.c - (wNew : ℝ) * Real.log bNew
  let Φ' : ℝ → ℝ := fun s => c' + ∑ j : Fin (k + 2), (w' j : ℝ) * Real.log (b' j + s)
  have hΦ'_eq : ∀ s : ℝ, 0 ≤ s →
      Φ' s = Φ s + (wNew : ℝ) * Real.log (1 + s / bNew) := by
    intro s hs
    dsimp only [Φ', Φ, c']
    rw [Fin.sum_univ_castSucc]
    have hsum_init :
        (∑ j : Fin (k + 1), (w' j.castSucc : ℝ) * Real.log (b' j.castSucc + s)) =
          ∑ j : Fin (k + 1), (sc.w j : ℝ) * Real.log (sc.b j + s) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [w', b', Fin.val_castSucc, j.isLt, ↓reduceDIte, Fin.eta]
    have hlast_not : ¬ (Fin.last (k + 1)).val < k + 1 := by
      simp only [Fin.val_last, lt_self_iff_false, not_false_eq_true]
    have hlast_term :
        (w' (Fin.last (k + 1)) : ℝ) * Real.log (b' (Fin.last (k + 1)) + s) =
          (wNew : ℝ) * Real.log (bNew + s) := by
      simp only [w', b', hlast_not, ↓reduceDIte]
    rw [hsum_init, hlast_term]
    have hdiv : (bNew + s) / bNew = 1 + s / bNew := by
      rw [add_div, div_self (ne_of_gt hbNew_pos)]
    have hlog_sub :
        (wNew : ℝ) * Real.log (bNew + s) - (wNew : ℝ) * Real.log bNew =
          (wNew : ℝ) * Real.log (1 + s / bNew) := by
      rw [← mul_sub, ← hdiv, Real.log_div (by linarith) (ne_of_gt hbNew_pos)]
    linarith
  have hsame_sign : ∀ m : Fin (k + 2), 0 < Φ' (sc.t m) * Φ (sc.t m) := by
    intro m
    apply mul_pos_of_abs_sub_lt_abs
    rw [hΦ'_eq (sc.t m) (ht_nonneg m)]
    have hdiff : Φ (sc.t m) + (wNew : ℝ) * Real.log (1 + sc.t m / bNew) - Φ (sc.t m) =
        (wNew : ℝ) * Real.log (1 + sc.t m / bNew) := by ring
    rw [hdiff, abs_mul]
    have hquot_nonneg : 0 ≤ sc.t m / bNew := div_nonneg (ht_nonneg m) (le_of_lt hbNew_pos)
    have hlog_nonneg : 0 ≤ Real.log (1 + sc.t m / bNew) :=
      Real.log_nonneg (by linarith)
    have hlog_le : Real.log (1 + sc.t m / bNew) ≤ (tLast + 1) / bNew := by
      have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + sc.t m / bNew)
      have h2 : sc.t m / bNew ≤ (tLast + 1) / bNew := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hbNew_pos)
        linarith [ht_le_last m]
      linarith
    rw [abs_of_nonneg hlog_nonneg]
    have hbNew_bound : 2 * |(wNew : ℝ)| * (tLast + 1) / η < bNew :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hmul_lt : |(wNew : ℝ)| * ((tLast + 1) / bNew) < η / 2 := by
      have h1 : 2 * |(wNew : ℝ)| * (tLast + 1) < bNew * η :=
        (div_lt_iff₀ hη_pos).mp hbNew_bound
      have h2 : |(wNew : ℝ)| * (tLast + 1) < (η / 2) * bNew := by linarith
      exact (div_lt_iff₀ hbNew_pos).mpr (by
        calc
          |(wNew : ℝ)| * (tLast + 1) < (η / 2) * bNew := h2) |> fun h3 => by
        rw [← mul_div_assoc]
        exact h3
    have hη_le : η ≤ |Φ (sc.t m)| := Finset.inf'_le _ (Finset.mem_univ m)
    have hprod_le :
        |(wNew : ℝ)| * Real.log (1 + sc.t m / bNew) ≤ |(wNew : ℝ)| * ((tLast + 1) / bNew) :=
      mul_le_mul_of_nonneg_left hlog_le (le_of_lt hwNew_abs_pos)
    linarith
  let W' : ℤ := ∑ j : Fin (k + 2), w' j
  have hW'_eq : W' = W + wNew := by
    dsimp only [W', W]
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [w', Fin.val_castSucc, j.isLt, ↓reduceDIte, Fin.eta]
    · have hlast_not : ¬ (Fin.last (k + 1)).val < k + 1 := by
        simp only [Fin.val_last, lt_self_iff_false, not_false_eq_true]
      simp only [w', hlast_not, ↓reduceDIte]
  let Merr : ℝ := |c'| + (∑ j : Fin (k + 2), |(w' j : ℝ)| * Real.log 2) + 1
  have hMerr_pos : 0 < Merr := by
    have hsum_nonneg : 0 ≤ ∑ j : Fin (k + 2), |(w' j : ℝ)| * Real.log 2 :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (abs_nonneg _) (le_of_lt (Real.log_pos (by norm_num)))
    have := abs_nonneg c'
    linarith
  let tNew : ℝ := max (tLast + 1) (max bNew (Real.exp Merr))
  have htNew_gt_last : tLast < tNew := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have htNew_ge_bNew : bNew ≤ tNew := le_trans (le_max_left _ _) (le_max_right _ _)
  have htNew_ge_exp : Real.exp Merr ≤ tNew := le_trans (le_max_right _ _) (le_max_right _ _)
  have htNew_pos : 0 < tNew := lt_of_lt_of_le hbNew_pos htNew_ge_bNew
  have hlog_tNew_ge : Merr ≤ Real.log tNew := by
    rw [← Real.log_exp Merr]
    exact Real.log_le_log (Real.exp_pos Merr) htNew_ge_exp
  have hb'_bounds : ∀ j : Fin (k + 2), 1 ≤ b' j ∧ b' j ≤ bNew := by
    intro j
    dsimp only [b']
    split_ifs with hj
    · refine ⟨hb_ge_one ⟨j.val, hj⟩, ?_⟩
      exact le_trans (sc.hb_mono.monotone (Fin.le_last ⟨j.val, hj⟩)) (le_of_lt hbNew_gt_last)
    · exact ⟨by linarith, le_refl bNew⟩
  have hΦ'_approx : |Φ' tNew - (W' : ℝ) * Real.log tNew| < Merr := by
    have hdecomp :
        Φ' tNew - (W' : ℝ) * Real.log tNew =
          c' + ∑ j : Fin (k + 2), (w' j : ℝ) * (Real.log (b' j + tNew) - Real.log tNew) := by
      dsimp only [Φ', W']
      rw [Int.cast_sum, Finset.sum_mul]
      have hsub :
          (∑ j : Fin (k + 2), (w' j : ℝ) * Real.log (b' j + tNew)) -
            ∑ j : Fin (k + 2), (w' j : ℝ) * Real.log tNew =
          ∑ j : Fin (k + 2), (w' j : ℝ) * (Real.log (b' j + tNew) - Real.log tNew) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      linarith
    rw [hdecomp]
    have hterm_le : ∀ j ∈ (Finset.univ : Finset (Fin (k + 2))),
        |(w' j : ℝ) * (Real.log (b' j + tNew) - Real.log tNew)| ≤
          |(w' j : ℝ)| * Real.log 2 := by
      intro j _
      rcases hb'_bounds j with ⟨hb1, hble⟩
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hlo : Real.log tNew ≤ Real.log (b' j + tNew) :=
        Real.log_le_log htNew_pos (by linarith)
      have hhi : Real.log (b' j + tNew) ≤ Real.log 2 + Real.log tNew := by
        rw [← Real.log_mul (by norm_num) (ne_of_gt htNew_pos)]
        exact Real.log_le_log (by linarith) (by linarith)
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hsum_abs :
        |∑ j : Fin (k + 2), (w' j : ℝ) * (Real.log (b' j + tNew) - Real.log tNew)| ≤
          ∑ j : Fin (k + 2), |(w' j : ℝ)| * Real.log 2 :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_le)
    have htri := abs_add_le c'
      (∑ j : Fin (k + 2), (w' j : ℝ) * (Real.log (b' j + tNew) - Real.log tNew))
    dsimp only [Merr]
    linarith
  have hlast_opp : Φ' tLast * Φ' tNew < 0 := by
    have hsame_last : 0 < Φ' tLast * Φ tLast := hsame_sign (Fin.last (k + 1))
    by_cases hpos : 0 < Φ tLast
    · have hΦ'_last_pos : 0 < Φ' tLast := by
        rcases lt_trichotomy (Φ' tLast) 0 with hneg | h0 | hp
        · linarith [mul_neg_of_neg_of_pos hneg hpos]
        · rw [h0, zero_mul] at hsame_last
          exact absurd hsame_last (lt_irrefl 0)
        · exact hp
      have hW'_le : (W' : ℝ) ≤ -1 := by
        have hW'_int : W' ≤ -1 := by
          rw [hW'_eq]
          simp only [wNew, hpos, ↓reduceIte]
          have := le_abs_self W
          omega
        exact_mod_cast hW'_int
      have hW'log_le : (W' : ℝ) * Real.log tNew ≤ -Merr := by
        have hlog_pos : 0 < Real.log tNew := lt_of_lt_of_le hMerr_pos hlog_tNew_ge
        nlinarith
      have hΦ'_tNew_neg : Φ' tNew < 0 := by
        linarith [(abs_lt.mp hΦ'_approx).2]
      exact mul_neg_of_pos_of_neg hΦ'_last_pos hΦ'_tNew_neg
    · have hneg : Φ tLast < 0 :=
        lt_of_le_of_ne (le_of_not_gt hpos) (hΦ_ne (Fin.last (k + 1)))
      have hΦ'_last_neg : Φ' tLast < 0 := by
        rcases lt_trichotomy (Φ' tLast) 0 with hn | h0 | hp
        · exact hn
        · rw [h0, zero_mul] at hsame_last
          exact absurd hsame_last (lt_irrefl 0)
        · linarith [mul_neg_of_pos_of_neg hp hneg]
      have hW'_ge : (1 : ℝ) ≤ (W' : ℝ) := by
        have hW'_int : 1 ≤ W' := by
          rw [hW'_eq]
          simp only [wNew, hpos, ↓reduceIte]
          have := neg_abs_le W
          omega
        exact_mod_cast hW'_int
      have hW'log_ge : Merr ≤ (W' : ℝ) * Real.log tNew := by
        have hlog_pos : 0 < Real.log tNew := lt_of_lt_of_le hMerr_pos hlog_tNew_ge
        nlinarith
      have hΦ'_tNew_pos : 0 < Φ' tNew := by
        linarith [(abs_lt.mp hΦ'_approx).1]
      exact mul_neg_of_neg_of_pos hΦ'_last_neg hΦ'_tNew_pos
  let t' : Fin (k + 3) → ℝ := fun m =>
    if hm : m.val < k + 2 then sc.t ⟨m.val, hm⟩ else tNew
  refine
    { w := w'
      b := b'
      c := c'
      t := t'
      hw0 := ?_
      hw1 := ?_
      hb0 := ?_
      hb_mono := ?_
      ht0 := ?_
      ht_mono := ?_
      hsign := ?_ }
  · have h0 : (0 : Fin (k + 2)).val < k + 1 := Nat.zero_lt_succ k
    simp only [w', h0, ↓reduceDIte]
    exact sc.hw0
  · intro _
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hnot : ¬ (⟨1, Nat.one_lt_two⟩ : Fin 2).val < 0 + 1 := by decide
      simp only [w', hnot, ↓reduceDIte]
      dsimp only [wNew, W, tLast, Φ]
      have hW1 : (∑ j : Fin 1, sc.w j) = 1 := by
        rw [Fin.sum_univ_one, sc.hw0]
      have hlt_Φ :
          sc.c + (∑ j : Fin 1, (sc.w j : ℝ) * Real.log (sc.b j + sc.t 0)) <
            sc.c + ∑ j : Fin 1, (sc.w j : ℝ) * Real.log (sc.b j + sc.t (Fin.last 1)) := by
        simp only [Fin.sum_univ_one, sc.hw0, Int.cast_one, one_mul, sc.hb0]
        have ht01 : sc.t 0 < sc.t (Fin.last 1) := sc.ht_mono (by decide)
        have hpos0 : 0 < 1 + sc.t 0 := by linarith [sc.ht0]
        have ht12 : 1 + sc.t 0 < 1 + sc.t (Fin.last 1) := by linarith
        linarith [Real.log_lt_log hpos0 ht12]
      have hs0 := sc.hsign 0
      have hcast0 : (0 : Fin 1).castSucc = 0 := rfl
      have hsucc0 : (0 : Fin 1).succ = Fin.last 1 := rfl
      rw [hcast0, hsucc0] at hs0
      have hpos_last :
          0 < sc.c + ∑ j : Fin 1, (sc.w j : ℝ) * Real.log (sc.b j + sc.t (Fin.last 1)) := by
        by_contra hle
        have hv : sc.c + (∑ j : Fin 1, (sc.w j : ℝ) * Real.log (sc.b j + sc.t (Fin.last 1))) ≤ 0 :=
          le_of_not_gt hle
        have hu : sc.c + (∑ j : Fin 1, (sc.w j : ℝ) * Real.log (sc.b j + sc.t 0)) < 0 :=
          lt_of_lt_of_le hlt_Φ hv
        linarith [mul_nonneg_of_nonpos_of_nonpos (le_of_lt hu) hv]
      simp only [hpos_last, ↓reduceIte, hW1]
      norm_num
    · have hlt1 : (⟨1, by omega⟩ : Fin (k + 2)).val < k + 1 := Nat.lt_succ_of_le hk_pos
      simp only [w', hlt1, ↓reduceDIte]
      exact sc.hw1 hk_pos
  · have h0 : (0 : Fin (k + 2)).val < k + 1 := Nat.zero_lt_succ k
    simp only [b', h0, ↓reduceDIte]
    exact sc.hb0
  · intro j₁ j₂ hj
    dsimp only [b']
    split_ifs with h₁ h₂
    · exact sc.hb_mono hj
    · exact lt_of_le_of_lt
        (sc.hb_mono.monotone (Fin.le_last ⟨j₁.val, h₁⟩)) hbNew_gt_last
    · omega
    · omega
  · have h0 : (0 : Fin (k + 3)).val < k + 2 := Nat.zero_lt_succ (k + 1)
    simp only [t', h0, ↓reduceDIte]
    exact sc.ht0
  · intro m₁ m₂ hm
    dsimp only [t']
    split_ifs with h₁ h₂
    · exact sc.ht_mono hm
    · exact lt_of_le_of_lt (ht_le_last ⟨m₁.val, h₁⟩) htNew_gt_last
    · omega
    · omega
  · intro ν
    change Φ' (t' ν.castSucc) * Φ' (t' ν.succ) < 0
    by_cases hν : ν.val < k + 1
    · have hc1 : ν.castSucc.val < k + 2 := by simp only [Fin.val_castSucc]; omega
      have hc2 : ν.succ.val < k + 2 := by simp only [Fin.val_succ]; omega
      have ht1 : t' ν.castSucc = sc.t (⟨ν.val, hν⟩ : Fin (k + 1)).castSucc := by
        simp only [t', hc1, ↓reduceDIte]
        rfl
      have ht2 : t' ν.succ = sc.t (⟨ν.val, hν⟩ : Fin (k + 1)).succ := by
        simp only [t', hc2, ↓reduceDIte]
        rfl
      rw [ht1, ht2]
      exact mul_neg_of_same_sign
        (hsame_sign (⟨ν.val, hν⟩ : Fin (k + 1)).castSucc)
        (hsame_sign (⟨ν.val, hν⟩ : Fin (k + 1)).succ)
        (sc.hsign ⟨ν.val, hν⟩)
    · have hν_eq : ν.val = k + 1 := by have := ν.isLt; omega
      have hc1 : ν.castSucc.val < k + 2 := by simp only [Fin.val_castSucc]; omega
      have hc2 : ¬ ν.succ.val < k + 2 := by
        simp only [Fin.val_succ, hν_eq]
        omega
      have ht1 : t' ν.castSucc = tLast := by
        simp only [t', hc1, ↓reduceDIte, tLast]
        congr 1
        ext
        exact hν_eq
      have ht2 : t' ν.succ = tNew := by
        simp only [t', hc2, ↓reduceDIte]
      rw [ht1, ht2]
      exact hlast_opp

private noncomputable def scaleCascade : ∀ k : ℕ, ScaleCascade k
  | 0 => scaleCascadeZero
  | k + 1 => scaleCascadeSucc k (scaleCascade k)

private lemma scaleCascade_zeros_eq {n : ℕ} (sc : ScaleCascade n) :
    let ZΦ := {s : ℝ | (∀ j : Fin (n + 1), 0 < sc.b j + s) ∧
      sc.c + ∑ j : Fin (n + 1), (sc.w j : ℝ) * Real.log (sc.b j + s) = 0}
    ZΦ.Finite ∧ ZΦ.ncard = n + 1 ∧
      ∀ s ∈ ZΦ, ∑ j : Fin (n + 1), (sc.w j : ℝ) / (sc.b j + s) ≠ 0 := by
  intro ZΦ
  let a : Fin (n + 1) → ℝ := fun _ => 1
  let wR : Fin (n + 1) → ℝ := fun j => (sc.w j : ℝ)
  let Φ : ℝ → ℝ := fun s => sc.c + ∑ j : Fin (n + 1), wR j * Real.log (sc.b j + a j * s)
  let dΦ : ℝ → ℝ := fun s => ∑ j : Fin (n + 1), wR j * a j / (sc.b j + a j * s)
  have hb_ge_one : ∀ j : Fin (n + 1), 1 ≤ sc.b j := fun j => by
    rw [← sc.hb0]
    exact sc.hb_mono.monotone (Fin.zero_le j)
  have ht_nonneg : ∀ m : Fin (n + 2), 0 ≤ sc.t m := fun m =>
    le_trans sc.ht0 (sc.ht_mono.monotone (Fin.zero_le m))
  have hpos_of_nonneg : ∀ {s : ℝ}, 0 ≤ s → ∀ j : Fin (n + 1), 0 < sc.b j + a j * s := by
    intro s hs j
    have hb1 := hb_ge_one j
    simp only [a, one_mul]
    linarith
  have hZΦ_eq :
      ZΦ = {s : ℝ | (∀ j, 0 < sc.b j + a j * s) ∧
        sc.c + ∑ j : Fin (n + 1), wR j * Real.log (sc.b j + a j * s) = 0} := by
    ext s
    simp only [ZΦ, a, wR, one_mul]
  have hstat : ∃ t₀ : ℝ, (∀ j, 0 < sc.b j + a j * t₀) ∧ dΦ t₀ ≠ 0 := by
    let u := sc.t (0 : Fin (n + 1)).castSucc
    let v := sc.t (0 : Fin (n + 1)).succ
    have huv : u < v := sc.ht_mono Fin.castSucc_lt_succ
    have hu0 : 0 ≤ u := ht_nonneg _
    have hderiv : ∀ s ∈ Set.Icc u v, HasDerivAt Φ (dΦ s) s := fun s hs =>
      hasDerivAt_galeLogMaster a sc.b wR sc.c s (hpos_of_nonneg (le_trans hu0 hs.1))
    have hcont : ContinuousOn Φ (Set.Icc u v) :=
      fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := exists_hasDerivAt_eq_slope Φ dΦ huv hcont
      (fun s hs => hderiv s (Set.Ioo_subset_Icc_self hs))
    refine ⟨t₀, hpos_of_nonneg (le_trans hu0 (le_of_lt ht₀_mem.1)), ?_⟩
    rw [ht₀_eq]
    have hsign0 : Φ u * Φ v < 0 := by
      simpa only [Φ, a, wR, one_mul] using sc.hsign 0
    have hne_val : Φ v - Φ u ≠ 0 := by
      intro hsub0
      have heq : Φ v = Φ u := sub_eq_zero.mp hsub0
      rw [heq] at hsign0
      linarith [mul_self_nonneg (Φ u)]
    exact div_ne_zero hne_val (sub_ne_zero.mpr (ne_of_gt huv))
  have hMaster := ncard_zeros_galeLogMaster_le a sc.b wR sc.c hstat
  rw [← hZΦ_eq] at hMaster
  rcases hMaster with ⟨hZΦ_fin, hZΦ_le⟩
  have hex_root : ∀ ν : Fin (n + 1),
      ∃ s ∈ Set.Ioo (sc.t ν.castSucc) (sc.t ν.succ), s ∈ ZΦ := by
    intro ν
    let u := sc.t ν.castSucc
    let v := sc.t ν.succ
    have huv : u < v := sc.ht_mono Fin.castSucc_lt_succ
    have hu0 : 0 ≤ u := ht_nonneg _
    have hderiv : ∀ s ∈ Set.Icc u v, HasDerivAt Φ (dΦ s) s := fun s hs =>
      hasDerivAt_galeLogMaster a sc.b wR sc.c s (hpos_of_nonneg (le_trans hu0 hs.1))
    have hcont : ContinuousOn Φ (Set.Icc u v) :=
      fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
    have hsignν : Φ u * Φ v < 0 := by
      simpa only [Φ, a, wR, one_mul] using sc.hsign ν
    have hex_icc : ∃ s ∈ Set.Icc u v, Φ s = 0 := by
      rcases lt_trichotomy (Φ u) 0 with hu_neg | hu_zero | hu_pos
      · have hv_pos : 0 < Φ v := by
          by_contra hv_le
          linarith [mul_nonneg_of_nonpos_of_nonpos (le_of_lt hu_neg) (le_of_not_gt hv_le)]
        have hmem0 : (0 : ℝ) ∈ Set.Icc (Φ u) (Φ v) := ⟨le_of_lt hu_neg, le_of_lt hv_pos⟩
        exact intermediate_value_Icc (le_of_lt huv) hcont hmem0
      · rw [hu_zero, zero_mul] at hsignν
        exact absurd hsignν (lt_irrefl 0)
      · have hv_neg : Φ v < 0 := by
          by_contra hv_ge
          linarith [mul_nonneg hu_pos.le (le_of_not_gt hv_ge)]
        have hmem0 : (0 : ℝ) ∈ Set.Icc (Φ v) (Φ u) := ⟨le_of_lt hv_neg, le_of_lt hu_pos⟩
        exact intermediate_value_Icc' (le_of_lt huv) hcont hmem0
    obtain ⟨s, hs_icc, hs_zero⟩ := hex_icc
    have hs_ne_u : s ≠ u := by
      intro hsu
      rw [hsu] at hs_zero
      rw [hs_zero, zero_mul] at hsignν
      exact lt_irrefl 0 hsignν
    have hs_ne_v : s ≠ v := by
      intro hsv
      rw [hsv] at hs_zero
      rw [hs_zero, mul_zero] at hsignν
      exact lt_irrefl 0 hsignν
    have hs_ioo : s ∈ Set.Ioo u v :=
      ⟨lt_of_le_of_ne hs_icc.1 hs_ne_u.symm, lt_of_le_of_ne hs_icc.2 hs_ne_v⟩
    have hs_ZΦ : s ∈ ZΦ := by
      rw [hZΦ_eq]
      exact ⟨hpos_of_nonneg (le_trans hu0 hs_icc.1), hs_zero⟩
    exact ⟨s, hs_ioo, hs_ZΦ⟩
  let ζ : Fin (n + 1) → ℝ := fun ν => Classical.choose (hex_root ν)
  have hζ_spec : ∀ ν : Fin (n + 1),
      ζ ν ∈ Set.Ioo (sc.t ν.castSucc) (sc.t ν.succ) ∧ ζ ν ∈ ZΦ :=
    fun ν => Classical.choose_spec (hex_root ν)
  have hζ_mono : StrictMono ζ := by
    intro ν₁ ν₂ hlt
    have hle : ν₁.succ ≤ ν₂.castSucc := hlt
    rcases hζ_spec ν₁ with ⟨⟨_, hhi₁⟩, _⟩
    rcases hζ_spec ν₂ with ⟨⟨hlo₂, _⟩, _⟩
    exact lt_of_lt_of_le hhi₁ (le_trans (sc.ht_mono.monotone hle) (le_of_lt hlo₂))
  let Fζ : Finset ℝ := Finset.univ.map ⟨ζ, hζ_mono.injective⟩
  have hFζ_sub : (↑Fζ : Set ℝ) ⊆ ZΦ := by
    intro s hs
    rw [Finset.mem_coe, Finset.mem_map] at hs
    obtain ⟨ν, _, rfl⟩ := hs
    exact (hζ_spec ν).2
  have hFζ_ncard : (↑Fζ : Set ℝ).ncard = n + 1 := by
    rw [Set.ncard_coe_finset]
    simp only [Fζ, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hncard_ge : n + 1 ≤ ZΦ.ncard := by
    rw [← hFζ_ncard]
    exact Set.ncard_le_ncard hFζ_sub hZΦ_fin
  have hZΦ_ncard : ZΦ.ncard = n + 1 := le_antisymm hZΦ_le hncard_ge
  have hFζ_eq : (↑Fζ : Set ℝ) = ZΦ :=
    Set.eq_of_subset_of_ncard_le hFζ_sub (by rw [hZΦ_ncard, hFζ_ncard]) hZΦ_fin
  refine ⟨hZΦ_fin, hZΦ_ncard, ?_⟩
  intro s hs hsum0
  have hs_mem : s ∈ (↑Fζ : Set ℝ) := by
    rw [hFζ_eq]
    exact hs
  rw [Finset.mem_coe, Finset.mem_map] at hs_mem
  obtain ⟨ν₀, _, rfl⟩ := hs_mem
  simp only [Function.Embedding.coeFn_mk] at hsum0 ⊢
  let Q := galeDerivPoly a sc.b wR
  have hQ_ne : Q ≠ 0 := by
    obtain ⟨t₀, ht₀_pos, ht₀_ne⟩ := hstat
    intro hQ0
    have hev : Polynomial.eval t₀ Q =
        (∏ i : Fin (n + 1), (sc.b i + a i * t₀)) * dΦ t₀ :=
      galeDerivPoly_eval a sc.b wR t₀ ht₀_pos
    rw [hQ0, Polynomial.eval_zero] at hev
    have hprod_pos : 0 < ∏ i : Fin (n + 1), (sc.b i + a i * t₀) :=
      Finset.prod_pos fun i _ => ht₀_pos i
    exact mul_ne_zero (ne_of_gt hprod_pos) ht₀_ne hev.symm
  have hex_ξ : ∀ r : Fin n,
      ∃ ξ ∈ Set.Ioo (ζ r.castSucc) (ζ r.succ), dΦ ξ = 0 := by
    intro r
    have hlt_r : ζ r.castSucc < ζ r.succ := hζ_mono Fin.castSucc_lt_succ
    rcases (hζ_spec r.castSucc).2 with ⟨hu_pos, hu_zero⟩
    rcases (hζ_spec r.succ).2 with ⟨hv_pos, hv_zero⟩
    have hu_pos' : ∀ j, 0 < sc.b j + a j * ζ r.castSucc := by
      simpa only [a, one_mul] using hu_pos
    have hv_pos' : ∀ j, 0 < sc.b j + a j * ζ r.succ := by
      simpa only [a, one_mul] using hv_pos
    have hderiv : ∀ t ∈ Set.Icc (ζ r.castSucc) (ζ r.succ), HasDerivAt Φ (dΦ t) t :=
      fun t ht => hasDerivAt_galeLogMaster a sc.b wR sc.c t
        (pos_chamber_mem_of_Icc hu_pos' hv_pos' ht)
    have hcont : ContinuousOn Φ (Set.Icc (ζ r.castSucc) (ζ r.succ)) :=
      fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    have heq : Φ (ζ r.castSucc) = Φ (ζ r.succ) := by
      have h1 : Φ (ζ r.castSucc) = 0 := by simpa only [Φ, a, wR, one_mul] using hu_zero
      have h2 : Φ (ζ r.succ) = 0 := by simpa only [Φ, a, wR, one_mul] using hv_zero
      exact h1.trans h2.symm
    exact exists_hasDerivAt_eq_zero hlt_r hcont heq
      (fun t ht => hderiv t (Set.Ioo_subset_Icc_self ht))
  let ξ : Fin n → ℝ := fun r => Classical.choose (hex_ξ r)
  have hξ_spec : ∀ r : Fin n,
      ξ r ∈ Set.Ioo (ζ r.castSucc) (ζ r.succ) ∧ dΦ (ξ r) = 0 :=
    fun r => Classical.choose_spec (hex_ξ r)
  have hξ_mono : StrictMono ξ := by
    intro r₁ r₂ hlt
    have hle : r₁.succ ≤ r₂.castSucc := hlt
    rcases hξ_spec r₁ with ⟨⟨_, hhi₁⟩, _⟩
    rcases hξ_spec r₂ with ⟨⟨hlo₂, _⟩, _⟩
    exact lt_of_lt_of_le hhi₁ (le_trans (hζ_mono.monotone hle) (le_of_lt hlo₂))
  let R₀ : Finset ℝ := Finset.univ.map ⟨ξ, hξ_mono.injective⟩
  have hnot_mem : ζ ν₀ ∉ R₀ := by
    intro hmem
    rw [Finset.mem_map] at hmem
    obtain ⟨r, _, hξeq⟩ := hmem
    simp only [Function.Embedding.coeFn_mk] at hξeq
    rcases hξ_spec r with ⟨⟨hlo, hhi⟩, _⟩
    rw [hξeq] at hlo hhi
    have h1 : r.val < ν₀.val := hζ_mono.lt_iff_lt.mp hlo
    have h2 : ν₀.val < r.val + 1 := hζ_mono.lt_iff_lt.mp hhi
    omega
  classical
  let R : Finset ℝ := insert (ζ ν₀) R₀
  have hR_card : R.card = n + 1 := by
    rw [Finset.card_insert_of_notMem hnot_mem]
    simp only [R₀, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hR_roots : ∀ x ∈ R, Polynomial.eval x Q = 0 := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx₀
    · rcases (hζ_spec ν₀).2 with ⟨hpos₀, _⟩
      have hpos₀' : ∀ j, 0 < sc.b j + a j * ζ ν₀ := by
        simpa only [a, one_mul] using hpos₀
      have hdΦ0 : dΦ (ζ ν₀) = 0 := by
        simpa only [dΦ, a, wR, mul_one, one_mul] using hsum0
      change Polynomial.eval (ζ ν₀) (galeDerivPoly a sc.b wR) = 0
      rw [galeDerivPoly_eval a sc.b wR (ζ ν₀) hpos₀']
      change (∏ i : Fin (n + 1), (sc.b i + a i * ζ ν₀)) * dΦ (ζ ν₀) = 0
      rw [hdΦ0, mul_zero]
    · rw [Finset.mem_map] at hx₀
      obtain ⟨r, _, rfl⟩ := hx₀
      simp only [Function.Embedding.coeFn_mk]
      rcases (hζ_spec r.castSucc).2 with ⟨hu_pos, _⟩
      rcases (hζ_spec r.succ).2 with ⟨hv_pos, _⟩
      have hu_pos' : ∀ j, 0 < sc.b j + a j * ζ r.castSucc := by
        simpa only [a, one_mul] using hu_pos
      have hv_pos' : ∀ j, 0 < sc.b j + a j * ζ r.succ := by
        simpa only [a, one_mul] using hv_pos
      rcases hξ_spec r with ⟨hξ_mem, hξ_zero⟩
      have hpos_r : ∀ j, 0 < sc.b j + a j * ξ r :=
        pos_chamber_mem_of_Icc hu_pos' hv_pos' (Set.Ioo_subset_Icc_self hξ_mem)
      change Polynomial.eval (ξ r) (galeDerivPoly a sc.b wR) = 0
      rw [galeDerivPoly_eval a sc.b wR (ξ r) hpos_r]
      change (∏ i : Fin (n + 1), (sc.b i + a i * ξ r)) * dΦ (ξ r) = 0
      rw [hξ_zero, mul_zero]
  have hR_le := (card_le_natDegree_of_eval_eq_zero Q hQ_ne R hR_roots).trans
    (galeDerivPoly_natDegree_le a sc.b wR)
  omega

private def liftAlphaFun {n : ℕ} (w : Fin (n + 1) → ℤ) : Fin (n + 1) → Fin n → ℕ :=
  let K : ℕ := 1 + ∑ j : Fin (n + 1), (w j).natAbs
  fun j r =>
    if j.val = 0 then
      if hr : r.val = 0 then 2 else (2 * (K : ℤ) - w ⟨r.val + 1, by omega⟩).toNat
    else if j.val = 1 then
      if r.val = 0 then 1 else K
    else
      if r.val + 1 = j.val then 1 else 0

private noncomputable def liftAlpha {n : ℕ} (w : Fin (n + 1) → ℤ) (j : Fin (n + 1)) :
    Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (liftAlphaFun w j)

@[simp]
private lemma liftAlpha_apply {n : ℕ} (w : Fin (n + 1) → ℤ) (j : Fin (n + 1)) (r : Fin n) :
    liftAlpha w j r = liftAlphaFun w j r :=
  rfl

private lemma liftAlpha_int_rel {n : ℕ} (hn : 1 ≤ n) (w : Fin (n + 1) → ℤ)
    (hw1 : w ⟨1, Nat.lt_succ_of_le hn⟩ = -2) (r : Fin n) :
    (liftAlpha w 0 r : ℤ) + ∑ k : Fin n, w k.succ * (liftAlpha w k.succ r : ℤ) = 0 := by
  let K : ℕ := 1 + ∑ j : Fin (n + 1), (w j).natAbs
  let k₀ : Fin n := ⟨0, hn⟩
  by_cases hr0 : r.val = 0
  · have ha0 : (liftAlpha w 0 r : ℤ) = 2 := by
      simp only [liftAlpha_apply, liftAlphaFun, Fin.val_zero, ↓reduceIte, hr0, ↓reduceDIte,
        Nat.cast_ofNat]
    have hsum :
        (∑ k : Fin n, w k.succ * (liftAlpha w k.succ r : ℤ)) = -2 := by
      rw [Finset.sum_eq_single k₀]
      · have hk0 : k₀.succ = ⟨1, Nat.lt_succ_of_le hn⟩ := Fin.ext rfl
        have ha1 : (liftAlpha w k₀.succ r : ℤ) = 1 := by
          simp only [liftAlpha_apply, liftAlphaFun, k₀, Fin.val_succ, zero_add, one_ne_zero,
            ↓reduceIte, hr0, Nat.cast_one]
        rw [ha1, mul_one, hk0, hw1]
      · intro k _ hkne
        have hkval : k.val ≠ 0 := fun h0 => hkne (Fin.ext h0)
        have ha_zero : liftAlpha w k.succ r = 0 := by
          have hne0 : k.val + 1 ≠ 0 := by omega
          have hne1 : k.val + 1 ≠ 1 := by omega
          have hner : r.val + 1 ≠ k.val + 1 := by omega
          simp only [liftAlpha_apply, liftAlphaFun, Fin.val_succ, hne0, hne1, hner, ↓reduceIte]
        rw [ha_zero, Nat.cast_zero, mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ k₀))
    rw [ha0, hsum]
    ring
  · have hr_ge : 1 ≤ r.val := Nat.pos_iff_ne_zero.mpr hr0
    let jr : Fin (n + 1) := ⟨r.val + 1, by omega⟩
    have hw_le_K : |w jr| < (K : ℤ) := by
      have hmem : (w jr).natAbs ≤ ∑ j : Fin (n + 1), (w j).natAbs :=
        Finset.single_le_sum (f := fun j => (w j).natAbs)
          (fun j _ => Nat.zero_le _) (Finset.mem_univ jr)
      have hK : (w jr).natAbs < K := by dsimp only [K]; omega
      have habs : |w jr| = ((w jr).natAbs : ℤ) := Int.abs_eq_natAbs (w jr)
      rw [habs]
      exact_mod_cast hK
    have hnonneg : 0 ≤ 2 * (K : ℤ) - w jr := by
      have := le_abs_self (w jr)
      have : (1 : ℤ) ≤ (K : ℤ) := by
        have hposK : 1 ≤ K := by dsimp only [K]; omega
        exact_mod_cast hposK
      linarith
    have ha0 : (liftAlpha w 0 r : ℤ) = 2 * (K : ℤ) - w jr := by
      have hraw : liftAlpha w 0 r = (2 * (K : ℤ) - w jr).toNat := by
        simp only [liftAlpha_apply, liftAlphaFun, Fin.val_zero, ↓reduceIte, hr0, ↓reduceDIte,
          K, jr]
      rw [hraw, Int.toNat_of_nonneg hnonneg]
    have hk0_ne_r : k₀ ≠ r := fun heq => hr0 (congr_arg Fin.val heq).symm
    have hsum :
        (∑ k : Fin n, w k.succ * (liftAlpha w k.succ r : ℤ)) =
          -2 * (K : ℤ) + w jr := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
      have hterm0 : w k₀.succ * (liftAlpha w k₀.succ r : ℤ) = -2 * (K : ℤ) := by
        have hk0_succ : k₀.succ = ⟨1, Nat.lt_succ_of_le hn⟩ := Fin.ext rfl
        have ha1 : (liftAlpha w k₀.succ r : ℤ) = (K : ℤ) := by
          simp only [liftAlpha_apply, liftAlphaFun, k₀, Fin.val_succ, zero_add, one_ne_zero,
            ↓reduceIte, hr0, K]
        rw [ha1, hk0_succ, hw1]
      have hrest :
          (∑ k ∈ Finset.univ.erase k₀, w k.succ * (liftAlpha w k.succ r : ℤ)) = w jr := by
        rw [Finset.sum_eq_single r]
        · have har : (liftAlpha w r.succ r : ℤ) = 1 := by
            have hne0 : r.val + 1 ≠ 0 := by omega
            have hne1 : r.val + 1 ≠ 1 := by omega
            simp only [liftAlpha_apply, liftAlphaFun, Fin.val_succ, hne0, hne1, ↓reduceIte,
              Nat.cast_one]
          have hr_succ : r.succ = jr := Fin.ext rfl
          rw [har, mul_one, hr_succ]
        · intro k hk hkr
          have hk_ne0 : k.val ≠ 0 := by
            have hne : k ≠ k₀ := Finset.ne_of_mem_erase hk
            exact fun h0 => hne (Fin.ext h0)
          have hk_ner : r.val + 1 ≠ k.val + 1 := by
            intro heq
            exact hkr (Fin.ext (by omega)).symm
          have hak : liftAlpha w k.succ r = 0 := by
            have hne0 : k.val + 1 ≠ 0 := by omega
            have hne1 : k.val + 1 ≠ 1 := by omega
            simp only [liftAlpha_apply, liftAlphaFun, Fin.val_succ, hne0, hne1, hk_ner,
              ↓reduceIte]
          rw [hak, Nat.cast_zero, mul_zero]
        · intro hnot
          exact False.elim (hnot (Finset.mem_erase.mpr ⟨hk0_ne_r.symm, Finset.mem_univ r⟩))
      rw [hterm0, hrest]
    rw [ha0, hsum]
    ring

private lemma sum_liftAlpha_mul_vec_eq_zero {n : ℕ} (hn : 1 ≤ n) (w : Fin (n + 1) → ℤ)
    (hw1 : w ⟨1, Nat.lt_succ_of_le hn⟩ = -2) (v : Fin n → ℝ) :
    (∑ r : Fin n, (liftAlpha w 0 r : ℝ) * v r) +
      ∑ k : Fin n, (w k.succ : ℝ) * ∑ r : Fin n, (liftAlpha w k.succ r : ℝ) * v r = 0 := by
  have hsum : (∑ r : Fin n, ((liftAlpha w 0 r : ℝ) +
      ∑ k : Fin n, (w k.succ : ℝ) * (liftAlpha w k.succ r : ℝ)) * v r) = 0 :=
    Finset.sum_eq_zero fun r _ => by
      have h : (liftAlpha w 0 r : ℝ) +
          ∑ k : Fin n, (w k.succ : ℝ) * (liftAlpha w k.succ r : ℝ) = 0 := by
        exact_mod_cast liftAlpha_int_rel hn w hw1 r
      rw [h, zero_mul]
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc] at hsum
  rw [Finset.sum_comm] at hsum
  simpa only [Finset.mul_sum] using hsum

private noncomputable def liftMonom {n : ℕ} (w : Fin (n + 1) → ℤ) :
    Fin (n + 2) → (Fin n →₀ ℕ) :=
  Fin.cases 0 (liftAlpha w)

private lemma liftMonom_injective {n : ℕ} (hn : 1 ≤ n) (w : Fin (n + 1) → ℤ) :
    Function.Injective (liftMonom w) := by
  let r₀ : Fin n := ⟨0, hn⟩
  have hval_r0 : ∀ i : Fin (n + 2),
      liftMonom w i r₀ = if i.val = 1 then 2 else if i.val = 2 then 1 else 0 := by
    intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp only [liftMonom, Fin.cases_zero, Finsupp.coe_zero, Pi.zero_apply, Fin.val_zero,
        zero_ne_one, OfNat.zero_ne_ofNat, ↓reduceIte]
    · simp only [liftMonom, Fin.cases_succ, liftAlpha_apply, liftAlphaFun, r₀, Fin.val_succ]
      by_cases hj0 : j.val = 0
      · simp only [hj0, zero_add, ↓reduceIte, ↓reduceDIte]
      · by_cases hj1 : j.val = 1
        · have h12 : (1 : ℕ) + 1 = 2 := rfl
          have h2ne1 : (2 : ℕ) ≠ 1 := by decide
          simp only [hj1, one_ne_zero, ↓reduceIte, h12, h2ne1]
        · have hne1 : j.val + 1 ≠ 1 := by omega
          have hne2 : j.val + 1 ≠ 2 := by omega
          have hne01 : 0 + 1 ≠ j.val := by omega
          simp only [hj0, hj1, hne01, hne1, hne2, ↓reduceIte]
  intro i₁ i₂ heq
  have hr0 := congr_arg (fun m : Fin n →₀ ℕ => m r₀) heq
  rw [hval_r0 i₁, hval_r0 i₂] at hr0
  by_cases h1 : i₁.val = 1
  · simp only [h1, ↓reduceIte] at hr0
    by_cases h2 : i₂.val = 1
    · exact Fin.ext (h1.trans h2.symm)
    · simp only [h2, ↓reduceIte] at hr0
      split_ifs at hr0
      omega
  · simp only [h1, ↓reduceIte] at hr0
    by_cases h1' : i₁.val = 2
    · simp only [h1', ↓reduceIte] at hr0
      by_cases h2 : i₂.val = 1
      · simp only [h2, ↓reduceIte] at hr0
        omega
      · simp only [h2, ↓reduceIte] at hr0
        by_cases h2' : i₂.val = 2
        · exact Fin.ext (h1'.trans h2'.symm)
        · simp only [h2', ↓reduceIte] at hr0
          omega
    · simp only [h1', ↓reduceIte] at hr0
      have hi₂_not1 : i₂.val ≠ 1 := by
        intro h2
        simp only [h2, ↓reduceIte] at hr0
        omega
      have hi₂_not2 : i₂.val ≠ 2 := by
        intro h2'
        rw [h2'] at hr0
        norm_num at hr0
      by_cases hi₁0 : i₁.val = 0
      · by_cases hi₂0 : i₂.val = 0
        · exact Fin.ext (hi₁0.trans hi₂0.symm)
        · have hi₂_ge3 : 3 ≤ i₂.val := by omega
          let r₂ : Fin n := ⟨i₂.val - 2, by have := i₂.isLt; omega⟩
          have hr₂ := congr_arg (fun m : Fin n →₀ ℕ => m r₂) heq
          have hleft : liftMonom w i₁ r₂ = 0 := by
            have hi₁_eq : i₁ = 0 := Fin.ext hi₁0
            simp only [hi₁_eq, liftMonom, Fin.cases_zero, Finsupp.coe_zero, Pi.zero_apply]
          have hright : liftMonom w i₂ r₂ = 1 := by
            rcases Fin.eq_zero_or_eq_succ i₂ with rfl | ⟨j₂, rfl⟩
            · exact absurd rfl hi₂0
            · have hj₂0 : j₂.val ≠ 0 := by have := Fin.val_succ j₂; omega
              have hj₂1 : j₂.val ≠ 1 := by have := Fin.val_succ j₂; omega
              have hr₂_eq : r₂.val + 1 = j₂.val := by
                change (j₂.succ.val - 2) + 1 = j₂.val
                have := Fin.val_succ j₂
                omega
              simp only [liftMonom, Fin.cases_succ, liftAlpha_apply, liftAlphaFun, hj₂0, hj₂1,
                hr₂_eq, ↓reduceIte]
          omega
      · have hi₁_ge3 : 3 ≤ i₁.val := by omega
        let r₁ : Fin n := ⟨i₁.val - 2, by have := i₁.isLt; omega⟩
        have hr₁ := congr_arg (fun m : Fin n →₀ ℕ => m r₁) heq
        have hleft : liftMonom w i₁ r₁ = 1 := by
          rcases Fin.eq_zero_or_eq_succ i₁ with rfl | ⟨j₁, rfl⟩
          · exact absurd rfl hi₁0
          · have hj₁0 : j₁.val ≠ 0 := by have := Fin.val_succ j₁; omega
            have hj₁1 : j₁.val ≠ 1 := by have := Fin.val_succ j₁; omega
            have hr₁_eq : r₁.val + 1 = j₁.val := by
              change (j₁.succ.val - 2) + 1 = j₁.val
              have := Fin.val_succ j₁
              omega
            simp only [liftMonom, Fin.cases_succ, liftAlpha_apply, liftAlphaFun, hj₁0, hj₁1,
              hr₁_eq, ↓reduceIte]
        rw [hleft] at hr₁
        rcases Fin.eq_zero_or_eq_succ i₂ with rfl | ⟨j₂, rfl⟩
        · simp only [liftMonom, Fin.cases_zero, Finsupp.coe_zero, Pi.zero_apply] at hr₁
          omega
        · have hj₂0 : j₂.val ≠ 0 := by have := Fin.val_succ j₂; omega
          have hj₂1 : j₂.val ≠ 1 := by have := Fin.val_succ j₂; omega
          simp only [liftMonom, Fin.cases_succ, liftAlpha_apply, liftAlphaFun, hj₂0, hj₂1,
            ↓reduceIte] at hr₁
          split_ifs at hr₁ with heq_r
          apply Fin.ext
          change i₁.val - 2 + 1 = j₂.val at heq_r
          have := Fin.val_succ j₂
          omega

/-- **Unit-exact `= n + 1` attainment for every `n ≥ 1`:** for every `n ≥ 1`, there exist `n`
multivariate real polynomials in `n` variables supported on a common finset of `n + 2` monomials
with **exactly `n + 1`** strictly positive common zeros, every one of which is
Jacobian-nondegenerate. -/
theorem exists_mvPolyCircuit_nondegPosZeros_eq (n : ℕ) (hn : 1 ≤ n) :
    ∃ (P : Fin n → MvPolynomial (Fin n) ℝ) (S : Finset (Fin n →₀ ℕ)),
      (∀ i, (P i).support ⊆ S) ∧ S.card = n + 2 ∧
      let Z := {x : Fin n → ℝ | (∀ r, 0 < x r) ∧ (∀ i, eval x (P i) = 0) ∧
        ((jacobianMatrix P).map (eval x)).det ≠ 0}
      Z.Finite ∧ Z.ncard = n + 1 ∧
      ∀ x : Fin n → ℝ, ((∀ r, 0 < x r) ∧ ∀ i, eval x (P i) = 0) →
        ((jacobianMatrix P).map (eval x)).det ≠ 0 := by
  let sc := scaleCascade n
  rcases scaleCascade_zeros_eq sc with ⟨hZΦ_fin, hZΦ_ncard, hZΦ_simple⟩
  let ZΦ : Set ℝ := {s : ℝ | (∀ j : Fin (n + 1), 0 < sc.b j + s) ∧
    sc.c + ∑ j : Fin (n + 1), (sc.w j : ℝ) * Real.log (sc.b j + s) = 0}
  have hb_ge_b0 : ∀ j : Fin (n + 1), sc.b 0 ≤ sc.b j := fun j =>
    sc.hb_mono.monotone (Fin.zero_le j)
  let K : ℕ := 1 + ∑ j : Fin (n + 1), (sc.w j).natAbs
  let d := liftMonom sc.w
  let S : Finset (Fin n →₀ ℕ) := Finset.univ.map ⟨d, liftMonom_injective hn sc.w⟩
  have hS_card : S.card = n + 2 := by
    simp only [S, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let r₀ : Fin n := ⟨0, hn⟩
  let c₀ : Fin n → ℝ := fun i =>
    if i = r₀ then -Real.exp sc.c * (sc.b 0 - sc.b r₀.succ)
    else -(sc.b i.succ - sc.b r₀.succ)
  let M : Matrix (Fin n) (Fin (n + 1)) ℝ := Matrix.of fun i j =>
    if i = r₀ then
      (if j = 0 then 1 else 0) + (if j = r₀.succ then -Real.exp sc.c else 0)
    else
      (if j = r₀.succ then -1 else 0) + (if j = i.succ then 1 else 0)
  let Cmat : Fin n → Fin (n + 2) → ℝ := fun i => Fin.cases (c₀ i) (M i)
  let P : Fin n → MvPolynomial (Fin n) ℝ := fun i =>
    ∑ j : Fin (n + 2), monomial (d j) (Cmat i j)
  have hsupp : ∀ i : Fin n, (P i).support ⊆ S := by
    intro i m hm
    classical
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (support_sum hm)
    exact Finset.mem_map.mpr
      ⟨j, Finset.mem_univ j, (Finset.mem_singleton.mp (support_monomial_subset hj)).symm⟩
  let αd : Fin (n + 2) → Fin n → ℝ := fun j r => (d j r : ℝ)
  have heval_P : ∀ (x : Fin n → ℝ) (i : Fin n),
      eval x (P i) = ∑ j : Fin (n + 2), Cmat i j * fewnomialMonom αd j x := fun x i => by
    simp only [P, map_sum]
    exact Finset.sum_congr rfl fun j _ => eval_monomial_eq_rpow_prod (d j) (Cmat i j) x
  have hjac_P : ∀ {x : Fin n → ℝ}, (∀ r, 0 < x r) →
      (jacobianMatrix P).map (eval x) = fewnomialJacMatrix Cmat αd x := fun {x} hx => by
    ext i r
    simp only [Matrix.map_apply, jacobianMatrix, fewnomialJacMatrix, Matrix.of_apply, P, map_sum]
    exact Finset.sum_congr rfl fun j _ => eval_pderiv_monomial_eq_rpow (d j) (Cmat i j) r hx
  have hM_mulVec_r0 : ∀ u : Fin (n + 1) → ℝ,
      M.mulVec u r₀ = u 0 - Real.exp sc.c * u r₀.succ := by
    intro u
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, ↓reduceIte,
      add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ]
    ring
  have hM_mulVec_ne : ∀ {i : Fin n}, i ≠ r₀ → ∀ u : Fin (n + 1) → ℝ,
      M.mulVec u i = u i.succ - u r₀.succ := by
    intro i hi u
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, hi, ↓reduceIte,
      add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ]
    ring
  have hlift_ne : ∀ {k : Fin n}, k ≠ r₀ → ∀ r : Fin n,
      liftAlpha sc.w k.succ r = if r = k then 1 else 0 := by
    intro k hk r
    have hk0 : k.val + 1 ≠ 0 := by omega
    have hk1 : k.val + 1 ≠ 1 := fun h => hk (Fin.ext (by dsimp only [r₀]; omega))
    have hiff : r.val + 1 = k.val + 1 ↔ r = k :=
      ⟨fun h => Fin.ext (by omega), fun h => h ▸ rfl⟩
    simp only [liftAlpha_apply, liftAlphaFun, Fin.val_succ, hk0, hk1, ↓reduceIte, hiff]
  have hmonom_0 : ∀ x : Fin n → ℝ, fewnomialMonom αd 0 x = 1 := fun x =>
    Finset.prod_eq_one fun r _ => by
      simp only [αd, d, liftMonom, Fin.cases_zero, Finsupp.coe_zero, Pi.zero_apply,
        Nat.cast_zero, Real.rpow_zero]
  have hmonom_j1 : ∀ x : Fin n → ℝ,
      fewnomialMonom αd r₀.succ.succ x =
        x r₀ * ∏ r ∈ Finset.univ.erase r₀, (x r) ^ K := by
    intro x
    unfold fewnomialMonom
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
    congr 1
    · simp only [αd, d, liftMonom, Fin.cases_succ, liftAlpha_apply, liftAlphaFun, r₀,
        Fin.val_succ, zero_add, one_ne_zero, ↓reduceIte, Nat.cast_one, Real.rpow_one]
    · refine Finset.prod_congr rfl fun r hr => ?_
      have hne : r.val ≠ 0 := fun h0 => Finset.ne_of_mem_erase hr (Fin.ext h0)
      simp only [αd, d, liftMonom, Fin.cases_succ, liftAlpha_apply, liftAlphaFun, r₀,
        Fin.val_succ, zero_add, one_ne_zero, hne, ↓reduceIte, Real.rpow_natCast, K]
  have hmonom_rest : ∀ {k : Fin n}, k ≠ r₀ → ∀ x : Fin n → ℝ,
      fewnomialMonom αd k.succ.succ x = x k := by
    intro k hk x
    refine (Finset.prod_eq_single k (fun r _ hrk => ?_)
      (fun hk_mem => (hk_mem (Finset.mem_univ k)).elim)).trans ?_
    · simp only [αd, d, liftMonom, Fin.cases_succ, hlift_ne hk, hrk, ↓reduceIte,
        Nat.cast_zero, Real.rpow_zero]
    · simp only [αd, d, liftMonom, Fin.cases_succ, hlift_ne hk, ↓reduceIte,
        Nat.cast_one, Real.rpow_one]
  have hlog_monom : ∀ {x : Fin n → ℝ}, (∀ r, 0 < x r) → ∀ j : Fin (n + 1),
      Real.log (fewnomialMonom αd j.succ x) =
        ∑ r : Fin n, (liftAlpha sc.w j r : ℝ) * Real.log (x r) := by
    intro x hx j
    have hm := fewnomialMonom_succ_eq αd j hx
    rw [hmonom_0 x, one_mul] at hm
    rw [hm, Real.log_exp]
    simp only [αd, d, liftMonom, Fin.cases_succ, Fin.cases_zero, Finsupp.coe_zero,
      Pi.zero_apply, Nat.cast_zero, sub_zero]
  have hmonom_alpha0_log : ∀ {x : Fin n → ℝ}, (∀ r, 0 < x r) →
      Real.log (fewnomialMonom αd (0 : Fin (n + 1)).succ x) =
        -∑ k : Fin n, (sc.w k.succ : ℝ) *
          Real.log (fewnomialMonom αd k.succ.succ x) := by
    intro x hx
    have hsum := sum_liftAlpha_mul_vec_eq_zero hn sc.w (sc.hw1 hn) (fun r => Real.log (x r))
    simp_rw [← hlog_monom hx] at hsum
    linarith
  have heval_P_succ : ∀ (x : Fin n → ℝ) (i : Fin n),
      eval x (P i) = c₀ i + M.mulVec (fun j => fewnomialMonom αd j.succ x) i := by
    intro x i
    rw [heval_P x i, Fin.sum_univ_succ, hmonom_0 x]
    simp only [Cmat, Fin.cases_zero, Fin.cases_succ, mul_one]
    rfl
  have heval_P0_explicit : ∀ x : Fin n → ℝ,
      eval x (P r₀) =
        fewnomialMonom αd (0 : Fin (n + 1)).succ x -
          Real.exp sc.c * fewnomialMonom αd r₀.succ.succ x -
          Real.exp sc.c * (sc.b 0 - sc.b r₀.succ) := fun x => by
    rw [heval_P_succ, hM_mulVec_r0]; simp only [c₀, ↓reduceIte]; ring
  have heval_Pr_explicit : ∀ {r : Fin n}, r ≠ r₀ → ∀ x : Fin n → ℝ,
      eval x (P r) =
        x r - fewnomialMonom αd r₀.succ.succ x - (sc.b r.succ - sc.b r₀.succ) := fun {r} hr x => by
    rw [heval_P_succ, hM_mulVec_ne hr, hmonom_rest hr]; simp only [c₀, hr, ↓reduceIte]; ring
  let xOf : ℝ → (Fin n → ℝ) := fun s r =>
    if r = r₀ then
      (sc.b r₀.succ + s) * (∏ r' ∈ Finset.univ.erase r₀, (sc.b r'.succ + s) ^ K)⁻¹
    else sc.b r.succ + s
  have hm_j1_iff : ∀ {x : Fin n → ℝ} {s : ℝ}, (∀ r, 0 < x r) →
      (∀ r, r ≠ r₀ → x r = sc.b r.succ + s) →
      (fewnomialMonom αd r₀.succ.succ x = sc.b r₀.succ + s ↔
        x r₀ = (sc.b r₀.succ + s) *
          (∏ r' ∈ Finset.univ.erase r₀, (sc.b r'.succ + s) ^ K)⁻¹) := by
    intro x s hx_pos htail
    have hprod_eq : (∏ r' ∈ Finset.univ.erase r₀, (x r') ^ K) =
        ∏ r' ∈ Finset.univ.erase r₀, (sc.b r'.succ + s) ^ K :=
      Finset.prod_congr rfl fun r' hr' => by rw [htail r' (Finset.ne_of_mem_erase hr')]
    have hprod_ne : (∏ r' ∈ Finset.univ.erase r₀, (sc.b r'.succ + s) ^ K) ≠ 0 :=
      hprod_eq ▸ ne_of_gt (Finset.prod_pos fun r' _ => pow_pos (hx_pos r') K)
    rw [hmonom_j1 x, hprod_eq]
    exact (eq_mul_inv_iff_mul_eq₀ hprod_ne).symm
  have hxOf_pos : ∀ {s : ℝ}, (∀ j : Fin (n + 1), 0 < sc.b j + s) →
      ∀ r : Fin n, 0 < xOf s r := by
    intro s hs_pos r
    dsimp only [xOf]
    split_ifs
    · exact mul_pos (hs_pos r₀.succ)
        (inv_pos.mpr (Finset.prod_pos fun r' _ => pow_pos (hs_pos r'.succ) K))
    · exact hs_pos r.succ
  have hxOf_monom_succ : ∀ {s : ℝ}, (∀ j : Fin (n + 1), 0 < sc.b j + s) →
      ∀ k : Fin n, fewnomialMonom αd k.succ.succ (xOf s) = sc.b k.succ + s := by
    intro s hs_pos k
    by_cases hk : k = r₀
    · subst hk
      exact (hm_j1_iff (hxOf_pos hs_pos) fun r hr => by simp only [xOf, hr, ↓reduceIte]).mpr
        (by simp only [xOf, ↓reduceIte])
    · rw [hmonom_rest hk]; simp only [xOf, hk, ↓reduceIte]
  have hm0_iff_phi : ∀ {x : Fin n → ℝ} {s : ℝ}, (∀ r, 0 < x r) → 0 < sc.b 0 + s →
      (∀ k : Fin n, fewnomialMonom αd k.succ.succ x = sc.b k.succ + s) →
      (fewnomialMonom αd (0 : Fin (n + 1)).succ x = Real.exp sc.c * (sc.b 0 + s) ↔
        sc.c + ∑ j : Fin (n + 1), (sc.w j : ℝ) * Real.log (sc.b j + s) = 0) := by
    intro x s hx_pos hb0_pos hmk
    have hlog := Real.log_injOn_pos.eq_iff
      (fewnomialMonom_pos αd (0 : Fin (n + 1)).succ hx_pos) (mul_pos (Real.exp_pos sc.c) hb0_pos)
    rw [← hlog, hmonom_alpha0_log hx_pos,
      Real.log_mul (Real.exp_ne_zero sc.c) (ne_of_gt hb0_pos), Real.log_exp,
      Fin.sum_univ_succ, sc.hw0, Int.cast_one, one_mul]
    simp_rw [hmk]
    constructor <;> intro h <;> linarith
  have hxOf_pos_zero : ∀ {s : ℝ}, s ∈ ZΦ →
      (∀ r : Fin n, 0 < xOf s r) ∧ (∀ i : Fin n, eval (xOf s) (P i) = 0) ∧
        fewnomialMonom αd r₀.succ.succ (xOf s) = sc.b r₀.succ + s := by
    intro s ⟨hs_pos, hs_phi⟩
    have hx_pos := hxOf_pos hs_pos
    have hmk := hxOf_monom_succ hs_pos
    have hm0 := (hm0_iff_phi hx_pos (hs_pos 0) hmk).mpr hs_phi
    refine ⟨hx_pos, fun i => ?_, hmk r₀⟩
    by_cases hi : i = r₀
    · subst hi; rw [heval_P0_explicit, hm0, hmk r₀]; ring
    · rw [heval_Pr_explicit hi, hmk r₀]; simp only [xOf, hi, ↓reduceIte]; ring
  let sOf : (Fin n → ℝ) → ℝ := fun x => fewnomialMonom αd r₀.succ.succ x - sc.b r₀.succ
  have hsOf_mem_and_eq : ∀ {x : Fin n → ℝ},
      (∀ r, 0 < x r) → (∀ i, eval x (P i) = 0) →
        sOf x ∈ ZΦ ∧ x = xOf (sOf x) ∧
          fewnomialMonom αd (0 : Fin (n + 1)).succ x = Real.exp sc.c * (sc.b 0 + sOf x) ∧
          ∀ k : Fin n, fewnomialMonom αd k.succ.succ x = sc.b k.succ + sOf x := by
    intro x hx_pos hx_zero
    let s := sOf x
    have hmj1 : fewnomialMonom αd r₀.succ.succ x = sc.b r₀.succ + s := by
      dsimp only [s, sOf]; ring
    have hxr_tail : ∀ r : Fin n, r ≠ r₀ → x r = sc.b r.succ + s := fun r hr => by
      have hz := hx_zero r
      rw [heval_Pr_explicit hr x, hmj1] at hz
      linarith
    have hx_eq : x = xOf s := by
      ext r
      by_cases hr : r = r₀
      · subst hr
        simp only [xOf, ↓reduceIte]
        exact (hm_j1_iff hx_pos hxr_tail).mp hmj1
      · rw [hxr_tail r hr]; simp only [xOf, hr, ↓reduceIte]
    have hm0 : fewnomialMonom αd (0 : Fin (n + 1)).succ x = Real.exp sc.c * (sc.b 0 + s) := by
      have hz0 := hx_zero r₀
      rw [heval_P0_explicit x, hmj1] at hz0
      linarith
    have hb0_pos : 0 < sc.b 0 + s := pos_of_mul_pos_right
      (hm0 ▸ fewnomialMonom_pos αd _ hx_pos) (le_of_lt (Real.exp_pos sc.c))
    have hs_pos : ∀ j : Fin (n + 1), 0 < sc.b j + s := fun j => by linarith [hb_ge_b0 j]
    have hmk : ∀ k : Fin n, fewnomialMonom αd k.succ.succ x = sc.b k.succ + s := fun k =>
      hx_eq.symm ▸ hxOf_monom_succ hs_pos k
    exact ⟨⟨hs_pos, (hm0_iff_phi hx_pos hb0_pos hmk).mp hm0⟩, hx_eq, hm0, hmk⟩
  have hnondeg_all : ∀ x : Fin n → ℝ,
      ((∀ r, 0 < x r) ∧ ∀ i, eval x (P i) = 0) → ((jacobianMatrix P).map (eval x)).det ≠ 0 := by
    rintro x ⟨hx_pos, hx_zero⟩
    rcases hsOf_mem_and_eq hx_pos hx_zero with ⟨hs_mem, _, hm0, hmk⟩
    let s := sOf x
    have hzero_few : ∀ i : Fin n, ∑ j : Fin (n + 2), Cmat i j * fewnomialMonom αd j x = 0 :=
      fun i => (heval_P x i).symm.trans (hx_zero i)
    rw [hjac_P hx_pos]
    refine (fewnomialJacMatrix_det_ne_zero_iff Cmat αd hx_pos hzero_few).mpr ?_
    let B : Matrix (Fin (n + 1)) (Fin n) ℝ := Matrix.of fun j r => αd j.succ r - αd 0 r
    let y : Fin (n + 1) → ℝ := fun j => Real.exp (B.mulVec (fun r => Real.log (x r)) j)
    have hM_eq : (Matrix.of fun i (j : Fin (n + 1)) => Cmat i j.succ) = M := by
      ext i j; simp only [Matrix.of_apply, Cmat, Fin.cases_succ]
    rw [hM_eq]
    change (M * Matrix.diagonal y * B).det ≠ 0
    have hB_entry : ∀ j r, B j r = (liftAlpha sc.w j r : ℝ) := fun j r => by
      simp only [B, Matrix.of_apply, αd, d, liftMonom, Fin.cases_succ, Fin.cases_zero,
        Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, sub_zero]
    have hy_eq : ∀ j : Fin (n + 1), y j = fewnomialMonom αd j.succ x := fun j => by
      have hm := fewnomialMonom_succ_eq αd j hx_pos
      rw [hmonom_0 x, one_mul] at hm
      exact hm.symm
    have hy0 : y 0 = Real.exp sc.c * (sc.b 0 + s) := (hy_eq 0).trans hm0
    have hy_succ : ∀ k : Fin n, y k.succ = sc.b k.succ + s := fun k => (hy_eq k.succ).trans (hmk k)
    refine isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.mulVec_injective_iff_isUnit.mp fun v₁ v₂ hv => sub_eq_zero.mp ?_))
    have hv_sub : (M * Matrix.diagonal y * B).mulVec (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, sub_eq_zero]; exact hv
    generalize v₁ - v₂ = v at hv_sub
    let z : Fin (n + 1) → ℝ := B.mulVec v
    let u : Fin (n + 1) → ℝ := fun j => y j * z j
    have hMu : M.mulVec u = 0 := by
      have hu_eq : u = (Matrix.diagonal y).mulVec z := by
        ext j; exact (Matrix.mulVec_diagonal y z j).symm
      rw [hu_eq]
      simpa only [z, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hv_sub
    have hz_eq : ∀ j : Fin (n + 1), z j = u r₀.succ / (sc.b j + s) := by
      intro j
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
      · have h0 := congr_fun hMu r₀
        rw [hM_mulVec_r0, Pi.zero_apply] at h0
        have hu0 : u 0 = Real.exp sc.c * (z 0 * (sc.b 0 + s)) := by
          dsimp only [u]; rw [hy0]; ring
        have hmul : Real.exp sc.c * (z 0 * (sc.b 0 + s)) = Real.exp sc.c * u r₀.succ := by
          linarith
        exact (eq_div_iff (ne_of_gt (hs_mem.1 0))).mpr
          (mul_left_cancel₀ (Real.exp_ne_zero sc.c) hmul)
      · by_cases hk : k = r₀
        · subst hk
          exact (eq_div_iff (ne_of_gt (hs_mem.1 r₀.succ))).mpr
            (by dsimp only [u]; rw [hy_succ r₀, mul_comm])
        · have hk_row := congr_fun hMu k
          rw [hM_mulVec_ne hk, Pi.zero_apply] at hk_row
          exact (eq_div_iff (ne_of_gt (hs_mem.1 k.succ))).mpr
            (by dsimp only [u]; rw [← hy_succ k]; linarith)
    have hrel_z : z 0 + ∑ k : Fin n, (sc.w k.succ : ℝ) * z k.succ = 0 := by
      simpa only [z, Matrix.mulVec, dotProduct, hB_entry] using
        sum_liftAlpha_mul_vec_eq_zero hn sc.w (sc.hw1 hn) v
    have hu_prod : u r₀.succ * (∑ j : Fin (n + 1), (sc.w j : ℝ) / (sc.b j + s)) = 0 := by
      rw [Fin.sum_univ_succ, sc.hw0, Int.cast_one, mul_add, mul_one_div, Finset.mul_sum]
      simp_rw [hz_eq] at hrel_z
      convert hrel_z using 1
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hu_r0 : u r₀.succ = 0 := (mul_eq_zero.mp hu_prod).resolve_right (hZΦ_simple s hs_mem)
    have hz_zero : ∀ j : Fin (n + 1), z j = 0 := fun j => by
      rw [hz_eq j, hu_r0, zero_div]
    have hv_ne : ∀ {k : Fin n}, k ≠ r₀ → v k = 0 := fun {k} hk => by
      have hzk := hz_zero k.succ
      simp only [z, Matrix.mulVec, dotProduct, hB_entry, hlift_ne hk, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hzk
      exact hzk
    have hv_r0 : v r₀ = 0 := by
      have hzr0 := hz_zero r₀.succ
      simp only [z, Matrix.mulVec, dotProduct, hB_entry] at hzr0
      rw [Finset.sum_eq_single r₀ (fun r _ hr => by rw [hv_ne hr, mul_zero])
        (fun h => (h (Finset.mem_univ r₀)).elim)] at hzr0
      have hb1 : (liftAlpha sc.w r₀.succ r₀ : ℝ) = 1 := by
        simp only [liftAlpha_apply, liftAlphaFun, r₀, Fin.val_succ, zero_add, one_ne_zero,
          ↓reduceIte, Nat.cast_one]
      rw [hb1, one_mul] at hzr0
      exact hzr0
    ext r
    by_cases hr : r = r₀
    · exact hr ▸ hv_r0
    · exact hv_ne hr
  refine ⟨P, S, hsupp, hS_card, ?_⟩
  intro Z
  let eZ : Z ≃ ZΦ :=
    { toFun := fun x => ⟨sOf x.val, (hsOf_mem_and_eq x.property.1 x.property.2.1).1⟩
      invFun := fun s =>
        have hx := hxOf_pos_zero s.property
        ⟨xOf s.val, hx.1, hx.2.1, hnondeg_all (xOf s.val) ⟨hx.1, hx.2.1⟩⟩
      left_inv := fun x => Subtype.ext (hsOf_mem_and_eq x.property.1 x.property.2.1).2.1.symm
      right_inv := fun s => Subtype.ext (by
        have hmj1 := (hxOf_pos_zero s.property).2.2
        dsimp only [sOf]; linarith) }
  have : Finite Z := @Finite.of_equiv _ _ hZΦ_fin eZ.symm
  have hZ_ncard : Z.ncard = n + 1 := by
    rw [Set.ncard_def Z]
    rw [Set.ncard_def ZΦ] at hZΦ_ncard
    exact (Nat.card_congr eZ).trans hZΦ_ncard
  exact ⟨Set.toFinite Z, hZ_ncard, hnondeg_all⟩


private lemma finite_ncard_subset_le {α : Type*} {s t : Set α} {k : ℕ}
    (hsub : s ⊆ t) (ht : t.Finite ∧ t.ncard ≤ k) : s.Finite ∧ s.ncard ≤ k := by
  rcases ht with ⟨htf, htc⟩
  exact ⟨htf.subset hsub, (Set.ncard_le_ncard hsub htf).trans htc⟩

private lemma finite_ncard_union_le {α : Type*} {s t : Set α} {a b : ℕ}
    (hs : s.Finite ∧ s.ncard ≤ a) (ht : t.Finite ∧ t.ncard ≤ b) :
    (s ∪ t).Finite ∧ (s ∪ t).ncard ≤ a + b := by
  rcases hs with ⟨hsf, hsc⟩
  rcases ht with ⟨htf, htc⟩
  exact ⟨hsf.union htf, (Set.ncard_union_le s t).trans (Nat.add_le_add hsc htc)⟩

private lemma finite_ncard_of_injOn {α β : Type*} {s : Set α} {t : Set β} {k : ℕ}
    (f : α → β) (hmap : ∀ x ∈ s, f x ∈ t) (hinj : Set.InjOn f s)
    (ht : t.Finite ∧ t.ncard ≤ k) : s.Finite ∧ s.ncard ≤ k := by
  rcases ht with ⟨htf, htc⟩
  have hsf : s.Finite :=
    htf.finite_of_encard_le (Set.encard_le_encard_of_injOn hmap hinj)
  exact ⟨hsf, (Set.ncard_le_ncard_of_injOn f hmap hinj htf).trans htc⟩

private lemma exists_deriv_zero_between {I : Set ℝ} {f f' : ℝ → ℝ}
    (hconv : ∀ u ∈ I, ∀ v ∈ I, u ≤ v → Set.Icc u v ⊆ I)
    (hderiv : ∀ x ∈ I, HasDerivAt f (f' x) x)
    {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (huv : u < v) (hfu : f u = 0) (hfv : f v = 0) :
    ∃ ξ ∈ I, u < ξ ∧ ξ < v ∧ f' ξ = 0 := by
  have hsub : Set.Icc u v ⊆ I := hconv u hu v hv huv.le
  have hcont : ContinuousOn f (Set.Icc u v) := fun x hx =>
    (hderiv x (hsub hx)).continuousAt.continuousWithinAt
  obtain ⟨ξ, ⟨huξ, hξv⟩, hξ0⟩ :=
    exists_hasDerivAt_eq_zero huv hcont (hfu.trans hfv.symm) fun x ⟨hx1, hx2⟩ =>
      hderiv x (hsub ⟨hx1.le, hx2.le⟩)
  exact ⟨ξ, hsub ⟨huξ.le, hξv.le⟩, huξ, hξv, hξ0⟩

private lemma rolle_zeros_le_succ {k : ℕ} {I : Set ℝ} {f f' : ℝ → ℝ}
    (hconv : ∀ u ∈ I, ∀ v ∈ I, u ≤ v → Set.Icc u v ⊆ I)
    (hderiv : ∀ x ∈ I, HasDerivAt f (f' x) x)
    (hbd : {x ∈ I | f' x = 0}.Finite ∧ {x ∈ I | f' x = 0}.ncard ≤ k) :
    {x ∈ I | f x = 0}.Finite ∧ {x ∈ I | f x = 0}.ncard ≤ k + 1 := by
  induction k generalizing I with
  | zero =>
    rcases hbd with ⟨hdf, hdc⟩
    have hempty : {x ∈ I | f' x = 0} = ∅ :=
      (Set.ncard_eq_zero hdf).mp (Nat.eq_zero_of_le_zero hdc)
    refine finite_and_ncard_le_of_forall_finset_card_le fun F hF => Finset.card_le_one.mpr ?_
    intro a ha b hb
    by_contra hab
    rcases hF ha with ⟨haI, hfa⟩
    rcases hF hb with ⟨hbI, hfb⟩
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · obtain ⟨ξ, hξI, _, _, hξ0⟩ :=
        exists_deriv_zero_between hconv hderiv haI hbI hlt hfa hfb
      have hmem : ξ ∈ ({x ∈ I | f' x = 0} : Set ℝ) := ⟨hξI, hξ0⟩
      rw [hempty] at hmem
      exact hmem
    · obtain ⟨ξ, hξI, _, _, hξ0⟩ :=
        exists_deriv_zero_between hconv hderiv hbI haI hlt hfb hfa
      have hmem : ξ ∈ ({x ∈ I | f' x = 0} : Set ℝ) := ⟨hξI, hξ0⟩
      rw [hempty] at hmem
      exact hmem
  | succ k ih =>
    rcases hbd with ⟨hdf, hdc⟩
    refine finite_and_ncard_le_of_forall_finset_card_le fun F hF => ?_
    by_cases hcard : F.card ≤ 1
    · omega
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    let m := F.min' hFne
    have hm : m ∈ F := F.min'_mem hFne
    let F' := F.erase m
    have hF'card : F'.card + 1 = F.card := Finset.card_erase_add_one hm
    have hF'ne : F'.Nonempty := Finset.card_pos.mp (by omega)
    let m₂ := F'.min' hF'ne
    have hm₂' : m₂ ∈ F' := F'.min'_mem hF'ne
    have hm₂ : m₂ ∈ F := Finset.mem_of_mem_erase hm₂'
    have hlt_m : m < m₂ :=
      lt_of_le_of_ne (F.min'_le m₂ hm₂) (Finset.ne_of_mem_erase hm₂').symm
    rcases hF hm with ⟨hmI, hfm⟩
    rcases hF hm₂ with ⟨hm₂I, hfm₂⟩
    obtain ⟨ξ, hξI, _, hξm₂, hξ0⟩ :=
      exists_deriv_zero_between hconv hderiv hmI hm₂I hlt_m hfm hfm₂
    let I' : Set ℝ := {x ∈ I | ξ < x}
    have hconv' : ∀ u ∈ I', ∀ v ∈ I', u ≤ v → Set.Icc u v ⊆ I' := by
      rintro u ⟨huI, huξ⟩ v ⟨hvI, _⟩ huv z ⟨huz, hzv⟩
      exact ⟨hconv u huI v hvI huv ⟨huz, hzv⟩, lt_of_lt_of_le huξ huz⟩
    have hderiv' : ∀ x ∈ I', HasDerivAt f (f' x) x := fun x hx => by
      rcases hx with ⟨hxI, _⟩
      exact hderiv x hxI
    have hsub_d : {x ∈ I' | f' x = 0} ⊆ {x ∈ I | f' x = 0} \ {ξ} := by
      rintro x ⟨⟨hxI, hxξ⟩, hx0⟩
      exact ⟨⟨hxI, hx0⟩, Set.mem_singleton_iff.not.mpr (ne_of_gt hxξ)⟩
    have hsdiff_eq : ({x ∈ I | f' x = 0} \ {ξ}).ncard + 1 = {x ∈ I | f' x = 0}.ncard :=
      Set.ncard_sdiff_singleton_add_one ⟨hξI, hξ0⟩ hdf
    have hbd' : {x ∈ I' | f' x = 0}.Finite ∧ {x ∈ I' | f' x = 0}.ncard ≤ k :=
      finite_ncard_subset_le hsub_d ⟨hdf.sdiff, by omega⟩
    rcases ih hconv' hderiv' hbd' with ⟨hZ'f, hZ'c⟩
    have hF'sub : (F' : Set ℝ) ⊆ {x ∈ I' | f x = 0} := by
      intro x hx
      have hxF' : x ∈ F' := Finset.mem_coe.mp hx
      rcases hF (Finset.mem_of_mem_erase hxF') with ⟨hxI, hfx⟩
      exact ⟨⟨hxI, lt_of_lt_of_le hξm₂ (F'.min'_le x hxF')⟩, hfx⟩
    have hle' : F'.card ≤ {x ∈ I' | f x = 0}.ncard := by
      rw [← Set.ncard_coe_finset F']
      exact Set.ncard_le_ncard hF'sub hZ'f
    omega

private lemma ioo_conv (a b : ℝ) :
    ∀ u ∈ Set.Ioo a b, ∀ v ∈ Set.Ioo a b, u ≤ v → Set.Icc u v ⊆ Set.Ioo a b := by
  rintro u ⟨hau, _⟩ v ⟨_, hvb⟩ _ z ⟨huz, hzv⟩
  exact ⟨lt_of_lt_of_le hau huz, lt_of_le_of_lt hzv hvb⟩

private lemma finite_ncard_affine_zeros_le {α β : ℝ} (h : α ≠ 0 ∨ β ≠ 0) :
    {x : ℝ | α - β * x = 0}.Finite ∧ {x : ℝ | α - β * x = 0}.ncard ≤ 1 := by
  rcases eq_or_ne β 0 with rfl | hβ
  · have hα : α ≠ 0 := h.resolve_right (not_not.mpr rfl)
    have hemp : {x : ℝ | α - 0 * x = 0} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, zero_mul, sub_zero]
      exact hα
    rw [hemp]
    exact ⟨Set.finite_empty, by simp⟩
  · refine finite_ncard_subset_le (t := {α / β}) ?_ ⟨Set.finite_singleton _, by simp⟩
    intro x hx
    rw [Set.mem_ofPred_eq] at hx
    rw [Set.mem_singleton_iff]
    exact eq_div_of_mul_eq hβ (by linarith)

private lemma hasDerivAt_betaTerm (p q : ℝ) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    HasDerivAt (fun t : ℝ => t ^ p * (1 - t) ^ q)
      (w ^ (p - 1) * (1 - w) ^ (q - 1) * (p - (p + q) * w)) w := by
  have h1w : 0 < 1 - w := sub_pos.mpr hw1
  have hd1 : HasDerivAt (fun t : ℝ => t ^ p) (p * w ^ (p - 1)) w :=
    Real.hasDerivAt_rpow_const (Or.inl hw0.ne')
  have hd_sub : HasDerivAt (fun t : ℝ => 1 - t) (-1) w := by
    convert (hasDerivAt_const w (1 : ℝ)).fun_sub (hasDerivAt_id' w) using 1
    ring
  have hd2 : HasDerivAt (fun t : ℝ => (1 - t) ^ q) ((-1) * q * (1 - w) ^ (q - 1)) w :=
    hd_sub.rpow_const (Or.inl h1w.ne')
  convert hd1.fun_mul hd2 using 1
  have hw_eq : w ^ p = w ^ (p - 1) * w := by
    rw [← Real.rpow_add_one hw0.ne' (p - 1), sub_add_cancel]
  have h1w_eq : (1 - w) ^ q = (1 - w) ^ (q - 1) * (1 - w) := by
    rw [← Real.rpow_add_one h1w.ne' (q - 1), sub_add_cancel]
  rw [hw_eq, h1w_eq]
  ring

private lemma ncard_zeros_betaBinomial_active_le (A B p q : ℝ) (hB : B ≠ 0)
    (hpq : p ≠ 0 ∨ q ≠ 0) :
    let Z := {w ∈ Set.Ioo (0 : ℝ) 1 | A + B * w ^ p * (1 - w) ^ q = 0}
    Z.Finite ∧ Z.ncard ≤ 2 := by
  let g := fun w : ℝ => A + B * w ^ p * (1 - w) ^ q
  let g' := fun w : ℝ => B * (w ^ (p - 1) * (1 - w) ^ (q - 1) * (p - (p + q) * w))
  have hderiv : ∀ w ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' w) w := by
    rintro w ⟨hw0, hw1⟩
    have hd := ((hasDerivAt_betaTerm p q hw0 hw1).const_mul B).const_add A
    convert hd using 1
    ext t
    dsimp only [g]
    ring
  have hp_or_s : p ≠ 0 ∨ p + q ≠ 0 := by
    by_contra! h0
    rcases hpq with hp | hq
    · exact hp h0.1
    · exact hq (by linarith [h0.1, h0.2])
  have hd_sub : {w ∈ Set.Ioo (0 : ℝ) 1 | g' w = 0} ⊆ {w : ℝ | p - (p + q) * w = 0} := by
    rintro w ⟨⟨hw0, hw1⟩, hgw⟩
    rw [Set.mem_ofPred_eq]
    dsimp only [g'] at hgw
    have hw_pos : 0 < w ^ (p - 1) := Real.rpow_pos_of_pos hw0 _
    have h1w_pos : 0 < (1 - w) ^ (q - 1) := Real.rpow_pos_of_pos (sub_pos.mpr hw1) _
    rcases mul_eq_zero.mp hgw with hB0 | hrest
    · exact absurd hB0 hB
    rcases mul_eq_zero.mp hrest with hpow | hlin
    · exact absurd hpow (mul_pos hw_pos h1w_pos).ne'
    · exact hlin
  exact rolle_zeros_le_succ (ioo_conv 0 1) hderiv
    (finite_ncard_subset_le hd_sub (finite_ncard_affine_zeros_le hp_or_s))

private lemma ncard_zeros_betaTwoTerms_le (c₀ p₀ q₀ c₁ p₁ q₁ : ℝ)
    (hne : ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 ∧
      c₀ * w₀ ^ p₀ * (1 - w₀) ^ q₀ + c₁ * w₀ ^ p₁ * (1 - w₀) ^ q₁ ≠ 0) :
    let Z := {w : ℝ | 0 < w ∧ w < 1 ∧
      c₀ * w ^ p₀ * (1 - w) ^ q₀ + c₁ * w ^ p₁ * (1 - w) ^ q₁ = 0}
    Z.Finite ∧ Z.ncard ≤ 2 := by
  let p := p₁ - p₀
  let q := q₁ - q₀
  have hiff : ∀ w : ℝ, 0 < w → w < 1 →
      (c₀ * w ^ p₀ * (1 - w) ^ q₀ + c₁ * w ^ p₁ * (1 - w) ^ q₁ = 0 ↔
        c₀ + c₁ * w ^ p * (1 - w) ^ q = 0) := by
    intro w hw0 hw1
    have h1w : 0 < 1 - w := sub_pos.mpr hw1
    have hfac : c₀ * w ^ p₀ * (1 - w) ^ q₀ + c₁ * w ^ p₁ * (1 - w) ^ q₁ =
        w ^ p₀ * (1 - w) ^ q₀ * (c₀ + c₁ * w ^ p * (1 - w) ^ q) := by
      have hp_eq : w ^ p₀ * w ^ p = w ^ p₁ := by
        rw [← Real.rpow_add hw0, add_sub_cancel]
      have hq_eq : (1 - w) ^ q₀ * (1 - w) ^ q = (1 - w) ^ q₁ := by
        rw [← Real.rpow_add h1w, add_sub_cancel]
      calc
        c₀ * w ^ p₀ * (1 - w) ^ q₀ + c₁ * w ^ p₁ * (1 - w) ^ q₁
            = c₀ * w ^ p₀ * (1 - w) ^ q₀ +
              c₁ * (w ^ p₀ * w ^ p) * ((1 - w) ^ q₀ * (1 - w) ^ q) := by rw [hp_eq, hq_eq]
        _ = w ^ p₀ * (1 - w) ^ q₀ * (c₀ + c₁ * w ^ p * (1 - w) ^ q) := by ring
    rw [hfac, mul_eq_zero]
    have hpos : 0 < w ^ p₀ * (1 - w) ^ q₀ :=
      mul_pos (Real.rpow_pos_of_pos hw0 _) (Real.rpow_pos_of_pos h1w _)
    exact ⟨fun h => h.resolve_left hpos.ne', Or.inr⟩
  by_cases hactive : c₁ ≠ 0 ∧ (p ≠ 0 ∨ q ≠ 0)
  · rcases hactive with ⟨hc₁, hpq⟩
    refine finite_ncard_subset_le ?_ (ncard_zeros_betaBinomial_active_le c₀ c₁ p q hc₁ hpq)
    rintro w ⟨hw0, hw1, hz⟩
    exact ⟨⟨hw0, hw1⟩, (hiff w hw0 hw1).mp hz⟩
  · obtain ⟨w₀, hw₀0, hw₀1, hw₀ne⟩ := hne
    have hne' : c₀ + c₁ * w₀ ^ p * (1 - w₀) ^ q ≠ 0 :=
      mt (hiff w₀ hw₀0 hw₀1).mpr hw₀ne
    have hempty : {w : ℝ | 0 < w ∧ w < 1 ∧
        c₀ * w ^ p₀ * (1 - w) ^ q₀ + c₁ * w ^ p₁ * (1 - w) ^ q₁ = 0} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hw0 hw1 hz
      have hz' := (hiff w hw0 hw1).mp hz
      by_cases hc₁ : c₁ = 0
      · simp only [hc₁, zero_mul, add_zero] at hz' hne'
        exact hne' hz'
      · have hpq : p = 0 ∧ q = 0 := by tauto
        rcases hpq with ⟨hp0, hq0⟩
        simp only [hp0, hq0, Real.rpow_zero, mul_one] at hz' hne'
        exact hne' hz'
    rw [hempty]
    exact ⟨Set.finite_empty, by simp⟩

private lemma exists_perm_fin3_mono (d : Fin 3 → ℝ) :
    ∃ σ : Equiv.Perm (Fin 3), d (σ 0) ≤ d (σ 1) ∧ d (σ 1) ≤ d (σ 2) := by
  rcases le_total (d 0) (d 1) with h01 | h10
  · rcases le_total (d 1) (d 2) with h12 | h21
    · exact ⟨1, h01, h12⟩
    · rcases le_total (d 0) (d 2) with h02 | h20
      · refine ⟨Equiv.swap 1 2, ?_, ?_⟩
        · have he0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
          have he1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
          rw [he0, he1]; exact h02
        · have he1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
          have he2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
          rw [he1, he2]; exact h21
      · let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
        refine ⟨σ₁, ?_, ?_⟩
        · have he0 : σ₁ 0 = 2 := by decide
          have he1 : σ₁ 1 = 0 := by decide
          rw [he0, he1]; exact h20
        · have he1 : σ₁ 1 = 0 := by decide
          have he2 : σ₁ 2 = 1 := by decide
          rw [he1, he2]; exact h01
  · rcases le_total (d 0) (d 2) with h02 | h20
    · refine ⟨Equiv.swap 0 1, ?_, ?_⟩
      · have he0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
        have he1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
        rw [he0, he1]; exact h10
      · have he1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
        have he2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
        rw [he1, he2]; exact h02
    · rcases le_total (d 1) (d 2) with h12 | h21
      · let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
        refine ⟨σ₂, ?_, ?_⟩
        · have he0 : σ₂ 0 = 1 := by decide
          have he1 : σ₂ 1 = 2 := by decide
          rw [he0, he1]; exact h12
        · have he1 : σ₂ 1 = 2 := by decide
          have he2 : σ₂ 2 = 0 := by decide
          rw [he1, he2]; exact h20
      · refine ⟨Equiv.swap 0 2, ?_, ?_⟩
        · have he0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
          have he1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
          rw [he0, he1]; exact h21
        · have he1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
          have he2 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
          rw [he1, he2]; exact h10

private lemma finite_ncard_poly_roots_le (P : Polynomial ℝ) (hP : P ≠ 0) :
    {w : ℝ | P.eval w = 0}.Finite ∧ {w : ℝ | P.eval w = 0}.ncard ≤ P.natDegree := by
  classical
  have heq : {w : ℝ | P.eval w = 0} = (P.roots.toFinset : Set ℝ) := by
    ext w
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots hP, Polynomial.IsRoot.def]
  rw [heq]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)

private lemma affine_mul_pos_of_no_root {α β u v : ℝ} (huv : u ≤ v)
    (hno : ∀ t ∈ Set.Icc u v, α - β * t ≠ 0) :
    0 < (α - β * u) * (α - β * v) := by
  by_contra! hle
  have hLu : α - β * u ≠ 0 := hno u ⟨le_rfl, huv⟩
  have hLv : α - β * v ≠ 0 := hno v ⟨huv, le_rfl⟩
  have hlt : (α - β * u) * (α - β * v) < 0 := lt_of_le_of_ne hle (mul_ne_zero hLu hLv)
  let Lu := α - β * u
  let Lv := α - β * v
  have hdiff : Lu - Lv ≠ 0 := by
    intro heq
    have heq' : Lu = Lv := sub_eq_zero.mp heq
    have hlt' : Lu * Lv < 0 := hlt
    rw [heq'] at hlt'
    nlinarith [sq_nonneg Lv]
  let c := (v * Lu - u * Lv) / (Lu - Lv)
  have hden_pos : 0 < (Lu - Lv) ^ 2 := sq_pos_of_ne_zero hdiff
  have hc_sub_u : (c - u) * (Lu - Lv) = (v - u) * Lu := by
    dsimp only [c]
    field_simp [hdiff]
    ring
  have hv_sub_c : (v - c) * (Lu - Lv) = (v - u) * (-Lv) := by
    dsimp only [c]
    field_simp [hdiff]
    ring
  have huc : u ≤ c := by
    have h1 : 0 ≤ (c - u) * (Lu - Lv) ^ 2 := by
      have h2 : (c - u) * (Lu - Lv) ^ 2 = (v - u) * (Lu ^ 2 - Lu * Lv) := by
        calc
          (c - u) * (Lu - Lv) ^ 2 = ((c - u) * (Lu - Lv)) * (Lu - Lv) := by ring
          _ = (v - u) * Lu * (Lu - Lv) := by rw [hc_sub_u]
          _ = (v - u) * (Lu ^ 2 - Lu * Lv) := by ring
      rw [h2]
      exact mul_nonneg (sub_nonneg.mpr huv) (by nlinarith [sq_nonneg Lu, hlt])
    nlinarith
  have hcv : c ≤ v := by
    have h1 : 0 ≤ (v - c) * (Lu - Lv) ^ 2 := by
      have h2 : (v - c) * (Lu - Lv) ^ 2 = (v - u) * (Lv ^ 2 - Lu * Lv) := by
        calc
          (v - c) * (Lu - Lv) ^ 2 = ((v - c) * (Lu - Lv)) * (Lu - Lv) := by ring
          _ = (v - u) * (-Lv) * (Lu - Lv) := by rw [hv_sub_c]
          _ = (v - u) * (Lv ^ 2 - Lu * Lv) := by ring
      rw [h2]
      exact mul_nonneg (sub_nonneg.mpr huv) (by nlinarith [sq_nonneg Lv, hlt])
    nlinarith
  have hroot : (α - β * c) * (Lu - Lv) = 0 := by
    dsimp only [c]
    field_simp [hdiff]
    dsimp only [Lu, Lv]
    ring
  exact hno c ⟨huc, hcv⟩ ((mul_eq_zero.mp hroot).resolve_right hdiff)

private lemma cubic_eval_zero_classification {p₁ q₁ p₂ q₂ : ℝ}
    (hs₁ : p₁ + q₁ ≤ 0) (hs₂ : 0 ≤ p₂ + q₂)
    (hΔ : p₂ * q₁ - p₁ * q₂ ≠ 0)
    (hq0 : ((p₂ - p₁) - (p₂ + q₂ - (p₁ + q₁)) * 0) * (p₁ - (p₁ + q₁) * 0) *
      (p₂ - (p₂ + q₂) * 0) + (p₂ * q₁ - p₁ * q₂) * 0 * (1 - 0) = 0)
    (hq1 : ((p₂ - p₁) - (p₂ + q₂ - (p₁ + q₁)) * 1) * (p₁ - (p₁ + q₁) * 1) *
      (p₂ - (p₂ + q₂) * 1) + (p₂ * q₁ - p₁ * q₂) * 1 * (1 - 1) = 0)
    (hqm1 : ((p₂ - p₁) - (p₂ + q₂ - (p₁ + q₁)) * (-1)) * (p₁ - (p₁ + q₁) * (-1)) *
      (p₂ - (p₂ + q₂) * (-1)) + (p₂ * q₁ - p₁ * q₂) * (-1) * (1 - (-1)) = 0)
    (hq2 : ((p₂ - p₁) - (p₂ + q₂ - (p₁ + q₁)) * 2) * (p₁ - (p₁ + q₁) * 2) *
      (p₂ - (p₂ + q₂) * 2) + (p₂ * q₁ - p₁ * q₂) * 2 * (1 - 2) = 0) :
    (p₁ = 0 ∧ q₁ = -1 ∧ p₂ = 1 ∧ q₂ = -1) ∨
      (p₁ = -1 ∧ q₁ = 0 ∧ p₂ = -1 ∧ q₂ = 1) := by
  have hp_cases : p₂ = p₁ ∨ p₁ = 0 ∨ p₂ = 0 := by
    have h0' : (p₂ - p₁) * p₁ * p₂ = 0 := by linarith
    rcases mul_eq_zero.mp h0' with h12 | hp2
    · rcases mul_eq_zero.mp h12 with hdiff | hp1
      · exact Or.inl (sub_eq_zero.mp hdiff)
      · exact Or.inr (Or.inl hp1)
    · exact Or.inr (Or.inr hp2)
  have hq_cases : q₂ = q₁ ∨ q₁ = 0 ∨ q₂ = 0 := by
    have h1' : (q₂ - q₁) * q₁ * q₂ = 0 := by linarith
    rcases mul_eq_zero.mp h1' with h12 | hq2'
    · rcases mul_eq_zero.mp h12 with hdiff | hq1'
      · exact Or.inl (sub_eq_zero.mp hdiff)
      · exact Or.inr (Or.inl hq1')
    · exact Or.inr (Or.inr hq2')
  rcases hp_cases with rfl | rfl | rfl <;> rcases hq_cases with rfl | rfl | rfl
  · exact absurd (by ring : p₂ * q₂ - p₂ * q₂ = 0) hΔ
  · -- p₁ = p₂, q₁ = 0
    have hp : p₂ ≠ 0 := fun h => hΔ (by rw [h]; ring)
    have hq : q₂ ≠ 0 := fun h => hΔ (by rw [h]; ring)
    have eq1 : p₂ * q₂ * (q₂ - 1 + (p₂ + q₂)) = 0 := by linarith
    have eq2 : p₂ * q₂ * (q₂ - 1 - 2 * (p₂ + q₂)) = 0 := by linarith
    have hlin1 : q₂ - 1 + (p₂ + q₂) = 0 := (mul_eq_zero.mp eq1).resolve_left (mul_ne_zero hp hq)
    have hlin2 : q₂ - 1 - 2 * (p₂ + q₂) = 0 :=
      (mul_eq_zero.mp eq2).resolve_left (mul_ne_zero hp hq)
    exact Or.inr ⟨by linarith, rfl, by linarith, by linarith⟩
  · -- p₁ = p₂, q₂ = 0
    have hp : p₂ ≠ 0 := fun h => hΔ (by rw [h]; ring)
    have hq : q₁ ≠ 0 := fun h => hΔ (by rw [h]; ring)
    have eq1 : p₂ * q₁ * (1 - q₁ - (p₂ + q₁)) = 0 := by linarith
    have eq2 : p₂ * q₁ * (1 - q₁ + 2 * (p₂ + q₁)) = 0 := by linarith
    have hlin1 : 1 - q₁ - (p₂ + q₁) = 0 := (mul_eq_zero.mp eq1).resolve_left (mul_ne_zero hp hq)
    have hlin2 : 1 - q₁ + 2 * (p₂ + q₁) = 0 :=
      (mul_eq_zero.mp eq2).resolve_left (mul_ne_zero hp hq)
    linarith
  · -- p₁ = 0, q₂ = q₁
    have hp : p₂ ≠ 0 := fun h => hΔ (by rw [h]; ring)
    have hq : q₂ ≠ 0 := fun h => hΔ (by rw [h]; ring)
    have eq1 : p₂ * q₂ * (p₂ - 1 + (p₂ + q₂)) = 0 := by linarith
    have eq2 : p₂ * q₂ * (p₂ - 1 - 2 * (p₂ + q₂)) = 0 := by linarith
    have hlin1 : p₂ - 1 + (p₂ + q₂) = 0 := (mul_eq_zero.mp eq1).resolve_left (mul_ne_zero hp hq)
    have hlin2 : p₂ - 1 - 2 * (p₂ + q₂) = 0 :=
      (mul_eq_zero.mp eq2).resolve_left (mul_ne_zero hp hq)
    exact Or.inl ⟨rfl, by linarith, by linarith, by linarith⟩
  · exact absurd (by ring : p₂ * 0 - 0 * q₂ = 0) hΔ
  · -- p₁ = 0, q₂ = 0
    have hp : p₂ ≠ 0 := fun h => hΔ (by rw [h]; ring)
    have hq : q₁ ≠ 0 := fun h => hΔ (by rw [h]; ring)
    have eq1 : p₂ * q₁ * (2 * p₂ - q₁ - 1) = 0 := by linarith
    have eq2 : p₂ * q₁ * (2 * q₁ - p₂ - 1) = 0 := by linarith
    have hlin1 : 2 * p₂ - q₁ - 1 = 0 := (mul_eq_zero.mp eq1).resolve_left (mul_ne_zero hp hq)
    have hlin2 : 2 * q₁ - p₂ - 1 = 0 := (mul_eq_zero.mp eq2).resolve_left (mul_ne_zero hp hq)
    linarith
  · -- p₂ = 0, q₂ = q₁
    have hp : p₁ ≠ 0 := fun h => hΔ (by rw [h]; ring)
    have hq : q₂ ≠ 0 := fun h => hΔ (by rw [h]; ring)
    have eq1 : p₁ * q₂ * (1 - p₁ - (p₁ + q₂)) = 0 := by linarith
    have eq2 : p₁ * q₂ * (1 - p₁ + 2 * (p₁ + q₂)) = 0 := by linarith
    have hlin1 : 1 - p₁ - (p₁ + q₂) = 0 := (mul_eq_zero.mp eq1).resolve_left (mul_ne_zero hp hq)
    have hlin2 : 1 - p₁ + 2 * (p₁ + q₂) = 0 :=
      (mul_eq_zero.mp eq2).resolve_left (mul_ne_zero hp hq)
    linarith
  · -- p₂ = 0, q₁ = 0
    have hp : p₁ ≠ 0 := fun h => hΔ (by rw [h]; ring)
    have hq : q₂ ≠ 0 := fun h => hΔ (by rw [h]; ring)
    have eq1 : p₁ * q₂ * (p₁ - 2 * q₂ + 1) = 0 := by linarith
    have eq2 : p₁ * q₂ * (q₂ - 2 * p₁ + 1) = 0 := by linarith
    have hlin1 : p₁ - 2 * q₂ + 1 = 0 := (mul_eq_zero.mp eq1).resolve_left (mul_ne_zero hp hq)
    have hlin2 : q₂ - 2 * p₁ + 1 = 0 := (mul_eq_zero.mp eq2).resolve_left (mul_ne_zero hp hq)
    linarith
  · exact absurd (by ring : 0 * q₁ - p₁ * 0 = 0) hΔ

private lemma cubic_two_intervals_bound {s₁ s₂ r₁ r₂ : ℝ}
    (hs₁ : s₁ < 0) (hs₂ : 0 < s₂)
    (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) (hrne : r₁ ≠ r₂) :
    let p₁ := s₁ * r₁
    let q₁ := s₁ * (1 - r₁)
    let p₂ := s₂ * r₂
    let q₂ := s₂ * (1 - r₂)
    let Δ := p₂ * q₁ - p₁ * q₂
    let Q := fun w : ℝ => ((p₂ - p₁) - (s₂ - s₁) * w) * (p₁ - s₁ * w) * (p₂ - s₂ * w) +
      Δ * w * (1 - w)
    ∀ (I₁ I₂ : Set ℝ) (ψ ψ' : ℝ → ℝ),
      I₁ = Set.Ioo 0 (min r₁ r₂) →
      I₂ = Set.Ioo (max r₁ r₂) 1 →
      (∀ w ∈ I₁, HasDerivAt ψ (ψ' w) w ∧ (ψ' w = 0 ↔ Q w = 0)) →
      (∀ w ∈ I₂, HasDerivAt ψ (ψ' w) w ∧ (ψ' w = 0 ↔ Q w = 0)) →
      ({w ∈ I₁ | ψ w = 0} ∪ {w ∈ I₂ | ψ w = 0}).Finite ∧
        ({w ∈ I₁ | ψ w = 0} ∪ {w ∈ I₂ | ψ w = 0}).ncard ≤ 4 := by
  intro p₁ q₁ p₂ q₂ Δ Q I₁ I₂ ψ ψ' rfl rfl hd₁ hd₂
  let P := -s₁ * s₂
  have hP : 0 < P := mul_pos (neg_pos.mpr hs₁) hs₂
  have hs₂₁ : 0 < s₂ - s₁ := by linarith
  let r₀ := (p₂ - p₁) / (s₂ - s₁)
  have hr₀_mul : (s₂ - s₁) * r₀ = p₂ - p₁ := mul_div_cancel₀ _ hs₂₁.ne'
  have hQ_eq : ∀ w : ℝ, Q w =
      P * (s₂ - s₁) * (w - r₀) * (w - r₁) * (w - r₂) - P * (r₂ - r₁) * (w - w ^ 2) := by
    intro w
    dsimp only [Q, P, Δ, p₁, q₁, p₂, q₂]
    have h0 : (s₂ * r₂ - s₁ * r₁) - (s₂ - s₁) * w = (s₂ - s₁) * (r₀ - w) := by
      dsimp only [p₁, p₂] at hr₀_mul
      linarith
    rw [h0]
    ring
  let Q' := fun w : ℝ =>
    P * (s₂ - s₁) * ((w - r₁) * (w - r₂) + (w - r₀) * (w - r₂) + (w - r₀) * (w - r₁)) -
      P * (r₂ - r₁) * (1 - 2 * w)
  let Q'' := fun w : ℝ =>
    2 * P * (s₂ - s₁) * ((w - r₀) + (w - r₁) + (w - r₂)) + 2 * P * (r₂ - r₁)
  have hdQ : ∀ w : ℝ, HasDerivAt Q (Q' w) w := by
    intro w
    have heq : Q = fun t =>
        P * (s₂ - s₁) * (t - r₀) * (t - r₁) * (t - r₂) - P * (r₂ - r₁) * (t - t ^ 2) :=
      funext hQ_eq
    rw [heq]
    have ht0 : HasDerivAt (fun t : ℝ => t - r₀) 1 w := by
      simpa using (hasDerivAt_id w).sub_const r₀
    have ht1 : HasDerivAt (fun t : ℝ => t - r₁) 1 w := by
      simpa using (hasDerivAt_id w).sub_const r₁
    have ht2 : HasDerivAt (fun t : ℝ => t - r₂) 1 w := by
      simpa using (hasDerivAt_id w).sub_const r₂
    have hcub := ((ht0.fun_mul ht1).fun_mul ht2).const_mul (P * (s₂ - s₁))
    have hsq : HasDerivAt (fun t : ℝ => t - t ^ 2) (1 - 2 * w) w := by
      convert (hasDerivAt_id' w).fun_sub ((hasDerivAt_id' w).fun_pow 2) using 1
      ring
    convert hcub.fun_sub (hsq.const_mul (P * (r₂ - r₁))) using 1
    · ext t
      ring
    · dsimp only [Q']
      ring
  have hdQ' : ∀ w : ℝ, HasDerivAt Q' (Q'' w) w := by
    intro w
    have ht0 : HasDerivAt (fun t : ℝ => t - r₀) 1 w := by
      simpa using (hasDerivAt_id w).sub_const r₀
    have ht1 : HasDerivAt (fun t : ℝ => t - r₁) 1 w := by
      simpa using (hasDerivAt_id w).sub_const r₁
    have ht2 : HasDerivAt (fun t : ℝ => t - r₂) 1 w := by
      simpa using (hasDerivAt_id w).sub_const r₂
    have hsum := ((ht1.fun_mul ht2).fun_add (ht0.fun_mul ht2)).fun_add (ht0.fun_mul ht1)
    have hlin : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) w := by
      convert (hasDerivAt_const w (1 : ℝ)).fun_sub ((hasDerivAt_id' w).const_mul 2) using 1
      ring
    convert (hsum.const_mul (P * (s₂ - s₁))).fun_sub (hlin.const_mul (P * (r₂ - r₁))) using 1
    dsimp only [Q'']
    ring
  rcases lt_or_gt_of_ne hrne with hlt | hgt
  · -- Case r₁ < r₂: min = r₁, max = r₂
    have hmin : min r₁ r₂ = r₁ := min_eq_left hlt.le
    have hmax : max r₁ r₂ = r₂ := max_eq_right hlt.le
    rw [hmin] at hd₁ ⊢
    rw [hmax] at hd₂ ⊢
    have hr₀_gt : r₁ < r₀ := by
      have hdiff : (s₂ - s₁) * (r₀ - r₁) = s₂ * (r₂ - r₁) := by
        dsimp only [p₁, p₂] at hr₀_mul
        linarith
      nlinarith
    have hr₀_lt : r₀ < r₂ := by
      have hdiff : (s₂ - s₁) * (r₂ - r₀) = (-s₁) * (r₂ - r₁) := by
        dsimp only [p₁, p₂] at hr₀_mul
        linarith
      nlinarith
    -- On (0, r₁), Q w < 0
    have hQ_neg : {w ∈ Set.Ioo 0 r₁ | ψ' w = 0} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨hw0, hwr₁⟩ hψ'
      rw [(hd₁ w ⟨hw0, hwr₁⟩).2] at hψ'
      rw [hQ_eq w] at hψ'
      have hterm1 : P * (s₂ - s₁) * (w - r₀) * (w - r₁) * (w - r₂) < 0 := by
        have h1 : 0 < P * (s₂ - s₁) := mul_pos hP hs₂₁
        have h2 : 0 < (w - r₀) * (w - r₁) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
        have heq_t1 : P * (s₂ - s₁) * (w - r₀) * (w - r₁) * (w - r₂) =
            (P * (s₂ - s₁) * ((w - r₀) * (w - r₁))) * (w - r₂) := by ring
        rw [heq_t1]
        exact mul_neg_of_pos_of_neg (mul_pos h1 h2) (by linarith)
      have hterm2 : 0 < P * (r₂ - r₁) * (w - w ^ 2) := by
        have hw_sub : w - w ^ 2 = w * (1 - w) := by ring
        rw [hw_sub]
        exact mul_pos (mul_pos hP (by linarith)) (mul_pos hw0 (by linarith))
      linarith
    have hbd₁ : {w ∈ Set.Ioo 0 r₁ | ψ w = 0}.Finite ∧ {w ∈ Set.Ioo 0 r₁ | ψ w = 0}.ncard ≤ 1 := by
      refine rolle_zeros_le_succ (ioo_conv 0 r₁) (fun w hw => (hd₁ w hw).1) ?_
      rw [hQ_neg]
      exact ⟨Set.finite_empty, by simp⟩
    -- On (r₂, 1), Q'' w > 0
    have hQ''_pos : {w ∈ Set.Ioo r₂ 1 | Q'' w = 0} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨hwr₂, _⟩ h0
      dsimp only [Q''] at h0
      have h1 : 0 < 2 * P * (s₂ - s₁) * ((w - r₀) + (w - r₁) + (w - r₂)) :=
        mul_pos (mul_pos (by linarith) hs₂₁) (by linarith)
      have h2 : 0 < 2 * P * (r₂ - r₁) := mul_pos (by linarith) (by linarith)
      linarith
    have hbdQ' : {w ∈ Set.Ioo r₂ 1 | Q' w = 0}.Finite ∧
        {w ∈ Set.Ioo r₂ 1 | Q' w = 0}.ncard ≤ 1 := by
      refine rolle_zeros_le_succ (ioo_conv r₂ 1) (fun w _ => hdQ' w) ?_
      rw [hQ''_pos]
      exact ⟨Set.finite_empty, by simp⟩
    have hbdQ : {w ∈ Set.Ioo r₂ 1 | Q w = 0}.Finite ∧ {w ∈ Set.Ioo r₂ 1 | Q w = 0}.ncard ≤ 2 :=
      rolle_zeros_le_succ (ioo_conv r₂ 1) (fun w _ => hdQ w) hbdQ'
    have hbd_ψ'₂ : {w ∈ Set.Ioo r₂ 1 | ψ' w = 0}.Finite ∧
        {w ∈ Set.Ioo r₂ 1 | ψ' w = 0}.ncard ≤ 2 := by
      refine finite_ncard_subset_le ?_ hbdQ
      rintro w ⟨hw, hψ'⟩
      exact ⟨hw, (hd₂ w hw).2.mp hψ'⟩
    have hbd₂ : {w ∈ Set.Ioo r₂ 1 | ψ w = 0}.Finite ∧ {w ∈ Set.Ioo r₂ 1 | ψ w = 0}.ncard ≤ 3 :=
      rolle_zeros_le_succ (ioo_conv r₂ 1) (fun w hw => (hd₂ w hw).1) hbd_ψ'₂
    exact finite_ncard_union_le hbd₁ hbd₂
  · -- Case r₂ < r₁: min = r₂, max = r₁
    have hmin : min r₁ r₂ = r₂ := min_eq_right hgt.le
    have hmax : max r₁ r₂ = r₁ := max_eq_left hgt.le
    rw [hmin] at hd₁ ⊢
    rw [hmax] at hd₂ ⊢
    have hr₀_gt : r₂ < r₀ := by
      have hdiff : (s₂ - s₁) * (r₀ - r₂) = (-s₁) * (r₁ - r₂) := by
        dsimp only [p₁, p₂] at hr₀_mul
        linarith
      nlinarith
    have hr₀_lt : r₀ < r₁ := by
      have hdiff : (s₂ - s₁) * (r₁ - r₀) = s₂ * (r₁ - r₂) := by
        dsimp only [p₁, p₂] at hr₀_mul
        linarith
      nlinarith
    -- On (r₁, 1), Q w > 0
    have hQ_pos : {w ∈ Set.Ioo r₁ 1 | ψ' w = 0} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨hwr₁, hw1⟩ hψ'
      rw [(hd₂ w ⟨hwr₁, hw1⟩).2] at hψ'
      rw [hQ_eq w] at hψ'
      have hterm1 : 0 < P * (s₂ - s₁) * (w - r₀) * (w - r₁) * (w - r₂) :=
        mul_pos (mul_pos (mul_pos (mul_pos hP hs₂₁) (by linarith)) (by linarith)) (by linarith)
      have hterm2 : P * (r₂ - r₁) * (w - w ^ 2) < 0 := by
        have hw_sub : w - w ^ 2 = w * (1 - w) := by ring
        rw [hw_sub]
        exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hP (by linarith))
          (mul_pos (by linarith) (by linarith))
      linarith
    have hbd₂ : {w ∈ Set.Ioo r₁ 1 | ψ w = 0}.Finite ∧ {w ∈ Set.Ioo r₁ 1 | ψ w = 0}.ncard ≤ 1 := by
      refine rolle_zeros_le_succ (ioo_conv r₁ 1) (fun w hw => (hd₂ w hw).1) ?_
      rw [hQ_pos]
      exact ⟨Set.finite_empty, by simp⟩
    -- On (0, r₂), Q'' w < 0
    have hQ''_neg : {w ∈ Set.Ioo 0 r₂ | Q'' w = 0} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨_, hwr₂⟩ h0
      dsimp only [Q''] at h0
      have h1 : 2 * P * (s₂ - s₁) * ((w - r₀) + (w - r₁) + (w - r₂)) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (by linarith) hs₂₁) (by linarith)
      have h2 : 2 * P * (r₂ - r₁) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
      linarith
    have hbdQ' : {w ∈ Set.Ioo 0 r₂ | Q' w = 0}.Finite ∧
        {w ∈ Set.Ioo 0 r₂ | Q' w = 0}.ncard ≤ 1 := by
      refine rolle_zeros_le_succ (ioo_conv 0 r₂) (fun w _ => hdQ' w) ?_
      rw [hQ''_neg]
      exact ⟨Set.finite_empty, by simp⟩
    have hbdQ : {w ∈ Set.Ioo 0 r₂ | Q w = 0}.Finite ∧ {w ∈ Set.Ioo 0 r₂ | Q w = 0}.ncard ≤ 2 :=
      rolle_zeros_le_succ (ioo_conv 0 r₂) (fun w _ => hdQ w) hbdQ'
    have hbd_ψ'₁ : {w ∈ Set.Ioo 0 r₂ | ψ' w = 0}.Finite ∧
        {w ∈ Set.Ioo 0 r₂ | ψ' w = 0}.ncard ≤ 2 := by
      refine finite_ncard_subset_le ?_ hbdQ
      rintro w ⟨hw, hψ'⟩
      exact ⟨hw, (hd₁ w hw).2.mp hψ'⟩
    have hbd₁ : {w ∈ Set.Ioo 0 r₂ | ψ w = 0}.Finite ∧ {w ∈ Set.Ioo 0 r₂ | ψ w = 0}.ncard ≤ 3 :=
      rolle_zeros_le_succ (ioo_conv 0 r₂) (fun w hw => (hd₁ w hw).1) hbd_ψ'₁
    rcases finite_ncard_union_le hbd₁ hbd₂ with ⟨hf, hc⟩
    exact ⟨hf, by omega⟩

private lemma ncard_zeros_normalizedBetaTrinomial_le (A B p₁ q₁ p₂ q₂ : ℝ)
    (hA : A ≠ 0) (hB : B ≠ 0)
    (hpq₁ : p₁ ≠ 0 ∨ q₁ ≠ 0) (hpq₂ : p₂ ≠ 0 ∨ q₂ ≠ 0)
    (hpq₁₂ : p₂ - p₁ ≠ 0 ∨ q₂ - q₁ ≠ 0)
    (hs₁ : p₁ + q₁ ≤ 0) (hs₂ : 0 ≤ p₂ + q₂)
    (hne : ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 ∧
      1 + A * w₀ ^ p₁ * (1 - w₀) ^ q₁ + B * w₀ ^ p₂ * (1 - w₀) ^ q₂ ≠ 0) :
    let Z := {w ∈ Set.Ioo (0 : ℝ) 1 |
      1 + A * w ^ p₁ * (1 - w) ^ q₁ + B * w ^ p₂ * (1 - w) ^ q₂ = 0}
    Z.Finite ∧ Z.ncard ≤ 5 := by
  let s₁ := p₁ + q₁
  let s₂ := p₂ + q₂
  let L₁ := fun w : ℝ => p₁ - s₁ * w
  let L₂ := fun w : ℝ => p₂ - s₂ * w
  let H₁ := fun w : ℝ => 1 + A * w ^ p₁ * (1 - w) ^ q₁ + B * w ^ p₂ * (1 - w) ^ q₂
  let H₁' := fun w : ℝ =>
    A * (w ^ (p₁ - 1) * (1 - w) ^ (q₁ - 1) * L₁ w) +
      B * (w ^ (p₂ - 1) * (1 - w) ^ (q₂ - 1) * L₂ w)
  have hdH₁ : ∀ w ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt H₁ (H₁' w) w := by
    rintro w ⟨hw0, hw1⟩
    have hd1 := (hasDerivAt_betaTerm p₁ q₁ hw0 hw1).const_mul A
    have hd2 := (hasDerivAt_betaTerm p₂ q₂ hw0 hw1).const_mul B
    convert (hd1.const_add (1 : ℝ)).fun_add hd2 using 1
    ext t
    dsimp only [H₁]
    ring
  let γ := p₂ - p₁
  let δ := q₂ - q₁
  let Δ := p₂ * q₁ - p₁ * q₂
  have hH₁'_iff : ∀ w : ℝ, 0 < w → w < 1 →
      (H₁' w = 0 ↔ A * L₁ w + B * w ^ γ * (1 - w) ^ δ * L₂ w = 0) := by
    intro w hw0 hw1
    have h1w : 0 < 1 - w := sub_pos.mpr hw1
    have hfac : H₁' w = w ^ (p₁ - 1) * (1 - w) ^ (q₁ - 1) *
        (A * L₁ w + B * w ^ γ * (1 - w) ^ δ * L₂ w) := by
      have hp_eq : w ^ (p₁ - 1) * w ^ γ = w ^ (p₂ - 1) := by
        rw [← Real.rpow_add hw0]
        congr 1
        dsimp only [γ]
        ring
      have hq_eq : (1 - w) ^ (q₁ - 1) * (1 - w) ^ δ = (1 - w) ^ (q₂ - 1) := by
        rw [← Real.rpow_add h1w]
        congr 1
        dsimp only [δ]
        ring
      dsimp only [H₁']
      calc
        A * (w ^ (p₁ - 1) * (1 - w) ^ (q₁ - 1) * L₁ w) +
            B * (w ^ (p₂ - 1) * (1 - w) ^ (q₂ - 1) * L₂ w)
            = A * (w ^ (p₁ - 1) * (1 - w) ^ (q₁ - 1) * L₁ w) +
              B * ((w ^ (p₁ - 1) * w ^ γ) * ((1 - w) ^ (q₁ - 1) * (1 - w) ^ δ) * L₂ w) := by
          rw [hp_eq, hq_eq]
        _ = w ^ (p₁ - 1) * (1 - w) ^ (q₁ - 1) *
            (A * L₁ w + B * w ^ γ * (1 - w) ^ δ * L₂ w) := by ring
    rw [hfac, mul_eq_zero]
    have hpos : 0 < w ^ (p₁ - 1) * (1 - w) ^ (q₁ - 1) :=
      mul_pos (Real.rpow_pos_of_pos hw0 _) (Real.rpow_pos_of_pos h1w _)
    exact ⟨fun h => h.resolve_left hpos.ne', Or.inr⟩
  by_cases hΔ : Δ = 0
  · -- Case 1: Δ = 0
    let lam : ℝ := if p₁ ≠ 0 then p₂ / p₁ else q₂ / q₁
    have hlam_pq : p₂ = lam * p₁ ∧ q₂ = lam * q₁ := by
      rcases eq_or_ne p₁ 0 with hp₁ | hp₁
      · have hq₁ : q₁ ≠ 0 := hpq₁.resolve_left (not_not.mpr hp₁)
        have hp₂ : p₂ = 0 := by
          have hq : p₂ * q₁ - 0 * q₂ = 0 := by simpa only [Δ, hp₁] using hΔ
          exact (mul_eq_zero.mp (by linarith)).resolve_right hq₁
        simp only [lam, hp₁, ne_eq, not_true_eq_false, ite_false, hp₂, mul_zero, true_and]
        exact (div_mul_cancel₀ q₂ hq₁).symm
      · simp only [lam, ne_eq, hp₁, not_false_eq_true, ite_true]
        refine ⟨(div_mul_cancel₀ p₂ hp₁).symm, ?_⟩
        have hq : p₂ * q₁ = p₁ * q₂ := sub_eq_zero.mp hΔ
        calc
          q₂ = (p₁ * q₂) / p₁ := (mul_div_cancel_left₀ q₂ hp₁).symm
          _ = (p₂ * q₁) / p₁ := by rw [hq]
          _ = p₂ / p₁ * q₁ := by ring
    have hlam_ne0 : lam ≠ 0 := by
      intro h0
      simp only [h0, zero_mul] at hlam_pq
      rcases hpq₂ with hp₂ | hq₂
      · exact hp₂ hlam_pq.1
      · exact hq₂ hlam_pq.2
    have hL₂_eq : ∀ w : ℝ, L₂ w = lam * L₁ w := by
      intro w
      dsimp only [L₁, L₂, s₁, s₂]
      rw [hlam_pq.1, hlam_pq.2]
      ring
    have hsub_c1 : {w ∈ Set.Ioo (0 : ℝ) 1 | H₁' w = 0} ⊆
        {w : ℝ | L₁ w = 0} ∪
          {w ∈ Set.Ioo (0 : ℝ) 1 | A + (B * lam) * w ^ γ * (1 - w) ^ δ = 0} := by
      rintro w ⟨⟨hw0, hw1⟩, hz⟩
      rw [hH₁'_iff w hw0 hw1, hL₂_eq w] at hz
      have hfac : A * L₁ w + B * w ^ γ * (1 - w) ^ δ * (lam * L₁ w) =
          L₁ w * (A + (B * lam) * w ^ γ * (1 - w) ^ δ) := by ring
      rw [hfac, mul_eq_zero] at hz
      rcases hz with h1 | h2
      · exact Or.inl h1
      · exact Or.inr ⟨⟨hw0, hw1⟩, h2⟩
    have hp_or_s₁ : p₁ ≠ 0 ∨ s₁ ≠ 0 := by
      by_contra! h0
      rcases hpq₁ with hp | hq
      · exact hp h0.1
      · exact hq (by dsimp only [s₁] at h0; linarith [h0.1, h0.2])
    have hbd_L₁ : {w : ℝ | L₁ w = 0}.Finite ∧ {w : ℝ | L₁ w = 0}.ncard ≤ 1 :=
      finite_ncard_affine_zeros_le hp_or_s₁
    have hbd_bin := ncard_zeros_betaBinomial_active_le A (B * lam) γ δ
      (mul_ne_zero hB hlam_ne0) hpq₁₂
    rcases finite_ncard_subset_le hsub_c1 (finite_ncard_union_le hbd_L₁ hbd_bin) with ⟨hf, hc⟩
    exact rolle_zeros_le_succ (ioo_conv 0 1) hdH₁ ⟨hf, by omega⟩
  · -- Case 2: Δ ≠ 0
    let Q := fun w : ℝ =>
      (γ - (s₂ - s₁) * w) * L₁ w * L₂ w + Δ * w * (1 - w)
    -- Subcase 2a: Q vanishes at 0, 1, -1, 2
    by_cases hQ_all : Q 0 = 0 ∧ Q 1 = 0 ∧ Q (-1) = 0 ∧ Q 2 = 0
    · rcases hQ_all with ⟨hq0, hq1, hqm1, hq2⟩
      obtain ⟨w₀, hw₀0, hw₀1, hw₀ne⟩ := hne
      rcases cubic_eval_zero_classification hs₁ hs₂ hΔ hq0 hq1 hqm1 hq2 with
        ⟨hp₁0, hq₁m1, hp₂1, hq₂m1⟩ | ⟨hp₁m1, hq₁0, hp₂m1, hq₂1⟩
      · -- (p₁, q₁, p₂, q₂) = (0, -1, 1, -1): (1 - w) * H₁ w = (1 + A) - (1 - B) * w
        have hlin_eq : ∀ w : ℝ, 0 < w → w < 1 →
            (1 - w) * H₁ w = (1 + A) - (1 - B) * w := by
          intro w _ hw1
          have h1w : 1 - w ≠ 0 := (sub_pos.mpr hw1).ne'
          dsimp only [H₁]
          rw [hp₁0, hq₁m1, hp₂1, hq₂m1, Real.rpow_zero, Real.rpow_one, Real.rpow_neg_one]
          field_simp
          ring
        have hlin_ne : (1 + A) ≠ 0 ∨ (1 - B) ≠ 0 := by
          by_contra! h0
          have hz := hlin_eq w₀ hw₀0 hw₀1
          rw [h0.1, h0.2] at hz
          have h1w₀ : 0 < 1 - w₀ := sub_pos.mpr hw₀1
          exact hw₀ne ((mul_eq_zero.mp (by linarith)).resolve_left h1w₀.ne')
        have hsub : {w ∈ Set.Ioo (0 : ℝ) 1 | H₁ w = 0} ⊆
            {w : ℝ | (1 + A) - (1 - B) * w = 0} := by
          rintro w ⟨⟨hw0, hw1⟩, hz⟩
          rw [Set.mem_ofPred_eq]
          have heq := hlin_eq w hw0 hw1
          rw [hz, mul_zero] at heq
          exact heq.symm
        rcases finite_ncard_subset_le hsub (finite_ncard_affine_zeros_le hlin_ne) with ⟨hf, hc⟩
        dsimp only [H₁] at hf hc
        exact ⟨hf, by omega⟩
      · -- (p₁, q₁, p₂, q₂) = (-1, 0, -1, 1): w * H₁ w = (A + B) - (B - 1) * w
        have hlin_eq : ∀ w : ℝ, 0 < w → w < 1 →
            w * H₁ w = (A + B) - (B - 1) * w := by
          intro w hw0 _
          have hw_ne : w ≠ 0 := hw0.ne'
          dsimp only [H₁]
          rw [hp₁m1, hq₁0, hp₂m1, hq₂1, Real.rpow_zero, Real.rpow_one, Real.rpow_neg_one]
          field_simp
          ring
        have hlin_ne : (A + B) ≠ 0 ∨ (B - 1) ≠ 0 := by
          by_contra! h0
          have hz := hlin_eq w₀ hw₀0 hw₀1
          rw [h0.1, h0.2] at hz
          exact hw₀ne ((mul_eq_zero.mp (by linarith)).resolve_left hw₀0.ne')
        have hsub : {w ∈ Set.Ioo (0 : ℝ) 1 | H₁ w = 0} ⊆
            {w : ℝ | (A + B) - (B - 1) * w = 0} := by
          rintro w ⟨⟨hw0, hw1⟩, hz⟩
          rw [Set.mem_ofPred_eq]
          have heq := hlin_eq w hw0 hw1
          rw [hz, mul_zero] at heq
          exact heq.symm
        rcases finite_ncard_subset_le hsub (finite_ncard_affine_zeros_le hlin_ne) with ⟨hf, hc⟩
        dsimp only [H₁] at hf hc
        exact ⟨hf, by omega⟩
    · -- Subcase 2b/2c: Q is a nonzero polynomial of degree ≤ 3
      let Qpoly : Polynomial ℝ :=
        (Polynomial.C γ - Polynomial.C (s₂ - s₁) * Polynomial.X) *
          (Polynomial.C p₁ - Polynomial.C s₁ * Polynomial.X) *
          (Polynomial.C p₂ - Polynomial.C s₂ * Polynomial.X) +
          Polynomial.C Δ * Polynomial.X * (1 - Polynomial.X)
      have hQpoly_eval : ∀ w : ℝ, Qpoly.eval w = Q w := by
        intro w
        simp only [Qpoly, Q, L₁, L₂, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      have hQpoly_ne : Qpoly ≠ 0 := by
        intro h0
        apply hQ_all
        simp only [← hQpoly_eval, h0, Polynomial.eval_zero, and_self]
      have hdeg_aff : ∀ α β : ℝ,
          (Polynomial.C α - Polynomial.C β * Polynomial.X).natDegree ≤ 1 := by
        intro α β
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
        exact Polynomial.natDegree_mul_le.trans (by simp)
      have hQpoly_deg : Qpoly.natDegree ≤ 3 := by
        dsimp only [Qpoly]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · have h12 : ((Polynomial.C γ - Polynomial.C (s₂ - s₁) * Polynomial.X) *
              (Polynomial.C p₁ - Polynomial.C s₁ * Polynomial.X)).natDegree ≤ 1 + 1 :=
            Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hdeg_aff _ _) (hdeg_aff _ _))
          exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add h12 (hdeg_aff _ _))
        · have hX1 : ((1 : Polynomial ℝ) - Polynomial.X).natDegree ≤ 1 :=
            (Polynomial.natDegree_sub_le _ _).trans (by simp)
          have hCX : (Polynomial.C Δ * Polynomial.X).natDegree ≤ 0 + 1 :=
            Polynomial.natDegree_mul_le.trans (by simp)
          exact (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hCX hX1)).trans (by omega)
      have hQ_roots : {w : ℝ | Q w = 0}.Finite ∧ {w : ℝ | Q w = 0}.ncard ≤ 3 := by
        have h1 := finite_ncard_poly_roots_le Qpoly hQpoly_ne
        simp only [hQpoly_eval] at h1
        exact ⟨h1.1, h1.2.trans hQpoly_deg⟩
      -- Define U and logarithmic master function ψ
      let U : Set ℝ := {w : ℝ | 0 < w ∧ w < 1 ∧ 0 < -(B / A) * L₁ w * L₂ w}
      let ψ := fun w : ℝ =>
        γ * Real.log w + δ * Real.log (1 - w) + Real.log (-(B / A) * L₂ w / L₁ w)
      let ψ' := fun w : ℝ => Q w / (w * (1 - w) * L₁ w * L₂ w)
      have hZ'_sub_U : {w ∈ Set.Ioo (0 : ℝ) 1 | H₁' w = 0} ⊆ {w ∈ U | ψ w = 0} := by
        rintro w ⟨⟨hw0, hw1⟩, hz⟩
        have h1w : 0 < 1 - w := sub_pos.mpr hw1
        rw [hH₁'_iff w hw0 hw1] at hz
        have hno_common : ¬(L₁ w = 0 ∧ L₂ w = 0) := by
          rintro ⟨h1, h2⟩
          have hid : Δ * w = p₁ * L₂ w - p₂ * L₁ w := by
            dsimp only [Δ, L₁, L₂, s₁, s₂]
            ring
          rw [h1, h2, mul_zero, mul_zero, sub_zero] at hid
          exact absurd hid (mul_ne_zero hΔ hw0.ne')
        have hpow_pos : 0 < w ^ γ * (1 - w) ^ δ :=
          mul_pos (Real.rpow_pos_of_pos hw0 _) (Real.rpow_pos_of_pos h1w _)
        have hL₁_ne : L₁ w ≠ 0 := by
          intro h1
          rw [h1, mul_zero, zero_add] at hz
          have h2 : L₂ w = 0 := by
            rcases mul_eq_zero.mp hz with hBp | hL2
            · exact absurd hBp (mul_ne_zero (mul_ne_zero hB (Real.rpow_pos_of_pos hw0 _).ne')
                (Real.rpow_pos_of_pos h1w _).ne')
            · exact hL2
          exact hno_common ⟨h1, h2⟩
        have hquot_eq : -(B / A) * L₂ w / L₁ w = (w ^ γ * (1 - w) ^ δ)⁻¹ := by
          have hAL₁ : A * L₁ w ≠ 0 := mul_ne_zero hA hL₁_ne
          field_simp [hA, hL₁_ne, hpow_pos.ne']
          linarith
        have hquot_pos : 0 < -(B / A) * L₂ w / L₁ w := by
          rw [hquot_eq]
          exact inv_pos.mpr hpow_pos
        have hU_mem : w ∈ U := by
          refine ⟨hw0, hw1, ?_⟩
          have heq : -(B / A) * L₁ w * L₂ w = (-(B / A) * L₂ w / L₁ w) * (L₁ w) ^ 2 := by
            field_simp [hL₁_ne]
          rw [heq]
          exact mul_pos hquot_pos (sq_pos_of_ne_zero hL₁_ne)
        refine ⟨hU_mem, ?_⟩
        dsimp only [ψ]
        rw [hquot_eq, Real.log_inv, Real.log_mul (Real.rpow_pos_of_pos hw0 _).ne'
          (Real.rpow_pos_of_pos h1w _).ne', Real.log_rpow hw0, Real.log_rpow h1w]
        ring
      have hdψ : ∀ w ∈ U, HasDerivAt ψ (ψ' w) w ∧ (ψ' w = 0 ↔ Q w = 0) := by
        rintro w ⟨hw0, hw1, hUpos⟩
        have h1w : 0 < 1 - w := sub_pos.mpr hw1
        have hL₁_ne : L₁ w ≠ 0 := fun h0 => by
          rw [h0] at hUpos
          linarith
        have hL₂_ne : L₂ w ≠ 0 := fun h0 => by
          rw [h0] at hUpos
          linarith
        have hquot_ne : -(B / A) * L₂ w / L₁ w ≠ 0 :=
          div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hB hA)) hL₂_ne) hL₁_ne
        have hd_w : HasDerivAt (fun t : ℝ => γ * Real.log t) (γ * w⁻¹) w :=
          (Real.hasDerivAt_log hw0.ne').const_mul γ
        have hd_1w : HasDerivAt (fun t : ℝ => δ * Real.log (1 - t)) (δ * ((-1) / (1 - w))) w := by
          have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) w := by
            convert (hasDerivAt_const w (1 : ℝ)).fun_sub (hasDerivAt_id' w) using 1
            ring
          exact (hsub.log h1w.ne').const_mul δ
        have hd_L₁ : HasDerivAt L₁ (-s₁) w := by
          convert (hasDerivAt_const w p₁).fun_sub ((hasDerivAt_id' w).const_mul s₁) using 1
          ring
        have hd_L₂ : HasDerivAt L₂ (-s₂) w := by
          convert (hasDerivAt_const w p₂).fun_sub ((hasDerivAt_id' w).const_mul s₂) using 1
          ring
        have hd_num : HasDerivAt (fun t : ℝ => -(B / A) * L₂ t) (-(B / A) * (-s₂)) w :=
          hd_L₂.const_mul (-(B / A))
        have hd_quot := (hd_num.fun_div hd_L₁ hL₁_ne).log hquot_ne
        have hd_sum : HasDerivAt ψ (ψ' w) w := by
          convert (hd_w.fun_add hd_1w).fun_add hd_quot using 1
          have hL₁_ne' : p₁ - (p₁ + q₁) * w ≠ 0 := hL₁_ne
          have hL₂_ne' : p₂ - (p₂ + q₂) * w ≠ 0 := hL₂_ne
          dsimp only [ψ', Q, L₁, L₂, γ, δ, Δ, s₁, s₂]
          field_simp [hw0.ne', h1w.ne', hL₁_ne', hL₂_ne', hA, hB]
          ring
        have hden_ne : w * (1 - w) * L₁ w * L₂ w ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero hw0.ne' h1w.ne') hL₁_ne) hL₂_ne
        exact ⟨hd_sum, div_eq_zero_iff.trans ⟨fun h => h.resolve_right hden_ne, Or.inl⟩⟩
      -- Helper: if U is convex, Rolle directly gives ≤ 4 zeros of ψ on U
      have h_of_U_conv :
          (∀ u ∈ U, ∀ v ∈ U, u ≤ v → Set.Icc u v ⊆ U) →
          {w ∈ U | ψ w = 0}.Finite ∧ {w ∈ U | ψ w = 0}.ncard ≤ 4 := by
        intro hUconv
        refine rolle_zeros_le_succ hUconv (fun w hw => (hdψ w hw).1) ?_
        refine finite_ncard_subset_le ?_ hQ_roots
        rintro w ⟨hwU, hψ'⟩
        exact (hdψ w hwU).2.mp hψ'
      -- Helper: on any interval J ⊆ (0, 1) with no root of L₁ or L₂, U ∩ J is convex
      have h_no_root_conv : ∀ J : Set ℝ,
          J ⊆ Set.Ioo 0 1 →
          (∀ u ∈ J, ∀ v ∈ J, u ≤ v → Set.Icc u v ⊆ J) →
          (∀ t ∈ J, L₁ t ≠ 0 ∧ L₂ t ≠ 0) →
          ∀ u ∈ U ∩ J, ∀ v ∈ U ∩ J, u ≤ v → Set.Icc u v ⊆ U ∩ J := by
        intro J hJioo hJconv hJno u ⟨huU, huJ⟩ v ⟨_, hvJ⟩ huv x ⟨hux, hxv⟩
        have hxJ : x ∈ J := hJconv u huJ v hvJ huv ⟨hux, hxv⟩
        rcases hJioo hxJ with ⟨hx0, hx1⟩
        refine ⟨⟨hx0, hx1, ?_⟩, hxJ⟩
        have hsub_ux : Set.Icc u x ⊆ J := fun t ⟨hut, htx⟩ =>
          hJconv u huJ v hvJ huv ⟨hut, htx.trans hxv⟩
        have hL₁_pos : 0 < L₁ u * L₁ x :=
          affine_mul_pos_of_no_root hux fun t ht => (hJno t (hsub_ux ht)).1
        have hL₂_pos : 0 < L₂ u * L₂ x :=
          affine_mul_pos_of_no_root hux fun t ht => (hJno t (hsub_ux ht)).2
        rcases huU with ⟨_, _, hu_pos⟩
        have hprod : 0 < (-(B / A) * L₁ u * L₂ u) * (-(B / A) * L₁ x * L₂ x) := by
          have heq : (-(B / A) * L₁ u * L₂ u) * (-(B / A) * L₁ x * L₂ x) =
              (B / A) ^ 2 * (L₁ u * L₁ x) * (L₂ u * L₂ x) := by ring
          rw [heq]
          exact mul_pos (mul_pos (sq_pos_of_ne_zero (div_ne_zero hB hA)) hL₁_pos) hL₂_pos
        nlinarith
      -- Split on whether L₁ and L₂ have roots in (0, 1)
      by_cases hL₁_root : ∃ r₁ ∈ Set.Ioo (0 : ℝ) 1, L₁ r₁ = 0
      · by_cases hL₂_root : ∃ r₂ ∈ Set.Ioo (0 : ℝ) 1, L₂ r₂ = 0
        · -- Both L₁ and L₂ have roots r₁, r₂ ∈ (0, 1)
          obtain ⟨r₁, ⟨hr₁0, hr₁1⟩, hr₁_eq⟩ := hL₁_root
          obtain ⟨r₂, ⟨hr₂0, hr₂1⟩, hr₂_eq⟩ := hL₂_root
          have hs₁_ne : s₁ ≠ 0 := by
            intro h0
            have hp₁0 : p₁ = 0 := by dsimp only [L₁] at hr₁_eq; rw [h0] at hr₁_eq; linarith
            have hq₁0 : q₁ = 0 := by dsimp only [s₁] at h0; linarith
            exact hpq₁.elim (fun h => h hp₁0) (fun h => h hq₁0)
          have hs₂_ne : s₂ ≠ 0 := by
            intro h0
            have hp₂0 : p₂ = 0 := by dsimp only [L₂] at hr₂_eq; rw [h0] at hr₂_eq; linarith
            have hq₂0 : q₂ = 0 := by dsimp only [s₂] at h0; linarith
            exact hpq₂.elim (fun h => h hp₂0) (fun h => h hq₂0)
          have hs₁_lt : s₁ < 0 := lt_of_le_of_ne hs₁ hs₁_ne
          have hs₂_gt : 0 < s₂ := lt_of_le_of_ne hs₂ hs₂_ne.symm
          have hp₁_eq : p₁ = s₁ * r₁ := by dsimp only [L₁] at hr₁_eq; linarith
          have hp₂_eq : p₂ = s₂ * r₂ := by dsimp only [L₂] at hr₂_eq; linarith
          have hq₁_eq : q₁ = s₁ * (1 - r₁) := by dsimp only [s₁] at hp₁_eq ⊢; linarith
          have hq₂_eq : q₂ = s₂ * (1 - r₂) := by dsimp only [s₂] at hp₂_eq ⊢; linarith
          have hr_ne : r₁ ≠ r₂ := by
            intro heq
            apply hΔ
            dsimp only [Δ]
            rw [hp₁_eq, hp₂_eq, hq₁_eq, hq₂_eq, heq]
            ring
          have hL₁_fac : ∀ w : ℝ, L₁ w = s₁ * (r₁ - w) := fun w => by
            dsimp only [L₁]; rw [hp₁_eq]; ring
          have hL₂_fac : ∀ w : ℝ, L₂ w = s₂ * (r₂ - w) := fun w => by
            dsimp only [L₂]; rw [hp₂_eq]; ring
          let κ := -(B / A) * s₁ * s₂
          have hκ_ne : κ ≠ 0 :=
            mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hB hA)) hs₁_ne) hs₂_ne
          rcases lt_or_gt_of_ne hκ_ne with hκ_neg | hκ_pos
          · -- κ < 0: U = Ioo (min r₁ r₂) (max r₁ r₂), convex!
            have hU_eq : U = Set.Ioo (min r₁ r₂) (max r₁ r₂) := by
              ext w
              simp only [U, Set.mem_ofPred_eq, Set.mem_Ioo, hL₁_fac, hL₂_fac]
              have hprod_eq : -(B / A) * (s₁ * (r₁ - w)) * (s₂ * (r₂ - w)) =
                  κ * ((r₁ - w) * (r₂ - w)) := by dsimp only [κ]; ring
              rw [hprod_eq]
              refine ⟨fun ⟨_, _, hpos⟩ => ?_, fun ⟨hmin_lt, hlt_max⟩ => ?_⟩
              · have hneg : (r₁ - w) * (r₂ - w) < 0 := by nlinarith
                rcases lt_or_gt_of_ne hr_ne with h12 | h21
                · rw [min_eq_left h12.le, max_eq_right h12.le]
                  refine ⟨?_, ?_⟩ <;> by_contra! hle
                  · have : 0 ≤ (r₁ - w) * (r₂ - w) :=
                      mul_nonneg (by linarith) (by linarith)
                    linarith
                  · have : 0 ≤ (r₁ - w) * (r₂ - w) :=
                      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
                    linarith
                · rw [min_eq_right h21.le, max_eq_left h21.le]
                  refine ⟨?_, ?_⟩ <;> by_contra! hle
                  · have : 0 ≤ (r₁ - w) * (r₂ - w) :=
                      mul_nonneg (by linarith) (by linarith)
                    linarith
                  · have : 0 ≤ (r₁ - w) * (r₂ - w) :=
                      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
                    linarith
              · have hw0 : 0 < w := lt_of_lt_of_le (lt_min hr₁0 hr₂0) hmin_lt.le
                have hw1 : w < 1 := lt_of_le_of_lt hlt_max.le (max_lt hr₁1 hr₂1)
                refine ⟨hw0, hw1, ?_⟩
                have hneg : (r₁ - w) * (r₂ - w) < 0 := by
                  rcases lt_or_gt_of_ne hr_ne with h12 | h21
                  · rw [min_eq_left h12.le] at hmin_lt
                    rw [max_eq_right h12.le] at hlt_max
                    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
                  · rw [min_eq_right h21.le] at hmin_lt
                    rw [max_eq_left h21.le] at hlt_max
                    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
                exact mul_pos_of_neg_of_neg hκ_neg hneg
            have hUconv : ∀ u ∈ U, ∀ v ∈ U, u ≤ v → Set.Icc u v ⊆ U := by
              rw [hU_eq]
              exact ioo_conv (min r₁ r₂) (max r₁ r₂)
            exact rolle_zeros_le_succ (ioo_conv 0 1) hdH₁
              (finite_ncard_subset_le hZ'_sub_U (h_of_U_conv hUconv))
          · -- κ > 0: U = Ioo 0 (min r₁ r₂) ∪ Ioo (max r₁ r₂) 1
            let I₁ := Set.Ioo 0 (min r₁ r₂)
            let I₂ := Set.Ioo (max r₁ r₂) 1
            have hI₁_sub : I₁ ⊆ U := by
              rintro w ⟨hw0, hw_lt⟩
              have hlt1 : w < r₁ := lt_of_lt_of_le hw_lt (min_le_left r₁ r₂)
              have hlt2 : w < r₂ := lt_of_lt_of_le hw_lt (min_le_right r₁ r₂)
              refine ⟨hw0, lt_trans hlt1 hr₁1, ?_⟩
              rw [hL₁_fac, hL₂_fac]
              have hprod_eq : -(B / A) * (s₁ * (r₁ - w)) * (s₂ * (r₂ - w)) =
                  κ * ((r₁ - w) * (r₂ - w)) := by dsimp only [κ]; ring
              rw [hprod_eq]
              exact mul_pos hκ_pos (mul_pos (by linarith) (by linarith))
            have hI₂_sub : I₂ ⊆ U := by
              rintro w ⟨hw_gt, hw1⟩
              have hgt1 : r₁ < w := lt_of_le_of_lt (le_max_left r₁ r₂) hw_gt
              have hgt2 : r₂ < w := lt_of_le_of_lt (le_max_right r₁ r₂) hw_gt
              refine ⟨lt_trans hr₁0 hgt1, hw1, ?_⟩
              rw [hL₁_fac, hL₂_fac]
              have hprod_eq : -(B / A) * (s₁ * (r₁ - w)) * (s₂ * (r₂ - w)) =
                  κ * ((r₁ - w) * (r₂ - w)) := by dsimp only [κ]; ring
              rw [hprod_eq]
              exact mul_pos hκ_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
            have hU_sub : U ⊆ I₁ ∪ I₂ := by
              rintro w ⟨hw0, hw1, hpos⟩
              rw [hL₁_fac, hL₂_fac] at hpos
              have hprod_eq : -(B / A) * (s₁ * (r₁ - w)) * (s₂ * (r₂ - w)) =
                  κ * ((r₁ - w) * (r₂ - w)) := by dsimp only [κ]; ring
              rw [hprod_eq] at hpos
              have hrr : 0 < (r₁ - w) * (r₂ - w) := by nlinarith
              rcases lt_or_ge w (min r₁ r₂) with hw_min | hw_min
              · exact Or.inl ⟨hw0, hw_min⟩
              · refine Or.inr ⟨?_, hw1⟩
                rcases le_total r₁ r₂ with h12 | h21
                · rw [min_eq_left h12] at hw_min
                  rw [max_eq_right h12]
                  have hr₁w : r₁ - w ≤ 0 := by linarith
                  have hr₁w_lt : r₁ - w < 0 := lt_of_le_of_ne hr₁w fun h0 => by
                    rw [h0, zero_mul] at hrr; linarith
                  nlinarith
                · rw [min_eq_right h21] at hw_min
                  rw [max_eq_left h21]
                  have hr₂w : r₂ - w ≤ 0 := by linarith
                  have hr₂w_lt : r₂ - w < 0 := lt_of_le_of_ne hr₂w fun h0 => by
                    rw [h0, mul_zero] at hrr; linarith
                  nlinarith
            have htwo := cubic_two_intervals_bound hs₁_lt hs₂_gt hr₂0 hr₂1 hr_ne
              I₁ I₂ ψ ψ' rfl rfl
              (fun w hw => by
                have hd := hdψ w (hI₁_sub hw)
                dsimp only [Q, γ, Δ, L₁, L₂] at hd
                rw [hp₁_eq, hp₂_eq, hq₁_eq, hq₂_eq] at hd
                exact hd)
              (fun w hw => by
                have hd := hdψ w (hI₂_sub hw)
                dsimp only [Q, γ, Δ, L₁, L₂] at hd
                rw [hp₁_eq, hp₂_eq, hq₁_eq, hq₂_eq] at hd
                exact hd)
            have hsub_tot : {w ∈ Set.Ioo (0 : ℝ) 1 | H₁' w = 0} ⊆
                {w ∈ I₁ | ψ w = 0} ∪ {w ∈ I₂ | ψ w = 0} := by
              intro w hw
              rcases hZ'_sub_U hw with ⟨hwU, hψ0⟩
              rcases hU_sub hwU with hw1 | hw2
              · exact Or.inl ⟨hw1, hψ0⟩
              · exact Or.inr ⟨hw2, hψ0⟩
            exact rolle_zeros_le_succ (ioo_conv 0 1) hdH₁
              (finite_ncard_subset_le hsub_tot htwo)
        · -- L₁ has root r₁ ∈ (0, 1), L₂ has NO root in (0, 1) -> U is convex!
          obtain ⟨r₁, ⟨hr₁0, hr₁1⟩, hr₁_eq⟩ := hL₁_root
          have hp₁_eq : p₁ = s₁ * r₁ := by dsimp only [L₁] at hr₁_eq; linarith
          have hL₁_fac : ∀ w : ℝ, L₁ w = s₁ * (r₁ - w) := fun w => by
            dsimp only [L₁]; rw [hp₁_eq]; ring
          have hL₂_no : ∀ t ∈ Set.Ioo (0 : ℝ) 1, L₂ t ≠ 0 := fun t ht h0 =>
            hL₂_root ⟨t, ht, h0⟩
          have hnot_both : ¬((∃ u ∈ U, u < r₁) ∧ (∃ v ∈ U, r₁ < v)) := by
            rintro ⟨⟨u, ⟨hu0, _, hu_pos⟩, hur₁⟩, ⟨v, ⟨_, hv1, hv_pos⟩, hr₁v⟩⟩
            have huv : u ≤ v := (lt_trans hur₁ hr₁v).le
            have hL₂_uv : 0 < L₂ u * L₂ v :=
              affine_mul_pos_of_no_root huv fun t ⟨hut, htv⟩ =>
                hL₂_no t ⟨lt_of_lt_of_le hu0 hut, lt_of_le_of_lt htv hv1⟩
            have hs₁_ne : s₁ ≠ 0 := fun h0 => by
              rw [hL₁_fac u, h0] at hu_pos
              linarith
            have hL₁_uv : L₁ u * L₁ v < 0 := by
              rw [hL₁_fac u, hL₁_fac v]
              have heq : (s₁ * (r₁ - u)) * (s₁ * (r₁ - v)) =
                  s₁ ^ 2 * ((r₁ - u) * (r₁ - v)) := by ring
              rw [heq]
              exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hs₁_ne)
                (mul_neg_of_pos_of_neg (by linarith) (by linarith))
            have hprod : (-(B / A) * L₁ u * L₂ u) * (-(B / A) * L₁ v * L₂ v) < 0 := by
              have heq : (-(B / A) * L₁ u * L₂ u) * (-(B / A) * L₁ v * L₂ v) =
                  (B / A) ^ 2 * (L₂ u * L₂ v) * (L₁ u * L₁ v) := by ring
              rw [heq]
              exact mul_neg_of_pos_of_neg
                (mul_pos (sq_pos_of_ne_zero (div_ne_zero hB hA)) hL₂_uv) hL₁_uv
            nlinarith
          have hU_cases : U ⊆ Set.Ioo 0 r₁ ∨ U ⊆ Set.Ioo r₁ 1 := by
            by_cases h1 : ∃ u ∈ U, u < r₁
            · refine Or.inl fun w hw => ?_
              rcases hw with ⟨hw0, hw1, hw_pos⟩
              have hw_ne : w ≠ r₁ := fun heq => by
                rw [heq, hr₁_eq] at hw_pos
                linarith
              refine ⟨hw0, ?_⟩
              by_contra! hge
              exact hnot_both ⟨h1, ⟨w, ⟨hw0, hw1, hw_pos⟩,
                lt_of_le_of_ne hge hw_ne.symm⟩⟩
            · refine Or.inr fun w hw => ?_
              rcases hw with ⟨hw0, hw1, hw_pos⟩
              have hw_ne : w ≠ r₁ := fun heq => by
                rw [heq, hr₁_eq] at hw_pos
                linarith
              refine ⟨?_, hw1⟩
              by_contra! hle
              exact h1 ⟨w, ⟨hw0, hw1, hw_pos⟩, lt_of_le_of_ne hle hw_ne⟩
          have hUconv : ∀ u ∈ U, ∀ v ∈ U, u ≤ v → Set.Icc u v ⊆ U := by
            rcases hU_cases with hsub1 | hsub2
            · have heq : U = U ∩ Set.Ioo 0 r₁ := (Set.inter_eq_left.mpr hsub1).symm
              rw [heq]
              refine h_no_root_conv (Set.Ioo 0 r₁)
                (fun t ⟨ht0, htr⟩ => ⟨ht0, lt_trans htr hr₁1⟩) (ioo_conv 0 r₁) ?_
              rintro t ⟨ht0, htr⟩
              refine ⟨?_, hL₂_no t ⟨ht0, lt_trans htr hr₁1⟩⟩
              rw [hL₁_fac]
              have hs₁_ne : s₁ ≠ 0 := fun h0 => by
                have hp0 : p₁ = 0 := by rw [hp₁_eq, h0, zero_mul]
                have hq0 : q₁ = 0 := by dsimp only [s₁] at h0; linarith
                exact hpq₁.elim (fun h => h hp0) (fun h => h hq0)
              exact mul_ne_zero hs₁_ne (sub_pos.mpr htr).ne'
            · have heq : U = U ∩ Set.Ioo r₁ 1 := (Set.inter_eq_left.mpr hsub2).symm
              rw [heq]
              refine h_no_root_conv (Set.Ioo r₁ 1)
                (fun t ⟨htr, ht1⟩ => ⟨lt_trans hr₁0 htr, ht1⟩) (ioo_conv r₁ 1) ?_
              rintro t ⟨htr, ht1⟩
              refine ⟨?_, hL₂_no t ⟨lt_trans hr₁0 htr, ht1⟩⟩
              rw [hL₁_fac]
              have hs₁_ne : s₁ ≠ 0 := fun h0 => by
                have hp0 : p₁ = 0 := by rw [hp₁_eq, h0, zero_mul]
                have hq0 : q₁ = 0 := by dsimp only [s₁] at h0; linarith
                exact hpq₁.elim (fun h => h hp0) (fun h => h hq0)
              exact mul_ne_zero hs₁_ne (sub_neg.mpr htr).ne
          exact rolle_zeros_le_succ (ioo_conv 0 1) hdH₁
            (finite_ncard_subset_le hZ'_sub_U (h_of_U_conv hUconv))
      · by_cases hL₂_root : ∃ r₂ ∈ Set.Ioo (0 : ℝ) 1, L₂ r₂ = 0
        · -- L₂ has root r₂ ∈ (0, 1), L₁ has NO root in (0, 1) -> U is convex!
          obtain ⟨r₂, ⟨hr₂0, hr₂1⟩, hr₂_eq⟩ := hL₂_root
          have hp₂_eq : p₂ = s₂ * r₂ := by dsimp only [L₂] at hr₂_eq; linarith
          have hL₂_fac : ∀ w : ℝ, L₂ w = s₂ * (r₂ - w) := fun w => by
            dsimp only [L₂]; rw [hp₂_eq]; ring
          have hL₁_no : ∀ t ∈ Set.Ioo (0 : ℝ) 1, L₁ t ≠ 0 := fun t ht h0 =>
            hL₁_root ⟨t, ht, h0⟩
          have hnot_both : ¬((∃ u ∈ U, u < r₂) ∧ (∃ v ∈ U, r₂ < v)) := by
            rintro ⟨⟨u, ⟨hu0, _, hu_pos⟩, hur₂⟩, ⟨v, ⟨_, hv1, hv_pos⟩, hr₂v⟩⟩
            have huv : u ≤ v := (lt_trans hur₂ hr₂v).le
            have hL₁_uv : 0 < L₁ u * L₁ v :=
              affine_mul_pos_of_no_root huv fun t ⟨hut, htv⟩ =>
                hL₁_no t ⟨lt_of_lt_of_le hu0 hut, lt_of_le_of_lt htv hv1⟩
            have hs₂_ne : s₂ ≠ 0 := fun h0 => by
              rw [hL₂_fac u, h0] at hu_pos
              linarith
            have hL₂_uv : L₂ u * L₂ v < 0 := by
              rw [hL₂_fac u, hL₂_fac v]
              have heq : (s₂ * (r₂ - u)) * (s₂ * (r₂ - v)) =
                  s₂ ^ 2 * ((r₂ - u) * (r₂ - v)) := by ring
              rw [heq]
              exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hs₂_ne)
                (mul_neg_of_pos_of_neg (by linarith) (by linarith))
            have hprod : (-(B / A) * L₁ u * L₂ u) * (-(B / A) * L₁ v * L₂ v) < 0 := by
              have heq : (-(B / A) * L₁ u * L₂ u) * (-(B / A) * L₁ v * L₂ v) =
                  (B / A) ^ 2 * (L₁ u * L₁ v) * (L₂ u * L₂ v) := by ring
              rw [heq]
              exact mul_neg_of_pos_of_neg
                (mul_pos (sq_pos_of_ne_zero (div_ne_zero hB hA)) hL₁_uv) hL₂_uv
            nlinarith
          have hU_cases : U ⊆ Set.Ioo 0 r₂ ∨ U ⊆ Set.Ioo r₂ 1 := by
            by_cases h1 : ∃ u ∈ U, u < r₂
            · refine Or.inl fun w hw => ?_
              rcases hw with ⟨hw0, hw1, hw_pos⟩
              have hw_ne : w ≠ r₂ := fun heq => by
                rw [heq, hr₂_eq] at hw_pos
                linarith
              refine ⟨hw0, ?_⟩
              by_contra! hge
              exact hnot_both ⟨h1, ⟨w, ⟨hw0, hw1, hw_pos⟩, lt_of_le_of_ne hge hw_ne.symm⟩⟩
            · refine Or.inr fun w hw => ?_
              rcases hw with ⟨hw0, hw1, hw_pos⟩
              have hw_ne : w ≠ r₂ := fun heq => by
                rw [heq, hr₂_eq] at hw_pos
                linarith
              refine ⟨?_, hw1⟩
              by_contra! hle
              exact h1 ⟨w, ⟨hw0, hw1, hw_pos⟩, lt_of_le_of_ne hle hw_ne⟩
          have hUconv : ∀ u ∈ U, ∀ v ∈ U, u ≤ v → Set.Icc u v ⊆ U := by
            rcases hU_cases with hsub1 | hsub2
            · have heq : U = U ∩ Set.Ioo 0 r₂ := (Set.inter_eq_left.mpr hsub1).symm
              rw [heq]
              refine h_no_root_conv (Set.Ioo 0 r₂)
                (fun t ⟨ht0, htr⟩ => ⟨ht0, lt_trans htr hr₂1⟩) (ioo_conv 0 r₂) ?_
              rintro t ⟨ht0, htr⟩
              refine ⟨hL₁_no t ⟨ht0, lt_trans htr hr₂1⟩, ?_⟩
              rw [hL₂_fac]
              have hs₂_ne : s₂ ≠ 0 := fun h0 => by
                have hp0 : p₂ = 0 := by rw [hp₂_eq, h0, zero_mul]
                have hq0 : q₂ = 0 := by dsimp only [s₂] at h0; linarith
                exact hpq₂.elim (fun h => h hp0) (fun h => h hq0)
              exact mul_ne_zero hs₂_ne (sub_pos.mpr htr).ne'
            · have heq : U = U ∩ Set.Ioo r₂ 1 := (Set.inter_eq_left.mpr hsub2).symm
              rw [heq]
              refine h_no_root_conv (Set.Ioo r₂ 1)
                (fun t ⟨htr, ht1⟩ => ⟨lt_trans hr₂0 htr, ht1⟩) (ioo_conv r₂ 1) ?_
              rintro t ⟨htr, ht1⟩
              refine ⟨hL₁_no t ⟨lt_trans hr₂0 htr, ht1⟩, ?_⟩
              rw [hL₂_fac]
              have hs₂_ne : s₂ ≠ 0 := fun h0 => by
                have hp0 : p₂ = 0 := by rw [hp₂_eq, h0, zero_mul]
                have hq0 : q₂ = 0 := by dsimp only [s₂] at h0; linarith
                exact hpq₂.elim (fun h => h hp0) (fun h => h hq0)
              exact mul_ne_zero hs₂_ne (sub_neg.mpr htr).ne
          exact rolle_zeros_le_succ (ioo_conv 0 1) hdH₁
            (finite_ncard_subset_le hZ'_sub_U (h_of_U_conv hUconv))
        · -- Neither L₁ nor L₂ has a root in (0, 1) -> U = U ∩ (0, 1) is convex!
          have hU_sub : U ⊆ Set.Ioo 0 1 := fun _ ⟨h0, h1, _⟩ => ⟨h0, h1⟩
          have hU_eq : U = U ∩ Set.Ioo 0 1 := (Set.inter_eq_left.mpr hU_sub).symm
          have hUconv : ∀ u ∈ U, ∀ v ∈ U, u ≤ v → Set.Icc u v ⊆ U := by
            rw [hU_eq]
            exact h_no_root_conv (Set.Ioo 0 1) subset_rfl (ioo_conv 0 1) fun t ht =>
              ⟨fun h0 => hL₁_root ⟨t, ht, h0⟩, fun h0 => hL₂_root ⟨t, ht, h0⟩⟩
          exact rolle_zeros_le_succ (ioo_conv 0 1) hdH₁
            (finite_ncard_subset_le hZ'_sub_U (h_of_U_conv hUconv))

/-- Sharp `≤ 5` Beta-trinomial zero bound on `(0, 1)`: every identically-nonzero 3-term linear
combination `∑ i, c i * w ^ (a i) * (1 - w) ^ (b i)` on `(0, 1)` with arbitrary real exponents
`a i, b i ∈ ℝ` has at most `5` zeros in `(0, 1)` (after Li–Rojas–Wang, *Discrete Comput. Geom.*
2003 [exact locator not verified offline]). -/
theorem ncard_zeros_betaTrinomial_le (c a b : Fin 3 → ℝ)
    (hne : ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 ∧
      ∑ i : Fin 3, c i * w₀ ^ (a i) * (1 - w₀) ^ (b i) ≠ 0) :
    let Z := {w : ℝ | 0 < w ∧ w < 1 ∧ ∑ i : Fin 3, c i * w ^ (a i) * (1 - w) ^ (b i) = 0}
    Z.Finite ∧ Z.ncard ≤ 5 := by
  obtain ⟨σ, hσ01, hσ12⟩ := exists_perm_fin3_mono (fun i => a i + b i)
  let c' := fun i => c (σ i)
  let a' := fun i => a (σ i)
  let b' := fun i => b (σ i)
  have hsum_eq : ∀ w : ℝ, ∑ i : Fin 3, c' i * w ^ (a' i) * (1 - w) ^ (b' i) =
      ∑ i : Fin 3, c i * w ^ (a i) * (1 - w) ^ (b i) := fun w =>
    Equiv.sum_comp σ (fun i => c i * w ^ (a i) * (1 - w) ^ (b i))
  simp_rw [← hsum_eq] at hne ⊢
  have hsum3 : ∀ w : ℝ, ∑ i : Fin 3, c' i * w ^ (a' i) * (1 - w) ^ (b' i) =
      c' 0 * w ^ (a' 0) * (1 - w) ^ (b' 0) +
        c' 1 * w ^ (a' 1) * (1 - w) ^ (b' 1) +
        c' 2 * w ^ (a' 2) * (1 - w) ^ (b' 2) := fun w => by
    rw [Fin.sum_univ_three]
  simp_rw [hsum3] at hne ⊢
  -- Handle degenerate coefficient or colliding-exponent cases via 2-term bound (≤ 2 ≤ 5)
  by_cases hc0 : c' 0 = 0
  · simp only [hc0, zero_mul, zero_add] at hne ⊢
    rcases ncard_zeros_betaTwoTerms_le (c' 1) (a' 1) (b' 1) (c' 2) (a' 2) (b' 2) hne with ⟨hf, hc⟩
    exact ⟨hf, by omega⟩
  by_cases hc1 : c' 1 = 0
  · simp only [hc1, zero_mul, add_zero] at hne ⊢
    rcases ncard_zeros_betaTwoTerms_le (c' 0) (a' 0) (b' 0) (c' 2) (a' 2) (b' 2) hne with ⟨hf, hc⟩
    exact ⟨hf, by omega⟩
  by_cases hc2 : c' 2 = 0
  · simp only [hc2, zero_mul, add_zero] at hne ⊢
    rcases ncard_zeros_betaTwoTerms_le (c' 0) (a' 0) (b' 0) (c' 1) (a' 1) (b' 1) hne with ⟨hf, hc⟩
    exact ⟨hf, by omega⟩
  by_cases heq01 : a' 0 = a' 1 ∧ b' 0 = b' 1
  · have hcomb : ∀ w : ℝ, c' 0 * w ^ (a' 0) * (1 - w) ^ (b' 0) +
        c' 1 * w ^ (a' 1) * (1 - w) ^ (b' 1) + c' 2 * w ^ (a' 2) * (1 - w) ^ (b' 2) =
        (c' 0 + c' 1) * w ^ (a' 1) * (1 - w) ^ (b' 1) +
          c' 2 * w ^ (a' 2) * (1 - w) ^ (b' 2) := fun w => by
      rw [heq01.1, heq01.2]; ring
    simp_rw [hcomb] at hne ⊢
    rcases ncard_zeros_betaTwoTerms_le (c' 0 + c' 1) (a' 1) (b' 1) (c' 2) (a' 2) (b' 2) hne with
      ⟨hf, hc⟩
    exact ⟨hf, by omega⟩
  by_cases heq12 : a' 2 = a' 1 ∧ b' 2 = b' 1
  · have hcomb : ∀ w : ℝ, c' 0 * w ^ (a' 0) * (1 - w) ^ (b' 0) +
        c' 1 * w ^ (a' 1) * (1 - w) ^ (b' 1) + c' 2 * w ^ (a' 2) * (1 - w) ^ (b' 2) =
        c' 0 * w ^ (a' 0) * (1 - w) ^ (b' 0) +
          (c' 1 + c' 2) * w ^ (a' 1) * (1 - w) ^ (b' 1) := fun w => by
      rw [heq12.1, heq12.2]; ring
    simp_rw [hcomb] at hne ⊢
    rcases ncard_zeros_betaTwoTerms_le (c' 0) (a' 0) (b' 0) (c' 1 + c' 2) (a' 1) (b' 1) hne with
      ⟨hf, hc⟩
    exact ⟨hf, by omega⟩
  by_cases heq02 : a' 2 = a' 0 ∧ b' 2 = b' 0
  · have hcomb : ∀ w : ℝ, c' 0 * w ^ (a' 0) * (1 - w) ^ (b' 0) +
        c' 1 * w ^ (a' 1) * (1 - w) ^ (b' 1) + c' 2 * w ^ (a' 2) * (1 - w) ^ (b' 2) =
        (c' 0 + c' 2) * w ^ (a' 0) * (1 - w) ^ (b' 0) +
          c' 1 * w ^ (a' 1) * (1 - w) ^ (b' 1) := fun w => by
      rw [heq02.1, heq02.2]; ring
    simp_rw [hcomb] at hne ⊢
    rcases ncard_zeros_betaTwoTerms_le (c' 0 + c' 2) (a' 0) (b' 0) (c' 1) (a' 1) (b' 1) hne with
      ⟨hf, hc⟩
    exact ⟨hf, by omega⟩
  -- Nondegenerate 3-term case: divide by middle-degree term c' 1 * w ^ (a' 1) * (1 - w) ^ (b' 1)
  let A := c' 0 / c' 1
  let B := c' 2 / c' 1
  let p₁ := a' 0 - a' 1
  let q₁ := b' 0 - b' 1
  let p₂ := a' 2 - a' 1
  let q₂ := b' 2 - b' 1
  have hfac : ∀ w : ℝ, 0 < w → w < 1 →
      c' 0 * w ^ (a' 0) * (1 - w) ^ (b' 0) +
        c' 1 * w ^ (a' 1) * (1 - w) ^ (b' 1) + c' 2 * w ^ (a' 2) * (1 - w) ^ (b' 2) =
        c' 1 * w ^ (a' 1) * (1 - w) ^ (b' 1) *
          (1 + A * w ^ p₁ * (1 - w) ^ q₁ + B * w ^ p₂ * (1 - w) ^ q₂) := by
    intro w hw0 hw1
    have h1w : 0 < 1 - w := sub_pos.mpr hw1
    have hp1 : w ^ (a' 1) * w ^ p₁ = w ^ (a' 0) := by
      rw [← Real.rpow_add hw0, add_sub_cancel]
    have hq1 : (1 - w) ^ (b' 1) * (1 - w) ^ q₁ = (1 - w) ^ (b' 0) := by
      rw [← Real.rpow_add h1w, add_sub_cancel]
    have hp2 : w ^ (a' 1) * w ^ p₂ = w ^ (a' 2) := by
      rw [← Real.rpow_add hw0, add_sub_cancel]
    have hq2 : (1 - w) ^ (b' 1) * (1 - w) ^ q₂ = (1 - w) ^ (b' 2) := by
      rw [← Real.rpow_add h1w, add_sub_cancel]
    have hcA : c' 1 * A = c' 0 := mul_div_cancel₀ _ hc1
    have hcB : c' 1 * B = c' 2 := mul_div_cancel₀ _ hc1
    calc
      c' 0 * w ^ (a' 0) * (1 - w) ^ (b' 0) +
          c' 1 * w ^ (a' 1) * (1 - w) ^ (b' 1) + c' 2 * w ^ (a' 2) * (1 - w) ^ (b' 2)
          = (c' 1 * A) * (w ^ (a' 1) * w ^ p₁) * ((1 - w) ^ (b' 1) * (1 - w) ^ q₁) +
            c' 1 * w ^ (a' 1) * (1 - w) ^ (b' 1) +
            (c' 1 * B) * (w ^ (a' 1) * w ^ p₂) * ((1 - w) ^ (b' 1) * (1 - w) ^ q₂) := by
        rw [hcA, hcB, hp1, hq1, hp2, hq2]
      _ = c' 1 * w ^ (a' 1) * (1 - w) ^ (b' 1) *
          (1 + A * w ^ p₁ * (1 - w) ^ q₁ + B * w ^ p₂ * (1 - w) ^ q₂) := by ring
  obtain ⟨w₀, hw₀0, hw₀1, hw₀ne⟩ := hne
  have hne₁ : ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 ∧
      1 + A * w₀ ^ p₁ * (1 - w₀) ^ q₁ + B * w₀ ^ p₂ * (1 - w₀) ^ q₂ ≠ 0 := by
    refine ⟨w₀, hw₀0, hw₀1, fun h0 => hw₀ne ?_⟩
    rw [hfac w₀ hw₀0 hw₀1, h0, mul_zero]
  have hpq₁ : p₁ ≠ 0 ∨ q₁ ≠ 0 := by
    by_contra! h0
    exact heq01 ⟨sub_eq_zero.mp h0.1, sub_eq_zero.mp h0.2⟩
  have hpq₂ : p₂ ≠ 0 ∨ q₂ ≠ 0 := by
    by_contra! h0
    exact heq12 ⟨sub_eq_zero.mp h0.1, sub_eq_zero.mp h0.2⟩
  have hpq₁₂ : p₂ - p₁ ≠ 0 ∨ q₂ - q₁ ≠ 0 := by
    by_contra! h0
    exact heq02 ⟨by dsimp only [p₁, p₂] at h0; linarith [h0.1],
      by dsimp only [q₁, q₂] at h0; linarith [h0.2]⟩
  have hs₁ : p₁ + q₁ ≤ 0 := by
    dsimp only [p₁, q₁, a', b']
    linarith [hσ01]
  have hs₂ : 0 ≤ p₂ + q₂ := by
    dsimp only [p₂, q₂, a', b']
    linarith [hσ12]
  have hnorm := ncard_zeros_normalizedBetaTrinomial_le A B p₁ q₁ p₂ q₂
    (div_ne_zero hc0 hc1) (div_ne_zero hc2 hc1) hpq₁ hpq₂ hpq₁₂ hs₁ hs₂ hne₁
  refine finite_ncard_subset_le ?_ hnorm
  rintro w ⟨hw0, hw1, hz⟩
  rw [hfac w hw0 hw1, mul_eq_zero] at hz
  have hmid_ne : c' 1 * w ^ (a' 1) * (1 - w) ^ (b' 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc1 (Real.rpow_pos_of_pos hw0 _).ne')
      (Real.rpow_pos_of_pos (sub_pos.mpr hw1) _).ne'
  exact ⟨⟨hw0, hw1⟩, hz.resolve_left hmid_ne⟩

private lemma univ_conv :
    ∀ u ∈ (Set.univ : Set ℝ), ∀ v ∈ (Set.univ : Set ℝ), u ≤ v → Set.Icc u v ⊆ Set.univ :=
  fun _ _ _ _ _ _ _ => trivial

private lemma ncard_zeros_expTrinomial_of_deriv_ne_le (γ μ : Fin 3 → ℝ) {t₀ : ℝ}
    (ht₀ : ∑ j : Fin 3, γ j * Real.exp (μ j * t₀) = 0)
    (hd₀ : ∑ j : Fin 3, γ j * μ j * Real.exp (μ j * t₀) ≠ 0) :
    let S := {t : ℝ | ∑ j : Fin 3, γ j * Real.exp (μ j * t) = 0}
    S.Finite ∧ S.ncard ≤ 2 := by
  let p₁ := μ 1 - μ 0
  let p₂ := μ 2 - μ 0
  let h₁ := fun t : ℝ => γ 0 + γ 1 * Real.exp (p₁ * t) + γ 2 * Real.exp (p₂ * t)
  let A₁ := γ 1 * p₁
  let B₁ := γ 2 * p₂
  let h₁' := fun t : ℝ => A₁ * Real.exp (p₁ * t) + B₁ * Real.exp (p₂ * t)
  have hfac : ∀ t : ℝ, ∑ j : Fin 3, γ j * Real.exp (μ j * t) =
      Real.exp (μ 0 * t) * h₁ t := by
    intro t
    rw [Fin.sum_univ_three]
    dsimp only [h₁, p₁, p₂]
    have he1 : Real.exp (μ 0 * t) * Real.exp ((μ 1 - μ 0) * t) = Real.exp (μ 1 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (μ 0 * t) * Real.exp ((μ 2 - μ 0) * t) = Real.exp (μ 2 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      γ 0 * Real.exp (μ 0 * t) + γ 1 * Real.exp (μ 1 * t) + γ 2 * Real.exp (μ 2 * t)
          = γ 0 * Real.exp (μ 0 * t) +
            γ 1 * (Real.exp (μ 0 * t) * Real.exp ((μ 1 - μ 0) * t)) +
            γ 2 * (Real.exp (μ 0 * t) * Real.exp ((μ 2 - μ 0) * t)) := by rw [he1, he2]
      _ = Real.exp (μ 0 * t) *
          (γ 0 + γ 1 * Real.exp ((μ 1 - μ 0) * t) + γ 2 * Real.exp ((μ 2 - μ 0) * t)) := by ring
  have hd_h₁ : ∀ t : ℝ, HasDerivAt h₁ (h₁' t) t := by
    intro t
    have hd1 := (((hasDerivAt_id' t).const_mul p₁).exp).const_mul (γ 1)
    have hd2 := (((hasDerivAt_id' t).const_mul p₂).exp).const_mul (γ 2)
    convert (hd1.const_add (γ 0)).fun_add hd2 using 1
    dsimp only [h₁', A₁, B₁]
    ring
  have hh₁'_ne : h₁' t₀ ≠ 0 := by
    intro hh₁'0
    apply hd₀
    have hid : ∑ j : Fin 3, γ j * μ j * Real.exp (μ j * t₀) =
        μ 0 * (∑ j : Fin 3, γ j * Real.exp (μ j * t₀)) + Real.exp (μ 0 * t₀) * h₁' t₀ := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      dsimp only [h₁', A₁, B₁, p₁, p₂]
      have he1 : Real.exp (μ 0 * t₀) * Real.exp ((μ 1 - μ 0) * t₀) = Real.exp (μ 1 * t₀) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (μ 0 * t₀) * Real.exp ((μ 2 - μ 0) * t₀) = Real.exp (μ 2 * t₀) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        γ 0 * μ 0 * Real.exp (μ 0 * t₀) + γ 1 * μ 1 * Real.exp (μ 1 * t₀) +
            γ 2 * μ 2 * Real.exp (μ 2 * t₀)
            = γ 0 * μ 0 * Real.exp (μ 0 * t₀) +
              γ 1 * μ 1 * (Real.exp (μ 0 * t₀) * Real.exp ((μ 1 - μ 0) * t₀)) +
              γ 2 * μ 2 * (Real.exp (μ 0 * t₀) * Real.exp ((μ 2 - μ 0) * t₀)) := by
          rw [he1, he2]
        _ = μ 0 * (γ 0 * Real.exp (μ 0 * t₀) +
              γ 1 * (Real.exp (μ 0 * t₀) * Real.exp ((μ 1 - μ 0) * t₀)) +
              γ 2 * (Real.exp (μ 0 * t₀) * Real.exp ((μ 2 - μ 0) * t₀))) +
            Real.exp (μ 0 * t₀) * (γ 1 * (μ 1 - μ 0) * Real.exp ((μ 1 - μ 0) * t₀) +
              γ 2 * (μ 2 - μ 0) * Real.exp ((μ 2 - μ 0) * t₀)) := by ring
        _ = μ 0 * (γ 0 * Real.exp (μ 0 * t₀) + γ 1 * Real.exp (μ 1 * t₀) +
              γ 2 * Real.exp (μ 2 * t₀)) +
            Real.exp (μ 0 * t₀) * (γ 1 * (μ 1 - μ 0) * Real.exp ((μ 1 - μ 0) * t₀) +
              γ 2 * (μ 2 - μ 0) * Real.exp ((μ 2 - μ 0) * t₀)) := by rw [he1, he2]
    rw [hid, ht₀, hh₁'0, mul_zero, mul_zero, add_zero]
  let r := p₂ - p₁
  let g := fun t : ℝ => A₁ + B₁ * Real.exp (r * t)
  have hh₁'_fac : ∀ t : ℝ, h₁' t = Real.exp (p₁ * t) * g t := by
    intro t
    dsimp only [h₁', g, r]
    have her : Real.exp (p₁ * t) * Real.exp ((p₂ - p₁) * t) = Real.exp (p₂ * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      A₁ * Real.exp (p₁ * t) + B₁ * Real.exp (p₂ * t)
          = A₁ * Real.exp (p₁ * t) + B₁ * (Real.exp (p₁ * t) * Real.exp ((p₂ - p₁) * t)) := by
        rw [her]
      _ = Real.exp (p₁ * t) * (A₁ + B₁ * Real.exp ((p₂ - p₁) * t)) := by ring
  have hg_t₀ : g t₀ ≠ 0 := fun hg0 => hh₁'_ne (by rw [hh₁'_fac t₀, hg0, mul_zero])
  have hbd_h₁' : {t ∈ (Set.univ : Set ℝ) | h₁' t = 0}.Finite ∧
      {t ∈ (Set.univ : Set ℝ) | h₁' t = 0}.ncard ≤ 1 := by
    have hsub_g : {t ∈ (Set.univ : Set ℝ) | h₁' t = 0} ⊆
        {t ∈ (Set.univ : Set ℝ) | g t = 0} := by
      rintro t ⟨_, hz⟩
      rw [hh₁'_fac t, mul_eq_zero] at hz
      exact ⟨trivial, hz.resolve_left (Real.exp_ne_zero _)⟩
    refine finite_ncard_subset_le hsub_g ?_
    rcases eq_or_ne (B₁ * r) 0 with hBr | hBr
    · have hemp : {t ∈ (Set.univ : Set ℝ) | g t = 0} = ∅ := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_empty_iff_false, iff_false]
        intro hgt
        apply hg_t₀
        dsimp only [g] at hgt ⊢
        rcases mul_eq_zero.mp hBr with hB0 | hr0
        · rw [hB0, zero_mul] at hgt ⊢
          exact hgt
        · rw [hr0, zero_mul] at hgt ⊢
          exact hgt
      rw [hemp]
      exact ⟨Set.finite_empty, by simp⟩
    · let g' := fun t : ℝ => B₁ * r * Real.exp (r * t)
      have hdg : ∀ t ∈ (Set.univ : Set ℝ), HasDerivAt g (g' t) t := by
        intro t _
        have hd := ((((hasDerivAt_id' t).const_mul r).exp).const_mul B₁).const_add A₁
        convert hd using 1
        dsimp only [g']
        ring
      have hg'_emp : {t ∈ (Set.univ : Set ℝ) | g' t = 0} = ∅ := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_empty_iff_false, iff_false]
        exact mul_ne_zero hBr (Real.exp_ne_zero _)
      refine rolle_zeros_le_succ univ_conv hdg ?_
      rw [hg'_emp]
      exact ⟨Set.finite_empty, by simp⟩
  have hbd_h₁ := rolle_zeros_le_succ univ_conv (fun t _ => hd_h₁ t) hbd_h₁'
  refine finite_ncard_subset_le ?_ hbd_h₁
  intro t ht
  rw [Set.mem_ofPred_eq, hfac t, mul_eq_zero] at ht
  exact ⟨trivial, ht.resolve_left (Real.exp_ne_zero _)⟩

private lemma finite_ncard_fst_fibers_aux (W : Set (ℝ × ℝ)) (k : ℕ) :
    ∀ (S : Set ℝ), S.Finite →
      (∀ s ∈ S, {τ : ℝ | (s, τ) ∈ W}.Finite ∧ {τ : ℝ | (s, τ) ∈ W}.ncard ≤ k) →
      {p ∈ W | p.fst ∈ S}.Finite ∧ {p ∈ W | p.fst ∈ S}.ncard ≤ S.ncard * k := by
  intro S hSf
  induction S, hSf using Set.Finite.induction_on with
  | empty =>
    intro _
    have hemp : {p ∈ W | p.fst ∈ (∅ : Set ℝ)} = ∅ := by
      ext p; simp
    rw [hemp]
    exact ⟨Set.finite_empty, by simp⟩
  | @insert a t hat ht ih =>
    intro hfib
    have hsub : {p ∈ W | p.fst ∈ insert a t} ⊆
        {p ∈ W | p.fst = a} ∪ {p ∈ W | p.fst ∈ t} := by
      rintro p ⟨hpW, hpfst⟩
      rcases Set.mem_insert_iff.mp hpfst with hpa | hpt
      · exact Or.inl ⟨hpW, hpa⟩
      · exact Or.inr ⟨hpW, hpt⟩
    have hbd_a : {p ∈ W | p.fst = a}.Finite ∧ {p ∈ W | p.fst = a}.ncard ≤ k := by
      refine finite_ncard_of_injOn Prod.snd ?_ ?_ (hfib a (Set.mem_insert a t))
      · rintro ⟨s, τ⟩ ⟨hpW, rfl⟩
        exact hpW
      · rintro ⟨s₁, τ₁⟩ ⟨_, rfl⟩ ⟨s₂, τ₂⟩ ⟨_, rfl⟩ hτ
        dsimp only at hτ
        exact Prod.ext rfl hτ
    have hbd_t := ih fun s hs => hfib s (Set.mem_insert_of_mem a hs)
    rcases finite_ncard_subset_le hsub (finite_ncard_union_le hbd_a hbd_t) with ⟨hf, hc⟩
    rw [Set.ncard_insert_of_notMem hat ht]
    exact ⟨hf, by nlinarith⟩

private lemma finite_ncard_fst_fibers_le {W : Set (ℝ × ℝ)} {S₀ : Set ℝ} {m k : ℕ}
    (hS₀ : S₀.Finite ∧ S₀.ncard ≤ m)
    (hfst : ∀ p ∈ W, p.fst ∈ S₀)
    (hfib : ∀ s ∈ S₀, {τ : ℝ | (s, τ) ∈ W}.Finite ∧ {τ : ℝ | (s, τ) ∈ W}.ncard ≤ k) :
    W.Finite ∧ W.ncard ≤ m * k := by
  rcases hS₀ with ⟨hS₀f, hS₀c⟩
  rcases finite_ncard_fst_fibers_aux W k S₀ hS₀f hfib with ⟨hf, hc⟩
  have hsub : W ⊆ {p ∈ W | p.fst ∈ S₀} := fun p hp => ⟨hp, hfst p hp⟩
  refine finite_ncard_subset_le hsub ⟨hf, hc.trans (Nat.mul_le_mul_right k hS₀c)⟩

private noncomputable def expTrin (c a b : Fin 3 → ℝ) (u₀ u₁ : ℝ) : ℝ :=
  ∑ j : Fin 3, c j * Real.exp (a j * u₀ + b j * u₁)

private noncomputable def d0ExpTrin (c a b : Fin 3 → ℝ) (u₀ u₁ : ℝ) : ℝ :=
  ∑ j : Fin 3, c j * a j * Real.exp (a j * u₀ + b j * u₁)

private noncomputable def d1ExpTrin (c a b : Fin 3 → ℝ) (u₀ u₁ : ℝ) : ℝ :=
  ∑ j : Fin 3, c j * b j * Real.exp (a j * u₀ + b j * u₁)

private noncomputable def detLogJac (c₀ a₀ b₀ c₁ a₁ b₁ : Fin 3 → ℝ) (u₀ u₁ : ℝ) : ℝ :=
  d0ExpTrin c₀ a₀ b₀ u₀ u₁ * d1ExpTrin c₁ a₁ b₁ u₀ u₁ -
    d1ExpTrin c₀ a₀ b₀ u₀ u₁ * d0ExpTrin c₁ a₁ b₁ u₀ u₁

private noncomputable def logZeroSet (c₀ a₀ b₀ c₁ a₁ b₁ : Fin 3 → ℝ) : Set (ℝ × ℝ) :=
  {u : ℝ × ℝ | expTrin c₀ a₀ b₀ u.fst u.snd = 0 ∧
    expTrin c₁ a₁ b₁ u.fst u.snd = 0 ∧
    detLogJac c₀ a₀ b₀ c₁ a₁ b₁ u.fst u.snd ≠ 0}

private lemma logZeroSet_perm0 (σ : Equiv.Perm (Fin 3)) (c₀ a₀ b₀ c₁ a₁ b₁ : Fin 3 → ℝ) :
    logZeroSet (fun j => c₀ (σ j)) (fun j => a₀ (σ j)) (fun j => b₀ (σ j)) c₁ a₁ b₁ =
      logZeroSet c₀ a₀ b₀ c₁ a₁ b₁ := by
  ext ⟨u₀, u₁⟩
  have he : expTrin (fun j => c₀ (σ j)) (fun j => a₀ (σ j)) (fun j => b₀ (σ j)) u₀ u₁ =
      expTrin c₀ a₀ b₀ u₀ u₁ :=
    Equiv.sum_comp σ (fun j => c₀ j * Real.exp (a₀ j * u₀ + b₀ j * u₁))
  have hd0 : d0ExpTrin (fun j => c₀ (σ j)) (fun j => a₀ (σ j)) (fun j => b₀ (σ j)) u₀ u₁ =
      d0ExpTrin c₀ a₀ b₀ u₀ u₁ :=
    Equiv.sum_comp σ (fun j => c₀ j * a₀ j * Real.exp (a₀ j * u₀ + b₀ j * u₁))
  have hd1 : d1ExpTrin (fun j => c₀ (σ j)) (fun j => a₀ (σ j)) (fun j => b₀ (σ j)) u₀ u₁ =
      d1ExpTrin c₀ a₀ b₀ u₀ u₁ :=
    Equiv.sum_comp σ (fun j => c₀ j * b₀ j * Real.exp (a₀ j * u₀ + b₀ j * u₁))
  simp only [logZeroSet, Set.mem_ofPred_eq, detLogJac, he, hd0, hd1]

private lemma hasDerivAt_expTrin_comp (c a b : Fin 3 → ℝ) {φ₀ φ₁ : ℝ → ℝ} {φ₀' φ₁' t : ℝ}
    (hd0 : HasDerivAt φ₀ φ₀' t) (hd1 : HasDerivAt φ₁ φ₁' t) :
    HasDerivAt (fun s => expTrin c a b (φ₀ s) (φ₁ s))
      (d0ExpTrin c a b (φ₀ t) (φ₁ t) * φ₀' + d1ExpTrin c a b (φ₀ t) (φ₁ t) * φ₁') t := by
  have hterm : ∀ j : Fin 3, HasDerivAt
      (fun s => c j * Real.exp (a j * φ₀ s + b j * φ₁ s))
      (c j * (Real.exp (a j * φ₀ t + b j * φ₁ t) * (a j * φ₀' + b j * φ₁'))) t := fun j =>
    (((hd0.const_mul (a j)).fun_add (hd1.const_mul (b j))).exp).const_mul (c j)
  have heq : (fun s => expTrin c a b (φ₀ s) (φ₁ s)) = fun s =>
      c 0 * Real.exp (a 0 * φ₀ s + b 0 * φ₁ s) +
        c 1 * Real.exp (a 1 * φ₀ s + b 1 * φ₁ s) +
        c 2 * Real.exp (a 2 * φ₀ s + b 2 * φ₁ s) := by
    ext s
    simp only [expTrin, Fin.sum_univ_three]
  rw [heq]
  convert ((hterm 0).fun_add (hterm 1)).fun_add (hterm 2) using 1
  simp only [d0ExpTrin, d1ExpTrin, Fin.sum_univ_three]
  ring

private lemma det_eq_zero_of_common_ker {d₀₀ d₀₁ d₁₀ d₁₁ v₀ v₁ : ℝ}
    (hk0 : d₀₀ * v₀ + d₀₁ * v₁ = 0) (hk1 : d₁₀ * v₀ + d₁₁ * v₁ = 0)
    (hv : v₀ ≠ 0 ∨ v₁ ≠ 0) : d₀₀ * d₁₁ - d₀₁ * d₁₀ = 0 := by
  rcases hv with hv0 | hv1
  · have hmul : (d₀₀ * d₁₁ - d₀₁ * d₁₀) * v₀ =
        (d₀₀ * v₀ + d₀₁ * v₁) * d₁₁ - (d₁₀ * v₀ + d₁₁ * v₁) * d₀₁ := by ring
    rw [hk0, hk1, zero_mul, zero_mul, sub_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right hv0
  · have hmul : (d₀₀ * d₁₁ - d₀₁ * d₁₀) * v₁ =
        (d₁₀ * v₀ + d₁₁ * v₁) * d₀₀ - (d₀₀ * v₀ + d₀₁ * v₁) * d₁₀ := by ring
    rw [hk0, hk1, zero_mul, zero_mul, sub_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right hv1

private lemma deriv_eq_zero_of_eq_zero_on_Ioo {F : ℝ → ℝ} {f' w₀ : ℝ}
    (hw₀0 : 0 < w₀) (hw₀1 : w₀ < 1)
    (hd : HasDerivAt F f' w₀) (hz : ∀ w ∈ Set.Ioo (0 : ℝ) 1, F w = 0) : f' = 0 := by
  have hev : F =ᶠ[nhds w₀] fun _ : ℝ => (0 : ℝ) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hw₀0 hw₀1) hz
  exact hd.unique ((hasDerivAt_const w₀ (0 : ℝ)).congr_of_eventuallyEq hev)

private lemma ncard_logZeros_case1_le (c₀ a₀ b₀ c₁ a₁ b₁ : Fin 3 → ℝ)
    (hdeg : c₀ 1 = 0 ∨ c₀ 2 = 0 ∨
      (a₀ 1 - a₀ 0) * (b₀ 2 - b₀ 0) - (a₀ 2 - a₀ 0) * (b₀ 1 - b₀ 0) = 0)
    (hneZ : (logZeroSet c₀ a₀ b₀ c₁ a₁ b₁).Nonempty) :
    (logZeroSet c₀ a₀ b₀ c₁ a₁ b₁).Finite ∧ (logZeroSet c₀ a₀ b₀ c₁ a₁ b₁).ncard ≤ 5 := by
  let α₁ := a₀ 1 - a₀ 0
  let β₁ := b₀ 1 - b₀ 0
  let α₂ := a₀ 2 - a₀ 0
  let β₂ := b₀ 2 - b₀ 0
  obtain ⟨⟨u₀₀, u₀₁⟩, hu₀_f0, _, hu₀_det⟩ := hneZ
  have h_has_dir : (c₀ 1 ≠ 0 ∧ (α₁ ≠ 0 ∨ β₁ ≠ 0)) ∨ (c₀ 2 ≠ 0 ∧ (α₂ ≠ 0 ∨ β₂ ≠ 0)) := by
    by_contra! hnone
    rcases hnone with ⟨h1, h2⟩
    have h1_c : c₀ 1 = 0 ∨ (a₀ 1 = a₀ 0 ∧ b₀ 1 = b₀ 0) := by
      by_cases hc1 : c₀ 1 = 0
      · exact Or.inl hc1
      · obtain ⟨ha, hb⟩ := h1 hc1
        exact Or.inr ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb⟩
    have h2_c : c₀ 2 = 0 ∨ (a₀ 2 = a₀ 0 ∧ b₀ 2 = b₀ 0) := by
      by_cases hc2 : c₀ 2 = 0
      · exact Or.inl hc2
      · obtain ⟨ha, hb⟩ := h2 hc2
        exact Or.inr ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb⟩
    have hd0_eq : d0ExpTrin c₀ a₀ b₀ u₀₀ u₀₁ = a₀ 0 * expTrin c₀ a₀ b₀ u₀₀ u₀₁ := by
      simp only [d0ExpTrin, expTrin, Fin.sum_univ_three]
      rcases h1_c with hc1 | ⟨ha1, hb1⟩ <;> rcases h2_c with hc2 | ⟨ha2, hb2⟩
      · simp only [hc1, hc2, zero_mul, add_zero]; ring
      · simp only [hc1, zero_mul, add_zero, ha2, hb2]; ring
      · simp only [hc2, zero_mul, add_zero, ha1, hb1]; ring
      · simp only [ha1, hb1, ha2, hb2]; ring
    have hd1_eq : d1ExpTrin c₀ a₀ b₀ u₀₀ u₀₁ = b₀ 0 * expTrin c₀ a₀ b₀ u₀₀ u₀₁ := by
      simp only [d1ExpTrin, expTrin, Fin.sum_univ_three]
      rcases h1_c with hc1 | ⟨ha1, hb1⟩ <;> rcases h2_c with hc2 | ⟨ha2, hb2⟩
      · simp only [hc1, hc2, zero_mul, add_zero]; ring
      · simp only [hc1, zero_mul, add_zero, ha2, hb2]; ring
      · simp only [hc2, zero_mul, add_zero, ha1, hb1]; ring
      · simp only [ha1, hb1, ha2, hb2]; ring
    apply hu₀_det
    simp only [detLogJac, hd0_eq, hd1_eq, hu₀_f0, mul_zero, zero_mul, sub_self]
  -- Extract 1D subspace direction (v₀, v₁) ≠ (0, 0) and scalars λ₁, λ₂
  have hex_dir : ∃ v₀ v₁ lam₁ lam₂ : ℝ, (v₀ ≠ 0 ∨ v₁ ≠ 0) ∧
      (∀ u₀ u₁ : ℝ, c₀ 1 * Real.exp (α₁ * u₀ + β₁ * u₁) =
        c₀ 1 * Real.exp (lam₁ * (v₀ * u₀ + v₁ * u₁))) ∧
      (∀ u₀ u₁ : ℝ, c₀ 2 * Real.exp (α₂ * u₀ + β₂ * u₁) =
        c₀ 2 * Real.exp (lam₂ * (v₀ * u₀ + v₁ * u₁))) := by
    by_cases h1 : c₀ 1 ≠ 0 ∧ (α₁ ≠ 0 ∨ β₁ ≠ 0)
    · rcases h1 with ⟨hc1, hαβ1⟩
      rcases eq_or_ne (c₀ 2) 0 with hc2 | hc2
      · refine ⟨α₁, β₁, 1, 0, hαβ1, fun u₀ u₁ => by rw [one_mul], fun u₀ u₁ => ?_⟩
        rw [hc2, zero_mul, zero_mul]
      · have hδ0 : α₁ * β₂ - α₂ * β₁ = 0 :=
          (hdeg.resolve_left hc1).resolve_left hc2
        let lam₂ : ℝ := if α₁ ≠ 0 then α₂ / α₁ else β₂ / β₁
        have hlam₂ : α₂ = lam₂ * α₁ ∧ β₂ = lam₂ * β₁ := by
          rcases eq_or_ne α₁ 0 with hα1 | hα1
          · have hβ1 : β₁ ≠ 0 := hαβ1.resolve_left (not_not.mpr hα1)
            have hα2 : α₂ = 0 := by
              have hq : 0 * β₂ - α₂ * β₁ = 0 := by simpa only [hα1] using hδ0
              exact (mul_eq_zero.mp (by linarith)).resolve_right hβ1
            simp only [lam₂, hα1, ne_eq, not_true_eq_false, ite_false, hα2, mul_zero, true_and]
            exact (div_mul_cancel₀ β₂ hβ1).symm
          · simp only [lam₂, ne_eq, hα1, not_false_eq_true, ite_true]
            refine ⟨(div_mul_cancel₀ α₂ hα1).symm, ?_⟩
            have hq : α₁ * β₂ = α₂ * β₁ := sub_eq_zero.mp hδ0
            calc
              β₂ = (α₁ * β₂) / α₁ := (mul_div_cancel_left₀ β₂ hα1).symm
              _ = (α₂ * β₁) / α₁ := by rw [hq]
              _ = α₂ / α₁ * β₁ := by ring
        refine ⟨α₁, β₁, 1, lam₂, hαβ1, fun u₀ u₁ => by rw [one_mul], fun u₀ u₁ => ?_⟩
        congr 2
        rw [hlam₂.1, hlam₂.2]
        ring
    · rcases h_has_dir.resolve_left h1 with ⟨_, hαβ2⟩
      refine ⟨α₂, β₂, 0, 1, hαβ2, fun u₀ u₁ => ?_, fun u₀ u₁ => by rw [one_mul]⟩
      rcases eq_or_ne (c₀ 1) 0 with hc1 | hc1
      · rw [hc1, zero_mul, zero_mul]
      · have h00 : α₁ = 0 ∧ β₁ = 0 := by
          by_contra hne0
          exact h1 ⟨hc1, by tauto⟩
        rw [h00.1, h00.2]
        simp only [zero_mul, add_zero]
  obtain ⟨v₀, v₁, lam₁, lam₂, hv_ne, hterm1, hterm2⟩ := hex_dir
  let μ₀ : Fin 3 → ℝ
    | 0 => 0
    | 1 => lam₁
    | 2 => lam₂
  let g₀ := fun s : ℝ => ∑ j : Fin 3, c₀ j * Real.exp (μ₀ j * s)
  have hexp0_fac : ∀ u₀ u₁ : ℝ, expTrin c₀ a₀ b₀ u₀ u₁ =
      Real.exp (a₀ 0 * u₀ + b₀ 0 * u₁) * g₀ (v₀ * u₀ + v₁ * u₁) := by
    intro u₀ u₁
    simp only [expTrin, g₀, Fin.sum_univ_three, μ₀, zero_mul, Real.exp_zero, mul_one]
    have he1 : Real.exp (a₀ 0 * u₀ + b₀ 0 * u₁) * Real.exp (α₁ * u₀ + β₁ * u₁) =
        Real.exp (a₀ 1 * u₀ + b₀ 1 * u₁) := by
      rw [← Real.exp_add]; congr 1; dsimp only [α₁, β₁]; ring
    have he2 : Real.exp (a₀ 0 * u₀ + b₀ 0 * u₁) * Real.exp (α₂ * u₀ + β₂ * u₁) =
        Real.exp (a₀ 2 * u₀ + b₀ 2 * u₁) := by
      rw [← Real.exp_add]; congr 1; dsimp only [α₂, β₂]; ring
    have ht1 := hterm1 u₀ u₁
    have ht2 := hterm2 u₀ u₁
    calc
      c₀ 0 * Real.exp (a₀ 0 * u₀ + b₀ 0 * u₁) + c₀ 1 * Real.exp (a₀ 1 * u₀ + b₀ 1 * u₁) +
          c₀ 2 * Real.exp (a₀ 2 * u₀ + b₀ 2 * u₁)
          = c₀ 0 * Real.exp (a₀ 0 * u₀ + b₀ 0 * u₁) +
            Real.exp (a₀ 0 * u₀ + b₀ 0 * u₁) * (c₀ 1 * Real.exp (α₁ * u₀ + β₁ * u₁)) +
            Real.exp (a₀ 0 * u₀ + b₀ 0 * u₁) * (c₀ 2 * Real.exp (α₂ * u₀ + β₂ * u₁)) := by
        rw [← he1, ← he2]; ring
      _ = Real.exp (a₀ 0 * u₀ + b₀ 0 * u₁) *
          (c₀ 0 + c₀ 1 * Real.exp (lam₁ * (v₀ * u₀ + v₁ * u₁)) +
            c₀ 2 * Real.exp (lam₂ * (v₀ * u₀ + v₁ * u₁))) := by
        rw [ht1, ht2]; ring
  let N := v₀ ^ 2 + v₁ ^ 2
  have hN_pos : 0 < N := by
    rcases hv_ne with hv0 | hv1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv0) (sq_nonneg v₁)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg v₀) (sq_pos_of_ne_zero hv1)
  have hN_ne : N ≠ 0 := hN_pos.ne'
  let U₀ := fun s τ : ℝ => (v₀ * s - v₁ * τ) / N
  let U₁ := fun s τ : ℝ => (v₁ * s + v₀ * τ) / N
  let toST := fun u : ℝ × ℝ => (v₀ * u.fst + v₁ * u.snd, -v₁ * u.fst + v₀ * u.snd)
  have hU_toST : ∀ u₀ u₁ : ℝ,
      U₀ (v₀ * u₀ + v₁ * u₁) (-v₁ * u₀ + v₀ * u₁) = u₀ ∧
        U₁ (v₀ * u₀ + v₁ * u₁) (-v₁ * u₀ + v₀ * u₁) = u₁ := by
    intro u₀ u₁
    dsimp only [U₀, U₁]
    refine ⟨?_, ?_⟩ <;> · field_simp [hN_ne]; dsimp only [N]; ring
  have hv_U : ∀ s τ : ℝ, v₀ * U₀ s τ + v₁ * U₁ s τ = s := by
    intro s τ
    dsimp only [U₀, U₁]
    field_simp [hN_ne]
    dsimp only [N]
    ring
  let W : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | (U₀ p.fst p.snd, U₁ p.fst p.snd) ∈ logZeroSet c₀ a₀ b₀ c₁ a₁ b₁}
  -- Along any (s, τ) ∈ W, g₀ s = 0 and row 0 of LogJac annihilates (-v₁, v₀)
  have hW_ker0 : ∀ s τ : ℝ, (s, τ) ∈ W →
      g₀ s = 0 ∧
        d0ExpTrin c₀ a₀ b₀ (U₀ s τ) (U₁ s τ) * (-v₁) +
          d1ExpTrin c₀ a₀ b₀ (U₀ s τ) (U₁ s τ) * v₀ = 0 := by
    rintro s τ ⟨hf0, _, _⟩
    dsimp only at hf0
    have hg0_s : g₀ s = 0 := by
      rw [hexp0_fac (U₀ s τ) (U₁ s τ), hv_U s τ, mul_eq_zero] at hf0
      exact hf0.resolve_left (Real.exp_ne_zero _)
    refine ⟨hg0_s, ?_⟩
    have hconst_τ : ∀ τ' : ℝ, expTrin c₀ a₀ b₀ (U₀ s τ') (U₁ s τ') = 0 := by
      intro τ'
      rw [hexp0_fac (U₀ s τ') (U₁ s τ'), hv_U s τ', hg0_s, mul_zero]
    have hdU₀ : HasDerivAt (fun τ' => U₀ s τ') (-v₁ / N) τ := by
      dsimp only [U₀]
      convert ((hasDerivAt_const τ (v₀ * s)).fun_sub
        ((hasDerivAt_id' τ).const_mul v₁)).div_const N using 1
      ring
    have hdU₁ : HasDerivAt (fun τ' => U₁ s τ') (v₀ / N) τ := by
      dsimp only [U₁]
      convert ((hasDerivAt_const τ (v₁ * s)).fun_add
        ((hasDerivAt_id' τ).const_mul v₀)).div_const N using 1
      ring
    have hd_comp := hasDerivAt_expTrin_comp c₀ a₀ b₀ hdU₀ hdU₁
    rw [funext hconst_τ] at hd_comp
    have h0 := hd_comp.unique (hasDerivAt_const τ (0 : ℝ))
    field_simp [hN_ne] at h0
    linarith
  -- Show g₀' s₀ ≠ 0 at (s₀, τ₀) = toST (u₀₀, u₀₁) ∈ W
  let s₀ := v₀ * u₀₀ + v₁ * u₀₁
  let τ₀ := -v₁ * u₀₀ + v₀ * u₀₁
  have hmem_W₀ : (s₀, τ₀) ∈ W := by
    dsimp only [W, s₀, τ₀]
    rw [Set.mem_ofPred_eq]
    dsimp only
    rw [(hU_toST u₀₀ u₀₁).1, (hU_toST u₀₀ u₀₁).2]
    exact ⟨hu₀_f0, ‹_›, hu₀_det⟩
  rcases hW_ker0 s₀ τ₀ hmem_W₀ with ⟨hg₀_s₀, hker0_s₀⟩
  have hg₀'_s₀ : ∑ j : Fin 3, c₀ j * μ₀ j * Real.exp (μ₀ j * s₀) ≠ 0 := by
    intro hg0'
    -- Differentiate expTrin c₀ a₀ b₀ (U₀ · τ₀) (U₁ · τ₀) = exp(...) * g₀ at s₀
    have hdU₀ : HasDerivAt (fun s' => U₀ s' τ₀) (v₀ / N) s₀ := by
      dsimp only [U₀]
      convert (((hasDerivAt_id' s₀).const_mul v₀).fun_sub
        (hasDerivAt_const s₀ (v₁ * τ₀))).div_const N using 1
      ring
    have hdU₁ : HasDerivAt (fun s' => U₁ s' τ₀) (v₁ / N) s₀ := by
      dsimp only [U₁]
      convert (((hasDerivAt_id' s₀).const_mul v₁).fun_add
        (hasDerivAt_const s₀ (v₀ * τ₀))).div_const N using 1
      ring
    have hd_lhs := hasDerivAt_expTrin_comp c₀ a₀ b₀ hdU₀ hdU₁
    have hd_exp : HasDerivAt (fun s' => Real.exp (a₀ 0 * U₀ s' τ₀ + b₀ 0 * U₁ s' τ₀))
        (Real.exp (a₀ 0 * U₀ s₀ τ₀ + b₀ 0 * U₁ s₀ τ₀) *
          (a₀ 0 * (v₀ / N) + b₀ 0 * (v₁ / N))) s₀ :=
      (((hdU₀.const_mul (a₀ 0)).fun_add (hdU₁.const_mul (b₀ 0))).exp)
    have hd_g₀ : HasDerivAt g₀ (∑ j : Fin 3, c₀ j * μ₀ j * Real.exp (μ₀ j * s₀)) s₀ := by
      have hterm : ∀ j : Fin 3, HasDerivAt (fun s' => c₀ j * Real.exp (μ₀ j * s'))
          (c₀ j * (Real.exp (μ₀ j * s₀) * (μ₀ j * 1))) s₀ := fun j =>
        (((hasDerivAt_id' s₀).const_mul (μ₀ j)).exp).const_mul (c₀ j)
      have heq : g₀ = fun s' => c₀ 0 * Real.exp (μ₀ 0 * s') +
          c₀ 1 * Real.exp (μ₀ 1 * s') + c₀ 2 * Real.exp (μ₀ 2 * s') := by
        ext s'; simp only [g₀, Fin.sum_univ_three]
      rw [heq]
      convert ((hterm 0).fun_add (hterm 1)).fun_add (hterm 2) using 1
      rw [Fin.sum_univ_three]
      ring
    have hd_rhs := hd_exp.fun_mul hd_g₀
    have heq_fn : (fun s' => expTrin c₀ a₀ b₀ (U₀ s' τ₀) (U₁ s' τ₀)) =
        fun s' => Real.exp (a₀ 0 * U₀ s' τ₀ + b₀ 0 * U₁ s' τ₀) * g₀ s' := by
      ext s'
      rw [hexp0_fac (U₀ s' τ₀) (U₁ s' τ₀), hv_U s' τ₀]
    rw [heq_fn] at hd_lhs
    have h_eq_d := hd_lhs.unique hd_rhs
    rw [hg₀_s₀, hg0', mul_zero, mul_zero, add_zero] at h_eq_d
    field_simp [hN_ne] at h_eq_d
    have hd0_zero : d0ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) = 0 := by
      have hsq : d0ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) * N = 0 := by
        have hid : d0ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) * N =
            v₀ * (d0ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) * v₀ +
              d1ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) * v₁) -
            v₁ * (d0ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) * (-v₁) +
              d1ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) * v₀) := by
          dsimp only [N]; ring
        rw [hid, h_eq_d, hker0_s₀]
        ring
      exact (mul_eq_zero.mp hsq).resolve_right hN_ne
    have hd1_zero : d1ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) = 0 := by
      have hsq : d1ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) * N = 0 := by
        have hid : d1ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) * N =
            v₁ * (d0ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) * v₀ +
              d1ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) * v₁) +
            v₀ * (d0ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) * (-v₁) +
              d1ExpTrin c₀ a₀ b₀ (U₀ s₀ τ₀) (U₁ s₀ τ₀) * v₀) := by
          dsimp only [N]; ring
        rw [hid, h_eq_d, hker0_s₀]
        ring
      exact (mul_eq_zero.mp hsq).resolve_right hN_ne
    dsimp only [s₀, τ₀] at hd0_zero hd1_zero
    rw [(hU_toST u₀₀ u₀₁).1, (hU_toST u₀₀ u₀₁).2] at hd0_zero hd1_zero
    apply hu₀_det
    simp only [detLogJac, hd0_zero, hd1_zero, zero_mul, sub_self]
  -- Bound S₀ := {s : ℝ | g₀ s = 0} by ≤ 2
  have hS₀_bd : {s : ℝ | g₀ s = 0}.Finite ∧ {s : ℝ | g₀ s = 0}.ncard ≤ 2 :=
    ncard_zeros_expTrinomial_of_deriv_ne_le c₀ μ₀ hg₀_s₀ hg₀'_s₀
  -- Bound each τ-fiber of W over s ∈ S₀ by ≤ 2
  have hfib_bd : ∀ s ∈ {s : ℝ | g₀ s = 0},
      {τ : ℝ | (s, τ) ∈ W}.Finite ∧ {τ : ℝ | (s, τ) ∈ W}.ncard ≤ 2 := by
    intro s _
    by_cases hfib_ne : {τ : ℝ | (s, τ) ∈ W}.Nonempty
    · obtain ⟨τs, hτs⟩ := hfib_ne
      rw [Set.mem_ofPred_eq] at hτs
      rcases hW_ker0 s τs hτs with ⟨_, hker0_st⟩
      rcases hτs with ⟨_, hf1_st, hdet_st⟩
      dsimp only at hf1_st hdet_st
      let γ₁ : Fin 3 → ℝ := fun j =>
        c₁ j * Real.exp (((a₁ j * v₀ + b₁ j * v₁) * s) / N)
      let μ₁ : Fin 3 → ℝ := fun j => (-a₁ j * v₁ + b₁ j * v₀) / N
      have hf1_eq : ∀ τ' : ℝ, expTrin c₁ a₁ b₁ (U₀ s τ') (U₁ s τ') =
          ∑ j : Fin 3, γ₁ j * Real.exp (μ₁ j * τ') := by
        intro τ'
        dsimp only [expTrin, γ₁, μ₁]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        dsimp only [U₀, U₁]
        field_simp [hN_ne]
        ring
      have hd1_eq : ∑ j : Fin 3, γ₁ j * μ₁ j * Real.exp (μ₁ j * τs) =
          (d0ExpTrin c₁ a₁ b₁ (U₀ s τs) (U₁ s τs) * (-v₁) +
            d1ExpTrin c₁ a₁ b₁ (U₀ s τs) (U₁ s τs) * v₀) / N := by
        have hterm_eq : ∀ j : Fin 3, γ₁ j * μ₁ j * Real.exp (μ₁ j * τs) =
            c₁ j * ((-a₁ j * v₁ + b₁ j * v₀) / N) *
              Real.exp (a₁ j * U₀ s τs + b₁ j * U₁ s τs) := by
          intro j
          dsimp only [γ₁, μ₁]
          have hexp_j : Real.exp (((a₁ j * v₀ + b₁ j * v₁) * s) / N) * Real.exp (
              ((-a₁ j * v₁ + b₁ j * v₀) / N) * τs) =
              Real.exp (a₁ j * U₀ s τs + b₁ j * U₁ s τs) := by
            rw [← Real.exp_add]
            congr 1
            dsimp only [U₀, U₁]
            field_simp [hN_ne]
            ring
          calc
            c₁ j * Real.exp (((a₁ j * v₀ + b₁ j * v₁) * s) / N) *
                ((-a₁ j * v₁ + b₁ j * v₀) / N) *
                Real.exp (((-a₁ j * v₁ + b₁ j * v₀) / N) * τs)
                = c₁ j * ((-a₁ j * v₁ + b₁ j * v₀) / N) *
                  (Real.exp (((a₁ j * v₀ + b₁ j * v₁) * s) / N) *
                    Real.exp (((-a₁ j * v₁ + b₁ j * v₀) / N) * τs)) := by ring
            _ = c₁ j * ((-a₁ j * v₁ + b₁ j * v₀) / N) *
                Real.exp (a₁ j * U₀ s τs + b₁ j * U₁ s τs) := by rw [hexp_j]
        simp only [Fin.sum_univ_three, hterm_eq, d0ExpTrin, d1ExpTrin]
        field_simp [hN_ne]
        ring
      have hd1_ne : ∑ j : Fin 3, γ₁ j * μ₁ j * Real.exp (μ₁ j * τs) ≠ 0 := by
        rw [hd1_eq]
        intro h0
        have hker1 : d0ExpTrin c₁ a₁ b₁ (U₀ s τs) (U₁ s τs) * (-v₁) +
            d1ExpTrin c₁ a₁ b₁ (U₀ s τs) (U₁ s τs) * v₀ = 0 := by
          field_simp [hN_ne] at h0
          linarith
        have hv_perp : -v₁ ≠ 0 ∨ v₀ ≠ 0 := by
          rcases hv_ne with hv0 | hv1
          · exact Or.inr hv0
          · exact Or.inl (neg_ne_zero.mpr hv1)
        exact hdet_st (det_eq_zero_of_common_ker hker0_st hker1 hv_perp)
      have ht_bd := ncard_zeros_expTrinomial_of_deriv_ne_le γ₁ μ₁
        (by rw [← hf1_eq τs]; exact hf1_st) hd1_ne
      refine finite_ncard_subset_le ?_ ht_bd
      intro τ' hτ'
      rcases hτ' with ⟨_, hf1_τ', _⟩
      rw [Set.mem_ofPred_eq, ← hf1_eq τ']
      exact hf1_τ'
    · rw [Set.not_nonempty_iff_eq_empty.mp hfib_ne]
      exact ⟨Set.finite_empty, by simp⟩
  have hW_bd : W.Finite ∧ W.ncard ≤ 2 * 2 :=
    finite_ncard_fst_fibers_le hS₀_bd
      (fun p hp => (hW_ker0 p.fst p.snd hp).1) hfib_bd
  rcases finite_ncard_of_injOn toST
    (fun u hu => by
      dsimp only [W, toST]
      rw [Set.mem_ofPred_eq]
      dsimp only
      rw [(hU_toST u.fst u.snd).1, (hU_toST u.fst u.snd).2]
      exact hu)
    (fun u₁ _ u₂ _ heq => by
      have h1 := (hU_toST u₁.fst u₁.snd).1
      have h2 := (hU_toST u₁.fst u₁.snd).2
      have h3 := (hU_toST u₂.fst u₂.snd).1
      have h4 := (hU_toST u₂.fst u₂.snd).2
      have heq1 : (toST u₁).fst = (toST u₂).fst := congrArg Prod.fst heq
      have heq2 : (toST u₁).snd = (toST u₂).snd := congrArg Prod.snd heq
      dsimp only [toST] at heq1 heq2
      rw [heq1, heq2] at h1 h2
      exact Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))
    hW_bd with ⟨hf, hc⟩
  exact ⟨hf, by omega⟩

private lemma ncard_logZeros_case2_minority_le (c₀ a₀ b₀ c₁ a₁ b₁ : Fin 3 → ℝ)
    (hc₀0 : c₀ 0 ≠ 0) (hr1 : c₀ 1 / c₀ 0 < 0) (hr2 : c₀ 2 / c₀ 0 < 0)
    (hδ₀ : (a₀ 1 - a₀ 0) * (b₀ 2 - b₀ 0) - (a₀ 2 - a₀ 0) * (b₀ 1 - b₀ 0) ≠ 0)
    (hneZ : (logZeroSet c₀ a₀ b₀ c₁ a₁ b₁).Nonempty) :
    (logZeroSet c₀ a₀ b₀ c₁ a₁ b₁).Finite ∧ (logZeroSet c₀ a₀ b₀ c₁ a₁ b₁).ncard ≤ 5 := by
  let α₁ := a₀ 1 - a₀ 0
  let β₁ := b₀ 1 - b₀ 0
  let α₂ := a₀ 2 - a₀ 0
  let β₂ := b₀ 2 - b₀ 0
  let δ₀ := α₁ * β₂ - α₂ * β₁
  have hδ₀' : δ₀ ≠ 0 := hδ₀
  let p₁_c := -(c₀ 1 / c₀ 0)
  let p₂_c := -(c₀ 2 / c₀ 0)
  have hp₁_pos : 0 < p₁_c := neg_pos.mpr hr1
  have hp₂_pos : 0 < p₂_c := neg_pos.mpr hr2
  have hf0_iff : ∀ u₀ u₁ : ℝ, expTrin c₀ a₀ b₀ u₀ u₁ = 0 ↔
      p₁_c * Real.exp (α₁ * u₀ + β₁ * u₁) + p₂_c * Real.exp (α₂ * u₀ + β₂ * u₁) = 1 := by
    intro u₀ u₁
    have he1 : Real.exp (a₀ 0 * u₀ + b₀ 0 * u₁) * Real.exp (α₁ * u₀ + β₁ * u₁) =
        Real.exp (a₀ 1 * u₀ + b₀ 1 * u₁) := by
      rw [← Real.exp_add]; congr 1; dsimp only [α₁, β₁]; ring
    have he2 : Real.exp (a₀ 0 * u₀ + b₀ 0 * u₁) * Real.exp (α₂ * u₀ + β₂ * u₁) =
        Real.exp (a₀ 2 * u₀ + b₀ 2 * u₁) := by
      rw [← Real.exp_add]; congr 1; dsimp only [α₂, β₂]; ring
    have hfac : expTrin c₀ a₀ b₀ u₀ u₁ = c₀ 0 * Real.exp (a₀ 0 * u₀ + b₀ 0 * u₁) *
        (1 - p₁_c * Real.exp (α₁ * u₀ + β₁ * u₁) - p₂_c * Real.exp (α₂ * u₀ + β₂ * u₁)) := by
      simp only [expTrin, Fin.sum_univ_three, p₁_c, p₂_c]
      rw [← he1, ← he2]
      field_simp [hc₀0]
      ring
    rw [hfac, mul_eq_zero]
    have hlead_ne : c₀ 0 * Real.exp (a₀ 0 * u₀ + b₀ 0 * u₁) ≠ 0 :=
      mul_ne_zero hc₀0 (Real.exp_ne_zero _)
    refine ⟨fun h => ?_, fun h => Or.inr (by linarith)⟩
    have hsub := h.resolve_left hlead_ne
    linarith
  -- Smooth curve φ : (0, 1) → ℝ × ℝ parametrizing {expTrin c₀ a₀ b₀ = 0}
  let p₀₁ := β₂ / δ₀
  let q₀₁ := -β₁ / δ₀
  let μ₀ := (-β₂ * Real.log p₁_c + β₁ * Real.log p₂_c) / δ₀
  let p₁₁ := -α₂ / δ₀
  let q₁₁ := α₁ / δ₀
  let μ₁ := (α₂ * Real.log p₁_c - α₁ * Real.log p₂_c) / δ₀
  let φ₀ := fun w : ℝ => μ₀ + p₀₁ * Real.log w + q₀₁ * Real.log (1 - w)
  let φ₁ := fun w : ℝ => μ₁ + p₁₁ * Real.log w + q₁₁ * Real.log (1 - w)
  have hlin1 : ∀ w : ℝ, α₁ * φ₀ w + β₁ * φ₁ w = Real.log w - Real.log p₁_c := by
    intro w
    dsimp only [φ₀, φ₁, μ₀, p₀₁, q₀₁, μ₁, p₁₁, q₁₁]
    field_simp [hδ₀']
    dsimp only [δ₀]
    ring
  have hlin2 : ∀ w : ℝ, α₂ * φ₀ w + β₂ * φ₁ w = Real.log (1 - w) - Real.log p₂_c := by
    intro w
    dsimp only [φ₀, φ₁, μ₀, p₀₁, q₀₁, μ₁, p₁₁, q₁₁]
    field_simp [hδ₀']
    dsimp only [δ₀]
    ring
  have hφ_f0 : ∀ w ∈ Set.Ioo (0 : ℝ) 1, expTrin c₀ a₀ b₀ (φ₀ w) (φ₁ w) = 0 := by
    rintro w ⟨hw0, hw1⟩
    have h1w : 0 < 1 - w := sub_pos.mpr hw1
    rw [hf0_iff (φ₀ w) (φ₁ w), hlin1 w, hlin2 w, Real.exp_sub, Real.exp_sub,
      Real.exp_log hw0, Real.exp_log hp₁_pos, Real.exp_log h1w, Real.exp_log hp₂_pos]
    field_simp [hp₁_pos.ne', hp₂_pos.ne']
    ring
  -- Forward coordinate map wMap : ℝ × ℝ → ℝ
  let wMap := fun u : ℝ × ℝ => p₁_c * Real.exp (α₁ * u.fst + β₁ * u.snd)
  have hwMap_inv : ∀ u₀ u₁ : ℝ, expTrin c₀ a₀ b₀ u₀ u₁ = 0 →
      0 < wMap (u₀, u₁) ∧ wMap (u₀, u₁) < 1 ∧
        φ₀ (wMap (u₀, u₁)) = u₀ ∧ φ₁ (wMap (u₀, u₁)) = u₁ := by
    intro u₀ u₁ hf0
    have hsum1 := (hf0_iff u₀ u₁).mp hf0
    have hw0 : 0 < wMap (u₀, u₁) := mul_pos hp₁_pos (Real.exp_pos _)
    have h1w_eq : 1 - wMap (u₀, u₁) = p₂_c * Real.exp (α₂ * u₀ + β₂ * u₁) := by
      dsimp only [wMap]; linarith
    have h1w_pos : 0 < 1 - wMap (u₀, u₁) := by
      rw [h1w_eq]; exact mul_pos hp₂_pos (Real.exp_pos _)
    have hw1 : wMap (u₀, u₁) < 1 := by linarith
    have hlog_w : Real.log (wMap (u₀, u₁)) = Real.log p₁_c + (α₁ * u₀ + β₁ * u₁) := by
      dsimp only [wMap]
      rw [Real.log_mul hp₁_pos.ne' (Real.exp_ne_zero _), Real.log_exp]
    have hlog_1w : Real.log (1 - wMap (u₀, u₁)) = Real.log p₂_c + (α₂ * u₀ + β₂ * u₁) := by
      rw [h1w_eq, Real.log_mul hp₂_pos.ne' (Real.exp_ne_zero _), Real.log_exp]
    refine ⟨hw0, hw1, ?_, ?_⟩
    · dsimp only [φ₀, μ₀, p₀₁, q₀₁]
      rw [hlog_w, hlog_1w]
      field_simp [hδ₀']
      dsimp only [δ₀]
      ring
    · dsimp only [φ₁, μ₁, p₁₁, q₁₁]
      rw [hlog_w, hlog_1w]
      field_simp [hδ₀']
      dsimp only [δ₀]
      ring
  -- Substitute φ(w) into expTrin c₁ a₁ b₁ to get explicit Beta trinomial H(w)
  let C₁ : Fin 3 → ℝ := fun j => c₁ j * Real.exp (a₁ j * μ₀ + b₁ j * μ₁)
  let A₁ : Fin 3 → ℝ := fun j => a₁ j * p₀₁ + b₁ j * p₁₁
  let B₁ : Fin 3 → ℝ := fun j => a₁ j * q₀₁ + b₁ j * q₁₁
  have hH_eq : ∀ w ∈ Set.Ioo (0 : ℝ) 1,
      ∑ j : Fin 3, C₁ j * w ^ (A₁ j) * (1 - w) ^ (B₁ j) =
        expTrin c₁ a₁ b₁ (φ₀ w) (φ₁ w) := by
    rintro w ⟨hw0, hw1⟩
    have h1w : 0 < 1 - w := sub_pos.mpr hw1
    dsimp only [expTrin, C₁, A₁, B₁, φ₀, φ₁]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.rpow_def_of_pos hw0, Real.rpow_def_of_pos h1w, mul_assoc, ← Real.exp_add,
      mul_assoc, ← Real.exp_add]
    congr 2
    ring
  -- Verify H is NOT identically zero on (0, 1) using detLogJac ≠ 0 at u^{(0)} ∈ Z_log
  obtain ⟨⟨u₀₀, u₀₁⟩, hu₀_f0, _, hu₀_det⟩ := hneZ
  rcases hwMap_inv u₀₀ u₀₁ hu₀_f0 with ⟨hw₀0, hw₀1, hφ₀_u₀, hφ₁_u₀⟩
  let w₀ := wMap (u₀₀, u₀₁)
  have hne_H : ∃ w' : ℝ, 0 < w' ∧ w' < 1 ∧
      ∑ j : Fin 3, C₁ j * w' ^ (A₁ j) * (1 - w') ^ (B₁ j) ≠ 0 := by
    by_contra! hH_zero
    have h1w₀ : 0 < 1 - w₀ := sub_pos.mpr hw₀1
    let φ₀' := p₀₁ * w₀⁻¹ + q₀₁ * ((-1) / (1 - w₀))
    let φ₁' := p₁₁ * w₀⁻¹ + q₁₁ * ((-1) / (1 - w₀))
    have hd_sub : HasDerivAt (fun t : ℝ => 1 - t) (-1) w₀ := by
      convert (hasDerivAt_const w₀ (1 : ℝ)).fun_sub (hasDerivAt_id' w₀) using 1
      ring
    have hdφ₀ : HasDerivAt φ₀ φ₀' w₀ := by
      have hd_w := (Real.hasDerivAt_log hw₀0.ne').const_mul p₀₁
      have hd_1w := (hd_sub.log h1w₀.ne').const_mul q₀₁
      exact (hd_w.const_add μ₀).fun_add hd_1w
    have hdφ₁ : HasDerivAt φ₁ φ₁' w₀ := by
      have hd_w := (Real.hasDerivAt_log hw₀0.ne').const_mul p₁₁
      have hd_1w := (hd_sub.log h1w₀.ne').const_mul q₁₁
      exact (hd_w.const_add μ₁).fun_add hd_1w
    have htan_ne : φ₀' ≠ 0 ∨ φ₁' ≠ 0 := by
      by_contra! h0
      have hcomb : α₁ * φ₀' + β₁ * φ₁' = w₀⁻¹ := by
        dsimp only [φ₀', φ₁', p₀₁, q₀₁, p₁₁, q₁₁]
        field_simp [hδ₀', hw₀0.ne', h1w₀.ne']
        dsimp only [δ₀]
        ring
      rw [h0.1, h0.2, mul_zero, mul_zero, add_zero] at hcomb
      exact (inv_pos.mpr hw₀0).ne hcomb
    have hker0 : d0ExpTrin c₀ a₀ b₀ u₀₀ u₀₁ * φ₀' +
        d1ExpTrin c₀ a₀ b₀ u₀₀ u₀₁ * φ₁' = 0 := by
      have hd := hasDerivAt_expTrin_comp c₀ a₀ b₀ hdφ₀ hdφ₁
      rw [hφ₀_u₀, hφ₁_u₀] at hd
      exact deriv_eq_zero_of_eq_zero_on_Ioo hw₀0 hw₀1 hd hφ_f0
    have hker1 : d0ExpTrin c₁ a₁ b₁ u₀₀ u₀₁ * φ₀' +
        d1ExpTrin c₁ a₁ b₁ u₀₀ u₀₁ * φ₁' = 0 := by
      have hd := hasDerivAt_expTrin_comp c₁ a₁ b₁ hdφ₀ hdφ₁
      rw [hφ₀_u₀, hφ₁_u₀] at hd
      exact deriv_eq_zero_of_eq_zero_on_Ioo hw₀0 hw₀1 hd fun w ⟨hw0, hw1⟩ => by
        rw [← hH_eq w ⟨hw0, hw1⟩]
        exact hH_zero w hw0 hw1
    exact hu₀_det (det_eq_zero_of_common_ker hker0 hker1 htan_ne)
  have hbeta_bd := ncard_zeros_betaTrinomial_le C₁ A₁ B₁ hne_H
  refine finite_ncard_of_injOn wMap ?_ ?_ hbeta_bd
  · rintro ⟨u₀, u₁⟩ ⟨hf0, hf1, _⟩
    rcases hwMap_inv u₀ u₁ hf0 with ⟨hw0, hw1, hφ0, hφ1⟩
    refine ⟨hw0, hw1, ?_⟩
    rw [hH_eq (wMap (u₀, u₁)) ⟨hw0, hw1⟩, hφ0, hφ1]
    exact hf1
  · rintro ⟨u₀, u₁⟩ ⟨hf0, _, _⟩ ⟨v₀', v₁'⟩ ⟨hf0', _, _⟩ hw_eq
    rcases hwMap_inv u₀ u₁ hf0 with ⟨_, _, hφ0, hφ1⟩
    rcases hwMap_inv v₀' v₁' hf0' with ⟨_, _, hφ0', hφ1'⟩
    rw [hw_eq] at hφ0 hφ1
    exact Prod.ext (hφ0.symm.trans hφ0') (hφ1.symm.trans hφ1')

private lemma ncard_logZeros_case2_le (c₀ a₀ b₀ c₁ a₁ b₁ : Fin 3 → ℝ)
    (hc₀0 : c₀ 0 ≠ 0) (hc₀1 : c₀ 1 ≠ 0) (hc₀2 : c₀ 2 ≠ 0)
    (hδ₀ : (a₀ 1 - a₀ 0) * (b₀ 2 - b₀ 0) - (a₀ 2 - a₀ 0) * (b₀ 1 - b₀ 0) ≠ 0)
    (hneZ : (logZeroSet c₀ a₀ b₀ c₁ a₁ b₁).Nonempty) :
    (logZeroSet c₀ a₀ b₀ c₁ a₁ b₁).Finite ∧ (logZeroSet c₀ a₀ b₀ c₁ a₁ b₁).ncard ≤ 5 := by
  have hr1_ne : c₀ 1 / c₀ 0 ≠ 0 := div_ne_zero hc₀1 hc₀0
  have hr2_ne : c₀ 2 / c₀ 0 ≠ 0 := div_ne_zero hc₀2 hc₀0
  rcases lt_or_gt_of_ne hr1_ne with hr1_neg | hr1_pos <;>
    rcases lt_or_gt_of_ne hr2_ne with hr2_neg | hr2_pos
  · -- Both ratios < 0: index 0 already has minority sign
    exact ncard_logZeros_case2_minority_le c₀ a₀ b₀ c₁ a₁ b₁ hc₀0 hr1_neg hr2_neg hδ₀ hneZ
  · -- c₀ 1 / c₀ 0 < 0 and c₀ 2 / c₀ 0 > 0: swap 0 and 1 so index 0 gets minority sign!
    let σ := Equiv.swap (0 : Fin 3) 1
    have he0 : σ 0 = 1 := by decide
    have he1 : σ 1 = 0 := by decide
    have he2 : σ 2 = 2 := by decide
    rw [← logZeroSet_perm0 σ c₀ a₀ b₀ c₁ a₁ b₁] at hneZ ⊢
    refine ncard_logZeros_case2_minority_le
      (fun j => c₀ (σ j)) (fun j => a₀ (σ j)) (fun j => b₀ (σ j)) c₁ a₁ b₁ ?_ ?_ ?_ ?_ hneZ
    · rw [he0]; exact hc₀1
    · rw [he0, he1, ← inv_div]; exact inv_lt_zero.mpr hr1_neg
    · rw [he0, he2]
      have hquot : c₀ 2 / c₀ 1 = (c₀ 2 / c₀ 0) / (c₀ 1 / c₀ 0) := by
        field_simp [hc₀0, hc₀1]
      rw [hquot]
      exact div_neg_of_pos_of_neg hr2_pos hr1_neg
    · rw [he0, he1, he2]
      intro h0
      exact hδ₀ (by linarith)
  · -- c₀ 1 / c₀ 0 > 0 and c₀ 2 / c₀ 0 < 0: swap 0 and 2 so index 0 gets minority sign!
    let σ := Equiv.swap (0 : Fin 3) 2
    have he0 : σ 0 = 2 := by decide
    have he1 : σ 1 = 1 := by decide
    have he2 : σ 2 = 0 := by decide
    rw [← logZeroSet_perm0 σ c₀ a₀ b₀ c₁ a₁ b₁] at hneZ ⊢
    refine ncard_logZeros_case2_minority_le
      (fun j => c₀ (σ j)) (fun j => a₀ (σ j)) (fun j => b₀ (σ j)) c₁ a₁ b₁ ?_ ?_ ?_ ?_ hneZ
    · rw [he0]; exact hc₀2
    · rw [he0, he1]
      have hquot : c₀ 1 / c₀ 2 = (c₀ 1 / c₀ 0) / (c₀ 2 / c₀ 0) := by
        field_simp [hc₀0, hc₀2]
      rw [hquot]
      exact div_neg_of_pos_of_neg hr1_pos hr2_neg
    · rw [he0, he2, ← inv_div]; exact inv_lt_zero.mpr hr2_neg
    · rw [he0, he1, he2]
      intro h0
      exact hδ₀ (by linarith)
  · -- Both ratios > 0: impossible since expTrin c₀ a₀ b₀ / c₀ 0 > 1 > 0
    obtain ⟨⟨u₀₀, u₀₁⟩, hu₀_f0, _, _⟩ := hneZ
    exfalso
    have hdiv : expTrin c₀ a₀ b₀ u₀₀ u₀₁ / c₀ 0 =
        Real.exp (a₀ 0 * u₀₀ + b₀ 0 * u₀₁) +
          (c₀ 1 / c₀ 0) * Real.exp (a₀ 1 * u₀₀ + b₀ 1 * u₀₁) +
          (c₀ 2 / c₀ 0) * Real.exp (a₀ 2 * u₀₀ + b₀ 2 * u₀₁) := by
      simp only [expTrin, Fin.sum_univ_three]
      field_simp [hc₀0]
    rw [hu₀_f0, zero_div] at hdiv
    have hpos0 : 0 < Real.exp (a₀ 0 * u₀₀ + b₀ 0 * u₀₁) := Real.exp_pos _
    have hpos1 : 0 < (c₀ 1 / c₀ 0) * Real.exp (a₀ 1 * u₀₀ + b₀ 1 * u₀₁) :=
      mul_pos hr1_pos (Real.exp_pos _)
    have hpos2 : 0 < (c₀ 2 / c₀ 0) * Real.exp (a₀ 2 * u₀₀ + b₀ 2 * u₀₁) :=
      mul_pos hr2_pos (Real.exp_pos _)
    linarith

/-- Sharp `≤ 5` bivariate real-exponent trinomial theorem in `ℝ_{>0}^2`: any two real-exponent
trinomials in two positive variables have at most `5` Jacobian-nondegenerate common zeros in
`ℝ_{>0}^2`, independent of all exponents (after Li–Rojas–Wang, *Discrete Comput. Geom.* 2003
[exact locator not verified offline]). -/
theorem ncard_nondegPosZeros_bivariateTrinomials_le
    (c₀ a₀ b₀ c₁ a₁ b₁ : Fin 3 → ℝ) :
    let f₀ := fun x : Fin 2 → ℝ => ∑ j : Fin 3, c₀ j * (x 0) ^ (a₀ j) * (x 1) ^ (b₀ j)
    let f₁ := fun x : Fin 2 → ℝ => ∑ j : Fin 3, c₁ j * (x 0) ^ (a₁ j) * (x 1) ^ (b₁ j)
    let detJ := fun x : Fin 2 → ℝ =>
      (∑ j, c₀ j * a₀ j * (x 0)⁻¹ * (x 0) ^ (a₀ j) * (x 1) ^ (b₀ j)) *
        (∑ j, c₁ j * b₁ j * (x 1)⁻¹ * (x 0) ^ (a₁ j) * (x 1) ^ (b₁ j)) -
      (∑ j, c₀ j * b₀ j * (x 1)⁻¹ * (x 0) ^ (a₀ j) * (x 1) ^ (b₀ j)) *
        (∑ j, c₁ j * a₁ j * (x 0)⁻¹ * (x 0) ^ (a₁ j) * (x 1) ^ (b₁ j))
    let Z := {x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1 ∧ f₀ x = 0 ∧ f₁ x = 0 ∧ detJ x ≠ 0}
    Z.Finite ∧ Z.ncard ≤ 5 := by
  intro f₀ f₁ detJ Z
  -- Pass to logarithmic coordinates (u₀, u₁) = (log (x 0), log (x 1))
  let logMap := fun x : Fin 2 → ℝ => (Real.log (x 0), Real.log (x 1))
  have hterm_log : ∀ (x : Fin 2 → ℝ), 0 < x 0 → 0 < x 1 → ∀ (a b : ℝ),
      (x 0) ^ a * (x 1) ^ b = Real.exp (a * Real.log (x 0) + b * Real.log (x 1)) := by
    intro x hx0 hx1 a b
    rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hx1, ← Real.exp_add]
    congr 1
    ring
  have hmap_Z : ∀ x ∈ Z, logMap x ∈ logZeroSet c₀ a₀ b₀ c₁ a₁ b₁ := by
    rintro x ⟨hx0, hx1, hf0x, hf1x, hdetJx⟩
    have h0_eq : f₀ x = expTrin c₀ a₀ b₀ (Real.log (x 0)) (Real.log (x 1)) := by
      dsimp only [f₀, expTrin]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, hterm_log x hx0 hx1 (a₀ j) (b₀ j)]
    have h1_eq : f₁ x = expTrin c₁ a₁ b₁ (Real.log (x 0)) (Real.log (x 1)) := by
      dsimp only [f₁, expTrin]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, hterm_log x hx0 hx1 (a₁ j) (b₁ j)]
    have hdet_eq : detJ x = (x 0)⁻¹ * (x 1)⁻¹ *
        detLogJac c₀ a₀ b₀ c₁ a₁ b₁ (Real.log (x 0)) (Real.log (x 1)) := by
      have hm0 : ∀ j : Fin 3,
          (x 0) ^ (a₀ j) * (x 1) ^ (b₀ j) =
            Real.exp (a₀ j * Real.log (x 0) + b₀ j * Real.log (x 1)) :=
        fun j => hterm_log x hx0 hx1 (a₀ j) (b₀ j)
      have hm1 : ∀ j : Fin 3,
          (x 0) ^ (a₁ j) * (x 1) ^ (b₁ j) =
            Real.exp (a₁ j * Real.log (x 0) + b₁ j * Real.log (x 1)) :=
        fun j => hterm_log x hx0 hx1 (a₁ j) (b₁ j)
      have hrw0a : ∀ j : Fin 3, c₀ j * a₀ j * (x 0)⁻¹ * (x 0) ^ (a₀ j) * (x 1) ^ (b₀ j) =
          (x 0)⁻¹ * (c₀ j * a₀ j * Real.exp (a₀ j * Real.log (x 0) + b₀ j * Real.log (x 1))) :=
        fun j => by rw [← hm0 j]; ring
      have hrw1b : ∀ j : Fin 3, c₁ j * b₁ j * (x 1)⁻¹ * (x 0) ^ (a₁ j) * (x 1) ^ (b₁ j) =
          (x 1)⁻¹ * (c₁ j * b₁ j * Real.exp (a₁ j * Real.log (x 0) + b₁ j * Real.log (x 1))) :=
        fun j => by rw [← hm1 j]; ring
      have hrw0b : ∀ j : Fin 3, c₀ j * b₀ j * (x 1)⁻¹ * (x 0) ^ (a₀ j) * (x 1) ^ (b₀ j) =
          (x 1)⁻¹ * (c₀ j * b₀ j * Real.exp (a₀ j * Real.log (x 0) + b₀ j * Real.log (x 1))) :=
        fun j => by rw [← hm0 j]; ring
      have hrw1a : ∀ j : Fin 3, c₁ j * a₁ j * (x 0)⁻¹ * (x 0) ^ (a₁ j) * (x 1) ^ (b₁ j) =
          (x 0)⁻¹ * (c₁ j * a₁ j * Real.exp (a₁ j * Real.log (x 0) + b₁ j * Real.log (x 1))) :=
        fun j => by rw [← hm1 j]; ring
      dsimp only [detJ, detLogJac, d0ExpTrin, d1ExpTrin]
      simp only [hrw0a, hrw1b, hrw0b, hrw1a, ← Finset.mul_sum]
      ring
    refine ⟨h0_eq ▸ hf0x, h1_eq ▸ hf1x, fun h0 => hdetJx ?_⟩
    rw [hdet_eq, h0, mul_zero]
  have hinj_Z : Set.InjOn logMap Z := by
    rintro x ⟨hx0, hx1, _⟩ y ⟨hy0, hy1, _⟩ heq
    have heq0 : Real.log (x 0) = Real.log (y 0) := congrArg Prod.fst heq
    have heq1 : Real.log (x 1) = Real.log (y 1) := congrArg Prod.snd heq
    funext r
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
    · rw [← Real.exp_log hx0, ← Real.exp_log hy0, heq0]
    · rw [← Real.exp_log hx1, ← Real.exp_log hy1, heq1]
  by_cases hZne : Z.Nonempty
  · obtain ⟨x₀, hx₀Z⟩ := hZne
    have hlog_ne : (logZeroSet c₀ a₀ b₀ c₁ a₁ b₁).Nonempty := ⟨logMap x₀, hmap_Z x₀ hx₀Z⟩
    -- Locate an active monomial j* of f₀ (guaranteed by detLogJac ≠ 0 at logMap x₀)
    have hex_active : ∃ j : Fin 3, c₀ j ≠ 0 := by
      by_contra! hall0
      rcases hmap_Z x₀ hx₀Z with ⟨_, _, hdet0⟩
      apply hdet0
      simp only [detLogJac, d0ExpTrin, d1ExpTrin, hall0, zero_mul, Finset.sum_const_zero, sub_self]
    obtain ⟨jstar, hjstar⟩ := hex_active
    let σ := Equiv.swap (0 : Fin 3) jstar
    let c₀' := fun j => c₀ (σ j)
    let a₀' := fun j => a₀ (σ j)
    let b₀' := fun j => b₀ (σ j)
    have hc₀'0 : c₀' 0 ≠ 0 := by
      dsimp only [c₀', σ]
      rw [Equiv.swap_apply_left]
      exact hjstar
    have hlog_eq := logZeroSet_perm0 σ c₀ a₀ b₀ c₁ a₁ b₁
    rw [← hlog_eq] at hlog_ne
    have hlog_bd : (logZeroSet c₀' a₀' b₀' c₁ a₁ b₁).Finite ∧
        (logZeroSet c₀' a₀' b₀' c₁ a₁ b₁).ncard ≤ 5 := by
      by_cases hcase2 : c₀' 1 ≠ 0 ∧ c₀' 2 ≠ 0 ∧
          (a₀' 1 - a₀' 0) * (b₀' 2 - b₀' 0) - (a₀' 2 - a₀' 0) * (b₀' 1 - b₀' 0) ≠ 0
      · rcases hcase2 with ⟨hc1, hc2, hδ⟩
        exact ncard_logZeros_case2_le c₀' a₀' b₀' c₁ a₁ b₁ hc₀'0 hc1 hc2 hδ hlog_ne
      · have hdeg : c₀' 1 = 0 ∨ c₀' 2 = 0 ∨
            (a₀' 1 - a₀' 0) * (b₀' 2 - b₀' 0) - (a₀' 2 - a₀' 0) * (b₀' 1 - b₀' 0) = 0 := by
          tauto
        exact ncard_logZeros_case1_le c₀' a₀' b₀' c₁ a₁ b₁ hdeg hlog_ne
    rw [hlog_eq] at hlog_bd
    exact finite_ncard_of_injOn logMap hmap_Z hinj_Z hlog_bd
  · rw [Set.not_nonempty_iff_eq_empty.mp hZne]
    exact ⟨Set.finite_empty, by simp⟩

/-- The Dickenstein–Rojas–Rusek–Shih (*Moscow Math. J.* 2007 [exact locator not verified offline])
degree-`6` bivariate trinomial system `X₀^6 + (44/31) X₁^3 - X₁`,
`X₁^6 + (44/31) X₀^3 - X₀`. -/
@[expose] noncomputable def drrsTrinomialSys : Fin 2 → MvPolynomial (Fin 2) ℝ
  | 0 => X 0 ^ 6 + C (44 / 31 : ℝ) * X 1 ^ 3 - X 1
  | 1 => X 1 ^ 6 + C (44 / 31 : ℝ) * X 0 ^ 3 - X 0

private lemma support_card_monomial_le_one {σ : Type*} (s : σ →₀ ℕ) (c : ℝ) :
    (monomial s c).support.card ≤ 1 := by
  classical
  exact (card_le_card support_monomial_subset).trans (by simp)

private lemma support_card_X_pow_le_one {σ : Type*} (r : σ) (k : ℕ) :
    (X r ^ k : MvPolynomial σ ℝ).support.card ≤ 1 := by
  rw [X_pow_eq_monomial]
  exact support_card_monomial_le_one _ _

private lemma support_card_C_mul_X_pow_le_one {σ : Type*} (c : ℝ) (r : σ) (k : ℕ) :
    (C c * X r ^ k : MvPolynomial σ ℝ).support.card ≤ 1 := by
  rw [C_mul_X_pow_eq_monomial]
  exact support_card_monomial_le_one _ _

private lemma support_card_X_le_one {σ : Type*} (r : σ) :
    (X r : MvPolynomial σ ℝ).support.card ≤ 1 := by
  rw [X]
  exact support_card_monomial_le_one _ _

private lemma support_card_add_sub_le_three {σ : Type*}
    (p q r : MvPolynomial σ ℝ) (hp : p.support.card ≤ 1) (hq : q.support.card ≤ 1)
    (hr : r.support.card ≤ 1) :
    (p + q - r).support.card ≤ 3 := by
  classical
  have h1 : (p + q).support.card ≤ p.support.card + q.support.card :=
    (card_le_card support_add).trans (card_union_le _ _)
  have h2 : (p + q - r).support.card ≤ (p + q).support.card + r.support.card :=
    (card_le_card (support_sub σ (p + q) r)).trans (card_union_le _ _)
  omega

private lemma drrsTrinomialSys_support_card_le (i : Fin 2) :
    (drrsTrinomialSys i).support.card ≤ 3 := by
  fin_cases i <;>
    exact support_card_add_sub_le_three _ _ _
      (support_card_X_pow_le_one _ _)
      (support_card_C_mul_X_pow_le_one _ _ _)
      (support_card_X_le_one _)

private lemma eval_drrsTrinomialSys_zero (x : Fin 2 → ℝ) :
    eval x (drrsTrinomialSys 0) = (x 0) ^ 6 + 44 / 31 * (x 1) ^ 3 - x 1 := by
  simp only [drrsTrinomialSys, map_sub, map_add, map_mul, map_pow, eval_X, eval_C]

private lemma eval_drrsTrinomialSys_one (x : Fin 2 → ℝ) :
    eval x (drrsTrinomialSys 1) = (x 1) ^ 6 + 44 / 31 * (x 0) ^ 3 - x 0 := by
  simp only [drrsTrinomialSys, map_sub, map_add, map_mul, map_pow, eval_X, eval_C]

private lemma det_jacMap_drrs (x : Fin 2 → ℝ) :
    ((jacobianMatrix drrsTrinomialSys).map (eval x)).det =
      36 * (x 0) ^ 5 * (x 1) ^ 5 -
        (132 / 31 * (x 0) ^ 2 - 1) * (132 / 31 * (x 1) ^ 2 - 1) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [Matrix.det_fin_two]
  simp only [Matrix.map_apply, jacobianMatrix, Matrix.of_apply, drrsTrinomialSys, map_sub, map_add,
    pderiv_pow, pderiv_C_mul, pderiv_X_self, pderiv_X_of_ne h01, pderiv_X_of_ne h10,
    map_mul, map_pow, map_natCast, map_one, map_zero, eval_X, eval_C]
  ring

private noncomputable def drrsH (x : ℝ) : ℝ := x - 44 / 31 * x ^ 3

private noncomputable def drrsY (x : ℝ) : ℝ := (drrsH x) ^ (1 / 6 : ℝ)

private noncomputable def drrsPhi (x : ℝ) : ℝ :=
  x ^ 6 + 44 / 31 * (drrsY x) ^ 3 - drrsY x

private lemma sixthRoot_pow_six {t : ℝ} (ht : 0 ≤ t) :
    (t ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = t := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
  norm_num

private lemma drrsH_antitone_on {xl u v : ℝ} (hxl : 0 < xl) (hsq : 31 < 132 * xl ^ 2)
    (hu : xl ≤ u) (huv : u ≤ v) : drrsH v ≤ drrsH u := by
  have hdiff : drrsH u - drrsH v = (v - u) * (44 / 31 * (u ^ 2 + u * v + v ^ 2) - 1) := by
    simp only [drrsH]
    ring
  have hu_pos : 0 < u := hxl.trans_le hu
  have hu2 : xl ^ 2 ≤ u ^ 2 := by nlinarith
  have huv_mul : xl ^ 2 ≤ u * v := by nlinarith
  have hv2 : xl ^ 2 ≤ v ^ 2 := by nlinarith
  have hfac : 0 < 44 / 31 * (u ^ 2 + u * v + v ^ 2) - 1 := by linarith
  have hprod : 0 ≤ (v - u) * (44 / 31 * (u ^ 2 + u * v + v ^ 2) - 1) :=
    mul_nonneg (sub_nonneg.mpr huv) hfac.le
  linarith

private lemma cubic_strictMono_of_sq {a u v : ℝ} (ha : 0 < a) (hsq : 31 < 132 * a ^ 2)
    (hu : a ≤ u) (huv : u < v) :
    44 / 31 * u ^ 3 - u < 44 / 31 * v ^ 3 - v := by
  have hdiff : (44 / 31 * v ^ 3 - v) - (44 / 31 * u ^ 3 - u) =
      (v - u) * (44 / 31 * (u ^ 2 + u * v + v ^ 2) - 1) := by ring
  have hu_pos : 0 < u := ha.trans_le hu
  have hu2 : a ^ 2 ≤ u ^ 2 := by nlinarith
  have huv_mul : a ^ 2 ≤ u * v := by nlinarith
  have hv2 : a ^ 2 ≤ v ^ 2 := by nlinarith
  have hfac : 0 < 44 / 31 * (u ^ 2 + u * v + v ^ 2) - 1 := by linarith
  have hprod : 0 < (v - u) * (44 / 31 * (u ^ 2 + u * v + v ^ 2) - 1) :=
    mul_pos (sub_pos.mpr huv) hfac
  linarith

private lemma lt_sixthRoot_of_pow_lt {a t : ℝ} (ht : 0 < t)
    (h : a ^ 6 < t) : a < t ^ (1 / 6 : ℝ) := by
  have hy_pos : 0 < t ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos ht _
  have hy6 : (t ^ (1 / 6 : ℝ)) ^ 6 = t := sixthRoot_pow_six ht.le
  by_contra! hle
  have hpow : (t ^ (1 / 6 : ℝ)) ^ 6 ≤ a ^ 6 := pow_le_pow_left₀ hy_pos.le hle 6
  linarith

private lemma sixthRoot_lt_of_lt_pow {b t : ℝ} (hb : 0 < b) (ht : 0 < t)
    (h : t < b ^ 6) : t ^ (1 / 6 : ℝ) < b := by
  have hy_pos : 0 < t ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos ht _
  have hy6 : (t ^ (1 / 6 : ℝ)) ^ 6 = t := sixthRoot_pow_six ht.le
  by_contra! hle
  have hpow : b ^ 6 ≤ (t ^ (1 / 6 : ℝ)) ^ 6 := pow_le_pow_left₀ hb.le hle 6
  linarith

private lemma continuous_drrsPhi : Continuous drrsPhi := by
  have hh : Continuous drrsH := by
    unfold drrsH
    fun_prop
  have hy : Continuous drrsY := by
    unfold drrsY
    exact hh.rpow_const fun _ => Or.inr (by norm_num)
  unfold drrsPhi
  exact ((continuous_id.pow 6).add (continuous_const.mul (hy.pow 3))).sub hy

private lemma exists_nondeg_drrs_zero_in_box (xl xr al bl ar br : ℝ)
    (hxl_pos : 0 < xl) (hxl_xr : xl < xr) (hxl_sq : 31 < 132 * xl ^ 2)
    (hal_pos : 0 < al) (hbl_pos : 0 < bl) (har_pos : 0 < ar) (hbr_pos : 0 < br)
    (hal_sq : 31 < 132 * al ^ 2) (har_sq : 31 < 132 * ar ^ 2)
    (hal_lo : al ^ 6 < xl - 44 / 31 * xl ^ 3) (hbl_hi : xl - 44 / 31 * xl ^ 3 < bl ^ 6)
    (har_lo : ar ^ 6 < xr - 44 / 31 * xr ^ 3) (hbr_hi : xr - 44 / 31 * xr ^ 3 < br ^ 6)
    (hphi : (xl ^ 6 + 44 / 31 * bl ^ 3 - bl < 0 ∧ 0 < xr ^ 6 + 44 / 31 * ar ^ 3 - ar) ∨
      (0 < xl ^ 6 + 44 / 31 * al ^ 3 - al ∧ xr ^ 6 + 44 / 31 * br ^ 3 - br < 0))
    (hdet : 0 < 36 * xl ^ 5 * ar ^ 5 - (132 / 31 * xr ^ 2 - 1) * (132 / 31 * bl ^ 2 - 1) ∨
      36 * xr ^ 5 * bl ^ 5 - (132 / 31 * xl ^ 2 - 1) * (132 / 31 * ar ^ 2 - 1) < 0) :
    ∃ x : Fin 2 → ℝ, xl ≤ x 0 ∧ x 0 ≤ xr ∧ (∀ r, 0 < x r) ∧
      (∀ i, eval x (drrsTrinomialSys i) = 0) ∧
      ((jacobianMatrix drrsTrinomialSys).map (eval x)).det ≠ 0 := by
  have hh_xr_pos : 0 < drrsH xr := by
    have : 0 < ar ^ 6 := pow_pos har_pos 6
    unfold drrsH
    linarith
  have hh_xl_pos : 0 < drrsH xl := by
    have : 0 < al ^ 6 := pow_pos hal_pos 6
    unfold drrsH
    linarith
  have hyl_lo : al < drrsY xl := lt_sixthRoot_of_pow_lt hh_xl_pos hal_lo
  have hyl_hi : drrsY xl < bl := sixthRoot_lt_of_lt_pow hbl_pos hh_xl_pos hbl_hi
  have hyr_lo : ar < drrsY xr := lt_sixthRoot_of_pow_lt hh_xr_pos har_lo
  have hyr_hi : drrsY xr < br := sixthRoot_lt_of_lt_pow hbr_pos hh_xr_pos hbr_hi
  have hz_ex : ∃ z ∈ Set.Icc xl xr, drrsPhi z = 0 := by
    rcases hphi with ⟨hneg, hpos⟩ | ⟨hpos, hneg⟩
    · have hphi_xl : drrsPhi xl < 0 := by
        have hq := cubic_strictMono_of_sq hal_pos hal_sq hyl_lo.le hyl_hi
        unfold drrsPhi
        linarith
      have hphi_xr : 0 < drrsPhi xr := by
        have hq := cubic_strictMono_of_sq har_pos har_sq le_rfl hyr_lo
        unfold drrsPhi
        linarith
      have hmem : (0 : ℝ) ∈ Set.Icc (drrsPhi xl) (drrsPhi xr) := ⟨hphi_xl.le, hphi_xr.le⟩
      exact intermediate_value_Icc hxl_xr.le continuous_drrsPhi.continuousOn hmem
    · have hphi_xl : 0 < drrsPhi xl := by
        have hq := cubic_strictMono_of_sq hal_pos hal_sq le_rfl hyl_lo
        unfold drrsPhi
        linarith
      have hphi_xr : drrsPhi xr < 0 := by
        have hq := cubic_strictMono_of_sq har_pos har_sq hyr_lo.le hyr_hi
        unfold drrsPhi
        linarith
      have hmem : (0 : ℝ) ∈ Set.Icc (drrsPhi xr) (drrsPhi xl) := ⟨hphi_xr.le, hphi_xl.le⟩
      exact intermediate_value_Icc' hxl_xr.le continuous_drrsPhi.continuousOn hmem
  rcases hz_ex with ⟨z, ⟨hzl, hzr⟩, hphiz⟩
  have hhz_lo : drrsH xr ≤ drrsH z := drrsH_antitone_on hxl_pos hxl_sq hzl hzr
  have hhz_hi : drrsH z ≤ drrsH xl := drrsH_antitone_on hxl_pos hxl_sq le_rfl hzl
  have hhz_pos : 0 < drrsH z := hh_xr_pos.trans_le hhz_lo
  have hyz_pos : 0 < drrsY z := Real.rpow_pos_of_pos hhz_pos _
  have hyz_lo : ar < drrsY z := lt_sixthRoot_of_pow_lt hhz_pos (har_lo.trans_le hhz_lo)
  have hyz_hi : drrsY z < bl := sixthRoot_lt_of_lt_pow hbl_pos hhz_pos (hhz_hi.trans_lt hbl_hi)
  let pt : Fin 2 → ℝ := ![z, drrsY z]
  have hpt0 : pt 0 = z := rfl
  have hpt1 : pt 1 = drrsY z := rfl
  refine ⟨pt, hzl, hzr, ?_, ?_, ?_⟩
  · rw [Fin.forall_fin_two]
    exact ⟨hxl_pos.trans_le hzl, hyz_pos⟩
  · rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [eval_drrsTrinomialSys_zero, hpt0, hpt1]
      exact hphiz
    · rw [eval_drrsTrinomialSys_one, hpt0, hpt1]
      have hy6 : (drrsY z) ^ 6 = drrsH z := sixthRoot_pow_six hhz_pos.le
      rw [hy6]
      unfold drrsH
      ring
  · rw [det_jacMap_drrs, hpt0, hpt1]
    have hz_pos : 0 < z := hxl_pos.trans_le hzl
    have hz5_lo : xl ^ 5 ≤ z ^ 5 := pow_le_pow_left₀ hxl_pos.le hzl 5
    have hz5_hi : z ^ 5 ≤ xr ^ 5 := pow_le_pow_left₀ hz_pos.le hzr 5
    have hy5_lo : ar ^ 5 ≤ (drrsY z) ^ 5 := pow_le_pow_left₀ har_pos.le hyz_lo.le 5
    have hy5_hi : (drrsY z) ^ 5 ≤ bl ^ 5 := pow_le_pow_left₀ hyz_pos.le hyz_hi.le 5
    have hxy5_lo : xl ^ 5 * ar ^ 5 ≤ z ^ 5 * (drrsY z) ^ 5 :=
      mul_le_mul hz5_lo hy5_lo (pow_nonneg har_pos.le 5) (pow_nonneg hz_pos.le 5)
    have hxy5_hi : z ^ 5 * (drrsY z) ^ 5 ≤ xr ^ 5 * bl ^ 5 :=
      mul_le_mul hz5_hi hy5_hi (pow_nonneg hyz_pos.le 5) (pow_nonneg (hz_pos.trans_le hzr).le 5)
    have hz2_lo : xl ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hxl_pos.le hzl 2
    have hz2_hi : z ^ 2 ≤ xr ^ 2 := pow_le_pow_left₀ hz_pos.le hzr 2
    have hy2_lo : ar ^ 2 ≤ (drrsY z) ^ 2 := pow_le_pow_left₀ har_pos.le hyz_lo.le 2
    have hy2_hi : (drrsY z) ^ 2 ≤ bl ^ 2 := pow_le_pow_left₀ hyz_pos.le hyz_hi.le 2
    have hfx_pos : 0 < 132 / 31 * xl ^ 2 - 1 := by linarith
    have hfy_pos : 0 < 132 / 31 * ar ^ 2 - 1 := by linarith
    have hfx_lo : 132 / 31 * xl ^ 2 - 1 ≤ 132 / 31 * z ^ 2 - 1 := by linarith
    have hfx_hi : 132 / 31 * z ^ 2 - 1 ≤ 132 / 31 * xr ^ 2 - 1 := by linarith
    have hfy_lo : 132 / 31 * ar ^ 2 - 1 ≤ 132 / 31 * (drrsY z) ^ 2 - 1 := by linarith
    have hfy_hi : 132 / 31 * (drrsY z) ^ 2 - 1 ≤ 132 / 31 * bl ^ 2 - 1 := by linarith
    have hfxy_lo : (132 / 31 * xl ^ 2 - 1) * (132 / 31 * ar ^ 2 - 1) ≤
        (132 / 31 * z ^ 2 - 1) * (132 / 31 * (drrsY z) ^ 2 - 1) :=
      mul_le_mul hfx_lo hfy_lo hfy_pos.le (hfx_pos.trans_le hfx_lo).le
    have hfxy_hi : (132 / 31 * z ^ 2 - 1) * (132 / 31 * (drrsY z) ^ 2 - 1) ≤
        (132 / 31 * xr ^ 2 - 1) * (132 / 31 * bl ^ 2 - 1) :=
      mul_le_mul hfx_hi hfy_hi (hfy_pos.trans_le hfy_lo).le
        ((hfx_pos.trans_le hfx_lo).trans_le hfx_hi).le
    rcases hdet with hpos | hneg <;> linarith

private theorem drrsTrinomialSys_nondegPosZeros_eq_five_aux
    (hbiv : ∀ c₀ a₀ b₀ c₁ a₁ b₁ : Fin 3 → ℝ,
      let f₀ := fun x : Fin 2 → ℝ => ∑ j : Fin 3, c₀ j * (x 0) ^ (a₀ j) * (x 1) ^ (b₀ j)
      let f₁ := fun x : Fin 2 → ℝ => ∑ j : Fin 3, c₁ j * (x 0) ^ (a₁ j) * (x 1) ^ (b₁ j)
      let detJ := fun x : Fin 2 → ℝ =>
        (∑ j, c₀ j * a₀ j * (x 0)⁻¹ * (x 0) ^ (a₀ j) * (x 1) ^ (b₀ j)) *
          (∑ j, c₁ j * b₁ j * (x 1)⁻¹ * (x 0) ^ (a₁ j) * (x 1) ^ (b₁ j)) -
        (∑ j, c₀ j * b₀ j * (x 1)⁻¹ * (x 0) ^ (a₀ j) * (x 1) ^ (b₀ j)) *
          (∑ j, c₁ j * a₁ j * (x 0)⁻¹ * (x 0) ^ (a₁ j) * (x 1) ^ (b₁ j))
      let Z := {x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1 ∧ f₀ x = 0 ∧ f₁ x = 0 ∧ detJ x ≠ 0}
      Z.Finite ∧ Z.ncard ≤ 5) :
    (∀ i : Fin 2, (drrsTrinomialSys i).support.card ≤ 3) ∧
    let Z := {x : Fin 2 → ℝ | (∀ r, 0 < x r) ∧ (∀ i, eval x (drrsTrinomialSys i) = 0) ∧
      ((jacobianMatrix drrsTrinomialSys).map (eval x)).det ≠ 0}
    Z.Finite ∧ Z.ncard = 5 := by
  refine ⟨drrsTrinomialSys_support_card_le, ?_⟩
  intro Z
  let cV : Fin 3 → ℝ := fun j => match j.val with | 0 => 1 | 1 => 44 / 31 | _ => -1
  let eSix : Fin 3 → ℝ := fun j => match j.val with | 0 => 6 | _ => 0
  let eCub : Fin 3 → ℝ := fun j => match j.val with | 0 => 0 | 1 => 3 | _ => 1
  have hub := hbiv cV eSix eCub cV eCub eSix
  dsimp only at hub
  have hZ_eq : Z = {x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1 ∧
      (∑ j : Fin 3, cV j * (x 0) ^ (eSix j) * (x 1) ^ (eCub j)) = 0 ∧
      (∑ j : Fin 3, cV j * (x 0) ^ (eCub j) * (x 1) ^ (eSix j)) = 0 ∧
      ((∑ j : Fin 3, cV j * eSix j * (x 0)⁻¹ * (x 0) ^ (eSix j) * (x 1) ^ (eCub j)) *
        (∑ j : Fin 3, cV j * eSix j * (x 1)⁻¹ * (x 0) ^ (eCub j) * (x 1) ^ (eSix j)) -
        (∑ j : Fin 3, cV j * eCub j * (x 1)⁻¹ * (x 0) ^ (eSix j) * (x 1) ^ (eCub j)) *
        (∑ j : Fin 3, cV j * eCub j * (x 0)⁻¹ * (x 0) ^ (eCub j) * (x 1) ^ (eSix j))) ≠ 0} := by
    ext x
    simp only [Z, Set.mem_ofPred_eq, Fin.forall_fin_two, eval_drrsTrinomialSys_zero,
      eval_drrsTrinomialSys_one, det_jacMap_drrs, Fin.sum_univ_three]
    dsimp only [cV, eSix, eCub, Fin.val_zero, Fin.val_one, Fin.val_two]
    simp only [Real.rpow_zero, Real.rpow_one, Real.rpow_ofNat]
    refine ⟨fun ⟨⟨hx0, hx1⟩, ⟨he0, he1⟩, hdet⟩ => ⟨hx0, hx1, ?_, ?_, ?_⟩,
      fun ⟨hx0, hx1, he0, he1, hdet⟩ => ⟨⟨hx0, hx1⟩, ⟨?_, ?_⟩, ?_⟩⟩
    · linarith
    · linarith
    · have hx0_ne : x 0 ≠ 0 := hx0.ne'
      have hx1_ne : x 1 ≠ 0 := hx1.ne'
      convert hdet using 1
      field_simp
      ring
    · linarith
    · linarith
    · have hx0_ne : x 0 ≠ 0 := hx0.ne'
      have hx1_ne : x 1 ≠ 0 := hx1.ne'
      convert hdet using 1
      field_simp
      ring
  have hZ_fin : Z.Finite := hZ_eq ▸ hub.1
  have hZ_le : Z.ncard ≤ 5 := hZ_eq ▸ hub.2
  obtain ⟨p₀, hp₀_l, hp₀_r, hp₀_pos, hp₀_ev, hp₀_det⟩ := exists_nondeg_drrs_zero_in_box
    (291 / 500) (147 / 250) (8191 / 10000) (512 / 625) (8179 / 10000) (409 / 500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (Or.inl ⟨by norm_num, by norm_num⟩) (Or.inl (by norm_num))
  obtain ⟨p₁, hp₁_l, hp₁_r, hp₁_pos, hp₁_ev, hp₁_det⟩ := exists_nondeg_drrs_zero_in_box
    (3607 / 5000) (5411 / 7500) (18930887 / 25000000) (1514471 / 2000000)
    (1892953 / 2500000) (37859061 / 50000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (Or.inr ⟨by norm_num, by norm_num⟩) (Or.inr (by norm_num))
  obtain ⟨p₂, hp₂_l, hp₂_r, hp₂_pos, hp₂_ev, hp₂_det⟩ := exists_nondeg_drrs_zero_in_box
    (37011 / 50000) (37013 / 50000) (37012897 / 50000000) (14805159 / 20000000)
    (14804359 / 20000000) (18505449 / 25000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (Or.inl ⟨by norm_num, by norm_num⟩) (Or.inl (by norm_num))
  obtain ⟨p₃, hp₃_l, hp₃_r, hp₃_pos, hp₃_ev, hp₃_det⟩ := exists_nondeg_drrs_zero_in_box
    (30287 / 40000) (3029 / 4000) (7214743 / 10000000) (9018429 / 12500000)
    (7213821 / 10000000) (18034553 / 25000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (Or.inr ⟨by norm_num, by norm_num⟩) (Or.inr (by norm_num))
  obtain ⟨p₄, hp₄_l, hp₄_r, hp₄_pos, hp₄_ev, hp₄_det⟩ := exists_nondeg_drrs_zero_in_box
    (409 / 500) (819 / 1000) (47 / 80) (1469 / 2500) (583 / 1000) (5831 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (Or.inl ⟨by norm_num, by norm_num⟩) (Or.inl (by norm_num))
  have hne : ∀ {u v : Fin 2 → ℝ}, u 0 < v 0 → u ≠ v := fun huv h =>
    huv.ne (congr_fun h 0)
  have hp0 : p₀ ∈ Z := ⟨hp₀_pos, hp₀_ev, hp₀_det⟩
  have hp1 : p₁ ∈ Z := ⟨hp₁_pos, hp₁_ev, hp₁_det⟩
  have hp2 : p₂ ∈ Z := ⟨hp₂_pos, hp₂_ev, hp₂_det⟩
  have hp3 : p₃ ∈ Z := ⟨hp₃_pos, hp₃_ev, hp₃_det⟩
  have hp4 : p₄ ∈ Z := ⟨hp₄_pos, hp₄_ev, hp₄_det⟩
  let S5 : Set (Fin 2 → ℝ) := {p₀, p₁, p₂, p₃, p₄}
  have hS5_sub : S5 ⊆ Z := by
    simp only [S5, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hp0, hp1, hp2, hp3, hp4⟩
  have hn0 : p₀ ∉ ({p₁, p₂, p₃, p₄} : Set (Fin 2 → ℝ)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hne (by linarith), hne (by linarith), hne (by linarith), hne (by linarith)⟩
  have hn1 : p₁ ∉ ({p₂, p₃, p₄} : Set (Fin 2 → ℝ)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hne (by linarith), hne (by linarith), hne (by linarith)⟩
  have hn2 : p₂ ∉ ({p₃, p₄} : Set (Fin 2 → ℝ)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hne (by linarith), hne (by linarith)⟩
  have hn3 : p₃ ≠ p₄ := hne (by linarith)
  have hS5_card : S5.ncard = 5 := by
    dsimp only [S5]
    rw [Set.ncard_insert_of_notMem hn0, Set.ncard_insert_of_notMem hn1,
      Set.ncard_insert_of_notMem hn2, Set.ncard_pair hn3]
  have h5_le : 5 ≤ Z.ncard := hS5_card ▸ Set.ncard_le_ncard hS5_sub hZ_fin
  exact ⟨hZ_fin, le_antisymm hZ_le h5_le⟩

private noncomputable def quadTrinomialSys : Fin 1 → MvPolynomial (Fin 1) ℝ :=
  fun _ => X 0 ^ 2 + C (-3 : ℝ) * X 0 ^ 1 - C (-2 : ℝ)

private lemma quadTrinomialSys_nondegPosZeros_eq_two :
    (∀ i : Fin 1, (quadTrinomialSys i).support.card ≤ 3) ∧
    let Z := {x : Fin 1 → ℝ | (∀ r, 0 < x r) ∧ (∀ i, eval x (quadTrinomialSys i) = 0) ∧
      ((jacobianMatrix quadTrinomialSys).map (eval x)).det ≠ 0}
    Z.Finite ∧ Z.ncard = 2 := by
  refine ⟨fun _ => ?_, ?_⟩
  · have hC : (C (-2 : ℝ) : MvPolynomial (Fin 1) ℝ).support.card ≤ 1 := by
      rw [show (C (-2 : ℝ) : MvPolynomial (Fin 1) ℝ) = C (-2 : ℝ) * X 0 ^ 0 by
        simp only [pow_zero, mul_one]]
      exact support_card_C_mul_X_pow_le_one _ _ _
    exact support_card_add_sub_le_three _ _ _
      (support_card_X_pow_le_one _ _)
      (support_card_C_mul_X_pow_le_one _ _ _)
      hC
  · intro Z
    let q₁ : Fin 1 → ℝ := fun _ => 1
    let q₂ : Fin 1 → ℝ := fun _ => 2
    have hZ_eq : Z = {q₁, q₂} := by
      ext x
      simp only [Z, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        Fin.forall_fin_one, Matrix.det_fin_one, Matrix.map_apply, jacobianMatrix, Matrix.of_apply,
        quadTrinomialSys, map_sub, map_add, pderiv_pow, pderiv_C_mul, pderiv_C,
        pderiv_X_self, map_mul, map_pow, map_natCast, map_one, map_zero, eval_X, eval_C]
      refine ⟨fun ⟨_, hev, _⟩ => ?_, ?_⟩
      · have hfac : (x 0 - 1) * (x 0 - 2) = 0 := by nlinarith
        rcases mul_eq_zero.mp hfac with h1 | h2
        · left
          funext r
          rw [Fin.eq_zero r]
          linarith
        · right
          funext r
          rw [Fin.eq_zero r]
          linarith
      · rintro (rfl | rfl)
        · dsimp only [q₁]
          refine ⟨by norm_num, by norm_num, by norm_num⟩
        · dsimp only [q₂]
          refine ⟨by norm_num, by norm_num, by norm_num⟩
    have hne : q₁ ≠ q₂ := fun h => by
      have h0 : q₁ 0 = q₂ 0 := congr_fun h 0
      dsimp only [q₁, q₂] at h0
      norm_num at h0
    rw [hZ_eq]
    exact ⟨(Set.finite_singleton q₂).insert q₁, Set.ncard_pair hne⟩

private lemma castAdd_ne_natAdd {m k : ℕ} (i : Fin m) (j : Fin k) :
    Fin.castAdd k i ≠ Fin.natAdd m j := by
  intro h
  have hv : (Fin.castAdd k i).val = (Fin.natAdd m j).val := congr_arg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  have hi : i.val < m := i.isLt
  omega

private lemma support_card_rename_le {σ τ : Type*} {f : σ → τ}
    (hf : Function.Injective f) (p : MvPolynomial σ ℝ) :
    (rename f p).support.card ≤ p.support.card := by
  classical
  rw [support_rename_of_injective hf]
  exact card_image_le

private lemma pderiv_rename_of_ne {σ τ : Type*} {f : σ → τ} {y : τ}
    (hy : ∀ x, f x ≠ y) (p : MvPolynomial σ ℝ) :
    pderiv y (rename f p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C]
    exact pderiv_C
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p x hp =>
    simp only [map_mul, rename_X, pderiv_mul, hp, zero_mul, zero_add,
      pderiv_X_of_ne (hy x), mul_zero]

private noncomputable def mvPolyBlockSum {m k : ℕ}
    (P : Fin m → MvPolynomial (Fin m) ℝ) (Q : Fin k → MvPolynomial (Fin k) ℝ) :
    Fin (m + k) → MvPolynomial (Fin (m + k)) ℝ :=
  Fin.addCases (fun i => rename (Fin.castAdd k) (P i))
    (fun j => rename (Fin.natAdd m) (Q j))

private def finAddPiEquiv (m k : ℕ) :
    ((Fin m → ℝ) × (Fin k → ℝ)) ≃ (Fin (m + k) → ℝ) where
  toFun pq := Fin.addCases pq.fst pq.snd
  invFun z := (z ∘ Fin.castAdd k, z ∘ Fin.natAdd m)
  left_inv pq := by
    rcases pq with ⟨x, y⟩
    ext i
    · simp only [Function.comp_apply, Fin.addCases_left]
    · simp only [Function.comp_apply, Fin.addCases_right]
  right_inv z := by
    funext idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · simp only [Function.comp_apply, Fin.addCases_left]
    · simp only [Function.comp_apply, Fin.addCases_right]

private lemma det_jacMap_blockSum {m k : ℕ}
    (P : Fin m → MvPolynomial (Fin m) ℝ) (Q : Fin k → MvPolynomial (Fin k) ℝ)
    (z : Fin (m + k) → ℝ) :
    ((jacobianMatrix (mvPolyBlockSum P Q)).map (eval z)).det =
      ((jacobianMatrix P).map (eval (z ∘ Fin.castAdd k))).det *
        ((jacobianMatrix Q).map (eval (z ∘ Fin.natAdd m))).det := by
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv
      ((jacobianMatrix (mvPolyBlockSum P Q)).map (eval z))]
  have hsub : ((jacobianMatrix (mvPolyBlockSum P Q)).map (eval z)).submatrix
      finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks ((jacobianMatrix P).map (eval (z ∘ Fin.castAdd k))) 0 0
        ((jacobianMatrix Q).map (eval (z ∘ Fin.natAdd m))) := by
    ext (i | j) (r | s)
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left,
        Matrix.fromBlocks_apply₁₁, Matrix.map_apply, jacobianMatrix, Matrix.of_apply,
        mvPolyBlockSum, Fin.addCases_left,
        pderiv_rename (Fin.strictMono_castAdd k).injective, eval_rename]
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.map_apply, jacobianMatrix,
        Matrix.of_apply, mvPolyBlockSum, Fin.addCases_left,
        pderiv_rename_of_ne (fun r => castAdd_ne_natAdd r s), map_zero]
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.map_apply, jacobianMatrix,
        Matrix.of_apply, mvPolyBlockSum, Fin.addCases_right,
        pderiv_rename_of_ne (fun s => (castAdd_ne_natAdd r s).symm), map_zero]
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right,
        Matrix.fromBlocks_apply₂₂, Matrix.map_apply, jacobianMatrix, Matrix.of_apply,
        mvPolyBlockSum, Fin.addCases_right,
        pderiv_rename (Fin.natAdd_injective k m), eval_rename]
  rw [hsub, Matrix.det_fromBlocks_zero₂₁]

private lemma mvPolyBlockSum_spec {m k cP cQ : ℕ}
    {P : Fin m → MvPolynomial (Fin m) ℝ} {Q : Fin k → MvPolynomial (Fin k) ℝ}
    (hPsupp : ∀ i, (P i).support.card ≤ 3) (hQsupp : ∀ j, (Q j).support.card ≤ 3)
    (hZP : let ZP := {x : Fin m → ℝ | (∀ r, 0 < x r) ∧ (∀ i, eval x (P i) = 0) ∧
      ((jacobianMatrix P).map (eval x)).det ≠ 0}; ZP.Finite ∧ ZP.ncard = cP)
    (hZQ : let ZQ := {y : Fin k → ℝ | (∀ s, 0 < y s) ∧ (∀ j, eval y (Q j) = 0) ∧
      ((jacobianMatrix Q).map (eval y)).det ≠ 0}; ZQ.Finite ∧ ZQ.ncard = cQ) :
    (∀ idx, (mvPolyBlockSum P Q idx).support.card ≤ 3) ∧
    let Z := {z : Fin (m + k) → ℝ | (∀ idx, 0 < z idx) ∧
      (∀ idx, eval z (mvPolyBlockSum P Q idx) = 0) ∧
      ((jacobianMatrix (mvPolyBlockSum P Q)).map (eval z)).det ≠ 0}
    Z.Finite ∧ Z.ncard = cP * cQ := by
  refine ⟨fun idx => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · simp only [mvPolyBlockSum, Fin.addCases_left]
      exact (support_card_rename_le (Fin.strictMono_castAdd k).injective (P i)).trans (hPsupp i)
    · simp only [mvPolyBlockSum, Fin.addCases_right]
      exact (support_card_rename_le (Fin.natAdd_injective k m) (Q j)).trans (hQsupp j)
  · intro Z
    let ZP := {x : Fin m → ℝ | (∀ r, 0 < x r) ∧ (∀ i, eval x (P i) = 0) ∧
      ((jacobianMatrix P).map (eval x)).det ≠ 0}
    let ZQ := {y : Fin k → ℝ | (∀ s, 0 < y s) ∧ (∀ j, eval y (Q j) = 0) ∧
      ((jacobianMatrix Q).map (eval y)).det ≠ 0}
    have hZ_img : Z = (finAddPiEquiv m k) '' (ZP ×ˢ ZQ) := by
      ext z
      constructor
      · intro ⟨hz_pos, hz_ev, hz_det⟩
        rw [det_jacMap_blockSum, mul_ne_zero_iff] at hz_det
        refine ⟨(z ∘ Fin.castAdd k, z ∘ Fin.natAdd m), ⟨?_, ?_⟩,
          (finAddPiEquiv m k).apply_symm_apply z⟩
        · refine ⟨fun r => hz_pos (Fin.castAdd k r), fun i => ?_, hz_det.1⟩
          have hi := hz_ev (Fin.castAdd k i)
          simp only [mvPolyBlockSum, Fin.addCases_left, eval_rename] at hi
          exact hi
        · refine ⟨fun s => hz_pos (Fin.natAdd m s), fun j => ?_, hz_det.2⟩
          have hj := hz_ev (Fin.natAdd m j)
          simp only [mvPolyBlockSum, Fin.addCases_right, eval_rename] at hj
          exact hj
      · rintro ⟨⟨x, y⟩, ⟨⟨hx_pos, hx_ev, hx_det⟩, ⟨hy_pos, hy_ev, hy_det⟩⟩, rfl⟩
        have hleft : (finAddPiEquiv m k (x, y)) ∘ Fin.castAdd k = x :=
          congr_arg Prod.fst ((finAddPiEquiv m k).symm_apply_apply (x, y))
        have hright : (finAddPiEquiv m k (x, y)) ∘ Fin.natAdd m = y :=
          congr_arg Prod.snd ((finAddPiEquiv m k).symm_apply_apply (x, y))
        refine ⟨?_, ?_, ?_⟩
        · intro idx
          refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
          · simp only [finAddPiEquiv, Equiv.coe_fn_mk, Fin.addCases_left]
            exact hx_pos i
          · simp only [finAddPiEquiv, Equiv.coe_fn_mk, Fin.addCases_right]
            exact hy_pos j
        · intro idx
          refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
          · simp only [mvPolyBlockSum, Fin.addCases_left, eval_rename, hleft]
            exact hx_ev i
          · simp only [mvPolyBlockSum, Fin.addCases_right, eval_rename, hright]
            exact hy_ev j
        · rw [det_jacMap_blockSum, hleft, hright]
          exact mul_ne_zero hx_det hy_det
    rw [hZ_img]
    refine ⟨(hZP.1.prod hZQ.1).image _, ?_⟩
    rw [Set.ncard_image_of_injective _ (finAddPiEquiv m k).injective, Set.ncard_prod,
      hZP.2, hZQ.2]

private theorem exists_mvPolyTrinomialSys_nondegPosZeros_eq_aux
    (hdrrs : (∀ i : Fin 2, (drrsTrinomialSys i).support.card ≤ 3) ∧
      let Z := {x : Fin 2 → ℝ | (∀ r, 0 < x r) ∧ (∀ i, eval x (drrsTrinomialSys i) = 0) ∧
        ((jacobianMatrix drrsTrinomialSys).map (eval x)).det ≠ 0}
      Z.Finite ∧ Z.ncard = 5)
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ P : Fin n → MvPolynomial (Fin n) ℝ,
      (∀ i, (P i).support.card ≤ 3) ∧
      2 ^ n < 5 ^ (n / 2) * 2 ^ (n % 2) ∧
      let Z := {x : Fin n → ℝ | (∀ r, 0 < x r) ∧ (∀ i, eval x (P i) = 0) ∧
        ((jacobianMatrix P).map (eval x)).det ≠ 0}
      Z.Finite ∧ Z.ncard = 5 ^ (n / 2) * 2 ^ (n % 2) := by
  rcases hdrrs with ⟨hdrrs_supp, hdrrs_fin, hdrrs_card⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 => omega
    | 2 =>
      exact ⟨drrsTrinomialSys, hdrrs_supp, by norm_num, hdrrs_fin, hdrrs_card⟩
    | 3 =>
      rcases quadTrinomialSys_nondegPosZeros_eq_two with ⟨hquad_supp, hquad_fin, hquad_card⟩
      rcases mvPolyBlockSum_spec hdrrs_supp hquad_supp
        ⟨hdrrs_fin, hdrrs_card⟩ ⟨hquad_fin, hquad_card⟩ with ⟨hsum_supp, hsum_fin, hsum_card⟩
      exact ⟨mvPolyBlockSum drrsTrinomialSys quadTrinomialSys, hsum_supp, by norm_num,
        hsum_fin, hsum_card⟩
    | n' + 4 =>
      obtain ⟨Pm, hPm_supp, hPm_lt, hPm_Z⟩ := ih (n' + 2) (by omega) (by omega)
      rcases mvPolyBlockSum_spec hPm_supp hdrrs_supp hPm_Z ⟨hdrrs_fin, hdrrs_card⟩ with
        ⟨hsum_supp, hsum_fin, hsum_card⟩
      have hdiv : (n' + 4) / 2 = (n' + 2) / 2 + 1 := by omega
      have hmod : (n' + 4) % 2 = (n' + 2) % 2 := by omega
      have htarget : 5 ^ ((n' + 4) / 2) * 2 ^ ((n' + 4) % 2) =
          (5 ^ ((n' + 2) / 2) * 2 ^ ((n' + 2) % 2)) * 5 := by
        rw [hdiv, hmod]
        ring
      have hlt : 2 ^ (n' + 4) < 5 ^ ((n' + 4) / 2) * 2 ^ ((n' + 4) % 2) := by
        rw [htarget, show 2 ^ (n' + 4) = 2 ^ (n' + 2) * 4 by ring]
        omega
      refine ⟨mvPolyBlockSum (m := n' + 2) (k := 2) Pm drrsTrinomialSys,
        hsum_supp, hlt, hsum_fin, ?_⟩
      rw [htarget]
      exact hsum_card


/-- Each polynomial in `drrsTrinomialSys` has monomial support cardinality at most `3`, and the
system has **exactly `5`** strictly positive Jacobian-nondegenerate common zeros in `ℝ_{>0}^2`
(exceeding `(3 - 1) ^ 2 = 4`; after B. Haas, *Beiträge Algebra Geom.* 2002, and A. Dickenstein,
J. M. Rojas, K. Rusek, and J. Shih, *Moscow Math. J.* 2007 [exact locators not verified
offline]). -/
theorem drrsTrinomialSys_nondegPosZeros_eq_five :
    (∀ i : Fin 2, (drrsTrinomialSys i).support.card ≤ 3) ∧
    let Z := {x : Fin 2 → ℝ | (∀ r, 0 < x r) ∧ (∀ i, eval x (drrsTrinomialSys i) = 0) ∧
      ((jacobianMatrix drrsTrinomialSys).map (eval x)).det ≠ 0}
    Z.Finite ∧ Z.ncard = 5 :=
  drrsTrinomialSys_nondegPosZeros_eq_five_aux ncard_nondegPosZeros_bivariateTrinomials_le

/-- For every `n ≥ 2`, there exist `n` trinomials in `MvPolynomial (Fin n) ℝ` with **exactly
`5 ^ (n / 2) * 2 ^ (n % 2) > 2 ^ n`** strictly positive Jacobian-nondegenerate common zeros in
`ℝ_{>0}^n`, refuting Kushnirenko's conjecture in every dimension `n ≥ 2` (after B. Haas,
*Beiträge Algebra Geom.* 2002, and A. Dickenstein, J. M. Rojas, K. Rusek, and J. Shih,
*Moscow Math. J.* 2007 [exact locators not verified offline]). -/
theorem exists_mvPolyTrinomialSys_nondegPosZeros_eq (n : ℕ) (hn : 2 ≤ n) :
    ∃ P : Fin n → MvPolynomial (Fin n) ℝ,
      (∀ i, (P i).support.card ≤ 3) ∧
      2 ^ n < 5 ^ (n / 2) * 2 ^ (n % 2) ∧
      let Z := {x : Fin n → ℝ | (∀ r, 0 < x r) ∧ (∀ i, eval x (P i) = 0) ∧
        ((jacobianMatrix P).map (eval x)).det ≠ 0}
      Z.Finite ∧ Z.ncard = 5 ^ (n / 2) * 2 ^ (n % 2) :=
  exists_mvPolyTrinomialSys_nondegPosZeros_eq_aux drrsTrinomialSys_nondegPosZeros_eq_five n hn

end MvPolynomial

end
