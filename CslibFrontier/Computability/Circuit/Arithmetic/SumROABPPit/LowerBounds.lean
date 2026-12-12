/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Generator
public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Model
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.AdjoinRoot
import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.RankPreservationW2

/-!
# Sharp Lower Bounds (Separators) for Division-Free Shpilka–Volkovich Generators

This module proves original matching lower-bound separators against the division-free
Shpilka–Volkovich generator `svGen α K` [ShpilkaVolkovich2015] over **every** field:

## Main definitions

- `cauchyLoewnerH1`: 3-variable Cauchy–Loewner separator polynomial for width-2 ROABPs.
- `f2FourVarSeparator`, `GF4`, `gf4Nodes`: 4-variable base-`ZMod 2` width-2 ROABP separator and
  distinct interpolation nodes in `𝔽₄ = AdjoinRoot f2Quad`.
- `vandermondeDelta`, `twoSumSeparator`: Vandermonde discriminant and characteristic-free two-sum
  separator polynomial on `n ≥ 6` variables.

## Main results

- `cauchyLoewnerH1_vanishes_svGen_one`, `cauchyLoewnerH1_base_vanishes_svGen_one`: unconditional
  vanishing of `cauchyLoewnerH1` on `svGen α 1` over any commutative ring `R` and base-ring
  descent `R →ₐ S`.
- `tight_svGen_single_w2`: exact single-ROABP tightness `K*(1, 2) = 2` for `n ≥ 3` over any
  field `E` with injective `α : Fin n → E`.
- `f2FourVarSeparator_vanishes_svGen_one_and_hit_two`: base-`ZMod 2` 4-variable width-2 ROABP
  vanishing on `svGen gf4Nodes 1` over `GF4 = AdjoinRoot f2Quad` and hit by `svGen gf4Nodes 2`.
- `lagrange_h1_sv2_identity`: characteristic-free identity
  `N(y₁, y₂) = z₁ z₂ Δ(a, b, c) (y₁ - y₂) ^ 2` over any commutative ring `R`.
- `twoSumSeparator_isSumDistinctOrderROABP_w2`: expresses `twoSumSeparator hn α` as a sum of two
  multilinear width-2 ROABPs with strictly distinct orders (`P₁.order ≠ P₂.order`).
- `twoSumSeparator_base_vanishes_svGen_two_and_hit_three`: base-field `F[x]` two-sum separator
  (`n ≥ 6`) vanishing identically on `svGen α 2` and hit by `svGen α 3` (`K*(2, 2) ≥ 3`).

## References

- [A. Shpilka and I. Volkovich, *Read-once polynomial identity testing*][ShpilkaVolkovich2015]
  (the division-free `svGen` generator; the matching width-2 ROABP separator lower bounds here are
  original)
-/

public section

namespace Cslib.Circuits.Arithmetic.SumROABPPit

open MvPolynomial
open scoped Polynomial Matrix

/-! ### §1. Cauchy–Loewner Separator `h₁` (`K*(1, 2) = 2`) -/

/-- The 3-variable Cauchy–Loewner polynomial
`(a - b) x_i x_j + (b - c) x_j x_k + (c - a) x_k x_i`. -/
@[expose] noncomputable def cauchyLoewnerH1 {R : Type*} [CommRing R] {n : ℕ}
    (a b c : R) (i j k : Fin n) : MvPolynomial (Fin n) R :=
  C (a - b) * X i * X j + C (b - c) * X j * X k + C (c - a) * X k * X i

/-- `cauchyLoewnerH1 a b c i j k` is nonzero whenever `a ≠ b` and `k` differs from `i` and `j`. -/
theorem cauchyLoewnerH1_ne_zero {R : Type*} [CommRing R] {n : ℕ}
    {a b c : R} (hab : a ≠ b) {i j k : Fin n} (hik : i ≠ k) (hjk : j ≠ k) :
    cauchyLoewnerH1 a b c i j k ≠ 0 := by
  classical
  intro h
  have hev := congrArg (MvPolynomial.eval fun v : Fin n => if v = i ∨ v = j then (1 : R) else 0) h
  simp only [cauchyLoewnerH1, map_add, map_mul, map_zero, eval_C, eval_X, true_or, or_true,
    ↓reduceIte, hik.symm, hjk.symm, mul_one, mul_zero, add_zero, or_self] at hev
  exact hab (sub_eq_zero.mp hev)

private theorem cauchyLoewnerH1_eval_factor {R : Type*} [CommRing R] (a b c y z Q : R) :
    (a - b) * (z * ((y - b) * (y - c) * Q)) * (z * ((y - a) * (y - c) * Q)) +
    (b - c) * (z * ((y - a) * (y - c) * Q)) * (z * ((y - a) * (y - b) * Q)) +
    (c - a) * (z * ((y - a) * (y - b) * Q)) * (z * ((y - b) * (y - c) * Q)) = 0 := by
  ring

private theorem aeval_lagrangeBasis_triple {E R : Type*} [CommRing E] [CommRing R] [Algebra E R]
    {n : ℕ} (α : Fin n → E) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (y : R) :
    let Q : R := ∏ r ∈ (Finset.univ : Finset (Fin n)).filter (fun r => r ≠ i ∧ r ≠ j ∧ r ≠ k),
      (y - algebraMap E R (α r))
    Polynomial.aeval y (lagrangeBasis α i) =
      (y - algebraMap E R (α j)) * (y - algebraMap E R (α k)) * Q ∧
    Polynomial.aeval y (lagrangeBasis α j) =
      (y - algebraMap E R (α i)) * (y - algebraMap E R (α k)) * Q ∧
    Polynomial.aeval y (lagrangeBasis α k) =
      (y - algebraMap E R (α i)) * (y - algebraMap E R (α j)) * Q := by
  classical
  intro Q
  let S : Finset (Fin n) := Finset.univ.filter fun r => r ≠ i ∧ r ≠ j ∧ r ≠ k
  have hgen : ∀ (u v w : Fin n), v ≠ w → v ∉ S → w ∉ S →
      Finset.univ.erase u = insert v (insert w S) → Polynomial.aeval y (lagrangeBasis α u) =
        (y - algebraMap E R (α v)) * (y - algebraMap E R (α w)) * Q := by
    intro u v w hvw hv hw hset
    simp only [lagrangeBasis, map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hset]
    rw [Finset.prod_insert (by simp [hvw, hv]), Finset.prod_insert hw, mul_assoc]
  have hiS : i ∉ S := by simp [S]
  have hjS : j ∉ S := by simp [S]
  have hkS : k ∉ S := by simp [S]
  refine ⟨hgen i j k hjk hjS hkS ?_, hgen j i k hik hiS hkS ?_, hgen k i j hij hiS hjS ?_⟩
  all_goals
    ext r
    simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
      Finset.mem_filter, true_and]
    constructor
    · intro h
      by_cases h1 : r = i <;> by_cases h2 : r = j <;> by_cases h3 : r = k <;> tauto
    · rintro (rfl | rfl | ⟨_, _, _⟩) <;>
        simp only [ne_eq, hij.symm, hik.symm, hjk.symm, not_false_eq_true, *]

private theorem aeval_C_eq_C_eval {E : Type*} [CommRing E] (p : E[X]) (a : E) :
    Polynomial.aeval (Polynomial.C a) p = Polynomial.C (p.eval a) := by
  simpa only [Algebra.ofId_apply, Polynomial.algebraMap_eq, Polynomial.coe_aeval_eq_eval] using
    Polynomial.aeval_algHom_apply (Algebra.ofId E E[X]) a p

/-- Width-2 multilinear ROABP layer block evaluating `cauchyLoewnerH1 a b c` at positions `0, 1, 2`.
-/
private noncomputable def h1TripleLayer {F : Type*} [Field F] (a b c : F) :
    Fin 3 → Matrix (Fin 2) (Fin 2) F[X]
  | ⟨0, _⟩ => ![![Polynomial.X, 1], ![0, 0]]
  | ⟨1, _⟩ => ![![Polynomial.C (a - b) * Polynomial.X, Polynomial.C (c - a)],
                ![0, Polynomial.C (b - c) * Polynomial.X]]
  | ⟨2, _⟩ => ![![1, 0], ![Polynomial.X, 0]]

private theorem h1TripleLayer_natDegree_le {F : Type*} [Field F] (a b c : F)
    (k : Fin 3) (i j : Fin 2) : (h1TripleLayer a b c k i j).natDegree ≤ 1 := by
  have hcx : ∀ r : F, (Polynomial.C r * Polynomial.X).natDegree ≤ 1 := fun r =>
    (Polynomial.natDegree_C_mul_le r Polynomial.X).trans (by simp)
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp only [h1TripleLayer, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Polynomial.natDegree_X, Polynomial.natDegree_one,
      Polynomial.natDegree_zero, Polynomial.natDegree_C, le_rfl, zero_le, hcx]

/-- Explicit width-2 multilinear `UnknownOrderROABP` placing `h1TripleLayer a b c` on indices
`< 3` and identity layers past index `2` (evaluates `cauchyLoewnerH1 a b c` when `3 ≤ n`). -/
private noncomputable def h1ROABP {F : Type*} [Field F] {n : ℕ} (a b c : F) :
    UnknownOrderROABP F n 1 2 where
  order := Equiv.refl (Fin n)
  leftVec := ![1, 0]
  rightVec := ![1, 0]
  layer t := if ht : t.val < 3 then h1TripleLayer a b c ⟨t.val, ht⟩ else 1
  layer_natDegree_le t i j := by
    split_ifs with ht
    · exact h1TripleLayer_natDegree_le a b c ⟨t.val, ht⟩ i j
    · simp only [Matrix.one_apply]
      split_ifs <;> simp

private theorem intervalProd_one_tail {F : Type*} [Field F] {n d w : ℕ}
    (P : UnknownOrderROABP F n d w) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n)
    (hone : ∀ t : Fin n, a ≤ t.val → t.val < b → P.layer t = 1) :
    P.intervalProd a b = 1 := by
  induction b with
  | zero => exact P.intervalProd_empty (Nat.zero_le a)
  | succ b ih =>
    by_cases h : a = b + 1
    · rw [h, P.intervalProd_empty le_rfl]
    · rw [← P.intervalProd_mul (b := b) (by omega) (Nat.le_succ b),
        ih (by omega) (by omega) (fun t h1 h2 => hone t h1 (by omega)), Matrix.one_mul,
        P.intervalProd_singleton ⟨b, hb⟩, hone ⟨b, hb⟩ (by dsimp; omega) (by dsimp; omega)]
      exact Matrix.ext fun i j => by simp [Matrix.one_apply]

private theorem h1ROABP_evalPoly {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) (a b c : F) :
    (h1ROABP (n := n) a b c).evalPoly =
      cauchyLoewnerH1 a b c ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ := by
  let P : UnknownOrderROABP F n 1 2 := h1ROABP a b c
  have htail : P.intervalProd 3 n = 1 := intervalProd_one_tail P hn le_rfl fun t ht _ => by
    simp [P, h1ROABP, show ¬ t.val < 3 by omega]
  have h03 : P.intervalProd 0 n = P.intervalProd 0 1 * P.intervalProd 1 2 * P.intervalProd 2 3 := by
    rw [← P.intervalProd_mul (b := 3) (Nat.zero_le _) hn, htail, Matrix.mul_one,
      ← P.intervalProd_mul (b := 2) (Nat.zero_le _) (by decide : 2 ≤ 3),
      ← P.intervalProd_mul (b := 1) (Nat.zero_le _) (by decide : 1 ≤ 2)]
  rw [UnknownOrderROABP.evalPoly, h03,
    P.intervalProd_singleton ⟨0, by omega⟩, P.intervalProd_singleton ⟨1, by omega⟩,
    P.intervalProd_singleton ⟨2, by omega⟩]
  simp [P, h1ROABP, Fin.sum_univ_two, Matrix.mul_apply, Matrix.map, h1TripleLayer, cauchyLoewnerH1]
  ring

/-- `cauchyLoewnerH1 a b c` on the first three coordinates is a width-2 multilinear ROABP. -/
theorem cauchyLoewnerH1_isROABP_w2 {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) (a b c : F) :
    IsSumUnknownOrderROABP 1 1 2
      (cauchyLoewnerH1 (n := n) a b c ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) :=
  ⟨fun _ => h1ROABP a b c, by rw [Fin.sum_univ_one, h1ROABP_evalPoly hn]⟩

/-- `cauchyLoewnerH1 (α i) (α j) (α k) i j k` vanishes identically on `svGen α 1` over **every**
commutative ring `R` and for all `i j k : Fin n`. -/
theorem cauchyLoewnerH1_vanishes_svGen_one {R : Type*} [CommRing R] {n : ℕ} (α : Fin n → R)
    (i j k : Fin n) :
    MvPolynomial.aeval (svGen α 1) (cauchyLoewnerH1 (α i) (α j) (α k) i j k) = 0 := by
  by_cases hij : i = j
  · subst hij
    have h0 : cauchyLoewnerH1 (α i) (α i) (α k) i i k = 0 := by
      simp only [cauchyLoewnerH1, map_sub]
      ring
    rw [h0, map_zero]
  by_cases hik : i = k
  · subst hik
    have h0 : cauchyLoewnerH1 (α i) (α j) (α i) i j i = 0 := by
      simp only [cauchyLoewnerH1, map_sub]
      ring
    rw [h0, map_zero]
  by_cases hjk : j = k
  · subst hjk
    have h0 : cauchyLoewnerH1 (α i) (α j) (α j) i j j = 0 := by
      simp only [cauchyLoewnerH1, map_sub]
      ring
    rw [h0, map_zero]
  have ⟨hi, hj, hk⟩ := aeval_lagrangeBasis_triple α hij hik hjk
    (X (Sum.inl 0) : MvPolynomial (Fin 1 ⊕ Fin 1) R)
  simp only [cauchyLoewnerH1, map_add, map_mul, aeval_C, aeval_X, svGen, Fin.sum_univ_one,
    hi, hj, hk, map_sub]
  exact cauchyLoewnerH1_eval_factor _ _ _ _ _ _

/-- Base-ring variant: when `α : Fin n → S` takes values from `α₀ : Fin n → R`, the separator
lies in `R[x]` itself and vanishes on `svGen α 1`. -/
theorem cauchyLoewnerH1_base_vanishes_svGen_one {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {n : ℕ} (α₀ : Fin n → R) (i j k : Fin n) :
    MvPolynomial.aeval (svGen (fun r => algebraMap R S (α₀ r)) 1)
      (MvPolynomial.map (algebraMap R S) (cauchyLoewnerH1 (α₀ i) (α₀ j) (α₀ k) i j k)) = 0 := by
  have hm : MvPolynomial.map (algebraMap R S) (cauchyLoewnerH1 (α₀ i) (α₀ j) (α₀ k) i j k) =
      cauchyLoewnerH1 (algebraMap R S (α₀ i)) (algebraMap R S (α₀ j))
        (algebraMap R S (α₀ k)) i j k := by
    simp [cauchyLoewnerH1]
  rw [hm]
  exact cauchyLoewnerH1_vanishes_svGen_one _ i j k

/-- **Exact tightness `K*(1, 2) = 2`:** For any `n ≥ 3` and injective `α : Fin n → E`, there is a
nonzero multilinear width-2 ROABP polynomial `f ∈ E[x]` vanishing on `svGen α 1`, while every
nonzero width-2 ROABP polynomial over `E` (in arbitrary order and arbitrary degree `d`) is hit by
`svGen α 2`. -/
theorem tight_svGen_single_w2 {E : Type*} [Field E] {n : ℕ} (hn : 3 ≤ n)
    {α : Fin n → E} (hα : Function.Injective α) :
    (∃ f : MvPolynomial (Fin n) E, IsSumUnknownOrderROABP 1 1 2 f ∧ f ≠ 0 ∧
      MvPolynomial.aeval (svGen α 1) f = 0 ∧ MvPolynomial.aeval (svGen α 2) f ≠ 0) ∧
    (∀ (d : ℕ) (P : UnknownOrderROABP E n d 2), P.evalPoly ≠ 0 →
      MvPolynomial.aeval (svGen α 2) P.evalPoly ≠ 0) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by dsimp [i₀, i₁]; omega)
  have h02 : i₀ ≠ i₂ := Fin.ne_of_val_ne (by dsimp [i₀, i₂]; omega)
  have h12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by dsimp [i₁, i₂]; omega)
  have hall : ∀ (d : ℕ) (P : UnknownOrderROABP E n d 2), P.evalPoly ≠ 0 →
      MvPolynomial.aeval (svGen α 2) P.evalPoly ≠ 0 := fun d P hne => by
    simpa only [Algebra.algebraMap_self, MvPolynomial.map_id, RingHom.id_apply] using
      aeval_svGen_two_ne_zero_single_w2 (E := E) P hα hne
  have hne : cauchyLoewnerH1 (α i₀) (α i₁) (α i₂) i₀ i₁ i₂ ≠ 0 :=
    cauchyLoewnerH1_ne_zero (fun h => h01 (hα h)) h02 h12
  refine ⟨⟨_, cauchyLoewnerH1_isROABP_w2 hn (α i₀) (α i₁) (α i₂), hne,
    cauchyLoewnerH1_vanishes_svGen_one α i₀ i₁ i₂,
    (h1ROABP_evalPoly (F := E) hn (α i₀) (α i₁) (α i₂)) ▸ hall 1 (h1ROABP (α i₀) (α i₁) (α i₂))
        ((h1ROABP_evalPoly (F := E) hn (α i₀) (α i₁) (α i₂)).symm ▸ hne)⟩, hall⟩

/-! ### §2. Base-`𝔽₂` 4-Variable Separator over `𝔽₄ = AdjoinRoot f2Quad` -/

/-- The explicit 4-variable base-`𝔽₂` polynomial `x₀ x₁ (x₂ + x₃) + x₂ x₃ (x₀ + x₁) = e₃`. -/
@[expose] noncomputable def f2FourVarSeparator : MvPolynomial (Fin 4) (ZMod 2) :=
  X 0 * X 1 * (X 2 + X 3) + X 2 * X 3 * (X 0 + X 1)

/-- `f2FourVarSeparator` is nonzero. -/
theorem f2FourVarSeparator_ne_zero : f2FourVarSeparator ≠ 0 := by
  intro h
  have hev := congrArg (MvPolynomial.eval ![1, 1, 1, 0]) h
  simp [f2FourVarSeparator] at hev

/-- Explicit width-2 multilinear ROABP over `ZMod 2` computing `f2FourVarSeparator`. -/
private noncomputable def f2FourVarROABP : UnknownOrderROABP (ZMod 2) 4 1 2 where
  order := Equiv.refl (Fin 4)
  leftVec := ![1, 0]
  rightVec := ![1, 0]
  layer
    | 0 => ![![Polynomial.X, 1], ![0, 0]]
    | 1 => ![![Polynomial.X, 1], ![0, Polynomial.X]]
    | 2 => ![![Polynomial.X, 1], ![0, Polynomial.X]]
    | 3 => ![![1, 0], ![Polynomial.X, 0]]
  layer_natDegree_le t i j := by fin_cases t <;> fin_cases i <;> fin_cases j <;> simp

private theorem f2FourVarROABP_evalPoly : f2FourVarROABP.evalPoly = f2FourVarSeparator := by
  have h04 : f2FourVarROABP.intervalProd 0 4 =
      f2FourVarROABP.intervalProd 0 1 * f2FourVarROABP.intervalProd 1 2 *
      f2FourVarROABP.intervalProd 2 3 * f2FourVarROABP.intervalProd 3 4 := by
    rw [← f2FourVarROABP.intervalProd_mul (b := 3) (Nat.zero_le _) (by decide : 3 ≤ 4),
      ← f2FourVarROABP.intervalProd_mul (b := 2) (Nat.zero_le _) (by decide : 2 ≤ 3),
      ← f2FourVarROABP.intervalProd_mul (b := 1) (Nat.zero_le _) (by decide : 1 ≤ 2)]
  rw [UnknownOrderROABP.evalPoly, h04, f2FourVarROABP.intervalProd_singleton ⟨0, by decide⟩,
    f2FourVarROABP.intervalProd_singleton ⟨1, by decide⟩,
    f2FourVarROABP.intervalProd_singleton ⟨2, by decide⟩,
    f2FourVarROABP.intervalProd_singleton ⟨3, by decide⟩]
  simp [f2FourVarROABP, Fin.sum_univ_two, Matrix.mul_apply, Matrix.map, f2FourVarSeparator]
  ring

/-- `f2FourVarSeparator` is computable by a single width-2 multilinear ROABP over `ZMod 2`. -/
theorem f2FourVarSeparator_isROABP_w2 : IsSumUnknownOrderROABP 1 1 2 f2FourVarSeparator :=
  ⟨fun _ => f2FourVarROABP, by rw [Fin.sum_univ_one, f2FourVarROABP_evalPoly]⟩

/-- The explicit 4-element extension `𝔽₄ = 𝔽₂[ω] / (ω² + ω + 1)` via `f2Quad`. -/
abbrev GF4 : Type := AdjoinRoot f2Quad

private theorem gf4_root_sq : (AdjoinRoot.root f2Quad) ^ 2 + AdjoinRoot.root f2Quad + 1 = 0 := by
  have h := AdjoinRoot.eval₂_root f2Quad
  conv_lhs at h =>
    arg 3
    rw [f2Quad]
  simpa only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_one] using h

private theorem gf4_char2 (x : GF4) : x + x = 0 := by
  have h : (algebraMap (ZMod 2) GF4) (1 + 1) = 0 := by
    rw [show (1 + 1 : ZMod 2) = 0 from rfl, map_zero]
  rw [map_add, map_one] at h
  calc x + x = (1 + 1) * x := by ring
    _ = 0 := by rw [h, zero_mul]

/-- The distinct node map `![0, 1, ω, ω + 1] : Fin 4 → GF4`. -/
@[expose] noncomputable def gf4Nodes : Fin 4 → GF4 :=
  ![0, 1, AdjoinRoot.root f2Quad, AdjoinRoot.root f2Quad + 1]

/-- The four nodes `![0, 1, ω, ω + 1]` in `GF4` are pairwise distinct. -/
theorem gf4Nodes_injective : Function.Injective gf4Nodes := by
  have : Fact (Irreducible f2Quad) := ⟨irreducible_f2Quad⟩
  let ω := AdjoinRoot.root f2Quad
  have hω : ω ^ 2 + ω + 1 = 0 := gf4_root_sq
  have hω0 : ω ≠ 0 := fun h => by simp [h] at hω
  have hω1 : ω ≠ 1 := fun h => by
    rw [h] at hω
    exact one_ne_zero (by linear_combination hω - gf4_char2 1 : (1 : GF4) = 0)
  have hω1_0 : ω + 1 ≠ 0 := fun h => hω1 (by linear_combination h - gf4_char2 1)
  have hω1_1 : ω + 1 ≠ 1 := fun h => hω0 (by linear_combination h)
  have hω_ne : ω ≠ ω + 1 := fun h => one_ne_zero (by linear_combination -h : (1 : GF4) = 0)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [gf4Nodes] at hij ⊢
  all_goals try dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hij ⊢
  all_goals first
    | exact absurd hij zero_ne_one
    | exact absurd hij.symm zero_ne_one
    | exact absurd hij.symm hω0
    | exact absurd hij hω0
    | exact absurd hij.symm hω1
    | exact absurd hij hω1
    | exact absurd hij.symm hω1_0
    | exact absurd hij hω1_0
    | exact absurd hij.symm hω1_1
    | exact absurd hij hω1_1
    | exact absurd hij hω_ne
    | exact absurd hij.symm hω_ne

/-- The genuine base-`𝔽₂` polynomial `f2FourVarSeparator` vanishes identically on `svGen gf4Nodes 1`
over `GF4` and is hit by `svGen gf4Nodes 2`. -/
theorem f2FourVarSeparator_vanishes_svGen_one_and_hit_two : MvPolynomial.aeval (svGen gf4Nodes 1)
      (MvPolynomial.map (algebraMap (ZMod 2) GF4) f2FourVarSeparator) = 0 ∧
    MvPolynomial.aeval (svGen gf4Nodes 2)
      (MvPolynomial.map (algebraMap (ZMod 2) GF4) f2FourVarSeparator) ≠ 0 := by
  have : Fact (Irreducible f2Quad) := ⟨irreducible_f2Quad⟩
  constructor
  · let y : MvPolynomial (Fin 1 ⊕ Fin 1) GF4 := X (Sum.inl 0)
    let z : MvPolynomial (Fin 1 ⊕ Fin 1) GF4 := X (Sum.inr 0)
    let ω : MvPolynomial (Fin 1 ⊕ Fin 1) GF4 := C (AdjoinRoot.root f2Quad)
    have h2 : (2 : MvPolynomial (Fin 1 ⊕ Fin 1) GF4) = 0 := by
      have := congrArg (C : GF4 →+* MvPolynomial (Fin 1 ⊕ Fin 1) GF4) (gf4_char2 1)
      rw [map_add, map_one, map_zero, ← two_mul, mul_one] at this
      exact this
    have hsv : ∀ i : Fin 4, svGen gf4Nodes 1 i =
        z * ∏ r ∈ (Finset.univ : Finset (Fin 4)).erase i, (y - C (gf4Nodes r)) := fun i => by
      simp [svGen, lagrangeBasis, y, z, algebraMap_eq]
    have h0 : svGen gf4Nodes 1 0 = z * (y - 1) * (y - ω) * (y - (ω + 1)) := by
      rw [hsv 0, show (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} by decide]
      simp [gf4Nodes, ω]
      ring
    have h1 : svGen gf4Nodes 1 1 = z * y * (y - ω) * (y - (ω + 1)) := by
      rw [hsv 1, show (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} by decide]
      simp [gf4Nodes, ω]
      ring
    have h2' : svGen gf4Nodes 1 2 = z * y * (y - 1) * (y - (ω + 1)) := by
      rw [hsv 2, show (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} by decide]
      simp [gf4Nodes, ω]
      ring
    have h3 : svGen gf4Nodes 1 3 = z * y * (y - 1) * (y - ω) := by
      rw [hsv 3, show (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} by decide]
      simp [gf4Nodes, ω]
      ring
    simp only [f2FourVarSeparator, map_add, map_mul, map_X, aeval_X, h0, h1, h2', h3]
    linear_combination
      (z ^ 3 * y ^ 2 * (y - 1) ^ 2 * (y - ω) ^ 2 * (y - (ω + 1)) ^ 2 * (2 * y - ω - 1)) * h2
  · rw [← f2FourVarROABP_evalPoly]
    exact aeval_svGen_two_ne_zero_single_w2 f2FourVarROABP gf4Nodes_injective
      (f2FourVarROABP_evalPoly ▸ f2FourVarSeparator_ne_zero)

/-! ### §3. Characteristic-Free Two-Sum Separator `f_{2,2}` (`K*(2, 2) ≥ 3`) -/

/-- Vandermonde triple discriminant `(a - b) (b - c) (c - a)`. -/
@[expose] def vandermondeDelta {R : Type*} [CommRing R] (a b c : R) : R :=
  (a - b) * (b - c) * (c - a)

/-- `vandermondeDelta a b c` is nonzero for pairwise distinct elements `a, b, c` of an integral
domain. -/
theorem vandermondeDelta_ne_zero {R : Type*} [CommRing R] [IsDomain R] {a b c : R}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : vandermondeDelta a b c ≠ 0 :=
  mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hbc)) (sub_ne_zero.mpr hca)

/-- **Characteristic-free Lagrange identity** for `cauchyLoewnerH1` evaluated on two spikes:
`N(y₁, y₂) = z₁ z₂ Δ(a, b, c) (y₁ - y₂)²` over any commutative ring `R`. -/
theorem lagrange_h1_sv2_identity {R : Type*} [CommRing R] (a b c y₁ y₂ z₁ z₂ : R) :
    (a - b) * (z₁ * ((y₁ - b) * (y₁ - c)) + z₂ * ((y₂ - b) * (y₂ - c))) *
      (z₁ * ((y₁ - a) * (y₁ - c)) + z₂ * ((y₂ - a) * (y₂ - c))) +
    (b - c) * (z₁ * ((y₁ - a) * (y₁ - c)) + z₂ * ((y₂ - a) * (y₂ - c))) *
      (z₁ * ((y₁ - a) * (y₁ - b)) + z₂ * ((y₂ - a) * (y₂ - b))) +
    (c - a) * (z₁ * ((y₁ - a) * (y₁ - b)) + z₂ * ((y₂ - a) * (y₂ - b))) *
      (z₁ * ((y₁ - b) * (y₁ - c)) + z₂ * ((y₂ - b) * (y₂ - c))) =
    z₁ * z₂ * vandermondeDelta a b c * (y₁ - y₂) ^ 2 := by
  unfold vandermondeDelta
  ring

/-- The Vandermonde-scaled two-sum separator `f_{2,2}` on `n ≥ 6` variables:
`Δ(α₀,α₃,α₁) Δ(α₂,α₄,α₅) h₁(0,1,2) h₁(3,4,5) - Δ(α₀,α₁,α₂) Δ(α₃,α₄,α₅) h₁(0,3,1) h₁(2,4,5)`. -/
@[expose] noncomputable def twoSumSeparator {R : Type*} [CommRing R] {n : ℕ} (hn : 6 ≤ n)
    (α : Fin n → R) : MvPolynomial (Fin n) R :=
  C (vandermondeDelta (α ⟨0, by omega⟩) (α ⟨3, by omega⟩) (α ⟨1, by omega⟩) *
     vandermondeDelta (α ⟨2, by omega⟩) (α ⟨4, by omega⟩) (α ⟨5, by omega⟩)) *
    cauchyLoewnerH1 (α ⟨0, by omega⟩) (α ⟨1, by omega⟩) (α ⟨2, by omega⟩)
      ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ *
    cauchyLoewnerH1 (α ⟨3, by omega⟩) (α ⟨4, by omega⟩) (α ⟨5, by omega⟩)
      ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨5, by omega⟩ -
  C (vandermondeDelta (α ⟨0, by omega⟩) (α ⟨1, by omega⟩) (α ⟨2, by omega⟩) *
     vandermondeDelta (α ⟨3, by omega⟩) (α ⟨4, by omega⟩) (α ⟨5, by omega⟩)) *
    cauchyLoewnerH1 (α ⟨0, by omega⟩) (α ⟨3, by omega⟩) (α ⟨1, by omega⟩)
      ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨1, by omega⟩ *
    cauchyLoewnerH1 (α ⟨2, by omega⟩) (α ⟨4, by omega⟩) (α ⟨5, by omega⟩)
      ⟨2, by omega⟩ ⟨4, by omega⟩ ⟨5, by omega⟩

/-- `twoSumSeparator hn α` is nonzero over any integral domain whenever `α` is injective. -/
theorem twoSumSeparator_ne_zero {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (hn : 6 ≤ n)
    {α : Fin n → R} (hα : Function.Injective α) : twoSumSeparator hn α ≠ 0 := by
  intro h
  let pt : Fin n → R := fun r => if r.val = 0 ∨ r.val = 1 ∨ r.val = 3 ∨ r.val = 4 then 1 else 0
  have hev := congrArg (MvPolynomial.eval pt) h
  simp only [twoSumSeparator, cauchyLoewnerH1, map_sub, map_add, map_mul, map_zero, eval_C, eval_X,
    pt, true_or, or_true, show ¬(2 = 0 ∨ 2 = 1 ∨ 2 = 3 ∨ 2 = 4) by decide,
    show ¬(5 = 0 ∨ 5 = 1 ∨ 5 = 3 ∨ 5 = 4) by decide,
    ↓reduceIte, mul_one, mul_zero, add_zero, sub_zero] at hev
  have hd : ∀ (a b : Fin n), a.val ≠ b.val → α a ≠ α b :=
    fun a b hab he => hab (congrArg Fin.val (hα he))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (vandermondeDelta_ne_zero (hd ⟨0, by omega⟩ ⟨3, by omega⟩ (by dsimp; omega))
      (hd ⟨3, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega))
      (hd ⟨1, by omega⟩ ⟨0, by omega⟩ (by dsimp; omega)))
    (vandermondeDelta_ne_zero (hd ⟨2, by omega⟩ ⟨4, by omega⟩ (by dsimp; omega))
      (hd ⟨4, by omega⟩ ⟨5, by omega⟩ (by dsimp; omega))
      (hd ⟨5, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega))))
    (sub_ne_zero.mpr (hd ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega))))
    (sub_ne_zero.mpr (hd ⟨3, by omega⟩ ⟨4, by omega⟩ (by dsimp; omega))) hev

private noncomputable def h1ProdROABP {F : Type*} [Field F] {n : ℕ}
    (π : Equiv.Perm (Fin n)) (s a₁ b₁ c₁ a₂ b₂ c₂ : F) : UnknownOrderROABP F n 1 2 where
  order := π
  leftVec := ![s, 0]
  rightVec := ![1, 0]
  layer t := if h3 : t.val < 3 then h1TripleLayer a₁ b₁ c₁ ⟨t.val, h3⟩
    else if h6 : t.val < 6 then h1TripleLayer a₂ b₂ c₂ ⟨t.val - 3, by omega⟩
    else 1
  layer_natDegree_le t i j := by
    split_ifs with h3 h6
    · exact h1TripleLayer_natDegree_le a₁ b₁ c₁ ⟨t.val, h3⟩ i j
    · exact h1TripleLayer_natDegree_le a₂ b₂ c₂ ⟨t.val - 3, by omega⟩ i j
    · simp only [Matrix.one_apply]
      split_ifs <;> simp

private theorem h1ProdROABP_evalPoly {F : Type*} [Field F] {n : ℕ} (hn : 6 ≤ n)
    (π : Equiv.Perm (Fin n)) (s a₁ b₁ c₁ a₂ b₂ c₂ : F) :
    (h1ProdROABP π s a₁ b₁ c₁ a₂ b₂ c₂).evalPoly =
      C s * cauchyLoewnerH1 a₁ b₁ c₁ (π ⟨0, by omega⟩) (π ⟨1, by omega⟩) (π ⟨2, by omega⟩) *
        cauchyLoewnerH1 a₂ b₂ c₂ (π ⟨3, by omega⟩) (π ⟨4, by omega⟩) (π ⟨5, by omega⟩) := by
  let P := h1ProdROABP π s a₁ b₁ c₁ a₂ b₂ c₂
  have htail : P.intervalProd 6 n = 1 := intervalProd_one_tail P hn le_rfl fun t ht _ => by
    simp [P, h1ProdROABP, show ¬ t.val < 3 by omega, show ¬ t.val < 6 by omega]
  have h06 : P.intervalProd 0 n = (P.intervalProd 0 1 * P.intervalProd 1 2 * P.intervalProd 2 3) *
      (P.intervalProd 3 4 * P.intervalProd 4 5 * P.intervalProd 5 6) := by
    rw [← P.intervalProd_mul (b := 6) (Nat.zero_le _) hn, htail, Matrix.mul_one,
      ← P.intervalProd_mul (b := 3) (Nat.zero_le _) (by decide : 3 ≤ 6),
      ← P.intervalProd_mul (b := 2) (Nat.zero_le _) (by decide : 2 ≤ 3),
      ← P.intervalProd_mul (b := 1) (Nat.zero_le _) (by decide : 1 ≤ 2),
      ← P.intervalProd_mul (b := 5) (by decide : 3 ≤ 5) (by decide : 5 ≤ 6),
      ← P.intervalProd_mul (b := 4) (by decide : 3 ≤ 4) (by decide : 4 ≤ 5)]
  rw [UnknownOrderROABP.evalPoly, h06,
    P.intervalProd_singleton ⟨0, by omega⟩, P.intervalProd_singleton ⟨1, by omega⟩,
    P.intervalProd_singleton ⟨2, by omega⟩, P.intervalProd_singleton ⟨3, by omega⟩,
    P.intervalProd_singleton ⟨4, by omega⟩, P.intervalProd_singleton ⟨5, by omega⟩]
  simp [P, h1ProdROABP, Fin.sum_univ_two, Matrix.mul_apply, Matrix.map, h1TripleLayer,
    cauchyLoewnerH1]
  ring

/-- `twoSumSeparator hn α` is a sum of two distinct-order multilinear width-2 ROABPs. -/
theorem twoSumSeparator_isSumDistinctOrderROABP_w2 {F : Type*} [Field F] {n : ℕ} (hn : 6 ≤ n)
    (α : Fin n → F) :
    ∃ P₁ P₂ : UnknownOrderROABP F n 1 2,
      P₁.order ≠ P₂.order ∧ twoSumSeparator hn α = P₁.evalPoly + P₂.evalPoly := by
  let f : Fin 6 → Fin n := fun k => ⟨k.val, by omega⟩
  have hf : ∀ a b : Fin 6, a ≠ b → f a ≠ f b := fun a b h =>
    Fin.ne_of_val_ne (fun hv => h (Fin.ext hv))
  let π₂ : Equiv.Perm (Fin n) := (Equiv.swap (f 2) (f 3)).trans (Equiv.swap (f 1) (f 3))
  have hπ0 : π₂ (f 0) = f 0 := by
    simp [π₂, Equiv.swap_apply_of_ne_of_ne, hf 0 2 (by decide), hf 0 3 (by decide),
      hf 0 1 (by decide)]
  have hπ1 : π₂ (f 1) = f 3 := by
    simp [π₂, Equiv.swap_apply_of_ne_of_ne, hf 1 2 (by decide), hf 1 3 (by decide)]
  have hπ2 : π₂ (f 2) = f 1 := by simp [π₂]
  have hπ3 : π₂ (f 3) = f 2 := by
    simp [π₂, Equiv.swap_apply_of_ne_of_ne, hf 2 1 (by decide), hf 2 3 (by decide)]
  have hπ4 : π₂ (f 4) = f 4 := by
    simp [π₂, Equiv.swap_apply_of_ne_of_ne, hf 4 2 (by decide), hf 4 3 (by decide),
      hf 4 1 (by decide)]
  have hπ5 : π₂ (f 5) = f 5 := by
    simp [π₂, Equiv.swap_apply_of_ne_of_ne, hf 5 2 (by decide), hf 5 3 (by decide),
      hf 5 1 (by decide)]
  refine ⟨h1ProdROABP (Equiv.refl _) (vandermondeDelta (α (f 0)) (α (f 3)) (α (f 1)) *
       vandermondeDelta (α (f 2)) (α (f 4)) (α (f 5)))
      (α (f 0)) (α (f 1)) (α (f 2)) (α (f 3)) (α (f 4)) (α (f 5)), h1ProdROABP π₂
      (-(vandermondeDelta (α (f 0)) (α (f 1)) (α (f 2)) *
         vandermondeDelta (α (f 3)) (α (f 4)) (α (f 5))))
      (α (f 0)) (α (f 3)) (α (f 1)) (α (f 2)) (α (f 4)) (α (f 5)), ?_, ?_⟩
  · intro h
    have := congrArg (fun e : Equiv.Perm (Fin n) => (e (f 1)).val) h
    rw [show (h1ProdROABP (Equiv.refl _) _ _ _ _ _ _ _).order = Equiv.refl _ from rfl,
      show (h1ProdROABP π₂ _ _ _ _ _ _ _).order = π₂ from rfl, Equiv.refl_apply, hπ1] at this
    dsimp only [f] at this
    omega
  · simp only [h1ProdROABP_evalPoly hn, Equiv.refl_apply, map_neg, twoSumSeparator]
    rw [show (⟨0, by omega⟩ : Fin n) = f 0 from rfl, show (⟨1, by omega⟩ : Fin n) = f 1 from rfl,
      show (⟨2, by omega⟩ : Fin n) = f 2 from rfl, show (⟨3, by omega⟩ : Fin n) = f 3 from rfl,
      show (⟨4, by omega⟩ : Fin n) = f 4 from rfl, show (⟨5, by omega⟩ : Fin n) = f 5 from rfl,
      hπ0, hπ1, hπ2, hπ3, hπ4, hπ5]
    ring

/-- `twoSumSeparator hn α` belongs to `IsSumUnknownOrderROABP 2 1 2`. -/
theorem twoSumSeparator_isSumROABP_w2 {F : Type*} [Field F] {n : ℕ} (hn : 6 ≤ n) (α : Fin n → F) :
    IsSumUnknownOrderROABP 2 1 2 (twoSumSeparator hn α) := by
  obtain ⟨P₁, P₂, _, heq⟩ := twoSumSeparator_isSumDistinctOrderROABP_w2 hn α
  exact ⟨![P₁, P₂], by rw [Fin.sum_univ_two]; exact heq⟩

private theorem prod_outside_pair_eq {R : Type*} [CommRing R] {n : ℕ} (g : Fin n → R)
    (i₁ j₁ k₁ i₂ j₂ k₂ : Fin n)
    (hpart : ∀ r : Fin n, (r ≠ i₁ ∧ r ≠ j₁ ∧ r ≠ k₁) ↔ (r = i₂ ∨ r = j₂ ∨ r = k₂ ∨ 6 ≤ r.val))
    (hpart2 : ∀ r : Fin n, (r ≠ i₂ ∧ r ≠ j₂ ∧ r ≠ k₂) ↔ (r = i₁ ∨ r = j₁ ∨ r = k₁ ∨ 6 ≤ r.val))
    (h6 : ∀ r : Fin n, r.val < 6 ↔ r = i₁ ∨ r = j₁ ∨ r = k₁ ∨ r = i₂ ∨ r = j₂ ∨ r = k₂)
    (hdisj : ∀ r : Fin n, ¬((r = i₁ ∨ r = j₁ ∨ r = k₁) ∧ (r = i₂ ∨ r = j₂ ∨ r = k₂))) :
    (∏ r ∈ Finset.univ.filter (fun r => r ≠ i₁ ∧ r ≠ j₁ ∧ r ≠ k₁), g r) *
    (∏ r ∈ Finset.univ.filter (fun r => r ≠ i₂ ∧ r ≠ j₂ ∧ r ≠ k₂), g r) =
    (∏ r ∈ Finset.univ.filter (fun r : Fin n => r.val < 6), g r) *
    (∏ r ∈ Finset.univ.filter (fun r : Fin n => 6 ≤ r.val), g r) ^ 2 := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter fun r => r = i₁ ∨ r = j₁ ∨ r = k₁
  let B : Finset (Fin n) := Finset.univ.filter fun r => r = i₂ ∨ r = j₂ ∨ r = k₂
  let C6 : Finset (Fin n) := Finset.univ.filter fun r => 6 ≤ r.val
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun r h1 h2 =>
    hdisj r ⟨(Finset.mem_filter.mp h1).right, (Finset.mem_filter.mp h2).right⟩
  have hAC : Disjoint A C6 := Finset.disjoint_left.mpr fun r h1 h2 => by
    have hr := (Finset.mem_filter.mp h1).right
    have hlt : r.val < 6 := (h6 r).mpr (by tauto)
    have hge := (Finset.mem_filter.mp h2).right
    omega
  have hBC : Disjoint B C6 := Finset.disjoint_left.mpr fun r h1 h2 => by
    have hr := (Finset.mem_filter.mp h1).right
    have hlt : r.val < 6 := (h6 r).mpr (by tauto)
    have hge := (Finset.mem_filter.mp h2).right
    omega
  have h1 : Finset.univ.filter (fun r => r ≠ i₁ ∧ r ≠ j₁ ∧ r ≠ k₁) = B ∪ C6 := by
    ext r
    simp [B, C6, hpart r, or_assoc]
  have h2 : Finset.univ.filter (fun r => r ≠ i₂ ∧ r ≠ j₂ ∧ r ≠ k₂) = A ∪ C6 := by
    ext r
    simp [A, C6, hpart2 r, or_assoc]
  have h3 : Finset.univ.filter (fun r : Fin n => r.val < 6) = A ∪ B := by
    ext r
    simp [A, B, h6 r, or_assoc]
  rw [h1, h2, h3, Finset.prod_union hBC, Finset.prod_union hAC, Finset.prod_union hAB]
  ring

/-- `twoSumSeparator hn α` vanishes identically on `svGen α 2` over **every** commutative ring
`R`. -/
theorem twoSumSeparator_vanishes_svGen_two {R : Type*} [CommRing R] {n : ℕ} (hn : 6 ≤ n)
    (α : Fin n → R) :
    MvPolynomial.aeval (svGen α 2) (twoSumSeparator hn α) = 0 := by
  let y₁ : MvPolynomial (Fin 2 ⊕ Fin 2) R := X (Sum.inl 0)
  let y₂ : MvPolynomial (Fin 2 ⊕ Fin 2) R := X (Sum.inl 1)
  let z₁ : MvPolynomial (Fin 2 ⊕ Fin 2) R := X (Sum.inr 0)
  let z₂ : MvPolynomial (Fin 2 ⊕ Fin 2) R := X (Sum.inr 1)
  have htriple : ∀ (i j k : Fin n), i ≠ j → i ≠ k → j ≠ k →
      MvPolynomial.aeval (svGen α 2) (cauchyLoewnerH1 (α i) (α j) (α k) i j k) = z₁ * z₂ *
        (∏ r ∈ Finset.univ.filter (fun r => r ≠ i ∧ r ≠ j ∧ r ≠ k), (y₁ - C (α r))) *
        (∏ r ∈ Finset.univ.filter (fun r => r ≠ i ∧ r ≠ j ∧ r ≠ k), (y₂ - C (α r))) *
        C (vandermondeDelta (α i) (α j) (α k)) * (y₁ - y₂) ^ 2 := by
    intro i j k hij hik hjk
    obtain ⟨hi1, hj1, hk1⟩ := aeval_lagrangeBasis_triple α hij hik hjk y₁
    obtain ⟨hi2, hj2, hk2⟩ := aeval_lagrangeBasis_triple α hij hik hjk y₂
    set Q₁ := ∏ r ∈ Finset.univ.filter (fun r => r ≠ i ∧ r ≠ j ∧ r ≠ k), (y₁ - C (α r))
    set Q₂ := ∏ r ∈ Finset.univ.filter (fun r => r ≠ i ∧ r ≠ j ∧ r ≠ k), (y₂ - C (α r))
    have hL := lagrange_h1_sv2_identity (C (α i)) (C (α j)) (C (α k)) y₁ y₂ (z₁ * Q₁) (z₂ * Q₂)
    simp only [cauchyLoewnerH1, map_add, map_mul, map_sub, aeval_C, aeval_X, svGen,
      Fin.sum_univ_two, algebraMap_eq] at hi1 hj1 hk1 hi2 hj2 hk2 ⊢
    rw [hi1, hj1, hk1, hi2, hj2, hk2,
      show (C (vandermondeDelta (α i) (α j) (α k)) : MvPolynomial (Fin 2 ⊕ Fin 2) R) =
        vandermondeDelta (C (α i)) (C (α j)) (C (α k)) by simp [vandermondeDelta]]
    linear_combination hL
  let Q (i j k : Fin n) (y : MvPolynomial (Fin 2 ⊕ Fin 2) R) :=
    ∏ r ∈ Finset.univ.filter (fun r => r ≠ i ∧ r ≠ j ∧ r ≠ k), (y - C (α r))
  let f : Fin 6 → Fin n := fun k => ⟨k.val, by omega⟩
  have hne : ∀ a b : Fin 6, a ≠ b → f a ≠ f b := fun a b h =>
    Fin.ne_of_val_ne (fun hv => h (Fin.ext hv))
  have hpair : ∀ (a₁ b₁ c₁ a₂ b₂ c₂ : Fin 6),
      (∀ r : Fin 6, r = a₁ ∨ r = b₁ ∨ r = c₁ ∨ r = a₂ ∨ r = b₂ ∨ r = c₂) →
      (∀ r : Fin 6, ¬((r = a₁ ∨ r = b₁ ∨ r = c₁) ∧ (r = a₂ ∨ r = b₂ ∨ r = c₂))) →
      ∀ y, Q (f a₁) (f b₁) (f c₁) y * Q (f a₂) (f b₂) (f c₂) y =
        (∏ r ∈ Finset.univ.filter (fun r : Fin n => r.val < 6), (y - C (α r))) *
        (∏ r ∈ Finset.univ.filter (fun r : Fin n => 6 ≤ r.val), (y - C (α r))) ^ 2 := by
    intro a₁ b₁ c₁ a₂ b₂ c₂ hcov hdisj y
    refine prod_outside_pair_eq (fun r => y - C (α r)) (f a₁) (f b₁) (f c₁) (f a₂) (f b₂) (f c₂)
      (fun r => ?_) (fun r => ?_) (fun r => ?_) (fun r => ?_)
    all_goals
      by_cases hlt : r.val < 6
      · have h6r := hcov ⟨r.val, hlt⟩
        have hdis := hdisj ⟨r.val, hlt⟩
        simp only [f, Fin.ext_iff, ne_eq] at h6r hdis ⊢
        omega
      · simp only [f, Fin.ext_iff, ne_eq]
        omega
  have hQeq : ∀ y, Q (f 0) (f 1) (f 2) y * Q (f 3) (f 4) (f 5) y =
      Q (f 0) (f 3) (f 1) y * Q (f 2) (f 4) (f 5) y := fun y =>
    (hpair 0 1 2 3 4 5 (by decide) (by decide) y).trans
      (hpair 0 3 1 2 4 5 (by decide) (by decide) y).symm
  simp only [twoSumSeparator, map_sub, map_mul, aeval_C, algebraMap_eq]
  have ht1 := htriple (f 0) (f 1) (f 2) (hne 0 1 (by decide)) (hne 0 2 (by decide))
    (hne 1 2 (by decide))
  have ht2 := htriple (f 3) (f 4) (f 5) (hne 3 4 (by decide)) (hne 3 5 (by decide))
    (hne 4 5 (by decide))
  have ht3 := htriple (f 0) (f 3) (f 1) (hne 0 3 (by decide)) (hne 0 1 (by decide))
    (hne 3 1 (by decide))
  have ht4 := htriple (f 2) (f 4) (f 5) (hne 2 4 (by decide)) (hne 2 5 (by decide))
    (hne 4 5 (by decide))
  simp only [f, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).val = 3 from rfl,
    show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl] at ht1 ht2 ht3 ht4
  rw [ht1, ht2, ht3, ht4]
  have hq1 := hQeq y₁
  have hq2 := hQeq y₂
  simp only [Q, f, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).val = 3 from rfl,
    show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl] at hq1 hq2
  set d1 := C (vandermondeDelta (α ⟨0, by omega⟩) (α ⟨3, by omega⟩) (α ⟨1, by omega⟩)) *
    C (vandermondeDelta (α ⟨2, by omega⟩) (α ⟨4, by omega⟩) (α ⟨5, by omega⟩)) *
    C (vandermondeDelta (α ⟨0, by omega⟩) (α ⟨1, by omega⟩) (α ⟨2, by omega⟩)) *
    C (vandermondeDelta (α ⟨3, by omega⟩) (α ⟨4, by omega⟩) (α ⟨5, by omega⟩)) *
    z₁ ^ 2 * z₂ ^ 2 * (y₁ - y₂) ^ 4
  linear_combination d1 * congrArg₂ (· * ·) hq1 hq2

/-- Evaluating `cauchyLoewnerH1` on a shifted Lagrange specialization `{u, v, w}` yields a nonzero
univariate polynomial whenever `α` is injective. -/
private theorem aeval_cauchyLoewnerH1_shifted_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} {α : Fin n → R} (hα : Function.Injective α) (φ : Fin n → R[X])
    {u v w : Fin n} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hφ : ∀ r : Fin n, r ∈ ({u, v, w} : Finset (Fin n)) →
      φ r = Polynomial.C ((lagrangeBasis α r).eval (α u)) + lagrangeBasis α r) :
    MvPolynomial.aeval φ (cauchyLoewnerH1 (α u) (α v) (α w) u v w) ≠ 0 := by
  obtain ⟨hu1, hv1, hw1⟩ := aeval_lagrangeBasis_triple α huv huw hvw (Polynomial.C (α u))
  obtain ⟨hu2, hv2, hw2⟩ := aeval_lagrangeBasis_triple α huv huw hvw (Polynomial.X : R[X])
  simp only [Polynomial.aeval_X_left_apply, Polynomial.algebraMap_eq] at hu1 hv1 hw1 hu2 hv2 hw2
  set Q1 := ∏ r ∈ Finset.univ.filter (fun r => r ≠ u ∧ r ≠ v ∧ r ≠ w),
    (Polynomial.C (α u) - Polynomial.C (α r))
  set Q2 := ∏ r ∈ Finset.univ.filter (fun r => r ≠ u ∧ r ≠ v ∧ r ≠ w),
    (Polynomial.X - Polynomial.C (α r))
  have hL := lagrange_h1_sv2_identity (Polynomial.C (α u)) (Polynomial.C (α v))
    (Polynomial.C (α w)) (Polynomial.C (α u)) Polynomial.X Q1 Q2
  have heq : MvPolynomial.aeval φ (cauchyLoewnerH1 (α u) (α v) (α w) u v w) =
      Q1 * Q2 * Polynomial.C (vandermondeDelta (α u) (α v) (α w)) *
        (Polynomial.C (α u) - Polynomial.X) ^ 2 := by
    simp only [cauchyLoewnerH1, map_add, map_mul, map_sub, aeval_C, aeval_X,
      Polynomial.algebraMap_eq, hφ u (by simp), hφ v (by simp), hφ w (by simp),
      ← aeval_C_eq_C_eval]
    rw [hu1, hv1, hw1, hu2, hv2, hw2]
    rw [show Polynomial.C (vandermondeDelta (α u) (α v) (α w)) =
      vandermondeDelta (Polynomial.C (α u)) (Polynomial.C (α v)) (Polynomial.C (α w)) by
        simp [vandermondeDelta]]
    linear_combination hL
  rw [heq]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
  · exact Finset.prod_ne_zero_iff.mpr fun r hr => by
      rw [← map_sub, ne_eq, Polynomial.C_eq_zero]
      exact sub_ne_zero.mpr fun h => (Finset.mem_filter.mp hr).right.left.symm (hα h)
  · exact Finset.prod_ne_zero_iff.mpr fun r _ => Polynomial.X_sub_C_ne_zero (α r)
  · rw [ne_eq, Polynomial.C_eq_zero]
    exact vandermondeDelta_ne_zero (fun h => huv (hα h)) (fun h => hvw (hα h))
      (fun h => huw.symm (hα h))
  · exact pow_ne_zero 2 fun h => Polynomial.X_sub_C_ne_zero (α u) (by linear_combination -h)

/-- `twoSumSeparator hn α` is hit by the `3`-spike generator `svGen α 3` over any integral domain
whenever `α` is injective. -/
theorem twoSumSeparator_hit_svGen_three {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (hn : 6 ≤ n)
    {α : Fin n → R} (hα : Function.Injective α) :
    MvPolynomial.aeval (svGen α 3) (twoSumSeparator hn α) ≠ 0 := by
  let f : Fin 6 → Fin n := fun k => ⟨k.val, by omega⟩
  have hf : ∀ a b : Fin 6, a ≠ b → f a ≠ f b := fun a b h =>
    Fin.ne_of_val_ne (fun hv => h (Fin.ext hv))
  let ψ : MvPolynomial (Fin 3 ⊕ Fin 3) R →ₐ[R] R[X] := MvPolynomial.aeval fun v =>
    match v with
    | Sum.inl 0 => Polynomial.C (α (f 0))
    | Sum.inl 1 => Polynomial.C (α (f 3))
    | Sum.inl 2 => Polynomial.X
    | Sum.inr _ => 1
  have hψ_sv : ∀ r : Fin n, ψ (svGen α 3 r) = Polynomial.C ((lagrangeBasis α r).eval (α (f 0))) +
      Polynomial.C ((lagrangeBasis α r).eval (α (f 3))) + lagrangeBasis α r := fun r => by
    rw [svGen, map_sum, Fin.sum_univ_three]
    have hterm : ∀ (j : Fin 3) (t : R[X]), ψ (X (Sum.inl j)) = t →
        ψ (X (Sum.inr j) * Polynomial.aeval (X (Sum.inl j)) (lagrangeBasis α r)) =
          Polynomial.aeval t (lagrangeBasis α r) := fun j t ht => by
      rw [map_mul, show ψ (X (Sum.inr j)) = 1 by simp [ψ], one_mul,
        Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
        Polynomial.eval₂_eq_sum_range, map_sum]
      exact Finset.sum_congr rfl fun k _ => by simp [ht, algebraMap_eq]
    rw [hterm 0 (Polynomial.C (α (f 0))) (by simp [ψ]),
      hterm 1 (Polynomial.C (α (f 3))) (by simp [ψ]), hterm 2 Polynomial.X (by simp [ψ]),
      Polynomial.aeval_X_left_apply, aeval_C_eq_C_eval, aeval_C_eq_C_eval]
  intro hzero
  have h0 := congrArg ψ hzero
  rw [map_zero, ← AlgHom.comp_apply] at h0
  let φ : Fin n → R[X] := fun r => ψ (svGen α 3 r)
  have hcomp : ψ.comp (MvPolynomial.aeval (svGen α 3)) = MvPolynomial.aeval φ :=
    MvPolynomial.algHom_ext fun _ => by simp [φ]
  rw [hcomp] at h0
  have hφ_single : ∀ r : Fin n, r ≠ f 0 → r ≠ f 3 → φ r = lagrangeBasis α r := fun r h0r h3r => by
    simp [φ, hψ_sv, lagrangeBasis_eval_ne α h0r.symm, lagrangeBasis_eval_ne α h3r.symm]
  have hterm2 : MvPolynomial.aeval φ (cauchyLoewnerH1 (α (f 2)) (α (f 4))
      (α (f 5)) (f 2) (f 4) (f 5)) = 0 := by
    obtain ⟨h2, h4, h5⟩ := aeval_lagrangeBasis_triple α (hf 2 4 (by decide))
      (hf 2 5 (by decide)) (hf 4 5 (by decide)) (Polynomial.X : R[X])
    simp only [Polynomial.aeval_X_left_apply, Polynomial.algebraMap_eq] at h2 h4 h5
    simp only [cauchyLoewnerH1, map_add, map_mul, map_sub, aeval_C, aeval_X,
      Polynomial.algebraMap_eq, hφ_single (f 2) (hf 2 0 (by decide)) (hf 2 3 (by decide)),
      hφ_single (f 4) (hf 4 0 (by decide)) (hf 4 3 (by decide)),
      hφ_single (f 5) (hf 5 0 (by decide)) (hf 5 3 (by decide)), h2, h4, h5]
    simpa only [one_mul] using cauchyLoewnerH1_eval_factor (Polynomial.C (α (f 2)))
      (Polynomial.C (α (f 4))) (Polynomial.C (α (f 5))) Polynomial.X 1 _
  have hmem_ne : ∀ (a b c w : Fin 6), a ≠ w → b ≠ w → c ≠ w →
      ∀ r ∈ ({f a, f b, f c} : Finset (Fin n)), r ≠ f w := by
    intro a b c w haw hbw hcw r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact hf a w haw
    · exact hf b w hbw
    · exact hf c w hcw
  have hf1 : MvPolynomial.aeval φ
      (cauchyLoewnerH1 (α (f 0)) (α (f 1)) (α (f 2)) (f 0) (f 1) (f 2)) ≠ 0 :=
    aeval_cauchyLoewnerH1_shifted_ne_zero hα φ (hf 0 1 (by decide)) (hf 0 2 (by decide))
      (hf 1 2 (by decide)) fun r hr => by
        have h3 := hmem_ne 0 1 2 3 (by decide) (by decide) (by decide) r hr
        simp [φ, hψ_sv, lagrangeBasis_eval_ne α h3.symm]
  have hf2 : MvPolynomial.aeval φ
      (cauchyLoewnerH1 (α (f 3)) (α (f 4)) (α (f 5)) (f 3) (f 4) (f 5)) ≠ 0 :=
    aeval_cauchyLoewnerH1_shifted_ne_zero hα φ (hf 3 4 (by decide)) (hf 3 5 (by decide))
      (hf 4 5 (by decide)) fun r hr => by
        have h0' := hmem_ne 3 4 5 0 (by decide) (by decide) (by decide) r hr
        simp [φ, hψ_sv, lagrangeBasis_eval_ne α h0'.symm]
  simp only [twoSumSeparator, map_sub, map_mul, aeval_C, Polynomial.algebraMap_eq] at h0
  simp only [f, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).val = 3 from rfl,
    show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl] at hterm2 hf1 hf2
  rw [hterm2, mul_zero, sub_zero, ← map_mul] at h0
  have hd : ∀ a b : Fin 6, a ≠ b → α (f a) ≠ α (f b) := fun a b h he => hf a b h (hα he)
  have hc1 : Polynomial.C (vandermondeDelta (α (f 0)) (α (f 3)) (α (f 1)) *
      vandermondeDelta (α (f 2)) (α (f 4)) (α (f 5))) ≠ 0 := by
    rw [ne_eq, Polynomial.C_eq_zero]
    exact mul_ne_zero
      (vandermondeDelta_ne_zero (hd 0 3 (by decide)) (hd 3 1 (by decide)) (hd 1 0 (by decide)))
      (vandermondeDelta_ne_zero (hd 2 4 (by decide)) (hd 4 5 (by decide)) (hd 5 2 (by decide)))
  simp only [f, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).val = 3 from rfl,
    show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl] at hc1
  exact mul_ne_zero (mul_ne_zero hc1 hf1) hf2 h0

/-- Base-field descent for `twoSumSeparator`: when `α = algebraMap F E ∘ α₀` takes values in `F`
(injectively on `Fin n`), `twoSumSeparator hn α₀ ∈ F[x]` vanishes on `svGen α 2` and is hit by
`svGen α 3`. -/
theorem twoSumSeparator_base_vanishes_svGen_two_and_hit_three {F E : Type*} [Field F] [Field E]
    [Algebra F E] {n : ℕ} (hn : 6 ≤ n) {α₀ : Fin n → F} (hα₀ : Function.Injective α₀) :
    MvPolynomial.aeval (svGen (fun r => algebraMap F E (α₀ r)) 2)
      (MvPolynomial.map (algebraMap F E) (twoSumSeparator hn α₀)) = 0 ∧
    MvPolynomial.aeval (svGen (fun r => algebraMap F E (α₀ r)) 3)
      (MvPolynomial.map (algebraMap F E) (twoSumSeparator hn α₀)) ≠ 0 := by
  have hm : MvPolynomial.map (algebraMap F E) (twoSumSeparator hn α₀) =
      twoSumSeparator hn (fun r => algebraMap F E (α₀ r)) := by
    simp [twoSumSeparator, vandermondeDelta, cauchyLoewnerH1]
  rw [hm]
  exact ⟨twoSumSeparator_vanishes_svGen_two hn _,
    twoSumSeparator_hit_svGen_three hn ((algebraMap F E).injective.comp hα₀)⟩

end Cslib.Circuits.Arithmetic.SumROABPPit
