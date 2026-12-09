/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import CslibFrontier.Foundations.BooleanAnalysis.SubsetZeta
public import CslibFrontier.Foundations.Data.BitString.Affine
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring

/-!
# Canonical `𝔽₂` vectors, affine forms, and multilinear Boolean polynomials

This module provides the shared `𝔽₂ = ZMod 2` linear-algebraic and Boolean-polynomial hub,
reusing Mathlib's `ZMod 2` and `Cslib.BitString` (`bitEquiv`, `parityOn`, `IsAffine`, `monomial`,
`lowDegree`, `subsetZeta`, `subsetMobius`):

1. **`F2Vec n` and `BitString n` bridge:** `F2Vec n = Fin n → ZMod 2` with
   `equivBitString : F2Vec n ≃ BitString n`, the dot-product / parity bridge `bitEquiv_dotProduct`,
   characteristic-2 subset Möbius/zeta involution (`subsetMobius_eq_subsetZeta_of_add_self`,
   `subsetZeta_subsetZeta_of_add_self`), and the cube-sum identity `sum_prod_eq_ite`.
2. **Affine forms `AffineForm V`:** `weights : V → ZMod 2` and `const : ZMod 2` with `eval`,
   `zero`, `one`, `var`, `literal`, `add`, `neg` (Boolean complement `1 + f`), `restrict`,
   `isLinear`, `supportCard`, evaluation extensionality (`eval_eq_eval_iff`), and the exact
   hyperplane zero count `card_zeros_of_ne_zero` (every non-constant affine form on a finite type
   `V` vanishes on exactly `2 ^ (Fintype.card V - 1)` inputs).
3. **Canonical multilinear Boolean polynomials `F2Poly n`:** squarefree polynomials in
   `𝔽₂[x₁, …, xₙ] / (xᵢ² - xᵢ)` represented by their support `coeffs : Finset (Finset (Fin n))`,
   with `eval`, `degree`, `zero`, `one`, `var`, `add`, `mul`, `ofAffineForm`, the Möbius inversion
   equivalence `evalEquiv : F2Poly n ≃ (F2Vec n → ZMod 2)` (`eval_ofFun`, `ofFun_eval`,
   `eval_eq_iff`), the exact degree characterization `degree_le_iff_mem_lowDegree`, and cube-sum
   vanishing `sum_eval_eq_zero_of_degree_lt`.

## Main definitions

* `Cslib.F2Linear.F2Vec`: `Fin n → ZMod 2`.
* `Cslib.F2Linear.equivBitString`: canonical equivalence `F2Vec n ≃ BitString n`.
* `Cslib.F2Linear.AffineForm`: affine form `const + ∑ v, weights v * x v` over `ZMod 2`.
* `Cslib.F2Linear.F2Poly`: canonical squarefree multilinear polynomial over `ZMod 2`.
* `Cslib.F2Linear.F2Poly.evalEquiv`: Möbius inversion equivalence `F2Poly n ≃ (F2Vec n → ZMod 2)`.

## Main results

* `Cslib.F2Linear.bitEquiv_dotProduct`: `dotProduct` over `F2Vec n` agrees with `parityOn` on
  `BitString n`.
* `Cslib.F2Linear.subsetMobius_eq_subsetZeta_of_add_self`,
  `Cslib.F2Linear.subsetZeta_subsetZeta_of_add_self`: subset Möbius/zeta involution in char `2`.
* `Cslib.F2Linear.sum_prod_eq_ite`: cube sum of a squarefree monomial over `F2Vec n`.
* `Cslib.F2Linear.AffineForm.card_zeros_of_ne_zero`: every non-constant affine form vanishes on
  exact half `2 ^ (Fintype.card V - 1)` of `V → ZMod 2`.
* `Cslib.F2Linear.AffineForm.eval_eq_eval_iff`: two affine forms are equal iff their evaluations
  agree.
* `Cslib.F2Linear.F2Poly.eval_ofFun`, `Cslib.F2Linear.F2Poly.ofFun_eval`,
  `Cslib.F2Linear.F2Poly.eval_eq_iff`: unique multilinear representation via Möbius inversion.
* `Cslib.F2Linear.F2Poly.degree_le_iff_mem_lowDegree`: exact agreement between `F2Poly.degree`
  and `Cslib.BitString.lowDegree`.
* `Cslib.F2Linear.F2Poly.sum_eval`, `Cslib.F2Linear.F2Poly.sum_eval_eq_zero_of_degree_lt`:
  cube-sum formula and degree-`< n` sum vanishing over `F2Vec n`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, Chapter 1][ODonnell2014]
* [R. Lidl, H. Niederreiter, *Finite Fields*, Chapter 1][LidlNiederreiter1997]
-/

public section

namespace Cslib.F2Linear

open Finset Cslib.BitString

/-! ### 1. `F2Vec`, `BitString` bridge, and characteristic-2 subset Möbius/zeta -/

/-- `n`-dimensional vector space over `𝔽₂ = ZMod 2`. -/
abbrev F2Vec (n : ℕ) : Type := Fin n → ZMod 2

/-- Canonical coordinatewise equivalence `F2Vec n ≃ BitString n` via `Cslib.BitString.bitEquiv`. -/
@[expose] def equivBitString (n : ℕ) : F2Vec n ≃ BitString n :=
  Equiv.piCongrRight fun _ => bitEquiv.toEquiv

/-- `equivBitString` applies `bitEquiv` coordinatewise. -/
@[simp] theorem equivBitString_apply (n : ℕ) (x : F2Vec n) (i : Fin n) :
    equivBitString n x i = bitEquiv (x i) := rfl

/-- The inverse of `equivBitString` applies `bitEquiv.symm` coordinatewise. -/
@[simp] theorem equivBitString_symm_apply (n : ℕ) (x : BitString n) (i : Fin n) :
    (equivBitString n).symm x i = bitEquiv.symm (x i) := rfl

/-- `equivBitString` preserves coordinatewise addition (`+` in `ZMod 2` vs XOR in `Bool`). -/
theorem equivBitString_add {n : ℕ} (x y : F2Vec n) :
    equivBitString n (x + y) = equivBitString n x + equivBitString n y := by
  funext i
  exact map_add bitEquiv (x i) (y i)

/-- The `𝔽₂` dot product on `F2Vec n` corresponds under `bitEquiv` to `Cslib.parityOn` over the
nonzero support of `a`. -/
theorem bitEquiv_dotProduct {n : ℕ} (a x : F2Vec n) :
    bitEquiv (dotProduct a x) =
      parityOn (univ.filter fun i : Fin n => a i ≠ 0) (equivBitString n x) := by
  have hz2 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  rw [dotProduct, map_sum, parityOn_eq_sum, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul]
  rcases hz2 (a i) with h | h <;> simp [h]

/-- In any additive group where `x + x = 0`, the subset Möbius transform coincides with the
subset zeta transform. -/
theorem subsetMobius_eq_subsetZeta_of_add_self {ι M : Type*} [AddCommGroup M]
    (h2 : ∀ x : M, x + x = 0) (f : Finset ι → M) (S : Finset ι) :
    subsetMobius f S = subsetZeta f S := by
  have hneg (x : M) : -x = x := neg_eq_iff_add_eq_zero.mpr (h2 x)
  have hzsmul (k : ℕ) (x : M) : (-1 : ℤ) ^ k • x = x := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_neg_one, neg_smul, ih, hneg]
  simp only [subsetMobius, subsetZeta]
  exact sum_congr rfl fun T _ => hzsmul (#S - #T) (f T)

/-- In any additive group where `x + x = 0`, the subset zeta transform is an involution. -/
theorem subsetZeta_subsetZeta_of_add_self {ι M : Type*} [AddCommGroup M]
    (h2 : ∀ x : M, x + x = 0) (f : Finset ι → M) :
    subsetZeta (subsetZeta f) = f := by
  have h : subsetZeta f = subsetMobius f :=
    funext fun S => (subsetMobius_eq_subsetZeta_of_add_self h2 f S).symm
  rw [h, subsetZeta_subsetMobius]

/-- Cube sum of a squarefree monomial over `F2Vec n`: `1` iff `S = univ`, `0` otherwise. -/
theorem sum_prod_eq_ite {n : ℕ} (S : Finset (Fin n)) :
    (∑ x : F2Vec n, ∏ i ∈ S, x i) = if S = univ then 1 else 0 := by
  have hrew : (∑ x : F2Vec n, ∏ i ∈ S, x i) =
      ∑ x : Fin n → ZMod 2,
        ∏ i : Fin n, (fun j (b : ZMod 2) => if j ∈ S then b else 1) i (x i) := by
    refine sum_congr rfl fun x _ => ?_
    rw [prod_ite, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter]
  have hps := Fintype.prod_sum (fun (j : Fin n) (b : ZMod 2) => if j ∈ S then b else (1 : ZMod 2))
  rw [hrew, ← hps]
  have hcoord (i : Fin n) :
      (∑ b : ZMod 2, if i ∈ S then b else (1 : ZMod 2)) = if i ∈ S then 1 else 0 := by
    split_ifs <;> decide
  simp_rw [hcoord]
  by_cases hS : S = univ
  · subst hS
    simp
  · rw [ite_eq_right hS]
    have hex : ∃ i : Fin n, i ∉ S := by
      by_contra h
      push Not at h
      exact hS (eq_univ_iff_forall.mpr h)
    obtain ⟨i, hi⟩ := hex
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-! ### 2. Affine forms over `𝔽₂` -/

/-- An affine form `const + ∑ v, weights v * x v` over `ZMod 2`. -/
@[ext]
structure AffineForm (V : Type*) where
  /-- Linear weight vector in `V → ZMod 2`. -/
  weights : V → ZMod 2
  /-- Constant offset in `ZMod 2`. -/
  const : ZMod 2

namespace AffineForm

/-- Evaluate an affine form on `x : V → ZMod 2`. -/
@[expose] def eval {V : Type*} [Fintype V] (f : AffineForm V) (x : V → ZMod 2) : ZMod 2 :=
  f.const + ∑ v : V, f.weights v * x v

/-- Constant-`0` affine form. -/
@[expose] def zero {V : Type*} : AffineForm V := ⟨0, 0⟩

/-- Constant-`1` affine form. -/
@[expose] def one {V : Type*} : AffineForm V := ⟨0, 1⟩

/-- Coordinate projection `x ↦ x v` as an affine form. -/
@[expose] def var {V : Type*} [DecidableEq V] (v : V) : AffineForm V :=
  ⟨fun u => if u = v then 1 else 0, 0⟩

/-- Single-variable literal affine form evaluating to `1` iff `x v = b`. -/
@[expose] def literal {V : Type*} [DecidableEq V] (v : V) (b : Bool) : AffineForm V :=
  ⟨fun u => if u = v then 1 else 0, if b then 0 else 1⟩

/-- Pointwise `𝔽₂` sum of two affine forms. -/
@[expose] def add {V : Type*} (f g : AffineForm V) : AffineForm V :=
  ⟨f.weights + g.weights, f.const + g.const⟩

/-- Boolean negation `1 + f` of an affine form over `ZMod 2`. -/
@[expose] def neg {V : Type*} (f : AffineForm V) : AffineForm V :=
  ⟨f.weights, f.const + 1⟩

/-- Restrict coordinate `v` of `f` to the constant `b : ZMod 2`. -/
@[expose] def restrict {V : Type*} [DecidableEq V] (f : AffineForm V) (v : V) (b : ZMod 2) :
    AffineForm V :=
  ⟨Function.update f.weights v 0, f.const + f.weights v * b⟩

/-- Predicate that an affine form is homogeneous linear (`const = 0`). -/
@[expose] def isLinear {V : Type*} (f : AffineForm V) : Prop :=
  f.const = 0

/-- Variable support cardinality of an affine form. -/
@[expose] def supportCard {V : Type*} [Fintype V] (f : AffineForm V) : ℕ :=
  (univ.filter fun v : V => f.weights v ≠ 0).card

/-- `zero` evaluates to `0`. -/
@[simp] theorem eval_zero {V : Type*} [Fintype V] (x : V → ZMod 2) :
    (zero : AffineForm V).eval x = 0 := by
  simp [eval, zero]

/-- `one` evaluates to `1`. -/
@[simp] theorem eval_one {V : Type*} [Fintype V] (x : V → ZMod 2) :
    (one : AffineForm V).eval x = 1 := by
  simp [eval, one]

/-- `var v` evaluates to `x v`. -/
@[simp] theorem eval_var {V : Type*} [Fintype V] [DecidableEq V] (v : V) (x : V → ZMod 2) :
    (var v).eval x = x v := by
  simp [eval, var, ite_mul]

/-- `literal v b` evaluates to `x v` when `b = true` and `1 + x v` when `b = false`. -/
theorem eval_literal {V : Type*} [Fintype V] [DecidableEq V] (v : V) (b : Bool)
    (x : V → ZMod 2) :
    (literal v b).eval x = if b then x v else 1 + x v := by
  simp only [eval, literal, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  cases b <;> simp

/-- `add` corresponds to pointwise addition. -/
@[simp] theorem eval_add {V : Type*} [Fintype V] (f g : AffineForm V) (x : V → ZMod 2) :
    (f.add g).eval x = f.eval x + g.eval x := by
  simp only [eval, add, Pi.add_apply, add_mul, sum_add_distrib]
  ring

/-- `neg` corresponds to adding `1` in `ZMod 2`. -/
@[simp] theorem eval_neg {V : Type*} [Fintype V] (f : AffineForm V) (x : V → ZMod 2) :
    f.neg.eval x = 1 + f.eval x := by
  simp only [eval, neg]
  ring

/-- Restricting coordinate `v` to `b` evaluates identically to updating the input at `v`. -/
theorem eval_restrict {V : Type*} [Fintype V] [DecidableEq V] (f : AffineForm V) (v : V)
    (b : ZMod 2) (x : V → ZMod 2) :
    (f.restrict v b).eval x = f.eval (Function.update x v b) := by
  simp only [eval, restrict]
  rw [← add_sum_erase univ _ (mem_univ v), ← add_sum_erase univ (fun u => f.weights u * _)
    (mem_univ v)]
  have hsum :
      ∑ u ∈ univ.erase v, Function.update f.weights v 0 u * x u =
        ∑ u ∈ univ.erase v, f.weights u * Function.update x v b u :=
    sum_congr rfl fun u hu => by
      have hne : u ≠ v := (mem_erase.mp hu).1
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
  rw [Function.update_self, Function.update_self, zero_mul, zero_add, hsum]
  ring

/-- A linear affine form vanishes at `0`. -/
theorem eval_zero_of_isLinear {V : Type*} [Fintype V] {f : AffineForm V} (hf : f.isLinear) :
    f.eval 0 = 0 := by
  simp only [isLinear] at hf
  simp [eval, hf]

/-- A linear affine form is additive. -/
theorem eval_add_of_isLinear {V : Type*} [Fintype V] {f : AffineForm V} (hf : f.isLinear)
    (x y : V → ZMod 2) :
    f.eval (x + y) = f.eval x + f.eval y := by
  simp only [isLinear] at hf
  simp only [eval, hf, zero_add, Pi.add_apply, mul_add, sum_add_distrib]

/-- Every `AffineForm` evaluates to an `𝔽₂`-affine function (`Cslib.BitString.IsAffine`). -/
theorem isAffine_eval {V : Type*} [Fintype V] (f : AffineForm V) :
    IsAffine f.eval := by
  intro x y z
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  simp only [eval, Pi.add_apply, mul_add, sum_add_distrib]
  calc f.const + ((∑ v, f.weights v * x v) + (∑ v, f.weights v * y v) + ∑ v, f.weights v * z v)
      = (f.const + f.const) + f.const +
          ((∑ v, f.weights v * x v) + (∑ v, f.weights v * y v) + ∑ v, f.weights v * z v) := by
        rw [h2, zero_add]
    _ = (f.const + ∑ v, f.weights v * x v) + (f.const + ∑ v, f.weights v * y v) +
          (f.const + ∑ v, f.weights v * z v) := by ring

/-- Two affine forms have the same evaluation function if and only if they are equal. -/
theorem eval_eq_eval_iff {V : Type*} [Fintype V] (f g : AffineForm V) :
    f.eval = g.eval ↔ f = g := by
  classical
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have hconst : f.const = g.const := by
    have h0 := congrFun h 0
    simpa [eval] using h0
  apply AffineForm.ext
  · funext v
    have hv := congrFun h (Pi.single v 1)
    simp only [eval, hconst, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
      ↓reduceIte, add_right_inj] at hv
    exact hv
  · exact hconst

/-- Variable support cardinality is at most `Fintype.card V`. -/
theorem supportCard_le_card {V : Type*} [Fintype V] (f : AffineForm V) :
    f.supportCard ≤ Fintype.card V :=
  (card_filter_le _ _).trans (by simp)

/-- Every single-variable literal affine form has variable support at most `1`. -/
theorem supportCard_literal_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (v : V) (b : Bool) : (literal v b).supportCard ≤ 1 := by
  refine (card_le_card (t := ({v} : Finset V)) fun u hu => ?_).trans (by simp)
  have hu2 := (mem_filter.1 hu).2
  rw [mem_singleton]
  by_contra hne
  simp [literal, hne] at hu2

/-- The affine form `f` as the multivariate polynomial
`C f.const + ∑ v, C (f.weights v) * X v` over `ZMod 2`. -/
@[expose] noncomputable def toPoly {V : Type*} [Fintype V] (f : AffineForm V) :
    MvPolynomial V (ZMod 2) :=
  MvPolynomial.C f.const + ∑ v : V, MvPolynomial.C (f.weights v) * MvPolynomial.X v

/-- Evaluating `f.toPoly` at `x` agrees with `f.eval x`. -/
theorem eval_toPoly {V : Type*} [Fintype V] (f : AffineForm V) (x : V → ZMod 2) :
    MvPolynomial.eval x f.toPoly = f.eval x := by
  simp [toPoly, eval]

/-- Every affine form polynomial `f.toPoly` has total degree at most `1`. -/
theorem totalDegree_toPoly_le {V : Type*} [Fintype V] (f : AffineForm V) :
    f.toPoly.totalDegree ≤ 1 := by
  unfold toPoly
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine MvPolynomial.totalDegree_finsetSum_le fun v _ =>
    (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp

/-- **Exact hyperplane zero count:** every non-constant affine form (`f.weights ≠ 0`) on a finite
type `V` vanishes on exactly half (`2 ^ (Fintype.card V - 1)`) of `V → ZMod 2`. -/
theorem card_zeros_of_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {f : AffineForm V} (hf : f.weights ≠ 0) :
    #{x : V → ZMod 2 | f.eval x = 0} = 2 ^ (Fintype.card V - 1) := by
  set S : Finset V := univ.filter fun v : V => f.weights v ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hf
    exact ⟨v, mem_filter.mpr ⟨mem_univ v, hv⟩⟩
  let e : (V → ZMod 2) ≃ (V → Bool) := Equiv.piCongrRight fun _ => bitEquiv.toEquiv
  have heval (x : V → ZMod 2) :
      f.eval x = 0 ↔ parityOn S (e x) = bitEquiv f.const := by
    have hpar : bitEquiv (∑ v : V, f.weights v * x v) = parityOn S (e x) := by
      have hz2 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
      rw [map_sum, parityOn_eq_sum, sum_filter]
      refine sum_congr rfl fun v _ => ?_
      rw [map_mul]
      change bitEquiv (f.weights v) * bitEquiv (x v) = if f.weights v ≠ 0 then bitEquiv (x v) else 0
      rcases hz2 (f.weights v) with h | h <;> simp [h]
    have hiff : f.eval x = 0 ↔ ∑ v : V, f.weights v * x v = f.const := by
      rw [eval]
      have h2 : ∀ a b : ZMod 2, a + b = 0 ↔ b = a := by decide
      exact h2 f.const _
    rw [hiff, ← bitEquiv.injective.eq_iff, hpar]
  have hcard : #{x : V → ZMod 2 | f.eval x = 0} =
      #{y : V → Bool | parityOn S y = bitEquiv f.const} := by
    refine card_bij (fun x _ => e x) (fun x hx => ?_) (fun _ _ _ _ h => e.injective h)
      (fun y hy => ⟨e.symm y, ?_, e.apply_symm_apply y⟩)
    · exact mem_filter.mpr ⟨mem_univ _, (heval x).mp (mem_filter.mp hx).2⟩
    · exact mem_filter.mpr ⟨mem_univ _, (heval _).mpr (by simpa using (mem_filter.mp hy).2)⟩
  rw [hcard, card_filter_parityOn_eq hS]

end AffineForm

/-! ### 3. Canonical squarefree multilinear Boolean polynomials `F2Poly n` -/

/-- Canonical squarefree multilinear polynomial over `𝔽₂ = ZMod 2` in `n` variables, representing
`∑_{S ∈ coeffs} ∏_{i ∈ S} x_i` in `𝔽₂[x₁, …, xₙ] / (xᵢ² - xᵢ)`. -/
@[ext]
structure F2Poly (n : ℕ) where
  /-- Set of squarefree monomials (coordinate subsets) with coefficient `1`. -/
  coeffs : Finset (Finset (Fin n))
  deriving DecidableEq

namespace F2Poly

/-- Evaluate a multilinear polynomial `p` at `x : F2Vec n`. -/
@[expose] def eval {n : ℕ} (p : F2Poly n) (x : F2Vec n) : ZMod 2 :=
  ∑ S ∈ p.coeffs, ∏ i ∈ S, x i

/-- Multilinear degree of `p` (`0` for the zero and constant polynomials). -/
@[expose] def degree {n : ℕ} (p : F2Poly n) : ℕ :=
  p.coeffs.sup Finset.card

/-- Zero polynomial `0`. -/
@[expose] def zero (n : ℕ) : F2Poly n := ⟨∅⟩

/-- Constant polynomial `1` (the empty monomial). -/
@[expose] def one (n : ℕ) : F2Poly n := ⟨{∅}⟩

/-- Single variable `xᵢ`. -/
@[expose] def var {n : ℕ} (i : Fin n) : F2Poly n := ⟨{{i}}⟩

/-- Addition in `𝔽₂[x₁, …, xₙ] / (xᵢ² - xᵢ)` (symmetric difference of monomial supports). -/
@[expose] def add {n : ℕ} (p q : F2Poly n) : F2Poly n :=
  ⟨symmDiff p.coeffs q.coeffs⟩

/-- Multiplication in `𝔽₂[x₁, …, xₙ] / (xᵢ² - xᵢ)` (`xᵢ² = xᵢ` merges monomials by union). -/
@[expose] def mul {n : ℕ} (p q : F2Poly n) : F2Poly n :=
  ⟨univ.filter fun U : Finset (Fin n) =>
    (∑ S ∈ p.coeffs, ∑ T ∈ q.coeffs, if S ∪ T = U then (1 : ZMod 2) else 0) = 1⟩

/-- Embed an affine form on `Fin n` as a degree-`≤ 1` multilinear polynomial. -/
@[expose] def ofAffineForm {n : ℕ} (f : AffineForm (Fin n)) : F2Poly n :=
  ⟨(if f.const = 1 then {∅} else ∅) ∪
    (univ.filter fun i : Fin n => f.weights i = 1).image fun i => {i}⟩

/-- Recover the unique multilinear polynomial of `f : F2Vec n → ZMod 2` via `𝔽₂` Möbius
inversion (subset zeta transform). -/
@[expose] def ofFun {n : ℕ} (f : F2Vec n → ZMod 2) : F2Poly n :=
  ⟨univ.filter fun S : Finset (Fin n) =>
    subsetZeta (fun T => f fun i => if i ∈ T then 1 else 0) S = 1⟩

/-- `0` evaluates to `0`. -/
@[simp] theorem eval_zero {n : ℕ} (x : F2Vec n) : (zero n).eval x = 0 := by
  simp [eval, zero]

/-- `1` evaluates to `1`. -/
@[simp] theorem eval_one {n : ℕ} (x : F2Vec n) : (one n).eval x = 1 := by
  simp [eval, one]

/-- `var i` evaluates to `x i`. -/
@[simp] theorem eval_var {n : ℕ} (i : Fin n) (x : F2Vec n) : (var i).eval x = x i := by
  simp [eval, var]

private theorem zmod2_ite_one_eq_self (a : ZMod 2) : (if a = 1 then (1 : ZMod 2) else 0) = a := by
  revert a
  decide

private theorem prod_union_f2Vec {n : ℕ} (S T : Finset (Fin n)) (x : F2Vec n) :
    (∏ i ∈ S ∪ T, x i) = (∏ i ∈ S, x i) * ∏ i ∈ T, x i := by
  have hidem : ∀ a : ZMod 2, a * a = a := by decide
  have h1 : ∀ U : Finset (Fin n),
      (∏ i ∈ U, x i) * (∏ i ∈ U, x i) = ∏ i ∈ U, x i := fun U => by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => hidem (x i)
  have hmul : (∏ i ∈ S ∪ T, x i) * ∏ i ∈ S ∩ T, x i = (∏ i ∈ S, x i) * ∏ i ∈ T, x i :=
    prod_union_inter (s₁ := S) (s₂ := T) (f := x)
  have hsub : S ∩ T ⊆ S ∪ T := inter_subset_union
  rw [← hmul, ← prod_sdiff hsub]
  calc (∏ i ∈ (S ∪ T) \ (S ∩ T), x i) * ∏ i ∈ S ∩ T, x i
      = (∏ i ∈ (S ∪ T) \ (S ∩ T), x i) * ((∏ i ∈ S ∩ T, x i) * ∏ i ∈ S ∩ T, x i) := by
        rw [h1]
    _ = ((∏ i ∈ (S ∪ T) \ (S ∩ T), x i) * ∏ i ∈ S ∩ T, x i) * ∏ i ∈ S ∩ T, x i := by ring

/-- `add` corresponds to pointwise addition in `ZMod 2`. -/
@[simp] theorem eval_add {n : ℕ} (p q : F2Poly n) (x : F2Vec n) :
    (p.add q).eval x = p.eval x + q.eval x := by
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  simp only [eval, add]
  have hp : (∑ S ∈ p.coeffs \ q.coeffs, ∏ i ∈ S, x i) +
      ∑ S ∈ p.coeffs ∩ q.coeffs, ∏ i ∈ S, x i = ∑ S ∈ p.coeffs, ∏ i ∈ S, x i := by
    rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
  have hq : (∑ S ∈ q.coeffs \ p.coeffs, ∏ i ∈ S, x i) +
      ∑ S ∈ p.coeffs ∩ q.coeffs, ∏ i ∈ S, x i = ∑ S ∈ q.coeffs, ∏ i ∈ S, x i := by
    rw [inter_comm, ← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
  rw [symmDiff_def, sum_union disjoint_sdiff_sdiff]
  calc (∑ S ∈ p.coeffs \ q.coeffs, ∏ i ∈ S, x i) + ∑ S ∈ q.coeffs \ p.coeffs, ∏ i ∈ S, x i
      = (∑ S ∈ p.coeffs \ q.coeffs, ∏ i ∈ S, x i) + ∑ S ∈ q.coeffs \ p.coeffs, ∏ i ∈ S, x i +
          ((∑ S ∈ p.coeffs ∩ q.coeffs, ∏ i ∈ S, x i) +
            ∑ S ∈ p.coeffs ∩ q.coeffs, ∏ i ∈ S, x i) := by
        rw [h2, add_zero]
    _ = ((∑ S ∈ p.coeffs \ q.coeffs, ∏ i ∈ S, x i) + ∑ S ∈ p.coeffs ∩ q.coeffs, ∏ i ∈ S, x i) +
          ((∑ S ∈ q.coeffs \ p.coeffs, ∏ i ∈ S, x i) +
            ∑ S ∈ p.coeffs ∩ q.coeffs, ∏ i ∈ S, x i) := by ring
    _ = (∑ S ∈ p.coeffs, ∏ i ∈ S, x i) + ∑ S ∈ q.coeffs, ∏ i ∈ S, x i := by rw [hp, hq]

/-- `mul` corresponds to pointwise multiplication in `ZMod 2`. -/
@[simp] theorem eval_mul {n : ℕ} (p q : F2Poly n) (x : F2Vec n) :
    (p.mul q).eval x = p.eval x * q.eval x := by
  simp only [eval, mul]
  rw [sum_filter]
  have hterm (U : Finset (Fin n)) :
      (if (∑ S ∈ p.coeffs, ∑ T ∈ q.coeffs, if S ∪ T = U then (1 : ZMod 2) else 0) = 1
        then ∏ i ∈ U, x i else 0) =
      (∑ S ∈ p.coeffs, ∑ T ∈ q.coeffs, if S ∪ T = U then (1 : ZMod 2) else 0) *
        ∏ i ∈ U, x i := by
    have h1 := zmod2_ite_one_eq_self
      (∑ S ∈ p.coeffs, ∑ T ∈ q.coeffs, if S ∪ T = U then (1 : ZMod 2) else 0)
    conv_rhs => rw [← h1]
    rw [ite_mul, one_mul, zero_mul]
  simp_rw [hterm, sum_mul]
  rw [sum_comm]
  simp_rw [sum_comm (s := univ) (t := q.coeffs), mul_sum]
  refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => ?_
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte, prod_union_f2Vec]

/-- `ofAffineForm f` evaluates identically to `f.eval`. -/
theorem eval_ofAffineForm {n : ℕ} (f : AffineForm (Fin n)) (x : F2Vec n) :
    (ofAffineForm f).eval x = f.eval x := by
  have hz2 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  have hdisj : Disjoint (if f.const = 1 then ({∅} : Finset (Finset (Fin n))) else ∅)
      ((univ.filter fun i : Fin n => f.weights i = 1).image fun i => {i}) := by
    rw [disjoint_left]
    intro S hS1 hS2
    obtain ⟨i, _, rfl⟩ := mem_image.mp hS2
    split_ifs at hS1
    · exact (singleton_nonempty i).ne_empty (mem_singleton.mp hS1)
    · exact notMem_empty _ hS1
  simp only [eval, ofAffineForm, AffineForm.eval, sum_union hdisj]
  congr 1
  · rcases hz2 f.const with h | h <;> simp [h]
  · rw [sum_image (fun a _ b _ h => singleton_injective h), sum_filter]
    refine sum_congr rfl fun i _ => ?_
    simp only [prod_singleton]
    rcases hz2 (f.weights i) with h | h <;> simp [h]

/-- `degree (zero n) = 0`. -/
@[simp] theorem degree_zero (n : ℕ) : (zero n).degree = 0 := rfl

/-- `degree (one n) = 0`. -/
@[simp] theorem degree_one (n : ℕ) : (one n).degree = 0 := by
  simp [degree, one]

/-- `degree (var i) = 1`. -/
@[simp] theorem degree_var {n : ℕ} (i : Fin n) : (var i).degree = 1 := by
  simp [degree, var]

/-- Degree of a sum is at most the maximum of the degrees. -/
theorem degree_add_le {n : ℕ} (p q : F2Poly n) :
    (p.add q).degree ≤ max p.degree q.degree := by
  refine Finset.sup_le fun S hS => ?_
  rcases mem_symmDiff.mp hS with ⟨hp, _⟩ | ⟨hq, _⟩
  · exact le_max_of_le_left (le_sup (f := Finset.card) hp)
  · exact le_max_of_le_right (le_sup (f := Finset.card) hq)

/-- Degree of a product is at most the sum of the degrees. -/
theorem degree_mul_le {n : ℕ} (p q : F2Poly n) :
    (p.mul q).degree ≤ p.degree + q.degree := by
  refine Finset.sup_le fun U hU => ?_
  have hne : (∑ S ∈ p.coeffs, ∑ T ∈ q.coeffs, if S ∪ T = U then (1 : ZMod 2) else 0) ≠ 0 := by
    rw [(mem_filter.mp hU).2]
    decide
  obtain ⟨S, hS, hneS⟩ := exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨T, hT, hneT⟩ := exists_ne_zero_of_sum_ne_zero hneS
  have hST : S ∪ T = U := by
    by_contra h
    exact hneT (ite_eq_right h)
  rw [← hST]
  exact (card_union_le S T).trans
    (Nat.add_le_add (le_sup (f := Finset.card) hS) (le_sup (f := Finset.card) hT))

/-- Every affine form has multilinear degree at most `1`. -/
theorem degree_ofAffineForm_le {n : ℕ} (f : AffineForm (Fin n)) :
    (ofAffineForm f).degree ≤ 1 := by
  refine Finset.sup_le fun S hS => ?_
  rcases mem_union.mp hS with h1 | h2
  · split_ifs at h1
    · rw [mem_singleton.mp h1]
      simp
    · exact absurd h1 (notMem_empty _)
  · obtain ⟨i, _, rfl⟩ := mem_image.mp h2
    simp

private theorem eval_indicatorVec_eq_subsetZeta {n : ℕ} (p : F2Poly n) (T : Finset (Fin n)) :
    p.eval (fun i => if i ∈ T then 1 else 0) =
      subsetZeta (fun S => if S ∈ p.coeffs then (1 : ZMod 2) else 0) T := by
  have hprod (S : Finset (Fin n)) :
      (∏ i ∈ S, if i ∈ T then (1 : ZMod 2) else 0) = if S ⊆ T then (1 : ZMod 2) else 0 := by
    rw [prod_boole]
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 fun i hi => h1 i hi).elim
    · exact (h1 fun i hi => h2 hi).elim
    · rfl
  rw [eval, subsetZeta]
  calc ∑ S ∈ p.coeffs, ∏ i ∈ S, (if i ∈ T then (1 : ZMod 2) else 0)
      = ∑ S ∈ p.coeffs, if S ⊆ T then (1 : ZMod 2) else 0 := sum_congr rfl fun S _ => hprod S
    _ = ∑ S : Finset (Fin n), if S ∈ p.coeffs then (if S ⊆ T then (1 : ZMod 2) else 0) else 0 := by
        symm
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    _ = ∑ S : Finset (Fin n), if S ⊆ T then (if S ∈ p.coeffs then (1 : ZMod 2) else 0) else 0 :=
        sum_congr rfl fun S _ => by split_ifs <;> rfl
    _ = ∑ S ∈ T.powerset, if S ∈ p.coeffs then (1 : ZMod 2) else 0 := by
        rw [← sum_filter]
        refine sum_congr (Finset.ext fun S => ?_) fun _ _ => rfl
        simp only [mem_filter, mem_univ, true_and, mem_powerset]

/-- **Möbius inversion (evaluation of `ofFun`):** `(ofFun f).eval x = f x` for every
`f : F2Vec n → ZMod 2` and `x : F2Vec n`. -/
theorem eval_ofFun {n : ℕ} (f : F2Vec n → ZMod 2) (x : F2Vec n) :
    (ofFun f).eval x = f x := by
  set T : Finset (Fin n) := univ.filter fun i => x i = 1
  have hx : x = fun i => if i ∈ T then (1 : ZMod 2) else 0 := by
    funext i
    simp only [T, mem_filter, mem_univ, true_and]
    exact (zmod2_ite_one_eq_self (x i)).symm
  rw [hx, eval_indicatorVec_eq_subsetZeta]
  have hcoeff : (fun S : Finset (Fin n) => if S ∈ (ofFun f).coeffs then (1 : ZMod 2) else 0) =
      subsetZeta (fun U => f fun i => if i ∈ U then 1 else 0) := by
    funext S
    simp only [ofFun, mem_filter, mem_univ, true_and]
    exact zmod2_ite_one_eq_self _
  rw [hcoeff]
  exact congrFun
    (subsetZeta_subsetZeta_of_add_self (by decide) (fun U => f fun i => if i ∈ U then 1 else 0)) T

/-- **Möbius inversion (recovery of coefficients):** `ofFun p.eval = p` for every `p : F2Poly n`. -/
theorem ofFun_eval {n : ℕ} (p : F2Poly n) :
    ofFun p.eval = p := by
  ext S
  simp only [ofFun, mem_filter, mem_univ, true_and]
  have hev : (fun T => p.eval fun i => if i ∈ T then 1 else 0) =
      subsetZeta (fun U => if U ∈ p.coeffs then (1 : ZMod 2) else 0) :=
    funext (eval_indicatorVec_eq_subsetZeta p)
  rw [hev, congrFun (subsetZeta_subsetZeta_of_add_self (by decide)
    (fun U => if U ∈ p.coeffs then (1 : ZMod 2) else 0)) S]
  by_cases hS : S ∈ p.coeffs <;> simp [hS]

/-- **Unique multilinear representation equivalence:** `F2Poly n ≃ (F2Vec n → ZMod 2)`. -/
def evalEquiv (n : ℕ) : F2Poly n ≃ (F2Vec n → ZMod 2) where
  toFun := eval
  invFun := ofFun
  left_inv := ofFun_eval
  right_inv f := funext (eval_ofFun f)

/-- `evalEquiv n` evaluates a polynomial on `F2Vec n`. -/
@[simp] theorem evalEquiv_apply {n : ℕ} (p : F2Poly n) : evalEquiv n p = p.eval := by
  rfl

/-- The inverse of `evalEquiv n` is `ofFun`. -/
@[simp] theorem evalEquiv_symm_apply {n : ℕ} (f : F2Vec n → ZMod 2) :
    (evalEquiv n).symm f = ofFun f := by
  rfl

/-- Two multilinear `𝔽₂` polynomials are equal if and only if they have the same evaluation
function on `F2Vec n`. -/
theorem eval_eq_iff {n : ℕ} {p q : F2Poly n} : p.eval = q.eval ↔ p = q :=
  (evalEquiv n).injective.eq_iff

/-- Exact correspondence between `F2Poly.degree` and `Cslib.BitString.lowDegree`. -/
theorem degree_le_iff_mem_lowDegree {n d : ℕ} (p : F2Poly n) :
    (fun x : BitString n => p.eval ((equivBitString n).symm x)) ∈ lowDegree (ZMod 2) (Fin n) d ↔
      p.degree ≤ d := by
  rw [mem_lowDegree_iff_subsetMobius_eq_zero, degree, Finset.sup_le_iff]
  have hmob (S : Finset (Fin n)) :
      subsetMobius (fun T => p.eval ((equivBitString n).symm fun i => decide (i ∈ T))) S =
        if S ∈ p.coeffs then (1 : ZMod 2) else 0 := by
    rw [subsetMobius_eq_subsetZeta_of_add_self (by decide)]
    have hfun : (fun T => p.eval ((equivBitString n).symm fun i => decide (i ∈ T))) =
        subsetZeta (fun U => if U ∈ p.coeffs then (1 : ZMod 2) else 0) := by
      funext T
      have hvec : ((equivBitString n).symm fun i => decide (i ∈ T)) =
          fun i => if i ∈ T then 1 else 0 := by
        funext i
        by_cases hi : i ∈ T <;> simp [hi]
      rw [hvec, eval_indicatorVec_eq_subsetZeta]
    rw [hfun]
    exact congrFun (subsetZeta_subsetZeta_of_add_self (by decide) _) S
  simp_rw [hmob]
  constructor
  · intro h S hS
    by_contra hgt
    have h1 := h S (Nat.lt_of_not_ge hgt)
    simp [hS] at h1
  · intro h S hS
    have hnot : S ∉ p.coeffs := fun hmem => (Nat.not_le_of_gt hS) (h S hmem)
    simp [hnot]

/-- Cube sum of a multilinear polynomial over `F2Vec n` equals its top-degree coefficient. -/
theorem sum_eval {n : ℕ} (p : F2Poly n) :
    (∑ x : F2Vec n, p.eval x) = if univ ∈ p.coeffs then 1 else 0 := by
  simp only [eval]
  rw [sum_comm]
  simp [sum_prod_eq_ite]

/-- Every multilinear polynomial of degree strictly less than `n` sums to `0` over `F2Vec n`. -/
theorem sum_eval_eq_zero_of_degree_lt {n : ℕ} {p : F2Poly n} (hp : p.degree < n) :
    (∑ x : F2Vec n, p.eval x) = 0 := by
  rw [sum_eval, ite_eq_right]
  intro huniv
  have hle : n ≤ p.degree := by
    simpa [degree] using le_sup (f := Finset.card) huniv
  omega

end F2Poly

end Cslib.F2Linear
