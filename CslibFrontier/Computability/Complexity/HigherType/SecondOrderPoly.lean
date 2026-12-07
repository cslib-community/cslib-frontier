/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Nat.BinarySize
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Oracle Length Functions and Second-Order Polynomials

This module defines the length modulus `Cslib.Complexity.HigherType.oracleLength` of a total
function oracle `f : ℕ → ℕ` and the algebra of second-order (type-2) polynomials
`Cslib.Complexity.HigherType.SecondOrderPoly` in one type-1 function variable `F : ℕ → ℕ` and one
type-0 natural-number variable `n : ℕ`, introduced by Kapron and Cook [KapronCook1996] to bound the
running time of type-2 oracle Turing machines and characterize the Basic Feasible Functionals; see
also Kawamura and Cook [KawamuraCook2012].

## Main definitions

* `Cslib.Complexity.HigherType.oracleLength`: at input length `n`, the maximum output binary length
  `(f x).size` over all `x` with `x.size ≤ n` (equivalently `x < 2 ^ n`).
* `Cslib.Complexity.HigherType.SecondOrderPoly`: syntax of second-order polynomials built from
  natural-number constants, the length variable, addition, multiplication, and type-1 variable
  application.
* `Cslib.Complexity.HigherType.SecondOrderPoly.eval`: evaluation `P(F, n)`.
* `Cslib.Complexity.HigherType.SecondOrderPoly.depth`: oracle-application nesting depth.
* `Cslib.Complexity.HigherType.SecondOrderPoly.fromPoly`,
  `Cslib.Complexity.HigherType.SecondOrderPoly.collapseConst`: embedding of ordinary `Polynomial ℕ`
  at depth `0` and collapse of arbitrary second-order polynomials on pointwise bounded oracles.
* `Cslib.Complexity.HigherType.SecondOrderPoly.substVar`,
  `Cslib.Complexity.HigherType.SecondOrderPoly.substOracle`: type-0 and type-1 substitution.
* `Cslib.Complexity.HigherType.SecondOrderPoly.superExp`: base-2 exponential tower
  `superExp d n = (2 ^ ·)^[d] n`.

## Main results

* `Cslib.Complexity.HigherType.oracleLength_mono`,
  `Cslib.Complexity.HigherType.oracleLength_comp_le`,
  `Cslib.Complexity.HigherType.oracleLength_le_one_of_le_one`: monotonicity, composition bound,
  and collapse to `≤ 1` on `{0, 1}`-valued oracles.
* `Cslib.Complexity.HigherType.SecondOrderPoly.eval_substVar`,
  `Cslib.Complexity.HigherType.SecondOrderPoly.eval_substOracle`,
  `Cslib.Complexity.HigherType.SecondOrderPoly.depth_substVar_le`,
  `Cslib.Complexity.HigherType.SecondOrderPoly.depth_substOracle_le`: evaluation and depth-bound
  laws for type-0 and type-1 substitution.
* `Cslib.Complexity.HigherType.SecondOrderPoly.eval_le_collapseConst`,
  `Cslib.Complexity.HigherType.SecondOrderPoly.exists_poly_bound_const`,
  `Cslib.Complexity.HigherType.SecondOrderPoly.exists_poly_of_depth_zero`: polynomial bounds on
  bounded/constant oracles and exact characterization of depth-`0` second-order polynomials.
* `Cslib.Complexity.HigherType.SecondOrderPoly.eval_two_pow_le_superExp`,
  `Cslib.Complexity.HigherType.SecondOrderPoly.not_dominated_iterApply_of_depth_le`: base-2 tower
  upper bound and strict asymptotic oracle-application depth hierarchy across all depths `d : ℕ`.

## References

* [B. M. Kapron and S. A. Cook, *A New Characterization of Type-2 Feasibility*][KapronCook1996]
* [A. Kawamura and S. A. Cook, *Complexity Theory for Operators in Analysis*][KawamuraCook2012]
-/

public section

namespace Cslib.Complexity.HigherType

/-! ### Oracle length functions -/

/-- The length function `|f|` of an oracle `f : ℕ → ℕ` [KapronCook1996]: at length `n`, the maximum
output binary length `(f x).size` over all inputs `x` with `x.size ≤ n` (equivalently `x < 2 ^ n`).
-/
def oracleLength (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Finset.range (2 ^ n)).sup (fun x => (f x).size)

/-- The oracle length function `oracleLength f` is monotone. -/
theorem oracleLength_mono (f : ℕ → ℕ) : Monotone (oracleLength f) := fun _ _ hmn =>
  Finset.sup_mono (Finset.range_mono (Nat.pow_le_pow_right two_pos hmn))

/-- Every input of binary length at most `n` has oracle output length at most `oracleLength f n`. -/
theorem size_apply_le_oracleLength (f : ℕ → ℕ) {x n : ℕ} (hx : x.size ≤ n) :
    (f x).size ≤ oracleLength f n :=
  Finset.le_sup (f := fun y => (f y).size) (Finset.mem_range.mpr (Nat.size_le.mp hx))

/-- The output length `(f x).size` is bounded by `oracleLength f x.size`. -/
theorem size_apply_le_oracleLength_self (f : ℕ → ℕ) (x : ℕ) :
    (f x).size ≤ oracleLength f x.size :=
  size_apply_le_oracleLength f le_rfl

/-- Characterization of upper bounds on `oracleLength f n`. -/
theorem oracleLength_le_iff (f : ℕ → ℕ) (n B : ℕ) :
    oracleLength f n ≤ B ↔ ∀ x, x.size ≤ n → (f x).size ≤ B := by
  simp only [oracleLength, Finset.sup_le_iff, Finset.mem_range, ← Nat.size_le]

/-- Pointwise comparison of output binary lengths induces pointwise comparison of oracle length
functions. -/
theorem oracleLength_mono_pointwise {f g : ℕ → ℕ} (h : ∀ x, (f x).size ≤ (g x).size) (n : ℕ) :
    oracleLength f n ≤ oracleLength g n :=
  (oracleLength_le_iff f n _).mpr fun x hx =>
    (h x).trans (size_apply_le_oracleLength g hx)

/-- The length function of a composition is bounded by the composition of the length functions. -/
theorem oracleLength_comp_le (g f : ℕ → ℕ) (n : ℕ) :
    oracleLength (g ∘ f) n ≤ oracleLength g (oracleLength f n) :=
  (oracleLength_le_iff (g ∘ f) n _).mpr fun _ hx =>
    size_apply_le_oracleLength g (size_apply_le_oracleLength f hx)

/-- The zero oracle has identically zero length function. -/
@[simp]
theorem oracleLength_const_zero (n : ℕ) : oracleLength (fun _ => 0) n = 0 :=
  Nat.eq_zero_of_le_zero <| (oracleLength_le_iff _ n 0).mpr fun _ _ => by simp

/-- The identity oracle has length function `oracleLength id n = n`. -/
@[simp]
theorem oracleLength_id (n : ℕ) : oracleLength id n = n := by
  refine le_antisymm ((oracleLength_le_iff id n n).mpr fun _ hx => hx) ?_
  cases n with
  | zero => exact Nat.zero_le _
  | succ m =>
    have hlt : 2 ^ m < 2 ^ (m + 1) :=
      Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self m)
    have hsz : (2 ^ m).size = m + 1 := by
      rw [Nat.size_eq_log_two_add_one (Nat.pow_pos two_pos).ne', Nat.log_pow Nat.one_lt_two]
    simpa only [id_eq, hsz] using
      size_apply_le_oracleLength id (x := 2 ^ m) (n := m + 1) (Nat.size_le.mpr hlt)

/-- Any `{0, 1}`-valued oracle has length function bounded by `1`. -/
theorem oracleLength_le_one_of_le_one {f : ℕ → ℕ} (hf : ∀ x, f x ≤ 1) (n : ℕ) :
    oracleLength f n ≤ 1 :=
  (oracleLength_le_iff f n 1).mpr fun _ _ =>
    (Nat.size_le_size (hf _)).trans_eq (by decide : (1 : ℕ).size = 1)

/-! ### Syntax, evaluation, and depth of second-order polynomials -/

/-- Syntax of second-order (type-2) polynomials `P(F, n)` in one type-1 function variable
`F : ℕ → ℕ` and one type-0 natural-number variable `n : ℕ` [KapronCook1996], [KawamuraCook2012]. -/
inductive SecondOrderPoly where
  /-- Constant natural number `c`. -/
  | const (c : ℕ)
  /-- First-order length variable `n`. -/
  | var
  /-- Sum `p + q`. -/
  | add (p q : SecondOrderPoly)
  /-- Product `p * q`. -/
  | mul (p q : SecondOrderPoly)
  /-- Application `F(p)` of the type-1 variable to `p`. -/
  | apply (p : SecondOrderPoly)
  deriving DecidableEq, Repr

namespace SecondOrderPoly

/-- Evaluate a second-order polynomial `P` at an oracle length function `F : ℕ → ℕ` and input
length `n : ℕ`. -/
@[expose] def eval (P : SecondOrderPoly) (F : ℕ → ℕ) (n : ℕ) : ℕ :=
  match P with
  | .const c => c
  | .var => n
  | .add p q => p.eval F n + q.eval F n
  | .mul p q => p.eval F n * q.eval F n
  | .apply p => F (p.eval F n)

@[simp] theorem eval_const (c : ℕ) (F : ℕ → ℕ) (n : ℕ) : (const c).eval F n = c := rfl
@[simp] theorem eval_var (F : ℕ → ℕ) (n : ℕ) : var.eval F n = n := rfl
@[simp] theorem eval_add (p q : SecondOrderPoly) (F : ℕ → ℕ) (n : ℕ) :
    (add p q).eval F n = p.eval F n + q.eval F n := rfl
@[simp] theorem eval_mul (p q : SecondOrderPoly) (F : ℕ → ℕ) (n : ℕ) :
    (mul p q).eval F n = p.eval F n * q.eval F n := rfl
@[simp] theorem eval_apply (p : SecondOrderPoly) (F : ℕ → ℕ) (n : ℕ) :
    (apply p).eval F n = F (p.eval F n) := rfl

/-- Nesting depth of oracle-variable applications `apply` in `P`. Depth-`0` expressions are
ordinary first-order polynomials. -/
@[expose] def depth : SecondOrderPoly → ℕ
  | .const _ => 0
  | .var => 0
  | .add p q => max p.depth q.depth
  | .mul p q => max p.depth q.depth
  | .apply p => p.depth + 1

@[simp] theorem depth_const (c : ℕ) : (const c).depth = 0 := rfl
@[simp] theorem depth_var : var.depth = 0 := rfl
@[simp] theorem depth_add (p q : SecondOrderPoly) :
    (add p q).depth = max p.depth q.depth := rfl
@[simp] theorem depth_mul (p q : SecondOrderPoly) :
    (mul p q).depth = max p.depth q.depth := rfl
@[simp] theorem depth_apply (p : SecondOrderPoly) : (apply p).depth = p.depth + 1 := rfl

/-- Natural-number power `P ^ k` of a second-order polynomial. -/
def pow (P : SecondOrderPoly) : ℕ → SecondOrderPoly
  | 0 => .const 1
  | k + 1 => .mul (P.pow k) P

@[simp]
theorem eval_pow (P : SecondOrderPoly) (k : ℕ) (F : ℕ → ℕ) (n : ℕ) :
    (P.pow k).eval F n = (P.eval F n) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pow, eval_mul, ih, Nat.pow_succ]

theorem depth_pow_le (P : SecondOrderPoly) (k : ℕ) : (P.pow k).depth ≤ P.depth := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact max_le ih le_rfl

/-- The standard depth-`0` polynomial bound `c * (n + 1) ^ d`. -/
def polyBound (c d : ℕ) : SecondOrderPoly :=
  .mul (.const c) (pow (.add .var (.const 1)) d)

@[simp]
theorem eval_polyBound (c d : ℕ) (F : ℕ → ℕ) (n : ℕ) :
    (polyBound c d).eval F n = c * (n + 1) ^ d := by
  simp only [polyBound, eval_mul, eval_const, eval_pow, eval_add, eval_var]

@[simp]
theorem depth_polyBound (c d : ℕ) : (polyBound c d).depth = 0 :=
  Nat.eq_zero_of_le_zero <| max_le (Nat.zero_le _) ((depth_pow_le _ d).trans (by simp))

private def ofPolyAux (p : Polynomial ℕ) : ℕ → SecondOrderPoly
  | 0 => .const (p.coeff 0)
  | d + 1 => .add (ofPolyAux p d) (.mul (.const (p.coeff (d + 1))) (pow .var (d + 1)))

/-- Embed an ordinary univariate polynomial `p : Polynomial ℕ` as a depth-`0` second-order
polynomial with identical evaluation. -/
def fromPoly (p : Polynomial ℕ) : SecondOrderPoly :=
  ofPolyAux p p.natDegree

private theorem depth_ofPolyAux (p : Polynomial ℕ) (d : ℕ) : (ofPolyAux p d).depth = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hpow : (var.pow (d + 1)).depth = 0 := Nat.eq_zero_of_le_zero (depth_pow_le var (d + 1))
    simp only [ofPolyAux, depth_add, depth_mul, depth_const, ih, hpow, max_self]

@[simp]
theorem depth_fromPoly (p : Polynomial ℕ) : (fromPoly p).depth = 0 :=
  depth_ofPolyAux p p.natDegree

private theorem eval_ofPolyAux (p : Polynomial ℕ) (d : ℕ) (F : ℕ → ℕ) (n : ℕ) :
    (ofPolyAux p d).eval F n = ∑ i ∈ Finset.range (d + 1), p.coeff i * n ^ i := by
  induction d with
  | zero => simp [ofPolyAux]
  | succ d ih =>
    rw [ofPolyAux, eval_add, eval_mul, eval_const, eval_pow, eval_var, ih,
      ← Finset.sum_range_succ]

@[simp]
theorem eval_fromPoly (p : Polynomial ℕ) (F : ℕ → ℕ) (n : ℕ) :
    (fromPoly p).eval F n = p.eval n := by
  rw [fromPoly, eval_ofPolyAux, Polynomial.eval_eq_sum_range]

/-- The `k`-fold iterated oracle application `F^[k](n)`. -/
def iterApply : ℕ → SecondOrderPoly
  | 0 => .var
  | k + 1 => .apply (iterApply k)

@[simp]
theorem depth_iterApply (k : ℕ) : (iterApply k).depth = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterApply, depth_apply, ih]

@[simp]
theorem eval_iterApply (k : ℕ) (F : ℕ → ℕ) (n : ℕ) :
    (iterApply k).eval F n = F^[k] n := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterApply, eval_apply, ih, Function.iterate_succ_apply']

/-! ### Substitution, monotonicity, and bounded-oracle collapse -/

/-- Substitute a second-order polynomial `Q` for the type-0 variable `var` inside `P`. -/
def substVar (P Q : SecondOrderPoly) : SecondOrderPoly :=
  match P with
  | .const c => .const c
  | .var => Q
  | .add p₁ p₂ => .add (p₁.substVar Q) (p₂.substVar Q)
  | .mul p₁ p₂ => .mul (p₁.substVar Q) (p₂.substVar Q)
  | .apply p => .apply (p.substVar Q)

/-- Evaluating `P.substVar Q` composes `P` with `Q` in the type-0 argument. -/
@[simp]
theorem eval_substVar (P Q : SecondOrderPoly) (F : ℕ → ℕ) (n : ℕ) :
    (P.substVar Q).eval F n = P.eval F (Q.eval F n) := by
  induction P with
  | const _ => rfl
  | var => rfl
  | add _ _ ih₁ ih₂ => simp only [substVar, eval_add, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp only [substVar, eval_mul, ih₁, ih₂]
  | apply _ ih => simp only [substVar, eval_apply, ih]

/-- Type-0 substitution adds at most `Q.depth` to the oracle-application depth of `P`. -/
theorem depth_substVar_le (P Q : SecondOrderPoly) :
    (P.substVar Q).depth ≤ P.depth + Q.depth := by
  induction P with
  | const _ => exact Nat.zero_le _
  | var => simp [substVar]
  | add _ _ ih₁ ih₂ =>
    exact max_le (ih₁.trans (Nat.add_le_add_right (le_max_left _ _) _))
      (ih₂.trans (Nat.add_le_add_right (le_max_right _ _) _))
  | mul _ _ ih₁ ih₂ =>
    exact max_le (ih₁.trans (Nat.add_le_add_right (le_max_left _ _) _))
      (ih₂.trans (Nat.add_le_add_right (le_max_right _ _) _))
  | apply _ ih =>
    simp only [substVar, depth_apply]
    omega

/-- Higher-order substitution: replace every oracle application `F(r)` inside `P` with
`Q(F, r)` to represent `P(fun m => Q(F, m), n)`. -/
def substOracle (P Q : SecondOrderPoly) : SecondOrderPoly :=
  match P with
  | .const c => .const c
  | .var => .var
  | .add p₁ p₂ => .add (p₁.substOracle Q) (p₂.substOracle Q)
  | .mul p₁ p₂ => .mul (p₁.substOracle Q) (p₂.substOracle Q)
  | .apply p => Q.substVar (p.substOracle Q)

/-- Evaluating `P.substOracle Q` substitutes `Q.eval F` for the oracle argument of `P`. -/
@[simp]
theorem eval_substOracle (P Q : SecondOrderPoly) (F : ℕ → ℕ) (n : ℕ) :
    (P.substOracle Q).eval F n = P.eval (Q.eval F) n := by
  induction P with
  | const _ => rfl
  | var => rfl
  | add _ _ ih₁ ih₂ => simp only [substOracle, eval_add, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp only [substOracle, eval_mul, ih₁, ih₂]
  | apply _ ih => simp only [substOracle, eval_substVar, eval_apply, ih]

/-- Higher-order substitution multiplies oracle-application depths at most multiplicatively. -/
theorem depth_substOracle_le (P Q : SecondOrderPoly) :
    (P.substOracle Q).depth ≤ P.depth * Q.depth := by
  induction P with
  | const _ => exact Nat.zero_le _
  | var => exact Nat.zero_le _
  | add _ _ ih₁ ih₂ =>
    exact max_le (ih₁.trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
      (ih₂.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))
  | mul _ _ ih₁ ih₂ =>
    exact max_le (ih₁.trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
      (ih₂.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))
  | apply p ih =>
    calc (Q.substVar (p.substOracle Q)).depth
        ≤ Q.depth + (p.substOracle Q).depth := depth_substVar_le Q _
      _ ≤ Q.depth + p.depth * Q.depth := Nat.add_le_add_left ih _
      _ = (p.depth + 1) * Q.depth := by ring

/-- Whenever `F` is monotone, `P.eval F` is monotone in the type-0 argument `n`. -/
theorem eval_mono_nat (P : SecondOrderPoly) {F : ℕ → ℕ} (hF : Monotone F) :
    Monotone (P.eval F) := by
  intro m n hmn
  induction P with
  | const _ => exact le_rfl
  | var => exact hmn
  | add _ _ ih₁ ih₂ => exact Nat.add_le_add ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact Nat.mul_le_mul ih₁ ih₂
  | apply _ ih => exact hF ih

/-- Pointwise monotonicity in the oracle argument when the dominating oracle `G` is monotone. -/
theorem eval_mono_oracle (P : SecondOrderPoly) {F G : ℕ → ℕ} (hG : Monotone G)
    (hFG : ∀ m, F m ≤ G m) (n : ℕ) :
    P.eval F n ≤ P.eval G n := by
  induction P with
  | const _ => exact le_rfl
  | var => exact le_rfl
  | add _ _ ih₁ ih₂ => exact Nat.add_le_add ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact Nat.mul_le_mul ih₁ ih₂
  | apply _ ih => exact (hFG _).trans (hG ih)

/-- Collapse a second-order polynomial to an ordinary univariate polynomial by replacing every
oracle application `apply _` with a constant bound `B`. -/
noncomputable def collapseConst (P : SecondOrderPoly) (B : ℕ) : Polynomial ℕ :=
  match P with
  | .const c => Polynomial.C c
  | .var => Polynomial.X
  | .add p₁ p₂ => p₁.collapseConst B + p₂.collapseConst B
  | .mul p₁ p₂ => p₁.collapseConst B * p₂.collapseConst B
  | .apply _ => Polynomial.C B

/-- On any oracle bounded pointwise by `B`, `P.eval F n` is bounded by the first-order polynomial
`P.collapseConst B`. -/
theorem eval_le_collapseConst (P : SecondOrderPoly) {F : ℕ → ℕ} {B : ℕ}
    (hF : ∀ m, F m ≤ B) (n : ℕ) :
    P.eval F n ≤ (P.collapseConst B).eval n := by
  induction P with
  | const _ => simp [collapseConst]
  | var => simp [collapseConst]
  | add _ _ ih₁ ih₂ =>
    simp only [collapseConst, eval_add, Polynomial.eval_add]
    exact Nat.add_le_add ih₁ ih₂
  | mul _ _ ih₁ ih₂ =>
    simp only [collapseConst, eval_mul, Polynomial.eval_mul]
    exact Nat.mul_le_mul ih₁ ih₂
  | apply _ _ =>
    simp only [collapseConst, eval_apply, Polynomial.eval_C]
    exact hF _

/-- Evaluating `P` on a constant oracle `fun _ => B` is bounded by an ordinary bivariate
polynomial `c * (max B n + 1) ^ d` with constants `c, d` depending only on `P`. -/
theorem exists_poly_bound_const (P : SecondOrderPoly) :
    ∃ c d : ℕ, ∀ B n, P.eval (fun _ => B) n ≤ c * (max B n + 1) ^ d := by
  induction P with
  | const c => exact ⟨c, 0, fun _ _ => by simp⟩
  | var =>
    exact ⟨1, 1, fun B n => by
      simp only [eval_var, pow_one, one_mul]
      exact (le_max_right B n).trans (Nat.le_succ _)⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨c₁, d₁, h₁⟩ := ih₁
    obtain ⟨c₂, d₂, h₂⟩ := ih₂
    refine ⟨c₁ + c₂, max d₁ d₂, fun B n => ?_⟩
    have hm : 1 ≤ max B n + 1 := Nat.succ_pos _
    have h1' :=
      (h₁ B n).trans (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right hm (le_max_left d₁ d₂)))
    have h2' :=
      (h₂ B n).trans (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_right hm (le_max_right d₁ d₂)))
    simpa only [eval_add, Nat.add_mul] using Nat.add_le_add h1' h2'
  | mul p₁ p₂ ih₁ ih₂ =>
    obtain ⟨c₁, d₁, h₁⟩ := ih₁
    obtain ⟨c₂, d₂, h₂⟩ := ih₂
    refine ⟨c₁ * c₂, d₁ + d₂, fun B n => ?_⟩
    calc p₁.eval (fun _ => B) n * p₂.eval (fun _ => B) n
        ≤ (c₁ * (max B n + 1) ^ d₁) * (c₂ * (max B n + 1) ^ d₂) :=
          Nat.mul_le_mul (h₁ B n) (h₂ B n)
      _ = (c₁ * c₂) * (max B n + 1) ^ (d₁ + d₂) := by rw [pow_add]; ring
  | apply _ _ =>
    exact ⟨1, 1, fun B n => by
      simp only [eval_apply, pow_one, one_mul]
      exact (le_max_left B n).trans (Nat.le_succ _)⟩

private theorem eval_eq_collapseConst_of_depth_zero {P : SecondOrderPoly} (h : P.depth = 0)
    (F : ℕ → ℕ) (n B : ℕ) : P.eval F n = (P.collapseConst B).eval n := by
  induction P with
  | const _ => simp [collapseConst]
  | var => simp [collapseConst]
  | add _ _ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := Nat.max_eq_zero_iff.mp h
    simp [collapseConst, ih₁ h₁, ih₂ h₂]
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := Nat.max_eq_zero_iff.mp h
    simp [collapseConst, ih₁ h₁, ih₂ h₂]
  | apply _ _ => simp [depth_apply] at h

/-- Every depth-`0` second-order polynomial coincides identically with a univariate
`Polynomial ℕ`. -/
theorem exists_poly_of_depth_zero {P : SecondOrderPoly} (h : P.depth = 0) :
    ∃ q : Polynomial ℕ, ∀ F n, P.eval F n = q.eval n :=
  ⟨P.collapseConst 0, fun F n => eval_eq_collapseConst_of_depth_zero h F n 0⟩

/-! ### Strict oracle-depth hierarchy -/

/-- The base-2 exponential tower `superExp d n = (2 ^ ·)^[d] n`. -/
def superExp : ℕ → ℕ → ℕ
  | 0, n => n
  | d + 1, n => 2 ^ superExp d n

@[simp] theorem superExp_zero (n : ℕ) : superExp 0 n = n := by rfl
@[simp] theorem superExp_succ (d n : ℕ) : superExp (d + 1) n = 2 ^ superExp d n := by rfl

theorem superExp_eq_iterApply (d n : ℕ) :
    superExp d n = (iterApply d).eval (fun m => 2 ^ m) n := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [superExp_succ, iterApply, eval_apply, ih]

theorem superExp_strictMono (d : ℕ) : StrictMono (superExp d) := by
  induction d with
  | zero => exact strictMono_id
  | succ _ ih => exact fun _ _ hab => Nat.pow_lt_pow_right Nat.one_lt_two (ih hab)

theorem superExp_mono (d : ℕ) : Monotone (superExp d) :=
  (superExp_strictMono d).monotone

theorem superExp_pos (d : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ superExp d n := by
  cases d with
  | zero => exact hn
  | succ _ => exact Nat.one_le_two_pow

theorem superExp_le_succ (d n : ℕ) : superExp d n ≤ superExp (d + 1) n :=
  Nat.le_of_lt Nat.lt_two_pow_self

theorem superExp_mono_depth {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (n : ℕ) :
    superExp d₁ n ≤ superExp d₂ n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (superExp_le_succ _ n)

theorem superExp_two_pow (d n : ℕ) : superExp d (2 ^ n) = superExp (d + 1) n := by
  induction d with
  | zero => rfl
  | succ _ ih => simp only [superExp_succ, ih]

private theorem two_pow_add_two_pow_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2 ^ a + 2 ^ b ≤ 2 ^ (a + b) := by
  have h1 : 2 ^ a ≤ 2 ^ max a b := Nat.pow_le_pow_right two_pos (le_max_left a b)
  have h2 : 2 ^ b ≤ 2 ^ max a b := Nat.pow_le_pow_right two_pos (le_max_right a b)
  calc 2 ^ a + 2 ^ b ≤ 2 ^ max a b + 2 ^ max a b := Nat.add_le_add h1 h2
    _ = 2 ^ (max a b + 1) := by rw [Nat.pow_succ]; ring
    _ ≤ 2 ^ (a + b) := Nat.pow_le_pow_right two_pos (by omega)

theorem superExp_add_le (d : ℕ) {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    superExp d x + superExp d y ≤ superExp d (x + y) := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    exact (two_pow_add_two_pow_le (superExp_pos d hx) (superExp_pos d hy)).trans
      (Nat.pow_le_pow_right two_pos ih)

theorem superExp_mul_le {d : ℕ} (hd : 1 ≤ d) {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    superExp d x * superExp d y ≤ superExp d (x + y) := by
  cases d with
  | zero => omega
  | succ d =>
    rw [superExp_succ, superExp_succ, superExp_succ, ← Nat.pow_add]
    exact Nat.pow_le_pow_right two_pos (superExp_add_le d hx hy)

private theorem superExp_op_le {op : ℕ → ℕ → ℕ}
    (hop_mono : ∀ {a₁ a₂ b₁ b₂}, a₁ ≤ a₂ → b₁ ≤ b₂ → op a₁ b₁ ≤ op a₂ b₂)
    {k₁ k₂ c₁ c₂ d₁ d₂ : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂)
    (hop_tower : ∀ {x y}, 1 ≤ x → 1 ≤ y →
      op (superExp (max k₁ k₂) x) (superExp (max k₁ k₂) y) ≤ superExp (max k₁ k₂) (x + y))
    {u v n : ℕ} (hu : u ≤ superExp k₁ (c₁ * (n + 1) ^ d₁))
    (hv : v ≤ superExp k₂ (c₂ * (n + 1) ^ d₂)) :
    op u v ≤ superExp (max k₁ k₂) ((c₁ + c₂) * (n + 1) ^ max d₁ d₂) := by
  have hm : 1 ≤ n + 1 := Nat.succ_pos n
  have hu' : u ≤ superExp (max k₁ k₂) (c₁ * (n + 1) ^ max d₁ d₂) :=
    hu.trans <| (superExp_mono_depth (le_max_left k₁ k₂) _).trans <|
      superExp_mono _ (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right hm (le_max_left d₁ d₂)))
  have hv' : v ≤ superExp (max k₁ k₂) (c₂ * (n + 1) ^ max d₁ d₂) :=
    hv.trans <| (superExp_mono_depth (le_max_right k₁ k₂) _).trans <|
      superExp_mono _ (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_right hm (le_max_right d₁ d₂)))
  simpa only [Nat.add_mul] using (hop_mono hu' hv').trans
    (hop_tower (Nat.mul_pos hc₁ (Nat.pow_pos hm)) (Nat.mul_pos hc₂ (Nat.pow_pos hm)))

/-- Every second-order polynomial `P`, evaluated at the exponential length function `2 ^ ·`,
grows at most as a height-`P.depth` base-2 tower applied to a polynomial in `n`. -/
theorem eval_two_pow_le_superExp (P : SecondOrderPoly) :
    ∃ c d : ℕ, 1 ≤ c ∧ ∀ n, P.eval (fun m => 2 ^ m) n ≤ superExp P.depth (c * (n + 1) ^ d) := by
  induction P with
  | const k => exact ⟨k + 1, 0, Nat.succ_pos k, fun _ => by simp⟩
  | var => exact ⟨1, 1, le_rfl, fun _ => by simp⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨c₁, d₁, hc₁, h₁⟩ := ih₁
    obtain ⟨c₂, d₂, hc₂, h₂⟩ := ih₂
    exact ⟨c₁ + c₂, max d₁ d₂, by omega, fun n =>
      superExp_op_le Nat.add_le_add hc₁ hc₂ (superExp_add_le _) (h₁ n) (h₂ n)⟩
  | mul p₁ p₂ ih₁ ih₂ =>
    obtain ⟨c₁, d₁, hc₁, h₁⟩ := ih₁
    obtain ⟨c₂, d₂, hc₂, h₂⟩ := ih₂
    by_cases hd : max p₁.depth p₂.depth = 0
    · obtain ⟨hd₁, hd₂⟩ := Nat.max_eq_zero_iff.mp hd
      refine ⟨c₁ * c₂, d₁ + d₂, Nat.mul_pos hc₁ hc₂, fun n => ?_⟩
      have h1' := h₁ n; rw [hd₁, superExp_zero] at h1'
      have h2' := h₂ n; rw [hd₂, superExp_zero] at h2'
      simpa only [depth_mul, hd, superExp_zero, eval_mul, pow_add, mul_mul_mul_comm] using
        Nat.mul_le_mul h1' h2'
    · exact ⟨c₁ + c₂, max d₁ d₂, by omega, fun n =>
        superExp_op_le Nat.mul_le_mul hc₁ hc₂ (superExp_mul_le (Nat.pos_of_ne_zero hd))
          (h₁ n) (h₂ n)⟩
  | apply _ ih =>
    obtain ⟨c, d, hc, hp⟩ := ih
    exact ⟨c, d, hc, fun n => Nat.pow_le_pow_right two_pos (hp n)⟩

private theorem sq_succ_le_two_pow_succ {k : ℕ} (hk : 4 ≤ k) : (k + 1) * (k + 1) ≤ 2 ^ (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    calc (k + 2) * (k + 2) = (k + 1) * (k + 1) + (2 * k + 3) := by ring
      _ ≤ (k + 1) * (k + 1) + (k + 1) * (k + 1) := Nat.add_le_add_left (by nlinarith) _
      _ = 2 * ((k + 1) * (k + 1)) := by ring
      _ ≤ 2 * 2 ^ (k + 1) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 2) := by rw [Nat.pow_succ]; ring

/-- Every polynomial `c * (n + 1) ^ d` is strictly dominated by `2 ^ n` at arbitrarily large inputs
`n ≥ N`. -/
theorem exists_ge_poly_lt_two_pow (N c d : ℕ) : ∃ n : ℕ, N ≤ n ∧ c * (n + 1) ^ d < 2 ^ n := by
  set m := max N (max (c + 1) (2 * d + 4))
  refine ⟨2 ^ (m + 1), ?_, ?_⟩
  · have hNm : N ≤ m := le_max_left _ _
    have hlt : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
    omega
  have h2n : 2 ^ (m + 1) + 1 ≤ 2 ^ (m + 2) := by
    have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    rw [show m + 2 = (m + 1) + 1 from rfl, Nat.pow_succ]
    omega
  have hpow : (2 ^ (m + 1) + 1) ^ d ≤ 2 ^ ((m + 2) * d) :=
    (Nat.pow_le_pow_left h2n d).trans_eq (Nat.pow_mul 2 (m + 2) d).symm
  have hc_lt : c < 2 ^ m := lt_of_lt_of_le (by omega : c < m) Nat.lt_two_pow_self.le
  have hexp : m + (m + 2) * d ≤ 2 ^ (m + 1) := by
    have hdm : 2 * d + 4 ≤ m := (le_max_right _ _).trans (le_max_right _ _)
    exact (show m + (m + 2) * d ≤ (m + 1) * (m + 1) by nlinarith).trans
      (sq_succ_le_two_pow_succ (by omega))
  calc c * (2 ^ (m + 1) + 1) ^ d
      < 2 ^ m * 2 ^ ((m + 2) * d) :=
        Nat.mul_lt_mul_of_lt_of_le' hc_lt hpow (Nat.pow_pos (Nat.succ_pos _))
    _ = 2 ^ (m + (m + 2) * d) := (Nat.pow_add 2 m _).symm
    _ ≤ 2 ^ (2 ^ (m + 1)) := Nat.pow_le_pow_right two_pos hexp

/-- **Strict oracle-depth hierarchy for second-order polynomials**: no second-order polynomial of
oracle-application depth at most `d` can even eventually dominate `iterApply (d + 1)` across
monotone oracle length functions. -/
theorem not_dominated_iterApply_of_depth_le (d : ℕ) (P : SecondOrderPoly) (hP : P.depth ≤ d) :
    ¬ ∀ F : ℕ → ℕ, Monotone F →
      ∃ N : ℕ, ∀ n, N ≤ n → (iterApply (d + 1)).eval F n ≤ P.eval F n := by
  intro hdom
  have hmono : Monotone (fun m : ℕ => 2 ^ m) := fun _ _ h => Nat.pow_le_pow_right two_pos h
  obtain ⟨N, hN⟩ := hdom (fun m => 2 ^ m) hmono
  obtain ⟨c, e, _, hbound⟩ := P.eval_two_pow_le_superExp
  obtain ⟨n, hNn, hn⟩ := exists_ge_poly_lt_two_pow N c e
  have hle := hN n hNn
  rw [← superExp_eq_iterApply] at hle
  have hlt : P.eval (fun m => 2 ^ m) n < superExp (d + 1) n :=
    calc P.eval (fun m => 2 ^ m) n
        ≤ superExp P.depth (c * (n + 1) ^ e) := hbound n
      _ ≤ superExp d (c * (n + 1) ^ e) := superExp_mono_depth hP _
      _ < superExp d (2 ^ n) := superExp_strictMono d hn
      _ = superExp (d + 1) n := superExp_two_pow d n
  exact not_lt_of_ge hle hlt

end SecondOrderPoly

end Cslib.Complexity.HigherType
