/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.DepthThree
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant.Projection
public import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Projection
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Arithmetic.IMMProjections
import CslibFrontier.Computability.Circuit.Arithmetic.SumFlatten
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.LinearAlgebra.Matrix.CauchyBinet
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.AdjoinRoot

/-!
# Exponential lower bounds for unrestricted depth-3 circuits over finite fields

Unconditional `2 ^ Ω_q(n)` lower bounds for **unrestricted** (non-homogeneous, arbitrary product
fan-in) depth-3 (`ΣΠΣ`) arithmetic circuits over arbitrary finite fields `K` (`[Field K]
[Fintype K]`), proving the theorems of Grigoriev–Karpinski [GrigorievKarpinski1998] and
Grigoriev–Razborov [GrigorievRazborov2000].

Lower bounds hold not merely for formal polynomial identity `C.polynomial = f`, but for
**functional equivalence** on `K ^ N` (`∀ x : Fin N → K, eval x C.polynomial = eval x f`), and
cover both:

* explicit unrestricted sums of arbitrary-arity `DepthThree.Term`s (`DepthThreeCircuit K σ`),
  measured by their top fan-in `C.topFanIn` (number of product gates, which bounds below total
  gate/wire count `C.totalSize`), and
* arbitrary unbounded fan-in arithmetic circuits `C : SPCircuit K N` of product-depth at most `1`
  (`C.productDepth ≤ 1`) without `IsSimple` or `wireCount` assumptions, since arbitrary addition
  DAGs above and below the single multiplication layer collapse into a `DepthThreeCircuit` of top
  fan-in at most `C.size + 1` (`SPCircuit.exists_depthThreeCircuit_of_productDepth_le_one`).

## Proof overview

1. **Finite-field rank splitting** (`DepthThreeCircuit.exists_lowDegree_approx`): for any rank
   cutoff `t`, every term `T` of linear rank `≥ t` vanishes outside at most a `(1 - 1 / q) ^ t`
   fraction of `K ^ m`, while every term of rank `< t` reduces modulo `Y ^ q - Y` in its rank-`< t`
   basis to a polynomial of total degree at most `(t - 1) * (q - 1)`. Hence `C` agrees with a
   polynomial `Q` of total degree at most `(t - 1) * (q - 1)` outside a bad set `E` of size
   `|E| ≤ C.topFanIn * ((q - 1) / q) ^ t * q ^ m`.
2. **Quadratic extension & Hankel-dual character basis**: over `L = AdjoinRoot P` (`|L| = q ^ 2`)
   for an irreducible quadratic `P : K[X]`, Cauchy–Binet on Hankel moment minors and Alon's
   Combinatorial Nullstellensatz (`MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero`)
   yield `φ : K → Lˣ` and a monic degree-graded basis `b₀, …, b_{q-1}` (`natDegree b_k = k`) with
   `b_k(a) = φ(a) * h_k(a)` on `K` and `natDegree h_k ≤ q - 1 - k`. Writing
   `∏_{i < m} φ(y_i) = f₀(y) + α * f₁(y)` gives the explicit symmetric polynomial
   `dualSymmPoly K m := f₀(y) + z * f₁(y)`.
3. **Smolensky degree reduction & Paley–Zygmund fourth-moment tail**: on `G = K ^ m \ E`, every
   function `G → L` agrees with a polynomial of weighted degree `2 * ∑ d_i ≤ (q - 1) * m + 2 * D`.
4. **Linear-size width-2 ABP → determinant and permanent**: the recurrence computing
   `f₀(y) + z * f₁(y)` compiles into an explicit strictly upper-triangular specialization branching
   program (`IsSubstABP`) of size `O(q ^ 2 * m)`. Using `IsSubstABP.isProjection_det` and its exact
   permanent dual `IsSubstABP.isProjection_permanent` (`IMMProjections`), we obtain `2 ^ Ω_q(n)`
   lower bounds for both `detFamily K` and `permFamily K` over every finite field `K`.

## Main results

* `Cslib.Circuits.Arithmetic.DepthThreeCircuit`: unrestricted non-homogeneous `ΣΠΣ` circuits.
* `Cslib.Circuits.Arithmetic.SPCircuit.exists_depthThreeCircuit_of_productDepth_le_one`:
  collapse of arbitrary `SPCircuit`s with `C.productDepth ≤ 1` to `DepthThreeCircuit`.
* `Cslib.Circuits.Arithmetic.DepthThreeCircuit.exists_lowDegree_approx`: rank-splitting lemma.
* `Cslib.Circuits.Arithmetic.eval_dualSymmPoly_perm_invariant`,
  `Cslib.Circuits.Arithmetic.DepthThreeCircuit.lower_bound_dualSymmPoly`,
  `Cslib.Circuits.Arithmetic.SPCircuit.lower_bound_dualSymmPoly_productDepth_le_one`,
  `Cslib.Circuits.Arithmetic.DepthThreeCircuit.lower_bound_modThree_of_card_eq_two`,
  `Cslib.Circuits.Arithmetic.SPCircuit.lower_bound_modThree_of_card_eq_two_productDepth_le_one`:
  exponential lower bounds for symmetric and `MOD_3` polynomials.
* `Cslib.Circuits.Arithmetic.exists_isSubstABP_dualSymmPoly`,
  `Cslib.Circuits.Arithmetic.isProjection_dualSymmPoly_det`,
  `Cslib.Circuits.Arithmetic.isProjection_dualSymmPoly_permanent`: linear-size width-2
  specialization branching program and determinant/permanent projections for `dualSymmPoly`.
* `Cslib.Circuits.Arithmetic.DepthThreeCircuit.lower_bound_det`,
  `Cslib.Circuits.Arithmetic.DepthThreeCircuit.eventually_exp_lt_topFanIn_det`,
  `Cslib.Circuits.Arithmetic.DepthThreeCircuit.not_polynomiallyBounded_det`,
  `Cslib.Circuits.Arithmetic.SPCircuit.lower_bound_det_productDepth_le_one`,
  `Cslib.Circuits.Arithmetic.SPCircuit.eventually_exp_lt_size_det_productDepth_le_one`,
  `Cslib.Circuits.Arithmetic.SPCircuit.not_polynomiallyBounded_det_productDepth_le_one`:
  unconditional exponential `2 ^ Ω_q(n)` lower bounds for `detFamily K`.
* `Cslib.Circuits.Arithmetic.DepthThreeCircuit.lower_bound_permanent`,
  `Cslib.Circuits.Arithmetic.DepthThreeCircuit.eventually_exp_lt_topFanIn_permanent`,
  `Cslib.Circuits.Arithmetic.DepthThreeCircuit.not_polynomiallyBounded_permanent`,
  `Cslib.Circuits.Arithmetic.SPCircuit.lower_bound_permanent_productDepth_le_one`,
  `Cslib.Circuits.Arithmetic.SPCircuit.eventually_exp_lt_size_permanent_productDepth_le_one`,
  `Cslib.Circuits.Arithmetic.SPCircuit.not_polynomiallyBounded_permanent_productDepth_le_one`:
  unconditional exponential `2 ^ Ω_q(n)` lower bounds for `permFamily K`.

## References

* [D. Grigoriev and M. Karpinski, *An Exponential Lower Bound for Depth 3 Arithmetic
  Circuits*][GrigorievKarpinski1998]
* [D. Grigoriev and A. A. Razborov, *Exponential Lower Bounds for Depth 3 Arithmetic Circuits in
  Algebras of Functions over Finite Fields*][GrigorievRazborov2000]
* [R. Saptharishi, *A survey of lower bounds in arithmetic circuit
  complexity*][Saptharishi2026Survey]
* [R. Smolensky, *Algebraic methods in the theory of lower bounds for Boolean circuit
  complexity*][Smolensky1987]
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial Finset Fintype Filter
open scoped Matrix

universe u v

/-! ### Unrestricted depth-3 circuits and `SPCircuit` collapse -/

/-- A product-of-affine-linear-forms gate of arbitrary fan-in `fanIn : ℕ` over `K` in variables
`σ`. -/
structure DepthThreeTerm (K : Type u) (σ : Type v) where
  /-- Product fan-in of this multiplication gate. -/
  fanIn : ℕ
  /-- Underlying depth-3 term of fan-in `fanIn`. -/
  term : Cslib.Circuits.DepthThree.Term K σ fanIn

namespace DepthThreeTerm

variable {K : Type u} {σ : Type v}

/-- The multivariate polynomial computed by an unrestricted depth-3 product term. -/
@[expose] noncomputable def polynomial [CommRing K] [Fintype σ] (T : DepthThreeTerm K σ) :
    MvPolynomial σ K :=
  T.term.polynomial

/-- Construct a `DepthThreeTerm` of fan-in `1` computing an affine linear polynomial
`c₀ + ∑ i, coeff i * X i`. -/
private def ofAffine (coeff : σ → K) (c₀ : K) : DepthThreeTerm K σ where
  fanIn := 1
  term :=
    { coefficients := fun _ => coeff
      constants := fun _ => c₀ }

@[simp] private theorem polynomial_ofAffine [CommRing K] [Fintype σ] (coeff : σ → K) (c₀ : K) :
    (ofAffine coeff c₀).polynomial = (∑ i : σ, C (coeff i) * X i) + C c₀ := by
  rw [polynomial, ofAffine, Cslib.Circuits.DepthThree.Term.polynomial, Fin.prod_univ_one]
  simp [smul_eq_C_mul]

/-- Scale a `DepthThreeTerm` by a scalar `a : K`. If `fanIn = 0`, we introduce one constant
factor `a`; otherwise we scale the `0`-th factor. -/
private def smul [CommRing K] (a : K) (T : DepthThreeTerm K σ) : DepthThreeTerm K σ :=
  match T with
  | ⟨0, _⟩ => ofAffine (fun _ => 0) a
  | ⟨d + 1, t⟩ =>
    { fanIn := d + 1
      term :=
        { coefficients := fun j =>
            if j = 0 then fun i => a * t.coefficients 0 i else t.coefficients j
          constants := fun j => if j = 0 then a * t.constants 0 else t.constants j } }

@[simp] private theorem polynomial_smul [CommRing K] [Fintype σ] (a : K) (T : DepthThreeTerm K σ) :
    (T.smul a).polynomial = C a * T.polynomial := by
  rcases T with ⟨d, t⟩
  cases d with
  | zero =>
    rw [smul, polynomial_ofAffine, polynomial, Cslib.Circuits.DepthThree.Term.polynomial]
    simp
  | succ d =>
    rw [smul, polynomial, Cslib.Circuits.DepthThree.Term.polynomial, Fin.prod_univ_succ]
    change ((∑ v : σ, (if (0 : Fin (d + 1)) = 0 then fun i => a * t.coefficients 0 i
        else t.coefficients 0) v • X v) +
        C (if (0 : Fin (d + 1)) = 0 then a * t.constants 0 else t.constants 0)) *
      ∏ i : Fin d, ((∑ v : σ, (if i.succ = 0 then fun k => a * t.coefficients 0 k
        else t.coefficients i.succ) v • X v) +
        C (if i.succ = 0 then a * t.constants 0 else t.constants i.succ)) =
      C a * (DepthThree.Term.mk t.coefficients t.constants).polynomial
    rw [Cslib.Circuits.DepthThree.Term.polynomial, Fin.prod_univ_succ]
    have h0 :
        ((∑ v : σ, (if (0 : Fin (d + 1)) = 0 then fun i => a * t.coefficients 0 i
          else t.coefficients 0) v • X v) +
          C (if (0 : Fin (d + 1)) = 0 then a * t.constants 0 else t.constants 0)) =
        C a * ((∑ v : σ, t.coefficients 0 v • X v) + C (t.constants 0)) := by
      simp only [↓reduceIte, smul_eq_C_mul, mul_add, Finset.mul_sum, map_mul, mul_assoc]
    have hrest :
        ∏ i : Fin d, ((∑ v : σ, (if i.succ = 0 then fun k => a * t.coefficients 0 k
          else t.coefficients i.succ) v • X v) +
          C (if i.succ = 0 then a * t.constants 0 else t.constants i.succ)) =
        ∏ i : Fin d, ((∑ v : σ, t.coefficients i.succ v • X v) + C (t.constants i.succ)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Fin.succ_ne_zero]
    rw [h0, hrest, mul_assoc]

/-- Substitute an affine map `σ → MvPolynomial τ K` (given explicitly by linear parts `A` and
constant parts `b`) into a `DepthThreeTerm`, preserving product fan-in. -/
private def compAffine {τ : Type*} [CommRing K] [Fintype σ] (A : σ → τ → K) (b : σ → K)
    (T : DepthThreeTerm K σ) : DepthThreeTerm K τ where
  fanIn := T.fanIn
  term :=
    { coefficients := fun j k => ∑ i : σ, T.term.coefficients j i * A i k
      constants := fun j => (∑ i : σ, T.term.coefficients j i * b i) + T.term.constants j }

@[simp] private theorem polynomial_compAffine {τ : Type*} [CommRing K] [Fintype σ] [Fintype τ]
    (A : σ → τ → K) (b : σ → K) (T : DepthThreeTerm K σ) :
    (T.compAffine A b).polynomial =
      aeval (fun i => (∑ k : τ, C (A i k) * X k) + C (b i)) T.polynomial := by
  rw [compAffine, polynomial, polynomial, Cslib.Circuits.DepthThree.Term.polynomial,
    Cslib.Circuits.DepthThree.Term.polynomial, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [smul_eq_C_mul, map_add, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, ← mul_assoc, add_assoc]
  congr 1
  exact Finset.sum_comm

end DepthThreeTerm

/-- An **unrestricted (non-homogeneous, arbitrary product fan-in) depth-3 (`ΣΠΣ`) arithmetic
circuit** over `K` in variables `σ`: a finite sum of `DepthThreeTerm`s of arbitrary fan-ins. -/
structure DepthThreeCircuit (K : Type u) (σ : Type v) where
  /-- List of product-of-affine-forms terms summed at the output gate. -/
  terms : List (DepthThreeTerm K σ)

namespace DepthThreeCircuit

variable {K : Type u} {σ : Type v}

/-- Top fan-in (number of multiplication terms) of an unrestricted depth-3 circuit. -/
@[expose] def topFanIn (D : DepthThreeCircuit K σ) : ℕ :=
  D.terms.length

/-- Total size (top fan-in plus sum of product fan-ins) of an unrestricted depth-3 circuit. -/
@[expose] def totalSize (D : DepthThreeCircuit K σ) : ℕ :=
  D.terms.length + (D.terms.map DepthThreeTerm.fanIn).sum

theorem topFanIn_le_totalSize (D : DepthThreeCircuit K σ) : D.topFanIn ≤ D.totalSize :=
  Nat.le_add_right _ _

/-- The formal multivariate polynomial computed by an unrestricted depth-3 circuit. -/
@[expose] noncomputable def polynomial [CommRing K] [Fintype σ] (D : DepthThreeCircuit K σ) :
    MvPolynomial σ K :=
  (D.terms.map DepthThreeTerm.polynomial).sum

/-- Substitute an affine map `i ↦ (∑ k, C (A i k) * X k) + C (b i)` into a `DepthThreeCircuit`,
without increasing `topFanIn`. -/
private def compAffine {τ : Type*} [CommRing K] [Fintype σ] (A : σ → τ → K) (b : σ → K)
    (D : DepthThreeCircuit K σ) : DepthThreeCircuit K τ where
  terms := D.terms.map (DepthThreeTerm.compAffine A b)

@[simp] private theorem topFanIn_compAffine {τ : Type*} [CommRing K] [Fintype σ] (A : σ → τ → K)
    (b : σ → K) (D : DepthThreeCircuit K σ) : (D.compAffine A b).topFanIn = D.topFanIn := by
  simp [compAffine, topFanIn]

@[simp] private theorem polynomial_compAffine {τ : Type*} [CommRing K] [Fintype σ] [Fintype τ]
    (A : σ → τ → K) (b : σ → K) (D : DepthThreeCircuit K σ) :
    (D.compAffine A b).polynomial =
      aeval (fun i => (∑ k : τ, C (A i k) * X k) + C (b i)) D.polynomial := by
  simp [compAffine, polynomial, List.map_map, Function.comp_def, map_list_sum]

/-- Restrict variable `last m` (`z`) to a constant `z₀ : K` inside
`DepthThreeCircuit K (Fin (m + 1))`. Preserves `topFanIn`. -/
private def restrictLast [CommRing K] {m : ℕ} (z₀ : K)
    (D : DepthThreeCircuit K (Fin (m + 1))) :
    DepthThreeCircuit K (Fin m) :=
  D.compAffine
    (Fin.snoc (α := fun _ => Fin m → K)
      (fun i j => if i = j then (1 : K) else 0) (fun _ => 0))
    (Fin.snoc (α := fun _ => K) (fun _ => 0) z₀)

@[simp] private theorem topFanIn_restrictLast [CommRing K] {m : ℕ} (z₀ : K)
    (D : DepthThreeCircuit K (Fin (m + 1))) :
    (D.restrictLast z₀).topFanIn = D.topFanIn :=
  D.topFanIn_compAffine _ _

private theorem eval_restrictLast [CommRing K] {m : ℕ} (z₀ : K)
    (D : DepthThreeCircuit K (Fin (m + 1))) (y : Fin m → K) :
    eval y (D.restrictLast z₀).polynomial = eval (Fin.snoc y z₀) D.polynomial := by
  rw [restrictLast, polynomial_compAffine, aeval_def, eval_eval₂]
  have harg :
      (fun i : Fin (m + 1) =>
        eval y ((∑ k : Fin m, C (Fin.snoc (α := fun _ => Fin m → K)
          (fun a b => if a = b then (1 : K) else 0) (fun _ => 0) i k) * X k) +
          C (Fin.snoc (α := fun _ => K) (fun _ => 0) z₀ i))) =
      Fin.snoc y z₀ := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc, map_add, map_sum, map_mul, eval_C, eval_X, ite_mul, one_mul,
        zero_mul, add_zero]
      simp [Finset.sum_ite_eq]
  rw [harg]
  have hcomp : RingHom.comp (eval y) (algebraMap K (MvPolynomial (Fin m) K)) = RingHom.id K := by
    ext x
    simp [algebraMap_eq]
  rw [hcomp]
  rfl

end DepthThreeCircuit

section SPCircuitCollapse

/-- Any polynomial computed by an `SPFormula` of `productDepth = 0` is affine linear:
`c₀ + ∑ i, coeff i * X i`. -/
private theorem exists_affine_of_productDepth_eq_zero {K : Type u} [CommRing K] {N : ℕ}
    (F : SPFormula K N) (hF : F.productDepth = 0) :
    ∃ (coeff : Fin N → K) (c₀ : K), F.polynomial = (∑ i : Fin N, C (coeff i) * X i) + C c₀ := by
  induction F with
  | input i =>
    refine ⟨fun j => if j = i then 1 else 0, 0, ?_⟩
    simp [SPFormula.polynomial]
  | gate op args ih =>
    cases op with
    | add m c =>
      have harg : ∀ j : Fin m, SPFormula.productDepth (args j) = 0 := fun j => by
        rw [SPFormula.productDepth_add] at hF
        exact Nat.eq_zero_of_le_zero ((Finset.le_sup (Finset.mem_univ j)).trans hF.le)
      choose coeff c₀ hc using fun j => ih j (harg j)
      refine ⟨fun i => ∑ j : Fin m, c j * coeff j i, ∑ j : Fin m, c j * c₀ j, ?_⟩
      rw [SPFormula.polynomial_add]
      simp_rw [hc, mul_add, Finset.mul_sum, Finset.sum_add_distrib, map_sum, Finset.sum_mul]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          simp [map_mul, mul_assoc]
      · simp [map_mul]
    | mul m =>
      simp [SPFormula.productDepth_mul] at hF
    | const a =>
      refine ⟨0, a, ?_⟩
      obtain rfl : args = Fin.elim0 := Subsingleton.elim _ _
      simp [SPFormula.polynomial_const]

private theorem eq_const_of_mem_support_linComb_const {K : Type u} [CommRing K] {N : ℕ}
    {a : K} {args : Fin 0 → SPFormula K N} {H : SPFormula K N}
    (hH : H ∈ (SPFormula.linComb (Formula.gate (SigmaPiOp.const a) args)).support) :
    H = SPFormula.const a := by
  classical
  obtain rfl : args = Fin.elim0 := Subsingleton.elim _ _
  change H ∈ (SPFormula.linComb (SPFormula.const a)).support at hH
  rw [SPFormula.linComb_const] at hH
  exact Finset.mem_singleton.mp (Finsupp.support_single_subset hH)

private theorem support_linComb_not_add {K : Type u} [CommRing K] {N : ℕ}
    (G H : SPFormula K N) (hH : H ∈ (SPFormula.linComb G).support)
    (m' : ℕ) (c' : Fin m' → K) (args' : Fin m' → SPFormula K N) :
    H ≠ Formula.gate (SigmaPiOp.add m' c') args' := by
  classical
  induction G with
  | input _ =>
    intro heq
    rw [SPFormula.linComb_input] at hH
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hH)] at heq
    cases heq
  | gate op args ih =>
    intro heq
    cases op with
    | add _ _ =>
      rw [SPFormula.linComb_add] at hH
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hH)
      exact ih j (Finsupp.support_smul hj) heq
    | mul _ =>
      rw [SPFormula.linComb_mul] at hH
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hH)] at heq
      cases (Formula.gate.inj heq).1
    | const a =>
      rw [eq_const_of_mem_support_linComb_const hH] at heq
      cases (Formula.gate.inj heq).1

open Classical in
private theorem mem_support_linComb_mul_exists {K : Type u} [CommRing K] {N : ℕ}
    (circ : SPCircuit K N) (G : SPFormula K N)
    (hG : G ∈ Finset.univ.image circ.program.wireFormula)
    {H : SPFormula K N} (hH : H ∈ (SPFormula.linComb G).support)
    (m0 : ℕ) (args0 : Fin m0 → SPFormula K N)
    (heq0 : H = Formula.gate (SigmaPiOp.mul m0) args0) :
    ∃ k : Fin circ.size, ∃ (m : ℕ) (args : Fin m → SPFormula K N),
      (circ.program.lines k).op = SigmaPiOp.mul m ∧
      H = SPFormula.mul (fun j => SPFormula.flatten (args j)) ∧
      circ.program.gateFormula k = Formula.gate (SigmaPiOp.mul m) args := by
  have hS : ∀ op args, Formula.gate op args ∈ Finset.univ.image circ.program.wireFormula →
      ∀ j, args j ∈ Finset.univ.image circ.program.wireFormula := by
    intro op args h j
    obtain ⟨w, -, hw⟩ := Finset.mem_image.mp h
    obtain ⟨w', hw'⟩ := circ.program.exists_wireFormula_eq_of_eq_gate hw j
    exact Finset.mem_image.mpr ⟨w', Finset.mem_univ _, hw'⟩
  induction G with
  | input _ =>
    rw [SPFormula.linComb_input] at hH
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hH)] at heq0
    cases heq0
  | gate op args ih =>
    cases op with
    | add _ _ =>
      rw [SPFormula.linComb_add] at hH
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hH)
      exact ih j (hS _ _ hG j) (Finsupp.support_smul hj)
    | const a =>
      rw [eq_const_of_mem_support_linComb_const hH] at heq0
      cases (Formula.gate.inj heq0).1
    | mul m =>
      rw [SPFormula.linComb_mul] at hH
      have hH_eq := Finset.mem_singleton.mp (Finsupp.support_single_subset hH)
      obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hG
      cases w with
      | input _ => cases hw
      | gate k =>
        rw [circ.program.wireFormula_gate, circ.program.gateFormula_eq_gate] at hw
        have hop : (circ.program.lines k).op = SigmaPiOp.mul m := (Formula.gate.inj hw).1
        exact ⟨k, m, args, hop, hH_eq, by rw [circ.program.gateFormula_eq_gate]; exact hw⟩

private theorem productDepth_args_eq_zero_of_mul_le_one {K : Type u} {N m : ℕ}
    (args : Fin m → SPFormula K N)
    (h : SPFormula.productDepth (SPFormula.mul args) ≤ 1) (j : Fin m) :
    SPFormula.productDepth (args j) = 0 := by
  rw [SPFormula.productDepth_mul] at h
  exact Nat.eq_zero_of_le_zero
    ((Finset.le_sup (Finset.mem_univ j)).trans (Nat.succ_le_succ_iff.mp h))

private noncomputable def mulToDepthThreeTerm {K : Type u} [CommRing K] {N : ℕ}
    (f : SPFormula K N →₀ K) (H : SPFormula K N) (hH : SPFormula.productDepth H ≤ 1) :
    DepthThreeTerm K (Fin N) :=
  match H, hH with
  | .gate (.mul m) args, h =>
    let coeff : Fin m → Fin N → K := fun j =>
      Classical.choose (exists_affine_of_productDepth_eq_zero (args j)
        (productDepth_args_eq_zero_of_mul_le_one args h j))
    let c₀ : Fin m → K := fun j =>
      Classical.choose (Classical.choose_spec (exists_affine_of_productDepth_eq_zero (args j)
        (productDepth_args_eq_zero_of_mul_le_one args h j)))
    (DepthThreeTerm.mk m ⟨coeff, c₀⟩).smul (f (SPFormula.mul args))
  | _, _ => DepthThreeTerm.ofAffine 0 0

private theorem polynomial_mulToDepthThreeTerm {K : Type u} [CommRing K] {N m : ℕ}
    (f : SPFormula K N →₀ K) (args : Fin m → SPFormula K N)
    (h : SPFormula.productDepth (SPFormula.mul args) ≤ 1) :
    (mulToDepthThreeTerm f (SPFormula.mul args) h).polynomial =
      C (f (SPFormula.mul args)) * (SPFormula.mul args).polynomial := by
  change ((DepthThreeTerm.mk m ⟨_, _⟩).smul (f (SPFormula.mul args))).polynomial = _
  rw [DepthThreeTerm.polynomial_smul, SPFormula.polynomial_mul]
  congr 1
  simp only [DepthThreeTerm.polynomial, Cslib.Circuits.DepthThree.Term.polynomial]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hc := Classical.choose_spec (Classical.choose_spec
    (exists_affine_of_productDepth_eq_zero (args j)
      (productDepth_args_eq_zero_of_mul_le_one args h j)))
  simpa [smul_eq_C_mul] using hc.symm

private def isMulFormula {K : Type u} {N : ℕ} : SPFormula K N → Bool
  | .gate (.mul _) _ => true
  | _ => false

private theorem productDepth_eq_zero_of_not_isMulFormula {K : Type u} [CommRing K] {N : ℕ}
    {F H : SPFormula K N} (hmem : H ∈ (SPFormula.linComb F).support)
    (hnot : !isMulFormula H = true) : H.productDepth = 0 := by
  cases H with
  | input _ => rfl
  | gate op args =>
    cases op with
    | const _ => rfl
    | mul _ => simp [isMulFormula] at hnot
    | add m c => exact absurd rfl (support_linComb_not_add F _ hmem m c args)

open Classical in
private theorem mulSupport_card_le_size {K : Type u} [CommRing K] {N : ℕ}
    (circ : SPCircuit K N) (F : SPFormula K N)
    (hF_mem : F ∈ Finset.univ.image circ.program.wireFormula) :
    ((SPFormula.linComb F).support.filter (fun H => isMulFormula H)).card ≤ circ.size := by
  set mulSupport := (SPFormula.linComb F).support.filter (fun H => isMulFormula H)
  have hmul_witness : ∀ H ∈ mulSupport,
      ∃ k : Fin circ.size, ∃ (m : ℕ) (args : Fin m → SPFormula K N),
        H = SPFormula.mul (fun j => SPFormula.flatten (args j)) ∧
        circ.program.gateFormula k = Formula.gate (SigmaPiOp.mul m) args := by
    intro H hH
    obtain ⟨hmem, his⟩ := Finset.mem_filter.mp hH
    cases hHeq : H with
    | input _ => rw [hHeq] at his; simp [isMulFormula] at his
    | gate op args =>
      cases op with
      | add _ _ | const _ => rw [hHeq] at his; simp [isMulFormula] at his
      | mul m =>
        obtain ⟨k, m', args', -, h1, h2⟩ :=
          mem_support_linComb_mul_exists circ F hF_mem hmem m args hHeq
        exact ⟨k, m', args', hHeq.symm.trans h1, h2⟩
  by_cases hne : mulSupport.Nonempty
  · obtain ⟨H₀, hH₀⟩ := hne
    let k₀ := Classical.choose (hmul_witness H₀ hH₀)
    let g : SPFormula K N → Fin circ.size := fun H =>
      if h : H ∈ mulSupport then Classical.choose (hmul_witness H h) else k₀
    calc mulSupport.card
        ≤ (Finset.univ : Finset (Fin circ.size)).card := by
          refine Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) ?_
          intro H₁ h₁ H₂ h₂ hkeq
          have hweq : Classical.choose (hmul_witness H₁ h₁) =
              Classical.choose (hmul_witness H₂ h₂) := by
            have h1' : H₁ ∈ mulSupport := Finset.mem_coe.mp h₁
            have h2' : H₂ ∈ mulSupport := Finset.mem_coe.mp h₂
            simpa only [g, h1', h2', ↓reduceDIte] using hkeq
          obtain ⟨m₁, args₁, hH₁, hg₁⟩ := Classical.choose_spec (hmul_witness H₁ h₁)
          obtain ⟨m₂, args₂, hH₂, hg₂⟩ := Classical.choose_spec (hmul_witness H₂ h₂)
          rw [hweq] at hg₁
          have heq := hg₁.symm.trans hg₂
          obtain rfl : m₁ = m₂ := SigmaPiOp.mul.inj (Formula.gate.inj heq).1
          rw [hH₁, hH₂, eq_of_heq (Formula.gate.inj heq).2]
      _ = circ.size := Finset.card_fin circ.size
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

private theorem exists_ofAffine_eq_linSupport_sum {K : Type u} [CommRing K] {N : ℕ}
    (f : SPFormula K N →₀ K) (linSupport : Finset (SPFormula K N))
    (hlin_zero : ∀ H ∈ linSupport, H.productDepth = 0) :
    ∃ linTerm : DepthThreeTerm K (Fin N),
      linTerm.polynomial = ∑ H ∈ linSupport, f H • H.polynomial := by
  classical
  let hcoeff (H : SPFormula K N) : (Fin N → K) × K :=
    if h : H ∈ linSupport then
      let hex := exists_affine_of_productDepth_eq_zero H (hlin_zero H h)
      (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
    else (0, 0)
  have hhcoeff : ∀ H ∈ linSupport,
      H.polynomial = (∑ i : Fin N, C ((hcoeff H).1 i) * X i) + C ((hcoeff H).2) := by
    intro H hH
    simp only [hcoeff, hH, ↓reduceDIte]
    exact Classical.choose_spec
      (Classical.choose_spec (exists_affine_of_productDepth_eq_zero H (hlin_zero H hH)))
  refine ⟨DepthThreeTerm.ofAffine (fun i => ∑ H ∈ linSupport, f H * (hcoeff H).1 i)
    (∑ H ∈ linSupport, f H * (hcoeff H).2), ?_⟩
  rw [DepthThreeTerm.polynomial_ofAffine]
  have hsum1 : ∑ i : Fin N, C (∑ H ∈ linSupport, f H * (hcoeff H).1 i) * X i =
      ∑ H ∈ linSupport, ∑ i : Fin N, C (f H) * (C ((hcoeff H).1 i) * X i) := by
    simp_rw [map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  have hsum2 : (C (σ := Fin N) (∑ H ∈ linSupport, f H * (hcoeff H).2)) =
      ∑ H ∈ linSupport, C (f H) * C ((hcoeff H).2) := by
    simp [map_sum, map_mul]
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun H hH => ?_
  rw [smul_eq_C_mul, hhcoeff H hH, mul_add, Finset.mul_sum]

/-- Any `SPCircuit` of `productDepth ≤ 1` collapses into a `DepthThreeCircuit` of top fan-in at
most `circ.size + 1` computing the exact same formal polynomial. -/
theorem SPCircuit.exists_depthThreeCircuit_of_productDepth_le_one {K : Type u} [CommRing K] {N : ℕ}
    (circ : SPCircuit K N) (hC : circ.productDepth ≤ 1) :
    ∃ D : DepthThreeCircuit K (Fin N),
      D.topFanIn ≤ circ.size + 1 ∧ D.polynomial = circ.polynomial := by
  classical
  let F : SPFormula K N := circ.toFormula 0
  have hFΔ : F.productDepth ≤ 1 :=
    (circ.depthWith_toFormula_le 0 SigmaPiOp.mulCost).trans hC
  let f : SPFormula K N →₀ K := SPFormula.linComb F
  have hFdep : ∀ H ∈ f.support, H.productDepth ≤ 1 := fun H hH =>
    (SPFormula.productDepth_le_of_mem_support_linComb F H hH).trans hFΔ
  let mulSupport := f.support.filter (fun H => isMulFormula H)
  let linSupport := f.support.filter (fun H => !isMulFormula H)
  obtain ⟨linTerm, hlin_poly⟩ := exists_ofAffine_eq_linSupport_sum f linSupport fun H hH => by
    obtain ⟨hmem, hnot⟩ := Finset.mem_filter.mp hH
    exact productDepth_eq_zero_of_not_isMulFormula hmem hnot
  let pickTerm (H : SPFormula K N) : DepthThreeTerm K (Fin N) :=
    if h : H ∈ f.support then mulToDepthThreeTerm f H (hFdep H h)
    else DepthThreeTerm.ofAffine 0 0
  have hmul_poly :
      ∑ H ∈ mulSupport, (pickTerm H).polynomial = ∑ H ∈ mulSupport, f H • H.polynomial := by
    refine Finset.sum_congr rfl fun H hH => ?_
    obtain ⟨hmem, his⟩ := Finset.mem_filter.mp hH
    simp only [pickTerm, hmem, ↓reduceDIte, smul_eq_C_mul]
    cases H with
    | input _ => simp [isMulFormula] at his
    | gate op args =>
      cases op with
      | add _ _ | const _ => simp [isMulFormula] at his
      | mul m => exact polynomial_mulToDepthThreeTerm f args (hFdep _ hmem)
  have hmul_card : mulSupport.card ≤ circ.size :=
    mulSupport_card_le_size circ F (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  refine ⟨⟨linTerm :: mulSupport.toList.map pickTerm⟩, ?_, ?_⟩
  · simp only [DepthThreeCircuit.topFanIn, List.length_cons, List.length_map, Finset.length_toList]
    omega
  · simp only [DepthThreeCircuit.polynomial, List.map_cons, List.sum_cons, List.map_map,
      Function.comp_def]
    have hlist : (mulSupport.toList.map fun x => (pickTerm x).polynomial).sum =
        ∑ H ∈ mulSupport, (pickTerm H).polynomial := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [hlist, hlin_poly, hmul_poly, add_comm, ← circ.polynomial_toFormula]
    calc (∑ H ∈ mulSupport, f H • H.polynomial) + (∑ H ∈ linSupport, f H • H.polynomial)
        = (∑ H ∈ f.support with isMulFormula H = true, f H • H.polynomial) +
            ∑ H ∈ f.support with ¬isMulFormula H = true, f H • H.polynomial := by
          simp [mulSupport, linSupport]
      _ = ∑ H ∈ f.support, f H • H.polynomial :=
          Finset.sum_filter_add_sum_filter_not f.support (fun H => isMulFormula H = true) _
      _ = F.polynomial := by
          rw [← SPFormula.linearCombination_linComb F, Finsupp.linearCombination_apply, Finsupp.sum]

end SPCircuitCollapse

/-! ### Finite-field rank splitting -/

section FiniteFieldRankSplitting

open MvPolynomial

/-- Reduced exponent modulo `a ^ q = a` on a finite field of size `q`. -/
private def redExp (q n : ℕ) : ℕ :=
  if n = 0 then 0 else (n - 1) % (q - 1) + 1

private theorem redExp_zero (q : ℕ) : redExp q 0 = 0 := rfl

private theorem redExp_le {q n : ℕ} (hq : 1 < q) : redExp q n ≤ q - 1 := by
  by_cases hn : n = 0
  · simp [redExp, hn]
  · simp only [redExp, hn, ↓reduceIte]
    have hlt := Nat.mod_lt (n - 1) (show 0 < q - 1 by omega)
    omega

private theorem redExp_le_self (q n : ℕ) : redExp q n ≤ n := by
  by_cases hn : n = 0
  · simp [redExp, hn]
  · simp only [redExp, hn, ↓reduceIte]
    have hmod := Nat.mod_le (n - 1) (q - 1)
    omega

private theorem pow_redExp_eq {K : Type*} [Field K] [Fintype K] (a : K) (n : ℕ) :
    a ^ redExp (Fintype.card K) n = a ^ n := by
  by_cases hn : n = 0
  · simp [redExp, hn]
  · simp only [redExp, hn, ↓reduceIte]
    by_cases ha : a = 0
    · subst ha
      rw [zero_pow (by omega), zero_pow hn]
    · have hq : 1 < Fintype.card K := Fintype.one_lt_card
      have hpow1 : a ^ (Fintype.card K - 1) = 1 := FiniteField.pow_card_sub_one_eq_one a ha
      have hdiv : n = (Fintype.card K - 1) * ((n - 1) / (Fintype.card K - 1)) +
          ((n - 1) % (Fintype.card K - 1) + 1) := by
        have := Nat.div_add_mod (n - 1) (Fintype.card K - 1)
        omega
      conv_rhs => rw [hdiv, pow_add, pow_mul, hpow1, one_pow, one_mul]

/-- Exponent-reduced polynomial obtained by replacing each coordinate exponent `e i` with
`redExp q (e i)`. -/
private noncomputable def reducePolyExponents {σ : Type*} {R : Type*} [CommRing R]
    (q : ℕ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ d ∈ P.support, monomial (Finsupp.mapRange (redExp q) (redExp_zero q) d) (P.coeff d)

private theorem eval_reducePolyExponents {K : Type*} [Field K] [Fintype K]
    {L : Type*} [CommRing L] {σ : Type*} [Finite σ] (φ : K →+* L)
    (P : MvPolynomial σ L) (u : σ → K) :
    MvPolynomial.eval (fun a => φ (u a)) (reducePolyExponents (Fintype.card K) P) =
      MvPolynomial.eval (fun a => φ (u a)) P := by
  let _ := Fintype.ofFinite σ
  simp only [reducePolyExponents, map_sum, eval_monomial]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Finsupp.mapRange_apply, ← map_pow, ← map_pow, pow_redExp_eq]

namespace DepthThreeTerm

/-- The `K`-linear subspace spanned by the coefficient vectors of a `DepthThreeTerm`. -/
private noncomputable def linSpace {K : Type u} [Field K] {σ : Type v} (T : DepthThreeTerm K σ) :
    Submodule K (σ → K) :=
  Submodule.span K (Set.range T.term.coefficients)

/-- The linear rank of a `DepthThreeTerm`: the `K`-dimension of the span of its linear-form
coefficient vectors. -/
private noncomputable def linRank {K : Type u} [Field K] {σ : Type v}
    (T : DepthThreeTerm K σ) : ℕ :=
  Module.finrank K T.linSpace

private theorem exists_basis_coeffs_mem_range {K : Type u} [Field K] {σ : Type v}
    (T : DepthThreeTerm K σ) :
    ∃ b : Module.Basis (Fin T.linRank) K T.linSpace,
      ∀ a : Fin T.linRank, ((b a : T.linSpace) : σ → K) ∈ Set.range T.term.coefficients := by
  classical
  let V := T.linSpace
  let S : Set V := {u : V | (u : σ → K) ∈ Set.range T.term.coefficients}
  have hspan : ⊤ ≤ Submodule.span K S := by
    intro u _
    have hu : (u : σ → K) ∈ Submodule.span K (Set.range T.term.coefficients) := u.property
    have hsub : Submodule.span K (Set.range T.term.coefficients) ≤
        Submodule.map V.subtype (Submodule.span K S) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      refine Submodule.mem_map.mpr
        ⟨⟨T.term.coefficients j, Submodule.subset_span ⟨j, rfl⟩⟩, ?_, rfl⟩
      exact Submodule.subset_span ⟨j, rfl⟩
    obtain ⟨w, hw, hweq⟩ := Submodule.mem_map.mp (hsub hu)
    rwa [Subtype.coe_inj.mp hweq] at hw
  have hSfin : S.Finite :=
    (Set.finite_range T.term.coefficients).preimage Subtype.coe_injective.injOn
  have mkRes : ∀ {ι₀ : Type (max u v)} (b : Module.Basis ι₀ K V), Set.range b ⊆ S →
      ∃ b' : Module.Basis (Fin T.linRank) K V,
        ∀ a : Fin T.linRank, ((b' a : T.linSpace) : σ → K) ∈ Set.range T.term.coefficients := by
    intro ι₀ b₀ hsub₀
    have : Finite ↑(Set.range b₀) := (hSfin.subset hsub₀).to_subtype
    have : Finite ι₀ := Finite.of_injective (fun a => (⟨b₀ a, ⟨a, rfl⟩⟩ : Set.range b₀))
      fun _ _ h => b₀.injective (Subtype.mk.inj h)
    let _ : Fintype ι₀ := Fintype.ofFinite ι₀
    have hcard : Fintype.card ι₀ = T.linRank := (Module.finrank_eq_card_basis b₀).symm
    let e : ι₀ ≃ Fin T.linRank := (Fintype.equivFin ι₀).trans (finCongr hcard)
    refine ⟨b₀.reindex e, fun a => ?_⟩
    rw [Module.Basis.reindex_apply]
    exact hsub₀ ⟨e.symm a, rfl⟩
  exact mkRes (Module.Basis.ofSpan hspan) (Module.Basis.ofSpan_subset hspan)

private def dotLinMap {K : Type u} [Field K] {σ : Type v} [Fintype σ] {t : ℕ}
    (w : Fin t → σ → K) : (σ → K) →ₗ[K] (Fin t → K) where
  toFun x a := ∑ i : σ, w a i * x i
  map_add' x y := funext fun a => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r x := funext fun a => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

private theorem surjective_dotLin_of_linearIndependent {K : Type u} [Field K]
    {σ : Type v} [Fintype σ] {t : ℕ} {w : Fin t → σ → K} (hw : LinearIndependent K w) :
    Function.Surjective (dotLinMap w) := by
  classical
  let A := dotLinMap w
  change Function.Surjective A
  rw [← LinearMap.range_eq_top]
  by_contra hne
  let U := LinearMap.range A
  have : Nontrivial ((Fin t → K) ⧸ U) := Submodule.Quotient.nontrivial_iff.mpr hne
  let b := Module.Basis.ofVectorSpace K ((Fin t → K) ⧸ U)
  obtain ⟨y, hy⟩ := exists_ne (0 : (Fin t → K) ⧸ U)
  have hrep : b.repr y ≠ 0 := fun h => hy (b.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hrep
  have hcoord_ne : b.coord i₀ y ≠ 0 := Finsupp.mem_support_iff.mp hi₀
  let φ : (Fin t → K) →ₗ[K] K := (b.coord i₀).comp U.mkQ
  obtain ⟨y₀, rfl⟩ := Submodule.Quotient.mk_surjective U y
  have hφ_ne : φ y₀ ≠ 0 := hcoord_ne
  have hφ_A : ∀ x : σ → K, φ (A x) = 0 := fun x => by
    change (b.coord i₀) (Submodule.Quotient.mk (A x)) = 0
    rw [(Submodule.Quotient.mk_eq_zero U).mpr (LinearMap.mem_range_self A x), map_zero]
  have hlin_zero : (∑ a : Fin t, φ (Pi.single a 1) • w a) = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hAi := hφ_A (Pi.single i 1)
    have hA_eq : A (Pi.single i 1) = ∑ a : Fin t, w a i • Pi.single a (1 : K) := by
      ext a
      simp [A, dotLinMap, Pi.single_apply]
    rw [hA_eq, map_sum] at hAi
    simp only [map_smul, smul_eq_mul] at hAi
    calc (∑ a : Fin t, φ (Pi.single a 1) * w a i)
        = ∑ a : Fin t, w a i * φ (Pi.single a 1) :=
          Finset.sum_congr rfl fun a _ => mul_comm _ _
      _ = 0 := hAi
  have hcoeffs_zero := Fintype.linearIndependent_iff.mp hw (fun a => φ (Pi.single a 1)) hlin_zero
  apply hφ_ne
  have hy₀_eq : y₀ = ∑ a : Fin t, y₀ a • Pi.single a (1 : K) := by
    ext a
    simp [Pi.single_apply]
  conv_lhs => rw [hy₀_eq, map_sum]
  simp [map_smul, hcoeffs_zero]

open Classical in
private theorem card_filter_affine_ne_zero {K : Type u} [Field K] [Fintype K]
    {σ : Type v} [Fintype σ] [DecidableEq σ] {t : ℕ} {A : (σ → K) →ₗ[K] (Fin t → K)}
    (hsurj : Function.Surjective A) (c : Fin t → K) :
    (Finset.univ.filter fun x : σ → K => ∀ a : Fin t, A x a + c a ≠ 0).card *
        (Fintype.card K) ^ t =
      (Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ) := by
  let sec : (Fin t → K) → σ → K := Function.surjInv hsurj
  have hsec (y : Fin t → K) : A (sec y) = y := Function.surjInv_eq hsurj y
  let equivProd : (σ → K) ≃ (Fin t → K) × LinearMap.ker A :=
    { toFun := fun x => (A x, ⟨x - sec (A x), by
        simp only [LinearMap.mem_ker, map_sub, hsec, sub_self]⟩)
      invFun := fun p => sec p.1 + (p.2 : σ → K)
      left_inv := fun x => by simp [add_sub_cancel]
      right_inv := fun p => by
        ext a <;> simp only [map_add, hsec, LinearMap.mem_ker.mp p.2.property, add_zero,
          add_sub_cancel_left] }
  have hcard_total : (Fintype.card K) ^ (Fintype.card σ) =
      (Fintype.card K) ^ t * Fintype.card (LinearMap.ker A) := by
    simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using Fintype.card_congr equivProd
  let goodLinear : Finset (σ → K) := Finset.univ.filter fun x => ∀ a : Fin t, A x a + c a ≠ 0
  let equivGood : {x : σ → K // x ∈ goodLinear} ≃
      (Fin t → Kˣ) × LinearMap.ker A :=
    { toFun := fun x =>
        (fun a => Units.mk0 (A x.val a + c a) ((Finset.mem_filter.mp x.property).2 a),
          ⟨x.val - sec (A x.val), by simp only [LinearMap.mem_ker, map_sub, hsec, sub_self]⟩)
      invFun := fun p =>
        ⟨sec (fun a => (p.1 a : K) - c a) + (p.2 : σ → K), by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩
          simp only [map_add, hsec, LinearMap.mem_ker.mp p.2.property, add_zero, sub_add_cancel]
          exact (p.1 a).ne_zero⟩
      left_inv := fun x => Subtype.ext (by simp [add_sub_cancel])
      right_inv := fun p => by
        refine Prod.ext (funext fun a => Units.ext ?_) (Subtype.ext ?_)
        · simp only [map_add, hsec, LinearMap.mem_ker.mp p.2.property, add_zero, sub_add_cancel,
            Units.val_mk0]
        · ext i
          simp only [map_add, hsec, LinearMap.mem_ker.mp p.2.property, add_zero,
            add_sub_cancel_left] }
  have hgood_card :
      goodLinear.card = (Fintype.card K - 1) ^ t * Fintype.card (LinearMap.ker A) := by
    rw [← Fintype.card_coe goodLinear, Fintype.card_congr equivGood]
    simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_units]
  rw [hgood_card, hcard_total]
  ring

open Classical in
/-- **High-rank vanishing**: a `DepthThreeTerm` of linear rank at least `t` vanishes outside at
most a `(1 - 1 / q) ^ t` fraction of `K ^ σ`. -/
private theorem card_filter_eval_term_ne_zero_le {K : Type u} [Field K] [Fintype K]
    {σ : Type v} [Fintype σ] [DecidableEq σ] (T : DepthThreeTerm K σ) {t : ℕ} (ht : t ≤ T.linRank) :
    ((Finset.univ : Finset (σ → K)).filter (fun x => MvPolynomial.eval x T.polynomial ≠ 0)).card *
        (Fintype.card K) ^ t ≤
      (Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ) := by
  classical
  obtain ⟨b, hmem⟩ := T.exists_basis_coeffs_mem_range
  let e : Fin t ↪ Fin T.linRank := Fin.castLEEmb ht
  let pick (a : Fin t) : Fin T.fanIn := Classical.choose (hmem (e a))
  have hpick (a : Fin t) : T.term.coefficients (pick a) = ((b (e a) : T.linSpace) : σ → K) :=
    Classical.choose_spec (hmem (e a))
  let w : Fin t → σ → K := fun a => T.term.coefficients (pick a)
  let c : Fin t → K := fun a => T.term.constants (pick a)
  have hw_indep : LinearIndependent K w := by
    have hb_indep : LinearIndependent K (fun a : Fin t => ((b (e a) : T.linSpace) : σ → K)) :=
      (b.linearIndependent.comp e e.injective).map' T.linSpace.subtype (Submodule.ker_subtype _)
    simpa [w, hpick] using hb_indep
  have hsub : Finset.univ.filter (fun x : σ → K => MvPolynomial.eval x T.polynomial ≠ 0) ⊆
      Finset.univ.filter (fun x => ∀ a : Fin t, dotLinMap w x a + c a ≠ 0) := by
    intro x hx
    have hx_ne : MvPolynomial.eval x T.polynomial ≠ 0 := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩
    rw [DepthThreeTerm.polynomial, Cslib.Circuits.DepthThree.Term.polynomial] at hx_ne
    simp only [smul_eq_C_mul, map_prod, map_add, map_sum, map_mul, eval_C, eval_X] at hx_ne
    exact Finset.prod_ne_zero_iff.mp hx_ne (pick a) (Finset.mem_univ _)
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans_eq
    (card_filter_affine_ne_zero (surjective_dotLin_of_linearIndependent hw_indep) c)

private theorem exists_aeval_linBasis_eq_polynomial {K : Type u} [Field K]
    {σ : Type v} [Fintype σ] (T : DepthThreeTerm K σ) :
    ∃ (Y : Fin T.linRank → MvPolynomial σ K) (P : MvPolynomial (Fin T.linRank) K),
      (∀ a, (Y a).totalDegree ≤ 1) ∧ MvPolynomial.aeval Y P = T.polynomial := by
  classical
  obtain ⟨b, _⟩ := T.exists_basis_coeffs_mem_range
  let r := T.linRank
  let Y : Fin r → MvPolynomial σ K := fun a =>
    ∑ i : σ, C (((b a : T.linSpace) : σ → K) i) * X i
  let c (j : Fin T.fanIn) : Fin r → K := fun a =>
    (b.repr ⟨T.term.coefficients j, Submodule.subset_span ⟨j, rfl⟩⟩) a
  let P : MvPolynomial (Fin r) K :=
    ∏ j : Fin T.fanIn, ((∑ a : Fin r, C (c j a) * X a) + C (T.term.constants j))
  refine ⟨Y, P, fun a => totalDegree_finsetSum_le fun i _ =>
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add, totalDegree_X]), ?_⟩
  rw [DepthThreeTerm.polynomial, Cslib.Circuits.DepthThree.Term.polynomial]
  simp only [P, smul_eq_C_mul, map_prod, map_add, map_sum, map_mul, aeval_C, aeval_X,
    algebraMap_eq]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hj_vec : T.term.coefficients j =
      ∑ a : Fin r, c j a • ((b a : T.linSpace) : σ → K) := by
    have hcoe := congrArg T.linSpace.subtype
      (b.sum_repr ⟨T.term.coefficients j, Submodule.subset_span ⟨j, rfl⟩⟩)
    rw [map_sum] at hcoe
    simpa [c, map_smul] using hcoe.symm
  have hlin : (∑ a : Fin r, C (c j a) * Y a) = ∑ i : σ, C (T.term.coefficients j i) * X i := by
    simp only [Y, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hci : T.term.coefficients j i = ∑ a : Fin r, c j a * ((b a : T.linSpace) : σ → K) i := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hj_vec i
    simp_rw [← mul_assoc, ← C_mul, ← Finset.sum_mul, ← map_sum, ← hci]
  rw [hlin]

/-- **Low-rank degree reduction**: a `DepthThreeTerm` of linear rank strictly less than `t` agrees
pointwise on `K ^ σ` with a polynomial of total degree at most `(t - 1) * (q - 1)`. -/
private theorem exists_mvPolynomial_totalDegree_le_of_linRank_lt {K : Type u} [Field K] [Fintype K]
    {σ : Type v} [Fintype σ] (T : DepthThreeTerm K σ) {t : ℕ} (ht : T.linRank < t) :
    ∃ Q : MvPolynomial σ K,
      Q.totalDegree ≤ (t - 1) * (Fintype.card K - 1) ∧
      ∀ x : σ → K, MvPolynomial.eval x Q = MvPolynomial.eval x T.polynomial := by
  classical
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  obtain ⟨Y, P, hY_deg, hTP⟩ := T.exists_aeval_linBasis_eq_polynomial
  let Pred : MvPolynomial (Fin T.linRank) K := reducePolyExponents (Fintype.card K) P
  let Q : MvPolynomial σ K := MvPolynomial.aeval Y Pred
  have hQ_deg : Q.totalDegree ≤ (t - 1) * (Fintype.card K - 1) := by
    simp only [Q, Pred, reducePolyExponents, map_sum, aeval_monomial, algebraMap_eq]
    refine totalDegree_finsetSum_le fun d _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hprod_deg : (∏ a : Fin T.linRank, Y a ^ redExp (Fintype.card K) (d a)).totalDegree ≤
        T.linRank * (Fintype.card K - 1) := by
      refine (totalDegree_finsetProd _ _).trans ?_
      calc ∑ a : Fin T.linRank, (Y a ^ redExp (Fintype.card K) (d a)).totalDegree
          ≤ ∑ a : Fin T.linRank, redExp (Fintype.card K) (d a) * (Y a).totalDegree :=
            Finset.sum_le_sum fun a _ => totalDegree_pow _ _
        _ ≤ ∑ _a : Fin T.linRank, (Fintype.card K - 1) * 1 :=
            Finset.sum_le_sum fun a _ => Nat.mul_le_mul (redExp_le hq) (hY_deg a)
        _ = T.linRank * (Fintype.card K - 1) := by simp
    exact hprod_deg.trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨Q, hQ_deg, fun x => ?_⟩
  have hcomp : RingHom.comp (MvPolynomial.eval x) MvPolynomial.C = RingHom.id K := by
    ext a; simp
  have haeval_eval (R : MvPolynomial (Fin T.linRank) K) :
      MvPolynomial.eval x (MvPolynomial.aeval Y R) =
        MvPolynomial.eval (fun a => MvPolynomial.eval x (Y a)) R := by
    rw [MvPolynomial.aeval_def]
    change (MvPolynomial.eval x) (MvPolynomial.eval₂ MvPolynomial.C Y R) = _
    rw [MvPolynomial.hom_eval₂, hcomp]
    rfl
  calc MvPolynomial.eval x Q
      = MvPolynomial.eval (fun a => MvPolynomial.eval x (Y a)) Pred := haeval_eval Pred
    _ = MvPolynomial.eval (fun a => MvPolynomial.eval x (Y a)) P :=
        eval_reducePolyExponents (RingHom.id K) P _
    _ = MvPolynomial.eval x (MvPolynomial.aeval Y P) := (haeval_eval P).symm
    _ = MvPolynomial.eval x T.polynomial := by rw [hTP]

end DepthThreeTerm

namespace DepthThreeCircuit

open Classical in
private theorem card_highRank_badSet_le {K : Type u} [Field K] [Fintype K]
    {σ : Type v} [Fintype σ] (D : DepthThreeCircuit K σ) (t : ℕ) :
    (Finset.univ.filter fun x : σ → K =>
      ∃ T ∈ D.terms.filter (fun T => decide (t ≤ T.linRank)),
        MvPolynomial.eval x T.polynomial ≠ 0).card * (Fintype.card K) ^ t ≤
      D.topFanIn * (Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ) := by
  let highTerms := D.terms.filter (fun T => decide (t ≤ T.linRank))
  let E : Finset (σ → K) :=
    Finset.univ.filter fun x => ∃ T ∈ highTerms, MvPolynomial.eval x T.polynomial ≠ 0
  let termCard (T : DepthThreeTerm K σ) : ℕ :=
    (Finset.univ.filter fun x : σ → K => MvPolynomial.eval x T.polynomial ≠ 0).card
  have hsub : E ⊆ highTerms.toFinset.biUnion
      (fun T => Finset.univ.filter fun x => MvPolynomial.eval x T.polynomial ≠ 0) := by
    intro x hx
    obtain ⟨T, hT, hne⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_biUnion.mpr
      ⟨T, List.mem_toFinset.mpr hT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
  have hle3 : ∑ T ∈ highTerms.toFinset, (termCard T * (Fintype.card K) ^ t) ≤
      highTerms.toFinset.card *
        ((Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ)) := by
    calc ∑ T ∈ highTerms.toFinset, (termCard T * (Fintype.card K) ^ t)
        ≤ ∑ _T ∈ highTerms.toFinset,
            ((Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ)) :=
          Finset.sum_le_sum fun T hT => T.card_filter_eval_term_ne_zero_le
            (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hT)).2)
      _ = highTerms.toFinset.card *
            ((Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ)) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hres : E.card * (Fintype.card K) ^ t ≤
      D.topFanIn * (Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ) :=
    calc E.card * (Fintype.card K) ^ t
        ≤ (∑ T ∈ highTerms.toFinset, termCard T) * (Fintype.card K) ^ t :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ T ∈ highTerms.toFinset, (termCard T * (Fintype.card K) ^ t) := Finset.sum_mul _ _ _
      _ ≤ highTerms.toFinset.card *
            ((Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ)) := hle3
      _ ≤ D.topFanIn * ((Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ)) :=
          Nat.mul_le_mul_right _
            ((List.toFinset_card_le highTerms).trans (List.length_filter_le _ _))
      _ = D.topFanIn * (Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ) := by ring
  simpa [E, highTerms] using hres

open Classical in
private theorem list_sum_split_by_rank {K : Type u} [Field K]
    {σ : Type v} [Fintype σ] (t : ℕ) (pickLow : DepthThreeTerm K σ → MvPolynomial σ K)
    (x : σ → K) (hpick : ∀ T, T.linRank < t →
      MvPolynomial.eval x (pickLow T) = MvPolynomial.eval x T.polynomial)
    (L : List (DepthThreeTerm K σ)) :
    (L.map fun T => MvPolynomial.eval x T.polynomial).sum =
      ((L.filter fun T => decide (T.linRank < t)).map
        fun T => MvPolynomial.eval x (pickLow T)).sum +
      ((L.filter fun T => decide (t ≤ T.linRank)).map
        fun T => MvPolynomial.eval x T.polynomial).sum := by
  induction L with
  | nil => simp
  | cons T rest ih =>
    simp only [List.filter_cons]
    by_cases hlt : T.linRank < t
    · have hle : ¬(t ≤ T.linRank) := by omega
      simp only [List.map_cons, List.sum_cons, decide_eq_true_eq, hlt, hle, ↓reduceIte, ih,
        hpick T hlt]
      abel
    · have hle : t ≤ T.linRank := by omega
      simp only [List.map_cons, List.sum_cons, decide_eq_true_eq, hlt, hle, ↓reduceIte, ih]
      abel

/-- **Finite-field rank-splitting lemma**: for every `DepthThreeCircuit` `D` over `F_q` and any rank
threshold `t`, there exist a bad set `E ⊆ K ^ σ` of size at most
`D.topFanIn * ((q - 1) / q) ^ t * q ^ |σ|` and a polynomial `Q` of total degree at most
`(t - 1) * (q - 1)` agreeing with `D.polynomial` everywhere on `(K ^ σ) \ E`. -/
theorem exists_lowDegree_approx {K : Type u} [Field K] [Fintype K]
    {σ : Type v} [Fintype σ] (D : DepthThreeCircuit K σ) (t : ℕ) :
    ∃ (E : Finset (σ → K)) (Q : MvPolynomial σ K),
      E.card * (Fintype.card K) ^ t ≤
        D.topFanIn * (Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ) ∧
      Q.totalDegree ≤ (t - 1) * (Fintype.card K - 1) ∧
      ∀ x : σ → K, x ∉ E → MvPolynomial.eval x Q = MvPolynomial.eval x D.polynomial := by
  classical
  let highTerms := D.terms.filter (fun T => decide (t ≤ T.linRank))
  let lowTerms := D.terms.filter (fun T => decide (T.linRank < t))
  let E : Finset (σ → K) :=
    Finset.univ.filter fun x => ∃ T ∈ highTerms, MvPolynomial.eval x T.polynomial ≠ 0
  let pickLow (T : DepthThreeTerm K σ) : MvPolynomial σ K :=
    if h : T.linRank < t then
      Classical.choose (T.exists_mvPolynomial_totalDegree_le_of_linRank_lt h)
    else 0
  have hpick_deg (T : DepthThreeTerm K σ) :
      (pickLow T).totalDegree ≤ (t - 1) * (Fintype.card K - 1) := by
    by_cases h : T.linRank < t
    · simp only [pickLow, h, ↓reduceDIte]
      exact (Classical.choose_spec (T.exists_mvPolynomial_totalDegree_le_of_linRank_lt h)).1
    · simp [pickLow, h]
  let Q : MvPolynomial σ K := (lowTerms.map pickLow).sum
  have hQ_deg : Q.totalDegree ≤ (t - 1) * (Fintype.card K - 1) := by
    change (lowTerms.map pickLow).sum.totalDegree ≤ _
    induction lowTerms with
    | nil => simp
    | cons T rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (totalDegree_add _ _).trans (max_le (hpick_deg T) ih)
  refine ⟨E, Q, by convert D.card_highRank_badSet_le t, hQ_deg, fun x hx => ?_⟩
  have hhigh_zero : (highTerms.map fun T => MvPolynomial.eval x T.polynomial).sum = 0 :=
    List.sum_eq_zero fun y hy => by
      obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hy
      by_contra hne
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, T, hT, hne⟩)
  have hpick_eval (T : DepthThreeTerm K σ) (hlt : T.linRank < t) :
      MvPolynomial.eval x (pickLow T) = MvPolynomial.eval x T.polynomial := by
    simp only [pickLow, hlt, ↓reduceDIte]
    exact (Classical.choose_spec (T.exists_mvPolynomial_totalDegree_le_of_linRank_lt hlt)).2 x
  have hsplit := list_sum_split_by_rank t pickLow x hpick_eval D.terms
  simp only [Q, DepthThreeCircuit.polynomial, map_list_sum, List.map_map, Function.comp_def]
  rw [hsplit]
  change _ = _ + (highTerms.map fun T => MvPolynomial.eval x T.polynomial).sum
  rw [hhigh_zero, add_zero]

end DepthThreeCircuit

end FiniteFieldRankSplitting

/-! ### Quadratic extension, Hankel Nullstellensatz dual basis, and degree bound -/

section DualCharacterBasis

open MvPolynomial Set.powersetCard
open scoped MonomialOrder

private theorem exists_non_vieta_pair (K : Type u) [Field K] [Finite K] :
    ∃ b c : K, ∀ r₁ r₂ : K, (-(r₁ + r₂), r₁ * r₂) ≠ (b, c) := by
  classical
  let _inst : Fintype K := Fintype.ofFinite K
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  let f : K × K → K × K := fun p => (-(p.1 + p.2), p.1 * p.2)
  let diag : Finset (K × K) := Finset.univ.filter fun p => p.1 = p.2
  let off : Finset (K × K) := Finset.univ.filter fun p => p.1 ≠ p.2
  have hdiag_le : diag.card ≤ Fintype.card K := by
    have hinj : Set.InjOn Prod.fst (diag : Set (K × K)) := fun p₁ hp₁ p₂ hp₂ hfst => by
      have h₁ := (Finset.mem_filter.mp hp₁).2
      have h₂ := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext hfst (h₁.symm.trans (hfst.trans h₂))
    exact (Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) hinj).trans_eq
      Finset.card_univ
  have hsplit_card : diag.card + off.card = Fintype.card K * Fintype.card K := by
    rw [← Fintype.card_prod, ← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun p : K × K => p.1 = p.2)
  have hoff_card : 2 * (off.image f).card ≤ off.card := by
    have hfib : off.card = ∑ y ∈ off.image f, (off.filter fun p => f p = y).card :=
      Finset.card_eq_sum_card_fiberwise fun p hp => Finset.mem_image_of_mem f hp
    calc 2 * (off.image f).card
        = ∑ _y ∈ off.image f, 2 := by simp [mul_comm]
      _ ≤ ∑ y ∈ off.image f, (off.filter fun p => f p = y).card := by
          refine Finset.sum_le_sum fun y hy => ?_
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
          have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
          have hswap_mem : p.swap ∈ off := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩
          have hswap_eq : f p.swap = f p := by ext <;> simp [f, add_comm, mul_comm]
          have hpair_ne : p ≠ p.swap := fun h => hne (congrArg Prod.fst h)
          calc 2 = ({p, p.swap} : Finset (K × K)).card := (Finset.card_pair hpair_ne).symm
            _ ≤ (off.filter fun r => f r = f p).card := by
                refine Finset.card_le_card fun r hr => ?_
                rcases Finset.mem_insert.mp hr with rfl | hr'
                · exact Finset.mem_filter.mpr ⟨hp, rfl⟩
                · rw [Finset.mem_singleton.mp hr']
                  exact Finset.mem_filter.mpr ⟨hswap_mem, hswap_eq⟩
      _ = off.card := hfib.symm
  have himg_union : Finset.univ.image f ⊆ diag.image f ∪ off.image f := by
    intro y hy
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hy
    by_cases h : p.1 = p.2
    · exact Finset.mem_union_left _
        (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have himg_card_le : (Finset.univ.image f).card ≤ (diag.image f).card + (off.image f).card := by
    finset_card [himg_union]
  have himg_lt : (Finset.univ.image f).card < Fintype.card (K × K) := by
    have hdiag_img : (diag.image f).card ≤ diag.card := Finset.card_image_le
    have h4 : Fintype.card K + Fintype.card K * Fintype.card K <
        2 * (Fintype.card K * Fintype.card K) := by nlinarith
    rw [Fintype.card_prod]
    omega
  obtain ⟨⟨b, c⟩, -, hbc⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by simpa using himg_lt : (Finset.univ.image f).card < (Finset.univ : Finset (K × K)).card)
  exact ⟨b, c, fun r₁ r₂ h => hbc (Finset.mem_image.mpr ⟨(r₁, r₂), Finset.mem_univ _, h⟩)⟩

private theorem irreducible_quadratic_of_no_root {K : Type u} [Field K] (b c : K)
    (hno_root : ∀ r : K,
      (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).eval r ≠ 0) :
    Irreducible (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) := by
  let P : Polynomial K := Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hP_deg_lt : (Polynomial.C b * Polynomial.X + Polynomial.C c : Polynomial K).degree <
      (Polynomial.X ^ 2 : Polynomial K).degree := by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (Polynomial.degree_C_mul_X_le b).trans_lt (by decide)
    · exact Polynomial.degree_C_le.trans_lt (by decide)
  have hP_deg_eq : P.degree = 2 := by
    have hadd : P = Polynomial.X ^ 2 + (Polynomial.C b * Polynomial.X + Polynomial.C c) := by
      simp [P, add_assoc]
    rw [hadd, Polynomial.degree_add_eq_left_of_degree_lt hP_deg_lt, Polynomial.degree_X_pow]
    rfl
  have hP_natDeg : P.natDegree = 2 := Polynomial.natDegree_eq_of_degree_eq_some hP_deg_eq
  have hP_ne : P ≠ 0 := fun h => by simp [h] at hP_deg_eq
  have isUnit_of_deg0 : ∀ {A : Polynomial K}, A ≠ 0 → A.natDegree = 0 → IsUnit A := fun hne h0 => by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc => hne (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]))
  rw [irreducible_iff]
  refine ⟨fun hu => absurd (Polynomial.natDegree_eq_zero_of_isUnit hu ▸ hP_natDeg) (by decide),
    fun A B hAB => ?_⟩
  have hA_ne : A ≠ 0 := fun h => hP_ne (show P = 0 by dsimp only [P]; rw [hAB, h, zero_mul])
  have hB_ne : B ≠ 0 := fun h => hP_ne (show P = 0 by dsimp only [P]; rw [hAB, h, mul_zero])
  have hdeg_sum : A.natDegree + B.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hA_ne hB_ne, ← hAB, hP_natDeg]
  rcases Nat.eq_zero_or_pos A.natDegree with hA0 | hApos
  · exact Or.inl (isUnit_of_deg0 hA_ne hA0)
  · rcases Nat.eq_zero_or_pos B.natDegree with hB0 | hBpos
    · exact Or.inr (isUnit_of_deg0 hB_ne hB0)
    · have hA1 : A.natDegree = 1 := by omega
      have hlc : A.coeff 1 ≠ 0 := by rw [← hA1]; exact Polynomial.leadingCoeff_ne_zero.mpr hA_ne
      have hA_eq : A = Polynomial.C (A.coeff 1) * Polynomial.X + Polynomial.C (A.coeff 0) := by
        ext n
        rcases n with _ | _ | n
        · simp
        · simp
        · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show A.natDegree < n + 2 by omega)]
      let r : K := -(A.coeff 0) * (A.coeff 1)⁻¹
      have hAr :
          (Polynomial.C (A.coeff 1) * Polynomial.X + Polynomial.C (A.coeff 0)).eval r = 0 := by
        dsimp only [r]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        field_simp [hlc]
        ring
      exact absurd (by rw [hAB, Polynomial.eval_mul, hA_eq, hAr, zero_mul]) (hno_root r)

private theorem exists_irreducible_quadratic (K : Type u) [Field K] [Finite K] :
    ∃ b c : K, Irreducible (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) := by
  obtain ⟨b, c, hbc⟩ := exists_non_vieta_pair K
  refine ⟨b, c, irreducible_quadratic_of_no_root b c fun r hr => hbc r (-b - r) ?_⟩
  ext
  · simp
  · simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C] at hr
    linear_combination -hr

private noncomputable def quadCoeffs (K : Type u) [Field K] [Fintype K] : K × K :=
  ⟨Classical.choose (exists_irreducible_quadratic K),
    Classical.choose (Classical.choose_spec (exists_irreducible_quadratic K))⟩

private noncomputable def quadB0 (K : Type u) [Field K] [Fintype K] : K :=
  (quadCoeffs K).1

private noncomputable def quadC0 (K : Type u) [Field K] [Fintype K] : K :=
  (quadCoeffs K).2

private noncomputable def quadPoly (K : Type u) [Field K] [Fintype K] : Polynomial K :=
  Polynomial.X ^ 2 + Polynomial.C (quadB0 K) * Polynomial.X + Polynomial.C (quadC0 K)

private theorem irreducible_quadPoly (K : Type u) [Field K] [Fintype K] :
    Irreducible (quadPoly K) :=
  Classical.choose_spec (Classical.choose_spec (exists_irreducible_quadratic K))

private theorem degree_bc_lt_quadPoly (K : Type u) [Field K] [Fintype K] :
    (Polynomial.C (quadB0 K) * Polynomial.X + Polynomial.C (quadC0 K)).degree <
      (Polynomial.X ^ 2 : Polynomial K).degree := by
  rw [Polynomial.degree_X_pow]
  refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · exact (Polynomial.degree_C_mul_X_le _).trans_lt (by decide)
  · exact (Polynomial.degree_C_le).trans_lt (by decide)

private theorem monic_quadPoly (K : Type u) [Field K] [Fintype K] : (quadPoly K).Monic := by
  have hadd : quadPoly K =
      Polynomial.X ^ 2 + (Polynomial.C (quadB0 K) * Polynomial.X + Polynomial.C (quadC0 K)) := by
    simp [quadPoly, add_assoc]
  rw [hadd]
  exact (Polynomial.monic_X_pow 2).add_of_left (degree_bc_lt_quadPoly K)

private theorem natDegree_quadPoly (K : Type u) [Field K] [Fintype K] :
    (quadPoly K).natDegree = 2 := by
  have hadd : quadPoly K =
      Polynomial.X ^ 2 + (Polynomial.C (quadB0 K) * Polynomial.X + Polynomial.C (quadC0 K)) := by
    simp [quadPoly, add_assoc]
  apply Polynomial.natDegree_eq_of_degree_eq_some
  rw [hadd, Polynomial.degree_add_eq_left_of_degree_lt (degree_bc_lt_quadPoly K),
    Polynomial.degree_X_pow]

/-- The quadratic field extension `K[α] = AdjoinRoot (quadPoly K)` of cardinality `|K| ^ 2`. -/
private noncomputable abbrev QuadExt (K : Type u) [Field K] [Fintype K] : Type u :=
  AdjoinRoot (quadPoly K)

private noncomputable instance instFactIrredQuadPoly (K : Type u) [Field K] [Fintype K] :
    Fact (Irreducible (quadPoly K)) :=
  ⟨irreducible_quadPoly K⟩

private noncomputable def quadEmbed (K : Type u) [Field K] [Fintype K] : K →+* QuadExt K :=
  AdjoinRoot.of (quadPoly K)

private noncomputable def quadAlpha (K : Type u) [Field K] [Fintype K] : QuadExt K :=
  AdjoinRoot.root (quadPoly K)

private theorem quadEmbed_injective (K : Type u) [Field K] [Fintype K] :
    Function.Injective (quadEmbed K) :=
  AdjoinRoot.coe_injective'

private theorem quadAlpha_sq (K : Type u) [Field K] [Fintype K] :
    quadAlpha K ^ 2 = -(quadEmbed K (quadC0 K)) - quadEmbed K (quadB0 K) * quadAlpha K := by
  have h0 : Polynomial.eval₂ (quadEmbed K) (quadAlpha K) (quadPoly K) = 0 :=
    AdjoinRoot.eval₂_root (quadPoly K)
  have h1 :
      quadAlpha K ^ 2 + quadEmbed K (quadB0 K) * quadAlpha K + quadEmbed K (quadC0 K) = 0 := by
    simpa [quadPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C] using h0
  linear_combination h1

private noncomputable def quadPB (K : Type u) [Field K] [Fintype K] :
    PowerBasis K (QuadExt K) :=
  AdjoinRoot.powerBasis' (monic_quadPoly K)

private noncomputable def quadLinEquiv (K : Type u) [Field K] [Fintype K] :
    QuadExt K ≃ₗ[K] (Fin 2 → K) :=
  (quadPB K).basis.equivFun.trans
    (LinearEquiv.piCongrLeft K (fun _ => K) (finCongr (natDegree_quadPoly K)))

private noncomputable instance instFintypeQuadExt (K : Type u) [Field K] [Fintype K] :
    Fintype (QuadExt K) :=
  Fintype.ofEquiv (Fin 2 → K) (quadLinEquiv K).toEquiv.symm

private theorem card_quadExt (K : Type u) [Field K] [Fintype K] :
    Fintype.card (QuadExt K) = Fintype.card K ^ 2 := by
  rw [Fintype.card_congr (quadLinEquiv K).toEquiv, Fintype.card_fun, Fintype.card_fin]

private noncomputable def quadCoord0 (K : Type u) [Field K] [Fintype K] : QuadExt K →ₗ[K] K :=
  (LinearMap.proj 0).comp (quadLinEquiv K).toLinearMap

private noncomputable def quadCoord1 (K : Type u) [Field K] [Fintype K] : QuadExt K →ₗ[K] K :=
  (LinearMap.proj 1).comp (quadLinEquiv K).toLinearMap

private theorem quadPB_basis_zero (K : Type u) [Field K] [Fintype K] :
    (quadPB K).basis
      ((finCongr (natDegree_quadPoly K) : Fin (quadPB K).dim ≃ Fin 2).symm 0) = 1 := by
  rw [(quadPB K).basis_eq_pow]
  have hval :
      ((finCongr (natDegree_quadPoly K) : Fin (quadPB K).dim ≃ Fin 2).symm 0 : ℕ) = 0 := rfl
  rw [hval, pow_zero]

private theorem quadPB_basis_one (K : Type u) [Field K] [Fintype K] :
    (quadPB K).basis
      ((finCongr (natDegree_quadPoly K) : Fin (quadPB K).dim ≃ Fin 2).symm 1) =
      quadAlpha K := by
  rw [(quadPB K).basis_eq_pow]
  have hval :
      ((finCongr (natDegree_quadPoly K) : Fin (quadPB K).dim ≃ Fin 2).symm 1 : ℕ) = 1 := rfl
  rw [hval, pow_one]
  rfl

private theorem quad_decomp (K : Type u) [Field K] [Fintype K] (z : QuadExt K) :
    z = quadEmbed K (quadCoord0 K z) + quadAlpha K * quadEmbed K (quadCoord1 K z) := by
  let pb := quadPB K
  let e : Fin pb.dim ≃ Fin 2 := finCongr (natDegree_quadPoly K)
  have hsum' : z = pb.basis.repr z (e.symm 0) • pb.basis (e.symm 0) +
      pb.basis.repr z (e.symm 1) • pb.basis (e.symm 1) := by
    have heq := ((Fintype.sum_equiv e.symm
      (fun j : Fin 2 => pb.basis.repr z (e.symm j) • pb.basis (e.symm j))
      (fun i : Fin pb.dim => pb.basis.repr z i • pb.basis i)
      (fun _ => rfl)).trans (pb.basis.sum_repr z)).symm
    rw [Fin.sum_univ_two] at heq
    exact heq
  have hc0 : quadCoord0 K z = pb.basis.repr z (e.symm 0) := rfl
  have hc1 : quadCoord1 K z = pb.basis.repr z (e.symm 1) := rfl
  rw [hc0, hc1]
  conv_lhs => rw [hsum']
  dsimp only [pb, e]
  rw [quadPB_basis_zero K, quadPB_basis_one K, Algebra.smul_def, Algebra.smul_def, mul_one,
    mul_comm (quadAlpha K)]
  rfl

private theorem quad_coord_pair (K : Type u) [Field K] [Fintype K] (a b : K) :
    quadCoord0 K (quadEmbed K a + quadAlpha K * quadEmbed K b) = a ∧
      quadCoord1 K (quadEmbed K a + quadAlpha K * quadEmbed K b) = b := by
  let pb := quadPB K
  let e : Fin pb.dim ≃ Fin 2 := finCongr (natDegree_quadPoly K)
  have hz : quadEmbed K a + quadAlpha K * quadEmbed K b =
      a • pb.basis (e.symm 0) + b • pb.basis (e.symm 1) := by
    dsimp only [pb, e]
    rw [quadPB_basis_zero K, quadPB_basis_one K, Algebra.smul_def, Algebra.smul_def, mul_one,
      mul_comm (quadAlpha K)]
    rfl
  have hrepr : pb.basis.repr (quadEmbed K a + quadAlpha K * quadEmbed K b) =
      a • Finsupp.single (e.symm 0) 1 + b • Finsupp.single (e.symm 1) 1 := by
    rw [hz, map_add, map_smul, map_smul, pb.basis.repr_self, pb.basis.repr_self]
  have hlin (v : QuadExt K) (i : Fin 2) : quadLinEquiv K v i = pb.basis.repr v (e.symm i) := rfl
  constructor
  · change quadLinEquiv K (quadEmbed K a + quadAlpha K * quadEmbed K b) 0 = a
    rw [hlin, hrepr]
    simp
  · change quadLinEquiv K (quadEmbed K a + quadAlpha K * quadEmbed K b) 1 = b
    rw [hlin, hrepr]
    simp

/-! #### Cauchy–Binet Hankel Nullstellensatz and dual character basis -/

private theorem finset_sum_finsupp_apply {α ι : Type*} (S : Finset α)
    (g : α → ι →₀ ℕ) (i : ι) : (∑ a ∈ S, g a) i = ∑ a ∈ S, g a i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

private noncomputable def hankelMatLeft (K : Type u) [Field K] [Fintype K]
    (aL : Fin (Fintype.card K) → QuadExt K) (k : ℕ) :
    Matrix (Fin k) (Fin (Fintype.card K)) (MvPolynomial (Fin (Fintype.card K)) (QuadExt K)) :=
  Matrix.of fun i s => C (aL s ^ (i : ℕ)) * X s

private noncomputable def hankelMatRight (K : Type u) [Field K] [Fintype K]
    (aL : Fin (Fintype.card K) → QuadExt K) (k : ℕ) :
    Matrix (Fin (Fintype.card K)) (Fin k) (MvPolynomial (Fin (Fintype.card K)) (QuadExt K)) :=
  Matrix.of fun s j => C (aL s ^ (j : ℕ))

private noncomputable def hankelDetPoly (K : Type u) [Field K] [Fintype K]
    (aL : Fin (Fintype.card K) → QuadExt K) (k : ℕ) :
    MvPolynomial (Fin (Fintype.card K)) (QuadExt K) :=
  (hankelMatLeft K aL k * hankelMatRight K aL k).det

private noncomputable def subsetMonom {q k : ℕ} (s : Set.powersetCard (Fin q) k) : Fin q →₀ ℕ :=
  ∑ a : Fin k, Finsupp.single ((ofFinEmbEquiv.symm s) a) 1

private theorem subsetMonom_apply {q k : ℕ} (s : Set.powersetCard (Fin q) k) (j : Fin q) :
    subsetMonom s j = if j ∈ s.val then 1 else 0 := by
  classical
  change (∑ a : Fin k, Finsupp.single ((ofFinEmbEquiv.symm s) a) 1) j = _
  rw [finset_sum_finsupp_apply]
  let emb := ofFinEmbEquiv.symm s
  by_cases hj : j ∈ s.val
  · have hmem : j ∈ Set.range emb := (mem_range_ofFinEmbEquiv_symm_iff_mem s j).mpr hj
    obtain ⟨a₀, ha₀⟩ := hmem
    have hite : (if j ∈ s.val then (1 : ℕ) else 0) = 1 := by simp [hj]
    rw [hite,
      Finset.sum_eq_single a₀ (fun a _ ha => by
        simp only [Finsupp.single_apply, ite_eq_right_iff]
        intro h
        exact absurd (emb.injective (h.trans ha₀.symm)) ha)
        (fun h => absurd (Finset.mem_univ a₀) h)]
    simp [emb, ha₀]
  · have hite : (if j ∈ s.val then (1 : ℕ) else 0) = 0 := by simp [hj]
    rw [hite]
    refine Finset.sum_eq_zero fun a _ => ?_
    simp only [Finsupp.single_apply, ite_eq_right_iff]
    intro h
    exact absurd ((mem_range_ofFinEmbEquiv_symm_iff_mem s j).mp ⟨a, h⟩) hj

private theorem subsetMonom_degree {q k : ℕ} (s : Set.powersetCard (Fin q) k) :
    (subsetMonom s).degree = k := by
  simp only [subsetMonom, map_sum, Finsupp.degree_single]
  simp

private noncomputable def prefixSubset {q k : ℕ} (hk : k ≤ q) : Set.powersetCard (Fin q) k :=
  ofFinEmbEquiv ⟨Fin.castLEEmb hk, fun {a b} => by
    simp only [Fin.castLEEmb_apply, Fin.le_def, Fin.val_castLE]⟩

private theorem mem_prefixSubset_iff {q k : ℕ} (hk : k ≤ q) (j : Fin q) :
    j ∈ (prefixSubset hk).val ↔ (j : ℕ) < k := by
  change j ∈ prefixSubset hk ↔ _
  rw [prefixSubset, mem_ofFinEmbEquiv_iff_mem_range]
  simp only [Set.mem_range, RelEmbedding.coe_mk, Fin.castLEEmb_apply]
  constructor
  · rintro ⟨a, rfl⟩
    exact a.isLt
  · intro hj
    exact ⟨⟨j, hj⟩, rfl⟩

private theorem subsetMonom_lex_lt_prefix {q k : ℕ} (hk : k ≤ q)
    {s : Set.powersetCard (Fin q) k} (hs : s ≠ prefixSubset hk) :
    subsetMonom s ≺[MonomialOrder.lex] subsetMonom (prefixSubset hk) := by
  classical
  have hset_ne : s.val ≠ (prefixSubset hk).val := fun h => hs (Subtype.ext h)
  have hnot_sub : ¬((prefixSubset hk).val ⊆ s.val) := fun hsub =>
    hset_ne (Finset.eq_of_subset_of_card_le hsub (by simp)).symm
  have hne : ((prefixSubset hk).val \ s.val).Nonempty := Finset.sdiff_nonempty.mpr hnot_sub
  let j₀ : Fin q := ((prefixSubset hk).val \ s.val).min' hne
  have hj₀_mem := Finset.min'_mem _ hne
  have hj₀_lt : (j₀ : ℕ) < k := (mem_prefixSubset_iff hk j₀).mp (Finset.mem_sdiff.mp hj₀_mem).1
  have hj₀_not_s : j₀ ∉ s.val := (Finset.mem_sdiff.mp hj₀_mem).2
  rw [MonomialOrder.lex_lt_iff]
  refine ⟨j₀, fun i hi => ?_, ?_⟩
  · have hi_lt : (i : ℕ) < k := lt_trans hi hj₀_lt
    have hi_pre : i ∈ (prefixSubset hk).val := (mem_prefixSubset_iff hk i).mpr hi_lt
    have hi_not_diff : i ∉ (prefixSubset hk).val \ s.val := fun h =>
      not_le_of_gt hi (Finset.min'_le _ i h)
    have hi_s : i ∈ s.val := by
      by_contra hns
      exact hi_not_diff (Finset.mem_sdiff.mpr ⟨hi_pre, hns⟩)
    simp [subsetMonom_apply, hi_s, hi_pre]
  · have hj₀_pre : j₀ ∈ (prefixSubset hk).val := (mem_prefixSubset_iff hk j₀).mpr hj₀_lt
    simp [subsetMonom_apply, hj₀_not_s, hj₀_pre]

private theorem hankelDetPoly_eq_sum (K : Type u) [Field K] [Fintype K]
    (aL : Fin (Fintype.card K) → QuadExt K) (k : ℕ) :
    hankelDetPoly K aL k = ∑ s : Set.powersetCard (Fin (Fintype.card K)) k,
      monomial (subsetMonom s)
        ((Matrix.vandermonde (fun a : Fin k => aL ((ofFinEmbEquiv.symm s) a))).det ^ 2) := by
  classical
  rw [hankelDetPoly, Matrix.det_mul_eq_sum_powersetCard]
  refine Finset.sum_congr rfl fun s _ => ?_
  let emb := ofFinEmbEquiv.symm s
  let v : Fin k → QuadExt K := fun a => aL (emb a)
  let V : Matrix (Fin k) (Fin k) (QuadExt K) := Matrix.vandermonde v
  have hW : (hankelMatRight K aL k).submatrix emb id = V.map C := by
    ext a j
    simp [hankelMatRight, V, Matrix.vandermonde_apply, v]
  have hM : (hankelMatLeft K aL k).submatrix id emb =
      Vᵀ.map C * Matrix.diagonal (fun a => X (emb a)) := by
    ext i a
    simp only [Matrix.submatrix_apply, hankelMatLeft, Matrix.of_apply, id_eq, Matrix.mul_apply,
      Matrix.map_apply, Matrix.transpose_apply, V, Matrix.vandermonde_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ a) h)]
    simp [v]
  have hVdet : (V.map (C : QuadExt K →+* MvPolynomial (Fin (Fintype.card K)) (QuadExt K))).det =
      C V.det :=
    (RingHom.map_det (C : QuadExt K →+* MvPolynomial (Fin (Fintype.card K)) (QuadExt K)) V).symm
  have hVt : Vᵀ.map (C : QuadExt K →+* MvPolynomial (Fin (Fintype.card K)) (QuadExt K)) =
      (V.map C)ᵀ := rfl
  rw [hM, hW, Matrix.det_mul, Matrix.det_diagonal, hVt, Matrix.det_transpose, hVdet]
  have hprod : (∏ a : Fin k, (X (emb a) : MvPolynomial (Fin (Fintype.card K)) (QuadExt K))) =
      monomial (subsetMonom s) 1 := by
    simp only [subsetMonom]
    have hgen : ∀ S : Finset (Fin k),
        (∏ a ∈ S, (X (emb a) : MvPolynomial (Fin (Fintype.card K)) (QuadExt K))) =
          monomial (∑ a ∈ S, Finsupp.single (emb a) 1) 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert a T ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
        change monomial (Finsupp.single (emb a) 1) (1 : QuadExt K) *
            monomial (∑ b ∈ T, Finsupp.single (emb b) 1) 1 = _
        rw [MvPolynomial.monomial_mul_monomial, one_mul]
    exact hgen Finset.univ
  rw [hprod]
  calc (C V.det * monomial (subsetMonom s) 1) * C V.det
      = C (V.det * V.det) * monomial (subsetMonom s) 1 := by rw [map_mul]; ring
    _ = monomial (subsetMonom s) (V.det ^ 2) := by
        rw [C_mul_monomial, mul_one, sq]

private theorem hankelDetPoly_lex_degree_leadingCoeff (K : Type u) [Field K] [Fintype K]
    {aL : Fin (Fintype.card K) → QuadExt K} (haL_inj : Function.Injective aL)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card K) :
    MonomialOrder.lex.degree (hankelDetPoly K aL k) = subsetMonom (prefixSubset hk) ∧
      MonomialOrder.lex.leadingCoeff (hankelDetPoly K aL k) ≠ 0 := by
  classical
  let m : MonomialOrder (Fin (Fintype.card K)) := MonomialOrder.lex
  let s₀ := prefixSubset hk
  let term : Set.powersetCard (Fin (Fintype.card K)) k →
      MvPolynomial (Fin (Fintype.card K)) (QuadExt K) := fun s =>
    monomial (subsetMonom s)
      ((Matrix.vandermonde (fun a : Fin k => aL ((ofFinEmbEquiv.symm s) a))).det ^ 2)
  have hH_eq : hankelDetPoly K aL k = term s₀ + ∑ s ∈ Finset.univ.erase s₀, term s := by
    rw [hankelDetPoly_eq_sum]
    exact (Finset.add_sum_erase Finset.univ term (Finset.mem_univ s₀)).symm
  have hcoeff0 :
      (Matrix.vandermonde (fun a : Fin k => aL ((ofFinEmbEquiv.symm s₀) a))).det ^ 2 ≠ 0 := by
    apply pow_ne_zero 2
    rw [Matrix.det_vandermonde_ne_zero_iff]
    exact haL_inj.comp (ofFinEmbEquiv.symm s₀).injective
  have hm_t0_deg : m.degree (term s₀) = subsetMonom s₀ := by
    dsimp only [term]
    rw [MonomialOrder.degree_monomial, ite_eq_right_iff]
    exact fun h => absurd h hcoeff0
  have hm_t0_lc : m.leadingCoeff (term s₀) =
      (Matrix.vandermonde (fun a : Fin k => aL ((ofFinEmbEquiv.symm s₀) a))).det ^ 2 := by
    simp [MonomialOrder.leadingCoeff, hm_t0_deg, term]
  have hrest_lt : m.degree (∑ s ∈ Finset.univ.erase s₀, term s) ≺[m] m.degree (term s₀) := by
    rw [hm_t0_deg]
    have hne0 : m.toSyn (subsetMonom s₀) ≠ ⊥ := by
      intro hbot
      have h0 : subsetMonom s₀ = 0 := m.toSyn.injective (hbot.trans (map_zero m.toSyn).symm)
      have hdeg := congrArg Finsupp.degree h0
      rw [subsetMonom_degree, map_zero] at hdeg
      omega
    have hsup : (Finset.univ.erase s₀).sup (fun s => m.toSyn (m.degree (term s))) <
        m.toSyn (subsetMonom s₀) := by
      rw [Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr hne0)]
      intro s hs
      have hne : s ≠ s₀ := (Finset.mem_erase.mp hs).1
      have hmono := MonomialOrder.degree_monomial_le (m := m) (d := subsetMonom s)
        ((Matrix.vandermonde (fun a : Fin k => aL ((ofFinEmbEquiv.symm s) a))).det ^ 2)
      exact lt_of_le_of_lt hmono (subsetMonom_lex_lt_prefix hk hne)
    exact lt_of_le_of_lt m.degree_sum_le hsup
  rw [hH_eq, MonomialOrder.degree_add_of_lt hrest_lt, MonomialOrder.leadingCoeff_add_of_lt hrest_lt]
  exact ⟨hm_t0_deg, hm_t0_lc ▸ hcoeff0⟩

private theorem hankelDetPoly_totalDegree_le (K : Type u) [Field K] [Fintype K]
    (aL : Fin (Fintype.card K) → QuadExt K) (k : ℕ) :
    (hankelDetPoly K aL k).totalDegree ≤ k := by
  rw [hankelDetPoly_eq_sum]
  refine totalDegree_finsetSum_le fun s _ => (totalDegree_monomial_le _ _).trans_eq ?_
  exact subsetMonom_degree s

private theorem hankelProd_coeff_totalDegree (K : Type u) [Field K] [Fintype K]
    {aL : Fin (Fintype.card K) → QuadExt K} (haL_inj : Function.Injective aL) :
    let q := Fintype.card K
    let I := Finset.Icc 1 (q - 1)
    let Hprod : MvPolynomial (Fin q) (QuadExt K) := ∏ k ∈ I, hankelDetPoly K aL k
    let d_tot : Fin q →₀ ℕ :=
      ∑ k ∈ I, if hk : k ≤ q then subsetMonom (prefixSubset hk) else 0
    Hprod.coeff d_tot ≠ 0 ∧ Hprod.totalDegree = d_tot.degree := by
  classical
  let q := Fintype.card K
  let m : MonomialOrder (Fin q) := MonomialOrder.lex
  let Hk : ℕ → MvPolynomial (Fin q) (QuadExt K) := fun k => hankelDetPoly K aL k
  let I := Finset.Icc 1 (q - 1)
  let Hprod : MvPolynomial (Fin q) (QuadExt K) := ∏ k ∈ I, Hk k
  have hnz_div : ∀ k ∈ I, m.leadingCoeff (Hk k) ∈ nonZeroDivisors (QuadExt K) := fun k hk => by
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    exact mem_nonZeroDivisors_of_ne_zero
      (hankelDetPoly_lex_degree_leadingCoeff K haL_inj hk1 (by omega)).2
  let d_fn (k : ℕ) : Fin q →₀ ℕ := if hk : k ≤ q then subsetMonom (prefixSubset hk) else 0
  let d_tot : Fin q →₀ ℕ := ∑ k ∈ I, d_fn k
  have hdeg_prod : m.degree Hprod = d_tot := by
    rw [MonomialOrder.degree_prod_of_mem_nonZeroDivisors hnz_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    simpa [d_fn, Hk, m, show k ≤ q by omega] using
      (hankelDetPoly_lex_degree_leadingCoeff K haL_inj hk1 (by omega)).1
  have hcoeff_prod : Hprod.coeff d_tot ≠ 0 := by
    rw [← hdeg_prod]
    change m.leadingCoeff Hprod ≠ 0
    rw [MonomialOrder.leadingCoeff_prod_of_mem_nonZeroDivisors hnz_div]
    exact Finset.prod_ne_zero_iff.mpr fun k hk =>
      (hankelDetPoly_lex_degree_leadingCoeff K haL_inj (Finset.mem_Icc.mp hk).1
        (by have := (Finset.mem_Icc.mp hk).2; omega)).2
  refine ⟨hcoeff_prod, le_antisymm ?_
    (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff_prod))⟩
  calc Hprod.totalDegree
      ≤ ∑ k ∈ I, (Hk k).totalDegree := MvPolynomial.totalDegree_finsetProd I Hk
    _ ≤ ∑ k ∈ I, k := Finset.sum_le_sum fun k _ => hankelDetPoly_totalDegree_le K aL k
    _ = d_tot.degree := by
        simp only [d_tot, map_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp [d_fn, show k ≤ q by have := (Finset.mem_Icc.mp hk).2; omega, subsetMonom_degree]

private theorem exists_hankel_unit_weights (K : Type u) [Field K] [Fintype K]
    (eK : Fin (Fintype.card K) ≃ K) :
    ∃ ψ : Fin (Fintype.card K) → QuadExt K,
      (∀ s, ψ s ≠ 0) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card K - 1 →
        ((hankelMatLeft K (fun s => quadEmbed K (eK s)) k *
          hankelMatRight K (fun s => quadEmbed K (eK s)) k).map
            (MvPolynomial.eval ψ)).det ≠ 0 := by
  classical
  let q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  let aL : Fin q → QuadExt K := fun s => quadEmbed K (eK s)
  have haL_inj : Function.Injective aL := (quadEmbed_injective K).comp eK.injective
  let I := Finset.Icc 1 (q - 1)
  let Hprod : MvPolynomial (Fin q) (QuadExt K) := ∏ k ∈ I, hankelDetPoly K aL k
  let d_fn (k : ℕ) : Fin q →₀ ℕ := if hk : k ≤ q then subsetMonom (prefixSubset hk) else 0
  let d_tot : Fin q →₀ ℕ := ∑ k ∈ I, d_fn k
  obtain ⟨hcoeff_prod, hdeg_eq⟩ := hankelProd_coeff_totalDegree K haL_inj
  let S : Fin q → Finset (QuadExt K) := fun _ => Finset.univ.erase 0
  have hdtot_lt (s : Fin q) : d_tot s < #(S s) := by
    have hS_card : #(S s) = q * q - 1 := by
      simp [S, Finset.card_erase_of_mem (Finset.mem_univ (0 : QuadExt K)), card_quadExt, q, sq]
    have hle1 : d_tot s ≤ q - 1 := calc
      d_tot s = ∑ k ∈ I, d_fn k s := finset_sum_finsupp_apply I d_fn s
      _ ≤ ∑ _k ∈ I, 1 := Finset.sum_le_sum fun k hk => by
          have hk_le : k ≤ q := by have := (Finset.mem_Icc.mp hk).2; omega
          simp only [d_fn, hk_le, ↓reduceDIte, subsetMonom_apply]
          split_ifs <;> omega
      _ = q - 1 := by simp [I, Nat.card_Icc]
    have hq_sq : 2 * q ≤ q * q := Nat.mul_le_mul_right q hq
    omega
  obtain ⟨ψ, hψS, hψ_ne⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero
    Hprod d_tot hcoeff_prod hdeg_eq S hdtot_lt
  refine ⟨ψ, fun s => (Finset.mem_erase.mp (hψS s)).1, fun k hk1 hk2 => ?_⟩
  have hdet_ne := Finset.prod_ne_zero_iff.mp
    (by simpa [Hprod, map_prod] using hψ_ne) k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)
  change (MvPolynomial.eval ψ) (hankelDetPoly K aL k) ≠ 0 at hdet_ne
  rwa [hankelDetPoly, RingHom.map_det] at hdet_ne

private theorem sum_pow_card_sub_one {K : Type u} [Field K] [Fintype K] :
    (∑ a : K, a ^ (Fintype.card K - 1)) = -1 := by
  classical
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hne : Fintype.card K - 1 ≠ 0 := by omega
  have hsub : (Finset.univ \ {(0 : K)}).card = Fintype.card K - 1 := by
    simp [Finset.card_sdiff]
  calc (∑ a : K, a ^ (Fintype.card K - 1))
      = ∑ a ∈ Finset.univ \ {(0 : K)}, a ^ (Fintype.card K - 1) := by
        rw [← Finset.sum_sdiff ({0} : Finset K).subset_univ, Finset.sum_singleton,
          zero_pow hne, add_zero]
    _ = ∑ a ∈ Finset.univ \ {(0 : K)}, (1 : K) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have hne_a : a ≠ 0 := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp ha).2
        exact FiniteField.pow_card_sub_one_eq_one a hne_a
    _ = (Fintype.card K - 1 : K) := by
        rw [Finset.sum_const, hsub, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]
    _ = -1 := by
        rw [FiniteField.cast_card_eq_zero, zero_sub]

private theorem sum_pow_eq_neg_one_iff_eq {K : Type u} [Field K] [Fintype K]
    {i m : ℕ} (hi : i ≤ Fintype.card K - 1) (hm : m < Fintype.card K - 1) :
    (∑ a : K, a ^ (i + m)) = if i + m = Fintype.card K - 1 then -1 else 0 := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  by_cases hlt : i + m < Fintype.card K - 1
  · have hne : i + m ≠ Fintype.card K - 1 := by omega
    simp [hne, FiniteField.sum_pow_lt_card_sub_one K _ hlt]
  · by_cases heq : i + m = Fintype.card K - 1
    · simp [heq, sum_pow_card_sub_one]
    · have hgt : Fintype.card K - 1 < i + m := by omega
      have hsub : i + m - (Fintype.card K - 1) < Fintype.card K - 1 := by omega
      have hsplit : ∀ a : K, a ^ (i + m) = a ^ (i + m - (Fintype.card K - 1)) := fun a => by
        by_cases ha : a = 0
        · subst ha
          rw [zero_pow (by omega), zero_pow (by omega)]
        · have h1 := FiniteField.pow_card_sub_one_eq_one a ha
          have hpow : i + m = (Fintype.card K - 1) + (i + m - (Fintype.card K - 1)) := by omega
          conv_lhs => rw [hpow, pow_add, h1, one_mul]
      simp_rw [hsplit]
      simp [heq, FiniteField.sum_pow_lt_card_sub_one K _ hsub]

private theorem monic_X_pow_sub_sum {R : Type*} [CommRing R] [Nontrivial R] {k : ℕ}
    (u : Fin k → R) :
    (Polynomial.X ^ k - ∑ j : Fin k, Polynomial.C (u j) * Polynomial.X ^ (j : ℕ)).Monic ∧
      (Polynomial.X ^ k - ∑ j : Fin k, Polynomial.C (u j) * Polynomial.X ^ (j : ℕ)).natDegree =
        k := by
  have hdeg_sum_aux : ∀ s : Finset (Fin k),
      (∑ j ∈ s, Polynomial.C (u j) * Polynomial.X ^ (j : ℕ)).degree < (k : WithBot ℕ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ih)
      exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr j.isLt)
  have hdeg_sum : (∑ j : Fin k, Polynomial.C (u j) * Polynomial.X ^ (j : ℕ)).degree <
      (Polynomial.X ^ k : Polynomial R).degree := by
    rw [Polynomial.degree_X_pow]
    exact hdeg_sum_aux Finset.univ
  refine ⟨(Polynomial.monic_X_pow k).sub_of_left hdeg_sum, ?_⟩
  apply Polynomial.natDegree_eq_of_degree_eq_some
  rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg_sum, Polynomial.degree_X_pow]

private theorem eval_finset_sum_poly {R : Type*} [CommRing R] {α : Type*}
    (s : Finset α) (f : α → Polynomial R) (r : R) :
    (∑ x ∈ s, f x).eval r = ∑ x ∈ s, (f x).eval r :=
  map_sum (Polynomial.evalRingHom r) f s

private theorem lagrange_interp_quad_spec (K : Type u) [Field K] [Fintype K]
    (v : K → QuadExt K) :
    let H : Polynomial (QuadExt K) :=
      ∑ a₀ : K, Polynomial.C (v a₀) *
        (1 - (Polynomial.X - Polynomial.C (quadEmbed K a₀)) ^ (Fintype.card K - 1))
    H.natDegree ≤ Fintype.card K - 1 ∧ ∀ a : K, H.eval (quadEmbed K a) = v a := by
  classical
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun a₀ _ => ?_, fun a => ?_⟩
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans ?_)
    simp only [Polynomial.natDegree_one, Nat.zero_max]
    exact Polynomial.natDegree_pow_le.trans (by rw [Polynomial.natDegree_X_sub_C, mul_one])
  · rw [eval_finset_sum_poly]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_eq_single a]
    · simp [zero_pow (show Fintype.card K - 1 ≠ 0 by omega)]
    · intro a₀ _ ha₀
      have hne : a - a₀ ≠ 0 := sub_ne_zero.mpr ha₀.symm
      have hpow : (quadEmbed K a - quadEmbed K a₀) ^ (Fintype.card K - 1) = 1 := by
        rw [← map_sub, ← map_pow, FiniteField.pow_card_sub_one_eq_one _ hne, map_one]
      rw [hpow, sub_self, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ a) h

private theorem natDegree_le_of_vanishing_moments (K : Type u) [Field K] [Fintype K]
    {k : ℕ} (H : Polynomial (QuadExt K)) (hdeg : H.natDegree ≤ Fintype.card K - 1)
    (hmoments : ∀ m : ℕ, m < k → ∑ a : K, H.eval (quadEmbed K a) * (quadEmbed K a) ^ m = 0) :
    H.natDegree ≤ Fintype.card K - 1 - k := by
  let q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd => ?_
  by_cases hdq : q - 1 < d
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hdq)
  · let m := q - 1 - d
    have hm_lt_k : m < k := by omega
    have hm_lt_q : m < q - 1 := by omega
    have hexp : (∑ a : K, H.eval (quadEmbed K a) * (quadEmbed K a) ^ m) = -H.coeff d := by
      simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ i ∈ Finset.range (H.natDegree + 1),
          (∑ a : K, (H.coeff i * (quadEmbed K a) ^ i) * (quadEmbed K a) ^ m) =
            if i = d then -H.coeff d else 0 := by
        intro i hi
        have hi_le : i ≤ q - 1 := by have := Finset.mem_range.mp hi; omega
        simp_rw [mul_assoc, ← pow_add, ← Finset.mul_sum]
        have hpow_a : (∑ a : K, (quadEmbed K a) ^ (i + m)) =
            quadEmbed K (∑ a : K, a ^ (i + m)) := by simp [map_sum, map_pow]
        rw [hpow_a, sum_pow_eq_neg_one_iff_eq hi_le hm_lt_q]
        by_cases hid : i = d
        · have him : i + m = Fintype.card K - 1 := by omega
          have hite : (if i + m = Fintype.card K - 1 then (-1 : K) else 0) = -1 := by simp [him]
          rw [hite, hid, map_neg, map_one, mul_neg, mul_one]
          simp
        · have him : i + m ≠ Fintype.card K - 1 := by omega
          have hite : (if i + m = Fintype.card K - 1 then (-1 : K) else 0) = 0 := by simp [him]
          rw [hite, map_zero, mul_zero]
          simp [hid]
      rw [Finset.sum_congr rfl hterm]
      by_cases hmem : d ∈ Finset.range (H.natDegree + 1)
      · simp [hmem]
      · have hd_gt : H.natDegree < d := Nat.lt_of_not_le fun hle =>
          hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hd_gt]
    rw [hmoments m hm_lt_k] at hexp
    exact neg_eq_zero.mp hexp.symm

private theorem hankel_weighted_moment_eq_zero (K : Type u) [Field K] [Fintype K]
    (eK : Fin (Fintype.card K) ≃ K) (ψ : Fin (Fintype.card K) → QuadExt K)
    {k m : ℕ} (hm : m < k)
    (hdet : ((hankelMatLeft K (fun s => quadEmbed K (eK s)) k *
      hankelMatRight K (fun s => quadEmbed K (eK s)) k).map (MvPolynomial.eval ψ)).det ≠ 0) :
    let aL : Fin (Fintype.card K) → QuadExt K := fun s => quadEmbed K (eK s)
    let Hk := (hankelMatLeft K aL k * hankelMatRight K aL k).map (MvPolynomial.eval ψ)
    let u := Hk⁻¹ *ᵥ fun r : Fin k => ∑ s, ψ s * aL s ^ ((r : ℕ) + k)
    let B : Polynomial (QuadExt K) :=
      Polynomial.X ^ k - ∑ j : Fin k, Polynomial.C (u j) * Polynomial.X ^ (j : ℕ)
    ∑ a : K, ψ (eK.symm a) * B.eval (quadEmbed K a) * (quadEmbed K a) ^ m = 0 := by
  let aL : Fin (Fintype.card K) → QuadExt K := fun s => quadEmbed K (eK s)
  let Hk := (hankelMatLeft K aL k * hankelMatRight K aL k).map (MvPolynomial.eval ψ)
  let rhs : Fin k → QuadExt K := fun r => ∑ s, ψ s * aL s ^ ((r : ℕ) + k)
  let u := Hk⁻¹ *ᵥ rhs
  let B : Polynomial (QuadExt K) :=
    Polynomial.X ^ k - ∑ j : Fin k, Polynomial.C (u j) * Polynomial.X ^ (j : ℕ)
  let m' : Fin k := ⟨m, hm⟩
  have hHu : (Hk *ᵥ u) m' = rhs m' := by
    rw [show u = Hk⁻¹ *ᵥ rhs from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv Hk (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have hsum_eq : (∑ a : K, ψ (eK.symm a) * B.eval (quadEmbed K a) * (quadEmbed K a) ^ m) =
      rhs m' - (Hk *ᵥ u) m' := by
    rw [← Fintype.sum_equiv eK (fun s => ψ s * B.eval (aL s) * aL s ^ m)
      (fun a => ψ (eK.symm a) * B.eval (quadEmbed K a) * (quadEmbed K a) ^ m)
      (fun s => by simp [aL])]
    have hB_eval (s : Fin (Fintype.card K)) :
        B.eval (aL s) = aL s ^ k - ∑ j : Fin k, u j * aL s ^ (j : ℕ) := by
      dsimp only [B]
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, eval_finset_sum_poly]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by simp
    simp_rw [hB_eval]
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun s _ => by rw [mul_assoc, ← pow_add, add_comm k m]
    · rw [Finset.sum_comm]
      simp only [Matrix.mulVec, dotProduct, Hk, Matrix.map_apply, Matrix.mul_apply,
        hankelMatLeft, hankelMatRight, Matrix.of_apply, map_sum, map_mul, eval_C, eval_X]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by simp only [m']; ring
  exact hsum_eq.trans (by rw [hHu, sub_self])

/-- **Hankel–Nullstellensatz dual basis theorem** ([GrigorievKarpinski1998],
[GrigorievRazborov2000]): over any finite field `K` (`|K| = q`), there exist a unit character
weight `φ : K → (QuadExt K)ˣ` and monic polynomials `b k : Polynomial (QuadExt K)` of
degree `k` together with dual remainder polynomials `h k : Polynomial (QuadExt K)` of degree
at most `q - 1 - k` (`k < q`) satisfying `(b k).eval (quadEmbed K a) = (φ a : QuadExt K) *
(h k).eval (quadEmbed K a)` for all `a ∈ K`. -/
private theorem exists_dual_character_basis (K : Type u) [Field K] [Fintype K] :
    ∃ (φ : K → (QuadExt K)ˣ)
      (b h : Fin (Fintype.card K) → Polynomial (QuadExt K)),
      (∀ k, (b k).Monic ∧ (b k).natDegree = (k : ℕ)) ∧
      (∀ k, (h k).natDegree ≤ Fintype.card K - 1 - (k : ℕ)) ∧
      ∀ k a, (b k).eval (quadEmbed K a) = (φ a : QuadExt K) * (h k).eval (quadEmbed K a) := by
  classical
  let q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  let eK : Fin q ≃ K := (Fintype.equivFin K).symm
  obtain ⟨ψ, hψ_ne, hψ_hankel⟩ := exists_hankel_unit_weights K eK
  let φ : K → (QuadExt K)ˣ := fun a => (Units.mk0 (ψ (eK.symm a)) (hψ_ne _))⁻¹
  have hφψ (a : K) : (φ a : QuadExt K) * ψ (eK.symm a) = 1 := by
    simp only [φ, Units.val_inv_eq_inv_val, Units.val_mk0]
    exact inv_mul_cancel₀ (hψ_ne _)
  let aL : Fin q → QuadExt K := fun s => quadEmbed K (eK s)
  let mkU (k : Fin q) : Fin k → QuadExt K :=
    ((hankelMatLeft K aL k * hankelMatRight K aL k).map (MvPolynomial.eval ψ))⁻¹ *ᵥ
      fun m => ∑ s : Fin q, ψ s * aL s ^ ((m : ℕ) + (k : ℕ))
  let mkB (k : Fin q) : Polynomial (QuadExt K) :=
    if (k : ℕ) = 0 then 1
    else Polynomial.X ^ (k : ℕ) - ∑ j : Fin k, Polynomial.C (mkU k j) * Polynomial.X ^ (j : ℕ)
  let mkH (k : Fin q) : Polynomial (QuadExt K) :=
    ∑ a₀ : K, Polynomial.C (ψ (eK.symm a₀) * (mkB k).eval (quadEmbed K a₀)) *
      (1 - (Polynomial.X - Polynomial.C (quadEmbed K a₀)) ^ (q - 1))
  have hspec (k : Fin q) := lagrange_interp_quad_spec K fun a₀ =>
    ψ (eK.symm a₀) * (mkB k).eval (quadEmbed K a₀)
  have hmkH_eval (k : Fin q) (a : K) :
      (mkH k).eval (quadEmbed K a) = ψ (eK.symm a) * (mkB k).eval (quadEmbed K a) :=
    (hspec k).2 a
  refine ⟨φ, mkB, mkH, fun k => ?_, fun k => ?_, fun k a => ?_⟩
  · by_cases hk : (k : ℕ) = 0
    · simp [mkB, hk, Polynomial.monic_one]
    · simp only [mkB, hk, ite_false]
      exact monic_X_pow_sub_sum (mkU k)
  · refine natDegree_le_of_vanishing_moments K (mkH k) (hspec k).1 fun m hm => ?_
    have hk0 : (k : ℕ) ≠ 0 := by omega
    simp_rw [hmkH_eval k]
    have hB : mkB k = Polynomial.X ^ (k : ℕ) -
        ∑ j : Fin k, Polynomial.C (mkU k j) * Polynomial.X ^ (j : ℕ) :=
      ite_eq_right_iff.mpr fun hk => absurd hk hk0
    rw [hB]
    exact hankel_weighted_moment_eq_zero K eK ψ hm (hψ_hankel k (by omega) (by omega))
  · rw [hmkH_eval k a, ← mul_assoc, hφψ a, one_mul]

private theorem dualCharData (K : Type u) [Field K] [Fintype K] :
    ∃ (φ : K → (QuadExt K)ˣ)
      (b h : Fin (Fintype.card K) → Polynomial (QuadExt K)),
      (∀ k, (b k).Monic ∧ (b k).natDegree = (k : ℕ)) ∧
      (∀ k, (h k).natDegree ≤ Fintype.card K - 1 - (k : ℕ)) ∧
      ∀ k a, (b k).eval (quadEmbed K a) = (φ a : QuadExt K) * (h k).eval (quadEmbed K a) :=
  exists_dual_character_basis K

/-- Canonical unit character weight `φ : K → (QuadExt K)ˣ` realizing the Grigoriev–Karpinski /
Grigoriev–Razborov Hankel dual basis over `QuadExt K`. -/
private noncomputable def dualChar (K : Type u) [Field K] [Fintype K] : K → (QuadExt K)ˣ :=
  Classical.choose (dualCharData K)

private noncomputable def dualBasisB (K : Type u) [Field K] [Fintype K] :
    Fin (Fintype.card K) → Polynomial (QuadExt K) :=
  Classical.choose (Classical.choose_spec (dualCharData K))

private noncomputable def dualBasisH (K : Type u) [Field K] [Fintype K] :
    Fin (Fintype.card K) → Polynomial (QuadExt K) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (dualCharData K)))

private theorem dualBasisB_monic_natDegree (K : Type u) [Field K] [Fintype K]
    (k : Fin (Fintype.card K)) :
    (dualBasisB K k).Monic ∧ (dualBasisB K k).natDegree = (k : ℕ) :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (dualCharData K)))).1 k

private theorem dualBasisH_natDegree_le (K : Type u) [Field K] [Fintype K]
    (k : Fin (Fintype.card K)) :
    (dualBasisH K k).natDegree ≤ Fintype.card K - 1 - (k : ℕ) :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (dualCharData K)))).2.1 k

private theorem dualBasis_eval (K : Type u) [Field K] [Fintype K]
    (k : Fin (Fintype.card K)) (a : K) :
    (dualBasisB K k).eval (quadEmbed K a) =
      (dualChar K a : QuadExt K) * (dualBasisH K k).eval (quadEmbed K a) :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (dualCharData K)))).2.2 k a

private theorem linearIndependent_poly_eval_of_monic_natDegree {R : Type*} [CommRing R]
    {q : ℕ} (b : Fin q → Polynomial R) (hb : ∀ k : Fin q, (b k).Monic ∧ (b k).natDegree = k)
    (c : Fin q → R) (hc : ∑ k : Fin q, c k • b k = 0) : ∀ k : Fin q, c k = 0 := by
  classical
  by_contra hne
  push Not at hne
  let S : Finset (Fin q) := Finset.univ.filter fun k => c k ≠ 0
  have hSne : S.Nonempty := by
    obtain ⟨k, hk⟩ := hne
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let k₀ := S.max' hSne
  have hk₀_mem := Finset.max'_mem S hSne
  have hc_k₀ : c k₀ ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2
  have hcoeff : (∑ k : Fin q, c k • b k).coeff (k₀ : ℕ) = c k₀ := by
    have hcoeff_sum : ∀ S : Finset (Fin q),
        (∑ k ∈ S, c k • b k).coeff (k₀ : ℕ) = ∑ k ∈ S, (c k • b k).coeff (k₀ : ℕ) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert k S hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk, Polynomial.coeff_add, ih]
    rw [hcoeff_sum Finset.univ, Finset.sum_eq_single k₀]
    · rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, ← (hb k₀).2, Polynomial.coeff_natDegree,
        (hb k₀).1.leadingCoeff, mul_one]
    · intro k _ hkne
      by_cases hck : c k = 0
      · simp [hck]
      · have hle : k ≤ k₀ := Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck⟩)
        have hlt : (k : ℕ) < (k₀ : ℕ) := lt_of_le_of_ne hle (Fin.val_ne_of_ne hkne)
        rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(hb k).2]; exact hlt), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ k₀) h
  rw [hc, Polynomial.coeff_zero] at hcoeff
  exact hc_k₀ hcoeff.symm

private theorem evalTail_eq_zero_of_tensor_sum_eq_zero (K : Type u) [Field K] [Fintype K]
    {m : ℕ} (c : (Fin (m + 1) → Fin (Fintype.card K)) → QuadExt K)
    (hc : (∑ d : Fin (m + 1) → Fin (Fintype.card K),
      c d • fun y : Fin (m + 1) → K =>
        ∏ i : Fin (m + 1), (dualBasisB K (d i)).eval (quadEmbed K (y i))) = 0)
    (yTail : Fin m → K) (k : Fin (Fintype.card K)) :
    (∑ d' : Fin m → Fin (Fintype.card K), c (Fin.cons k d') *
      ∏ i : Fin m, (dualBasisB K (d' i)).eval (quadEmbed K (yTail i))) = 0 := by
  classical
  let q := Fintype.card K
  let evalTail (j : Fin q) : QuadExt K :=
    ∑ d' : Fin m → Fin q, c (Fin.cons j d') *
      ∏ i : Fin m, (dualBasisB K (d' i)).eval (quadEmbed K (yTail i))
  let P : Polynomial (QuadExt K) := ∑ j : Fin q, evalTail j • dualBasisB K j
  have hP_deg : P.natDegree ≤ q - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (Polynomial.natDegree_smul_le _ _).trans ?_
    rw [(dualBasisB_monic_natDegree K j).2]
    omega
  have hP_roots : ∀ y₀ : K, P.eval (quadEmbed K y₀) = 0 := by
    intro y₀
    let y : Fin (m + 1) → K := Fin.cons y₀ yTail
    have hy := congrFun hc y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hy
    let F : (Fin (m + 1) → Fin q) → QuadExt K := fun d =>
      c d * ∏ i : Fin (m + 1), (dualBasisB K (d i)).eval (quadEmbed K (y i))
    let Gp : Fin q × (Fin m → Fin q) → QuadExt K := fun p =>
      c (Fin.cons p.1 p.2) * ((dualBasisB K p.1).eval (quadEmbed K y₀) *
        ∏ i : Fin m, (dualBasisB K (p.2 i)).eval (quadEmbed K (yTail i)))
    have hy' : (∑ p : Fin q × (Fin m → Fin q), Gp p) = 0 :=
      (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => Fin q)) Gp F fun p => by
        change Gp p = F (Fin.cons p.1 p.2)
        dsimp only [Gp, F, y]
        rw [Fin.prod_univ_succ]
        simp).trans hy
    rw [Fintype.sum_prod_type] at hy'
    have hP_eval : P.eval (quadEmbed K y₀) =
        ∑ j : Fin q, evalTail j * (dualBasisB K j).eval (quadEmbed K y₀) := by
      dsimp only [P]
      rw [eval_finset_sum_poly]
      simp only [Polynomial.eval_smul, smul_eq_mul]
    rw [hP_eval]
    convert hy' using 1
    simp only [evalTail, Finset.sum_mul, Gp]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d' _ => by ring
  have hP_zero : P = 0 := by
    by_contra hPne
    have hinj : (Finset.univ : Finset K).image (quadEmbed K) ⊆ P.roots.toFinset := by
      intro z hz
      obtain ⟨y₀, -, rfl⟩ := Finset.mem_image.mp hz
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr (hP_roots y₀))
    have hcard1 : q ≤ P.roots.toFinset.card := by
      have := Finset.card_image_of_injective Finset.univ (quadEmbed_injective K)
      simpa [q, this] using Finset.card_le_card hinj
    have hcard2 : P.roots.toFinset.card ≤ q - 1 :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg)
    have hq : 2 ≤ q := Fintype.one_lt_card
    omega
  exact linearIndependent_poly_eval_of_monic_natDegree (dualBasisB K)
    (dualBasisB_monic_natDegree K) evalTail hP_zero k

private theorem linearIndependent_tensor_dualBasis (K : Type u) [Field K] [Fintype K] (m : ℕ) :
    LinearIndependent (QuadExt K)
      (fun (d : Fin m → Fin (Fintype.card K)) (y : Fin m → K) =>
        ∏ i : Fin m, (dualBasisB K (d i)).eval (quadEmbed K (y i))) := by
  classical
  induction m with
  | zero =>
    rw [Fintype.linearIndependent_iff]
    intro c hc d
    have h0 := congrFun hc Fin.elim0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fin.prod_univ_zero, mul_one] at h0
    rw [Finset.sum_eq_single d (fun d' _ hd' => absurd (Subsingleton.elim d' d) hd')
      (fun h => absurd (Finset.mem_univ d) h)] at h0
    exact h0
  | succ m ih =>
    rw [Fintype.linearIndependent_iff]
    intro c hc d
    have hcoeff_cons := Fintype.linearIndependent_iff.mp ih (fun d' => c (Fin.cons (d 0) d'))
      (funext fun yTail => by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          evalTail_eq_zero_of_tensor_sum_eq_zero K c hc yTail (d 0)) (Fin.tail d)
    simpa [Fin.cons_self_tail] using hcoeff_cons

private theorem lowDegree_eval_mem_monomSpan (K : Type u) [Field K] [Fintype K]
    {m D : ℕ} (G : Finset (Fin m → K)) (P : MvPolynomial (Fin m) (QuadExt K))
    (hPdeg : 2 * P.totalDegree ≤ (Fintype.card K - 1) * m + 2 * D) :
    (fun y : G => MvPolynomial.eval (fun i => quadEmbed K (y.val i)) P) ∈
      Submodule.span (QuadExt K) (Set.range fun d :
        Finset.univ.filter (fun d : Fin m → Fin (Fintype.card K) =>
          2 * (∑ i : Fin m, (d i : ℕ)) ≤ (Fintype.card K - 1) * m + 2 * D) =>
        fun y : G => ∏ i : Fin m, quadEmbed K (y.val i) ^ (d.val i : ℕ)) := by
  classical
  let q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  let redMap : (Fin m →₀ ℕ) → (Fin m →₀ ℕ) := Finsupp.mapRange (redExp q) (redExp_zero q)
  have hfun_eq : (fun y : G => MvPolynomial.eval (fun i => quadEmbed K (y.val i)) P) =
      ∑ e ∈ P.support, P.coeff e •
        fun y : G => ∏ i : Fin m, quadEmbed K (y.val i) ^ (redMap e i) := by
    ext y
    rw [← eval_reducePolyExponents (quadEmbed K) P y.val]
    simp only [reducePolyExponents, map_sum, eval_monomial, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun e _ => by rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hfun_eq]
  refine Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ ?_
  have he_deg : e.degree ≤ P.totalDegree := MvPolynomial.le_totalDegree he
  have hred_lt (i : Fin m) : redMap e i < q := by
    have := redExp_le (n := e i) (show 1 < q by omega)
    simp only [redMap, Finsupp.mapRange_apply]
    omega
  let d : Fin m → Fin q := fun i => ⟨redMap e i, hred_lt i⟩
  have hd_mem : d ∈ Finset.univ.filter (fun d : Fin m → Fin q =>
      2 * (∑ i : Fin m, (d i : ℕ)) ≤ (q - 1) * m + 2 * D) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hsum_le : ∑ i : Fin m, (d i : ℕ) ≤ e.degree := by
      rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
      refine Finset.sum_le_sum fun i _ => ?_
      simpa [d, redMap, Finsupp.mapRange_apply] using redExp_le_self q (e i)
    dsimp only [q] at hPdeg ⊢
    omega
  exact Submodule.subset_span ⟨⟨d, hd_mem⟩, rfl⟩

private theorem tensorB_mem_monomSpan (K : Type u) [Field K] [Fintype K]
    {m D : ℕ} (G : Finset (Fin m → K)) (Q : MvPolynomial (Fin m) (QuadExt K))
    (hQ_deg : Q.totalDegree ≤ D)
    (hQ_eq : ∀ y ∈ G, (∏ i : Fin m, (dualChar K (y i) : QuadExt K)) =
      MvPolynomial.eval (fun i => quadEmbed K (y i)) Q)
    (d : Fin m → Fin (Fintype.card K)) :
    (fun y : G => ∏ i : Fin m, (dualBasisB K (d i)).eval (quadEmbed K (y.val i))) ∈
      Submodule.span (QuadExt K) (Set.range fun d :
        Finset.univ.filter (fun d : Fin m → Fin (Fintype.card K) =>
          2 * (∑ i : Fin m, (d i : ℕ)) ≤ (Fintype.card K - 1) * m + 2 * D) =>
        fun y : G => ∏ i : Fin m, quadEmbed K (y.val i) ^ (d.val i : ℕ)) := by
  classical
  let q := Fintype.card K
  let polyOf (i : Fin m) (p : Polynomial (QuadExt K)) : MvPolynomial (Fin m) (QuadExt K) :=
    ∑ j ∈ Finset.range (p.natDegree + 1), C (p.coeff j) * X i ^ j
  have hpolyOf_eval (i : Fin m) (p : Polynomial (QuadExt K)) (y : Fin m → K) :
      MvPolynomial.eval (fun j => quadEmbed K (y j)) (polyOf i p) = p.eval (quadEmbed K (y i)) := by
    simp [polyOf, Polynomial.eval_eq_sum_range, map_sum, map_mul, map_pow, eval_C, eval_X]
  have hpolyOf_deg (i : Fin m) (p : Polynomial (QuadExt K)) :
      (polyOf i p).totalDegree ≤ p.natDegree := by
    refine totalDegree_finsetSum_le fun j hj => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_pow _ _).trans ?_
    rw [totalDegree_X, mul_one]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hlow : 2 * (∑ i : Fin m, (d i : ℕ)) ≤ (q - 1) * m
  · let Pb := ∏ i : Fin m, polyOf i (dualBasisB K (d i))
    have hPb_deg : 2 * Pb.totalDegree ≤ (q - 1) * m + 2 * D := by
      have h1 : Pb.totalDegree ≤ ∑ i : Fin m, (d i : ℕ) :=
        (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ =>
          (hpolyOf_deg i _).trans_eq (dualBasisB_monic_natDegree K (d i)).2)
      omega
    have hPb_eq : (fun y : G => ∏ i : Fin m, (dualBasisB K (d i)).eval (quadEmbed K (y.val i))) =
        (fun y : G => MvPolynomial.eval (fun i => quadEmbed K (y.val i)) Pb) := by
      ext y; simp [Pb, map_prod, hpolyOf_eval]
    rw [hPb_eq]
    exact lowDegree_eval_mem_monomSpan K G Pb hPb_deg
  · let Ph := Q * ∏ i : Fin m, polyOf i (dualBasisH K (d i))
    have hPh_deg : 2 * Ph.totalDegree ≤ (q - 1) * m + 2 * D := by
      have hprod : (∏ i : Fin m, polyOf i (dualBasisH K (d i))).totalDegree ≤
          ∑ i : Fin m, (q - 1 - (d i : ℕ)) :=
        (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ =>
          (hpolyOf_deg i _).trans (dualBasisH_natDegree_le K (d i)))
      have hsum_le : (∑ i : Fin m, (q - 1 - (d i : ℕ))) + (∑ i : Fin m, (d i : ℕ)) =
          (q - 1) * m := by
        rw [← Finset.sum_add_distrib]
        calc ∑ i : Fin m, (q - 1 - (d i : ℕ) + (d i : ℕ))
            = ∑ _i : Fin m, (q - 1) :=
              Finset.sum_congr rfl fun i _ => by have := (d i).isLt; omega
          _ = (q - 1) * m := by simp [mul_comm]
      have h1 : Ph.totalDegree ≤
          Q.totalDegree + (∏ i : Fin m, polyOf i (dualBasisH K (d i))).totalDegree :=
        totalDegree_mul Q (∏ i : Fin m, polyOf i (dualBasisH K (d i)))
      omega
    have hPh_eq : (fun y : G => ∏ i : Fin m, (dualBasisB K (d i)).eval (quadEmbed K (y.val i))) =
        (fun y : G => MvPolynomial.eval (fun i => quadEmbed K (y.val i)) Ph) := by
      ext y
      simp only [Ph, map_mul, ← hQ_eq y.val y.property, map_prod, hpolyOf_eval,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => dualBasis_eval K (d i) (y.val i)
    rw [hPh_eq]
    exact lowDegree_eval_mem_monomSpan K G Ph hPh_deg

private theorem card_le_of_span_range_eq_top {L ι α : Type*} [Field L] [Fintype ι] [Fintype α]
    (v : ι → α → L) (hspan : Submodule.span L (Set.range v) = ⊤) :
    Fintype.card α ≤ Fintype.card ι := by
  let T : (ι → L) →ₗ[L] (α → L) :=
    { toFun := fun c y => ∑ i : ι, c i * v i y
      map_add' := fun c₁ c₂ => funext fun y => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => funext fun y => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }
  have hT_surj : Function.Surjective T := fun f => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp (hspan ▸ Submodule.mem_top)
    exact ⟨c, funext fun y => by simpa [T] using congrFun hc y⟩
  simpa [Module.finrank_fintype_fun_eq_card] using
    LinearMap.finrank_le_finrank_of_surjective hT_surj

/-- **Tensor dual-basis span & polynomial degree-weighted bound**: on any subset `G ⊆ K ^ m`
where `y ↦ ∏ i, (dualChar K (y i) : QuadExt K)` agrees with a polynomial `Q : MvPolynomial (Fin m)
(QuadExt K)` of `totalDegree ≤ D`, the cardinality `G.card` is bounded above by the number of
`q`-ary exponent tuples `d : Fin m → Fin q` satisfying
`2 * ∑ i, (d i : ℕ) ≤ (q - 1) * m + 2 * D`. -/
private theorem card_good_le_bounded_degree_monoms (K : Type u) [Field K] [Fintype K]
    (m D : ℕ) (G : Finset (Fin m → K)) (Q : MvPolynomial (Fin m) (QuadExt K))
    (hQ_deg : Q.totalDegree ≤ D)
    (hQ_eq : ∀ y ∈ G, (∏ i : Fin m, (dualChar K (y i) : QuadExt K)) =
      MvPolynomial.eval (fun i => quadEmbed K (y i)) Q) :
    G.card ≤ (Finset.univ.filter fun d : Fin m → Fin (Fintype.card K) =>
      2 * (∑ i : Fin m, (d i : ℕ)) ≤ (Fintype.card K - 1) * m + 2 * D).card := by
  classical
  let q := Fintype.card K
  let L := QuadExt K
  let goodMonoms : Finset (Fin m → Fin q) := Finset.univ.filter fun d =>
    2 * (∑ i : Fin m, (d i : ℕ)) ≤ (q - 1) * m + 2 * D
  let monomVec (d : goodMonoms) (y : G) : L :=
    ∏ i : Fin m, quadEmbed K (y.val i) ^ (d.val i : ℕ)
  have hV_top : Submodule.span L (Set.range monomVec) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    let tensorB : (Fin m → Fin q) → (Fin m → K) → L := fun d y =>
      ∏ i : Fin m, (dualBasisB K (d i)).eval (quadEmbed K (y i))
    have hspan_top : Submodule.span L (Set.range tensorB) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card (linearIndependent_tensor_dualBasis K m)]
      simp [Module.finrank_fintype_fun_eq_card]
    let fext : (Fin m → K) → L := fun y => if hy : y ∈ G then f ⟨y, hy⟩ else 0
    obtain ⟨coeffF, hcoeffF⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp
      (hspan_top ▸ Submodule.mem_top : fext ∈ Submodule.span L (Set.range tensorB))
    have hf_eq : f = ∑ d : Fin m → Fin q, coeffF d • (fun y : G => tensorB d y.val) := by
      ext y
      simpa [fext, y.property] using (congrFun hcoeffF y.val).symm
    rw [hf_eq]
    exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _
      (tensorB_mem_monomSpan K G Q hQ_deg hQ_eq d)
  simpa [Fintype.card_coe] using card_le_of_span_range_eq_top monomVec hV_top

end DualCharacterBasis

/-! ### Fourth-moment Paley–Zygmund tail bound on `q`-ary cubes -/

section PaleyZygmundTail

private def centeredWeight (q : ℕ) (a : Fin q) : ℤ :=
  2 * (a : ℤ) - ((q : ℤ) - 1)

private def finRevEquiv (q : ℕ) : Fin q ≃ Fin q where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv a := Fin.ext (by simp)
  right_inv a := Fin.ext (by simp)

private theorem centeredWeight_rev {q : ℕ} (a : Fin q) :
    centeredWeight q (Fin.rev a) = -centeredWeight q a := by
  have hlt := a.isLt
  simp only [centeredWeight, Fin.val_rev]
  omega

private theorem three_mul_sum_range_centered_sq (n : ℕ) :
    3 * ∑ a ∈ Finset.range n, (2 * (a : ℤ) + 1 - (n : ℤ)) ^ 2 =
      (n : ℤ) * ((n : ℤ) ^ 2 - 1) := by
  have hzero : ∀ k : ℕ, ∑ a ∈ Finset.range k, (2 * (a : ℤ) + 1 - (k : ℤ)) = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_range_succ]
      push_cast
      have hs : ∀ a ∈ Finset.range k,
          (2 * (a : ℤ) + 1 - ((k : ℤ) + 1)) = (2 * (a : ℤ) + 1 - (k : ℤ)) - 1 := fun a _ => by
        ring
      rw [Finset.sum_congr rfl hs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, ihk]
      ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hshift : ∀ a ∈ Finset.range n,
        (2 * (a : ℤ) + 1 - ((n : ℤ) + 1)) ^ 2 =
          (2 * (a : ℤ) + 1 - (n : ℤ)) ^ 2 - 2 * (2 * (a : ℤ) + 1 - (n : ℤ)) + 1 := fun a _ => by
      ring
    rw [Finset.sum_congr rfl hshift, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hzero n]
    linear_combination ih

private theorem three_mul_sum_centeredWeight_sq (q : ℕ) :
    3 * ∑ a : Fin q, (centeredWeight q a) ^ 2 = (q : ℤ) * ((q : ℤ) ^ 2 - 1) := by
  let f : ℕ → ℤ := fun a => (2 * (a : ℤ) + 1 - (q : ℤ)) ^ 2
  have hcongr : ∀ a : Fin q, (centeredWeight q a) ^ 2 = f a := fun a => by
    dsimp only [centeredWeight, f]
    ring
  simp_rw [hcongr]
  rw [Fin.sum_univ_eq_sum_range f q]
  exact three_mul_sum_range_centered_sq q

private def blockSum (q B : ℕ) (u : Fin B → Fin q) : ℤ :=
  ∑ j : Fin B, centeredWeight q (u j)

private theorem blockSum_rev (q B : ℕ) (u : Fin B → Fin q) :
    blockSum q B (fun j => Fin.rev (u j)) = -blockSum q B u := by
  simp only [blockSum, centeredWeight_rev, Finset.sum_neg_distrib]

private theorem sum_blockSum_eq_zero (q B : ℕ) :
    ∑ u : Fin B → Fin q, blockSum q B u = 0 := by
  let revMap : (Fin B → Fin q) ≃ (Fin B → Fin q) :=
    Equiv.piCongrRight (fun _ => finRevEquiv q)
  have h := Fintype.sum_equiv revMap (fun u => blockSum q B (revMap u))
    (fun u => blockSum q B u) (fun _ => rfl)
  have hrev : ∀ u : Fin B → Fin q, blockSum q B (revMap u) = -blockSum q B u := fun u =>
    blockSum_rev q B u
  simp_rw [hrev, Finset.sum_neg_distrib] at h
  omega

private theorem sum_blockSum_cube_eq_zero (q B : ℕ) :
    ∑ u : Fin B → Fin q, (blockSum q B u) ^ 3 = 0 := by
  let revMap : (Fin B → Fin q) ≃ (Fin B → Fin q) :=
    Equiv.piCongrRight (fun _ => finRevEquiv q)
  have h := Fintype.sum_equiv revMap (fun u => (blockSum q B (revMap u)) ^ 3)
    (fun u => (blockSum q B u) ^ 3) (fun _ => rfl)
  have hrev : ∀ u : Fin B → Fin q, (blockSum q B (revMap u)) ^ 3 = -(blockSum q B u) ^ 3 :=
    fun u => by
      have hr : blockSum q B (revMap u) = -blockSum q B u := blockSum_rev q B u
      rw [hr]
      ring
  simp_rw [hrev, Finset.sum_neg_distrib] at h
  omega

private theorem sum_blockSum_cons_eq (q B : ℕ) (f : ℤ → ℤ) :
    (∑ u : Fin (B + 1) → Fin q, f (blockSum q (B + 1) u)) =
      ∑ a : Fin q, ∑ v : Fin B → Fin q, f (centeredWeight q a + blockSum q B v) := by
  have heq : ∀ p : Fin q × (Fin B → Fin q),
      f (centeredWeight q p.1 + blockSum q B p.2) =
        f (blockSum q (B + 1) ((Fin.consEquiv (fun _ : Fin (B + 1) => Fin q)) p)) := by
    intro p
    congr 1
    change centeredWeight q p.1 + blockSum q B p.2 =
      blockSum q (B + 1) (Fin.cons (α := fun _ => Fin q) p.1 p.2)
    simp only [blockSum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (B + 1) => Fin q))
    (fun p : Fin q × (Fin B → Fin q) => f (centeredWeight q p.1 + blockSum q B p.2))
    (fun u : Fin (B + 1) → Fin q => f (blockSum q (B + 1) u)) heq, Fintype.sum_prod_type]

private theorem q_mul_sum_blockSum_sq (q B : ℕ) :
    (q : ℤ) * ∑ u : Fin B → Fin q, (blockSum q B u) ^ 2 =
      (B : ℤ) * (q : ℤ) ^ B * ∑ a : Fin q, (centeredWeight q a) ^ 2 := by
  let M₂ : ℤ := ∑ a : Fin q, (centeredWeight q a) ^ 2
  induction B with
  | zero => simp [blockSum]
  | succ B ih =>
    rw [sum_blockSum_cons_eq q B (fun z => z ^ 2)]
    have hsplit : ∑ a : Fin q, ∑ v : Fin B → Fin q, (centeredWeight q a + blockSum q B v) ^ 2 =
        (q : ℤ) ^ B * M₂ + (q : ℤ) * ∑ v : Fin B → Fin q, (blockSum q B v) ^ 2 := by
      have hexp : ∀ a : Fin q,
          (∑ v : Fin B → Fin q, (centeredWeight q a + blockSum q B v) ^ 2) =
            (q : ℤ) ^ B * (centeredWeight q a) ^ 2 + ∑ v : Fin B → Fin q, (blockSum q B v) ^ 2 := by
        intro a
        have he1 : ∑ v : Fin B → Fin q, (centeredWeight q a + blockSum q B v) ^ 2 =
            ∑ v : Fin B → Fin q, ((centeredWeight q a) ^ 2 +
              2 * centeredWeight q a * blockSum q B v + (blockSum q B v) ^ 2) :=
          Finset.sum_congr rfl fun v _ => by ring
        rw [he1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
          ← Finset.mul_sum, sum_blockSum_eq_zero, mul_zero, add_zero]
        simp
      rw [Finset.sum_congr rfl (fun a _ => hexp a), Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsplit, mul_add, ih]
    push_cast
    ring

private theorem sum_blockSum_cons_pow_four (q B : ℕ) :
    ∑ u : Fin (B + 1) → Fin q, (blockSum q (B + 1) u) ^ 4 =
      (q : ℤ) ^ B * (∑ a : Fin q, (centeredWeight q a) ^ 4) +
        6 * (∑ a : Fin q, (centeredWeight q a) ^ 2) *
          (∑ v : Fin B → Fin q, (blockSum q B v) ^ 2) +
        (q : ℤ) * ∑ v : Fin B → Fin q, (blockSum q B v) ^ 4 := by
  rw [sum_blockSum_cons_eq q B (fun z => z ^ 4)]
  have hexp : ∀ a : Fin q,
      (∑ v : Fin B → Fin q, (centeredWeight q a + blockSum q B v) ^ 4) =
        (q : ℤ) ^ B * (centeredWeight q a) ^ 4 +
          6 * (centeredWeight q a) ^ 2 * ∑ v : Fin B → Fin q, (blockSum q B v) ^ 2 +
          ∑ v : Fin B → Fin q, (blockSum q B v) ^ 4 := by
    intro a
    have he1 : ∑ v : Fin B → Fin q, (centeredWeight q a + blockSum q B v) ^ 4 =
        ∑ v : Fin B → Fin q, ((centeredWeight q a) ^ 4 +
          4 * (centeredWeight q a) ^ 3 * blockSum q B v +
          6 * (centeredWeight q a) ^ 2 * (blockSum q B v) ^ 2 +
          4 * centeredWeight q a * (blockSum q B v) ^ 3 +
          (blockSum q B v) ^ 4) :=
      Finset.sum_congr rfl fun v _ => by ring
    rw [he1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_blockSum_eq_zero, sum_blockSum_cube_eq_zero, mul_zero, mul_zero,
      add_zero, add_zero]
    simp
  rw [Finset.sum_congr rfl (fun a _ => hexp a), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  simp_rw [← Finset.mul_sum]

private theorem q_sq_mul_sum_blockSum_pow_four_le (q B : ℕ) :
    (q : ℤ) ^ 2 * ∑ u : Fin B → Fin q, (blockSum q B u) ^ 4 ≤
      ((B : ℤ) * (q : ℤ) + 3 * (B : ℤ) ^ 2) * (q : ℤ) ^ B *
        (∑ a : Fin q, (centeredWeight q a) ^ 2) ^ 2 := by
  let M₂ : ℤ := ∑ a : Fin q, (centeredWeight q a) ^ 2
  let M₄ : ℤ := ∑ a : Fin q, (centeredWeight q a) ^ 4
  have hM4_le : M₄ ≤ M₂ ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    have hp : (centeredWeight q a) ^ 4 = (centeredWeight q a) ^ 2 * (centeredWeight q a) ^ 2 := by
      ring
    rw [hp]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun b _ => sq_nonneg (centeredWeight q b)) (Finset.mem_univ a))
      (sq_nonneg _)
  induction B with
  | zero => simp [blockSum]
  | succ B ih =>
    rw [sum_blockSum_cons_pow_four]
    have h1 : (q : ℤ) ^ 2 * ((q : ℤ) ^ B * M₄) ≤ (q : ℤ) * (q : ℤ) ^ (B + 1) * M₂ ^ 2 := by
      calc (q : ℤ) ^ 2 * ((q : ℤ) ^ B * M₄) = (q : ℤ) ^ (B + 2) * M₄ := by ring
        _ ≤ (q : ℤ) ^ (B + 2) * M₂ ^ 2 := mul_le_mul_of_nonneg_left hM4_le (by positivity)
        _ = (q : ℤ) * (q : ℤ) ^ (B + 1) * M₂ ^ 2 := by ring
    have h2 : (q : ℤ) ^ 2 * (6 * M₂ * ∑ v : Fin B → Fin q, (blockSum q B v) ^ 2) =
        6 * (B : ℤ) * (q : ℤ) ^ (B + 1) * M₂ ^ 2 := by
      calc (q : ℤ) ^ 2 * (6 * M₂ * ∑ v : Fin B → Fin q, (blockSum q B v) ^ 2)
          = 6 * (q : ℤ) * M₂ * ((q : ℤ) * ∑ v : Fin B → Fin q, (blockSum q B v) ^ 2) := by ring
        _ = 6 * (q : ℤ) * M₂ * ((B : ℤ) * (q : ℤ) ^ B * M₂) := by rw [q_mul_sum_blockSum_sq]
        _ = 6 * (B : ℤ) * (q : ℤ) ^ (B + 1) * M₂ ^ 2 := by ring
    have h3 : (q : ℤ) ^ 2 * ((q : ℤ) * ∑ v : Fin B → Fin q, (blockSum q B v) ^ 4) ≤
        ((B : ℤ) * (q : ℤ) + 3 * (B : ℤ) ^ 2) * (q : ℤ) ^ (B + 1) * M₂ ^ 2 := by
      calc (q : ℤ) ^ 2 * ((q : ℤ) * ∑ v : Fin B → Fin q, (blockSum q B v) ^ 4)
          = (q : ℤ) * ((q : ℤ) ^ 2 * ∑ v : Fin B → Fin q, (blockSum q B v) ^ 4) := by ring
        _ ≤ (q : ℤ) * (((B : ℤ) * (q : ℤ) + 3 * (B : ℤ) ^ 2) * (q : ℤ) ^ B * M₂ ^ 2) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ((B : ℤ) * (q : ℤ) + 3 * (B : ℤ) ^ 2) * (q : ℤ) ^ (B + 1) * M₂ ^ 2 := by ring
    have hcoef : (q : ℤ) + 6 * (B : ℤ) + ((B : ℤ) * (q : ℤ) + 3 * (B : ℤ) ^ 2) ≤
        ((B + 1 : ℕ) : ℤ) * (q : ℤ) + 3 * ((B + 1 : ℕ) : ℤ) ^ 2 := by
      push_cast; linarith
    have hcoef_mul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (by positivity : (0 : ℤ) ≤ (q : ℤ) ^ (B + 1)))
      (sq_nonneg M₂)
    calc (q : ℤ) ^ 2 * ((q : ℤ) ^ B * M₄ + 6 * M₂ * ∑ v, (blockSum q B v) ^ 2 +
          (q : ℤ) * ∑ v, (blockSum q B v) ^ 4)
        = (q : ℤ) ^ 2 * ((q : ℤ) ^ B * M₄) +
            (q : ℤ) ^ 2 * (6 * M₂ * ∑ v, (blockSum q B v) ^ 2) +
            (q : ℤ) ^ 2 * ((q : ℤ) * ∑ v, (blockSum q B v) ^ 4) := by ring
      _ ≤ ((q : ℤ) + 6 * (B : ℤ) + ((B : ℤ) * (q : ℤ) + 3 * (B : ℤ) ^ 2)) *
            (q : ℤ) ^ (B + 1) * M₂ ^ 2 := by linarith
      _ ≤ (((B + 1 : ℕ) : ℤ) * (q : ℤ) + 3 * ((B + 1 : ℕ) : ℤ) ^ 2) *
            (q : ℤ) ^ (B + 1) * M₂ ^ 2 := hcoef_mul

private theorem q_pow_mul_sum_blockSum_pow_four_le (q B : ℕ) (hq : 1 ≤ q) (hqB : q ≤ B) :
    (q : ℤ) ^ B * ∑ u : Fin B → Fin q, (blockSum q B u) ^ 4 ≤
      4 * (∑ u : Fin B → Fin q, (blockSum q B u) ^ 2) ^ 2 := by
  let M₂ : ℤ := ∑ a : Fin q, (centeredWeight q a) ^ 2
  have hcoef : (B : ℤ) * (q : ℤ) + 3 * (B : ℤ) ^ 2 ≤ 4 * (B : ℤ) ^ 2 := by
    have h1 : (B : ℤ) * (q : ℤ) ≤ (B : ℤ) * (B : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hqB) (by positivity)
    nlinarith
  have hcm : (0 : ℤ) ≤ (q : ℤ) ^ (2 * B) * M₂ ^ 2 := by positivity
  have hstep1 : (q : ℤ) ^ 2 * ((q : ℤ) ^ B * ∑ u : Fin B → Fin q, (blockSum q B u) ^ 4) ≤
      4 * ((q : ℤ) * ∑ u : Fin B → Fin q, (blockSum q B u) ^ 2) ^ 2 := by
    calc (q : ℤ) ^ 2 * ((q : ℤ) ^ B * ∑ u : Fin B → Fin q, (blockSum q B u) ^ 4)
        = (q : ℤ) ^ B * ((q : ℤ) ^ 2 * ∑ u : Fin B → Fin q, (blockSum q B u) ^ 4) := by ring
      _ ≤ (q : ℤ) ^ B * (((B : ℤ) * (q : ℤ) + 3 * (B : ℤ) ^ 2) * (q : ℤ) ^ B * M₂ ^ 2) :=
          mul_le_mul_of_nonneg_left (q_sq_mul_sum_blockSum_pow_four_le q B) (by positivity)
      _ = ((B : ℤ) * (q : ℤ) + 3 * (B : ℤ) ^ 2) * ((q : ℤ) ^ (2 * B) * M₂ ^ 2) := by
          rw [two_mul, pow_add]
          ring
      _ ≤ 4 * (B : ℤ) ^ 2 * ((q : ℤ) ^ (2 * B) * M₂ ^ 2) :=
          mul_le_mul_of_nonneg_right hcoef hcm
      _ = 4 * ((B : ℤ) * (q : ℤ) ^ B * M₂) ^ 2 := by
          rw [two_mul, pow_add]
          ring
      _ = 4 * ((q : ℤ) * ∑ u : Fin B → Fin q, (blockSum q B u) ^ 2) ^ 2 := by
          rw [q_mul_sum_blockSum_sq]
  have hstep2 : (q : ℤ) ^ 2 * ((q : ℤ) ^ B * ∑ u : Fin B → Fin q, (blockSum q B u) ^ 4) ≤
      (q : ℤ) ^ 2 * (4 * (∑ u : Fin B → Fin q, (blockSum q B u) ^ 2) ^ 2) := by
    linarith [hstep1]
  exact le_of_mul_le_mul_left hstep2 (by positivity : (0 : ℤ) < (q : ℤ) ^ 2)

private theorem card_blockSum_sq_tail_eq_two_mul (q B : ℕ) (θ : ℤ) (hθ0 : 0 ≤ θ) :
    (Finset.univ.filter fun u : Fin B → Fin q => θ ^ 2 < (blockSum q B u) ^ 2).card =
      2 * (Finset.univ.filter fun u : Fin B → Fin q => θ < blockSum q B u).card := by
  classical
  let T : Finset (Fin B → Fin q) := Finset.univ.filter fun u => θ < blockSum q B u
  let T_neg : Finset (Fin B → Fin q) := Finset.univ.filter fun u => blockSum q B u < -θ
  let revMap : (Fin B → Fin q) ≃ (Fin B → Fin q) := Equiv.piCongrRight (fun _ => finRevEquiv q)
  have hdisj : Disjoint T T_neg := Finset.disjoint_left.mpr fun u h1 h2 => by
    have hu1 := (Finset.mem_filter.mp h1).2
    have hu2 := (Finset.mem_filter.mp h2).2
    linarith
  have hunion : (Finset.univ.filter fun u : Fin B → Fin q => θ ^ 2 < (blockSum q B u) ^ 2) =
      T ∪ T_neg := by
    ext u
    simp only [T, T_neg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hlt
      rcases lt_trichotomy (blockSum q B u) 0 with hneg | hzero | hpos
      · right
        have h1 : (-blockSum q B u) ^ 2 = (blockSum q B u) ^ 2 := by ring
        nlinarith
      · exfalso
        have := sq_nonneg θ
        rw [hzero] at hlt
        linarith
      · left; nlinarith
    · rintro (hpos | hneg)
      · nlinarith
      · have h1 : (-blockSum q B u) ^ 2 = (blockSum q B u) ^ 2 := by ring
        nlinarith
  have hneg_card : T_neg.card = T.card := by
    refine Finset.card_bij (fun u _ => revMap u) (fun u hu => ?_)
      (fun _ _ _ _ h => revMap.injective h) (fun v hv => ?_)
    · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      have hu' := (Finset.mem_filter.mp hu).2
      have hr : blockSum q B (revMap u) = -blockSum q B u := blockSum_rev q B u
      linarith
    · refine ⟨revMap v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hv' := (Finset.mem_filter.mp hv).2
        have hr : blockSum q B (revMap v) = -blockSum q B v := blockSum_rev q B v
        linarith
      · ext j; simp [revMap, finRevEquiv]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hneg_card, two_mul]

private theorem three_mul_sum_blockSum_sq_eq (q B : ℕ) (hq : 1 ≤ q) :
    3 * (∑ u : Fin B → Fin q, (blockSum q B u) ^ 2) =
      (B : ℤ) * (q : ℤ) ^ B * ((q : ℤ) ^ 2 - 1) := by
  have hmul : (q : ℤ) * (3 * ∑ u : Fin B → Fin q, (blockSum q B u) ^ 2) =
      (q : ℤ) * ((B : ℤ) * (q : ℤ) ^ B * ((q : ℤ) ^ 2 - 1)) := by
    calc (q : ℤ) * (3 * ∑ u : Fin B → Fin q, (blockSum q B u) ^ 2)
        = 3 * ((q : ℤ) * ∑ u : Fin B → Fin q, (blockSum q B u) ^ 2) := by ring
      _ = (B : ℤ) * (q : ℤ) ^ B * (3 * ∑ a : Fin q, (centeredWeight q a) ^ 2) := by
          rw [q_mul_sum_blockSum_sq]; ring
      _ = (B : ℤ) * (q : ℤ) ^ B * ((q : ℤ) * ((q : ℤ) ^ 2 - 1)) := by
          rw [three_mul_sum_centeredWeight_sq]
      _ = (q : ℤ) * ((B : ℤ) * (q : ℤ) ^ B * ((q : ℤ) ^ 2 - 1)) := by ring
  exact mul_left_cancel₀ (by positivity : (q : ℤ) ≠ 0) hmul

private theorem four_mul_tail_sum_ge_three_mul (q : ℕ) (hq : 2 ≤ q) :
    let B := 10000 * q ^ 2
    let θ : ℤ := 25 * (q : ℤ) ^ 2
    let T_sq : Finset (Fin B → Fin q) := Finset.univ.filter fun u => θ ^ 2 < (blockSum q B u) ^ 2
    3 * (∑ u : Fin B → Fin q, (blockSum q B u) ^ 2) ≤
      4 * ∑ u ∈ T_sq, (blockSum q B u) ^ 2 := by
  classical
  let B := 10000 * q ^ 2
  let θ : ℤ := 25 * (q : ℤ) ^ 2
  let T_sq : Finset (Fin B → Fin q) := Finset.univ.filter fun u => θ ^ 2 < (blockSum q B u) ^ 2
  let E₁ : ℤ := ∑ u : Fin B → Fin q, (blockSum q B u) ^ 2
  have hE₁_eq := three_mul_sum_blockSum_sq_eq q B (by omega)
  have hlow_tail : 4 * (q : ℤ) ^ B * θ ^ 2 ≤ E₁ := by
    have hq_cast : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    have hq_ineq : 3 * (q : ℤ) ^ 2 ≤ 4 * ((q : ℤ) ^ 2 - 1) := by nlinarith
    have hB_ineq : 12 * θ ^ 2 ≤ (B : ℤ) * ((q : ℤ) ^ 2 - 1) := by
      calc 12 * θ ^ 2 = 2500 * (3 * (q : ℤ) ^ 2) * (q : ℤ) ^ 2 := by dsimp only [θ]; ring
        _ ≤ 2500 * (4 * ((q : ℤ) ^ 2 - 1)) * (q : ℤ) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_ineq (by positivity))
              (by positivity)
        _ = (B : ℤ) * ((q : ℤ) ^ 2 - 1) := by dsimp only [B]; push_cast; ring
    nlinarith [mul_le_mul_of_nonneg_right hB_ineq (by positivity : (0 : ℤ) ≤ (q : ℤ) ^ B)]
  have hs : E₁ = ∑ u ∈ T_sq, (blockSum q B u) ^ 2 +
      ∑ u ∈ Finset.univ \ T_sq, (blockSum q B u) ^ 2 := by
    dsimp only [E₁]; rw [← Finset.sum_sdiff T_sq.subset_univ, add_comm]
  have hcomp : ∑ u ∈ Finset.univ \ T_sq, (blockSum q B u) ^ 2 ≤ (q : ℤ) ^ B * θ ^ 2 := by
    calc ∑ u ∈ Finset.univ \ T_sq, (blockSum q B u) ^ 2
        ≤ ∑ _u ∈ Finset.univ \ T_sq, θ ^ 2 := Finset.sum_le_sum fun u hu => by
          have hnot : u ∉ T_sq := (Finset.mem_sdiff.mp hu).2
          simpa only [T_sq, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hnot
      _ = ((Finset.univ \ T_sq).card : ℤ) * θ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Finset.univ : Finset (Fin B → Fin q)).card : ℤ) * θ ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset)
            (sq_nonneg θ)
      _ = (q : ℤ) ^ B * θ ^ 2 := by simp [Fintype.card_fin]
  linarith

private theorem sq_sum_le_card_mul_sum_sq_int {α : Type*} (S : Finset α) (f : α → ℤ) :
    (∑ x ∈ S, f x) ^ 2 ≤ (S.card : ℤ) * ∑ x ∈ S, (f x) ^ 2 := by
  have hnn : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hid : ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 =
      2 * ((S.card : ℤ) * ∑ x ∈ S, (f x) ^ 2) - 2 * (∑ x ∈ S, f x) ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    ring
  linarith

private theorem paleyZygmund_block_tail (q : ℕ) (hq : 2 ≤ q) :
    let B := 10000 * q ^ 2
    let θ : ℤ := 25 * (q : ℤ) ^ 2
    q ^ B ≤ 15 * (Finset.univ.filter fun u : Fin B → Fin q => θ < blockSum q B u).card := by
  classical
  let B := 10000 * q ^ 2
  let θ : ℤ := 25 * (q : ℤ) ^ 2
  let T : Finset (Fin B → Fin q) := Finset.univ.filter fun u => θ < blockSum q B u
  let T_sq : Finset (Fin B → Fin q) := Finset.univ.filter fun u => θ ^ 2 < (blockSum q B u) ^ 2
  let E₁ : ℤ := ∑ u : Fin B → Fin q, (blockSum q B u) ^ 2
  let E₂ : ℤ := ∑ u : Fin B → Fin q, (blockSum q B u) ^ 4
  have hT_sq_card : T_sq.card = 2 * T.card :=
    card_blockSum_sq_tail_eq_two_mul q B θ (by dsimp only [θ]; positivity)
  have hE₁_eq := three_mul_sum_blockSum_sq_eq q B (by omega)
  have hE₁_pos : 0 < E₁ := by
    have hq_sq : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    have hB_pos : (0 : ℤ) < B := by dsimp only [B]; positivity
    have hpow_pos : (0 : ℤ) < (q : ℤ) ^ B := pow_pos (by positivity : (0 : ℤ) < q) B
    have hq2 : (0 : ℤ) < (q : ℤ) ^ 2 - 1 := by nlinarith
    have := mul_pos (mul_pos hB_pos hpow_pos) hq2
    linarith
  have hsplit_sum : 3 * E₁ ≤ 4 * ∑ u ∈ T_sq, (blockSum q B u) ^ 2 :=
    four_mul_tail_sum_ge_three_mul q hq
  have hcs := sq_sum_le_card_mul_sum_sq_int T_sq (fun u => (blockSum q B u) ^ 2)
  have hT_sq_E₂ : ∑ u ∈ T_sq, ((blockSum q B u) ^ 2) ^ 2 ≤ E₂ := by
    have hsub : ∑ u ∈ T_sq, (blockSum q B u) ^ 4 ≤ E₂ :=
      Finset.sum_le_univ_sum_of_nonneg fun u => by positivity
    convert hsub using 1
    exact Finset.sum_congr rfl fun u _ => by ring
  have hpz : 9 * (q : ℤ) ^ B * E₁ ^ 2 ≤ 64 * (T_sq.card : ℤ) * E₁ ^ 2 := by
    have hmom4 : (q : ℤ) ^ B * E₂ ≤ 4 * E₁ ^ 2 :=
      q_pow_mul_sum_blockSum_pow_four_le q B (by omega) (by dsimp only [B]; nlinarith)
    have hsq_split : 9 * E₁ ^ 2 ≤ 16 * (∑ u ∈ T_sq, (blockSum q B u) ^ 2) ^ 2 := by
      have : 0 ≤ ∑ u ∈ T_sq, (blockSum q B u) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    calc 9 * (q : ℤ) ^ B * E₁ ^ 2 = (q : ℤ) ^ B * (9 * E₁ ^ 2) := by ring
      _ ≤ (q : ℤ) ^ B * (16 * (∑ u ∈ T_sq, (blockSum q B u) ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_split (by positivity)
      _ ≤ (q : ℤ) ^ B * (16 * ((T_sq.card : ℤ) * ∑ u ∈ T_sq, ((blockSum q B u) ^ 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (by positivity)) (by positivity)
      _ ≤ (q : ℤ) ^ B * (16 * ((T_sq.card : ℤ) * E₂)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hT_sq_E₂ (by positivity)) (by positivity)) (by positivity)
      _ = 16 * (T_sq.card : ℤ) * ((q : ℤ) ^ B * E₂) := by ring
      _ ≤ 16 * (T_sq.card : ℤ) * (4 * E₁ ^ 2) := mul_le_mul_of_nonneg_left hmom4 (by positivity)
      _ = 64 * (T_sq.card : ℤ) * E₁ ^ 2 := by ring
  have h9q : 9 * (q : ℤ) ^ B ≤ 64 * (T_sq.card : ℤ) :=
    le_of_mul_le_mul_right hpz (sq_pos_of_pos hE₁_pos)
  have hz : (q : ℤ) ^ B ≤ 15 * (T.card : ℤ) := by
    have hT_sq_int : (T_sq.card : ℤ) = 2 * (T.card : ℤ) := by exact_mod_cast hT_sq_card
    omega
  exact_mod_cast hz

private theorem card_rem_blockSum_nonneg (q r : ℕ) :
    q ^ r ≤ 2 * (Finset.univ.filter fun u : Fin r → Fin q => 0 ≤ blockSum q r u).card := by
  let P : Finset (Fin r → Fin q) := Finset.univ.filter fun u => 0 ≤ blockSum q r u
  let revMap : (Fin r → Fin q) ≃ (Fin r → Fin q) :=
    Equiv.piCongrRight (fun _ => finRevEquiv q)
  have huniv : Finset.univ ⊆ P ∪ P.image revMap := by
    intro u _
    rcases le_total 0 (blockSum q r u) with h0 | h0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨revMap u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩)
      · have hr : blockSum q r (revMap u) = -blockSum q r u := blockSum_rev q r u
        linarith
      · ext j; simp [revMap, finRevEquiv]
  have hcard : (Finset.univ : Finset (Fin r → Fin q)).card ≤ 2 * P.card := by
    finset_card [huniv]
  simpa [Fintype.card_fin] using hcard

private theorem card_goodBlocks_eq_pow (q B k : ℕ) (θ : ℤ) :
    (Finset.univ.filter fun blocks : Fin k → Fin B → Fin q =>
      ∀ j : Fin k, θ < blockSum q B (blocks j)).card =
      (Finset.univ.filter fun u : Fin B → Fin q => θ < blockSum q B u).card ^ k := by
  classical
  let T : Finset (Fin B → Fin q) := Finset.univ.filter fun u => θ < blockSum q B u
  let g : (Fin k → T) → (Fin k → Fin B → Fin q) := fun f j => (f j).val
  have hg_inj : Function.Injective g := fun _ _ h => funext fun j => Subtype.ext (congrFun h j)
  have hg_im : Finset.univ.image g =
      Finset.univ.filter (fun blocks : Fin k → Fin B → Fin q =>
        ∀ j : Fin k, θ < blockSum q B (blocks j)) := by
    ext blocks
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨f, rfl⟩ j
      exact (Finset.mem_filter.mp (f j).property).2
    · intro h
      exact ⟨fun j => ⟨blocks j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h j⟩⟩, rfl⟩
  rw [← hg_im, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe]

private def blockSplitEquiv (q k B r m : ℕ) (hdiv : k * B + r = m) :
    ((Fin k → Fin B → Fin q) × (Fin r → Fin q)) ≃ (Fin m → Fin q) :=
  let e_idx : (Fin k × Fin B) ⊕ Fin r ≃ Fin m :=
    (finProdFinEquiv.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr hdiv))
  { toFun := fun p i => Sum.elim (fun jb => p.1 jb.1 jb.2) p.2 (e_idx.symm i)
    invFun := fun d => (fun j b => d (e_idx (.inl (j, b))), fun s => d (e_idx (.inr s)))
    left_inv := fun p => by ext <;> simp
    right_inv := fun d => by
      ext i
      obtain ⟨x, rfl⟩ := e_idx.surjective i
      rcases x with ⟨j, b⟩ | s <;> simp }

private theorem blockSum_blockSplitEquiv (q k B r m : ℕ) (hdiv : k * B + r = m)
    (blocks : Fin k → Fin B → Fin q) (rem : Fin r → Fin q) :
    blockSum q m (blockSplitEquiv q k B r m hdiv (blocks, rem)) =
      (∑ j : Fin k, blockSum q B (blocks j)) + blockSum q r rem := by
  let e_idx : (Fin k × Fin B) ⊕ Fin r ≃ Fin m :=
    (finProdFinEquiv.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr hdiv))
  rw [blockSum, ← Fintype.sum_equiv e_idx
    (fun x => centeredWeight q (blockSplitEquiv q k B r m hdiv (blocks, rem) (e_idx x)))
    (fun i => centeredWeight q (blockSplitEquiv q k B r m hdiv (blocks, rem) i)) (fun _ => rfl),
    Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by
      simp [blockSplitEquiv, e_idx]
  · exact Finset.sum_congr rfl fun s _ => by simp [blockSplitEquiv, e_idx]

private theorem card_cube_blockSum_tail (q m : ℕ) (hq : 2 ≤ q) (hm : 10000 * q ^ 2 ≤ m) :
    let B := 10000 * q ^ 2
    let k := m / B
    q ^ m ≤ 2 * 15 ^ k *
      (Finset.univ.filter fun d : Fin m → Fin q =>
        25 * (q : ℤ) ^ 2 * (k : ℤ) < blockSum q m d).card := by
  classical
  let B := 10000 * q ^ 2
  let k := m / B
  let r := m % B
  let θ : ℤ := 25 * (q : ℤ) ^ 2
  have hk_pos : 1 ≤ k := Nat.div_pos hm (by dsimp only [B]; positivity)
  have hdiv : k * B + r = m := by
    dsimp only [k, r]
    rw [mul_comm (m / B) B]
    exact Nat.div_add_mod m B
  let Φ := blockSplitEquiv q k B r m hdiv
  let goodBlocks : Finset (Fin k → Fin B → Fin q) :=
    Finset.univ.filter fun blocks => ∀ j : Fin k, θ < blockSum q B (blocks j)
  let goodRem : Finset (Fin r → Fin q) := Finset.univ.filter fun rem => 0 ≤ blockSum q r rem
  let tailSet : Finset (Fin m → Fin q) :=
    Finset.univ.filter fun d => θ * (k : ℤ) < blockSum q m d
  have him_sub : (goodBlocks ×ˢ goodRem).image Φ ⊆ tailSet := by
    intro d hd
    obtain ⟨⟨blocks, rem⟩, hmem, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hb, hr⟩ := Finset.mem_product.mp hmem
    have hblocks_ge : (k : ℤ) * (θ + 1) ≤ ∑ j : Fin k, blockSum q B (blocks j) := by
      calc (k : ℤ) * (θ + 1) = ∑ _j : Fin k, (θ + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ j : Fin k, blockSum q B (blocks j) := Finset.sum_le_sum fun j _ => by
            have hj := (Finset.mem_filter.mp hb).2 j
            dsimp only at hj
            omega
    have hr_nonneg : 0 ≤ blockSum q r rem := (Finset.mem_filter.mp hr).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [blockSum_blockSplitEquiv]
    have hk_int : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk_pos
    nlinarith
  have htail_ge : goodBlocks.card * goodRem.card ≤ tailSet.card := by
    rw [← Finset.card_product, ← Finset.card_image_of_injective (goodBlocks ×ˢ goodRem) Φ.injective]
    exact Finset.card_le_card him_sub
  have hpow_blocks : (q ^ B) ^ k ≤ 15 ^ k * goodBlocks.card := by
    rw [card_goodBlocks_eq_pow, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (paleyZygmund_block_tail q hq) k
  calc q ^ m = q ^ (k * B + r) := by rw [hdiv]
    _ = (q ^ B) ^ k * q ^ r := by rw [pow_add, mul_comm k B, pow_mul]
    _ ≤ (15 ^ k * goodBlocks.card) * (2 * goodRem.card) :=
        Nat.mul_le_mul hpow_blocks (card_rem_blockSum_nonneg q r)
    _ = 2 * 15 ^ k * (goodBlocks.card * goodRem.card) := by ring
    _ ≤ 2 * 15 ^ k * tailSet.card := Nat.mul_le_mul_left _ htail_ge

private theorem bernoulli_add_one_pow (a n : ℕ) :
    a ^ (n + 1) + (n + 1) * a ^ n ≤ (a + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : (a + 1) * (a ^ (n + 1) + (n + 1) * a ^ n) ≤ (a + 1) ^ (n + 2) := by
      calc (a + 1) * (a ^ (n + 1) + (n + 1) * a ^ n)
          ≤ (a + 1) * (a + 1) ^ (n + 1) := Nat.mul_le_mul_left (a + 1) ih
        _ = (a + 1) ^ (n + 2) := by ring
    have hexp : a ^ (n + 2) + (n + 2) * a ^ (n + 1) ≤
        (a + 1) * (a ^ (n + 1) + (n + 1) * a ^ n) := by
      have hpow : a ^ (n + 2) = a * a ^ (n + 1) := by ring
      have hpow' : a ^ (n + 1) = a * a ^ n := by ring
      calc a ^ (n + 2) + (n + 2) * a ^ (n + 1)
          ≤ a ^ (n + 2) + (n + 2) * a ^ (n + 1) + (n + 1) * a ^ n := Nat.le_add_right _ _
        _ = (a + 1) * (a ^ (n + 1) + (n + 1) * a ^ n) := by
            rw [hpow, hpow']
            ring
    exact hexp.trans hmul

private theorem two_mul_q_sub_one_pow_le_q_pow (q : ℕ) (hq : 2 ≤ q) :
    2 * (q - 1) ^ q ≤ q ^ q := by
  have hbern := bernoulli_add_one_pow (q - 1) (q - 1)
  have hsub : q - 1 + 1 = q := by omega
  rw [hsub] at hbern
  have hpow : (q - 1) ^ q = (q - 1) * (q - 1) ^ (q - 1) := by
    have h1 : q - 1 + 1 = q := hsub
    have h2 : q - 1 + 1 - 1 = q - 1 := by omega
    conv_lhs => rw [← h1, pow_succ, h2]
    ring
  have h2 : 2 * (q - 1) ≤ (q - 1) + q := by omega
  calc 2 * (q - 1) ^ q = (2 * (q - 1)) * (q - 1) ^ (q - 1) := by rw [hpow]; ring
    _ ≤ ((q - 1) + q) * (q - 1) ^ (q - 1) := Nat.mul_le_mul_right _ h2
    _ = (q - 1) ^ q + q * (q - 1) ^ (q - 1) := by rw [hpow]; ring
    _ ≤ q ^ q := hbern

private theorem disjoint_goodMonoms_tailSet (q m : ℕ) (hq : 2 ≤ q) (hm : 10000 * q ^ 2 ≤ m) :
    Disjoint
      (Finset.univ.filter fun d : Fin m → Fin q =>
        2 * (∑ i : Fin m, (d i : ℕ)) ≤ (q - 1) * m + 2 * ((q - 1) * (m / (1600 * q))))
      (Finset.univ.filter fun d : Fin m → Fin q =>
        25 * (q : ℤ) ^ 2 * ((m / (10000 * q ^ 2)) : ℤ) < blockSum q m d) := by
  let B := 10000 * q ^ 2
  let k := m / B
  let t := m / (1600 * q)
  have hB_pos : 0 < B := by positivity
  have hk_pos : 1 ≤ k := Nat.div_pos hm hB_pos
  have hm_lt : m < 2 * k * B := by
    have hlt : m < (k + 1) * B := by
      dsimp only [k]; rw [mul_comm (m / B + 1) B]; exact Nat.lt_mul_div_succ m hB_pos
    exact hlt.trans_le (Nat.mul_le_mul_right B (by omega))
  refine Finset.disjoint_left.mpr fun d h1 h2 => ?_
  have hd1 := (Finset.mem_filter.mp h1).2
  have hd2 := (Finset.mem_filter.mp h2).2
  have hsum_rel : blockSum q m d =
      2 * (∑ i : Fin m, (d i : ℤ)) - ((q : ℤ) - 1) * (m : ℤ) := by
    simp only [blockSum, centeredWeight, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hd1_int : 2 * (∑ i : Fin m, (d i : ℤ)) ≤
      ((q : ℤ) - 1) * (m : ℤ) + 2 * (((q : ℤ) - 1) * (t : ℤ)) := by
    have hcast : ((2 * (∑ i : Fin m, (d i : ℕ)) : ℕ) : ℤ) ≤
        (((q - 1) * m + 2 * ((q - 1) * t) : ℕ) : ℤ) := by exact_mod_cast hd1
    have hq1 : 1 ≤ q := by omega
    push_cast [hq1] at hcast
    exact hcast
  have ht_bound : (800 : ℕ) * (2 * q * t) ≤ m := by
    have ht_le : 1600 * q * t ≤ m := Nat.mul_div_le m (1600 * q)
    linarith
  have hstrict : 2 * q * t < 25 * q ^ 2 * k := by
    have hm_b : m < 800 * (25 * q ^ 2 * k) := hm_lt.trans_eq (by dsimp only [B]; ring)
    nlinarith
  have hstrict_int : 2 * (q : ℤ) * (t : ℤ) < 25 * (q : ℤ) ^ 2 * (k : ℤ) := by
    exact_mod_cast hstrict
  have ht_nn : (0 : ℤ) ≤ (t : ℤ) := by positivity
  change 25 * (q : ℤ) ^ 2 * (k : ℤ) < blockSum q m d at hd2
  linarith

private theorem sixtyfour_pow_mul_le_q_pow (q m : ℕ) (hq : 2 ≤ q) :
    64 ^ (m / (10000 * q ^ 2)) * (q - 1) ^ (m / (1600 * q)) ≤ q ^ (m / (1600 * q)) := by
  let B := 10000 * q ^ 2
  let k := m / B
  let t := m / (1600 * q)
  have hk6_le_t : 6 * q * k ≤ t := by
    have hdiv_le : 1600 * q * (6 * q * k) ≤ m := by
      calc 1600 * q * (6 * q * k) = 9600 * q ^ 2 * k := by ring
        _ ≤ 10000 * q ^ 2 * k := Nat.mul_le_mul_right k (by nlinarith)
        _ = k * B := by dsimp only [B]; ring
        _ ≤ m := Nat.div_mul_le_self m B
    exact (Nat.le_div_iff_mul_le (by positivity : 0 < 1600 * q)).mpr (by linarith)
  have h6k : 64 ^ k * (q - 1) ^ (6 * q * k) ≤ q ^ (6 * q * k) := by
    have hp := Nat.pow_le_pow_left (two_mul_q_sub_one_pow_le_q_pow q hq) (6 * k)
    rw [Nat.mul_pow, ← pow_mul, ← pow_mul] at hp
    have h64 : 2 ^ (6 * k) = 64 ^ k := by rw [pow_mul]; norm_num
    rwa [h64, show q * (6 * k) = 6 * q * k by ring] at hp
  calc 64 ^ k * (q - 1) ^ t
      = (64 ^ k * (q - 1) ^ (6 * q * k)) * (q - 1) ^ (t - 6 * q * k) := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hk6_le_t]
    _ ≤ q ^ (6 * q * k) * q ^ (t - 6 * q * k) :=
        Nat.mul_le_mul h6k (Nat.pow_le_pow_left (by omega) _)
    _ = q ^ t := by rw [← pow_add, Nat.add_sub_of_le hk6_le_t]

private theorem four_pow_le_four_mul_of_cube_cover (q m S G_card E0_card E1_card : ℕ)
    (hq : 2 ≤ q) (hm : 10000 * q ^ 2 ≤ m)
    (hG_le : G_card ≤ (Finset.univ.filter fun d : Fin m → Fin q =>
      2 * (∑ i : Fin m, (d i : ℕ)) ≤ (q - 1) * m + 2 * ((q - 1) * (m / (1600 * q)))).card)
    (hcover : q ^ m ≤ G_card + E0_card + E1_card)
    (hE0 : E0_card * q ^ (m / (1600 * q)) ≤ S * (q - 1) ^ (m / (1600 * q)) * q ^ m)
    (hE1 : E1_card * q ^ (m / (1600 * q)) ≤ S * (q - 1) ^ (m / (1600 * q)) * q ^ m) :
    4 ^ (m / (10000 * q ^ 2)) ≤ 4 * S := by
  classical
  let k := m / (10000 * q ^ 2)
  let t := m / (1600 * q)
  let goodMonoms : Finset (Fin m → Fin q) := Finset.univ.filter fun d =>
    2 * (∑ i : Fin m, (d i : ℕ)) ≤ (q - 1) * m + 2 * ((q - 1) * t)
  let tailSet : Finset (Fin m → Fin q) := Finset.univ.filter fun d =>
    25 * (q : ℤ) ^ 2 * (k : ℤ) < blockSum q m d
  have hdisj : Disjoint goodMonoms tailSet := disjoint_goodMonoms_tailSet q m hq hm
  have hsum_card : goodMonoms.card + tailSet.card ≤ q ^ m := by
    have hcard : goodMonoms.card + tailSet.card ≤ (Finset.univ : Finset (Fin m → Fin q)).card := by
      finset_card [hdisj]
    simpa [Fintype.card_fin] using hcard
  have htail_le : tailSet.card ≤ E0_card + E1_card := by
    have : G_card ≤ goodMonoms.card := hG_le
    omega
  have hpow_step : q ^ m * q ^ t ≤ 4 * 15 ^ k * S * (q - 1) ^ t * q ^ m := by
    calc q ^ m * q ^ t
        ≤ (2 * 15 ^ k * tailSet.card) * q ^ t :=
          Nat.mul_le_mul_right _ (card_cube_blockSum_tail q m hq hm)
      _ ≤ (2 * 15 ^ k * (E0_card + E1_card)) * q ^ t :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ htail_le)
      _ = 2 * 15 ^ k * (E0_card * q ^ t + E1_card * q ^ t) := by ring
      _ ≤ 2 * 15 ^ k * (S * (q - 1) ^ t * q ^ m + S * (q - 1) ^ t * q ^ m) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add hE0 hE1)
      _ = 4 * 15 ^ k * S * (q - 1) ^ t * q ^ m := by ring
  have hqt_le : q ^ t ≤ 4 * 15 ^ k * S * (q - 1) ^ t :=
    Nat.le_of_mul_le_mul_right (by linarith [hpow_step]) (by positivity : 0 < q ^ m)
  have h415 : 4 ^ k * 15 ^ k ≤ 64 ^ k := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by decide : 4 * 15 ≤ 64) k
  have hfinal_mul : 4 ^ k * (15 ^ k * (q - 1) ^ t) ≤ (4 * S) * (15 ^ k * (q - 1) ^ t) := by
    calc 4 ^ k * (15 ^ k * (q - 1) ^ t) = (4 ^ k * 15 ^ k) * (q - 1) ^ t := by ring
      _ ≤ 64 ^ k * (q - 1) ^ t := Nat.mul_le_mul_right _ h415
      _ ≤ q ^ t := sixtyfour_pow_mul_le_q_pow q m hq
      _ ≤ (4 * S) * (15 ^ k * (q - 1) ^ t) := by linarith [hqt_le]
  exact Nat.le_of_mul_le_mul_right hfinal_mul (by
    have : 0 < q - 1 := by omega
    positivity)

end PaleyZygmundTail

/-! ### Dual symmetric polynomials, `MOD_3`, and depth-3 lower bounds -/

section DualSymmetricAndMod3

private theorem finiteField_prod_univ_erase_sub {K : Type u} [Field K] [Fintype K] [DecidableEq K]
    (a : K) : ∏ r ∈ Finset.univ.erase a, (a - r) = -1 := by
  have hbij : ∏ r ∈ Finset.univ.erase a, (a - r) = ∏ u : Kˣ, (u : K) := by
    symm
    refine Finset.prod_bij (fun (u : Kˣ) _ => a - (u : K))
      (fun u _ => Finset.mem_erase.mpr ⟨by simp [u.ne_zero], Finset.mem_univ _⟩)
      (fun u₁ _ u₂ _ h => Units.ext (by
        have h1 : (u₁ : K) = (u₂ : K) := by linear_combination -h
        exact h1))
      (fun r hr => ?_)
      (fun u _ => by ring)
    have hne : a - r ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hr).1.symm
    refine ⟨Units.mk0 (a - r) hne, Finset.mem_univ _, ?_⟩
    simp
  rw [hbij]
  have hwilson := FiniteField.prod_univ_units_id_eq_neg_one (K := K)
  have hcast := congrArg (fun (u : Kˣ) => (u : K)) hwilson
  simpa [Units.coeHom, map_prod] using hcast

/-- Multivariate Lagrange indicator polynomial for `X i = a` over a finite field `K`:
`-(∏ r ≠ a, (X i - C r))`, evaluating to `1` when `y i = a` and `0` otherwise. -/
private noncomputable def lagrangeInd (K : Type u) [Field K] [Fintype K] [DecidableEq K]
    {m : ℕ} (i : Fin m) (a : K) : MvPolynomial (Fin m) K :=
  -(∏ r ∈ Finset.univ.erase a, (X i - C r))

private theorem eval_lagrangeInd (K : Type u) [Field K] [Fintype K] [DecidableEq K] {m : ℕ}
    (i : Fin m) (a : K) (y : Fin m → K) :
    eval y (lagrangeInd K i a) = if y i = a then 1 else 0 := by
  simp only [lagrangeInd, map_neg, map_prod, map_sub, eval_X, eval_C]
  by_cases hy : y i = a
  · rw [hy]
    simp only [↓reduceIte, finiteField_prod_univ_erase_sub a, neg_neg]
  · simp only [hy, ↓reduceIte]
    have hmem : y i ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩
    rw [Finset.prod_eq_zero hmem (sub_self (y i)), neg_zero]

private noncomputable def dualAlpha0 (K : Type u) [Field K] [Fintype K] (a : K) : K :=
  quadCoord0 K (dualChar K a : QuadExt K)

private noncomputable def dualAlpha1 (K : Type u) [Field K] [Fintype K] (a : K) : K :=
  quadCoord1 K (dualChar K a : QuadExt K)

private noncomputable def dualA0Poly (K : Type u) [Field K] [Fintype K] {m : ℕ}
    (i : Fin m) : MvPolynomial (Fin m) K :=
  letI := Classical.decEq K
  ∑ a : K, C (dualAlpha0 K a) * lagrangeInd K i a

private noncomputable def dualA1Poly (K : Type u) [Field K] [Fintype K] {m : ℕ}
    (i : Fin m) : MvPolynomial (Fin m) K :=
  letI := Classical.decEq K
  ∑ a : K, C (dualAlpha1 K a) * lagrangeInd K i a

private theorem eval_dualA0Poly (K : Type u) [Field K] [Fintype K] {m : ℕ}
    (i : Fin m) (y : Fin m → K) :
    eval y (dualA0Poly K i) = dualAlpha0 K (y i) := by
  classical
  simp [dualA0Poly, map_sum, map_mul, eval_C, eval_lagrangeInd]

private theorem eval_dualA1Poly (K : Type u) [Field K] [Fintype K] {m : ℕ}
    (i : Fin m) (y : Fin m → K) :
    eval y (dualA1Poly K i) = dualAlpha1 K (y i) := by
  classical
  simp [dualA1Poly, map_sum, map_mul, eval_C, eval_lagrangeInd]

private noncomputable def dualStateAux (K : Type u) [Field K] [Fintype K] (m : ℕ) :
    ℕ → MvPolynomial (Fin m) K × MvPolynomial (Fin m) K
  | 0 => (1, 0)
  | k + 1 =>
    if h : k < m then
      let p := dualStateAux K m k
      let a₀ := dualA0Poly K ⟨k, h⟩
      let a₁ := dualA1Poly K ⟨k, h⟩
      (p.1 * a₀ - C (quadC0 K) * p.2 * a₁,
        p.1 * a₁ + p.2 * (a₀ - C (quadB0 K) * a₁))
    else dualStateAux K m k

private theorem dualStateAux_succ (K : Type u) [Field K] [Fintype K] {m k : ℕ} (hk : k < m) :
    dualStateAux K m (k + 1) =
      let p := dualStateAux K m k
      let a₀ := dualA0Poly K ⟨k, hk⟩
      let a₁ := dualA1Poly K ⟨k, hk⟩
      (p.1 * a₀ - C (quadC0 K) * p.2 * a₁,
        p.1 * a₁ + p.2 * (a₀ - C (quadB0 K) * a₁)) := by
  simp [dualStateAux, hk]

private theorem eval_dualStateAux (K : Type u) [Field K] [Fintype K] (m k : ℕ)
    (hk : k ≤ m) (y : Fin m → K) :
    quadEmbed K (eval y (dualStateAux K m k).1) +
        quadAlpha K * quadEmbed K (eval y (dualStateAux K m k).2) =
      ∏ i : Fin m, if (i : ℕ) < k then (dualChar K (y i) : QuadExt K) else 1 := by
  have halg : ∀ a b c d : K,
      quadEmbed K (a * c - quadC0 K * b * d) +
          quadAlpha K * quadEmbed K (a * d + b * (c - quadB0 K * d)) =
        (quadEmbed K a + quadAlpha K * quadEmbed K b) *
          (quadEmbed K c + quadAlpha K * quadEmbed K d) := fun a b c d => by
    simp only [map_sub, map_add, map_mul]
    linear_combination -(quadEmbed K b * quadEmbed K d) * quadAlpha_sq K
  induction k with
  | zero =>
    simp [dualStateAux]
  | succ k ih =>
    have hk_lt : k < m := hk
    have hih := ih (by omega)
    let i₀ : Fin m := ⟨k, hk_lt⟩
    have hstate_mul :
        quadEmbed K (eval y (dualStateAux K m (k + 1)).1) +
          quadAlpha K * quadEmbed K (eval y (dualStateAux K m (k + 1)).2) =
        (quadEmbed K (eval y (dualStateAux K m k).1) +
            quadAlpha K * quadEmbed K (eval y (dualStateAux K m k).2)) *
          (quadEmbed K (dualAlpha0 K (y i₀)) +
            quadAlpha K * quadEmbed K (dualAlpha1 K (y i₀))) := by
      rw [dualStateAux_succ K hk_lt]
      simp only [eval_sub, eval_add, eval_mul, eval_C, eval_dualA0Poly, eval_dualA1Poly]
      exact halg _ _ _ _
    have hv_eq : quadEmbed K (dualAlpha0 K (y i₀)) +
          quadAlpha K * quadEmbed K (dualAlpha1 K (y i₀)) =
        (dualChar K (y i₀) : QuadExt K) :=
      (quad_decomp K (dualChar K (y i₀) : QuadExt K)).symm
    have hprod_split :
        (∏ i : Fin m, if (i : ℕ) < k + 1 then (dualChar K (y i) : QuadExt K) else 1) =
          (∏ i : Fin m, if (i : ℕ) < k then (dualChar K (y i) : QuadExt K) else 1) *
            (dualChar K (y i₀) : QuadExt K) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp only [i₀, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte,
        lt_self_iff_false, one_mul]
      rw [mul_comm (dualChar K (y i₀) : QuadExt K)]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : (i : ℕ) ≠ k := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [show (i : ℕ) < k + 1 ↔ (i : ℕ) < k by omega]
    rw [hstate_mul, hih, hv_eq, hprod_split]

/-- The Grigoriev–Karpinski / Grigoriev–Razborov **dual symmetric polynomial**
`f₀(y₀, …, y_{m-1}) + y_m * f₁(y₀, …, y_{m-1})` over an arbitrary finite field `K`, where
`∏_{i < m} dualChar K (y i) = quadEmbed K (f₀ y) + quadAlpha K * quadEmbed K (f₁ y)`. -/
noncomputable def dualSymmPoly (K : Type u) [Field K] [Fintype K] (m : ℕ) :
    MvPolynomial (Fin (m + 1)) K :=
  let st := dualStateAux K m m
  rename Fin.castSucc st.1 + X (Fin.last m) * rename Fin.castSucc st.2

@[simp] private theorem eval_dualSymmPoly (K : Type u) [Field K] [Fintype K] (m : ℕ)
    (y : Fin m → K) (z : K) :
    eval (Fin.snoc y z) (dualSymmPoly K m) =
      eval y (dualStateAux K m m).1 + z * eval y (dualStateAux K m m).2 := by
  dsimp only [dualSymmPoly]
  simp only [map_add, map_mul, eval_X, Fin.snoc_last, eval_rename]
  have hcomp : (Fin.snoc y z) ∘ Fin.castSucc = y := by
    ext i
    simp
  rw [hcomp]

private theorem eval_dualSymmPoly_quad (K : Type u) [Field K] [Fintype K] (m : ℕ)
    (y : Fin m → K) :
    quadEmbed K (eval (Fin.snoc y 0) (dualSymmPoly K m)) +
        quadAlpha K * quadEmbed K (eval (Fin.snoc y 1) (dualSymmPoly K m) -
          eval (Fin.snoc y 0) (dualSymmPoly K m)) =
      ∏ i : Fin m, (dualChar K (y i) : QuadExt K) := by
  simp only [eval_dualSymmPoly, zero_mul, add_zero, one_mul, add_sub_cancel_left]
  have h := eval_dualStateAux K m m le_rfl y
  simpa using h

theorem eval_dualSymmPoly_perm_invariant (K : Type u) [Field K] [Fintype K] (m : ℕ)
    (σ : Equiv.Perm (Fin m)) (y : Fin m → K) (z : K) :
    eval (Fin.snoc (y ∘ σ) z) (dualSymmPoly K m) = eval (Fin.snoc y z) (dualSymmPoly K m) := by
  have hprod :
      quadEmbed K (eval (y ∘ σ) (dualStateAux K m m).1) +
          quadAlpha K * quadEmbed K (eval (y ∘ σ) (dualStateAux K m m).2) =
        quadEmbed K (eval y (dualStateAux K m m).1) +
          quadAlpha K * quadEmbed K (eval y (dualStateAux K m m).2) := by
    have h1 := eval_dualStateAux K m m le_rfl (y ∘ σ)
    have h2 := eval_dualStateAux K m m le_rfl y
    simp only [Fin.isLt, ↓reduceIte] at h1 h2
    rw [h1, h2]
    exact Fintype.prod_equiv σ (fun i => (dualChar K (y (σ i)) : QuadExt K))
      (fun i => (dualChar K (y i) : QuadExt K)) (fun _ => rfl)
  have h0 := congrArg (quadCoord0 K) hprod
  have h1 := congrArg (quadCoord1 K) hprod
  rw [(quad_coord_pair K _ _).1, (quad_coord_pair K _ _).1] at h0
  rw [(quad_coord_pair K _ _).2, (quad_coord_pair K _ _).2] at h1
  simp only [eval_dualSymmPoly, h0, h1]

private theorem totalDegree_map_quadEmbed_le (K : Type u) [Field K] [Fintype K] {m : ℕ}
    (P : MvPolynomial (Fin m) K) : (P.map (quadEmbed K)).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun d hd => ?_
  rw [map_monomial]
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree hd)

private theorem eval_map_quadEmbed (K : Type u) [Field K] [Fintype K] {m : ℕ}
    (P : MvPolynomial (Fin m) K) (y : Fin m → K) :
    eval (fun i => quadEmbed K (y i)) (P.map (quadEmbed K)) = quadEmbed K (eval y P) := by
  induction P using MvPolynomial.induction_on' with
  | add p p' ih1 ih2 => simp [map_add, ih1, ih2]
  | monomial e a => simp [eval_monomial, map_mul, map_pow, Finsupp.prod]

private theorem exists_quad_totalDegree_approx (K : Type u) [Field K] [Fintype K]
    (m : ℕ) (hm : 10000 * (Fintype.card K) ^ 2 ≤ m)
    (D₀ D₁ : DepthThreeCircuit K (Fin m))
    (f₀ f₁ : (Fin m → K) → K)
    (c₀ α₁ : QuadExt K) (α₂ : K)
    (hD₀ : ∀ y, eval y D₀.polynomial = f₀ y)
    (hD₁ : ∀ y, eval y D₁.polynomial = f₁ y)
    (hprod : ∀ y, c₀ * (quadEmbed K (f₀ y) + α₁ * quadEmbed K (f₁ y - α₂ * f₀ y)) =
      ∏ i : Fin m, (dualChar K (y i) : QuadExt K)) :
    4 ^ (m / (10000 * (Fintype.card K) ^ 2)) ≤ 4 * max D₀.topFanIn D₁.topFanIn := by
  classical
  let q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  let t := m / (1600 * q)
  obtain ⟨E₀, Q₀, hE₀_card, hQ₀_deg, hQ₀_eq⟩ := D₀.exists_lowDegree_approx t
  obtain ⟨E₁, Q₁, hE₁_card, hQ₁_deg, hQ₁_eq⟩ := D₁.exists_lowDegree_approx t
  let G : Finset (Fin m → K) := Finset.univ \ (E₀ ∪ E₁)
  let Q : MvPolynomial (Fin m) (QuadExt K) :=
    C c₀ * (Q₀.map (quadEmbed K) +
      C α₁ * (Q₁.map (quadEmbed K) - C (quadEmbed K α₂) * Q₀.map (quadEmbed K)))
  have hQ_deg : Q.totalDegree ≤ (q - 1) * t := by
    have hmap0 : (Q₀.map (quadEmbed K)).totalDegree ≤ (q - 1) * t :=
      (totalDegree_map_quadEmbed_le K Q₀).trans (hQ₀_deg.trans (by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.sub_le t 1)))
    have hmap1 : (Q₁.map (quadEmbed K)).totalDegree ≤ (q - 1) * t :=
      (totalDegree_map_quadEmbed_le K Q₁).trans (hQ₁_deg.trans (by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.sub_le t 1)))
    have hcQ0 : (C (quadEmbed K α₂) * Q₀.map (quadEmbed K)).totalDegree ≤ (q - 1) * t :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hmap0)
    have hterm1 : (C α₁ * (Q₁.map (quadEmbed K) -
        C (quadEmbed K α₂) * Q₀.map (quadEmbed K))).totalDegree ≤ (q - 1) * t :=
      (totalDegree_mul _ _).trans (by
        rw [totalDegree_C, zero_add]; exact (totalDegree_sub _ _).trans (max_le hmap1 hcQ0))
    exact (totalDegree_mul _ _).trans (by
      rw [totalDegree_C, zero_add]; exact (totalDegree_add _ _).trans (max_le hmap0 hterm1))
  have hQ_eq : ∀ y ∈ G, (∏ i : Fin m, (dualChar K (y i) : QuadExt K)) =
      eval (fun i => quadEmbed K (y i)) Q := fun y hy => by
    have hmem : y ∉ E₀ ∪ E₁ := (Finset.mem_sdiff.mp hy).2
    have hf₀ : eval y Q₀ = f₀ y :=
      (hQ₀_eq y fun h => hmem (Finset.mem_union_left _ h)).trans (hD₀ y)
    have hf₁ : eval y Q₁ = f₁ y :=
      (hQ₁_eq y fun h => hmem (Finset.mem_union_right _ h)).trans (hD₁ y)
    simp only [Q, map_mul, map_add, map_sub, eval_C, eval_map_quadEmbed, hf₀, hf₁]
    rw [← map_mul (quadEmbed K), ← map_sub (quadEmbed K)]
    exact (hprod y).symm
  have hcover : q ^ m ≤ G.card + E₀.card + E₁.card := by
    have hcard : (Finset.univ : Finset (Fin m → K)).card ≤ G.card + E₀.card + E₁.card := by
      dsimp only [G]
      finset_card
    simpa [Fintype.card_fin, q] using hcard
  simp only [Fintype.card_fin] at hE₀_card hE₁_card
  exact four_pow_le_four_mul_of_cube_cover q m (max D₀.topFanIn D₁.topFanIn) G.card
    E₀.card E₁.card hq hm (card_good_le_bounded_degree_monoms K m ((q - 1) * t) G Q hQ_deg hQ_eq)
    hcover (hE₀_card.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))))
    (hE₁_card.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _))))

/-- **Grigoriev–Karpinski / Grigoriev–Razborov exponential lower bound for `dualSymmPoly`**:
any unrestricted depth-3 circuit over a finite field `K` (`|K| = q`) functionally computing
`dualSymmPoly K m` on `K ^ (m + 1)` requires top fan-in at least
`4 ^ (m / (10000 * q ^ 2)) / 4`. -/
theorem DepthThreeCircuit.lower_bound_dualSymmPoly (K : Type u) [Field K] [Fintype K]
    {m : ℕ} (hm : 10000 * (Fintype.card K) ^ 2 ≤ m)
    (D : DepthThreeCircuit K (Fin (m + 1)))
    (hD : ∀ x : Fin (m + 1) → K, eval x D.polynomial = eval x (dualSymmPoly K m)) :
    4 ^ (m / (10000 * (Fintype.card K) ^ 2)) ≤ 4 * D.topFanIn := by
  let D₀ := D.restrictLast (0 : K)
  let D₁ := D.restrictLast (1 : K)
  have hD₀ : ∀ y, eval y D₀.polynomial = eval (Fin.snoc y 0) (dualSymmPoly K m) := fun y => by
    rw [DepthThreeCircuit.eval_restrictLast]
    exact hD (Fin.snoc y 0)
  have hD₁ : ∀ y, eval y D₁.polynomial = eval (Fin.snoc y 1) (dualSymmPoly K m) := fun y => by
    rw [DepthThreeCircuit.eval_restrictLast]
    exact hD (Fin.snoc y 1)
  have hmain := exists_quad_totalDegree_approx K m hm D₀ D₁
    (fun y => eval (Fin.snoc y 0) (dualSymmPoly K m))
    (fun y => eval (Fin.snoc y 1) (dualSymmPoly K m))
    1 (quadAlpha K) 1 hD₀ hD₁ (fun y => by
      simpa using eval_dualSymmPoly_quad K m y)
  have htop : max D₀.topFanIn D₁.topFanIn = D.topFanIn := by
    rw [DepthThreeCircuit.topFanIn_restrictLast, DepthThreeCircuit.topFanIn_restrictLast, max_self]
  rwa [htop] at hmain

/-- Any `SPCircuit` of `productDepth ≤ 1` functionally computing `dualSymmPoly K m` requires
`4 ^ (m / (10000 * q ^ 2)) ≤ 4 * (C.size + 1)`. -/
theorem SPCircuit.lower_bound_dualSymmPoly_productDepth_le_one
    (K : Type u) [Field K] [Fintype K] {m : ℕ}
    (hm : 10000 * (Fintype.card K) ^ 2 ≤ m)
    (C : SPCircuit K (m + 1)) (hC : C.productDepth ≤ 1)
    (hC_eval : ∀ x : Fin (m + 1) → K, eval x C.polynomial = eval x (dualSymmPoly K m)) :
    4 ^ (m / (10000 * (Fintype.card K) ^ 2)) ≤ 4 * (C.size + 1) := by
  obtain ⟨D, hD_size, hD_poly⟩ := C.exists_depthThreeCircuit_of_productDepth_le_one hC
  have hlb := D.lower_bound_dualSymmPoly K hm fun x => by
    rw [hD_poly]
    exact hC_eval x
  exact hlb.trans (Nat.mul_le_mul_left 4 hD_size)

/-- Two-state prefix polynomial computing `(mod3 ≡ 1 or 2, mod3 ≢ 0)` on `{0, 1} ^ m`. -/
private noncomputable def modThreeAux (K : Type u) [CommRing K] (m : ℕ) :
    ℕ → MvPolynomial (Fin m) K × MvPolynomial (Fin m) K
  | 0 => (1, 0)
  | k + 1 =>
    if h : k < m then
      let p := modThreeAux K m k
      let xi : MvPolynomial (Fin m) K := X ⟨k, h⟩
      (p.1 * (1 - xi) - p.2 * xi, p.2 * (1 - xi) + (p.1 - p.2) * xi)
    else modThreeAux K m k

/-- The Boolean `MOD_3` indicator polynomial on `m` variables over a ring `K`: over `F_2`
(`|K| = 2`), `eval x (modThree K m)` equals `0` if `3 ∣ wt(x)` and `1` otherwise. -/
noncomputable def modThree (K : Type u) [CommRing K] (m : ℕ) : MvPolynomial (Fin m) K :=
  (modThreeAux K m m).2

private def hammingWeight {K : Type u} [CommRing K] [DecidableEq K] {n : ℕ}
    (x : Fin n → K) : ℕ :=
  ∑ i : Fin n, if x i = 1 then (1 : ℕ) else 0

private theorem hammingWeight_snoc {K : Type u} [CommRing K] [DecidableEq K] {n : ℕ}
    (x : Fin n → K) (a : K) :
    hammingWeight (Fin.snoc x a) = hammingWeight x + (if a = 1 then 1 else 0) := by
  simp only [hammingWeight, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private theorem eq_zero_or_eq_one_of_card_eq_two {K : Type u} [Field K] [Fintype K]
    (hq : Fintype.card K = 2) (a : K) : a = 0 ∨ a = 1 := by
  classical
  have hu : ({0, 1} : Finset K) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair zero_ne_one, hq])
  have ha : a ∈ ({0, 1} : Finset K) := hu ▸ Finset.mem_univ a
  exact (Finset.mem_insert.mp ha).imp id Finset.mem_singleton.mp

private theorem two_eq_zero_of_card_eq_two {K : Type u} [Field K] [Fintype K]
    (hq : Fintype.card K = 2) : (2 : K) = 0 := by
  simpa [hq] using FiniteField.cast_card_eq_zero K

private def modThreePair {K : Type u} [CommRing K] (w : ℕ) : K × K :=
  if w % 3 = 0 then (1, 0) else if w % 3 = 1 then (0, 1) else (1, 1)

private theorem modThreePair_succ {K : Type u} [Field K] [Fintype K]
    (hq : Fintype.card K = 2) (w : ℕ) :
    let p := modThreePair (K := K) w
    modThreePair (K := K) (w + 1) = (-p.2, p.1 - p.2) := by
  have hneg1 : (-1 : K) = 1 := by linear_combination -(two_eq_zero_of_card_eq_two hq)
  dsimp only [modThreePair]
  have hcases : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · simp [h0, show (w + 1) % 3 = 1 by omega]
  · simp [h1, show (w + 1) % 3 = 2 by omega, hneg1]
  · simp [h2, show (w + 1) % 3 = 0 by omega, hneg1]

private theorem eval_modThreeAux_of_card_eq_two {K : Type u} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K = 2) (m k : ℕ) (hk : k ≤ m) (x : Fin m → K) :
    (eval x (modThreeAux K m k).1, eval x (modThreeAux K m k).2) =
      modThreePair (∑ i : Fin m, if (i : ℕ) < k then (if x i = 1 then (1 : ℕ) else 0) else 0) := by
  classical
  induction k with
  | zero => simp [modThreeAux, modThreePair]
  | succ k ih =>
    have hk_lt : k < m := hk
    let i₀ : Fin m := ⟨k, hk_lt⟩
    let w_prev := ∑ i : Fin m, if (i : ℕ) < k then (if x i = 1 then (1 : ℕ) else 0) else 0
    have hw_eq : (∑ i : Fin m, if (i : ℕ) < k + 1 then (if x i = 1 then (1 : ℕ) else 0) else 0) =
        w_prev + if x i₀ = 1 then 1 else 0 := by
      dsimp only [w_prev]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hrest :
          ∑ i ∈ Finset.univ.erase i₀,
            (if (i : ℕ) < k + 1 then (if x i = 1 then (1 : ℕ) else 0) else 0) =
          ∑ i ∈ Finset.univ.erase i₀,
            (if (i : ℕ) < k then (if x i = 1 then (1 : ℕ) else 0) else 0) :=
        Finset.sum_congr rfl fun i hi => by
          have hne : (i : ℕ) ≠ k := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          simp [show (i : ℕ) < k + 1 ↔ (i : ℕ) < k by omega]
      simp only [i₀, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, lt_self_iff_false, zero_add]
      rw [hrest, add_comm]
    have ihk := ih (by omega)
    have hstep1 : eval x (modThreeAux K m (k + 1)).1 =
        eval x (modThreeAux K m k).1 * (1 - x i₀) - eval x (modThreeAux K m k).2 * x i₀ := by
      simp [modThreeAux, hk_lt, i₀]
    have hstep2 : eval x (modThreeAux K m (k + 1)).2 =
        eval x (modThreeAux K m k).2 * (1 - x i₀) +
          (eval x (modThreeAux K m k).1 - eval x (modThreeAux K m k).2) * x i₀ := by
      simp [modThreeAux, hk_lt, i₀]
    rw [hw_eq, hstep1, hstep2]
    rcases eq_zero_or_eq_one_of_card_eq_two hq (x i₀) with hx0 | hx1
    · rw [hx0]
      simpa [zero_ne_one] using ihk
    · rw [hx1]
      simp only [↓reduceIte, modThreePair_succ hq w_prev]
      have h1 : eval x (modThreeAux K m k).1 = (modThreePair w_prev).1 := congrArg Prod.fst ihk
      have h2 : eval x (modThreeAux K m k).2 = (modThreePair w_prev).2 := congrArg Prod.snd ihk
      ext
      · dsimp only; rw [h2]; ring
      · dsimp only; rw [h1, h2]; ring

theorem eval_modThree_of_card_eq_two {K : Type u} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K = 2) (m : ℕ) (x : Fin m → K) :
    eval x (modThree K m) =
      if (∑ i : Fin m, if x i = 1 then (1 : ℕ) else 0) % 3 = 0 then 0 else 1 := by
  have h := congrArg Prod.snd (eval_modThreeAux_of_card_eq_two hq m m le_rfl x)
  have hw_eq : (∑ i : Fin m, if (i : ℕ) < m then (if x i = 1 then (1 : ℕ) else 0) else 0) =
      ∑ i : Fin m, if x i = 1 then (1 : ℕ) else 0 :=
    Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  rw [hw_eq] at h
  dsimp only [modThree, modThreePair] at h ⊢
  split_ifs at h ⊢ <;> exact h

private theorem dualChar_zero_ne_one_of_card_eq_two {K : Type u} [Field K] [Fintype K]
    (hq : Fintype.card K = 2) :
    (dualChar K 0 : QuadExt K) ≠ (dualChar K 1 : QuadExt K) := by
  intro heq
  let i1 : Fin (Fintype.card K) := ⟨1, by omega⟩
  have hB_monic := (dualBasisB_monic_natDegree K i1).1
  have hB_deg : (dualBasisB K i1).natDegree = 1 := (dualBasisB_monic_natDegree K i1).2
  have hH_deg : (dualBasisH K i1).natDegree = 0 := by
    have hle := dualBasisH_natDegree_le K i1
    have hval : (i1 : ℕ) = 1 := rfl
    omega
  have hB_eq : dualBasisB K i1 = Polynomial.X + Polynomial.C ((dualBasisB K i1).coeff 0) := by
    have hlc : (dualBasisB K i1).coeff 1 = 1 := by
      rw [← hB_deg]
      exact hB_monic.leadingCoeff
    ext n
    rcases n with _ | _ | n
    · simp
    · simp [hlc]
    · have hlt : (dualBasisB K i1).natDegree < n + 2 := by rw [hB_deg]; omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt,
        Polynomial.coeff_X_of_ne_one (show n + 1 + 1 ≠ 1 by omega)]
  have hH_eq : dualBasisH K i1 = Polynomial.C ((dualBasisH K i1).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hH_deg
  have ev0 := dualBasis_eval K i1 (0 : K)
  have ev1 := dualBasis_eval K i1 (1 : K)
  rw [hB_eq, hH_eq] at ev0 ev1
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, map_zero, map_one,
    zero_add] at ev0 ev1
  rw [heq] at ev0
  have h01 : (1 : QuadExt K) = 0 := by linear_combination ev1 - ev0
  exact one_ne_zero h01

private theorem eval_restrictLast_twice_modThree {K : Type u} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K = 2) {m : ℕ} (D : DepthThreeCircuit K (Fin (m + 1 + 1)))
    (hD : ∀ x : Fin (m + 1 + 1) → K, eval x D.polynomial = eval x (modThree K (m + 1 + 1)))
    (b : K) (y : Fin m → K) :
    eval y ((D.restrictLast b).restrictLast b).polynomial =
      if (hammingWeight y + (if b = 1 then 2 else 0)) % 3 = 0 then 0 else 1 := by
  let y1 : Fin (m + 1) → K := Fin.snoc y b
  let y11 : Fin (m + 1 + 1) → K := Fin.snoc y1 b
  rw [DepthThreeCircuit.eval_restrictLast, DepthThreeCircuit.eval_restrictLast]
  change eval y11 D.polynomial = _
  rw [hD y11, eval_modThree_of_card_eq_two hq]
  have hwt : (∑ i : Fin (m + 1 + 1), if y11 i = 1 then 1 else 0) =
      hammingWeight y + (if b = 1 then 2 else 0) := by
    change hammingWeight y11 = _
    dsimp only [y11, y1]
    rw [hammingWeight_snoc, hammingWeight_snoc]
    split_ifs <;> omega
  rw [hwt]

private noncomputable def dualCharRatio (K : Type u) [Field K] [Fintype K] : QuadExt K :=
  (dualChar K 1 : QuadExt K) * (dualChar K 0 : QuadExt K)⁻¹

private theorem dualChar_ratio_cube_root_of_card_eq_two {K : Type u} [Field K] [Fintype K]
    (hq : Fintype.card K = 2) :
    dualCharRatio K ^ 3 = 1 ∧ dualCharRatio K ^ 2 = 1 + dualCharRatio K := by
  set ζ := dualCharRatio K
  have hφ0_ne : (dualChar K 0 : QuadExt K) ≠ 0 := (dualChar K 0).ne_zero
  have hζ_ne0 : ζ ≠ 0 := mul_ne_zero (dualChar K 1).ne_zero (inv_ne_zero hφ0_ne)
  have hζ_ne1 : ζ ≠ 1 := fun heq => dualChar_zero_ne_one_of_card_eq_two hq (by
    calc (dualChar K 0 : QuadExt K) = 1 * (dualChar K 0 : QuadExt K) := (one_mul _).symm
      _ = ζ * (dualChar K 0 : QuadExt K) := by rw [heq]
      _ = (dualChar K 1 : QuadExt K) *
            ((dualChar K 0 : QuadExt K)⁻¹ * (dualChar K 0 : QuadExt K)) := by
          dsimp only [ζ, dualCharRatio]; ring
      _ = (dualChar K 1 : QuadExt K) := by rw [inv_mul_cancel₀ hφ0_ne, mul_one])
  have hζ_cube : ζ ^ 3 = 1 := by
    have hcard : Fintype.card (QuadExt K) - 1 = 3 := by rw [card_quadExt, hq]; decide
    simpa [hcard] using FiniteField.pow_card_sub_one_eq_one ζ hζ_ne0
  have hζ_quad : ζ ^ 2 + ζ + 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hζ_cube : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0)).resolve_left
      (sub_ne_zero.mpr hζ_ne1)
  have h2_quad : (2 : QuadExt K) = 0 := by
    simpa [map_ofNat] using congrArg (quadEmbed K) (two_eq_zero_of_card_eq_two hq)
  exact ⟨hζ_cube, by linear_combination hζ_quad - (1 + ζ) * h2_quad⟩

private theorem dualChar_prod_eq_modThree_of_card_eq_two {K : Type u} [Field K] [Fintype K]
    (hq : Fintype.card K = 2) (m : ℕ) (y : Fin m → K) :
    ((dualChar K 0 : QuadExt K) ^ m) * (quadEmbed K (eval y (modThreeAux K m m).1) +
        dualCharRatio K *
          quadEmbed K (eval y (modThreeAux K m m).2 - 0 * eval y (modThreeAux K m m).1)) =
      ∏ i : Fin m, (dualChar K (y i) : QuadExt K) := by
  classical
  obtain ⟨hζ_cube, hζ_sq⟩ := dualChar_ratio_cube_root_of_card_eq_two hq
  have hprod_eq : (∏ i : Fin m, (dualChar K (y i) : QuadExt K)) =
      (dualChar K 0 : QuadExt K) ^ m * ∏ i : Fin m, (if y i = 1 then dualCharRatio K else 1) := by
    have hterm (i : Fin m) : (dualChar K (y i) : QuadExt K) =
        (dualChar K 0 : QuadExt K) * (if y i = 1 then dualCharRatio K else 1) := by
      rcases eq_zero_or_eq_one_of_card_eq_two hq (y i) with h0 | h1
      · simp [h0, zero_ne_one]
      · simp only [h1, ↓reduceIte, dualCharRatio]
        rw [mul_left_comm, mul_inv_cancel₀ (dualChar K 0).ne_zero, mul_one]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hpow_wt : (∏ i : Fin m, if y i = 1 then dualCharRatio K else 1) =
      dualCharRatio K ^ (hammingWeight y % 3) := by
    have hwt : (∏ i : Fin m, if y i = 1 then dualCharRatio K else 1) =
        dualCharRatio K ^ hammingWeight y := by
      dsimp only [hammingWeight]
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]
        split_ifs <;> simp
    rw [hwt]
    conv_lhs => rw [← Nat.div_add_mod (hammingWeight y) 3, pow_add, pow_mul, hζ_cube, one_pow,
      one_mul]
  simp only [zero_mul, sub_zero]
  rw [hprod_eq, hpow_wt]
  congr 1
  have haux := eval_modThreeAux_of_card_eq_two hq m m le_rfl y
  have hw_eq : (∑ i : Fin m, if (i : ℕ) < m then (if y i = 1 then (1 : ℕ) else 0) else 0) =
      hammingWeight y := Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  rw [hw_eq] at haux
  have h1 : eval y (modThreeAux K m m).1 = (modThreePair (hammingWeight y)).1 :=
    congrArg Prod.fst haux
  have h2 : eval y (modThreeAux K m m).2 = (modThreePair (hammingWeight y)).2 :=
    congrArg Prod.snd haux
  have hmod_cases : hammingWeight y % 3 = 0 ∨ hammingWeight y % 3 = 1 ∨
      hammingWeight y % 3 = 2 := by omega
  rcases hmod_cases with h0 | h1m | h2m
  · rw [h1, h2]
    simp [modThreePair, h0]
  · rw [h1, h2]
    simp [modThreePair, h1m]
  · rw [h1, h2]
    simp [modThreePair, h2m, hζ_sq]

/-- **Grigoriev–Razborov exponential lower bound for `MOD_3` over `F_2`**: any unrestricted
depth-3 arithmetic circuit over a 2-element field `K` (`|K| = 2`) functionally computing
`modThree K n` on `K ^ n` requires top fan-in at least `4 ^ ((n - 2) / 40000) / 4`. -/
theorem DepthThreeCircuit.lower_bound_modThree_of_card_eq_two {K : Type u} [Field K] [Fintype K]
    (hq : Fintype.card K = 2) {n : ℕ} (hn : 40002 ≤ n)
    (D : DepthThreeCircuit K (Fin n))
    (hD : ∀ x : Fin n → K, eval x D.polynomial = eval x (modThree K n)) :
    4 ^ ((n - 2) / 40000) ≤ 4 * D.topFanIn := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 + 1 := ⟨n - 2, by omega⟩
  have hm : 10000 * (Fintype.card K) ^ 2 ≤ m := by rw [hq]; omega
  let D₀ : DepthThreeCircuit K (Fin m) := (D.restrictLast (1 : K)).restrictLast (1 : K)
  let D₁ : DepthThreeCircuit K (Fin m) := (D.restrictLast (0 : K)).restrictLast (0 : K)
  let f₀ : (Fin m → K) → K := fun y => eval y (modThreeAux K m m).1
  let f₁ : (Fin m → K) → K := fun y => eval y (modThreeAux K m m).2
  have haux_eq (y : Fin m → K) :
      (f₀ y, f₁ y) = modThreePair (hammingWeight y) := by
    have h := eval_modThreeAux_of_card_eq_two hq m m le_rfl y
    have hw : (∑ i : Fin m, if (i : ℕ) < m then (if y i = 1 then (1 : ℕ) else 0) else 0) =
        hammingWeight y := Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    rwa [hw] at h
  have hD₀ : ∀ y, eval y D₀.polynomial = f₀ y := fun y => by
    have hf₀ : f₀ y = (modThreePair (hammingWeight y)).1 := congrArg Prod.fst (haux_eq y)
    rw [eval_restrictLast_twice_modThree hq D hD 1 y, hf₀]
    dsimp only [modThreePair]
    have hcases : hammingWeight y % 3 = 0 ∨ hammingWeight y % 3 = 1 ∨
        hammingWeight y % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · simp [h0, show (hammingWeight y + 2) % 3 ≠ 0 by omega]
    · simp [h1, show (hammingWeight y + 2) % 3 = 0 by omega]
    · simp [h2, show (hammingWeight y + 2) % 3 ≠ 0 by omega]
  have hD₁ : ∀ y, eval y D₁.polynomial = f₁ y := fun y => by
    have hf₁ : f₁ y = (modThreePair (hammingWeight y)).2 := congrArg Prod.snd (haux_eq y)
    rw [eval_restrictLast_twice_modThree hq D hD 0 y, hf₁]
    simp only [zero_ne_one, ↓reduceIte, add_zero, modThreePair]
    split_ifs <;> rfl
  let φ0 : QuadExt K := (dualChar K 0 : QuadExt K)
  let ζ : QuadExt K := (dualChar K 1 : QuadExt K) * φ0⁻¹
  have hmain := exists_quad_totalDegree_approx K m hm D₀ D₁ f₀ f₁ (φ0 ^ m) ζ 0 hD₀ hD₁
    (dualChar_prod_eq_modThree_of_card_eq_two hq m)
  have htop : max D₀.topFanIn D₁.topFanIn = D.topFanIn := by
    simp [D₀, D₁, DepthThreeCircuit.topFanIn_restrictLast]
  have hsub_eq : (m + 1 + 1 - 2) / 40000 = m / (10000 * (Fintype.card K) ^ 2) := by
    rw [hq, show m + 1 + 1 - 2 = m by omega, show 10000 * 2 ^ 2 = 40000 by decide]
  rwa [htop, ← hsub_eq] at hmain

/-- Any `SPCircuit` of `productDepth ≤ 1` functionally computing `modThree K n` over `F_2`
requires `4 ^ ((n - 2) / 40000) ≤ 4 * (C.size + 1)`. -/
theorem SPCircuit.lower_bound_modThree_of_card_eq_two_productDepth_le_one
    {K : Type u} [Field K] [Fintype K] (hq : Fintype.card K = 2) {n : ℕ} (hn : 40002 ≤ n)
    (C : SPCircuit K n) (hC : C.productDepth ≤ 1)
    (hC_eval : ∀ x : Fin n → K, eval x C.polynomial = eval x (modThree K n)) :
    4 ^ ((n - 2) / 40000) ≤ 4 * (C.size + 1) := by
  obtain ⟨D, hD_size, hD_poly⟩ := C.exists_depthThreeCircuit_of_productDepth_le_one hC
  have hlb := D.lower_bound_modThree_of_card_eq_two hq hn fun x => by
    rw [hD_poly]
    exact hC_eval x
  exact hlb.trans (Nat.mul_le_mul_left 4 hD_size)

end DualSymmetricAndMod3

end Cslib.Circuits.Arithmetic

/-! ### Polynomial-size width-2 ABP for `dualSymmPoly` and Det/Perm lower bounds -/

namespace Cslib.Circuits.Arithmetic

open MvPolynomial

section ABPHierarchy

/-- Padding monotonicity for `IsSubstABP`: any polynomial with a size-`k₁` specialization ABP
also has one of any larger size `k₂ ≥ k₁`. -/
private theorem isSubstABP_mono {K : Type*} [CommRing K] {σ : Type*}
    {k₁ k₂ : ℕ} {P : MvPolynomial σ K} (hk : k₁ ≤ k₂) (h : IsSubstABP k₁ P) :
    IsSubstABP k₂ P := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simpa using h
  | succ d ih =>
    have h' := (ih (by omega)).add (IsSubstABP.of_isSubstEntry (IsSubstEntry.zero))
    simpa [add_zero, Nat.add_assoc] using h'

private theorem isSubstABP_list_foldr {K : Type*} [CommRing K] {σ : Type*}
    {s : ℕ} {op : MvPolynomial σ K → MvPolynomial σ K → MvPolynomial σ K}
    {u : MvPolynomial σ K} (hu : IsSubstABP 0 u)
    (hop : ∀ {k₁ k₂ a b}, IsSubstABP k₁ a → IsSubstABP k₂ b → IsSubstABP (k₁ + k₂ + 1) (op a b))
    (L : List (MvPolynomial σ K)) (hL : ∀ p ∈ L, IsSubstABP s p) :
    IsSubstABP (L.length * (s + 1)) (L.foldr op u) := by
  induction L with
  | nil => simpa using hu
  | cons p ps ih =>
    have hm := hop (hL p (by simp)) (ih fun q hq => hL q (by simp [hq]))
    have hlen : s + ps.length * (s + 1) + 1 = (ps.length + 1) * (s + 1) := by ring
    simpa [hlen] using hm

/-- List product of uniform `IsSubstABP s` polynomials has `IsSubstABP (L.length * (s + 1))`. -/
private theorem isSubstABP_list_prod {K : Type*} [CommRing K] {σ : Type*}
    {s : ℕ} (L : List (MvPolynomial σ K)) (hL : ∀ p ∈ L, IsSubstABP s p) :
    IsSubstABP (L.length * (s + 1)) L.prod := by
  simpa [List.prod_eq_foldr] using isSubstABP_list_foldr
    (IsSubstABP.of_isSubstEntry IsSubstEntry.one) (fun ha hb => ha.mul hb) L hL

/-- List sum of uniform `IsSubstABP s` polynomials has `IsSubstABP (L.length * (s + 1))`. -/
private theorem isSubstABP_list_sum {K : Type*} [CommRing K] {σ : Type*}
    {s : ℕ} (L : List (MvPolynomial σ K)) (hL : ∀ p ∈ L, IsSubstABP s p) :
    IsSubstABP (L.length * (s + 1)) L.sum := by
  simpa [List.sum_eq_foldr] using isSubstABP_list_foldr
    (IsSubstABP.of_isSubstEntry IsSubstEntry.zero) (fun ha hb => ha.add hb) L hL

private theorem isSubstABP_const_mul_lagrangeInd {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] {m : ℕ} (c : K) (i : Fin m) (a : K) :
    IsSubstABP (2 * Fintype.card K - 1) (C c * lagrangeInd K i a) := by
  let S : Finset K := Finset.univ.erase a
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hS_card : S.card = Fintype.card K - 1 := Finset.card_erase_of_mem (Finset.mem_univ a)
  let eS : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let L : List (MvPolynomial (Fin m) K) := List.ofFn fun j => X i - C (eS.symm j).val
  have hL_len : L.length = Fintype.card K - 1 := by simp [L, hS_card]
  have hL_abp : ∀ p ∈ L, IsSubstABP 1 p := by
    intro p hp
    simp only [L, List.mem_ofFn] at hp
    obtain ⟨j, rfl⟩ := hp
    have hsub := (IsSubstABP.of_isSubstEntry (IsSubstEntry.X i)).add
      (IsSubstABP.of_isSubstEntry (IsSubstEntry.C (-(eS.symm j).val)))
    simpa [sub_eq_add_neg, map_neg] using hsub
  have hprod_abp : IsSubstABP (2 * Fintype.card K - 2) L.prod := by
    have h := isSubstABP_list_prod L hL_abp
    have hlen : L.length * (1 + 1) = 2 * Fintype.card K - 2 := by rw [hL_len]; omega
    rwa [hlen] at h
  have hprod_eq : L.prod = ∏ r ∈ S, (X i - C r) := by
    rw [List.prod_ofFn, Fintype.prod_equiv eS.symm (fun j => X i - C (eS.symm j).val)
      (fun r : S => X i - C r.val) (fun _ => rfl), Finset.prod_coe_sort S fun r => X i - C r]
  have hmul : IsSubstABP (0 + (2 * Fintype.card K - 2) + 1) (C (-c) * L.prod) :=
    (IsSubstABP.of_isSubstEntry (IsSubstEntry.C (-c))).mul hprod_abp
  have hsz : 0 + (2 * Fintype.card K - 2) + 1 = 2 * Fintype.card K - 1 := by omega
  have hpoly : C (-c) * L.prod = C c * lagrangeInd K i a := by
    rw [hprod_eq, lagrangeInd, map_neg, neg_mul, mul_neg]
  rw [hsz, hpoly] at hmul
  exact hmul

private theorem isSubstABP_sum_lagrangeInd {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] {m : ℕ} (α : K → K) (i : Fin m) :
    IsSubstABP (2 * (Fintype.card K) ^ 2) (∑ a : K, C (α a) * lagrangeInd K i a) := by
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  let eK : K ≃ Fin q := Fintype.equivFin K
  let L : List (MvPolynomial (Fin m) K) :=
    List.ofFn fun j => C (α (eK.symm j)) * lagrangeInd K i (eK.symm j)
  have hL_abp : ∀ p ∈ L, IsSubstABP (2 * q - 1) p := by
    intro p hp
    simp only [L, List.mem_ofFn] at hp
    obtain ⟨j, rfl⟩ := hp
    exact isSubstABP_const_mul_lagrangeInd (α (eK.symm j)) i (eK.symm j)
  have hsum := isSubstABP_list_sum L hL_abp
  have hlen : L.length * ((2 * q - 1) + 1) = 2 * (Fintype.card K) ^ 2 := by
    simp only [L, List.length_ofFn]
    have h2q : (2 * q - 1) + 1 = 2 * q := by omega
    rw [h2q]
    change q * (2 * q) = 2 * q ^ 2
    ring
  have hpoly : L.sum = ∑ a : K, C (α a) * lagrangeInd K i a := by
    rw [List.sum_ofFn, Fintype.sum_equiv eK.symm
      (fun j => C (α (eK.symm j)) * lagrangeInd K i (eK.symm j))
      (fun a => C (α a) * lagrangeInd K i a) (fun _ => rfl)]
  rw [hlen, hpoly] at hsum
  exact hsum

/-- Each `dualA0Poly K i` is computed by a uniform size-`2 * (Fintype.card K)^2` `IsSubstABP`. -/
private theorem isSubstABP_dualA0Poly {K : Type*} [Field K] [Fintype K] {m : ℕ} (i : Fin m) :
    IsSubstABP (2 * (Fintype.card K) ^ 2) (dualA0Poly K i) :=
  @isSubstABP_sum_lagrangeInd K _ _ (Classical.decEq K) m (dualAlpha0 K) i

/-- Each `dualA1Poly K i` is computed by a uniform size-`2 * (Fintype.card K)^2` `IsSubstABP`. -/
private theorem isSubstABP_dualA1Poly {K : Type*} [Field K] [Fintype K] {m : ℕ} (i : Fin m) :
    IsSubstABP (2 * (Fintype.card K) ^ 2) (dualA1Poly K i) :=
  @isSubstABP_sum_lagrangeInd K _ _ (Classical.decEq K) m (dualAlpha1 K) i

private def IsSubstABP2 {K : Type*} [CommRing K] {σ : Type*} (n : ℕ)
    (P₀ P₁ : MvPolynomial σ K) : Prop :=
  ∃ (N : Matrix (Fin (n + 3)) (Fin (n + 3)) (MvPolynomial σ K))
    (q : Fin (n + 3) → MvPolynomial σ K),
    IsSubstMatrix N ∧ (∀ i j, j ≤ i → N i j = 0) ∧
      q = Pi.single 0 1 + Matrix.vecMul q N ∧
      q ⟨n + 1, by omega⟩ = P₀ ∧ q ⟨n + 2, by omega⟩ = P₁

private theorem abp2_init {K : Type*} [CommRing K] {σ : Type*} :
    IsSubstABP2 (K := K) (σ := σ) 0 1 0 := by
  refine ⟨Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0,
    fun i => if i = 2 then 0 else 1, fun i j => ?_, fun i j hji => ?_, ?_, rfl, rfl⟩
  · simp only [Matrix.of_apply]
    split_ifs <;> [exact .one; exact .zero]
  · exact ite_eq_right fun ⟨hi, hj⟩ => absurd (hi ▸ hj ▸ hji) (by decide)
  · refine funext fun i => ?_
    fin_cases i <;> simp [Matrix.vecMul, dotProduct]

private theorem IsSubstABP2.rename {K : Type*} [CommRing K] {σ τ : Type*} (f : σ → τ)
    {n : ℕ} {P₀ P₁ : MvPolynomial σ K} (h : IsSubstABP2 n P₀ P₁) :
    IsSubstABP2 n (MvPolynomial.rename f P₀) (MvPolynomial.rename f P₁) := by
  obtain ⟨N, q, hM, hN, hq, hP₀, hP₁⟩ := h
  refine ⟨N.map (MvPolynomial.rename f), MvPolynomial.rename f ∘ q, fun i j => ?_,
    fun i j hji => ?_, ?_, by simp [hP₀], by simp [hP₁]⟩
  · obtain ⟨s, hs⟩ := hM i j
    rcases s with k | c
    · refine ⟨Sum.inl (f k), ?_⟩
      simpa using congrArg (MvPolynomial.rename f) hs
    · refine ⟨Sum.inr c, ?_⟩
      simpa using congrArg (MvPolynomial.rename f) hs
  · simp [hN i j hji]
  · funext i
    have hi := congrArg (MvPolynomial.rename f) (congrFun hq i)
    simp only [Function.comp_apply, Pi.add_apply, map_add, Matrix.vecMul, dotProduct,
      map_sum, map_mul, Matrix.map_apply] at hi ⊢
    by_cases hi0 : i = 0
    · simpa [hi0] using hi
    · simpa [hi0] using hi

private def pair2 : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv

private def abp2Equiv (n s : ℕ) :
    Fin (n + 3) ⊕ ((Fin 4 × Fin (s + 1)) ⊕ Fin 2) ≃ Fin ((n + 4 * s + 6) + 3) :=
  ((Equiv.refl (Fin (n + 3))).sumCongr
    ((finProdFinEquiv.sumCongr (Equiv.refl (Fin 2))).trans finSumFinEquiv)).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

private noncomputable def abp2Raw {K : Type*} [CommRing K] {σ : Type*} {n s : ℕ}
    (N : Matrix (Fin (n + 3)) (Fin (n + 3)) (MvPolynomial σ K))
    (Nt : Fin 4 → Matrix (Fin (s + 2)) (Fin (s + 2)) (MvPolynomial σ K)) :
    Matrix (Fin (n + 3) ⊕ ((Fin 4 × Fin (s + 1)) ⊕ Fin 2))
      (Fin (n + 3) ⊕ ((Fin 4 × Fin (s + 1)) ⊕ Fin 2)) (MvPolynomial σ K) :=
  Matrix.of fun x y =>
    match x, y with
    | .inl i, .inl j => N i j
    | .inl i, .inr (.inl (t, b)) =>
      let a := (pair2.symm t).1
      if i = (if a = 0 then ⟨n + 1, by omega⟩ else ⟨n + 2, by omega⟩) then
        Nt t 0 b.succ
      else 0
    | .inl _, .inr (.inr _) => 0
    | .inr (.inl _), .inl _ => 0
    | .inr (.inl (t₁, b₁)), .inr (.inl (t₂, b₂)) =>
      if t₁ = t₂ then Nt t₁ b₁.succ b₂.succ else 0
    | .inr (.inl (t, b)), .inr (.inr c) =>
      if b = Fin.last s ∧ (pair2.symm t).2 = c then 1 else 0
    | .inr (.inr _), _ => 0

private theorem single_zero_equiv_apply {α R : Type*} [DecidableEq α] [Zero R] [One R] {m : ℕ}
    (e : α ≃ Fin (m + 1)) {a₀ : α} (he0 : e a₀ = 0) (y : α) :
    (Pi.single 0 (1 : R) : Fin (m + 1) → R) (e y) = if y = a₀ then 1 else 0 := by
  by_cases hy : y = a₀
  · subst hy; rw [he0, Pi.single_eq_same]; simp only [↓reduceIte]
  · have hne : e y ≠ 0 := by rw [← he0]; exact fun h => hy (e.injective h)
    rw [Pi.single_eq_of_ne hne]; simp only [hy, ↓reduceIte]

private theorem vecMul_submatrix_equiv {α β R : Type*} [Fintype α] [Fintype β] [CommSemiring R]
    (e : α ≃ β) (r₀ : α → R) (M : Matrix α α R) (y : α) :
    Matrix.vecMul (r₀ ∘ e.symm) (M.submatrix e.symm e.symm) (e y) = Matrix.vecMul r₀ M y := by
  rw [Matrix.vecMul, dotProduct, Matrix.vecMul, dotProduct]
  rw [← Fintype.sum_equiv e (fun x => (r₀ ∘ e.symm) (e x) * M.submatrix e.symm e.symm (e x) (e y))
    (fun i => (r₀ ∘ e.symm) i * M.submatrix e.symm e.symm i (e y)) (fun _ => rfl)]
  exact Finset.sum_congr rfl fun x _ => by simp

private theorem abp2Raw_isSubstMatrix {K : Type*} [CommRing K] {σ : Type*} {n s : ℕ}
    {N : Matrix (Fin (n + 3)) (Fin (n + 3)) (MvPolynomial σ K)}
    {Nt : Fin 4 → Matrix (Fin (s + 2)) (Fin (s + 2)) (MvPolynomial σ K)}
    (hM : IsSubstMatrix N) (hMt : ∀ t, IsSubstMatrix (Nt t)) :
    IsSubstMatrix ((abp2Raw N Nt).submatrix (abp2Equiv n s).symm (abp2Equiv n s).symm) := by
  intro i j
  obtain ⟨x, rfl⟩ := (abp2Equiv n s).surjective i
  obtain ⟨y, rfl⟩ := (abp2Equiv n s).surjective j
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rcases x with i' | ⟨⟨t₁, b₁⟩ | c₁⟩ <;> rcases y with j' | ⟨⟨t₂, b₂⟩ | c₂⟩
  · exact hM i' j'
  · dsimp only [abp2Raw, Matrix.of_apply]
    split_ifs <;> first | exact hMt t₂ 0 b₂.succ | exact .zero
  · exact .zero
  · exact .zero
  · dsimp only [abp2Raw, Matrix.of_apply]
    split_ifs with ht
    · exact hMt t₁ b₁.succ b₂.succ
    · exact .zero
  · dsimp only [abp2Raw, Matrix.of_apply]
    split_ifs <;> [exact .one; exact .zero]
  · exact .zero
  · exact .zero
  · exact .zero

private theorem abp2Raw_strictlyUpper {K : Type*} [CommRing K] {σ : Type*} {n s : ℕ}
    {N : Matrix (Fin (n + 3)) (Fin (n + 3)) (MvPolynomial σ K)}
    {Nt : Fin 4 → Matrix (Fin (s + 2)) (Fin (s + 2)) (MvPolynomial σ K)}
    (hN : ∀ i j, j ≤ i → N i j = 0) (hNt : ∀ t i j, j ≤ i → Nt t i j = 0)
    (i j : Fin ((n + 4 * s + 6) + 3)) (hji : j ≤ i) :
    ((abp2Raw N Nt).submatrix (abp2Equiv n s).symm (abp2Equiv n s).symm) i j = 0 := by
  let e := abp2Equiv n s
  obtain ⟨x, rfl⟩ := e.surjective i
  obtain ⟨y, rfl⟩ := e.surjective j
  simp only [Matrix.submatrix_apply, e, Equiv.symm_apply_apply]
  have hval : (e y : ℕ) ≤ (e x : ℕ) := hji
  rcases x with i' | ⟨⟨t₁, b₁⟩ | c₁⟩ <;> rcases y with j' | ⟨⟨t₂, b₂⟩ | c₂⟩
  · simp only [e, abp2Equiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.refl_apply, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_castAdd,
      Fin.val_cast] at hval
    exact hN i' j' hval
  · simp only [e, abp2Equiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.refl_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply,
      Fin.val_castAdd, Fin.val_natAdd, Fin.val_cast] at hval
    omega
  · simp only [e, abp2Equiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.refl_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply,
      Fin.val_castAdd, Fin.val_natAdd, Fin.val_cast] at hval
    omega
  · rfl
  · dsimp only [abp2Raw, Matrix.of_apply]
    by_cases ht : t₁ = t₂
    · simp only [ht, ↓reduceIte]
      subst ht
      simp only [e, abp2Equiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_castAdd,
        Fin.val_natAdd, Fin.val_cast] at hval
      have h1 : (finProdFinEquiv (t₁, b₂) : ℕ) = (b₂ : ℕ) + (s + 1) * (t₁ : ℕ) := rfl
      have h2 : (finProdFinEquiv (t₁, b₁) : ℕ) = (b₁ : ℕ) + (s + 1) * (t₁ : ℕ) := rfl
      rw [h1, h2] at hval
      exact hNt t₁ b₁.succ b₂.succ (Fin.succ_le_succ_iff.mpr (by change (b₂ : ℕ) ≤ (b₁ : ℕ); omega))
    · simp only [ht, ↓reduceIte]
  · simp only [e, abp2Equiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl,
      Equiv.refl_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply,
      Fin.val_castAdd, Fin.val_natAdd, Fin.val_cast] at hval
    omega
  · rfl
  · rfl
  · rfl

private theorem abp2Raw_vecMul_inr_inl {K : Type*} [CommRing K] {σ : Type*} {n s : ℕ}
    {P₀ P₁ : MvPolynomial σ K}
    {N : Matrix (Fin (n + 3)) (Fin (n + 3)) (MvPolynomial σ K)}
    {q : Fin (n + 3) → MvPolynomial σ K}
    {Nt : Fin 4 → Matrix (Fin (s + 2)) (Fin (s + 2)) (MvPolynomial σ K)}
    {qt : Fin 4 → Fin (s + 2) → MvPolynomial σ K}
    (hP₀ : q ⟨n + 1, by omega⟩ = P₀) (hP₁ : q ⟨n + 2, by omega⟩ = P₁)
    (hNt : ∀ t i j, j ≤ i → Nt t i j = 0)
    (hqt : ∀ t, qt t = Pi.single 0 1 + Matrix.vecMul (qt t) (Nt t))
    (r₀ : Fin (n + 3) ⊕ ((Fin 4 × Fin (s + 1)) ⊕ Fin 2) → MvPolynomial σ K)
    (hr_inl : ∀ i, r₀ (.inl i) = q i)
    (hr_mid : ∀ t b, r₀ (.inr (.inl (t, b))) =
      (if (pair2.symm t).1 = 0 then P₀ else P₁) * qt t b.succ)
    (t : Fin 4) (b : Fin (s + 1)) :
    Matrix.vecMul r₀ (abp2Raw N Nt) (.inr (.inl (t, b))) = r₀ (.inr (.inl (t, b))) := by
  let a := (pair2.symm t).1
  let ua : Fin (n + 3) := if a = 0 then ⟨n + 1, by omega⟩ else ⟨n + 2, by omega⟩
  have hua : q ua = if a = 0 then P₀ else P₁ := by
    dsimp only [ua]; by_cases ha : a = 0 <;> simp [ha, hP₀, hP₁]
  have hqt0 : qt t 0 = 1 := by
    have h00 : Matrix.vecMul (qt t) (Nt t) 0 = 0 := by
      rw [Matrix.vecMul, dotProduct]
      exact Finset.sum_eq_zero fun i _ => by rw [hNt t i 0 (Fin.zero_le i), mul_zero]
    simpa [h00] using congrFun (hqt t) 0
  rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : (∑ i : Fin (n + 3), r₀ (.inl i) * abp2Raw N Nt (.inl i) (.inr (.inl (t, b)))) =
      (if a = 0 then P₀ else P₁) * (qt t 0 * Nt t 0 b.succ) := by
    rw [Finset.sum_eq_single ua]
    · simp [hr_inl, abp2Raw, a, ua, hua, hqt0]
    · intro i _ hi; simp [abp2Raw, a, ua, hi]
    · simp
  have h2 : (∑ x : Fin 4 × Fin (s + 1),
      r₀ (.inr (.inl x)) * abp2Raw N Nt (.inr (.inl x)) (.inr (.inl (t, b)))) =
      (if a = 0 then P₀ else P₁) * ∑ b' : Fin (s + 1), qt t b'.succ * Nt t b'.succ b.succ := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b' _ => by simp [hr_mid, abp2Raw, a, mul_assoc]
    · intro t' _ ht'; exact Finset.sum_eq_zero fun b' _ => by simp [abp2Raw, ht']
    · simp
  have h3 : (∑ c' : Fin 2, r₀ (.inr (.inr c')) *
      abp2Raw N Nt (.inr (.inr c')) (.inr (.inl (t, b)))) = 0 :=
    Finset.sum_eq_zero fun c' _ => by simp [abp2Raw]
  rw [h1, h2, h3, add_zero, ← mul_add,
    ← Fin.sum_univ_succ (fun i => qt t i * Nt t i b.succ), ← dotProduct, ← Matrix.vecMul]
  have hqtb := congrFun (hqt t) b.succ
  rw [Pi.add_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero b), zero_add] at hqtb
  rw [← hqtb, hr_mid]

private theorem abp2Raw_vecMul_inr_inr {K : Type*} [CommRing K] {σ : Type*} {n s : ℕ}
    {P₀ P₁ : MvPolynomial σ K} {M : Fin 2 × Fin 2 → MvPolynomial σ K}
    {N : Matrix (Fin (n + 3)) (Fin (n + 3)) (MvPolynomial σ K)}
    {Nt : Fin 4 → Matrix (Fin (s + 2)) (Fin (s + 2)) (MvPolynomial σ K)}
    {qt : Fin 4 → Fin (s + 2) → MvPolynomial σ K}
    (hout : ∀ t, qt t (Fin.last (s + 1)) = M (pair2.symm t))
    (r₀ : Fin (n + 3) ⊕ ((Fin 4 × Fin (s + 1)) ⊕ Fin 2) → MvPolynomial σ K)
    (hr_mid : ∀ t b, r₀ (.inr (.inl (t, b))) =
      (if (pair2.symm t).1 = 0 then P₀ else P₁) * qt t b.succ)
    (c : Fin 2) :
    Matrix.vecMul r₀ (abp2Raw N Nt) (.inr (.inr c)) = P₀ * M (0, c) + P₁ * M (1, c) := by
  rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : (∑ i : Fin (n + 3), r₀ (.inl i) * abp2Raw N Nt (.inl i) (.inr (.inr c))) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [abp2Raw]
  have h3 : (∑ c' : Fin 2,
      r₀ (.inr (.inr c')) * abp2Raw N Nt (.inr (.inr c')) (.inr (.inr c))) = 0 :=
    Finset.sum_eq_zero fun c' _ => by simp [abp2Raw]
  rw [h1, h3, zero_add, add_zero, Fintype.sum_prod_type]
  rw [← Fintype.sum_equiv pair2
    (fun ac : Fin 2 × Fin 2 => ∑ b : Fin (s + 1),
      r₀ (.inr (.inl (pair2 ac, b))) * abp2Raw N Nt (.inr (.inl (pair2 ac, b))) (.inr (.inr c)))
    (fun t : Fin 4 => ∑ b : Fin (s + 1),
      r₀ (.inr (.inl (t, b))) * abp2Raw N Nt (.inr (.inl (t, b))) (.inr (.inr c))) (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  have hcol (a : Fin 2) :
      (∑ c' : Fin 2, ∑ b : Fin (s + 1),
          r₀ (.inr (.inl (pair2 (a, c'), b))) *
            abp2Raw N Nt (.inr (.inl (pair2 (a, c'), b))) (.inr (.inr c))) =
        (if a = 0 then P₀ else P₁) * M (a, c) := by
    rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single (Fin.last s)]
      · simp [hr_mid, abp2Raw, hout]
      · intro b _ hb; simp [abp2Raw, hb]
      · simp
    · intro c' _ hc'; exact Finset.sum_eq_zero fun b _ => by simp [abp2Raw, hc']
    · simp
  rw [hcol 0, hcol 1]
  simp

private theorem abp2_step {K : Type*} [CommRing K] {σ : Type*} {n s : ℕ}
    {P₀ P₁ : MvPolynomial σ K} (hprev : IsSubstABP2 n P₀ P₁)
    (M : Fin 2 × Fin 2 → MvPolynomial σ K)
    (hG : ∀ ac : Fin 2 × Fin 2, IsSubstABP s (M ac)) :
    IsSubstABP2 (n + 4 * s + 6)
      (P₀ * M (0, 0) + P₁ * M (1, 0))
      (P₀ * M (0, 1) + P₁ * M (1, 1)) := by
  obtain ⟨N, q, hM, hN, hq, hP₀, hP₁⟩ := hprev
  choose Nt qt hMt hNt hqt hout using fun t : Fin 4 => isSubstABP_iff.mp (hG (pair2.symm t))
  let e := abp2Equiv n s
  let r₀ : Fin (n + 3) ⊕ ((Fin 4 × Fin (s + 1)) ⊕ Fin 2) → MvPolynomial σ K
    | .inl i => q i
    | .inr (.inl (t, b)) => (if (pair2.symm t).1 = 0 then P₀ else P₁) * qt t b.succ
    | .inr (.inr c) => P₀ * M (0, c) + P₁ * M (1, c)
  refine ⟨(abp2Raw N Nt).submatrix e.symm e.symm, r₀ ∘ e.symm,
    abp2Raw_isSubstMatrix hM hMt, abp2Raw_strictlyUpper hN hNt, funext fun j => ?_, ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := e.surjective j
    have he0 : e (.inl 0) = 0 := Fin.ext (by simp [e, abp2Equiv])
    simp only [Pi.add_apply, Function.comp_apply, Equiv.symm_apply_apply]
    rw [single_zero_equiv_apply e he0 y, vecMul_submatrix_equiv e r₀ (abp2Raw N Nt) y]
    rcases y with j' | ⟨⟨t, b⟩ | c⟩
    · rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have h1 : (∑ i : Fin (n + 3), r₀ (.inl i) * abp2Raw N Nt (.inl i) (.inl j')) =
          Matrix.vecMul q N j' := rfl
      have h2 : (∑ x : Fin 4 × Fin (s + 1),
          r₀ (.inr (.inl x)) * abp2Raw N Nt (.inr (.inl x)) (.inl j')) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [abp2Raw]
      have h3 : (∑ c' : Fin 2,
          r₀ (.inr (.inr c')) * abp2Raw N Nt (.inr (.inr c')) (.inl j')) = 0 :=
        Finset.sum_eq_zero fun c' _ => by simp [abp2Raw]
      rw [h1, h2, h3, add_zero, add_zero]
      have hqj := congrFun hq j'
      by_cases hj0 : j' = 0
      · subst hj0; simpa [r₀] using hqj
      · have hne : Sum.inl j' ≠ (Sum.inl 0 : Fin (n + 3) ⊕ ((Fin 4 × Fin (s + 1)) ⊕ Fin 2)) :=
          fun h => hj0 (Sum.inl.inj h)
        simpa [r₀, Pi.single_eq_of_ne hj0, hne] using hqj
    · simp only [show (Sum.inr (.inl (t, b)) : Fin (n + 3) ⊕ ((Fin 4 × Fin (s + 1)) ⊕ Fin 2)) ≠
          .inl 0 by simp, ↓reduceIte, zero_add]
      rw [abp2Raw_vecMul_inr_inl hP₀ hP₁ hNt hqt r₀ (fun _ => rfl) (fun _ _ => rfl) t b]
    · simp only [show (Sum.inr (.inr c) : Fin (n + 3) ⊕ ((Fin 4 × Fin (s + 1)) ⊕ Fin 2)) ≠
          .inl 0 by simp, ↓reduceIte, zero_add]
      rw [abp2Raw_vecMul_inr_inr hout r₀ (fun _ _ => rfl) c]
  · have he0 : e (.inr (.inr 0)) = ⟨(n + 4 * s + 6) + 1, by omega⟩ :=
      Fin.ext (by simp [e, abp2Equiv]; omega)
    rw [← he0]; simp [r₀]
  · have he1 : e (.inr (.inr 1)) = ⟨(n + 4 * s + 6) + 2, by omega⟩ :=
      Fin.ext (by simp [e, abp2Equiv]; omega)
    rw [← he1]; simp [r₀]

private noncomputable def abp2FinishRaw {K : Type*} [CommRing K] {σ : Type*} {n : ℕ}
    (N : Matrix (Fin (n + 3)) (Fin (n + 3)) (MvPolynomial σ K)) (z : σ) :
    Matrix (Fin (n + 3) ⊕ Fin 1) (Fin (n + 3) ⊕ Fin 1) (MvPolynomial σ K) :=
  Matrix.of fun x y => match x, y with
    | .inl i, .inl j => N i j
    | .inl i, .inr _ =>
      if i = ⟨n + 1, by omega⟩ then 1 else if i = ⟨n + 2, by omega⟩ then X z else 0
    | .inr _, _ => 0

private theorem abp2Finish_strictlyUpper {K : Type*} [CommRing K] {σ : Type*} {n : ℕ}
    {N : Matrix (Fin (n + 3)) (Fin (n + 3)) (MvPolynomial σ K)} (z : σ)
    (hN : ∀ i j, j ≤ i → N i j = 0) :
    let e : Fin (n + 3) ⊕ Fin 1 ≃ Fin ((n + 2) + 2) := finSumFinEquiv.trans (finCongr (by omega))
    ∀ i j, j ≤ i → ((abp2FinishRaw N z).submatrix e.symm e.symm) i j = 0 := by
  intro e i j hji
  obtain ⟨x, rfl⟩ := e.surjective i
  obtain ⟨y, rfl⟩ := e.surjective j
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  have hval : (e y : ℕ) ≤ (e x : ℕ) := hji
  rcases x with i' | _ <;> rcases y with j' | _
  · simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply,
      Fin.val_castAdd, Fin.val_cast] at hval
    exact hN i' j' hval
  · simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      finCongr_apply, Fin.val_castAdd, Fin.val_natAdd, Fin.val_cast] at hval
    omega
  · rfl
  · rfl

private theorem abp2_finish {K : Type*} [CommRing K] {σ : Type*} {n : ℕ}
    {P₀ P₁ : MvPolynomial σ K} (h : IsSubstABP2 n P₀ P₁) (z : σ) :
    IsSubstABP (n + 2) (P₀ + X z * P₁) := by
  obtain ⟨N, q, hM, hN, hq, hP₀, hP₁⟩ := h
  let e : Fin (n + 3) ⊕ Fin 1 ≃ Fin ((n + 2) + 2) := finSumFinEquiv.trans (finCongr (by omega))
  let Rmat := abp2FinishRaw N z
  let r₀ : Fin (n + 3) ⊕ Fin 1 → MvPolynomial σ K
    | .inl i => q i
    | .inr _ => P₀ + X z * P₁
  refine isSubstABP_iff.mpr ⟨Rmat.submatrix e.symm e.symm, r₀ ∘ e.symm, fun i j => ?_,
    abp2Finish_strictlyUpper z hN, funext fun j => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective i; obtain ⟨y, rfl⟩ := e.surjective j
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases x with i' | _ <;> rcases y with j' | _
    · exact hM i' j'
    · dsimp only [Rmat, abp2FinishRaw, Matrix.of_apply]
      split_ifs <;> [exact .one; exact .X z; exact .zero]
    · exact .zero
    · exact .zero
  · obtain ⟨y, rfl⟩ := e.surjective j
    have he0 : e (.inl 0) = 0 := Fin.ext (by simp [e])
    simp only [Pi.add_apply, Function.comp_apply, Equiv.symm_apply_apply]
    rw [single_zero_equiv_apply e he0 y, vecMul_submatrix_equiv e r₀ Rmat y,
      Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
    rcases y with j' | y'
    · have h1 : (∑ i : Fin (n + 3), r₀ (.inl i) * Rmat (.inl i) (.inl j')) =
          Matrix.vecMul q N j' := rfl
      have h2 : (∑ x : Fin 1, r₀ (.inr x) * Rmat (.inr x) (.inl j')) = 0 :=
        Finset.sum_eq_zero fun _ _ => by simp [Rmat, abp2FinishRaw]
      rw [h1, h2, add_zero]
      have hqj := congrFun hq j'
      by_cases hj0 : j' = 0
      · subst hj0; simpa [r₀] using hqj
      · have hne : Sum.inl j' ≠ (Sum.inl 0 : Fin (n + 3) ⊕ Fin 1) := fun h => hj0 (Sum.inl.inj h)
        simpa [r₀, Pi.single_eq_of_ne hj0, hne] using hqj
    · obtain rfl : y' = 0 := Subsingleton.elim y' 0
      have hne12 : (⟨n + 1, by omega⟩ : Fin (n + 3)) ≠ ⟨n + 2, by omega⟩ := by simp [Fin.ext_iff]
      have h2 : (∑ x : Fin 1, r₀ (.inr x) * Rmat (.inr x) (.inr 0)) = 0 :=
        Finset.sum_eq_zero fun _ _ => by simp [Rmat, abp2FinishRaw]
      simp only [show (Sum.inr 0 : Fin (n + 3) ⊕ Fin 1) ≠ .inl 0 by simp, ↓reduceIte, zero_add]
      rw [h2, add_zero,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨n + 1, by omega⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ _⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase ⟨n + 1, by omega⟩).erase ⟨n + 2, by omega⟩,
          r₀ (.inl i) * Rmat (.inl i) (.inr 0) = 0 := Finset.sum_eq_zero fun i hi => by
        simp [Rmat, abp2FinishRaw, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi),
          Finset.ne_of_mem_erase hi]
      rw [hrest, add_zero]
      simp [r₀, Rmat, abp2FinishRaw, hP₀, hP₁, hne12.symm, mul_comm]
  · have helast : e (.inr 0) = Fin.last ((n + 2) + 1) := Fin.ext (by simp [e])
    rw [← helast]; simp [r₀]

private theorem exists_isSubstABP2_dualStateAux (K : Type*) [Field K] [Fintype K]
    {m : ℕ} : ∀ k ≤ m,
    IsSubstABP2 (k * (16 * (Fintype.card K) ^ 2 + 14))
      (dualStateAux K m k).1 (dualStateAux K m k).2
  | 0, _ => by simpa [dualStateAux] using (abp2_init : IsSubstABP2 0 (1 : MvPolynomial (Fin m) K) 0)
  | k + 1, hk => by
    have hk_le : k ≤ m := by omega
    have hk_lt : k < m := by omega
    have ih := exists_isSubstABP2_dualStateAux K k hk_le
    let q := Fintype.card K
    let s := 4 * q ^ 2 + 2
    let idx : Fin m := ⟨k, hk_lt⟩
    let a₀ := dualA0Poly K idx
    let a₁ := dualA1Poly K idx
    let M : Fin 2 × Fin 2 → MvPolynomial (Fin m) K
      | (0, 0) => a₀
      | (1, 0) => C (-(quadC0 K)) * a₁
      | (0, 1) => a₁
      | (1, 1) => a₀ + C (-(quadB0 K)) * a₁
    have hG : ∀ ac : Fin 2 × Fin 2, IsSubstABP s (M ac) := by
      rintro ⟨a, c⟩
      fin_cases a <;> fin_cases c
      · exact isSubstABP_mono (by dsimp [s, q]; omega) (isSubstABP_dualA0Poly idx)
      · exact isSubstABP_mono (by dsimp [s, q]; omega) (isSubstABP_dualA1Poly idx)
      · have hmul := (IsSubstABP.of_isSubstEntry (IsSubstEntry.C (-(quadC0 K)))).mul
          (isSubstABP_dualA1Poly idx)
        exact isSubstABP_mono (by dsimp [s, q]; omega) hmul
      · have hmul := (IsSubstABP.of_isSubstEntry (IsSubstEntry.C (-(quadB0 K)))).mul
          (isSubstABP_dualA1Poly idx)
        have hadd := (isSubstABP_dualA0Poly idx).add hmul
        have hsz : 2 * q ^ 2 + (0 + 2 * q ^ 2 + 1) + 1 = s := by dsimp [s, q]; ring
        exact hsz ▸ hadd
    have hstep := abp2_step ih M hG
    have hsz : k * (16 * q ^ 2 + 14) + 4 * s + 6 = (k + 1) * (16 * q ^ 2 + 14) := by
      dsimp [s, q]; ring
    have hsucc := dualStateAux_succ K hk_lt
    have h1 : (dualStateAux K m k).1 * M (0, 0) + (dualStateAux K m k).2 * M (1, 0) =
        (dualStateAux K m (k + 1)).1 := by
      rw [hsucc]
      simp only [M, map_neg]
      ring
    have h2 : (dualStateAux K m k).1 * M (0, 1) + (dualStateAux K m k).2 * M (1, 1) =
        (dualStateAux K m (k + 1)).2 := by
      rw [hsucc]
      simp only [M, map_neg]
      ring
    rw [hsz, h1, h2] at hstep
    exact hstep

/-- `dualSymmPoly K m` is computed by a uniform size-`(m * (16 * q^2 + 14) + 2)`
specialization branching program (`IsSubstABP`). -/
theorem exists_isSubstABP_dualSymmPoly (K : Type*) [Field K] [Fintype K] (m : ℕ) :
    IsSubstABP (m * (16 * (Fintype.card K) ^ 2 + 14) + 2) (dualSymmPoly K m) := by
  have h2 := (exists_isSubstABP2_dualStateAux K m le_rfl).rename
    (Fin.castSucc : Fin m → Fin (m + 1))
  exact abp2_finish h2 (Fin.last m)

/-- `dualSymmPoly K m` is a projection of `(genericMatrix K N).det` whenever
`m * (16 * (Fintype.card K)^2 + 14) + 3 ≤ N`. -/
theorem isProjection_dualSymmPoly_det (K : Type*) [Field K] [Fintype K] {m N : ℕ}
    (hN : m * (16 * (Fintype.card K) ^ 2 + 14) + 3 ≤ N) :
    IsProjection (dualSymmPoly K m) (genericMatrix K N).det :=
  isProjection_det_mono hN (exists_isSubstABP_dualSymmPoly K m).isProjection_det

/-- `dualSymmPoly K m` is a projection of `(genericMatrix K N).permanent` whenever
`m * (16 * (Fintype.card K)^2 + 14) + 3 ≤ N`. -/
theorem isProjection_dualSymmPoly_permanent (K : Type*) [Field K] [Fintype K] {m N : ℕ}
    (hN : m * (16 * (Fintype.card K) ^ 2 + 14) + 3 ≤ N) :
    IsProjection (dualSymmPoly K m) (genericMatrix K N).permanent :=
  isProjection_permanent_mono hN (exists_isSubstABP_dualSymmPoly K m).isProjection_permanent

/-- Pull back a `DepthThreeCircuit` along a projection substitution `ρ : τ → σ ⊕ K` without
increasing `topFanIn`. -/
noncomputable def DepthThreeCircuit.compProjection {K : Type*} [CommRing K]
    {σ τ : Type*} [Fintype τ] (ρ : τ → σ ⊕ K) (D : DepthThreeCircuit K τ) :
    DepthThreeCircuit K σ :=
  letI := Classical.decEq σ
  D.compAffine
    (fun i j => Sum.elim (fun k => if k = j then (1 : K) else 0) (fun _ => 0) (ρ i))
    (fun i => Sum.elim (fun _ => 0) id (ρ i))

@[simp] theorem DepthThreeCircuit.topFanIn_compProjection {K : Type*} [CommRing K] {σ τ : Type*}
    [Fintype τ] (ρ : τ → σ ⊕ K) (D : DepthThreeCircuit K τ) :
    (D.compProjection ρ).topFanIn = D.topFanIn :=
  D.topFanIn_compAffine _ _

theorem DepthThreeCircuit.eval_compProjection {K : Type*} [CommRing K] {σ τ : Type*}
    [Fintype σ] [Fintype τ] (ρ : τ → σ ⊕ K) (D : DepthThreeCircuit K τ)
    {Q : MvPolynomial τ K} (hD : ∀ y : τ → K, eval y D.polynomial = eval y Q)
    (x : σ → K) :
    eval x (D.compProjection ρ).polynomial = eval x (projection ρ Q) := by
  let _ := Classical.decEq σ
  rw [compProjection, polynomial_compAffine, aeval_def, eval_eval₂,
    projection, aeval_def, eval_eval₂]
  have hcomp1 : RingHom.comp (eval x) (algebraMap K (MvPolynomial σ K)) = RingHom.id K := by
    ext c; simp [algebraMap_eq]
  rw [hcomp1]
  have harg :
      (fun i : τ => eval x ((∑ j : σ,
        C (Sum.elim (fun k => if k = j then (1 : K) else 0) (fun _ => 0) (ρ i)) * X j) +
        C (Sum.elim (fun _ => 0) id (ρ i)))) =
      (fun i : τ => eval x (Sum.elim X C (ρ i))) := by
    ext i
    rcases ρ i with k | a <;> simp [Finset.sum_ite_eq]
  rw [harg]
  exact hD _

private theorem lower_bound_of_isProjection_dualSymmPoly
    {K : Type*} [Field K] [Fintype K] {N : ℕ}
    (hN : 160000 * (Fintype.card K) ^ 4 + 140000 * (Fintype.card K) ^ 2 + 3 ≤ N)
    {Q : MvPolynomial (Fin (N * N)) K}
    (hproj : ∀ m : ℕ, m * (16 * (Fintype.card K) ^ 2 + 14) + 3 ≤ N →
      IsProjection (dualSymmPoly K m) Q)
    (D : DepthThreeCircuit K (Fin (N * N)))
    (hD_eval : ∀ x : Fin (N * N) → K, eval x D.polynomial = eval x Q) :
    4 ^ ((N - 3) / (160000 * (Fintype.card K) ^ 4 + 140000 * (Fintype.card K) ^ 2)) ≤
      4 * D.topFanIn := by
  let q := Fintype.card K
  let m := (N - 3) / (16 * q ^ 2 + 14)
  have hm_mul : m * (16 * q ^ 2 + 14) + 3 ≤ N := by
    have hdiv : m * (16 * q ^ 2 + 14) ≤ N - 3 := Nat.div_mul_le_self (N - 3) (16 * q ^ 2 + 14)
    dsimp only [q] at hdiv hN ⊢
    omega
  have hm_ge : 10000 * q ^ 2 ≤ m := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have hmul : 10000 * q ^ 2 * (16 * q ^ 2 + 14) = 160000 * q ^ 4 + 140000 * q ^ 2 := by ring
    change 10000 * q ^ 2 * (16 * q ^ 2 + 14) ≤ N - 3
    rw [hmul]
    dsimp only [q] at hN ⊢
    omega
  obtain ⟨ρ, hρ⟩ := hproj m hm_mul
  let D' := D.compProjection ρ
  have hD'_eval : ∀ x : Fin (m + 1) → K, eval x D'.polynomial = eval x (dualSymmPoly K m) := by
    intro x
    rw [D.eval_compProjection ρ hD_eval, hρ]
  have hlb := D'.lower_bound_dualSymmPoly K hm_ge hD'_eval
  have hdiv_eq : m / (10000 * q ^ 2) =
      (N - 3) / (160000 * q ^ 4 + 140000 * q ^ 2) := by
    dsimp only [m]
    rw [Nat.div_div_eq_div_mul]
    congr 1
    ring
  rw [D.topFanIn_compProjection ρ, hdiv_eq] at hlb
  exact hlb

/-- **Grigoriev–Karpinski / Grigoriev–Razborov determinant lower bound (`DepthThreeCircuit`)**:
any unrestricted depth-3 circuit over a finite field `K` (`q = Fintype.card K`) functionally
computing `(detFamily K).poly N` requires exponential top fan-in `2 ^ Ω_q(N)`. -/
theorem DepthThreeCircuit.lower_bound_det
    {K : Type*} [Field K] [Fintype K] {N : ℕ}
    (hN : 160000 * (Fintype.card K) ^ 4 + 140000 * (Fintype.card K) ^ 2 + 3 ≤ N)
    (D : DepthThreeCircuit K (Fin (N * N)))
    (hD_eval : ∀ x : Fin (N * N) → K, eval x D.polynomial = eval x ((detFamily K).poly N)) :
    4 ^ ((N - 3) / (160000 * (Fintype.card K) ^ 4 + 140000 * (Fintype.card K) ^ 2)) ≤
      4 * D.topFanIn :=
  lower_bound_of_isProjection_dualSymmPoly hN
    (fun _ hm => isProjection_dualSymmPoly_det K hm) D hD_eval

/-- **Grigoriev–Karpinski / Grigoriev–Razborov determinant lower bound (`SPCircuit`)**:
any `SPCircuit` of `productDepth ≤ 1` over a finite field `K` functionally computing
`(detFamily K).poly N` requires
`4 ^ ((N - 3) / (160000 * q^4 + 140000 * q^2)) ≤ 4 * (C.size + 1)`. -/
theorem SPCircuit.lower_bound_det_productDepth_le_one
    {K : Type*} [Field K] [Fintype K] {N : ℕ}
    (hN : 160000 * (Fintype.card K) ^ 4 + 140000 * (Fintype.card K) ^ 2 + 3 ≤ N)
    (C : SPCircuit K (N * N)) (hC : C.productDepth ≤ 1)
    (hC_eval : ∀ x : Fin (N * N) → K, eval x C.polynomial = eval x ((detFamily K).poly N)) :
    4 ^ ((N - 3) / (160000 * (Fintype.card K) ^ 4 + 140000 * (Fintype.card K) ^ 2)) ≤
      4 * (C.size + 1) := by
  obtain ⟨D, hD_size, hD_poly⟩ := C.exists_depthThreeCircuit_of_productDepth_le_one hC
  exact (D.lower_bound_det hN fun x => by rw [hD_poly]; exact hC_eval x).trans
    (Nat.mul_le_mul_left 4 hD_size)

/-- **Grigoriev–Karpinski / Grigoriev–Razborov permanent lower bound (`DepthThreeCircuit`)**:
any unrestricted depth-3 circuit over any finite field `K` (including characteristic `2`)
functionally computing `(permFamily K).poly N` requires exponential top fan-in `2 ^ Ω_q(N)`. -/
theorem DepthThreeCircuit.lower_bound_permanent
    {K : Type*} [Field K] [Fintype K] {N : ℕ}
    (hN : 160000 * (Fintype.card K) ^ 4 + 140000 * (Fintype.card K) ^ 2 + 3 ≤ N)
    (D : DepthThreeCircuit K (Fin (N * N)))
    (hD_eval : ∀ x : Fin (N * N) → K, eval x D.polynomial = eval x ((permFamily K).poly N)) :
    4 ^ ((N - 3) / (160000 * (Fintype.card K) ^ 4 + 140000 * (Fintype.card K) ^ 2)) ≤
      4 * D.topFanIn :=
  lower_bound_of_isProjection_dualSymmPoly hN
    (fun _ hm => isProjection_dualSymmPoly_permanent K hm) D hD_eval

/-- **Grigoriev–Karpinski / Grigoriev–Razborov permanent lower bound (`SPCircuit`)**:
any `SPCircuit` of `productDepth ≤ 1` over any finite field `K` functionally computing
`(permFamily K).poly N` requires exponential gate count `4 ^ Ω_q(N) ≤ 4 * (C.size + 1)`. -/
theorem SPCircuit.lower_bound_permanent_productDepth_le_one
    {K : Type*} [Field K] [Fintype K] {N : ℕ}
    (hN : 160000 * (Fintype.card K) ^ 4 + 140000 * (Fintype.card K) ^ 2 + 3 ≤ N)
    (C : SPCircuit K (N * N)) (hC : C.productDepth ≤ 1)
    (hC_eval : ∀ x : Fin (N * N) → K, eval x C.polynomial = eval x ((permFamily K).poly N)) :
    4 ^ ((N - 3) / (160000 * (Fintype.card K) ^ 4 + 140000 * (Fintype.card K) ^ 2)) ≤
      4 * (C.size + 1) := by
  obtain ⟨D, hD_size, hD_poly⟩ := C.exists_depthThreeCircuit_of_productDepth_le_one hC
  exact (D.lower_bound_permanent hN fun x => by rw [hD_poly]; exact hC_eval x).trans
    (Nat.mul_le_mul_left 4 hD_size)

private theorem not_polynomiallyBounded_of_exp_lb {c : ℕ} (hc : 0 < c) {sz : ℕ → ℕ}
    (hlb : ∀ N, c + 3 ≤ N → 4 ^ ((N - 3) / c) ≤ 4 * sz N) :
    ¬ Cslib.PolynomiallyBounded sz := by
  intro hpoly
  let g : ℕ → ℕ := fun k => 4 * sz (c * k + 3)
  have hg : Cslib.PolynomiallyBounded g :=
    ((by fun_prop : Cslib.PolynomiallyBounded fun _ : ℕ => 4)).mul
      (hpoly.comp (by fun_prop : Cslib.PolynomiallyBounded fun k => c * k + 3))
  obtain ⟨k, hk_lt, hk_ge⟩ :=
    ((Cslib.PolynomiallyBounded.eventually_lt_two_pow hg).and
      (Filter.eventually_ge_atTop 1)).exists
  have hbound := hlb (c * k + 3) (by nlinarith)
  rw [show (c * k + 3 - 3) / c = k by rw [show c * k + 3 - 3 = c * k by omega,
    Nat.mul_div_cancel_left k hc]] at hbound
  have hpow : 2 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) k
  dsimp only [g] at hk_lt
  omega

private theorem eventually_exp_lt_of_exp_lb {c : ℕ} (hc : 0 < c) {sz : ℕ → ℕ}
    (hlb : ∀ N, c + 3 ≤ N → 4 ^ ((N - 3) / c) ≤ 4 * (sz N + 1)) :
    ∀ᶠ (N : ℕ) in Filter.atTop, Real.exp ((1 / (2 * (c : ℝ))) * (N : ℝ)) < (sz N : ℝ) := by
  have hlog4 : (1 : ℝ) < Real.log 4 := by
    have hbd := Real.exp_bound' (x := 1) zero_le_one le_rfl (n := 2) zero_lt_two
    norm_num [Finset.sum_range_succ, Nat.factorial] at hbd
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith)
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hgap : (0 : ℝ) < Real.log 4 / (c : ℝ) - 1 / (2 * (c : ℝ)) := by
    rw [sub_pos, div_lt_div_iff₀ (by positivity) hc_pos]; nlinarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((c : ℝ) + 3) * (Real.log 4 / (c : ℝ)) + Real.log 8)
  obtain ⟨M, hM⟩ := exists_nat_gt ((N₀ : ℝ) / (Real.log 4 / (c : ℝ) - 1 / (2 * (c : ℝ))))
  refine Filter.eventually_atTop.mpr ⟨max (c + 3) M, fun N hN => ?_⟩
  have hNc : c + 3 ≤ N := le_trans (le_max_left _ _) hN
  have hN_real : (N₀ : ℝ) < (Real.log 4 / (c : ℝ) - 1 / (2 * (c : ℝ))) * (N : ℝ) :=
    ((div_lt_iff₀ hgap).mp (lt_of_lt_of_le hM (Nat.cast_le.mpr (le_trans (le_max_right _ _) hN))))
      |>.trans_eq (mul_comm _ _)
  have hdiv_nat : N - 3 < ((N - 3) / c + 1) * c := by
    have := Nat.div_add_mod (N - 3) c; have := Nat.mod_lt (N - 3) hc; nlinarith
  have hdiv_real : ((N : ℝ) - (c : ℝ) - 3) / (c : ℝ) < (((N - 3) / c : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hc_pos]
    have h1 : ((N - 3 : ℕ) : ℝ) = (N : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    have h2 : ((N - 3 : ℕ) : ℝ) < ((((N - 3) / c : ℕ) : ℝ) + 1) * (c : ℝ) := by
      exact_mod_cast hdiv_nat
    linarith
  have hlin : (1 / (2 * (c : ℝ))) * (N : ℝ) + Real.log 8 <
      (((N - 3) / c : ℕ) : ℝ) * Real.log 4 := by
    have hmul := mul_lt_mul_of_pos_right hdiv_real (by linarith : (0 : ℝ) < Real.log 4)
    have hdiv_eq : ((N : ℝ) - (c : ℝ) - 3) / (c : ℝ) * Real.log 4 =
        (Real.log 4 / (c : ℝ)) * (N : ℝ) - ((c : ℝ) + 3) * (Real.log 4 / (c : ℝ)) := by ring
    linarith
  have hexp_lt : 8 * Real.exp ((1 / (2 * (c : ℝ))) * (N : ℝ)) < (4 : ℝ) ^ ((N - 3) / c) := by
    calc 8 * Real.exp ((1 / (2 * (c : ℝ))) * (N : ℝ))
        = Real.exp ((1 / (2 * (c : ℝ))) * (N : ℝ) + Real.log 8) := by
          rw [Real.exp_add, Real.exp_log (by norm_num), mul_comm]
      _ < Real.exp ((((N - 3) / c : ℕ) : ℝ) * Real.log 4) := Real.exp_lt_exp.mpr hlin
      _ = (4 : ℝ) ^ ((N - 3) / c) := by
          rw [← Real.rpow_natCast 4 ((N - 3) / c), Real.rpow_def_of_pos (by norm_num), mul_comm]
  have he1 : (1 : ℝ) ≤ Real.exp ((1 / (2 * (c : ℝ))) * (N : ℝ)) := Real.one_le_exp (by positivity)
  cast_linarith [hlb N hNc]

private abbrev depthThreeGKConst (K : Type*) [Fintype K] : ℕ :=
  160000 * (Fintype.card K) ^ 4 + 140000 * (Fintype.card K) ^ 2

private abbrev HasDepthThreeExpLB (K : Type*) [Field K]
    (P : ∀ N, MvPolynomial (Fin (N * N)) K) : Prop :=
  ∀ [Fintype K] {N : ℕ}, depthThreeGKConst K + 3 ≤ N →
    ∀ D : DepthThreeCircuit K (Fin (N * N)), (∀ x, eval x D.polynomial = eval x (P N)) →
      4 ^ ((N - 3) / depthThreeGKConst K) ≤ 4 * D.topFanIn

private theorem depthThreeGKConst_pos (K : Type*) [Field K] [Fintype K] :
    0 < depthThreeGKConst K := by
  have := Fintype.one_lt_card (α := K); dsimp only [depthThreeGKConst]; positivity

private theorem not_polynomiallyBounded_of_depthThree_lb (K : Type*) [Field K] [Finite K]
    {P : ∀ N, MvPolynomial (Fin (N * N)) K} (hlb : HasDepthThreeExpLB K P) :
    (¬ ∃ B : ℕ → ℕ, Cslib.PolynomiallyBounded B ∧
      ∀ N, ∃ D : DepthThreeCircuit K (Fin (N * N)),
        D.topFanIn ≤ B N ∧ ∀ x : Fin (N * N) → K, eval x D.polynomial = eval x (P N)) ∧
    (¬ ∃ B : ℕ → ℕ, Cslib.PolynomiallyBounded B ∧
      ∀ N, ∃ C : SPCircuit K (N * N),
        C.productDepth ≤ 1 ∧ C.size ≤ B N ∧
          ∀ x : Fin (N * N) → K, eval x C.polynomial = eval x (P N)) := by
  let _ := Fintype.ofFinite K
  have hD : ¬ ∃ B : ℕ → ℕ, Cslib.PolynomiallyBounded B ∧
      ∀ N, ∃ D : DepthThreeCircuit K (Fin (N * N)),
        D.topFanIn ≤ B N ∧ ∀ x : Fin (N * N) → K, eval x D.polynomial = eval x (P N) := by
    rintro ⟨B, hB, hD⟩
    refine not_polynomiallyBounded_of_exp_lb (depthThreeGKConst_pos K) (sz := B) (fun N hN => ?_) hB
    obtain ⟨D, hDB, hDeval⟩ := hD N
    exact (hlb hN D hDeval).trans (Nat.mul_le_mul_left 4 hDB)
  refine ⟨hD, fun ⟨B, hB, hC⟩ => hD ⟨fun N => B N + 1, hB.add (by fun_prop), fun N => ?_⟩⟩
  obtain ⟨C, hpd, hCB, hCeval⟩ := hC N
  obtain ⟨D, hDsize, hDpoly⟩ := C.exists_depthThreeCircuit_of_productDepth_le_one hpd
  exact ⟨D, hDsize.trans (Nat.add_le_add_right hCB 1), fun x => by rw [hDpoly]; exact hCeval x⟩

private theorem eventually_exp_lt_of_depthThree_lb (K : Type*) [Field K] [Finite K]
    {P : ∀ N, MvPolynomial (Fin (N * N)) K} (hlb : HasDepthThreeExpLB K P) :
    (∃ α : ℝ, 0 < α ∧ ∀ (D : ∀ N, DepthThreeCircuit K (Fin (N * N))),
      (∀ N x, eval x (D N).polynomial = eval x (P N)) →
      ∀ᶠ (N : ℕ) in Filter.atTop, Real.exp (α * (N : ℝ)) < ((D N).topFanIn : ℝ)) ∧
    (∃ α : ℝ, 0 < α ∧ ∀ (C : ∀ N, SPCircuit K (N * N)),
      (∀ N, (C N).productDepth ≤ 1) →
      (∀ N x, eval x (C N).polynomial = eval x (P N)) →
      ∀ᶠ (N : ℕ) in Filter.atTop, Real.exp (α * (N : ℝ)) < ((C N).size : ℝ)) := by
  let _ := Fintype.ofFinite K
  have hc := depthThreeGKConst_pos K
  refine ⟨⟨1 / (2 * (depthThreeGKConst K : ℝ)), by positivity, fun D hDeval =>
      eventually_exp_lt_of_exp_lb hc (sz := fun N => (D N).topFanIn) fun N hN =>
        (hlb hN (D N) (hDeval N)).trans (by omega)⟩,
    ⟨1 / (2 * (depthThreeGKConst K : ℝ)), by positivity, fun C hpd hCeval =>
      eventually_exp_lt_of_exp_lb hc (sz := fun N => (C N).size) fun N hN => by
        obtain ⟨D, hDsize, hDpoly⟩ := (C N).exists_depthThreeCircuit_of_productDepth_le_one (hpd N)
        exact (hlb hN D fun x => by rw [hDpoly]; exact hCeval N x).trans
          (Nat.mul_le_mul_left 4 hDsize)⟩⟩

/-- No polynomially bounded family of unrestricted depth-3 circuits functionally computes
`detFamily K` over a finite field `K`. -/
theorem DepthThreeCircuit.not_polynomiallyBounded_det (K : Type*) [Field K] [Finite K] :
    ¬ ∃ B : ℕ → ℕ, Cslib.PolynomiallyBounded B ∧
      ∀ N, ∃ D : DepthThreeCircuit K (Fin (N * N)),
        D.topFanIn ≤ B N ∧ ∀ x : Fin (N * N) → K,
          eval x D.polynomial = eval x ((detFamily K).poly N) :=
  (not_polynomiallyBounded_of_depthThree_lb K fun hN D => D.lower_bound_det hN).1

/-- No polynomially bounded family of `productDepth ≤ 1` `SPCircuit`s functionally computes
`detFamily K` over a finite field `K`. Note that `detFamily K ∈ VP K` (`detFamily_mem_VP`). -/
theorem SPCircuit.not_polynomiallyBounded_det_productDepth_le_one (K : Type*) [Field K]
    [Finite K] :
    ¬ ∃ B : ℕ → ℕ, Cslib.PolynomiallyBounded B ∧
      ∀ N, ∃ C : SPCircuit K (N * N),
        C.productDepth ≤ 1 ∧ C.size ≤ B N ∧ ∀ x : Fin (N * N) → K,
          eval x C.polynomial = eval x ((detFamily K).poly N) :=
  (not_polynomiallyBounded_of_depthThree_lb K fun hN D => D.lower_bound_det hN).2

/-- No polynomially bounded family of unrestricted depth-3 circuits functionally computes
`permFamily K` over a finite field `K`. -/
theorem DepthThreeCircuit.not_polynomiallyBounded_permanent (K : Type*) [Field K] [Finite K] :
    ¬ ∃ B : ℕ → ℕ, Cslib.PolynomiallyBounded B ∧
      ∀ N, ∃ D : DepthThreeCircuit K (Fin (N * N)),
        D.topFanIn ≤ B N ∧ ∀ x : Fin (N * N) → K,
          eval x D.polynomial = eval x ((permFamily K).poly N) :=
  (not_polynomiallyBounded_of_depthThree_lb K fun hN D => D.lower_bound_permanent hN).1

/-- No polynomially bounded family of `productDepth ≤ 1` `SPCircuit`s functionally computes
`permFamily K` over a finite field `K`. -/
theorem SPCircuit.not_polynomiallyBounded_permanent_productDepth_le_one
    (K : Type*) [Field K] [Finite K] :
    ¬ ∃ B : ℕ → ℕ, Cslib.PolynomiallyBounded B ∧
      ∀ N, ∃ C : SPCircuit K (N * N),
        C.productDepth ≤ 1 ∧ C.size ≤ B N ∧ ∀ x : Fin (N * N) → K,
          eval x C.polynomial = eval x ((permFamily K).poly N) :=
  (not_polynomiallyBounded_of_depthThree_lb K fun hN D => D.lower_bound_permanent hN).2

/-- Asymptotic exponential lower bound for `detFamily K` against any sequence of unrestricted
depth-3 circuits over a finite field `K`. -/
theorem DepthThreeCircuit.eventually_exp_lt_topFanIn_det (K : Type*) [Field K] [Finite K] :
    ∃ α : ℝ, 0 < α ∧ ∀ (D : ∀ N, DepthThreeCircuit K (Fin (N * N))),
      (∀ N x, eval x (D N).polynomial = eval x ((detFamily K).poly N)) →
      ∀ᶠ (N : ℕ) in Filter.atTop, Real.exp (α * (N : ℝ)) < ((D N).topFanIn : ℝ) :=
  (eventually_exp_lt_of_depthThree_lb K fun hN D => D.lower_bound_det hN).1

/-- Asymptotic exponential lower bound for `detFamily K` against any sequence of `productDepth ≤ 1`
`SPCircuit`s over a finite field `K`. -/
theorem SPCircuit.eventually_exp_lt_size_det_productDepth_le_one (K : Type*) [Field K]
    [Finite K] :
    ∃ α : ℝ, 0 < α ∧ ∀ (C : ∀ N, SPCircuit K (N * N)),
      (∀ N, (C N).productDepth ≤ 1) →
      (∀ N x, eval x (C N).polynomial = eval x ((detFamily K).poly N)) →
      ∀ᶠ (N : ℕ) in Filter.atTop, Real.exp (α * (N : ℝ)) < ((C N).size : ℝ) :=
  (eventually_exp_lt_of_depthThree_lb K fun hN D => D.lower_bound_det hN).2

/-- Asymptotic exponential lower bound for `permFamily K` against any sequence of unrestricted
depth-3 circuits over a finite field `K`. -/
theorem DepthThreeCircuit.eventually_exp_lt_topFanIn_permanent (K : Type*) [Field K] [Finite K] :
    ∃ α : ℝ, 0 < α ∧ ∀ (D : ∀ N, DepthThreeCircuit K (Fin (N * N))),
      (∀ N x, eval x (D N).polynomial = eval x ((permFamily K).poly N)) →
      ∀ᶠ (N : ℕ) in Filter.atTop, Real.exp (α * (N : ℝ)) < ((D N).topFanIn : ℝ) :=
  (eventually_exp_lt_of_depthThree_lb K fun hN D => D.lower_bound_permanent hN).1

/-- Asymptotic exponential lower bound for `permFamily K` against any sequence of `productDepth ≤ 1`
`SPCircuit`s over a finite field `K`. -/
theorem SPCircuit.eventually_exp_lt_size_permanent_productDepth_le_one
    (K : Type*) [Field K] [Finite K] :
    ∃ α : ℝ, 0 < α ∧ ∀ (C : ∀ N, SPCircuit K (N * N)),
      (∀ N, (C N).productDepth ≤ 1) →
      (∀ N x, eval x (C N).polynomial = eval x ((permFamily K).poly N)) →
      ∀ᶠ (N : ℕ) in Filter.atTop, Real.exp (α * (N : ℝ)) < ((C N).size : ℝ) :=
  (eventually_exp_lt_of_depthThree_lb K fun hN D => D.lower_bound_permanent hN).2

end ABPHierarchy

end Cslib.Circuits.Arithmetic
