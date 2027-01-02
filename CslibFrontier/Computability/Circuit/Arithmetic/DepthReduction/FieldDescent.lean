/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.DepthThreeFiniteField.RankSplitting
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Computability.Circuit.Arithmetic.ShiftedPartial.Basic
import CslibFrontier.Tactic.NatDegree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Primitive-element field descent for depth-three arithmetic circuits (GKKS Lemma 4.9)

Formalizes the field-descent stage of the Gupta-Kamath-Kayal-Saptharishi depth-three chasm
([GuptaKamathKayalSaptharishi2013], ECCC TR13-026 Revision 1, §4.3.1 Lemma 4.9, printed pp. 11-12):
descending a `DepthThreeCircuit L σ` computing a base-field polynomial `f : MvPolynomial σ K` over
a finite separable extension `L / K` of degree `m = Module.finrank K L` back to an equivalent
`DepthThreeCircuit K σ` over `K`.

1. **Power-basis lifting (`powerBasisPoly`) and Lagrange projection weights (`descentWeight`)**:
   given a `PowerBasis K L` (`L = K(θ)` with `pb.dim = m`), every scalar `a : L` lifts uniquely to a
   polynomial `powerBasisPoly pb a : Polynomial K` of degree `< m` satisfying
   `Polynomial.aeval pb.gen (powerBasisPoly pb a) = a`. Replacing each coefficient in `C` by its
   polynomial lift yields `P ∈ (MvPolynomial σ K)[Y]` of degree `≤ (m - 1) * D` evaluating to
   `MvPolynomial.map (algebraMap K L) f` at `Y = pb.gen`. Applying Lagrange interpolation at
   `N = (m - 1) * D + 1` distinct base-field points `α : Fin N → K` and projecting onto the `θ ^ 0`
   basis coordinate (`descentWeight pb α r`) recovers `f` directly over `K`
   (`eq_sum_descentWeight_eval`).
2. **Sharp circuit descent (`descendDepthThreeCircuit` and `exists_depthThreeCircuit_descent`)**:
   combining the Lagrange interpolation weights before reassembling terms produces a
   `DepthThreeCircuit K σ` of exact `topFanIn = C.topFanIn * ((m - 1) * D + 1)` and max product
   fan-in `≤ D` (strictly sharpening the printed `O(s₃ * m ^ 2 * D ^ 2)` bound of GKKS Lemma 4.9,
   while yielding `totalSize ≤ C.topFanIn * ((m - 1) * D + 1) * (D + 1)`). The result holds over
   every infinite field with a finite separable extension (in particular over every
   `[Field K] [CharZero K]`, including `ℚ`), and even over finite fields whenever at least
   `(m - 1) * D + 1` distinct base points exist (`exists_depthThreeCircuit_descent_of_injective`).

## Main definitions

* `Cslib.Circuits.Arithmetic.DepthReduction.powerBasisPoly`: polynomial lift of an element of `L`
  along a `PowerBasis K L`.
* `Cslib.Circuits.Arithmetic.DepthReduction.descentWeight`: `θ ^ 0`-coordinate projection of the
  `r`-th Lagrange basis polynomial evaluated at `pb.gen`.
* `Cslib.Circuits.Arithmetic.DepthReduction.evalPowerBasisTerm`,
  `Cslib.Circuits.Arithmetic.DepthReduction.scaleDepthThreeTerm`,
  `Cslib.Circuits.Arithmetic.DepthReduction.descendDepthThreeCircuit`,
  `Cslib.Circuits.Arithmetic.DepthReduction.renameDepthThreeCircuit`,
  `Cslib.Circuits.Arithmetic.DepthReduction.depthThreeToSPCircuit`: explicit base-field
  evaluation, scalar absorption, Lagrange descent, variable renaming, and `SPCircuit` bridge
  operators on `DepthThreeTerm` and `DepthThreeCircuit`.

## Main results

* `Cslib.Circuits.Arithmetic.DepthReduction.eq_sum_descentWeight_eval`: general polynomial descent
  identity over any `PowerBasis K L` and injective interpolation points `α`.
* `Cslib.Circuits.Arithmetic.DepthReduction.polynomial_descendDepthThreeCircuit`: exact evaluation
  of `descendDepthThreeCircuit pb α C`.
* `Cslib.Circuits.Arithmetic.DepthReduction.exists_depthThreeCircuit_descent_of_injective`:
  GKKS §4.3.1 Lemma 4.9 given any `(m - 1) * D + 1` distinct base-field points.
* `Cslib.Circuits.Arithmetic.DepthReduction.exists_depthThreeCircuit_descent`:
  GKKS §4.3.1 Lemma 4.9 over any infinite field `K` and finite separable extension `L / K`
  (covering every `[Field K] [CharZero K]`, including `ℚ`).
* `Cslib.Circuits.Arithmetic.DepthReduction.exists_depthThreeCircuit_of_monomials`:
  direct monomial-sum `DepthThreeCircuit` compilation for polynomials of total degree `≤ d`.

## References

* [A. Gupta, P. Kamath, N. Kayal, R. Saptharishi, *Arithmetic Circuits: A Chasm at Depth
  Three*][GuptaKamathKayalSaptharishi2013], ECCC TR13-026 Revision 1, §4.3.1 Lemma 4.9 (pp. 11-12).
* Reuses `SPCircuit` from `CslibFrontier/Computability/Circuit/Arithmetic/SPCircuit.lean`
  (author: Karn Seth), `DepthThreeTerm` and `DepthThreeCircuit` from
  `CslibFrontier/Computability/Circuit/Arithmetic/DepthThreeFiniteField/RankSplitting.lean`
  (authors: Karn Seth, Sam Schlesinger), `Cslib.Circuits.DepthThree.Term` from
  `CslibFrontier/Computability/Circuit/Arithmetic/DepthThree.lean` (author: Aviv Bar Natan),
  `monomialExponentsLe` from
  `CslibFrontier/Computability/Circuit/Arithmetic/ShiftedPartial/Basic.lean` (Samuel Schlesinger),
  and `List.foldr_map_max_le_iff` from `CslibFrontier/Foundations/Data/List/FoldMax.lean`
  (Samuel Schlesinger).
-/

public section

namespace Cslib.Circuits.Arithmetic.DepthReduction

open Finset MvPolynomial Cslib.Circuits.Arithmetic
open scoped BigOperators

universe u v w

/-! ### 1. Power-basis polynomial lift and Lagrange projection identity -/

section PowerBasisLift

variable {K : Type u} {L : Type v}

/-- Lift `a : L` to the unique polynomial of degree `< pb.dim` in `K[X]` whose evaluation at
`pb.gen` equals `a`. -/
noncomputable def powerBasisPoly [CommRing K] [Ring L] [Algebra K L]
    (pb : PowerBasis K L) (a : L) : Polynomial K :=
  ∑ j : Fin pb.dim, Polynomial.C (pb.basis.repr a j) * Polynomial.X ^ j.val

/-- Coefficient formula for `powerBasisPoly pb a`. -/
@[simp, scoped grind =] theorem coeff_powerBasisPoly [CommRing K] [Ring L] [Algebra K L]
    (pb : PowerBasis K L) (a : L) (k : ℕ) :
    (powerBasisPoly pb a).coeff k =
      if hk : k < pb.dim then pb.basis.repr a ⟨k, hk⟩ else 0 := by
  simp only [powerBasisPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj
      exact ite_eq_right fun h => hj (Fin.ext h.symm)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun j _ => ite_eq_right fun (h : k = j.val) => hk (h ▸ j.isLt)

/-- Evaluating `powerBasisPoly pb a` at `pb.gen` recovers `a`. -/
@[simp, scoped grind =] theorem aeval_powerBasisPoly [CommRing K] [Ring L] [Algebra K L]
    (pb : PowerBasis K L) (a : L) :
    Polynomial.aeval pb.gen (powerBasisPoly pb a) = a := by
  simp only [powerBasisPoly, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  conv_rhs => rw [← pb.basis.sum_repr a]
  exact Finset.sum_congr rfl fun j _ => by rw [pb.basis_eq_pow, Algebra.smul_def]

/-- `powerBasisPoly pb a` has degree at most `pb.dim - 1`. -/
theorem natDegree_powerBasisPoly_le [CommRing K] [Ring L] [Nontrivial L] [Algebra K L]
    (pb : PowerBasis K L) (a : L) :
    (powerBasisPoly pb a).natDegree ≤ pb.dim - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [coeff_powerBasisPoly, dite_eq_right]
  have hpos := pb.dim_pos
  omega

scoped grind_pattern natDegree_powerBasisPoly_le => powerBasisPoly pb a

section FieldLift

variable [Field K] [Field L] [Algebra K L]

/-- Projection of the `r`-th Lagrange basis polynomial evaluated at `pb.gen` onto the `1 = pb.gen^0`
coordinate of `pb.basis`. -/
noncomputable def descentWeight (pb : PowerBasis K L) {N : ℕ}
    (α : Fin N → K) (r : Fin N) : K :=
  pb.basis.coord ⟨0, pb.dim_pos⟩ (Polynomial.aeval pb.gen (Lagrange.basis Finset.univ α r))

/-- Defining equation for `descentWeight pb α r`. -/
@[scoped grind =] theorem descentWeight_eq (pb : PowerBasis K L) {N : ℕ}
    (α : Fin N → K) (r : Fin N) :
    descentWeight pb α r =
      pb.basis.coord ⟨0, pb.dim_pos⟩
        (Polynomial.aeval pb.gen (Lagrange.basis Finset.univ α r)) := by
  rfl

/-- Coordinate `0` of `pb.basis` acts as a `K`-linear retraction of `algebraMap K L`. -/
private theorem coord_zero_algebraMap (pb : PowerBasis K L) (c : K) :
    pb.basis.coord ⟨0, pb.dim_pos⟩ (algebraMap K L c) = c := by
  have h1 : (1 : L) = pb.basis ⟨0, pb.dim_pos⟩ := by simp [pb.basis_eq_pow]
  rw [Algebra.algebraMap_eq_smul_one, h1, map_smul, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- **General polynomial descent identity**: if `P : Polynomial (MvPolynomial σ K)` of degree `< N`
evaluates at `pb.gen` to `MvPolynomial.map (algebraMap K L) f`, then `f` is the `descentWeight`
combination of `P.eval (MvPolynomial.C (α r))` over any `N` distinct nodes `α : Fin N → K`. -/
theorem eq_sum_descentWeight_eval {σ : Type w} (pb : PowerBasis K L) {N : ℕ}
    {α : Fin N → K} (hα : Function.Injective α)
    (P : Polynomial (MvPolynomial σ K)) (hP : P.natDegree < N) (f : MvPolynomial σ K)
    (hf : MvPolynomial.map (algebraMap K L) f =
      Polynomial.eval₂ (MvPolynomial.map (algebraMap K L)) (MvPolynomial.C pb.gen) P) :
    f = ∑ r : Fin N, MvPolynomial.C (descentWeight pb α r) * P.eval (MvPolynomial.C (α r)) := by
  have hPsum : P = ∑ j : Fin N, Polynomial.C (P.coeff j.val) * Polynomial.X ^ j.val :=
    (Polynomial.as_sum_range' P N hP).trans <| by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ => Polynomial.C_mul_X_pow_eq_monomial.symm
  ext e
  let pe : Polynomial K :=
    ∑ j : Fin N, Polynomial.C ((P.coeff j.val).coeff e) * Polynomial.X ^ j.val
  have hpe_deg : pe.degree < (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr fun j _ =>
        (Polynomial.degree_C_mul_X_pow_le j.val _).trans_lt (WithBot.coe_lt_coe.mpr j.isLt))
  have hpe_eval (x : K) : pe.eval x = (P.eval (MvPolynomial.C x)).coeff e := by
    conv_rhs => rw [hPsum]
    simp only [pe, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, MvPolynomial.coeff_sum, ← map_pow, mul_comm _ (C _),
      MvPolynomial.coeff_C_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hpe_aeval : Polynomial.aeval pb.gen pe = algebraMap K L (f.coeff e) := by
    have hcoeff := congrArg (fun q : MvPolynomial σ L => q.coeff e) hf
    rw [MvPolynomial.coeff_map, hPsum] at hcoeff
    rw [hcoeff]
    change Polynomial.aeval pb.gen pe =
      (Polynomial.eval₂RingHom (MvPolynomial.map (algebraMap K L)) (MvPolynomial.C pb.gen)
        (∑ j : Fin N, Polynomial.C (P.coeff j.val) * Polynomial.X ^ j.val)).coeff e
    simp only [pe, map_sum, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      MvPolynomial.coeff_sum, Polynomial.aeval_C]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval₂_X_pow, Polynomial.aeval_X_pow, ← map_pow, mul_comm _ (C _),
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, mul_comm]
  have hlag := Lagrange.eq_interpolate hα.injOn hpe_deg
  have hproj := congrArg (fun q => pb.basis.coord ⟨0, pb.dim_pos⟩ (Polynomial.aeval pb.gen q)) hlag
  rw [hpe_aeval, coord_zero_algebraMap, Lagrange.interpolate_apply] at hproj
  rw [hproj, MvPolynomial.coeff_sum]
  simp only [map_sum, map_mul, Polynomial.aeval_C, ← Algebra.smul_def, map_smul, smul_eq_mul,
    hpe_eval, MvPolynomial.coeff_C_mul, descentWeight_eq]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

end FieldLift

end PowerBasisLift

/-! ### 2. Depth-three term and circuit descent operators -/

section CircuitDescent

variable {K : Type u} {L : Type v} {σ : Type w}

/-- Evaluate the power-basis lifted polynomials of a `DepthThreeTerm L σ` at a base-field point
`x : K`, producing a `DepthThreeTerm K σ` of identical `fanIn`. -/
noncomputable def evalPowerBasisTerm [CommRing K] [Ring L] [Algebra K L]
    (pb : PowerBasis K L) (x : K) (T : DepthThreeTerm L σ) : DepthThreeTerm K σ where
  fanIn := T.fanIn
  term :=
    { coefficients := fun j v => (powerBasisPoly pb (T.term.coefficients j v)).eval x
      constants := fun j => (powerBasisPoly pb (T.term.constants j)).eval x }

/-- `evalPowerBasisTerm` preserves product fan-in. -/
@[simp, scoped grind =] theorem fanIn_evalPowerBasisTerm [CommRing K] [Ring L] [Algebra K L]
    (pb : PowerBasis K L) (x : K) (T : DepthThreeTerm L σ) :
    (evalPowerBasisTerm pb x T).fanIn = T.fanIn := by
  simp [evalPowerBasisTerm]

/-- Coefficient defining equation for `evalPowerBasisTerm pb x T`. -/
@[scoped grind =] theorem coefficients_evalPowerBasisTerm [CommRing K] [Ring L] [Algebra K L]
    (pb : PowerBasis K L) (x : K) (T : DepthThreeTerm L σ)
    (j : Fin (evalPowerBasisTerm pb x T).fanIn) (v : σ) :
    (evalPowerBasisTerm pb x T).term.coefficients j v =
      (powerBasisPoly pb
        (T.term.coefficients (j.cast (fanIn_evalPowerBasisTerm pb x T)) v)).eval x := by
  rfl

/-- Constant-term defining equation for `evalPowerBasisTerm pb x T`. -/
@[scoped grind =] theorem constants_evalPowerBasisTerm [CommRing K] [Ring L] [Algebra K L]
    (pb : PowerBasis K L) (x : K) (T : DepthThreeTerm L σ)
    (j : Fin (evalPowerBasisTerm pb x T).fanIn) :
    (evalPowerBasisTerm pb x T).term.constants j =
      (powerBasisPoly pb
        (T.term.constants (j.cast (fanIn_evalPowerBasisTerm pb x T)))).eval x := by
  rfl

/-- Polynomial evaluation formula for `evalPowerBasisTerm pb x T`. -/
@[simp, scoped grind =] theorem polynomial_evalPowerBasisTerm [CommRing K] [Ring L] [Algebra K L]
    [Fintype σ] (pb : PowerBasis K L) (x : K) (T : DepthThreeTerm L σ) :
    (evalPowerBasisTerm pb x T).polynomial =
      ∏ j : Fin T.fanIn,
        ((∑ v : σ, (powerBasisPoly pb (T.term.coefficients j v)).eval x • X v) +
          MvPolynomial.C ((powerBasisPoly pb (T.term.constants j)).eval x)) := by
  rfl

/-- Absorb a scalar `c : K` into a `DepthThreeTerm K σ`. For `fanIn = 0`, introduces a single
constant factor `c`; for `fanIn ≥ 1`, scales the `0`-th affine factor by `c`. -/
def scaleDepthThreeTerm [CommSemiring K] (c : K) (T : DepthThreeTerm K σ) :
    DepthThreeTerm K σ :=
  match T with
  | ⟨0, _⟩ => ⟨1, ⟨fun _ _ => 0, fun _ => c⟩⟩
  | ⟨k + 1, t⟩ =>
    ⟨k + 1,
      { coefficients := fun j v => if j.val = 0 then c * t.coefficients j v else t.coefficients j v
        constants := fun j => if j.val = 0 then c * t.constants j else t.constants j }⟩

/-- Product fan-in of `scaleDepthThreeTerm c T` is `max 1 T.fanIn`. -/
@[simp, scoped grind =] theorem fanIn_scaleDepthThreeTerm [CommSemiring K] (c : K)
    (T : DepthThreeTerm K σ) : (scaleDepthThreeTerm c T).fanIn = max 1 T.fanIn := by
  rcases T with ⟨_ | k, t⟩ <;> simp [scaleDepthThreeTerm]

/-- Scaling a `DepthThreeTerm` multiplies its computed polynomial by `MvPolynomial.C c`. -/
@[simp, scoped grind =] theorem polynomial_scaleDepthThreeTerm [CommRing K] [Fintype σ]
    (c : K) (T : DepthThreeTerm K σ) :
    (scaleDepthThreeTerm c T).polynomial = MvPolynomial.C c * T.polynomial := by
  rcases T with ⟨_ | k, t⟩
  · change (∏ _ : Fin 1, _) = _
    rw [Fin.prod_univ_one]
    simp [scaleDepthThreeTerm, DepthThreeTerm.polynomial, Cslib.Circuits.DepthThree.Term.polynomial]
  · change (∏ j : Fin (k + 1),
        ((∑ v, (if j.val = 0 then c * t.coefficients j v else t.coefficients j v) • X v) +
          MvPolynomial.C (if j.val = 0 then c * t.constants j else t.constants j))) = _
    rw [Fin.prod_univ_succ, DepthThreeTerm.polynomial, Cslib.Circuits.DepthThree.Term.polynomial,
      Fin.prod_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, ← mul_assoc]
    congr 1
    simp_rw [smul_eq_C_mul, map_mul, mul_assoc, ← Finset.mul_sum, ← mul_add]

/-- Every scaled `DepthThreeTerm` has product fan-in at least `1`. -/
theorem one_le_fanIn_scaleDepthThreeTerm [CommSemiring K] (c : K) (T : DepthThreeTerm K σ) :
    1 ≤ (scaleDepthThreeTerm c T).fanIn := by
  rw [fanIn_scaleDepthThreeTerm]
  exact le_max_left 1 _

scoped grind_pattern one_le_fanIn_scaleDepthThreeTerm => scaleDepthThreeTerm c T

/-- Total size of a `DepthThreeCircuit` with every product fan-in `≤ B` is at most
`C.topFanIn * (B + 1)`. -/
theorem totalSize_le_of_fanIn_le {C : DepthThreeCircuit K σ} {B : ℕ}
    (hB : ∀ T ∈ C.terms, T.fanIn ≤ B) : C.totalSize ≤ C.topFanIn * (B + 1) := by
  have hsum : ∀ L : List (DepthThreeTerm K σ), (∀ T ∈ L, T.fanIn ≤ B) →
      (L.map DepthThreeTerm.fanIn).sum ≤ L.length * B := by
    intro L
    induction L with
    | nil => exact fun _ => by simp
    | cons T tl ih =>
      intro h
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
      have h1 := h T List.mem_cons_self
      have h2 := ih fun T' hT' => h T' (.tail T hT')
      omega
  have hle := hsum C.terms hB
  simp only [DepthThreeCircuit.totalSize, DepthThreeCircuit.topFanIn, mul_add, mul_one]
  omega

/-- Descend a `DepthThreeCircuit L σ` to `K` using `pb : PowerBasis K L` and interpolation nodes
`α : Fin N → K`. -/
noncomputable def descendDepthThreeCircuit [Field K] [Field L] [Algebra K L]
    (pb : PowerBasis K L) {N : ℕ} (α : Fin N → K) (C : DepthThreeCircuit L σ) :
    DepthThreeCircuit K σ where
  terms := C.terms.flatMap fun T =>
    List.ofFn fun r : Fin N =>
      scaleDepthThreeTerm (descentWeight pb α r) (evalPowerBasisTerm pb (α r) T)

/-- Top fan-in of `descendDepthThreeCircuit pb α C` equals `C.topFanIn * N`. -/
@[simp, scoped grind =] theorem topFanIn_descendDepthThreeCircuit [Field K] [Field L] [Algebra K L]
    (pb : PowerBasis K L) {N : ℕ} (α : Fin N → K) (C : DepthThreeCircuit L σ) :
    (descendDepthThreeCircuit pb α C).topFanIn = C.topFanIn * N := by
  simp [descendDepthThreeCircuit, DepthThreeCircuit.topFanIn, List.length_flatMap, List.map_const']

/-- Every term of `descendDepthThreeCircuit pb α C` has fan-in at most `max 1 B` whenever every
term of `C` has fan-in at most `B`. -/
theorem fanIn_le_of_mem_descendDepthThreeCircuit [Field K] [Field L] [Algebra K L]
    (pb : PowerBasis K L) {N B : ℕ} (α : Fin N → K) {C : DepthThreeCircuit L σ}
    (hB : ∀ T ∈ C.terms, T.fanIn ≤ B) {T' : DepthThreeTerm K σ}
    (hT' : T' ∈ (descendDepthThreeCircuit pb α C).terms) : T'.fanIn ≤ max 1 B := by
  obtain ⟨T, hTC, hmem⟩ := List.mem_flatMap.mp hT'
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hmem
  rw [fanIn_scaleDepthThreeTerm, fanIn_evalPowerBasisTerm]
  exact max_le_max_left 1 (hB T hTC)

/-- Polynomial in `(MvPolynomial σ K)[Y]` lifting a single `DepthThreeTerm L σ` along `pb`. -/
private noncomputable def liftTermPoly [Field K] [Field L] [Algebra K L] [Fintype σ]
    (pb : PowerBasis K L) (T : DepthThreeTerm L σ) : Polynomial (MvPolynomial σ K) :=
  ∏ j : Fin T.fanIn,
    ((∑ v : σ, (powerBasisPoly pb (T.term.coefficients j v)).map MvPolynomial.C *
        Polynomial.C (X v)) +
      (powerBasisPoly pb (T.term.constants j)).map MvPolynomial.C)

private theorem natDegree_liftTermPoly_le [Field K] [Field L] [Algebra K L] [Fintype σ]
    (pb : PowerBasis K L) (T : DepthThreeTerm L σ) :
    (liftTermPoly pb T).natDegree ≤ (pb.dim - 1) * T.fanIn := by
  have hpb (a : L) := natDegree_powerBasisPoly_le pb a
  have hsum (j : Fin T.fanIn) :
      (∑ v : σ, (powerBasisPoly pb (T.term.coefficients j v)).map MvPolynomial.C *
        Polynomial.C (X v)).natDegree ≤ pb.dim - 1 := by
    nat_degree
  nat_degree [liftTermPoly]
  simp [mul_comm]

private theorem eval_liftTermPoly [Field K] [Field L] [Algebra K L] [Fintype σ]
    (pb : PowerBasis K L) (T : DepthThreeTerm L σ) (x : K) :
    (liftTermPoly pb T).eval (MvPolynomial.C x) = (evalPowerBasisTerm pb x T).polynomial := by
  simp only [liftTermPoly, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_apply,
    polynomial_evalPowerBasisTerm, smul_eq_C_mul]

private theorem eval₂_liftTermPoly [Field K] [Field L] [Algebra K L] [Fintype σ]
    (pb : PowerBasis K L) (T : DepthThreeTerm L σ) :
    Polynomial.eval₂ (MvPolynomial.map (algebraMap K L)) (MvPolynomial.C pb.gen)
      (liftTermPoly pb T) = T.polynomial := by
  let Φ : Polynomial (MvPolynomial σ K) →+* MvPolynomial σ L :=
    Polynomial.eval₂RingHom (MvPolynomial.map (algebraMap K L)) (MvPolynomial.C pb.gen)
  have hev (p : Polynomial K) :
      Φ (p.map MvPolynomial.C) = MvPolynomial.C (Polynomial.aeval pb.gen p) := by
    change Polynomial.eval₂ (MvPolynomial.map (algebraMap K L)) (MvPolynomial.C pb.gen)
        (p.map MvPolynomial.C) = _
    rw [Polynomial.eval₂_map, Polynomial.aeval_def,
      show (MvPolynomial.map (algebraMap K L)).comp (MvPolynomial.C (σ := σ)) =
        (MvPolynomial.C (σ := σ)).comp (algebraMap K L) from
          RingHom.ext fun c => by simp,
      ← Polynomial.hom_eval₂]
  have hC (p : MvPolynomial σ K) : Φ (Polynomial.C p) = MvPolynomial.map (algebraMap K L) p := by
    simp [Φ]
  change Φ (liftTermPoly pb T) = T.polynomial
  simp only [liftTermPoly, map_prod, map_add, map_sum, map_mul, hC, MvPolynomial.map_X, hev,
    aeval_powerBasisPoly, DepthThreeTerm.polynomial, Cslib.Circuits.DepthThree.Term.polynomial,
    smul_eq_C_mul]

/-- **Correctness of `descendDepthThreeCircuit`**: if `C : DepthThreeCircuit L σ` computes
`MvPolynomial.map (algebraMap K L) f`, `α : Fin N → K` is injective, and every term `T ∈ C.terms`
satisfies `(pb.dim - 1) * T.fanIn < N`, then `descendDepthThreeCircuit pb α C` computes `f`. -/
theorem polynomial_descendDepthThreeCircuit [Field K] [Field L] [Algebra K L] [Fintype σ]
    (pb : PowerBasis K L) {N : ℕ} {α : Fin N → K} (hα : Function.Injective α)
    {C : DepthThreeCircuit L σ} {f : MvPolynomial σ K}
    (hf : MvPolynomial.map (algebraMap K L) f = C.polynomial)
    (hN : ∀ T ∈ C.terms, (pb.dim - 1) * T.fanIn < N) :
    (descendDepthThreeCircuit pb α C).polynomial = f := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hempty : C.terms = [] := List.eq_nil_iff_forall_not_mem.mpr fun T hT =>
      Nat.not_lt_zero _ (hN T hT)
    have h0 : MvPolynomial.map (algebraMap K L) f = 0 := by
      simpa [DepthThreeCircuit.polynomial, hempty] using hf
    have hf0 : f = 0 := MvPolynomial.map_injective _ (algebraMap K L).injective (by simpa using h0)
    simp [descendDepthThreeCircuit, DepthThreeCircuit.polynomial, hempty, hf0]
  · let P : Polynomial (MvPolynomial σ K) := (C.terms.map (liftTermPoly pb)).sum
    have hPdeg : P.natDegree < N := by
      refine Nat.lt_of_le_of_lt ((Polynomial.natDegree_list_sum_le _).trans ?_)
        (Nat.sub_lt hNpos Nat.one_pos)
      refine (List.foldr_map_max_le_iff _).mpr fun q hq => ?_
      obtain ⟨T, hTC, rfl⟩ := List.mem_map.mp hq
      exact Nat.le_sub_one_of_lt ((natDegree_liftTermPoly_le pb T).trans_lt (hN T hTC))
    have hPeval₂ :
        Polynomial.eval₂ (MvPolynomial.map (algebraMap K L)) (MvPolynomial.C pb.gen) P =
          C.polynomial := by
      simp [P, DepthThreeCircuit.polynomial, Polynomial.eval₂_list_sum, List.map_map,
        Function.comp_def, eval₂_liftTermPoly]
    have hPeval (x : K) :
        P.eval (MvPolynomial.C x) =
          (C.terms.map fun T => (evalPowerBasisTerm pb x T).polynomial).sum := by
      change (Polynomial.evalRingHom (MvPolynomial.C x)) P = _
      simp [P, map_list_sum, List.map_map, Function.comp_def, eval_liftTermPoly]
    rw [eq_sum_descentWeight_eval pb hα P hPdeg f (hf.trans hPeval₂.symm)]
    simp only [descendDepthThreeCircuit, DepthThreeCircuit.polynomial, List.flatMap_def,
      List.map_flatten, List.sum_flatten, List.map_map, List.map_ofFn, List.sum_ofFn,
      Function.comp_def, polynomial_scaleDepthThreeTerm, hPeval]
    have hswap : ∀ L : List (DepthThreeTerm L σ),
        (L.map fun T => ∑ r : Fin N, MvPolynomial.C (descentWeight pb α r) *
          (evalPowerBasisTerm pb (α r) T).polynomial).sum =
        ∑ r : Fin N, MvPolynomial.C (descentWeight pb α r) *
          (L.map fun T => (evalPowerBasisTerm pb (α r) T).polynomial).sum := fun L => by
      induction L with
      | nil => simp
      | cons T tl ih =>
        simp only [List.map_cons, List.sum_cons, ih, mul_add, Finset.sum_add_distrib]
    exact hswap C.terms

end CircuitDescent

/-! ### 3. GKKS Lemma 4.9: field descent via primitive elements -/

section Lemma49

variable {K : Type u} {L : Type v} {σ : Type w}

/-- **GKKS Lemma 4.9 (explicit interpolation points)**
([GuptaKamathKayalSaptharishi2013, §4.3.1 Lemma 4.9, pp. 11-12]): if `L / K` is a finite separable
extension of degree `m = Module.finrank K L`, `α : Fin ((m - 1) * D + 1) → K` is injective, and
`C : DepthThreeCircuit L σ` with every product fan-in `≤ D` computes
`MvPolynomial.map (algebraMap K L) f`, then `f` is computed by a `DepthThreeCircuit K σ` over `K`
of exact `topFanIn = C.topFanIn * ((m - 1) * D + 1)`, every product fan-in `≤ D`, and
`totalSize ≤ C.topFanIn * ((m - 1) * D + 1) * (D + 1)`. -/
theorem exists_depthThreeCircuit_descent_of_injective [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [Fintype σ]
    {D : ℕ} (C : DepthThreeCircuit L σ) (f : MvPolynomial σ K)
    (hf : MvPolynomial.map (algebraMap K L) f = C.polynomial)
    (hD : ∀ T ∈ C.terms, T.fanIn ≤ D)
    {α : Fin ((Module.finrank K L - 1) * D + 1) → K} (hα : Function.Injective α) :
    ∃ C' : DepthThreeCircuit K σ,
      C'.polynomial = f ∧
      C'.topFanIn = C.topFanIn * ((Module.finrank K L - 1) * D + 1) ∧
      (∀ T ∈ C'.terms, T.fanIn ≤ D) ∧
      C'.totalSize ≤ C.topFanIn * ((Module.finrank K L - 1) * D + 1) * (D + 1) := by
  rcases Nat.eq_zero_or_pos D with rfl | hDpos
  · let C' : DepthThreeCircuit K σ :=
      ⟨List.replicate C.topFanIn ⟨0, ⟨Fin.elim0, Fin.elim0⟩⟩⟩
    have hCpoly : C.polynomial = MvPolynomial.C (C.topFanIn : L) := by
      have h1 : ∀ T ∈ C.terms, T.polynomial = 1 := fun T hT => by
        have h0 : T.fanIn = 0 := Nat.eq_zero_of_le_zero (hD T hT)
        rcases T with ⟨k, t⟩
        subst h0
        simp [DepthThreeTerm.polynomial, Cslib.Circuits.DepthThree.Term.polynomial]
      rw [DepthThreeCircuit.polynomial, List.map_congr_left h1, List.map_const',
        List.sum_replicate, nsmul_eq_mul, mul_one, map_natCast, DepthThreeCircuit.topFanIn]
    have hf_eq : f = MvPolynomial.C (C.topFanIn : K) :=
      MvPolynomial.map_injective (algebraMap K L) (algebraMap K L).injective (by
        simp [hf, hCpoly])
    have hC'poly : C'.polynomial = f := by
      rw [hf_eq]
      simp [C', DepthThreeCircuit.polynomial, DepthThreeTerm.polynomial,
        Cslib.Circuits.DepthThree.Term.polynomial, List.map_replicate, List.sum_replicate]
    have hC'top : C'.topFanIn = C.topFanIn * ((Module.finrank K L - 1) * 0 + 1) := by
      simp [C', DepthThreeCircuit.topFanIn]
    have hC'fan : ∀ T ∈ C'.terms, T.fanIn ≤ 0 := fun T hT => by
      rw [List.mem_replicate.mp hT |>.2]
    exact ⟨C', hC'poly, hC'top, hC'fan,
      (totalSize_le_of_fanIn_le hC'fan).trans_eq (by rw [hC'top])⟩
  · let pb : PowerBasis K L := Field.powerBasisOfFiniteOfSeparable K L
    have hdim : pb.dim = Module.finrank K L := pb.finrank.symm
    let C' := descendDepthThreeCircuit pb α C
    have hfan : ∀ T ∈ C'.terms, T.fanIn ≤ D := fun T hT =>
      (fanIn_le_of_mem_descendDepthThreeCircuit pb α hD hT).trans (max_le hDpos le_rfl)
    refine ⟨C', polynomial_descendDepthThreeCircuit pb hα hf fun T hT => ?_,
      topFanIn_descendDepthThreeCircuit pb α C, hfan, ?_⟩
    · rw [hdim]
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (hD T hT))
    · exact (totalSize_le_of_fanIn_le hfan).trans_eq
        (by rw [topFanIn_descendDepthThreeCircuit])

/-- **GKKS Lemma 4.9 (arbitrary infinite field / characteristic zero)**
([GuptaKamathKayalSaptharishi2013, §4.3.1 Lemma 4.9, pp. 11-12]): over any infinite field `K` and
finite separable extension `L / K` of degree `m = Module.finrank K L` (in particular over every
`[Field K] [CharZero K]`, including `ℚ`), any `DepthThreeCircuit L σ` with product fan-in `≤ D`
computing a `K`-polynomial `f` descends to a `DepthThreeCircuit K σ` over `K` with exact
`topFanIn = C.topFanIn * ((m - 1) * D + 1)`, every product fan-in `≤ D`, and
`totalSize ≤ C.topFanIn * ((m - 1) * D + 1) * (D + 1)`. -/
theorem exists_depthThreeCircuit_descent [Field K] [Infinite K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [Fintype σ]
    {D : ℕ} (C : DepthThreeCircuit L σ) (f : MvPolynomial σ K)
    (hf : MvPolynomial.map (algebraMap K L) f = C.polynomial)
    (hD : ∀ T ∈ C.terms, T.fanIn ≤ D) :
    ∃ C' : DepthThreeCircuit K σ,
      C'.polynomial = f ∧
      C'.topFanIn = C.topFanIn * ((Module.finrank K L - 1) * D + 1) ∧
      (∀ T ∈ C'.terms, T.fanIn ≤ D) ∧
      C'.totalSize ≤ C.topFanIn * ((Module.finrank K L - 1) * D + 1) * (D + 1) := by
  let N := (Module.finrank K L - 1) * D + 1
  let e : ℕ ↪ K := Infinite.natEmbedding K
  exact exists_depthThreeCircuit_descent_of_injective C f hf hD
    (α := fun r : Fin N => e r.val) (fun r₁ r₂ h => Fin.ext (e.injective h))

end Lemma49

/-! ### 4. Variable renaming on `DepthThreeCircuit` -/

section Rename

variable {K : Type u}

/-- Rename variables of a `DepthThreeCircuit` along `ι : Fin n → Fin m` (preserving `topFanIn`,
`totalSize`, and every term's `fanIn`). -/
def renameDepthThreeCircuit [CommSemiring K] {n m : ℕ} (ι : Fin n → Fin m)
    (D : DepthThreeCircuit K (Fin n)) : DepthThreeCircuit K (Fin m) :=
  ⟨D.terms.map fun T =>
    ⟨T.fanIn, ⟨fun j w => ∑ v : Fin n with ι v = w, T.term.coefficients j v, T.term.constants⟩⟩⟩

/-- `renameDepthThreeCircuit` preserves top fan-in. -/
@[simp, scoped grind =]
theorem topFanIn_renameDepthThreeCircuit [CommSemiring K] {n m : ℕ} (ι : Fin n → Fin m)
    (D : DepthThreeCircuit K (Fin n)) :
    (renameDepthThreeCircuit ι D).topFanIn = D.topFanIn := by
  simp [renameDepthThreeCircuit, DepthThreeCircuit.topFanIn]

/-- `renameDepthThreeCircuit` preserves the list of product fan-ins of its terms. -/
@[simp, scoped grind =]
theorem map_fanIn_renameDepthThreeCircuit [CommSemiring K] {n m : ℕ} (ι : Fin n → Fin m)
    (D : DepthThreeCircuit K (Fin n)) :
    (renameDepthThreeCircuit ι D).terms.map DepthThreeTerm.fanIn =
      D.terms.map DepthThreeTerm.fanIn := by
  simp [renameDepthThreeCircuit, List.map_map, Function.comp_def]

/-- Every term of `renameDepthThreeCircuit ι D` has product fan-in at most `B` whenever every
term of `D` does. -/
theorem fanIn_le_of_mem_renameDepthThreeCircuit [CommSemiring K] {n m B : ℕ}
    (ι : Fin n → Fin m) {D : DepthThreeCircuit K (Fin n)}
    (hB : ∀ T ∈ D.terms, T.fanIn ≤ B) {T' : DepthThreeTerm K (Fin m)}
    (hT' : T' ∈ (renameDepthThreeCircuit ι D).terms) : T'.fanIn ≤ B := by
  obtain ⟨T, hTD, rfl⟩ := List.mem_map.mp hT'
  exact hB T hTD

/-- `renameDepthThreeCircuit` preserves total size. -/
@[simp, scoped grind =]
theorem totalSize_renameDepthThreeCircuit [CommSemiring K] {n m : ℕ} (ι : Fin n → Fin m)
    (D : DepthThreeCircuit K (Fin n)) :
    (renameDepthThreeCircuit ι D).totalSize = D.totalSize := by
  rw [DepthThreeCircuit.totalSize, DepthThreeCircuit.totalSize, map_fanIn_renameDepthThreeCircuit]
  exact congrArg (· + _) (topFanIn_renameDepthThreeCircuit ι D)

/-- `renameDepthThreeCircuit ι D` computes `MvPolynomial.rename ι D.polynomial`. -/
@[simp, scoped grind =]
theorem polynomial_renameDepthThreeCircuit [CommRing K] {n m : ℕ} (ι : Fin n → Fin m)
    (D : DepthThreeCircuit K (Fin n)) :
    (renameDepthThreeCircuit ι D).polynomial = MvPolynomial.rename ι D.polynomial := by
  classical
  simp only [renameDepthThreeCircuit, DepthThreeCircuit.polynomial, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun T _ => ?_
  simp only [Function.comp_def, DepthThreeTerm.polynomial,
    Cslib.Circuits.DepthThree.Term.polynomial, map_prod, map_add, map_sum, map_mul,
    MvPolynomial.rename_C, MvPolynomial.rename_X, smul_eq_C_mul]
  refine Finset.prod_congr rfl fun j _ => congrArg (· + MvPolynomial.C _) ?_
  calc ∑ w : Fin m, (∑ v : Fin n with ι v = w, MvPolynomial.C (T.term.coefficients j v)) * X w
      = ∑ w : Fin m, ∑ v : Fin n with ι v = w,
          MvPolynomial.C (T.term.coefficients j v) * X (ι v) :=
        Finset.sum_congr rfl fun w _ => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
    _ = ∑ v : Fin n, MvPolynomial.C (T.term.coefficients j v) * X (ι v) :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

/-- Exact compilation of a `DepthThreeCircuit K (Fin n)` into an unbounded-fan-in `SPCircuit K n`
of `productDepth ≤ 1` and gate count `D.totalSize + 2`. -/
def depthThreeToSPCircuit [One K] {n : ℕ}
    (D : DepthThreeCircuit K (Fin n)) : SPCircuit K n :=
  let l0 : Circuit (sigmaPiSignature K) n (n + 1) :=
    Circuit.pi fun k : Fin (n + 1) =>
      if hk : k.val < n then Circuit.wiring (sigmaPiSignature K) fun _ => ⟨k.val, hk⟩
      else Circuit.oneGate (SigmaPiOp.const (1 : K)) Fin.elim0
  let M : ℕ := ∑ i : Fin D.topFanIn, D.terms[i].fanIn
  let l1 : Circuit (sigmaPiSignature K) (n + 1) M :=
    Circuit.pi fun idx : Fin M =>
      let p := finSigmaFinEquiv.symm idx
      Circuit.oneGate (SigmaPiOp.add (n + 1) (Fin.snoc (α := fun _ => K)
        (D.terms[p.1].term.coefficients p.2) (D.terms[p.1].term.constants p.2))) id
  let l2 : Circuit (sigmaPiSignature K) M D.topFanIn :=
    Circuit.pi fun i : Fin D.topFanIn =>
      Circuit.oneGate (SigmaPiOp.mul D.terms[i].fanIn) fun j => finSigmaFinEquiv ⟨i, j⟩
  let l3 : Circuit (sigmaPiSignature K) D.topFanIn 1 :=
    Circuit.oneGate (SigmaPiOp.add D.topFanIn fun _ => (1 : K)) id
  ((l3.comp l2).comp l1).comp l0

/-- `depthThreeToSPCircuit D` computes the exact same polynomial as `D`. -/
@[simp, scoped grind =] theorem polynomial_depthThreeToSPCircuit [CommRing K] {n : ℕ}
    (D : DepthThreeCircuit K (Fin n)) :
    (depthThreeToSPCircuit D).polynomial = D.polynomial := by
  unfold depthThreeToSPCircuit SPCircuit.polynomial DepthThreeCircuit.polynomial
  simp only [Circuit.eval_comp, Circuit.eval_pi, Circuit.eval_oneGate,
    sigmaPiInterpretationWith_add, sigmaPiInterpretationWith_mul, id_eq, map_one, one_mul]
  rw [← List.sum_ofFn]
  refine congrArg List.sum (List.ext_getElem (by simp [DepthThreeCircuit.topFanIn]) fun a ha _ =>
    ?_)
  simp only [List.getElem_ofFn, List.getElem_map, DepthThreeTerm.polynomial,
    Cslib.Circuits.DepthThree.Term.polynomial]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.snoc_castSucc, Circuit.eval_wiring,
    Fin.val_last, lt_self_iff_false, Fin.snoc_last, Circuit.eval_oneGate,
    sigmaPiInterpretationWith_const, map_one, mul_one, Fin.eta, smul_eq_C_mul, Function.comp_apply]
  have ha' : a < D.terms.length := by simpa [DepthThreeCircuit.topFanIn] using ha
  have hpair : ∀ p : Σ i : Fin D.topFanIn, Fin D.terms[i].fanIn, p = ⟨⟨a, ha'⟩, j⟩ →
      (∑ x : Fin n, MvPolynomial.C (D.terms[p.1].term.coefficients p.2 x) * X x) +
        MvPolynomial.C (D.terms[p.1].term.constants p.2) =
      (∑ x : Fin n, MvPolynomial.C ((D.terms[a]'ha').term.coefficients j x) * X x) +
        MvPolynomial.C ((D.terms[a]'ha').term.constants j) := by
    rintro _ rfl
    rfl
  exact hpair _ (Equiv.symm_apply_apply finSigmaFinEquiv _)

/-- Gate count of `depthThreeToSPCircuit D` equals `D.totalSize + 2`. -/
@[simp, scoped grind =] theorem size_depthThreeToSPCircuit [One K] {n : ℕ}
    (D : DepthThreeCircuit K (Fin n)) :
    (depthThreeToSPCircuit D).size = D.totalSize + 2 := by
  have hM : (∑ i : Fin D.topFanIn, D.terms[i].fanIn) = (D.terms.map DepthThreeTerm.fanIn).sum := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ext_getElem (by simp [DepthThreeCircuit.topFanIn]) fun _ _ _ => by
      simp)
  unfold depthThreeToSPCircuit
  simp only [Circuit.size_comp, Circuit.size_pi, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.isLt,
    ↓reduceDIte, Circuit.size_wiring, Finset.sum_const_zero, Fin.val_last, lt_self_iff_false,
    Circuit.size_oneGate, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, DepthThreeCircuit.totalSize]
  rw [hM, DepthThreeCircuit.topFanIn]
  omega

/-- `depthThreeToSPCircuit D` has product depth at most `1`. -/
theorem productDepth_depthThreeToSPCircuit_le [One K] {n : ℕ}
    (D : DepthThreeCircuit K (Fin n)) :
    (depthThreeToSPCircuit D).productDepth ≤ 1 := by
  unfold depthThreeToSPCircuit SPCircuit.productDepth
  refine (Circuit.depthWith_comp_le _ _ _).trans <| Nat.add_le_add (b := 1) (d := 0)
    ((Circuit.depthWith_comp_le _ _ _).trans <| Nat.add_le_add (b := 1) (d := 0)
      ((Circuit.depthWith_comp_le _ _ _).trans <| Nat.add_le_add (b := 0) (d := 1) (by simp)
        (Circuit.depthWith_pi_le _ _ fun _ => by simp))
      (Circuit.depthWith_pi_le _ _ fun _ => by simp))
    (Circuit.depthWith_pi_le _ _ fun k => by split_ifs <;> simp)

scoped grind_pattern productDepth_depthThreeToSPCircuit_le => (depthThreeToSPCircuit D).productDepth

/-- Direct monomial-sum `DepthThreeCircuit` for any polynomial of total degree `≤ d` in `n`
variables (`topFanIn ≤ choose (n + d) d`, `totalSize ≤ choose (n + d) d * (max 1 d + 1)`). -/
theorem exists_depthThreeCircuit_of_monomials [CommRing K] {n d : ℕ}
    (p : MvPolynomial (Fin n) K) (hp : p.totalDegree ≤ d) :
    ∃ D : DepthThreeCircuit K (Fin n),
      D.polynomial = p ∧
      D.topFanIn ≤ Nat.choose (n + d) d ∧
      D.totalSize ≤ Nat.choose (n + d) d * (max 1 d + 1) := by
  classical
  let expList (e : Fin n →₀ ℕ) : List (Fin n) :=
    e.support.toList.flatMap fun i => List.replicate (e i) i
  have hlen (e : Fin n →₀ ℕ) : (expList e).length = e.degree := by
    simp [expList, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList, Finsupp.degree_apply]
  have hprod (e : Fin n →₀ ℕ) :
      ((expList e).map (X : Fin n → MvPolynomial (Fin n) K)).prod = MvPolynomial.monomial e 1 := by
    simp only [expList, List.flatMap_def, List.map_flatten, List.prod_flatten, List.map_map,
      Function.comp_def, List.map_replicate, List.prod_replicate]
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList, ← Finset.prod_eq_multiset_prod]
    simpa only [map_one, one_mul, Finsupp.prod] using
      (MvPolynomial.monomial_eq (R := K) (s := e) (a := (1 : K))).symm
  let mkMon (e : Fin n →₀ ℕ) : DepthThreeTerm K (Fin n) :=
    scaleDepthThreeTerm (p.coeff e)
      ⟨(expList e).length, ⟨fun j v => if v = (expList e)[j] then 1 else 0, fun _ => 0⟩⟩
  let D : DepthThreeCircuit K (Fin n) := ⟨p.support.toList.map mkMon⟩
  have hcard : D.topFanIn ≤ Nat.choose (n + d) d := by
    simp only [D, DepthThreeCircuit.topFanIn, List.length_map, Finset.length_toList]
    exact (Finset.card_le_card fun e he => mem_monomialExponentsLe.mpr (by
      rw [Finsupp.degree_apply]
      exact (MvPolynomial.le_totalDegree he).trans hp)).trans (by
      rw [card_monomialExponentsLe, Fintype.card_fin, Nat.choose_symm_add])
  have hfan : ∀ T ∈ D.terms, T.fanIn ≤ max 1 d := fun _ hT => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hT
    simp only [mkMon, fanIn_scaleDepthThreeTerm]
    rw [hlen, Finsupp.degree_apply]
    exact max_le_max_left 1 ((MvPolynomial.le_totalDegree (Finset.mem_toList.mp he)).trans hp)
  refine ⟨D, ?_, hcard, (totalSize_le_of_fanIn_le hfan).trans (Nat.mul_le_mul_right _ hcard)⟩
  simp only [D, DepthThreeCircuit.polynomial, List.map_map, Function.comp_def, ← Multiset.sum_coe,
    ← Multiset.map_coe, Finset.coe_toList]
  conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [polynomial_scaleDepthThreeTerm, DepthThreeTerm.polynomial,
    Cslib.Circuits.DepthThree.Term.polynomial, ← List.prod_ofFn,
    show (List.ofFn fun j : Fin (expList e).length =>
      (∑ v : Fin n, (if v = (expList e)[j] then (1 : K) else 0) • (X v : MvPolynomial (Fin n) K)) +
        MvPolynomial.C (0 : K)) = (expList e).map X from
      List.ext_getElem (by simp) fun _ _ _ => by simp,
    hprod, ← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

end Rename

/-! ### 5. Concrete boundary and `ℚ(√2) → ℚ` non-vacuity witnesses -/

section Witnesses

/-- Degenerate `D = 0` boundary witness: descending a `fanIn = 0` circuit preserves `fanIn = 0`
without introducing a `fanIn = 1` factor. -/
private example :
    ∃ C' : DepthThreeCircuit ℚ (Fin 0),
      C'.polynomial = MvPolynomial.C 2 ∧
      C'.topFanIn = 2 ∧
      ∀ T ∈ C'.terms, T.fanIn ≤ 0 := by
  let C : DepthThreeCircuit ℚ (Fin 0) :=
    ⟨[⟨0, ⟨Fin.elim0, Fin.elim0⟩⟩, ⟨0, ⟨Fin.elim0, Fin.elim0⟩⟩]⟩
  have hf : MvPolynomial.map (algebraMap ℚ ℚ) (MvPolynomial.C 2 : MvPolynomial (Fin 0) ℚ) =
      C.polynomial := by
    simp [C, DepthThreeCircuit.polynomial, DepthThreeTerm.polynomial,
      Cslib.Circuits.DepthThree.Term.polynomial]
    norm_num
    rfl
  obtain ⟨C', hpoly, htop, hfan, _⟩ :=
    exists_depthThreeCircuit_descent (K := ℚ) (L := ℚ) (D := 0) C (MvPolynomial.C 2) hf
      (fun T hT => by rcases List.mem_cons.mp hT with rfl | hT <;> simp_all)
  exact ⟨C', hpoly, by simpa [C, DepthThreeCircuit.topFanIn] using htop, hfan⟩

/-- Concrete `ℚ(√2) → ℚ` field-descent witness: the `ℚ`-irreducible form `X 0 ^ 2 - 2 * X 1 ^ 2`
has a single-term (`topFanIn = 1, fanIn = 2`) `DepthThreeCircuit` over `ℚ(√2)` via
`(X 0 + √2 * X 1) * (X 0 - √2 * X 1)` and descends by `exists_depthThreeCircuit_descent` to a
`DepthThreeCircuit ℚ (Fin 2)` over `ℚ` of `topFanIn = 3` and product fan-in `≤ 2`. -/
private example :
    ∃ C' : DepthThreeCircuit ℚ (Fin 2),
      C'.polynomial = (X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 - MvPolynomial.C 2 * X 1 ^ 2 ∧
      C'.topFanIn = 3 ∧
      ∀ T ∈ C'.terms, T.fanIn ≤ 2 := by
  let q : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C 2
  have hq_deg : q.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C (2 : ℚ)
  have hq_ne : q ≠ 0 := fun h => by simpa [hq_deg] using congrArg Polynomial.natDegree h
  have hq_irr : Irreducible q := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [hq_deg]) fun r hr => ?_
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero, ← Rat.num_div_den r, div_pow,
      div_eq_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr r.den_nz))] at hr
    have hnat : r.num.natAbs ^ 2 = 2 * r.den ^ 2 := by
      have hint : (r.num : ℤ) ^ 2 = 2 * (r.den : ℤ) ^ 2 := by
        exact_mod_cast (show (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 by linarith)
      zify
      simpa [sq_abs] using hint
    obtain ⟨k, hk⟩ := Nat.prime_two.dvd_of_dvd_pow (⟨r.den ^ 2, hnat⟩ : 2 ∣ r.num.natAbs ^ 2)
    have h2b : 2 ∣ r.den := Nat.prime_two.dvd_of_dvd_pow (⟨k ^ 2, by
      have h4 : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
      rw [hk, h4] at hnat
      omega⟩ : 2 ∣ r.den ^ 2)
    have h1 : 2 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd ⟨k, hk⟩ h2b
    rw [r.reduced] at h1
    omega
  have : Fact (Irreducible q) := ⟨hq_irr⟩
  let L := AdjoinRoot q
  let θ : L := AdjoinRoot.root q
  have hθsq : θ ^ 2 = algebraMap ℚ L 2 := by
    have h0 : Polynomial.aeval θ q = 0 := AdjoinRoot.aeval_eq q ▸ AdjoinRoot.mk_self
    simpa [q, sub_eq_zero] using h0
  let pb : PowerBasis ℚ L := AdjoinRoot.powerBasis hq_ne
  have : FiniteDimensional ℚ L := pb.finite
  have hrank : Module.finrank ℚ L = 2 := by rw [pb.finrank, AdjoinRoot.powerBasis_dim, hq_deg]
  let T : DepthThreeTerm L (Fin 2) :=
    ⟨2, ⟨fun j v => if v = 0 then 1 else if j = 0 then θ else -θ, fun _ => 0⟩⟩
  let C : DepthThreeCircuit L (Fin 2) := ⟨[T]⟩
  have hf : MvPolynomial.map (algebraMap ℚ L)
      ((X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 - MvPolynomial.C 2 * X 1 ^ 2) = C.polynomial := by
    simp only [C, T, DepthThreeCircuit.polynomial, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, DepthThreeTerm.polynomial, Cslib.Circuits.DepthThree.Term.polynomial,
      Fin.prod_univ_two, Fin.sum_univ_two, smul_eq_C_mul, map_sub, map_pow, map_mul,
      MvPolynomial.map_C, MvPolynomial.map_X, map_zero, show (1 : Fin 2) ≠ 0 by decide,
      ↓reduceIte, map_one, map_neg, one_mul]
    have hsq : MvPolynomial.C (σ := Fin 2) θ * MvPolynomial.C θ =
        MvPolynomial.C (algebraMap ℚ L 2) := by rw [← map_mul, ← sq, hθsq]
    linear_combination X (1 : Fin 2) ^ 2 * hsq
  obtain ⟨C', hpoly, htop, hfan, _⟩ :=
    exists_depthThreeCircuit_descent (K := ℚ) (L := L) (D := 2) C _ hf
      (fun T' hT' => by simp_all [C, T])
  exact ⟨C', hpoly, by simpa [C, DepthThreeCircuit.topFanIn, hrank] using htop, hfan⟩

end Witnesses

end Cslib.Circuits.Arithmetic.DepthReduction
