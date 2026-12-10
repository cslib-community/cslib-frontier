/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.FieldOps
public import CslibFrontier.Computability.PolyTime.GaloisRingArithmetic
public import Mathlib.Algebra.Polynomial.BigOperators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.List.GetD

/-!
# Polynomials over `(ℤ / 2 ^ p)[U] / (f)` and Lagrange interpolation, on coefficient lists

Polynomials in `z` over the coefficient ring `A_p = (ℤ / 2 ^ p)[U] / (f)` of
`CslibFrontier/Computability/PolyTime/GaloisRingArithmetic.lean` are lists of coefficients,
constant first, each a coefficient list of `A_p` (`GaloisRingArith.pval`). All polynomial
operations and coefficient-list Lagrange interpolation instantiate the shared `Cslib.FieldOps`
interface (`GaloisRingArith.galoisOps`):

* **Addition** (`GaloisRingArith.padd`), **scaling** (`GaloisRingArith.psmul`) and
  **multiplication by `z - v`** (`GaloisRingArith.pmulLinear`).
* **Evaluation** (`GaloisRingArith.peval`) by Horner's rule.
* **Lagrange interpolation** (`GaloisRingArith.interp`) at nodes `v₀, …, v_{n-1}`: the sum of
  `y_i (∏_{j ≠ i} (v_i - v_j))⁻¹ ∏_{j ≠ i} (z - v_j)`, with the inverses of
  `GaloisRingArith.inv`. When those inverses are correct, for instance at nodes with unit
  differences in a Galois ring, the result takes the value `y_i` at `v_i`
  (`GaloisRingArith.eval_pval_interp`). The list has exactly one coefficient per node
  (`GaloisRingArith.length_interp`) and the represented polynomial has degree below `n`.

Every operation is polynomial-time, with the precision in unary
(`GaloisRingArith.computableInPolyTime_interp` and the rules before it).

This is the interpolation step of the contraction algorithm of [OpenAI2026ETH]
(Appendix D.4.4, p. 61), which recovers `F (t + α z)` modulo `2 ^ p_t` from its values at
`M (2 L - 1) + 1` binary-coordinate lifts.

## Main definitions

* `Cslib.GaloisRingArith.galoisOps`: the `Cslib.FieldOps` instance for `A_p`.
* `Cslib.GaloisRingArith.pval`: the polynomial of a list of coefficient lists.
* `Cslib.GaloisRingArith.padd`, `Cslib.GaloisRingArith.psmul`, `Cslib.GaloisRingArith.pmulLinear`,
  `Cslib.GaloisRingArith.peval`: polynomial arithmetic.
* `Cslib.GaloisRingArith.interp`: Lagrange interpolation.
* `Cslib.GaloisRingArith.encPoly`, `Cslib.GaloisRingArith.encElems`: the encodings of polynomials
  and of lists of elements of `A_p`, as lists of coefficient lists with entries in binary.

## Main results

* `Cslib.GaloisRingArith.pval_padd`, `Cslib.GaloisRingArith.pval_psmul`,
  `Cslib.GaloisRingArith.pval_pmulLinear`, `Cslib.GaloisRingArith.peval_eq`: correctness.
* `Cslib.GaloisRingArith.eval_pval_interp`: interpolation takes the given values.
* `Cslib.GaloisRingArith.coeff_pval`: read a decoded coefficient from the list.
* `Cslib.GaloisRingArith.isUnit_val_basisDen`: unit differences give unit denominators.
* `Cslib.GaloisRingArith.length_interp` and `Cslib.GaloisRingArith.degree_pval_interp_lt`:
  exact coefficient count and strict degree bound.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Appendix D.4.4 (p. 61).
-/

@[expose] public section

namespace Cslib.GaloisRingArith

open Polynomial Finset

variable {p : ℕ} {fl : List ℕ}

/-- Executable `Cslib.FieldOps (List ℕ)` for `A_p = (ℤ / 2 ^ p)[U] / (f)`. -/
def galoisOps (p : ℕ) (fl : List ℕ) : FieldOps (List ℕ) where
  zero := zero fl
  one := one fl
  norm a := add p fl (zero fl) a
  inv := inv p fl
  add := add p fl
  sub := sub p fl
  mul := mul p fl
  node _ := zero fl

/-- The polynomial `∑ k, P_k z ^ k` over `A_p` of a list of coefficient lists. -/
noncomputable def pval (p : ℕ) (fl : List ℕ) (P : List (List ℕ)) : (Ring p fl)[X] :=
  ofCoeffList (P.map (val p fl))

/-- The empty coefficient list has value zero. -/
@[simp] theorem val_nil : val p fl [] = 0 := by simp [val, modVal]

private theorem val_getD_zero (v : List (List ℕ)) (j : ℕ) :
    val p fl (v.getD j (zero fl)) = val p fl (v.getD j []) := by
  rw [← List.getD_map (f := val p fl), val_zero, ← val_nil, List.getD_map]

private theorem galoisOps_ringLawful (p : ℕ) (fl : List ℕ) :
    (galoisOps p fl).RingLawful (val p fl) where
  toRing_zero := val_zero
  toRing_one := val_one
  toRing_norm a := by simp [galoisOps, val_add]
  toRing_add := val_add
  toRing_sub := val_sub
  toRing_mul := val_mul

/-- The coefficients of a polynomial represented by a list of coefficient lists. -/
theorem coeff_pval (P : List (List ℕ)) (l : ℕ) :
    (pval p fl P).coeff l = val p fl (P.getD l []) := by
  rw [pval, coeff_ofCoeffList, ← val_nil, List.getD_map]

/-- Coefficientwise sum, of length the longer length. -/
def padd (p : ℕ) (fl : List ℕ) (P Q : List (List ℕ)) : List (List ℕ) :=
  (galoisOps p fl).padd P Q

/-- Scaling by an element of `A_p`. -/
def psmul (p : ℕ) (fl c : List ℕ) (P : List (List ℕ)) : List (List ℕ) :=
  (galoisOps p fl).psmul c P

/-- Multiplication by `z - v`. -/
def pmulLinear (p : ℕ) (fl v : List ℕ) (P : List (List ℕ)) : List (List ℕ) :=
  (galoisOps p fl).pmulLinear v P

/-- Evaluation at `z` by Horner's rule. -/
def peval (p : ℕ) (fl : List ℕ) (P : List (List ℕ)) (z : List ℕ) : List ℕ :=
  (galoisOps p fl).peval P z

/-- The numerator `∏_{j < n, j ≠ i} (z - v_j)` of the `i`-th Lagrange basis polynomial. -/
def basisNum (p : ℕ) (fl : List ℕ) (v : List (List ℕ)) (i : ℕ) : List (List ℕ) :=
  (galoisOps p fl).basisNum v i

/-- The denominator `∏_{j < n, j ≠ i} (v_i - v_j)` of the `i`-th Lagrange basis polynomial. -/
def basisDen (p : ℕ) (fl : List ℕ) (v : List (List ℕ)) (i : ℕ) : List ℕ :=
  (galoisOps p fl).basisDen v i

/-- **Lagrange interpolation** of the values `y` at the nodes `v`. -/
def interp (p : ℕ) (fl : List ℕ) (v : List (List ℕ)) (y : List (List ℕ)) : List (List ℕ) :=
  (galoisOps p fl).interp v y

/-- **Addition is correct.** -/
theorem pval_padd (P Q : List (List ℕ)) :
    pval p fl (padd p fl P Q) = pval p fl P + pval p fl Q :=
  (galoisOps_ringLawful p fl).ofCoeffList_padd P Q

/-- **Scaling is correct.** -/
theorem pval_psmul (c : List ℕ) (P : List (List ℕ)) :
    pval p fl (psmul p fl c P) = C (val p fl c) * pval p fl P :=
  (galoisOps_ringLawful p fl).ofCoeffList_psmul c P

/-- **Multiplication by `z - v` is correct.** -/
theorem pval_pmulLinear (v : List ℕ) (P : List (List ℕ)) :
    pval p fl (pmulLinear p fl v P) = (X - C (val p fl v)) * pval p fl P :=
  (galoisOps_ringLawful p fl).ofCoeffList_pmulLinear v P

/-- **Evaluation is correct.** -/
theorem peval_eq (P : List (List ℕ)) (z : List ℕ) :
    val p fl (peval p fl P z) = (pval p fl P).eval (val p fl z) :=
  (galoisOps_ringLawful p fl).toRing_peval P z

theorem pval_basisNum (v : List (List ℕ)) (i : ℕ) :
    pval p fl (basisNum p fl v i) =
      ∏ j ∈ (range v.length).erase i, (X - C (val p fl (v.getD j []))) := by
  simpa only [pval, basisNum, show (galoisOps p fl).zero = zero fl from rfl, val_getD_zero] using
    (galoisOps_ringLawful p fl).ofCoeffList_basisNum v i

/-- Pairwise unit differences of the decoded nodes make each Lagrange denominator a unit. -/
theorem isUnit_val_basisDen {v : List (List ℕ)}
    (hunit : Pairwise fun i j : Fin v.length =>
      IsUnit (val p fl (v.getD i []) - val p fl (v.getD j []))) (i : Fin v.length) :
    IsUnit (val p fl (basisDen p fl v i)) :=
  (galoisOps_ringLawful p fl).isUnit_toRing_basisDen
    (fun _ _ hab => by
      simpa only [show (galoisOps p fl).zero = zero fl from rfl, val_getD_zero] using hunit hab) i

/-- **Interpolation takes the given values** at the nodes, given correct inverses of the
denominators. -/
theorem eval_pval_interp (v y : List (List ℕ))
    (hinv : ∀ i < v.length, val p fl (basisDen p fl v i) *
      val p fl (inv p fl (basisDen p fl v i)) = 1) {k : ℕ} (hk : k < v.length) :
    (pval p fl (interp p fl v y)).eval (val p fl (v.getD k [])) = val p fl (y.getD k []) := by
  simpa only [pval, interp, show (galoisOps p fl).zero = zero fl from rfl, val_getD_zero] using
    (galoisOps_ringLawful p fl).eval_ofCoeffList_interp v y hinv hk

/-! ### Sizes -/

/-- A coefficient list is *small* when it has `e` coordinates below `2 ^ (p + 1)`: reduced
coordinates and the unit both are. -/
def Small (p : ℕ) (fl c : List ℕ) : Prop := c.length = fl.length ∧ ∀ a ∈ c, a < 2 ^ (p + 1)

theorem small_of_lt {c : List ℕ} (hlen : c.length = fl.length) (hlt : ∀ a ∈ c, a < 2 ^ p) :
    Small p fl c :=
  ⟨hlen, fun a ha => (hlt a ha).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))⟩

open Turing.MultiTapeTM in
/-- Polynomials in `z` over `A_p` as lists of coefficients, constant first, each coefficient its
coefficient list with entries in binary: the concatenation of the framed coefficients, each the
concatenation of its framed entries, each encoded by `encNat`. -/
abbrev encPoly : List (List ℕ) ↪ List Bool :=
  encList (encList encNat)

open Turing.MultiTapeTM in
/-- Lists of elements of `A_p`, such as interpolation nodes or values, each element its coefficient
list with entries in binary: the concatenation of the framed elements, each the concatenation of
its framed entries, each encoded by `encNat`. This is the layout of `encPoly`; the name records the
role. -/
abbrev encElems : List (List ℕ) ↪ List Bool :=
  encList (encList encNat)

/-- A list of small coefficient lists of length at most `n` is at most
`n (2 e (2 p + 3) + 1)` long. -/
theorem length_encPoly_le {P : List (List ℕ)} {n : ℕ} (hlen : P.length ≤ n)
    (h : ∀ c ∈ P, Small p fl c) :
    (encPoly P).length ≤ n * (2 * (fl.length * (2 * (p + 1) + 1)) + 1) :=
  (Turing.MultiTapeTM.length_encList_le _ P
    fun c hc => length_encList_le (h c hc).1 (h c hc).2).trans (Nat.mul_le_mul_right _ hlen)

/-- Interpolation returns one coefficient per node, including any trailing zeros. -/
theorem length_interp (v y : List (List ℕ)) : (interp p fl v y).length = v.length :=
  (galoisOps p fl).length_interp v y

/-- Every coefficient returned by interpolation is written at the modulus width. -/
theorem length_of_mem_interp (v y : List (List ℕ)) {c : List ℕ}
    (hc : c ∈ interp p fl v y) : c.length = fl.length :=
  (galoisOps p fl).mem_interp_closed (P := fun w => w.length = fl.length)
    (fun _ _ => length_add p fl _ _) v y hc

/-- The degree of the represented interpolant is strictly below the number of nodes. -/
theorem degree_pval_interp_lt (v y : List (List ℕ)) :
    (pval p fl (interp p fl v y)).degree < v.length :=
  (galoisOps p fl).degree_ofCoeffList_interp_lt (val p fl) v y

/-! ### Polynomial time -/

section PolyTime

open Turing.MultiTapeTM

variable {α : Type} {encIn : α ↪ List Bool}

/-- The bound `n (2 e (2 (p + 1) + 1) + 1)` of `length_encPoly_le`, on the encoding of at most `n`
small coefficient lists, is polynomially bounded when `n` is. -/
theorem polyBounded_polyLength {p : α → ℕ} {fl : α → List ℕ} {n : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hn : PolyBounded (fun x => (encIn x).length) n) :
    PolyBounded (fun x => (encIn x).length)
      (fun x => n x * (2 * ((fl x).length * (2 * (p x + 1) + 1)) + 1)) := by
  growth_poly

private theorem galoisOps_isPolyTime :
    FieldOps.IsPolyTime (fun q : ℕ × List ℕ => galoisOps q.1 q.2)
      (encProd encUnary (encList encNat)) (encList encNat) := by
  have hlen {p : ℕ} {fl c : List ℕ} (h1 : c.length = fl.length) (h2 : ∀ a ∈ c, a < 2 ^ p) :
      (encList encNat c).length ≤ fl.length * (2 * (p + 1) + 1) :=
    length_encList_le h1 (small_of_lt h1 h2).2
  refine
    { zero_pt := computableInPolyTime_zero (by fun_prop)
      one_pt := computableInPolyTime_one (by fun_prop)
      norm_pt := computableInPolyTime_add (by fun_prop) (by fun_prop)
        (computableInPolyTime_zero (by fun_prop)) (by fun_prop)
      inv_pt := computableInPolyTime_inv (by fun_prop) (by fun_prop) (by fun_prop)
      add_pt := computableInPolyTime_add (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      sub_pt := computableInPolyTime_sub (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      mul_pt := computableInPolyTime_mul (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      node_pt := computableInPolyTime_zero (by fun_prop)
      elemBound := ⟨fun q => q.2.length * (2 * (q.1 + 1) + 1), by growth_poly,
        fun q _ => hlen (length_add q.1 q.2 _ _) fun _ => lt_of_mem_add,
        fun q _ _ => hlen (length_add q.1 q.2 _ _) fun _ => lt_of_mem_add,
        fun q _ _ => hlen (length_add q.1 q.2 _ _) fun _ => lt_of_mem_add,
        fun q _ _ => hlen (length_mul q.1 q.2 _ _) fun _ => lt_of_mem_mul⟩ }

/-- **Evaluation is polynomial-time**, with the precision in unary. -/
@[fun_prop]
theorem computableInPolyTime_peval {p : α → ℕ} {fl z : α → List ℕ} {P : α → List (List ℕ)}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hP : ComputableInPolyTime P encIn encPoly)
    (hz : ComputableInPolyTime z encIn (encList encNat)) :
    ComputableInPolyTime (fun x => peval (p x) (fl x) (P x) (z x)) encIn (encList encNat) :=
  galoisOps_isPolyTime.peval (s := fun x => (p x, fl x)) (hp.prod hfl) hP hz

/-- **Lagrange numerators are polynomial-time**, with the precision and the index in unary. -/
@[fun_prop]
theorem computableInPolyTime_basisNum {p : α → ℕ} {fl : α → List ℕ} {v : α → List (List ℕ)}
    {i : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hv : ComputableInPolyTime v encIn encElems)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => basisNum (p x) (fl x) (v x) (i x)) encIn encPoly :=
  galoisOps_isPolyTime.basisNum (s := fun x => (p x, fl x)) (hp.prod hfl) hv hi

/-- **Lagrange interpolation is polynomial-time**, with the precision in unary and the nodes and
values as lists of coefficient lists. -/
@[fun_prop]
theorem computableInPolyTime_interp {p : α → ℕ} {fl : α → List ℕ} {v y : α → List (List ℕ)}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hv : ComputableInPolyTime v encIn encElems) (hy : ComputableInPolyTime y encIn encElems) :
    ComputableInPolyTime (fun x => interp (p x) (fl x) (v x) (y x)) encIn encPoly :=
  galoisOps_isPolyTime.interp (s := fun x => (p x, fl x)) (hp.prod hfl) hv hy

end PolyTime

end Cslib.GaloisRingArith
