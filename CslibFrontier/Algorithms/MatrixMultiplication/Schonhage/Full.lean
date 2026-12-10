/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Finset.Pi
public import Mathlib.LinearAlgebra.Matrix.Notation
import CslibFrontier.Foundations.Algebra.FiniteMagnitude
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Schönhage's tensor alphabets, polynomial identity, full recursion and coordinate transform

Defines the finite left, right, output and term alphabets of Schönhage's 7×7×10 tensor together
with its integer coefficient forms `phi`, `psi` and `chi`, establishes the ten-term polynomial
identity over 24 formal variables, unravels the full tensor recursion into shared leaf encodings
and bilinear expansions, and specifies the iterative flat-array coordinate transform. These are
finite algebraic definitions and identities with no native machine or instruction-cost semantics.

## Main definitions

* `LeftVar`, `RightVar`, `OutVar`, `Term`: the four finite alphabets.
* `phi`, `psi`, `chi`: the left, right and output coefficient forms.
* `Term.Contributes`: occurrence in an output form.
* `TriPoly`, `formL`, `formR`, `formO`, `G`, `E`: polynomial forms, wanted and error polynomials.
* `Full.run`, `Full.result`, `Full.multipliedAt`: full evaluation and leaf operands.
* `encodeLeft`, `encodeRight`, `encodingL`, `encodingR`: shared leaf encodings.
* `bilinearProduct`, `coefficient`, `leaves`: the tensor expansion and contributing leaves.
* `CoordinateTransform.weight`, `CoordinateTransform.value`: flat mixed-radix coordinate transform.

## Main results

* `card_leftVar`, `card_rightVar`, `card_term`: alphabet sizes.
* `Term.contributes_iff`, `chi_eq_ite`: output incidence and its coefficient.
* `identity`: the complete ten-term polynomial identity, including its error.
* `full_spec`: full evaluation returns the bilinear product and uses the stated encodings.
* `tensor_expansion`: expansion into products of the one-level tensor coefficients.
* `abs_phi_le_one`, `abs_psi_le_one`: bounded encoding coefficients.
* `CoordinateTransform.value_step`: the seven-to-ten shared coordinate update.
* `CoordinateTransform.value_final`: agreement with the tensor encoding sum on digit strings.
* `CoordinateTransform.stageSize_le`: every stage has at most `10^L` entries.

## References

Part of [AlmanWilliams2026, Section 2]. Direct mathematical adaptation of
[Anthropic's pinned formal source](https://github.com/anthropics/formal-math/tree/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Sec2).
Source pin: `16a5ce41304fcdaea4e0be7c132e1c361dc26da5`. No machine semantics or running-time
statement is imported.
-/

@[expose] public section

open Finset

namespace Cslib.Algorithms.MatrixMultiplication.Schonhage

/-! ## Tensor alphabets and coefficient forms -/

/-- Left input coordinates: three `x` coordinates and a two-by-two family of `p` coordinates. -/
inductive LeftVar : Type
  | x (i : Fin 3)
  | p (i j : Fin 2)
  deriving DecidableEq, Fintype

/-- Right input coordinates: three `y` coordinates and a two-by-two family of `q` coordinates. -/
inductive RightVar : Type
  | y (j : Fin 3)
  | q (i j : Fin 2)
  deriving DecidableEq, Fintype

/-- Output coordinates comprise a three-by-three outer family and one distinguished inner
coordinate.
-/
inductive OutVar : Type
  | z (i j : Fin 3)
  | z0
  deriving DecidableEq, Fintype

/-- The multiplication labels consist of nine indexed labels `P i j` and the additional label
`P0`.
-/
inductive Term : Type
  | P (i j : Fin 3)
  | P0
  deriving DecidableEq, Fintype

/-- The linear form consisting of the single left variable `x_i`.
-/
def xForm (i : Fin 3) : LeftVar → ℤ := Pi.single (LeftVar.x i) 1
/-- The linear form consisting of the single left variable `p_ij`.
-/
def pForm (i j : Fin 2) : LeftVar → ℤ := Pi.single (LeftVar.p i j) 1
/-- The linear form consisting of the single right variable `y_j`.
-/
def yForm (j : Fin 3) : RightVar → ℤ := Pi.single (RightVar.y j) 1
/-- The linear form consisting of the single right variable `q_ij`.
-/
def qForm (i j : Fin 2) : RightVar → ℤ := Pi.single (RightVar.q i j) 1
/-- The linear form consisting of the single output variable `z_ij`.
-/
def zForm (i j : Fin 3) : OutVar → ℤ := Pi.single (OutVar.z i j) 1
/-- The linear form consisting of the single output variable `z₀`.
-/
def z0Form : OutVar → ℤ := Pi.single OutVar.z0 1

/-- Extend the two-by-two `p` family to three rows by cancelling each column sum; the third column
is zero.
-/
def pHat : Matrix (Fin 3) (Fin 3) (LeftVar → ℤ) :=
  !![pForm 0 0, pForm 0 1, 0;
     pForm 1 0, pForm 1 1, 0;
     -pForm 0 0 - pForm 1 0, -pForm 0 1 - pForm 1 1, 0]

/-- Extend the two-by-two `q` family to three columns by cancelling each row sum; the third row is
zero.
-/
def qHat : Matrix (Fin 3) (Fin 3) (RightVar → ℤ) :=
  !![qForm 0 0, qForm 0 1, -qForm 0 0 - qForm 0 1;
     qForm 1 0, qForm 1 1, -qForm 1 0 - qForm 1 1;
     0, 0, 0]

/-- Left coefficients for each multiplication label. An indexed label adds its `x` coordinate to
the corresponding `pHat` form; `P0` negates the sum of the three `x` coordinates.
-/
def phi : Term → LeftVar → ℤ
  | .P i j => xForm i + pHat i j
  | .P0 => -(xForm 0 + xForm 1 + xForm 2)

/-- Right coefficients for each multiplication label. Indexed labels use `y` plus `qHat`, whereas
`P0` uses the sum of the three `y` coordinates.
-/
def psi : Term → RightVar → ℤ
  | .P i j => yForm j + qHat i j
  | .P0 => yForm 0 + yForm 1 + yForm 2

/-- Output coefficients: each indexed label occurs in its own outer coordinate and in `z0`; `P0`
occurs only in `z0`.
-/
def chi : Term → OutVar → ℤ
  | .P i j => zForm i j + z0Form
  | .P0 => z0Form

/-- Select the distinguished output coordinate, excluding the indexed outer coordinates. -/
def OutVar.IsInner : OutVar → Prop
  | .z _ _ => False
  | .z0 => True

instance OutVar.instDecidablePredIsInner : DecidablePred OutVar.IsInner
  | .z _ _ => isFalse fun h => h
  | .z0 => isTrue trivial

/-- A label is relevant to an output coordinate when its output coefficient is nonzero. -/
def Term.Contributes (lam : Term) (z : OutVar) : Prop := chi lam z ≠ 0

instance Term.instDecidableContributes (lam : Term) (z : OutVar) : Decidable (lam.Contributes z) :=
  inferInstanceAs (Decidable (chi lam z ≠ 0))

/-- Choose the indexed label for an outer coordinate and `P0` for the inner coordinate. Applying
this choice coordinatewise defines a private leaf.
-/
def OutVar.privateTerm : OutVar → Term
  | .z i j => .P i j
  | .z0 => .P0

/-- A length-`L` tuple of left coordinates, indexed from zero. -/
abbrev LeftStr (L : ℕ) : Type := Fin L → LeftVar
/-- A length-`L` tuple with entries in `RightVar`. -/
abbrev RightStr (L : ℕ) : Type := Fin L → RightVar
/-- A length-`L` tuple with entries in `OutVar`. -/
abbrev OutStr (L : ℕ) : Type := Fin L → OutVar
/-- The sequence of multiplication labels identifying a depth-`k` recursion vertex. -/
abbrev Vertex (k : ℕ) : Type := Fin k → Term
/-- A terminal vertex, whose label sequence has the full recursion depth. -/
abbrev Leaf (L : ℕ) : Type := Vertex L

/-! ### The alphabets -/

/-- The left variables, listed: `x i` is `.inl i`, and `p i j` is `.inr (i, j)`.
-/
def LeftVar.equiv : LeftVar ≃ Fin 3 ⊕ Fin 2 × Fin 2 where
  toFun
    | .x i => .inl i
    | .p i j => .inr (i, j)
  invFun
    | .inl i => .x i
    | .inr (i, j) => .p i j
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with _ | ⟨_, _⟩ <;> rfl

/-- The right variables, listed: `y j` is `.inl j`, and `q i j` is `.inr (i, j)`.
-/
def RightVar.equiv : RightVar ≃ Fin 3 ⊕ Fin 2 × Fin 2 where
  toFun
    | .y j => .inl j
    | .q i j => .inr (i, j)
  invFun
    | .inl j => .y j
    | .inr (i, j) => .q i j
  left_inv t := by cases t <;> rfl
  right_inv t := by rcases t with _ | ⟨_, _⟩ <;> rfl

/-- The terms, listed: `P i j` is `some (i, j)`, and `P0` is `none`.
-/
def Term.equiv : Term ≃ Option (Fin 3 × Fin 3) where
  toFun
    | .P i j => some (i, j)
    | .P0 => none
  invFun
    | some (i, j) => .P i j
    | none => .P0
  left_inv t := by cases t <;> rfl
  right_inv t := by rcases t with _ | ⟨_, _⟩ <;> rfl

/-- The left alphabet has cardinality seven. -/
theorem card_leftVar : Fintype.card LeftVar = 7 := by
  simp [Fintype.card_congr LeftVar.equiv]

/-- The right alphabet has cardinality seven. -/
theorem card_rightVar : Fintype.card RightVar = 7 := by
  simp [Fintype.card_congr RightVar.equiv]

/-- There are ten multiplication labels. -/
theorem card_term : Fintype.card Term = 10 := by
  simp [Fintype.card_congr Term.equiv]

/-! ### Which terms contribute to which output variables -/

/-- The inner coordinate receives a contribution from every multiplication label. -/
@[simp]
theorem Term.contributes_z0 (lam : Term) : lam.Contributes .z0 := by
  cases lam <;> simp [Term.Contributes, chi, zForm, z0Form]

/-- For an outer coordinate, relevance determines both indices of the multiplication label. -/
@[simp]
theorem Term.contributes_z_iff (lam : Term) (i j : Fin 3) :
    lam.Contributes (.z i j) ↔ lam = .P i j := by
  cases lam <;> simp [Term.Contributes, chi, zForm, z0Form, Pi.single_apply, eq_comm]

/-- Relevance has two possibilities: the output is inner, or the label is the private label
selected by that output.
-/
theorem Term.contributes_iff (lam : Term) (z : OutVar) :
    lam.Contributes z ↔ z.IsInner ∨ lam = z.privateTerm := by
  decide +revert

/-- Separate decoding into its two cases: an outer output selects one summand; the inner output
sums the whole label family.
-/
theorem Term.sum_contributes {A : Type*} [AddCommMonoid A] (c : Term → A) (z : OutVar) :
    ∑ lam : Term with lam.Contributes z, c lam
      = match z with
        | .z i j => c (.P i j)
        | .z0 => ∑ lam, c lam := by
  cases z with
  | z i j => simp [filter_eq']
  | z0 => simp

/-- Each output coefficient is the zero-or-one indicator of `Term.Contributes`. -/
theorem chi_eq_ite (lam : Term) (z : OutVar) :
    chi lam z = if lam.Contributes z then 1 else 0 := by
  decide +revert

/-! ## Ten-term polynomial identity -/

/-- All 24 variables of the identity: the left, the right and the output variables.
-/
abbrev Var : Type := LeftVar ⊕ RightVar ⊕ OutVar

/-- The polynomials in which Schönhage's identity is an identity.
-/
abbrev TriPoly : Type := MvPolynomial Var ℤ

/-- A left variable, as a polynomial.
-/
noncomputable def polyL (s : LeftVar) : TriPoly := MvPolynomial.X (Sum.inl s)
/-- A right variable, as a polynomial.
-/
noncomputable def polyR (t : RightVar) : TriPoly := MvPolynomial.X (Sum.inr (Sum.inl t))
/-- An output variable, as a polynomial.
-/
noncomputable def polyO (z : OutVar) : TriPoly := MvPolynomial.X (Sum.inr (Sum.inr z))

/-- A linear form in the left variables, as a polynomial.
-/
noncomputable def formL (f : LeftVar → ℤ) : TriPoly := ∑ s, MvPolynomial.C (f s) * polyL s
/-- A linear form in the right variables, as a polynomial.
-/
noncomputable def formR (f : RightVar → ℤ) : TriPoly := ∑ t, MvPolynomial.C (f t) * polyR t
/-- A linear form in the output variables, as a polynomial.
-/
noncomputable def formO (f : OutVar → ℤ) : TriPoly := ∑ z, MvPolynomial.C (f z) * polyO z

/-- The target polynomial combines the nine outer `x`-`y` products with the four `p`-`q` products
attached to the inner coordinate.
-/
noncomputable def G : TriPoly :=
  (∑ i : Fin 3, ∑ j : Fin 3, polyL (.x i) * polyR (.y j) * polyO (.z i j))
    + (∑ i : Fin 2, ∑ j : Fin 2, polyL (.p i j) * polyR (.q i j)) * polyO .z0

/-- The error polynomial collects the additional outer-coordinate terms involving `pHat` or
`qHat`. It has no inner-coordinate summand.
-/
noncomputable def E : TriPoly :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (polyL (.x i) * formR (qHat i j) + formL (pHat i j) * polyR (.y j)
      + formL (pHat i j) * formR (qHat i j)) * polyO (.z i j)

/-- A sum over the ten terms, split into the `P_ij` and `P₀`.
-/
private theorem sum_term {A : Type*} [AddCommMonoid A] (f : Term → A) :
    ∑ lam, f lam = ∑ i, ∑ j, f (.P i j) + f .P0 := by
  rw [← Term.equiv.symm.sum_comp f, Fintype.sum_option, Fintype.sum_prod_type, add_comm]
  rfl

/-! ### Linear forms as polynomials -/

/-- `formL` is the linear map that sends the form consisting of the single variable `s` to the
polynomial `s`.
-/
theorem formL_eq_linearCombination (f : LeftVar → ℤ) :
    formL f = Fintype.linearCombination ℤ polyL f := by
  simp only [formL, Fintype.linearCombination_apply, MvPolynomial.smul_eq_C_mul]

/-- `formR` is the linear map that sends the form consisting of the single variable `t` to the
polynomial `t`.
-/
theorem formR_eq_linearCombination (f : RightVar → ℤ) :
    formR f = Fintype.linearCombination ℤ polyR f := by
  simp only [formR, Fintype.linearCombination_apply, MvPolynomial.smul_eq_C_mul]

/-- `formO` is the linear map that sends the form consisting of the single variable `z` to the
polynomial `z`.
-/
theorem formO_eq_linearCombination (f : OutVar → ℤ) :
    formO f = Fintype.linearCombination ℤ polyO f := by
  simp only [formO, Fintype.linearCombination_apply, MvPolynomial.smul_eq_C_mul]

/-- The form consisting of a single left variable is that variable.
-/
theorem formL_single (s : LeftVar) : formL (Pi.single s 1) = polyL s := by
  simp [formL_eq_linearCombination]

/-- The form consisting of a single right variable is that variable.
-/
theorem formR_single (t : RightVar) : formR (Pi.single t 1) = polyR t := by
  simp [formR_eq_linearCombination]

/-- The form consisting of a single output variable is that variable.
-/
theorem formO_single (z : OutVar) : formO (Pi.single z 1) = polyO z := by
  simp [formO_eq_linearCombination]

/-- Interpret an indexed left coefficient form as the sum of its `x` variable and its extended `p`
form.
-/
theorem formL_phi_P (i j : Fin 3) : formL (phi (.P i j)) = polyL (.x i) + formL (pHat i j) := by
  simp [phi, xForm, formL_eq_linearCombination]

/-- Interpret an indexed right coefficient form as the sum of its `y` variable and its extended
`q` form.
-/
theorem formR_psi_P (i j : Fin 3) : formR (psi (.P i j)) = polyR (.y j) + formR (qHat i j) := by
  simp [psi, yForm, formR_eq_linearCombination]

/-- Interpret an indexed output form as the sum of the corresponding outer variable and the inner
variable.
-/
theorem formO_chi_P (i j : Fin 3) : formO (chi (.P i j)) = polyO (.z i j) + polyO .z0 := by
  simp [chi, zForm, z0Form, formO_eq_linearCombination]

/-- The distinguished left form is the negative sum of the three `x` polynomials. -/
theorem formL_phi_P0 : formL (phi .P0) = -(polyL (.x 0) + polyL (.x 1) + polyL (.x 2)) := by
  simp [phi, xForm, formL_eq_linearCombination]

/-- The distinguished right form is the sum of the three `y` polynomials. -/
theorem formR_psi_P0 : formR (psi .P0) = polyR (.y 0) + polyR (.y 1) + polyR (.y 2) := by
  simp [psi, yForm, formR_eq_linearCombination]

/-- The distinguished output form denotes the inner polynomial variable alone. -/
theorem formO_chi_P0 : formO (chi .P0) = polyO .z0 :=
  formO_single .z0

/-! ### Lemma 6 -/

/-- Summing `pHat` over the row index gives the zero coefficient function. -/
theorem pHat_column_sum (j : Fin 3) : ∑ i, pHat i j = 0 := by
  fin_cases j <;> simp [Fin.sum_univ_three, pHat]

/-- Summing `qHat` over the column index gives the zero coefficient function. -/
theorem qHat_row_sum (i : Fin 3) : ∑ j, qHat i j = 0 := by
  fin_cases i <;> simp [Fin.sum_univ_three, qHat]

/-- The product sum for the extended arrays reduces to the four products from their original
two-by-two arrays.
-/
theorem sum_pHat_mul_qHat :
    ∑ i : Fin 3, ∑ j : Fin 3, formL (pHat i j) * formR (qHat i j)
      = ∑ i : Fin 2, ∑ j : Fin 2, polyL (.p i j) * polyR (.q i j) := by
  simp [Fin.sum_univ_three, Fin.sum_univ_two, pHat, qHat, pForm, qForm,
    formL_eq_linearCombination, formR_eq_linearCombination]

/-- The ten products of the coefficient forms equal the wanted polynomial `G` plus the explicit
error polynomial `E`.
-/
theorem identity : ∑ lam, formL (phi lam) * formR (psi lam) * formO (chi lam) = G + E := by
  -- The column sums of p̂ and the row sums of q̂, as identities of polynomials.
  have hcol : ∀ j, ∑ i, formL (pHat i j) = 0 := fun j => by
    simp only [formL_eq_linearCombination, ← map_sum, pHat_column_sum, map_zero]
  have hrow : ∀ i, ∑ j, formR (qHat i j) = 0 := fun i => by
    simp only [formR_eq_linearCombination, ← map_sum, qHat_row_sum, map_zero]
  simp only [Fin.sum_univ_three] at hcol hrow
  -- Write out the ten terms, and write the inner product in G as ∑ p̂_ij q̂_ij.
  simp only [sum_term, formL_phi_P, formR_psi_P, formO_chi_P, formL_phi_P0, formR_psi_P0,
    formO_chi_P0, G, E, ← sum_pHat_mul_qHat, Fin.sum_univ_three]
  -- The coefficients of the z_ij agree term by term.  In the coefficient of z₀ the products x_i y_j
  -- cancel, and the cross terms are ∑_i x_i ∑_j q̂_ij + ∑_j y_j ∑_i p̂_ij = 0.
  linear_combination polyO .z0 * (polyL (.x 0) * hrow 0 + polyL (.x 1) * hrow 1
    + polyL (.x 2) * hrow 2 + polyR (.y 0) * hcol 0 + polyR (.y 1) * hcol 1 + polyR (.y 2) * hcol 2)

/-! ## Full tensor recursion and shared encodings -/

/-- Fix the first coordinate of a tuple-indexed array and retain the shorter tuple as its
argument. The construction works for any coordinate alphabet and value type.
-/
def sliceAt {α β : Type} {L : ℕ} (a : (Fin (L + 1) → α) → β) (s : α) : (Fin L → α) → β :=
  fun u' => a (Fin.cons s u')

/-- Apply the left coefficient form for `lam` to all first-coordinate slices of the input array. -/
def encodeStepL {L : ℕ} (lam : Term) (a : LeftStr (L + 1) → ℤ) : LeftStr L → ℤ :=
  fun u' => ∑ s, phi lam s * sliceAt a s u'

/-- Apply the right coefficient form for `lam` to all first-coordinate slices of the input array. -/
def encodeStepR {L : ℕ} (lam : Term) (b : RightStr (L + 1) → ℤ) : RightStr L → ℤ :=
  fun v' => ∑ t, psi lam t * sliceAt b t v'

/-- Evaluate the two arrays and retain the operands used at each leaf. At depth zero, multiply
their unique entries. At positive depth, apply each term’s left and right coefficient forms,
recurse, and decode the child results into an output array. The second component maps each term
string to its pair of encoded input values. This is a finite integer recursion, with no
instruction counter.
-/
def Full.run : (L : ℕ) → (LeftStr L → ℤ) → (RightStr L → ℤ) → (OutStr L → ℤ) × (Leaf L → ℤ × ℤ)
  | 0, a, b => (fun _ => a Fin.elim0 * b Fin.elim0, fun _ => (a Fin.elim0, b Fin.elim0))
  | L + 1, a, b =>
    let R : Term → (OutStr L → ℤ) × (Leaf L → ℤ × ℤ) := fun lam =>
      Full.run L (encodeStepL lam a) (encodeStepR lam b)
    (fun w =>
        match w 0 with
        | .z i j => (R (.P i j)).1 (Fin.tail w)
        | .z0 => ∑ lam, (R lam).1 (Fin.tail w),
      fun τ => (R (τ 0)).2 (Fin.tail τ))

/-- Project the output array from full evaluation, discarding its record of leaf operands. -/
def Full.result (L : ℕ) (a : LeftStr L → ℤ) (b : RightStr L → ℤ) : OutStr L → ℤ :=
  (Full.run L a b).1

/-- Read the ordered pair of leaf operands recorded by `Full.run`. -/
def Full.multipliedAt (L : ℕ) (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (τ : Leaf L) : ℤ × ℤ :=
  (Full.run L a b).2 τ

/-! ### 2.3.2 Unraveling the recursion computation -/

/-- Evaluate the left encoding at one leaf by weighting each input entry with the product of its
coordinate coefficients.
-/
def encodeLeft {L : ℕ} (τ : Leaf L) (a : LeftStr L → ℤ) : ℤ := ∑ u, a u * ∏ ℓ, phi (τ ℓ) (u ℓ)

/-- Evaluate the right encoding at one leaf using the corresponding products of right
coefficients.
-/
def encodeRight {L : ℕ} (τ : Leaf L) (b : RightStr L → ℤ) : ℤ := ∑ v, b v * ∏ ℓ, psi (τ ℓ) (v ℓ)

/-- A leaf is relevant to an output tuple when its labels are relevant at every coordinate. -/
def Leaf.Contributes {L : ℕ} (τ : Leaf L) (w : OutStr L) : Prop :=
  ∀ ℓ, (τ ℓ).Contributes (w ℓ)

instance Leaf.instDecidableContributes {L : ℕ} (τ : Leaf L) (w : OutStr L) :
    Decidable (Leaf.Contributes τ w) :=
  inferInstanceAs (Decidable (∀ ℓ, (τ ℓ).Contributes (w ℓ)))

/-- For each output tuple, sum the products of left and right encodings over its relevant leaves. -/
def bilinearProduct {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) : OutStr L → ℤ :=
  fun w => ∑ τ : Leaf L with Leaf.Contributes τ w, encodeLeft τ a * encodeRight τ b

/-- The coefficient linking one left, right and output coordinate, obtained by summing products of
the relevant label coefficients.
-/
def coefficient (s : LeftVar) (t : RightVar) (z : OutVar) : ℤ :=
  ∑ lam : Term with lam.Contributes z, phi lam s * psi lam t

/-- Package all left-encoding values into an array indexed by leaves. -/
def encodingL {L : ℕ} (a : LeftStr L → ℤ) : Leaf L → ℤ := fun τ => encodeLeft τ a

/-- Package all right-encoding values into an array indexed by leaves. -/
def encodingR {L : ℕ} (b : RightStr L → ℤ) : Leaf L → ℤ := fun τ => encodeRight τ b

/-- Take the union of the relevant-leaf sets of all requested output tuples. -/
def leaves {L : ℕ} (U : Finset (OutStr L)) : Finset (Leaf L) :=
  univ.filter fun τ => ∃ w ∈ U, Leaf.Contributes τ w

/-- Counting length-`L` left tuples gives `7^L`. -/
theorem card_leftStr (L : ℕ) : Fintype.card (LeftStr L) = 7 ^ L := by
  rw [Fintype.card_fun, card_leftVar, Fintype.card_fin]

/-- Counting length-`L` right tuples gives `7^L`. -/
theorem card_rightStr (L : ℕ) : Fintype.card (RightStr L) = 7 ^ L := by
  rw [Fintype.card_fun, card_rightVar, Fintype.card_fin]

/-- A depth-`k` label sequence has ten independent choices at each position. -/
theorem card_vertex (k : ℕ) : Fintype.card (Vertex k) = 10 ^ k := by
  rw [Fintype.card_fun, card_term, Fintype.card_fin]

/-- Every left coefficient has absolute value at most one. -/
theorem abs_phi_le_one (lam : Term) (s : LeftVar) : |phi lam s| ≤ 1 := by
  decide +revert

/-- Every right coefficient has absolute value at most one. -/
theorem abs_psi_le_one (lam : Term) (t : RightVar) : |psi lam t| ≤ 1 := by
  decide +revert

/-- The support of any left coefficient form has cardinality at most three. -/
theorem card_support_phi_le (lam : Term) : (univ.filter fun s => phi lam s ≠ 0).card ≤ 3 := by
  decide +revert

/-- The support of any right coefficient form has cardinality at most three. -/
theorem card_support_psi_le (lam : Term) : (univ.filter fun t => psi lam t ≠ 0).card ≤ 3 := by
  decide +revert

/-! ### Which leaves contribute to an output string -/

/-- Split coordinatewise leaf relevance into the first label and the remaining label tuple. -/
theorem Leaf.contributes_succ {L : ℕ} {τ : Leaf (L + 1)} {w : OutStr (L + 1)} :
    Leaf.Contributes τ w
      ↔ (τ 0).Contributes (w 0) ∧ Leaf.Contributes (Fin.tail τ) (Fin.tail w) := by
  simp only [Leaf.Contributes, Fin.forall_fin_succ, Fin.tail]

/-- A sum over the strings of length `L + 1` is a sum over the first variable `s` and the rest
`u'` of the string `s u'`.
-/
private theorem sum_strings_succ {α : Type*} [Fintype α] {L : ℕ} (f : (Fin (L + 1) → α) → ℤ) :
    ∑ u, f u = ∑ s, ∑ u', f (Fin.cons s u') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => α) _ _ fun _ => rfl).symm

/-- A sum over the leaves contributing to `w`, split by the first term of the leaf.
-/
theorem Leaf.sum_contributes_succ {L : ℕ} (w : OutStr (L + 1)) (f : Leaf (L + 1) → ℤ) :
    ∑ τ : Leaf (L + 1) with Leaf.Contributes τ w, f τ
      = ∑ lam : Term with lam.Contributes (w 0),
          ∑ τ' : Leaf L with Leaf.Contributes τ' (Fin.tail w), f (Fin.cons lam τ') := by
  simp only [sum_filter, sum_strings_succ, Leaf.contributes_succ, Fin.cons_zero,
    Fin.tail_cons]
  refine sum_congr rfl fun lam _ => ?_
  by_cases h : lam.Contributes (w 0) <;> simp [h]

/-- The relevant-leaf filter is a product of the allowed label sets at individual coordinates. -/
theorem Leaf.filter_contributes_eq_piFinset {L : ℕ} (w : OutStr L) :
    (univ.filter fun τ : Leaf L => Leaf.Contributes τ w)
      = Fintype.piFinset fun ℓ => univ.filter fun lam : Term => lam.Contributes (w ℓ) := by
  ext τ
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  rfl

/-- Membership in `leaves(U)`.
-/
@[simp]
theorem mem_leaves {L : ℕ} {U : Finset (OutStr L)} {τ : Leaf L} :
    τ ∈ leaves U ↔ ∃ w ∈ U, Leaf.Contributes τ w := by
  simp [leaves]

/-! ### The two encodings at once -/

section encodeWith

variable {α : Type} [Fintype α] (c : Term → α → ℤ) {L : ℕ}

/-- Encoding for an arbitrary coefficient family: weight each array entry by the product of
coefficients selected by the leaf. This specializes to both input encodings.
-/
def encodeWith (τ : Leaf L) (a : (Fin L → α) → ℤ) : ℤ := ∑ u, a u * ∏ ℓ, c (τ ℓ) (u ℓ)

/-- With no coordinates, the encoding evaluates the array at its unique empty argument. -/
theorem encodeWith_zero (τ : Leaf 0) (a : (Fin 0 → α) → ℤ) : encodeWith c τ a = a Fin.elim0 := by
  simp [encodeWith, Subsingleton.elim (default : Fin 0 → α) Fin.elim0]

/-- Process the first label of an encoding by combining the first-coordinate slices, then encode
the resulting shorter array.
-/
theorem encodeWith_cons (lam : Term) (τ' : Leaf L) (a : (Fin (L + 1) → α) → ℤ) :
    encodeWith c (Fin.cons lam τ' : Leaf (L + 1)) a
      = encodeWith c τ' fun u' => ∑ s, c lam s * sliceAt a s u' := by
  sum_ring [encodeWith, sum_strings_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    sliceAt]

end encodeWith

/-! ### Lemma 7 -/

/-- The left encoding at a cons leaf is the tail encoding of the array produced by `encodeStepL`. -/
theorem encodeLeft_cons {L : ℕ} (lam : Term) (τ' : Leaf L) (a : LeftStr (L + 1) → ℤ) :
    encodeLeft (Fin.cons lam τ' : Leaf (L + 1)) a = encodeLeft τ' (encodeStepL lam a) :=
  encodeWith_cons phi lam τ' a

/-- The right encoding at a cons leaf is the tail encoding of the array produced by
`encodeStepR`.
-/
theorem encodeRight_cons {L : ℕ} (lam : Term) (τ' : Leaf L) (b : RightStr (L + 1) → ℤ) :
    encodeRight (Fin.cons lam τ' : Leaf (L + 1)) b = encodeRight τ' (encodeStepR lam b) :=
  encodeWith_cons psi lam τ' b

/-- The zero-depth left encoding reads the array at the empty tuple. -/
private theorem encodeLeft_zero (τ : Leaf 0) (a : LeftStr 0 → ℤ) : encodeLeft τ a = a Fin.elim0 :=
  encodeWith_zero phi τ a

/-- At depth zero, the right encoding equals the input entry at the unique empty string.
-/
private theorem encodeRight_zero (τ : Leaf 0) (b : RightStr 0 → ℤ) :
    encodeRight τ b = b Fin.elim0 :=
  encodeWith_zero psi τ b

/-- The operand record of full evaluation agrees with `encodeLeft` and `encodeRight` at every
leaf.
-/
theorem Full.multipliedAt_eq_encoding {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ)
    (τ : Leaf L) :
    Full.multipliedAt L a b τ = (encodeLeft τ a, encodeRight τ b) := by
  induction L with
  | zero =>
    rw [encodeLeft_zero, encodeRight_zero]
    rfl
  | succ L ih =>
    -- The leaf `τ` is `λ τ'` with `λ = τ 0` and `τ' = Fin.tail τ`. By steps (2) and (3) it is the
    -- leaf `τ'` of `Full.result(A_λ, B_λ)`.
    have hstep : Full.multipliedAt (L + 1) a b τ
        = Full.multipliedAt L (encodeStepL (τ 0) a) (encodeStepR (τ 0) b) (Fin.tail τ) := rfl
    rw [hstep, ih, ← encodeLeft_cons, ← encodeRight_cons, Fin.cons_self_tail]

/-- Unfold full evaluation once and express decoding as a sum over labels relevant to the leading
output coordinate.
-/
theorem Full.result_succ {L : ℕ} (a : LeftStr (L + 1) → ℤ) (b : RightStr (L + 1) → ℤ)
    (w : OutStr (L + 1)) :
    Full.result (L + 1) a b w = ∑ lam : Term with lam.Contributes (w 0),
      Full.result L (encodeStepL lam a) (encodeStepR lam b) (Fin.tail w) := by
  rw [Term.sum_contributes]
  rfl

/-- The bilinear product obeys the same first-coordinate decoding recurrence as full evaluation. -/
theorem bilinearProduct_succ {L : ℕ} (a : LeftStr (L + 1) → ℤ) (b : RightStr (L + 1) → ℤ)
    (w : OutStr (L + 1)) :
    bilinearProduct a b w = ∑ lam : Term with lam.Contributes (w 0),
      bilinearProduct (encodeStepL lam a) (encodeStepR lam b) (Fin.tail w) := by
  simp only [bilinearProduct, Leaf.sum_contributes_succ, encodeLeft_cons, encodeRight_cons]

/-- Full evaluation computes the bilinear tensor expansion `bilinearProduct`.
-/
theorem Full.result_eq_bilinearProduct {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) :
    Full.result L a b = bilinearProduct a b := by
  induction L with
  | zero =>
    funext w
    simp [Full.result, Full.run, bilinearProduct, Leaf.Contributes, encodeLeft_zero,
      encodeRight_zero]
  | succ L ih =>
    funext w
    simp only [Full.result_succ, bilinearProduct_succ, ih]

/-- The complete value specification of full evaluation: its result is `bilinearProduct`, and each
leaf’s operands are the corresponding left and right encodings.
-/
theorem full_spec {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) :
    (∀ τ : Leaf L, Full.multipliedAt L a b τ = (encodeLeft τ a, encodeRight τ b)) ∧
      Full.result L a b = bilinearProduct a b :=
  ⟨Full.multipliedAt_eq_encoding a b, Full.result_eq_bilinearProduct a b⟩

/-! ### Lemma 8 -/

/-- Expand the product of one-coordinate coefficients as a sum of coefficient products indexed by
relevant leaves.
-/
theorem prod_gamma_eq_sum_contributes {L : ℕ} (u : LeftStr L) (v : RightStr L) (w : OutStr L) :
    ∏ ℓ, coefficient (u ℓ) (v ℓ) (w ℓ)
      = ∑ τ : Leaf L with Leaf.Contributes τ w, (∏ ℓ, phi (τ ℓ) (u ℓ)) * ∏ ℓ, psi (τ ℓ) (v ℓ) := by
  simp only [coefficient]
  rw [prod_univ_sum, Leaf.filter_contributes_eq_piFinset]
  exact sum_congr rfl fun τ _ => prod_mul_distrib

/-- Expand `bilinearProduct` as a double sum of input-entry products. The coefficient of each pair
is the product, over string positions, of the one-level coefficients.
-/
theorem tensor_expansion {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (w : OutStr L) :
    bilinearProduct a b w = ∑ u, ∑ v, (∏ ℓ, coefficient (u ℓ) (v ℓ) (w ℓ)) * a u * b v := by
  -- Expand the encoded factors and reorder the finite sums. The coefficient of each input
  -- product is the product of its one-level coefficients.
  sum_ring [bilinearProduct, encodeLeft, encodeRight, prod_gamma_eq_sum_contributes]

end Cslib.Algorithms.MatrixMultiplication.Schonhage

namespace Cslib.Algorithms.MatrixMultiplication.Schonhage.CoordinateTransform

/-! ## Shared coordinate transforms in flat arrays -/

/-- Product of `j` coefficients, reading prefix digits from least significant to most
significant. Values at noncanonical indices are harmless; clients use indices below the powers. -/
def weight (c : ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 1
  | j + 1, p, v => weight c j (p / 10) (v / 7) * c (p % 10) (v % 7)

/-- Value at transformed prefix `p` and original suffix `r`. The remaining suffix has `k`
base-seven digits; the original input index is `v * 7^k + r`. -/
def value (c : ℕ → ℕ → ℤ) (j k : ℕ) (a : ℕ → ℤ) (p r : ℕ) : ℤ :=
  ∑ v ∈ range (7 ^ j), weight c j p v * a (v * 7 ^ k + r)

private theorem sum_blocks (m n : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ range (m * n), f i = ∑ q ∈ range m, ∑ s ∈ range n, f (q * n + s) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- At the initial stage no coordinate is transformed, so the entry is the input itself. -/
theorem value_zero (c : ℕ → ℕ → ℤ) (k : ℕ) (a : ℕ → ℤ) (p r : ℕ) :
    value c 0 k a p r = a r := by
  simp [value, weight]

/-- The next array entry uses seven already shared values. This is the exact algebraic
invariant of the mixed-radix native loop. -/
theorem value_step (c : ℕ → ℕ → ℤ) (j k : ℕ) (a : ℕ → ℤ) (p r : ℕ)
    {t : ℕ} (ht : t < 10) :
    value c (j + 1) k a (p * 10 + t) r =
      ∑ s ∈ range 7, c t s * value c j (k + 1) a p (s * 7 ^ k + r) := by
  simp only [value, pow_succ, sum_blocks]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  have hs7 := mem_range.mp hs
  simp only [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [weight, show (p * 10 + t) / 10 = p by omega, show (q * 7 + s) / 7 = q by omega,
    Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hs7, zero_add]
  rw [show (q * 7 + s) * 7 ^ k + r = q * (7 ^ k * 7) + (s * 7 ^ k + r) by ring]; ring

/-- Each prefix product has absolute value at most one. -/
theorem abs_weight_le {c : ℕ → ℕ → ℤ} (hc : ∀ t < 10, ∀ s < 7, |c t s| ≤ 1)
    (j p v : ℕ) : |weight c j p v| ≤ 1 := by
  induction j generalizing p v with
  | zero => simp [weight]
  | succ j ih =>
    rw [weight, abs_mul]
    exact (mul_le_mul (ih _ _) (hc _ (Nat.mod_lt _ (by decide)) _
      (Nat.mod_lt _ (by decide))) (abs_nonneg _) (by decide : (0 : ℤ) ≤ 1)).trans
        (by norm_num)

/-- Intermediate transformed values are bounded from the original input values. -/
theorem abs_value_le {c : ℕ → ℕ → ℤ} (hc : ∀ t < 10, ∀ s < 7, |c t s| ≤ 1)
    (j k p r : ℕ) {a : ℕ → ℤ} {A : ℤ}
    (ha : ∀ v < 7 ^ j, |a (v * 7 ^ k + r)| ≤ A) :
    |value c j k a p r| ≤ (7 ^ j : ℕ) * A := by
  exact (abs_sum_mul_le (range (7 ^ j)) (fun v _ => abs_weight_le hc j p v)
    (fun v hv => ha v (mem_range.mp hv))).trans_eq (by simp)

/-- Input bounds suffice for every shared intermediate value, including all depths and all
prefixes. Only the original input segment is used in this estimate. -/
theorem abs_value_le_of_input {c : ℕ → ℕ → ℤ}
    (hc : ∀ t < 10, ∀ s < 7, |c t s| ≤ 1) {L j k : ℕ} (hjk : j + k = L)
    (p r : ℕ) (hr : r < 7 ^ k) {a : ℕ → ℤ} {A : ℤ}
    (ha : ∀ i < 7 ^ L, |a i| ≤ A) : |value c j k a p r| ≤ (7 ^ j : ℕ) * A := by
  refine abs_value_le hc j k p r fun v hv => ha _ ?_
  have hprod := Nat.mul_le_mul_right (7 ^ k) (Nat.succ_le_of_lt hv)
  rw [← hjk, pow_add]; nlinarith only [hprod, hr]

private theorem index_cons {b L : ℕ} (s : Fin b) (u : Fin L → Fin b) :
    (finFunctionFinEquiv (Fin.cons s u) : ℕ) = s.val + b * (finFunctionFinEquiv u : ℕ) := by
  sum_ring [finFunctionFinEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, pow_zero, Fin.val_succ, pow_succ]

/-- Digitwise coefficients as a total flat table. Only the first ten rows and seven columns
are read by the transform. -/
def table (c : Fin 10 → Fin 7 → ℤ) (t s : ℕ) : ℤ :=
  c ⟨t % 10, Nat.mod_lt _ (by decide)⟩ ⟨s % 7, Nat.mod_lt _ (by decide)⟩

/-- Flat prefix weights are exactly the product of the original coordinate coefficients.
`finFunctionFinEquiv` supplies the existing Mathlib digit numbering, least significant first. -/
theorem weight_index (c : Fin 10 → Fin 7 → ℤ) {L : ℕ}
    (τ : Fin L → Fin 10) (u : Fin L → Fin 7) :
    weight (table c) L (finFunctionFinEquiv τ) (finFunctionFinEquiv u) =
      ∏ i, c (τ i) (u i) := by
  induction L with
  | zero => simp [weight]
  | succ L ih =>
    rw [← Fin.cons_self_tail τ, ← Fin.cons_self_tail u, index_cons, index_cons, weight]
    set a := (finFunctionFinEquiv (Fin.tail τ) : ℕ)
    set b := (finFunctionFinEquiv (Fin.tail u) : ℕ)
    rw [show ((τ 0).val + 10 * a) / 10 = a by omega, show ((u 0).val + 7 * b) / 7 = b by omega,
      show ((τ 0).val + 10 * a) % 10 = (τ 0).val by omega,
      show ((u 0).val + 7 * b) % 7 = (u 0).val by omega, ih, Fin.prod_univ_succ]
    simp only [table, Nat.mod_eq_of_lt (τ 0).isLt, Nat.mod_eq_of_lt (u 0).isLt,
      Fin.cons_zero, Fin.cons_succ]
    exact mul_comm _ _

/-- At the final stage the flat transform is the tensor encoding sum on digit strings.
The input array is supplied explicitly by its values at Mathlib's numbered string positions. -/
theorem value_final (c : Fin 10 → Fin 7 → ℤ) (L : ℕ)
    (a : (Fin L → Fin 7) → ℤ) (arr : ℕ → ℤ)
    (harr : ∀ u, arr (finFunctionFinEquiv u) = a u) (τ : Fin L → Fin 10) :
    value (table c) L 0 arr (finFunctionFinEquiv τ) 0 =
      ∑ u, a u * ∏ i, c (τ i) (u i) := by
  simp only [value, pow_zero, mul_one, add_zero]
  rw [← Fin.sum_univ_eq_sum_range]
  rw [← (finFunctionFinEquiv (m := 7) (n := L)).sum_comp]
  apply sum_congr rfl
  intro u _
  rw [weight_index, harr, mul_comm]

/-- The mixed-radix stage fits into a buffer of `10^(j+k)` entries. -/
theorem stageSize_le (j k : ℕ) : 10 ^ j * 7 ^ k ≤ 10 ^ (j + k) := by
  rw [pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 7 ≤ 10) k)

/-- Even charging every one of the `L` stages at the maximum array size gives only
`L * 10^L` cells. This is a combinatorial bound; native loop and arithmetic costs are separate. -/
theorem total_stageSize_le (L : ℕ) :
    ∑ j ∈ range L, 10 ^ (j + 1) * 7 ^ (L - (j + 1)) ≤ L * 10 ^ L := by
  calc
    _ ≤ ∑ _j ∈ range L, 10 ^ L := sum_le_sum fun j hj => by
      simpa only [Nat.add_sub_of_le (mem_range.mp hj)] using stageSize_le (j + 1) (L - (j + 1))
    _ = _ := by simp

end Cslib.Algorithms.MatrixMultiplication.Schonhage.CoordinateTransform
