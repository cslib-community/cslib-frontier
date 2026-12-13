/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import CslibFrontier.Foundations.Analysis.Lattice.Minimum

/-!
# Bounded distance decoding, closest vector, and discrete Gaussian sampling interfaces

This module defines encoding-free lattice problem predicates in the same single-lattice style as
`CslibFrontier/Crypto/Computational/Lattice/ShortestVector.lean` and
`CslibFrontier/Crypto/Computational/Lattice/GIVP.lean`, together with irrational-free structured
multi-tape Turing machine input encodings (`enc_structure`) for `BDD`, `GapSVP`, and `DGS` using
exact rational squared radii (`distSq`, `widthSq : ℚ`).

## Predicates

For a `ℤ`-submodule `L` of a real normed space `E`:

* `Cslib.Crypto.CVP.IsSolution`: closest vector problem (`CVP`) solutions, `x ∈ L` minimizing
  `‖t - x‖` over `L` (general background: [MicciancioGoldwasser2002], [Peikert2016]).
* `Cslib.Crypto.BDD.IsValidInstance`, `Cslib.Crypto.BDD.IsSolution`: bounded distance decoding
  (`BDD_d`) promise instances (`∃ x ∈ L, ‖t - x‖ ≤ d`) and solutions (`x ∈ L ∧ ‖t - x‖ ≤ d`)
  (general background: [Peikert2016], [Regev2009]).
* `Cslib.Crypto.DGS.IsValidParam`: discrete Gaussian sampling (`DGS_φ`) parameter validity
  (`0 < r ∧ φ L ≤ r`) (general background: [Regev2009]).

## Encoded inputs

To support strict probabilistic polynomial-time (`IsPPTOn`) reductions without irrational inputs,
the input records carry a unary security parameter `secParam`, a row-major integer basis matrix
`basisB : Cslib.LinearAlgebra.IntTable`, and exact rational squared parameters:

* `Cslib.Crypto.BDDInput`, `Cslib.Crypto.BDDInput.enc`: `(secParam, basisB, target, distSq)`.
* `Cslib.Crypto.GapSVPInput`, `Cslib.Crypto.GapSVPInput.enc`: `(secParam, basisB, distSq)`.
* `Cslib.Crypto.DGSInput`, `Cslib.Crypto.DGSInput.enc`: `(secParam, basisB, widthSq)`.

`BDDInput` and `GapSVPInput` are consumed directly by
`CslibFrontier/Crypto/Computational/Lattice/GapSVPFromBDD.lean`; `DGS.IsValidParam` and
`DGSInput` provide the shared discrete-Gaussian sampling interface for Regev's worst-case to
average-case LWE reduction (`#1213`).

## Main definitions

* `Cslib.Crypto.CVP.IsSolution`: solutions of exact `CVP`.
* `Cslib.Crypto.BDD.IsValidInstance`, `Cslib.Crypto.BDD.IsSolution`: valid instances and solutions
  of `BDD`.
* `Cslib.Crypto.DGS.IsValidParam`: valid width parameters for `DGS_φ`.
* `Cslib.Crypto.BDDInput`, `Cslib.Crypto.BDDInput.enc`: structured input and encoding for `BDD`.
* `Cslib.Crypto.GapSVPInput`, `Cslib.Crypto.GapSVPInput.enc`: structured input and encoding for
  `GapSVP`.
* `Cslib.Crypto.DGSInput`, `Cslib.Crypto.DGSInput.enc`: structured input and encoding for `DGS`.

## Main results

* `Cslib.Crypto.BDD.unique_of_lt_half_minimum`: below half the first minimum (`2 * d < λ₁(L)`),
  any two `BDD` solutions for `(L, d, t)` coincide.
* `Cslib.Crypto.BDD.IsSolution.cvp_of_lt_half_minimum`: below half the first minimum
  (`2 * d < λ₁(L)`), every `BDD` solution is an exact `CVP` solution.

## References

Cited as general background for the lattice problem interfaces (exact section, page, and
definition locators were not locally inspected against the primary PDFs):

* [D. Micciancio and S. Goldwasser, *Complexity of Lattice Problems: A Cryptographic
  Perspective*][MicciancioGoldwasser2002]
* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009]
* [C. Peikert, *A Decade of Lattice Cryptography*][Peikert2016]
-/

public section

namespace Cslib.Crypto

open Cslib.LinearAlgebra Turing.MultiTapeTM ZLattice

section Predicates

variable {E : Type*} [NormedAddCommGroup E]

/-- `x` solves the closest vector problem (`CVP`) on `(L, t)`: `x ∈ L` and `x` minimizes
`‖t - y‖` over all `y ∈ L`. -/
structure CVP.IsSolution (L : Submodule ℤ E) (t x : E) : Prop where
  /-- The solution is a vector of `L`. -/
  mem : x ∈ L
  /-- No lattice vector is strictly closer to `t` than `x`. -/
  dist_le : ∀ y ∈ L, ‖t - x‖ ≤ ‖t - y‖

/-- `(L, d, t)` is a valid bounded distance decoding (`BDD`) instance: some lattice vector lies
within distance `d` of the target `t`. -/
@[expose] def BDD.IsValidInstance (L : Submodule ℤ E) (d : ℝ) (t : E) : Prop :=
  ∃ x ∈ L, ‖t - x‖ ≤ d

/-- `x` solves bounded distance decoding (`BDD`) on `(L, d, t)`: `x ∈ L` and `‖t - x‖ ≤ d`. -/
structure BDD.IsSolution (L : Submodule ℤ E) (d : ℝ) (t x : E) : Prop where
  /-- The solution is a vector of `L`. -/
  mem : x ∈ L
  /-- The solution lies within distance `d` of `t`. -/
  dist_le : ‖t - x‖ ≤ d

/-- Below half the first minimum (`2 * d < λ₁(L)`), any two `BDD` solutions for `(L, d, t)` are
equal. Holds in any real normed group without requiring discreteness or properness: if `x ≠ y`,
then `λ₁(L) ≤ ‖x - y‖ ≤ ‖t - x‖ + ‖t - y‖ ≤ 2 * d`. -/
theorem BDD.unique_of_lt_half_minimum {L : Submodule ℤ E} {d : ℝ} {t x y : E}
    (hd : 2 * d < minimum L) (hx : BDD.IsSolution L d t x) (hy : BDD.IsSolution L d t y) :
    x = y := by
  by_contra hxy
  have hmin : minimum L ≤ ‖x - y‖ := minimum_le_norm_sub hx.mem hy.mem hxy
  have htri : ‖x - y‖ ≤ ‖t - y‖ + ‖t - x‖ := by
    have heq : x - y = (t - y) - (t - x) := by abel
    rw [heq]
    exact norm_sub_le (t - y) (t - x)
  linarith [hx.dist_le, hy.dist_le]

/-- Below half the first minimum (`2 * d < λ₁(L)`), every `BDD` solution is an exact `CVP`
solution. -/
theorem BDD.IsSolution.cvp_of_lt_half_minimum {L : Submodule ℤ E} {d : ℝ} {t x : E}
    (hd : 2 * d < minimum L) (hx : BDD.IsSolution L d t x) : CVP.IsSolution L t x := by
  refine ⟨hx.mem, fun y hy => ?_⟩
  by_cases hxy : x = y
  · rw [hxy]
  · have hmin : minimum L ≤ ‖x - y‖ := minimum_le_norm_sub hx.mem hy hxy
    have htri : ‖x - y‖ ≤ ‖t - y‖ + ‖t - x‖ := by
      have heq : x - y = (t - y) - (t - x) := by abel
      rw [heq]
      exact norm_sub_le (t - y) (t - x)
    linarith [hx.dist_le]

/-- Validity of a width parameter `r` for discrete Gaussian sampling `DGS_φ` on `L`: `r` is
strictly positive and satisfies the lower bound `φ(L) ≤ r` (general background: [Regev2009];
exact section and page locators were not locally inspected). -/
structure DGS.IsValidParam (φ : Submodule ℤ E → ℝ) (L : Submodule ℤ E) (r : ℝ) : Prop where
  /-- The Gaussian width parameter is strictly positive. -/
  pos : 0 < r
  /-- The Gaussian width parameter meets the lattice-dependent threshold `φ(L)`. -/
  param_le : φ L ≤ r

end Predicates

section EncodedInputs

/-- Irrational-free structured input for bounded distance decoding (`BDD`): unary security
parameter, row-major integer basis matrix (`IntTable`), rational target vector, and exact rational
squared distance bound `distSq`. -/
structure BDDInput where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Row-major integer basis matrix whose columns generate the lattice `L(B)`. -/
  basisB : IntTable
  /-- Rational target vector `t ∈ ℚ^n`. -/
  target : List ℚ
  /-- Exact rational squared distance bound `d²`. -/
  distSq : ℚ
  deriving DecidableEq, Repr

namespace BDDInput

/-- Length-framed `enc_structure` bit-string layout for `BDDInput`: encodes the tuple
`(secParam, basisB, target, distSq)` using `encUnary`, `IntTable.enc`, `encList encRat`, and
`encRat` in order. -/
enc_structure enc : BDDInput where
  secParam : encUnary,
  basisB : IntTable.enc,
  target : (encList encRat),
  distSq : encRat

end BDDInput

/-- Irrational-free structured input for the gap shortest vector problem (`GapSVP`): unary security
parameter, row-major integer basis matrix (`IntTable`), and exact rational squared threshold
`distSq`. -/
structure GapSVPInput where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Row-major integer basis matrix whose columns generate the lattice `L(B)`. -/
  basisB : IntTable
  /-- Exact rational squared threshold `d²`. -/
  distSq : ℚ
  deriving DecidableEq, Repr

namespace GapSVPInput

/-- Length-framed `enc_structure` bit-string layout for `GapSVPInput`: encodes the tuple
`(secParam, basisB, distSq)` using `encUnary`, `IntTable.enc`, and `encRat` in order. -/
enc_structure enc : GapSVPInput where
  secParam : encUnary,
  basisB : IntTable.enc,
  distSq : encRat

end GapSVPInput

/-- Irrational-free structured input for discrete Gaussian sampling (`DGS`): unary security
parameter, row-major integer basis matrix (`IntTable`), and exact rational squared Gaussian width
`widthSq`. -/
structure DGSInput where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Row-major integer basis matrix whose columns generate the lattice `L(B)`. -/
  basisB : IntTable
  /-- Exact rational squared Gaussian width `r²`. -/
  widthSq : ℚ
  deriving DecidableEq, Repr

namespace DGSInput

/-- Length-framed `enc_structure` bit-string layout for `DGSInput`: encodes the tuple
`(secParam, basisB, widthSq)` using `encUnary`, `IntTable.enc`, and `encRat` in order. -/
enc_structure enc : DGSInput where
  secParam : encUnary,
  basisB : IntTable.enc,
  widthSq : encRat

end DGSInput

end EncodedInputs

/-! ### Checked boundary and non-vacuity examples -/

section Examples

private lemma mem_span_one_iff (x : ℝ) :
    x ∈ Submodule.span ℤ ({(1 : ℝ)} : Set ℝ) ↔ ∃ k : ℤ, (k : ℝ) = x := by
  rw [Submodule.mem_span_singleton]
  exact exists_congr fun k => by simp

private lemma minimum_span_one :
    minimum (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) = 1 := by
  set Z := Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)
  have h1 : (1 : ℝ) ∈ Z := Submodule.subset_span rfl
  have hZ : Z ≠ ⊥ := (Submodule.ne_bot_iff Z).mpr ⟨1, h1, one_ne_zero⟩
  refine le_antisymm ?_ ((le_minimum_iff hZ).mpr fun v hv hv0 => ?_)
  · simpa only [norm_one] using minimum_le_norm h1 one_ne_zero
  · obtain ⟨k, rfl⟩ := (mem_span_one_iff v).mp hv
    have hk : k ≠ 0 := by
      intro h0
      exact hv0 (by simp [h0])
    rw [Real.norm_eq_abs]
    exact_mod_cast Int.one_le_abs hk

private example : BDD.IsValidInstance (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) (1 / 3) (1 / 4) :=
  ⟨0, Submodule.zero_mem _, by norm_num⟩

private example :
    ¬ BDD.IsValidInstance (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) (1 / 3) (1 / 2) := by
  rintro ⟨x, hx, hdist⟩
  obtain ⟨k, rfl⟩ := (mem_span_one_iff x).mp hx
  rw [Real.norm_eq_abs, abs_le] at hdist
  have h1 : (k : ℝ) < 1 := by linarith
  have h2 : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1 : k < 1 := by exact_mod_cast h1
  have hk0 : 0 < k := by exact_mod_cast h2
  omega

private example : BDD.IsSolution (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) (1 / 3) (1 / 4) 0 :=
  ⟨Submodule.zero_mem _, by norm_num⟩

private example : ¬ BDD.IsSolution (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) (1 / 3) (1 / 4) 1 := by
  intro h
  have hd := h.dist_le
  norm_num at hd

private example : CVP.IsSolution (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) (1 / 4) 0 := by
  have hx : BDD.IsSolution (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) (1 / 3) (1 / 4) 0 :=
    ⟨Submodule.zero_mem _, by norm_num⟩
  have hmin : 2 * (1 / 3 : ℝ) < minimum (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) := by
    rw [minimum_span_one]
    norm_num
  exact hx.cvp_of_lt_half_minimum hmin

private example : ¬ CVP.IsSolution (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) (1 / 4) 1 := by
  intro h
  have hd := h.dist_le 0 (Submodule.zero_mem _)
  norm_num at hd

private example :
    BDD.IsSolution (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) (1 / 2) (1 / 2) 0 ∧
    BDD.IsSolution (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) (1 / 2) (1 / 2) 1 ∧
    (0 : ℝ) ≠ 1 :=
  ⟨⟨Submodule.zero_mem _, by norm_num⟩, ⟨Submodule.subset_span rfl, by norm_num⟩, zero_ne_one⟩

private example :
    ∀ x y, BDD.IsSolution (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) (1 / 3) (1 / 4) x →
      BDD.IsSolution (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) (1 / 3) (1 / 4) y → x = y := by
  have hmin : 2 * (1 / 3 : ℝ) < minimum (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) := by
    rw [minimum_span_one]
    norm_num
  exact fun _ _ hx hy => BDD.unique_of_lt_half_minimum hmin hx hy

private example : DGS.IsValidParam (fun _ : Submodule ℤ ℝ => (2 : ℝ)) ⊥ 3 :=
  ⟨by norm_num, by norm_num⟩

private example : ¬ DGS.IsValidParam (fun _ : Submodule ℤ ℝ => (2 : ℝ)) ⊥ 1 := by
  intro h
  linarith [h.param_le]

private example : ¬ DGS.IsValidParam (fun _ : Submodule ℤ ℝ => (0 : ℝ)) ⊥ 0 := by
  intro h
  linarith [h.pos]

private example (inp : BDDInput) :
    BDDInput.enc inp = BDDInput.encFields (inp.secParam, inp.basisB, inp.target, inp.distSq) :=
  BDDInput.enc_apply inp

private example (inp : GapSVPInput) :
    GapSVPInput.enc inp = GapSVPInput.encFields (inp.secParam, inp.basisB, inp.distSq) :=
  GapSVPInput.enc_apply inp

private example (inp : DGSInput) :
    DGSInput.enc inp = DGSInput.encFields (inp.secParam, inp.basisB, inp.widthSq) :=
  DGSInput.enc_apply inp

private example :
    BDDInput.enc ⟨1, ⟨1, 1, [[1]]⟩, [1 / 2], 1 / 4⟩ ≠
      BDDInput.enc ⟨1, ⟨1, 1, [[1]]⟩, [1 / 2], 1 / 9⟩ := by
  intro h
  have heq := BDDInput.enc.injective h
  have hq : (1 / 4 : ℚ) = 1 / 9 := congrArg BDDInput.distSq heq
  norm_num at hq

private example :
    GapSVPInput.enc ⟨1, ⟨1, 1, [[1]]⟩, 1⟩ ≠ GapSVPInput.enc ⟨2, ⟨1, 1, [[1]]⟩, 1⟩ := by
  intro h
  have heq := GapSVPInput.enc.injective h
  have hs : (1 : ℕ) = 2 := congrArg GapSVPInput.secParam heq
  omega

private example :
    DGSInput.enc ⟨1, ⟨1, 1, [[1]]⟩, 4⟩ ≠ DGSInput.enc ⟨1, ⟨1, 1, [[1]]⟩, 9⟩ := by
  intro h
  have heq := DGSInput.enc.injective h
  have hw : (4 : ℚ) = 9 := congrArg DGSInput.widthSq heq
  norm_num at hw

end Examples

end Cslib.Crypto
