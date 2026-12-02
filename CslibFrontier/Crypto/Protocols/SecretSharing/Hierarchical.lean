/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Linear
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-!
# Hierarchical threshold secret sharing via Birkhoff interpolation (Tassa): algebraic core

This module formalizes the algebraic and finite-`PMF` core of Tassa's hierarchical threshold
secret-sharing scheme (TCC 2004; *Journal of Cryptology*, 2007) based on Birkhoff (derivative)
polynomial interpolation over a commutative ring or field `F`, connected directly to the
repository's `Cslib.Circuits.MonotoneSpanProgram` and
`Cslib.Crypto.Protocols.SecretSharing.AccessStructure.Linear` infrastructure.

Each participant `i : Party` holds an evaluation point `pt i : F` and a hierarchy level (derivative
order) `level i : ℕ`. Given a polynomial `f : Polynomial F` of degree less than `k = tailDim + 1`
encoding secret `s = f.eval 0`, party `i`'s share is `(Polynomial.derivative^[level i] f).eval
(pt i)` (`birkhoffShare`). On the monomial basis `1, X, …, X ^ (k - 1)`, this yields the computable
Birkhoff entry `birkhoffEntry (pt i) (level i) j = (j.descFactorial (level i) : F) * pt i ^
(j - level i)` (`birkhoffEntry_eq_eval_iterate_derivative`) and interpolation matrix
`birkhoffMatrix k pt level`.

Bundling each party's single Birkhoff row as `birkhoffMSP tailDim pt level : MonotoneSpanProgram F
Party` directly reuses `linearShare`, `linearReconstruct`, `linearAccessScheme`,
`linearUniformAccessScheme`, `linearView_eq_of_not_accepts`, and (via
`CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Privacy`) zero mutual information
for every unauthorized coalition, without duplicating linear secret-sharing machinery.

## Scope

* **Reconstruction and Shamir specialization:** `birkhoffMatrix_mulVec_coeff` connects matrix
  multiplication to `birkhoffShare`; `inv_mulVec_birkhoffShare_eq_coeff` and
  `inv_mulVec_birkhoffShare_zero` recover all coefficients and `f.eval 0` via `M⁻¹ *ᵥ shares`
  whenever `IsUnit M.det`; `accepts_birkhoffMSP_of_isUnit_det` lifts `IsUnit M.det` to
  `MonotoneSpanProgram.Accepts`. When `level = 0`, `birkhoffMatrix` reduces definitionally to
  `Matrix.vandermonde pt` (`birkhoffMatrix_zero_level`, `isUnit_det_birkhoffMatrix_zero_level`).
* **Pólya condition and information-theoretic privacy:** `PolyaSatisfied k level S` (bundled as the
  monotone `polyaAccessStructure k level`) requires `r + 1 ≤ #{i ∈ S | level i ≤ r}` for every
  `r < k`. Violating the Pólya condition yields a nonzero kernel polynomial of degree `< k`
  (`exists_nonzero_kernel_of_not_polya`) and forces `M.det = 0`
  (`det_birkhoffMatrix_eq_zero_of_not_polya`). Any kernel polynomial `h` with `h.degree < k` and
  `h.eval 0 = 1` certifies `¬ (birkhoffMSP tailDim pt level).Accepts S`
  (`not_accepts_birkhoffMSP_of_kernel_poly`), immediately implying exact `PMF` secret-independence
  via `linearView_eq_of_not_accepts`. In particular, any coalition lacking level-0 participants is
  rejected (`not_accepts_birkhoffMSP_of_no_level_zero`, via `h = C 1`). Note that in general a
  Pólya-violating coalition can still recover `f.eval 0` without recovering all coefficients (for
  instance `pt i = 0` at level `0`, or balanced combinations eliminating higher terms), so
  `Accepts → PolyaSatisfied` is intentionally not claimed.
* **Explicit 2-level determinants and small-characteristic boundary:** Exact formulas are proved
  over every field `F` for `(1, 2)` (`det = 1`, `det_birkhoff2_zero_one`), `(2, 3)`
  (`det = (x₁ - x₀) * (2 * x₂ - (x₀ + x₁))`, including its ordered-field positivity for
  `x₀ < x₁ ≤ x₂` and midpoint singularity `2 * x₂ = x₀ + x₁`), and `(1, 3)`
  (`det = 2 * (x₂ - x₁)`). In positive characteristic `p`, `birkhoffShare_eq_zero_of_charP` shows
  every derivative order `d ≥ p` maps every polynomial identically to `0`.
* **Out of scope:** General arbitrary-`k` Pólya–Schoenberg / Atkinson–Sharma sufficiency theorems
  over `ℝ` or large-characteristic prime fields, conjunctive hierarchical sharing, dynamic/proactive
  resharing, verifiable sharing, and PPT efficiency certificates.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffEntry`: computable monomial entry
  `(j.descFactorial d : F) * x ^ (j - d)`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffShare`: derivative share
  `(Polynomial.derivative^[d] f).eval x`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.polyOfCoeffs`: polynomial `∑ j, C (c j) * X^j`
  formed from a coefficient vector `c : Fin k → F`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffMatrix`: Birkhoff interpolation matrix
  `i, j ↦ birkhoffEntry (pt i) (level i) j`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffMSP`: `MonotoneSpanProgram F Party`
  assigning each party its single Birkhoff row.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.PolyaSatisfied`: the Pólya condition
  `∀ r < k, r + 1 ≤ #{i ∈ S | level i ≤ r}`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.polyaAccessStructure`: monotone
  `AccessStructure Party` defined by `PolyaSatisfied`.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffEntry_eq_eval_iterate_derivative`:
  `birkhoffEntry x d j` equals `(derivative^[d] (X ^ j)).eval x`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffMatrix_mulVec_coeff`: multiplying
  `birkhoffMatrix` by the coefficients of a polynomial `f` of degree `< k` gives its Birkhoff
  shares.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.eval_polyOfCoeffs_zero`:
  `(polyOfCoeffs (Fin.cons secret r)).eval 0 = secret`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.linearShare_birkhoffMSP_eq_birkhoffShare`:
  `linearShare` of `birkhoffMSP` equals `birkhoffShare` of `polyOfCoeffs (Fin.cons secret r)`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.inv_mulVec_birkhoffShare_eq_coeff`:
  invertible `birkhoffMatrix` recovers every coefficient of `f` via `M⁻¹ *ᵥ shares`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.inv_mulVec_birkhoffShare_zero`: invertible
  `birkhoffMatrix` recovers `f.eval 0` at coordinate `0` of `M⁻¹ *ᵥ shares`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.accepts_birkhoffMSP_of_isUnit_det`: any
  `tailDim + 1` parties with invertible Birkhoff matrix are accepted by `birkhoffMSP`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffMatrix_zero_level`: when all levels
  are `0`, `birkhoffMatrix` equals `Matrix.vandermonde`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.isUnit_det_birkhoffMatrix_zero_level`:
  distinct evaluation points at level `0` yield an invertible Birkhoff (Vandermonde) matrix.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.exists_nonzero_kernel_of_not_polya`: violating
  `PolyaSatisfied` yields a nonzero kernel polynomial of degree `< k`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.det_birkhoffMatrix_eq_zero_of_not_polya`:
  violating `PolyaSatisfied` forces the square Birkhoff determinant to be `0`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.not_accepts_birkhoffMSP_of_kernel_poly`: a
  kernel polynomial `h` of degree `< tailDim + 1` with `h.eval 0 = 1` certifies non-acceptance.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.not_accepts_birkhoffMSP_of_no_level_zero`: a
  coalition with no level-0 participants is never accepted by `birkhoffMSP`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.det_birkhoff2_zero_one`: exact determinant `1`
  for `k = 2` with levels `![0, 1]`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.det_birkhoff3_zero_zero_one`: exact
  determinant `(x₁ - x₀) * (2 * x₂ - (x₀ + x₁))` for `k = 3` with levels `![0, 0, 1]`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.isUnit_det_birkhoff3_zero_zero_one_iff`:
  invertibility characterization `x₀ ≠ x₁ ∧ 2 * x₂ ≠ x₀ + x₁` for `k = 3`, levels `![0, 0, 1]`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.isUnit_det_birkhoff3_zero_zero_one_of_lt`:
  strictly ordered `x₀ < x₁ ≤ x₂` over a strictly ordered field makes the `(2, 3)` matrix
  invertible.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.det_birkhoff3_zero_one_one`: exact determinant
  `2 * (x₂ - x₁)` for `k = 3` with levels `![0, 1, 1]`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.isUnit_det_birkhoff3_zero_one_one_iff`:
  invertibility characterization `(2 : F) ≠ 0 ∧ x₁ ≠ x₂` for `k = 3`, levels `![0, 1, 1]`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffShare_eq_zero_of_charP`: in positive
  characteristic `p`, every derivative order `d ≥ p` yields share `0`.

## References

* T. Tassa, *Hierarchical Threshold Secret Sharing*, TCC 2004 and *Journal of Cryptology*, 2007.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Hierarchical

open Cslib.Circuits Polynomial
open scoped Matrix

section Definitions

variable {F ι Party : Type*} [CommSemiring F]

/-- Computable Birkhoff monomial entry: `(j.descFactorial d : F) * x ^ (j - d)`, matching the
`d`-th derivative of `X ^ j` evaluated at `x`. -/
@[expose] def birkhoffEntry (x : F) (d j : ℕ) : F :=
  (Nat.descFactorial j d : F) * x ^ (j - d)

/-- Birkhoff derivative share of polynomial `f` for a party at point `x` and hierarchy level `d`. -/
@[expose] noncomputable def birkhoffShare (f : Polynomial F) (x : F) (d : ℕ) : F :=
  (Polynomial.derivative^[d] f).eval x

/-- Polynomial `∑ j : Fin k, C (c j) * X ^ j.val` built from `c : Fin k → F`. -/
@[expose] noncomputable def polyOfCoeffs {k : ℕ} (c : Fin k → F) : Polynomial F :=
  ∑ j : Fin k, Polynomial.C (c j) * Polynomial.X ^ j.val

/-- The `ι × Fin k` Birkhoff interpolation matrix with entry `(i, j) = birkhoffEntry (pt i)
(level i) j`. -/
@[expose] def birkhoffMatrix (k : ℕ) (pt : ι → F) (level : ι → ℕ) : Matrix ι (Fin k) F :=
  fun i j => birkhoffEntry (pt i) (level i) j.val

/-- Monotone span program realizing Tassa's Birkhoff secret sharing with threshold `tailDim + 1`:
each party `i` holds the single row `j ↦ birkhoffEntry (pt i) (level i) j`. -/
@[expose] def birkhoffMSP (tailDim : ℕ) (pt : Party → F) (level : Party → ℕ) :
    MonotoneSpanProgram F Party where
  tailDim := tailDim
  rowDim _ := 1
  matrix i _ j := birkhoffEntry (pt i) (level i) j.val

/-- The Pólya condition for threshold `k`: for every `r < k`, coalition `S` contains at least
`r + 1` participants of level at most `r`. -/
@[expose] def PolyaSatisfied (k : ℕ) (level : Party → ℕ) (S : Finset Party) : Prop :=
  ∀ r < k, r + 1 ≤ (S.filter fun i => level i ≤ r).card

/-- Decidability of `PolyaSatisfied`. -/
instance instDecidablePolyaSatisfied (k : ℕ) (level : Party → ℕ) (S : Finset Party) :
    Decidable (PolyaSatisfied k level S) :=
  inferInstanceAs (Decidable (∀ r < k, r + 1 ≤ (S.filter fun i => level i ≤ r).card))

/-- The monotone access structure on `Party` defined by the Pólya condition for threshold `k`. -/
@[expose] def polyaAccessStructure (k : ℕ) (level : Party → ℕ) : AccessStructure Party where
  authorized := PolyaSatisfied k level
  mono _ _ hsub hs r hr :=
    (hs r hr).trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub))

end Definitions

section PolynomialIdentities

variable {F ι Party : Type*} [CommSemiring F]

/-- `birkhoffEntry x d j` equals the `d`-th derivative of `X ^ j` evaluated at `x`. -/
theorem birkhoffEntry_eq_eval_iterate_derivative (x : F) (d j : ℕ) :
    birkhoffEntry x d j = birkhoffShare (Polynomial.X ^ j) x d := by
  rw [birkhoffEntry, birkhoffShare, Polynomial.iterate_derivative_X_pow_eq_C_mul,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

private theorem iterate_derivative_add (d : ℕ) (p q : Polynomial F) :
    Polynomial.derivative^[d] (p + q) =
      Polynomial.derivative^[d] p + Polynomial.derivative^[d] q := by
  induction d generalizing p q with
  | zero => rfl
  | succ d ih =>
    simp only [Function.iterate_succ_apply, Polynomial.derivative_add]
    exact ih _ _

private theorem iterate_derivative_sum {κ : Type*} (s : Finset κ) (d : ℕ)
    (g : κ → Polynomial F) :
    Polynomial.derivative^[d] (∑ j ∈ s, g j) = ∑ j ∈ s, Polynomial.derivative^[d] (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Polynomial.iterate_derivative_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, iterate_derivative_add, ih, Finset.sum_insert ha]

private theorem iterate_derivative_C_mul (d : ℕ) (a : F) (p : Polynomial F) :
    Polynomial.derivative^[d] (Polynomial.C a * p) =
      Polynomial.C a * Polynomial.derivative^[d] p := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    simp only [Function.iterate_succ_apply, Polynomial.derivative_C_mul]
    exact ih _

private theorem birkhoffShare_polyOfCoeffs {k : ℕ} (c : Fin k → F) (x : F) (d : ℕ) :
    birkhoffShare (polyOfCoeffs c) x d = ∑ j : Fin k, birkhoffEntry x d j.val * c j := by
  rw [birkhoffShare, polyOfCoeffs, iterate_derivative_sum, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coe_evalRingHom, iterate_derivative_C_mul, Polynomial.eval_mul,
    Polynomial.eval_C, ← birkhoffShare, ← birkhoffEntry_eq_eval_iterate_derivative, mul_comm]

private theorem coeff_polyOfCoeffs_eq {k : ℕ} (c : Fin k → F) (m : ℕ) :
    (polyOfCoeffs c).coeff m = if hm : m < k then c ⟨m, hm⟩ else 0 := by
  rw [polyOfCoeffs, ← Polynomial.lcoeff_apply, map_sum]
  by_cases hm : m < k
  · simp only [hm, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self,
        mul_one]
    · intro j _ hj
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        show m ≠ j.val from fun h => hj (Fin.ext h.symm), ↓reduceIte, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp only [hm, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      show m ≠ j.val from fun h => hm (h ▸ j.isLt), ↓reduceIte, mul_zero]

private theorem polyOfCoeffs_coeff_eq {k : ℕ} {f : Polynomial F} (hf : f.degree < k) :
    polyOfCoeffs (fun j : Fin k => f.coeff j.val) = f := by
  ext m
  rw [coeff_polyOfCoeffs_eq]
  by_cases hm : m < k
  · simp only [hm, ↓reduceDIte]
  · simp only [hm, ↓reduceDIte]
    exact (Polynomial.coeff_eq_zero_of_degree_lt
      (hf.trans_le (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hm)))).symm

/-- Multiplying `birkhoffMatrix k pt level` by the coefficient vector of any polynomial `f` of
degree less than `k` yields the vector of Birkhoff shares `i ↦ birkhoffShare f (pt i) (level i)`. -/
theorem birkhoffMatrix_mulVec_coeff {k : ℕ} (pt : ι → F) (level : ι → ℕ)
    {f : Polynomial F} (hf : f.degree < k) :
    birkhoffMatrix k pt level *ᵥ (fun j : Fin k => f.coeff j.val) =
      fun i => birkhoffShare f (pt i) (level i) := by
  funext i
  conv_rhs => rw [← polyOfCoeffs_coeff_eq hf]
  rw [birkhoffShare_polyOfCoeffs]
  rfl

/-- Evaluating `polyOfCoeffs (Fin.cons secret r)` at `0` recovers `secret`. -/
theorem eval_polyOfCoeffs_zero {tailDim : ℕ} (secret : F) (r : Fin tailDim → F) :
    (polyOfCoeffs (Fin.cons secret r)).eval 0 = secret := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_polyOfCoeffs_eq]
  simp only [Nat.zero_lt_succ, ↓reduceDIte, Fin.mk_zero, Fin.cons_zero]

/-- Small-characteristic collapse: over a commutative semiring of positive characteristic `p`,
every Birkhoff share of derivative order `d ≥ p` is identically `0`. -/
theorem birkhoffShare_eq_zero_of_charP {p : ℕ} [CharP F p] (hp : 0 < p) {d : ℕ} (hpd : p ≤ d)
    (f : Polynomial F) (x : F) :
    birkhoffShare f x d = 0 := by
  rw [birkhoffShare, Polynomial.iterate_derivative_eq_factorial_smul_sum, nsmul_eq_mul,
    Polynomial.eval_mul, Polynomial.eval_natCast,
    (CharP.cast_eq_zero_iff F p d.factorial).mpr (Nat.dvd_factorial hp hpd), zero_mul]

end PolynomialIdentities

section CommRingReconstruction

variable {F : Type*} [CommRing F]

/-- When every party has hierarchy level `0`, `birkhoffMatrix` reduces to `Matrix.vandermonde`. -/
theorem birkhoffMatrix_zero_level {k : ℕ} (pt : Fin k → F) :
    birkhoffMatrix k pt (fun _ => 0) = Matrix.vandermonde pt := by
  ext i j
  simp only [birkhoffMatrix, birkhoffEntry, Nat.descFactorial_zero, Nat.cast_one, one_mul,
    Nat.sub_zero, Matrix.vandermonde_apply]

/-- Deterministic Birkhoff reconstruction of all coefficients over any commutative ring: when
`birkhoffMatrix k pt level` has unit determinant, multiplying its inverse by the share vector of
any degree-`< k` polynomial `f` recovers `j ↦ f.coeff j.val`. -/
theorem inv_mulVec_birkhoffShare_eq_coeff {k : ℕ} {pt : Fin k → F} {level : Fin k → ℕ}
    (hdet : IsUnit (birkhoffMatrix k pt level).det) {f : Polynomial F} (hf : f.degree < k) :
    (birkhoffMatrix k pt level)⁻¹ *ᵥ (fun i => birkhoffShare f (pt i) (level i)) =
      fun j => f.coeff j.val := by
  rw [← birkhoffMatrix_mulVec_coeff pt level hf, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Deterministic secret recovery over any commutative ring: coordinate `0` of `M⁻¹ *ᵥ shares`
recovers `f.eval 0`. -/
theorem inv_mulVec_birkhoffShare_zero {tailDim : ℕ} {pt : Fin (tailDim + 1) → F}
    {level : Fin (tailDim + 1) → ℕ}
    (hdet : IsUnit (birkhoffMatrix (tailDim + 1) pt level).det)
    {f : Polynomial F} (hf : f.degree < (tailDim + 1 : ℕ)) :
    ((birkhoffMatrix (tailDim + 1) pt level)⁻¹ *ᵥ
      fun i => birkhoffShare f (pt i) (level i)) 0 = f.eval 0 := by
  rw [inv_mulVec_birkhoffShare_eq_coeff hdet hf]
  exact Polynomial.coeff_zero_eq_eval_zero f

end CommRingReconstruction

section ReconstructionAndPolya

variable {F Party : Type*} [Field F]

/-- `linearShare` for `birkhoffMSP` agrees identically with `birkhoffShare` of
`polyOfCoeffs (Fin.cons secret r)`. -/
theorem linearShare_birkhoffMSP_eq_birkhoffShare (tailDim : ℕ) (pt : Party → F)
    (level : Party → ℕ) (r : Fin tailDim → F) (secret : F) (i : Party) :
    linearShare (birkhoffMSP tailDim pt level) r secret i ⟨0, Nat.zero_lt_one⟩ =
      birkhoffShare (polyOfCoeffs (Fin.cons secret r)) (pt i) (level i) := by
  rw [birkhoffShare_polyOfCoeffs]
  rfl

/-- Any `tailDim + 1` distinct parties whose Birkhoff matrix is invertible form an accepted
coalition of `birkhoffMSP tailDim pt level` (so `linearReconstruct` recovers the secret). -/
theorem accepts_birkhoffMSP_of_isUnit_det [DecidableEq Party] {tailDim : ℕ}
    {pt : Party → F} {level : Party → ℕ} (idx : Fin (tailDim + 1) ↪ Party)
    (hdet : IsUnit (birkhoffMatrix (tailDim + 1) (pt ∘ idx) (level ∘ idx)).det) :
    (birkhoffMSP tailDim pt level).Accepts (Finset.univ.image idx) := by
  rw [MonotoneSpanProgram.accepts_iff_exists_vecMul]
  obtain ⟨w, hw⟩ : ∃ w : Fin (tailDim + 1) → F, ∀ j : Fin (tailDim + 1),
      (∑ r : Fin (tailDim + 1),
        w r * birkhoffEntry (pt (idx r)) (level (idx r)) j.val) =
      if 0 = j.val then 1 else 0 := by
    refine ⟨(birkhoffMatrix (tailDim + 1) (pt ∘ idx) (level ∘ idx))⁻¹ 0, fun j => ?_⟩
    change ((birkhoffMatrix (tailDim + 1) (pt ∘ idx) (level ∘ idx))⁻¹ *
      birkhoffMatrix (tailDim + 1) (pt ∘ idx) (level ∘ idx)) 0 j = _
    rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_apply]
    simp only [Fin.ext_iff, Fin.val_zero]
  refine ⟨fun p _ => w (Classical.choose (Finset.mem_image.mp p.property)), ?_⟩
  funext j
  rw [Finset.sum_apply]
  have hreidx :
      (∑ x : Finset.univ.image idx,
        (Matrix.vecMul (fun _ : Fin 1 =>
          w (Classical.choose (Finset.mem_image.mp x.property)))
          ((birkhoffMSP tailDim pt level).matrix x.val)) j) =
      ∑ r : Fin (tailDim + 1),
        w r * birkhoffEntry (pt (idx r)) (level (idx r)) j.val := by
    refine Finset.sum_bij (fun x _ => Classical.choose (Finset.mem_image.mp x.property))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ b _ hab
      have ha := (Classical.choose_spec (Finset.mem_image.mp a.property)).right
      have hb := (Classical.choose_spec (Finset.mem_image.mp b.property)).right
      exact Subtype.ext (ha.symm.trans ((congrArg idx hab).trans hb))
    · intro r _
      have hr : idx r ∈ Finset.univ.image idx := Finset.mem_image_of_mem idx (Finset.mem_univ r)
      refine ⟨⟨idx r, hr⟩, Finset.mem_univ _, idx.injective ?_⟩
      exact (Classical.choose_spec (Finset.mem_image.mp hr)).right
    · intro x _
      have hx := (Classical.choose_spec (Finset.mem_image.mp x.property)).right
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_one, birkhoffMSP, hx]
  refine hreidx.trans ?_
  rw [hw ⟨j.val, j.isLt⟩, MonotoneSpanProgram.target, Pi.single_apply]
  simp only [Fin.ext_iff, Fin.val_zero, eq_comm]

/-- Shamir/Vandermonde specialization: when all levels are `0` and the evaluation points are
distinct, the square Birkhoff matrix is invertible. -/
theorem isUnit_det_birkhoffMatrix_zero_level {k : ℕ} {pt : Fin k → F}
    (hinj : Function.Injective pt) :
    IsUnit (birkhoffMatrix k pt (fun _ => 0)).det := by
  rw [birkhoffMatrix_zero_level, Matrix.det_vandermonde, isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  exact sub_ne_zero.mpr fun h => ne_of_lt (Finset.mem_Ioi.mp hj) (hinj h).symm

private theorem degree_polyOfCoeffs_lt {k : ℕ} (c : Fin k → F) :
    (polyOfCoeffs c).degree < k := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_polyOfCoeffs_eq]
  simp only [Nat.not_lt.mpr hm, ↓reduceDIte]

/-- General Pólya necessity: if coalition `S` violates `PolyaSatisfied k level`, then there exists
a nonzero polynomial `h` of degree less than `k` whose Birkhoff share vanishes for every `i ∈ S`. -/
theorem exists_nonzero_kernel_of_not_polya {k : ℕ} {pt : Party → F} {level : Party → ℕ}
    {S : Finset Party} (hnp : ¬ PolyaSatisfied k level S) :
    ∃ h : Polynomial F, h ≠ 0 ∧ h.degree < k ∧
      ∀ i ∈ S, birkhoffShare h (pt i) (level i) = 0 := by
  rw [PolyaSatisfied] at hnp
  push Not at hnp
  obtain ⟨r, hrk, hcard⟩ := hnp
  have hlt :
      Module.finrank F ({i // i ∈ S.filter fun i => level i ≤ r} → F) <
        Module.finrank F (Fin (r + 1) → F) := by
    simpa only [Module.finrank_pi, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, Fintype.card_fin, smul_eq_mul, mul_one] using hcard
  have hker :
      LinearMap.ker (Matrix.mulVecLin (birkhoffMatrix (r + 1)
        (fun p : {i // i ∈ S.filter fun i => level i ≤ r} => pt p.val)
        (fun p => level p.val))) ≠ ⊥ := by
    intro hbot
    have hrk_eq := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin
      (birkhoffMatrix (r + 1)
        (fun p : {i // i ∈ S.filter fun i => level i ≤ r} => pt p.val)
        (fun p => level p.val)))
    have hle := Submodule.finrank_le (LinearMap.range (Matrix.mulVecLin
      (birkhoffMatrix (r + 1)
        (fun p : {i // i ∈ S.filter fun i => level i ≤ r} => pt p.val)
        (fun p => level p.val))))
    rw [hbot, finrank_bot, add_zero] at hrk_eq
    omega
  obtain ⟨c, hcKer, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨polyOfCoeffs c, ?_, (degree_polyOfCoeffs_lt c).trans_le (WithBot.coe_le_coe.mpr hrk),
    ?_⟩
  · intro h0
    apply hc0
    funext j
    have hcj := congrArg (fun p : Polynomial F => p.coeff j.val) h0
    simp only [coeff_polyOfCoeffs_eq, j.isLt, ↓reduceDIte, Polynomial.coeff_zero] at hcj
    exact hcj
  · intro i hiS
    rw [birkhoffShare_polyOfCoeffs]
    by_cases hir : level i ≤ r
    · exact congrFun (LinearMap.mem_ker.mp hcKer) ⟨i, Finset.mem_filter.mpr ⟨hiS, hir⟩⟩
    · refine Finset.sum_eq_zero fun j _ => ?_
      rw [birkhoffEntry, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul,
        zero_mul]

/-- If `k` distinct parties violate `PolyaSatisfied k level`, their square Birkhoff matrix is
singular (`det = 0`). -/
theorem det_birkhoffMatrix_eq_zero_of_not_polya [DecidableEq Party] {k : ℕ}
    {pt : Party → F} {level : Party → ℕ} (idx : Fin k ↪ Party)
    (hnp : ¬ PolyaSatisfied k level (Finset.univ.image idx)) :
    (birkhoffMatrix k (pt ∘ idx) (level ∘ idx)).det = 0 := by
  by_contra hne
  obtain ⟨h, hh0, hhdeg, hzero⟩ := exists_nonzero_kernel_of_not_polya (pt := pt) hnp
  have hvec : (fun j : Fin k => h.coeff j.val) = 0 := by
    rw [← inv_mulVec_birkhoffShare_eq_coeff (isUnit_iff_ne_zero.mpr hne) hhdeg]
    have hsh : (fun r : Fin k => birkhoffShare h (pt (idx r)) (level (idx r))) = 0 :=
      funext fun r => hzero (idx r) (Finset.mem_image_of_mem idx (Finset.mem_univ r))
    rw [show (fun r => birkhoffShare h ((pt ∘ idx) r) ((level ∘ idx) r)) = 0 from hsh,
      Matrix.mulVec_zero]
  apply hh0
  rw [← polyOfCoeffs_coeff_eq hhdeg, hvec, polyOfCoeffs]
  simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero]

/-- Privacy certificate from a kernel polynomial: any polynomial `h` of degree `< tailDim + 1` with
`h.eval 0 = 1` whose Birkhoff shares vanish on `S` certifies `¬ (birkhoffMSP tailDim pt
level).Accepts S` (giving exact `PMF` secret-independence via `linearView_eq_of_not_accepts`). -/
theorem not_accepts_birkhoffMSP_of_kernel_poly {tailDim : ℕ} {pt : Party → F}
    {level : Party → ℕ} {S : Finset Party} {h : Polynomial F}
    (hdeg : h.degree < (tailDim + 1 : ℕ)) (h0 : h.eval 0 = 1)
    (hzero : ∀ i ∈ S, birkhoffShare h (pt i) (level i) = 0) :
    ¬ (birkhoffMSP tailDim pt level).Accepts S := by
  refine MonotoneSpanProgram.not_accepts_of_exists_nullVector _
    (fun j : Fin (tailDim + 1) => h.coeff j.val) ?_ ?_
  · rw [Fin.val_zero, Polynomial.coeff_zero_eq_eval_zero, h0]
  · intro i hiS
    ext _
    have hmul := congrFun (birkhoffMatrix_mulVec_coeff pt level hdeg) i
    exact hmul.trans (hzero i hiS)

/-- Any coalition containing no level-0 participants is unauthorized for `birkhoffMSP` (witnessed by
the constant polynomial `1`), regardless of how many higher-level shares it holds. -/
theorem not_accepts_birkhoffMSP_of_no_level_zero {tailDim : ℕ} {pt : Party → F}
    {level : Party → ℕ} {S : Finset Party} (hpos : ∀ i ∈ S, 1 ≤ level i) :
    ¬ (birkhoffMSP tailDim pt level).Accepts S := by
  refine not_accepts_birkhoffMSP_of_kernel_poly (h := Polynomial.C 1) ?_ Polynomial.eval_one ?_
  · exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (Nat.succ_pos tailDim))
  · intro i hiS
    have h1 : Polynomial.C (1 : F) = Polynomial.X ^ 0 := by rw [pow_zero, map_one]
    rw [h1, ← birkhoffEntry_eq_eval_iterate_derivative, birkhoffEntry,
      Nat.descFactorial_eq_zero_iff_lt.mpr (hpos i hiS), Nat.cast_zero, zero_mul]

end ReconstructionAndPolya

section TwoLevelDeterminants

variable {F : Type*}

/-- For `k = 2` with one level-0 point `x₀` and one level-1 point `x₁`, the Birkhoff determinant is
identically `1` over every commutative ring (even if `x₀ = x₁` or `char F = 2`). -/
theorem det_birkhoff2_zero_one [CommRing F] (x₀ x₁ : F) :
    (birkhoffMatrix 2 ![x₀, x₁] ![0, 1]).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [birkhoffMatrix, birkhoffEntry, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.val_zero, Fin.val_one, Nat.descFactorial_zero, Nat.descFactorial_self,
    Nat.descFactorial_eq_zero_iff_lt.mpr Nat.zero_lt_one, Nat.factorial_one, tsub_zero, tsub_self,
    pow_zero, Nat.cast_zero, Nat.cast_one]
  ring

/-- For `k = 3` with two level-0 points `x₀, x₁` and one level-1 point `x₂`, the Birkhoff
determinant equals `(x₁ - x₀) * (2 * x₂ - (x₀ + x₁))`. -/
theorem det_birkhoff3_zero_zero_one [CommRing F] (x₀ x₁ x₂ : F) :
    (birkhoffMatrix 3 ![x₀, x₁, x₂] ![0, 0, 1]).det = (x₁ - x₀) * (2 * x₂ - (x₀ + x₁)) := by
  rw [Matrix.det_fin_three]
  simp only [birkhoffMatrix, birkhoffEntry, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.val_zero, Fin.val_one,
    Fin.val_two, Nat.descFactorial_zero, Nat.descFactorial_one, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  ring

/-- Invertibility characterization for `k = 3`, levels `![0, 0, 1]`: nonsingular iff `x₀ ≠ x₁` and
`2 * x₂ ≠ x₀ + x₁` (capturing both the midpoint singularity and characteristic `2` collapse). -/
theorem isUnit_det_birkhoff3_zero_zero_one_iff [Field F] (x₀ x₁ x₂ : F) :
    IsUnit (birkhoffMatrix 3 ![x₀, x₁, x₂] ![0, 0, 1]).det ↔ x₀ ≠ x₁ ∧ 2 * x₂ ≠ x₀ + x₁ := by
  rw [det_birkhoff3_zero_zero_one, isUnit_iff_ne_zero, mul_ne_zero_iff, sub_ne_zero, sub_ne_zero,
    ne_comm (a := x₁)]

/-- Over any strictly ordered field, monotone level ordering `x₀ < x₁ ≤ x₂` ensures the `(2, 3)`
Birkhoff matrix is invertible. -/
theorem isUnit_det_birkhoff3_zero_zero_one_of_lt [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {x₀ x₁ x₂ : F} (h01 : x₀ < x₁) (h12 : x₁ ≤ x₂) :
    IsUnit (birkhoffMatrix 3 ![x₀, x₁, x₂] ![0, 0, 1]).det := by
  rw [isUnit_det_birkhoff3_zero_zero_one_iff]
  refine ⟨ne_of_lt h01, ne_of_gt ?_⟩
  rw [two_mul]
  exact add_lt_add_of_lt_of_le (h01.trans_le h12) h12

/-- For `k = 3` with one level-0 point `x₀` and two level-1 points `x₁, x₂`, the Birkhoff
determinant equals `2 * (x₂ - x₁)`. -/
theorem det_birkhoff3_zero_one_one [CommRing F] (x₀ x₁ x₂ : F) :
    (birkhoffMatrix 3 ![x₀, x₁, x₂] ![0, 1, 1]).det = 2 * (x₂ - x₁) := by
  rw [Matrix.det_fin_three]
  simp only [birkhoffMatrix, birkhoffEntry, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.val_zero, Fin.val_one,
    Fin.val_two, Nat.descFactorial_zero, Nat.descFactorial_one, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  ring

/-- Invertibility characterization for `k = 3`, levels `![0, 1, 1]`: nonsingular iff `(2 : F) ≠ 0`
and `x₁ ≠ x₂`. -/
theorem isUnit_det_birkhoff3_zero_one_one_iff [Field F] (x₀ x₁ x₂ : F) :
    IsUnit (birkhoffMatrix 3 ![x₀, x₁, x₂] ![0, 1, 1]).det ↔ (2 : F) ≠ 0 ∧ x₁ ≠ x₂ := by
  rw [det_birkhoff3_zero_one_one, isUnit_iff_ne_zero, mul_ne_zero_iff, sub_ne_zero,
    ne_comm (a := x₂)]

end TwoLevelDeterminants

end Cslib.Crypto.Protocols.SecretSharing.Hierarchical
