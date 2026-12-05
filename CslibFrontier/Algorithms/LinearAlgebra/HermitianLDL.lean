/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.GaussianRational
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order

/-!
# Positive semidefiniteness of Hermitian matrices over `ℚ(i)`, with witnesses

An exact check of `H ⪰ 0` for a Hermitian matrix `H` with Gaussian-rational entries (`ℚ(i)`,
Mathlib's `QuadraticAlgebra ℚ (-1) 0`), read in `ℂ` through `Cslib.LinearAlgebra.toComplex`, and
the facts that turn `c 1 - Sᴴ S ⪰ 0` and `Sᴴ S - c 1 ⪰ 0` into norm bounds on `S`.

## Norm bounds over `ℂ`

`c 1 - Sᴴ S ⪰ 0` iff `‖S v‖² ≤ c ‖v‖²` for every `v`, and `Sᴴ S - c 1 ⪰ 0` iff
`c ‖v‖² ≤ ‖S v‖²` (`Cslib.LinearAlgebra.posSemidef_smul_one_sub_iff`,
`Cslib.LinearAlgebra.posSemidef_sub_smul_one_iff`); for `c = 1` the first is `‖S v‖ ≤ ‖v‖`
(`Cslib.LinearAlgebra.posSemidef_one_sub_iff`).

## The check

`Cslib.LinearAlgebra.hermVerdict H` runs symmetric elimination without pivoting in the kernel
(`Cslib.LinearAlgebra.ldlSteps`), giving a unit lower triangular matrix `L` and real pivots `d`.
The verdict is

* `pass` when `H = L * diagonal d * Lᴴ` holds exactly and every `d i ≥ 0`; then the image of `H`
  in `ℂ` is positive semidefinite (`Cslib.LinearAlgebra.posSemidef_of_hermVerdict_eq_pass`). Any
  `L` would do for this direction, so the elimination itself is not trusted.
* `fail v` when some pivot `d j` is negative and the vector `v` solving `Lᴴ v = e_j` has
  `Re (vᴴ H v) < 0`, checked exactly; then the image of `H` is not positive semidefinite
  (`Cslib.LinearAlgebra.hermWitnessCheck_of_hermVerdict_eq_fail`,
  `Cslib.LinearAlgebra.re_lt_zero_of_hermWitnessCheck`).
* `undecided` otherwise.

Elimination without pivoting settles every positive definite `H`. A zero pivot is skipped (its
multipliers are set to `0`); this is exact when the column below it is zero too. A zero pivot
above a nonzero column makes the factorization check fail, and the numbers computed after it are
no longer the pivots of Schur complements of `H`, so a negative one need not give a witness. So
the verdict is `fail` when the first negative pivot comes before any such zero pivot, and it can
be `undecided` otherwise; a caller can then supply a vector to
`Cslib.LinearAlgebra.hermWitnessCheck`. Soundness does not depend on this, since every verdict
is checked.

For `2 × 2` matrices the pivots are `H₁₁` and `det H / H₁₁`, so the check agrees with the
criterion "nonnegative diagonal and determinant" whenever `H₁₁ ≠ 0`.

## Main definitions

* `Cslib.LinearAlgebra.ldlSteps`, `Cslib.LinearAlgebra.PointVerdict`,
  `Cslib.LinearAlgebra.hermVerdict`, `Cslib.LinearAlgebra.hermWitnessCheck`.

## Main results

* `Cslib.LinearAlgebra.posSemidef_smul_one_sub_iff`,
  `Cslib.LinearAlgebra.posSemidef_sub_smul_one_iff`, `Cslib.LinearAlgebra.posSemidef_one_sub_iff`.
* `Cslib.LinearAlgebra.posSemidef_of_hermVerdict_eq_pass`,
  `Cslib.LinearAlgebra.hermWitnessCheck_of_hermVerdict_eq_fail`,
  `Cslib.LinearAlgebra.re_lt_zero_of_hermWitnessCheck`.
-/

@[expose] public section

open Matrix Complex
open scoped ComplexOrder

namespace Cslib.LinearAlgebra

/-! ### Norm bounds over `ℂ` -/

section Complex

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- `vᴴ v = ‖v‖²`. -/
private theorem star_dotProduct_self (v : n → ℂ) :
    star v ⬝ᵥ v = ((‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.conj_mul']

/-- The quadratic form of `c 1 - Sᴴ S` is `c ‖v‖² - ‖S v‖²`. -/
theorem star_dotProduct_smul_one_sub_mulVec (c : ℝ) (S : Matrix n n ℂ) (v : n → ℂ) :
    star v ⬝ᵥ (((c : ℂ) • 1 - Sᴴ * S) *ᵥ v) =
      ((c * ‖WithLp.toLp 2 v‖ ^ 2 - ‖WithLp.toLp 2 (S *ᵥ v)‖ ^ 2 : ℝ) : ℂ) := by
  rw [sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_mulVec, ← star_mulVec, star_dotProduct_self, star_dotProduct_self]
  push_cast
  simp [smul_eq_mul]

private theorem isHermitian_smul_one_sub (c : ℝ) (S : Matrix n n ℂ) :
    ((c : ℂ) • 1 - Sᴴ * S).IsHermitian := by
  simp [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul]

/-- **Gain at most `√c`.** `c 1 - Sᴴ S ⪰ 0` iff `‖S v‖² ≤ c ‖v‖²` for every vector `v`. -/
theorem posSemidef_smul_one_sub_iff (c : ℝ) (S : Matrix n n ℂ) :
    ((c : ℂ) • 1 - Sᴴ * S).PosSemidef ↔
      ∀ v : n → ℂ, ‖WithLp.toLp 2 (S *ᵥ v)‖ ^ 2 ≤ c * ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [posSemidef_iff_dotProduct_mulVec]
  simp only [isHermitian_smul_one_sub, true_and, star_dotProduct_smul_one_sub_mulVec,
    Complex.zero_le_real, sub_nonneg]

/-- **Gain at least `√c`.** `Sᴴ S - c 1 ⪰ 0` iff `c ‖v‖² ≤ ‖S v‖²` for every vector `v`. -/
theorem posSemidef_sub_smul_one_iff (c : ℝ) (S : Matrix n n ℂ) :
    (Sᴴ * S - (c : ℂ) • 1).PosSemidef ↔
      ∀ v : n → ℂ, c * ‖WithLp.toLp 2 v‖ ^ 2 ≤ ‖WithLp.toLp 2 (S *ᵥ v)‖ ^ 2 := by
  have hH : (Sᴴ * S - (c : ℂ) • 1).IsHermitian := by
    rw [← neg_sub]
    exact (isHermitian_smul_one_sub c S).neg
  have hq : ∀ v : n → ℂ, star v ⬝ᵥ ((Sᴴ * S - (c : ℂ) • 1) *ᵥ v) =
      ((‖WithLp.toLp 2 (S *ᵥ v)‖ ^ 2 - c * ‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : ℂ) := by
    intro v
    rw [← neg_sub, neg_mulVec, dotProduct_neg, star_dotProduct_smul_one_sub_mulVec]
    push_cast
    ring
  rw [posSemidef_iff_dotProduct_mulVec]
  simp only [hH, true_and, hq, Complex.zero_le_real, sub_nonneg]

/-- **Contraction.** `1 - Sᴴ S ⪰ 0` iff `‖S v‖ ≤ ‖v‖` for every vector `v`. -/
theorem posSemidef_one_sub_iff (S : Matrix n n ℂ) :
    (1 - Sᴴ * S).PosSemidef ↔ ∀ v : n → ℂ, ‖WithLp.toLp 2 (S *ᵥ v)‖ ≤ ‖WithLp.toLp 2 v‖ := by
  have h := posSemidef_smul_one_sub_iff 1 S
  rw [show ((1 : ℝ) : ℂ) • (1 : Matrix n n ℂ) = 1 by simp] at h
  simp only [one_mul] at h
  rw [h]
  exact forall_congr' fun v => sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)

end Complex

/-! ### The exact check over `ℚ(i)` -/

/-- The Gaussian rationals `ℚ(i)`. -/
local notation "ℚi" => QuadraticAlgebra ℚ (-1) 0

/-- **Symmetric elimination without pivoting** on the rows of a Hermitian matrix: the pivot of
each step and the column of multipliers below it. Row `i` of the remainder is updated to
`R i - l i * R 0`, with `l i = R i 0 / R 0 0` (`0` when the pivot is `0`). -/
def ldlSteps : ℕ → List (List ℚi) → List (ℚi × List ℚi)
  | 0, _ => []
  | _, [] => []
  | k + 1, r0 :: rest =>
    let a := r0.headD 0
    let l := rest.map fun r => if a = 0 then 0 else r.headD 0 / a
    (a, l) :: ldlSteps k (List.zipWith (fun r li => List.zipWith (fun x y => x - li * y)
      r.tail r0.tail) rest l)

variable {n : ℕ}

/-- The rows of a matrix. -/
def hermRows (H : Matrix (Fin n) (Fin n) ℚi) : List (List ℚi) :=
  List.ofFn fun i => List.ofFn fun j => H i j

/-- The elimination steps of `H`. -/
def hermSteps (H : Matrix (Fin n) (Fin n) ℚi) : List (ℚi × List ℚi) :=
  ldlSteps n (hermRows H)

/-- The unit lower triangular factor of the elimination steps `st`. -/
def hermLower (st : List (ℚi × List ℚi)) : Matrix (Fin n) (Fin n) ℚi :=
  Matrix.of fun i j =>
    if i = j then 1 else if j < i then ((st.getD j (0, [])).2).getD (i - j - 1) 0 else 0

/-- The pivots of the elimination steps `st`, as rationals (their real parts). -/
def hermPivots (st : List (ℚi × List ℚi)) : Fin n → ℚ :=
  fun j => (st.getD j (0, [])).1.re

/-- **The factorization check**: `H = L * diagonal d * Lᴴ` exactly, with every `d j ≥ 0`, for
the factors of the elimination of `H`. -/
def hermPassCheck (H : Matrix (Fin n) (Fin n) ℚi) : Bool :=
  decide (∀ j, 0 ≤ hermPivots (n := n) (hermSteps H) j) &&
    decide (H = hermLower (hermSteps H) * diagonal (fun j => ⟨hermPivots (hermSteps H) j, 0⟩) *
      (hermLower (hermSteps H))ᴴ)

/-- The vector of the list `v` (missing entries are `0`). -/
def gaussVec (v : List ℚi) : Fin n → ℚi := fun i => v.getD i 0

/-- **The witness check**: `Re (vᴴ H v) < 0`, exactly. -/
def hermWitnessCheck (H : Matrix (Fin n) (Fin n) ℚi) (v : List ℚi) : Bool :=
  decide ((star (gaussVec (n := n) v) ⬝ᵥ (H *ᵥ gaussVec v)).re < 0)

/-- **Back substitution** for `Lᴴ x = e_j` with `L` unit lower triangular: the entries
`x_i, …, x_{n-1}` are computed from `i = n - 1` down to `0`, by
`x_i = [i = j] - Σ_{t > i} star (L t i) x_t`. -/
def hermBackSolve (L : Matrix (Fin n) (Fin n) ℚi) (j : ℕ) : List ℚi :=
  (List.finRange n).reverse.foldl (fun xs (i : Fin n) =>
    ((if (i : ℕ) = j then 1 else 0) -
      ((List.finRange n).filter (fun t => i < t)).foldr
        (fun t s => star (L t i) * xs.getD ((t : ℕ) - i - 1) 0 + s) 0) :: xs) []

/-- The verdict of a check at one point. It differs from `Cslib.LinearAlgebra.GainVerdict`
(`proved | violated ω | inconclusive`), whose failures carry a frequency: here a failure carries
a vector over `ℚ(i)`. -/
inductive PointVerdict where
  /-- The property holds. -/
  | pass
  /-- The property fails, with a checked witness vector. -/
  | fail (v : List ℚi)
  /-- Neither was established. -/
  | undecided
  deriving DecidableEq

/-- Whether a verdict is a failure. -/
def PointVerdict.isFail : PointVerdict → Bool
  | .fail _ => true
  | _ => false

/-- **The verdict on `H ⪰ 0`**: `pass` if the factorization check accepts; otherwise, for the
first negative pivot `d j`, `fail v` with `v` the solution of `Lᴴ v = e_j` if the witness check
accepts it; otherwise `undecided`. -/
def hermVerdict (H : Matrix (Fin n) (Fin n) ℚi) : PointVerdict :=
  if hermPassCheck H then .pass else
    match (List.finRange n).find? (fun j => hermPivots (n := n) (hermSteps H) j < 0) with
    | some j =>
      let v := hermBackSolve (hermLower (n := n) (hermSteps H)) j
      if hermWitnessCheck H v then .fail v else .undecided
    | none => .undecided

private theorem toComplex_mk (q : ℚ) : toComplex (⟨q, 0⟩ : ℚi) = ((q : ℝ) : ℂ) := by
  simp

/-- **Soundness of `pass`**: the image of `H` in `ℂ` is positive semidefinite. -/
theorem posSemidef_of_hermVerdict_eq_pass {H : Matrix (Fin n) (Fin n) ℚi}
    (h : hermVerdict H = .pass) : (H.map toComplex).PosSemidef := by
  have hc : hermPassCheck H = true := by
    unfold hermVerdict at h
    by_contra hc
    rw [Bool.not_eq_true] at hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i j _
      cases hw : hermWitnessCheck H (hermBackSolve (hermLower (n := n) (hermSteps H)) j) <;>
        simp [hw] at h
    · cases h
  simp only [hermPassCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hd, he⟩ := hc
  set L := hermLower (n := n) (hermSteps H)
  set d := hermPivots (n := n) (hermSteps H)
  have hmap : H.map toComplex = L.map toComplex *
      diagonal (fun j => ((d j : ℝ) : ℂ)) * (L.map toComplex)ᴴ := by
    rw [he, conjTranspose_map_toComplex, ← AlgHom.mapMatrix_apply, map_mul, map_mul,
      AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply,
      diagonal_map (map_zero _)]
    simp only [toComplex_mk]
  rw [hmap]
  exact (PosSemidef.diagonal fun j => Complex.zero_le_real.2
    (by exact_mod_cast hd j)).mul_mul_conjTranspose_same _

/-- **Soundness of a witness**: if `Re (vᴴ H v) < 0` over `ℚ(i)`, then the same holds for the
images in `ℂ`, so the image of `H` is not positive semidefinite. -/
theorem re_lt_zero_of_hermWitnessCheck {H : Matrix (Fin n) (Fin n) ℚi} {v : List ℚi}
    (h : hermWitnessCheck H v = true) :
    (star (⇑toComplex ∘ gaussVec (n := n) v) ⬝ᵥ
        (H.map toComplex *ᵥ (⇑toComplex ∘ gaussVec (n := n) v))).re < 0 ∧
      ¬ (H.map toComplex).PosSemidef := by
  simp only [hermWitnessCheck, decide_eq_true_eq] at h
  have e : star ((⇑toComplex ∘ gaussVec (n := n) v)) ⬝ᵥ
      (H.map toComplex *ᵥ (⇑toComplex ∘ gaussVec (n := n) v)) =
        toComplex (star (gaussVec (n := n) v) ⬝ᵥ (H *ᵥ gaussVec v)) := by
    simp only [dotProduct, mulVec, map_sum, map_mul, Function.comp_apply, Pi.star_apply,
      toComplex_star, Matrix.map_apply]
  have hre : (star ((⇑toComplex ∘ gaussVec (n := n) v)) ⬝ᵥ
      (H.map toComplex *ᵥ (⇑toComplex ∘ gaussVec (n := n) v))).re < 0 := by
    rw [e, toComplex_apply]
    simpa using (show (((star (gaussVec (n := n) v) ⬝ᵥ (H *ᵥ gaussVec v)).re : ℚ) : ℝ) < 0 by
      exact_mod_cast h)
  exact ⟨hre, fun hP => absurd (Complex.nonneg_iff.1 (hP.dotProduct_mulVec_nonneg _)).1
    (not_le.2 hre)⟩

/-- **A `fail` verdict carries an accepted witness.** -/
theorem hermWitnessCheck_of_hermVerdict_eq_fail {H : Matrix (Fin n) (Fin n) ℚi} {v : List ℚi}
    (h : hermVerdict H = .fail v) : hermWitnessCheck H v = true := by
  unfold hermVerdict at h
  split_ifs at h
  split at h
  · rename_i j _
    cases hw : hermWitnessCheck H (hermBackSolve (hermLower (n := n) (hermSteps H)) j) <;>
      simp only [hw, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
        PointVerdict.fail.injEq] at h
    subst h
    exact hw
  · cases h

end Cslib.LinearAlgebra
