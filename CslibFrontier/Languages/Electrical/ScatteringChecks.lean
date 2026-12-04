/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.Scattering
public import CslibFrontier.Algorithms.LinearAlgebra.GaussianRational
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.FieldSimp

/-!
# Passivity, gain and reciprocity of scattering data at a point, with witnesses

A measured scattering matrix `S` at one frequency is **passive** there when `1 - Sᴴ S` is
positive semidefinite. This file gives that condition its two meanings and checks it exactly on
data with Gaussian-rational entries (`ℚ(i)`, Mathlib's `QuadraticAlgebra ℚ (-1) 0`, as an `RI`
Touchstone file lists them), with a witness when it fails.

## Meaning

* `1 - Sᴴ S ⪰ 0` iff `‖S v‖ ≤ ‖v‖` for every incident wave `v`, and more generally
  `c 1 - Sᴴ S ⪰ 0` iff `‖S v‖² ≤ c ‖v‖²` and `Sᴴ S - c 1 ⪰ 0` iff `c ‖v‖² ≤ ‖S v‖²`
  (`Cslib.Electrical.posSemidef_smul_one_sub_iff`,
  `Cslib.Electrical.posSemidef_sub_smul_one_iff`).
* For a real reference impedance `z0 > 0`, `1 - Sᴴ S ⪰ 0` iff every port behaviour `(V, I)`
  that `S` describes (`Cslib.Electrical.SatisfiesScattering`) absorbs nonnegative power,
  `Re (Iᴴ V) ≥ 0` (`Cslib.Electrical.posSemidef_one_sub_iff_re_nonneg`). The proof is the
  identity `‖V + z0 I‖² - ‖V - z0 I‖² = 4 z0 Re (Iᴴ V)` and the fact that every incident wave is
  that of some `(V, I)` satisfying `S`. (`Re (Iᴴ V)` is twice the time-average power for peak
  phasors; only its sign matters here.)

## Checks over `ℚ(i)`

For a Hermitian matrix `H` over `ℚ(i)`, `Cslib.Electrical.hermVerdict H` runs symmetric
elimination without pivoting in the kernel (`Cslib.Electrical.ldlSteps`), giving a matrix `L`
and real pivots `d`. The verdict is

* `pass` when `H = L * diagonal d * Lᴴ` holds exactly and every `d i ≥ 0`; then the image of `H`
  in `ℂ` is positive semidefinite (`Cslib.Electrical.posSemidef_of_hermVerdict_eq_pass`). Any
  `L` would do for this direction, so the elimination itself is not trusted.
* `fail v` when some pivot `d j` is negative and the vector `v` solving `Lᴴ v = e_j` has
  `Re (vᴴ H v) < 0`, checked exactly; then the image of `H` is not positive semidefinite
  (`Cslib.Electrical.hermWitnessCheck_of_hermVerdict_eq_fail`,
  `Cslib.Electrical.re_lt_zero_of_hermWitnessCheck`).
* `undecided` otherwise. Elimination without pivoting settles every positive definite `H` and
  every `H` with a negative pivot; it can leave a singular boundary case undecided (a zero pivot
  above a nonzero column). A caller can then supply a vector to
  `Cslib.Electrical.hermWitnessCheck`.

The two-port criterion of the issue (a `2 × 2` Hermitian matrix is positive semidefinite iff its
diagonal entries and its determinant are nonnegative) is not used: the elimination covers every
size, and for `2 × 2` matrices its pivots are `H₁₁` and `det H / H₁₁`.

Applied to `S`:

* **passivity**, `Cslib.Electrical.passivityVerdict S`, the verdict on `1 - Sᴴ S`: `pass`
  gives `‖S v‖ ≤ ‖v‖` for all `v` (`Cslib.Electrical.norm_mulVec_le_of_passivityVerdict`), and
  `fail v`, or a witness supplied by the caller, a vector with `‖v‖ < ‖S v‖`
  (`Cslib.Electrical.norm_lt_of_passivityWitness`);
* **gain bounds**, `Cslib.Electrical.gainLeVerdict c S` and `gainGeVerdict c S`, the verdicts on
  `c 1 - Sᴴ S` and `Sᴴ S - c 1`, for losslessness within a tolerance:
  `(1 - ε) ‖v‖² ≤ ‖S v‖² ≤ (1 + ε) ‖v‖²` (exact losslessness `Sᴴ S = 1` is decided directly);
* **reciprocity within `ε`**, `‖S i j - S j i‖ ≤ ε` for all `i, j`, checked on the squared
  norms; `Cslib.Electrical.nonReciprocalPairs ε S` lists the pairs `i < j` that violate it
  (`Cslib.Electrical.norm_sub_le_of_nonReciprocalPairs_eq_nil`,
  `Cslib.Electrical.lt_norm_sub_of_mem_nonReciprocalPairs`). With `ε = 0` this is `S = Sᵀ`.

**What a point check says.** Each verdict concerns the listed frequency only. A file can be
passive at every listed point and the device not passive between them, or fail at a point
because of measurement error.

## Main definitions

* `Cslib.Electrical.ldlSteps`, `Cslib.Electrical.PointVerdict`, `Cslib.Electrical.hermVerdict`,
  `Cslib.Electrical.hermWitnessCheck`.
* `Cslib.Electrical.passivityVerdict`, `Cslib.Electrical.gainLeVerdict`,
  `Cslib.Electrical.gainGeVerdict`, `Cslib.Electrical.nonReciprocalPairs`.

## Main results

* `Cslib.Electrical.posSemidef_smul_one_sub_iff`, `Cslib.Electrical.posSemidef_sub_smul_one_iff`,
  `Cslib.Electrical.posSemidef_one_sub_iff_re_nonneg`.
* `Cslib.Electrical.posSemidef_of_hermVerdict_eq_pass`,
  `Cslib.Electrical.hermWitnessCheck_of_hermVerdict_eq_fail`,
  `Cslib.Electrical.re_lt_zero_of_hermWitnessCheck`.
* `Cslib.Electrical.norm_mulVec_le_of_passivityVerdict`,
  `Cslib.Electrical.norm_lt_of_passivityWitness`, and the gain and reciprocity versions.

## References

Reciprocity as `S = Sᵀ` is D. M. Pozar, *Microwave Engineering*, 4th ed., Wiley, 2012, (4.48)
(p. 182), and losslessness `Sᴴ S = 1` is his (4.51) (p. 182, written `Sᵗ S* = 1`), both for equal
port impedances normalized to `1`. Pozar does not state passivity as `1 - Sᴴ S ⪰ 0`; it is proved
here from the power balance identity, which is his (4.49) (p. 182), and (4.59) (p. 185) for one
port. The proofs and the witness construction here do not follow a source.
-/

@[expose] public section

open Matrix Complex
open scoped ComplexOrder

namespace Cslib.Electrical

/-! ### Meaning over `ℂ` -/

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

/-- The quadratic form of `c 1 - Sᴴ S`. -/
private theorem quad_smul_one_sub (c : ℝ) (S : Matrix n n ℂ) (v : n → ℂ) :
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
  simp only [isHermitian_smul_one_sub, true_and, quad_smul_one_sub, Complex.zero_le_real,
    sub_nonneg]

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
    rw [← neg_sub, neg_mulVec, dotProduct_neg, quad_smul_one_sub]
    push_cast
    ring
  rw [posSemidef_iff_dotProduct_mulVec]
  simp only [hH, true_and, hq, Complex.zero_le_real, sub_nonneg]

/-- **Passivity is contraction.** `1 - Sᴴ S ⪰ 0` iff `‖S v‖ ≤ ‖v‖` for every vector `v`. -/
theorem posSemidef_one_sub_iff (S : Matrix n n ℂ) :
    (1 - Sᴴ * S).PosSemidef ↔ ∀ v : n → ℂ, ‖WithLp.toLp 2 (S *ᵥ v)‖ ≤ ‖WithLp.toLp 2 v‖ := by
  have h := posSemidef_smul_one_sub_iff 1 S
  rw [show ((1 : ℝ) : ℂ) • (1 : Matrix n n ℂ) = 1 by simp] at h
  simp only [one_mul] at h
  rw [h]
  exact forall_congr' fun v => sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)

omit [DecidableEq n] in
/-- `‖V + z0 I‖² - ‖V - z0 I‖² = 4 z0 Re (Iᴴ V)` for a real `z0`. -/
private theorem norm_add_sq_sub_norm_sub_sq (z0 : ℝ) (V I : n → ℂ) :
    ‖WithLp.toLp 2 (V + (z0 : ℂ) • I)‖ ^ 2 - ‖WithLp.toLp 2 (V - (z0 : ℂ) • I)‖ ^ 2 =
      4 * z0 * (star I ⬝ᵥ V).re := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_sub_distrib,
    dotProduct, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.star_apply,
    smul_eq_mul, Complex.sq_norm, normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im,
    ofReal_re, ofReal_im, star_def, conj_re, conj_im]
  ring

/-- **Passivity is power absorption.** For a real reference impedance `z0 > 0`,
`1 - Sᴴ S ⪰ 0` iff every port behaviour `(V, I)` satisfying `S` (currents into the ports)
absorbs nonnegative power, `Re (Iᴴ V) ≥ 0`. -/
theorem posSemidef_one_sub_iff_re_nonneg {z0 : ℝ} (hz0 : 0 < z0) (S : Matrix n n ℂ) :
    (1 - Sᴴ * S).PosSemidef ↔
      ∀ V I : n → ℂ, SatisfiesScattering (z0 : ℂ) S V I → 0 ≤ (star I ⬝ᵥ V).re := by
  have h1 := posSemidef_smul_one_sub_iff 1 S
  rw [show ((1 : ℝ) : ℂ) • (1 : Matrix n n ℂ) = 1 by simp] at h1
  simp only [one_mul] at h1
  rw [h1]
  constructor
  · intro h V I hS
    have e := norm_add_sq_sub_norm_sub_sq z0 V I
    rw [SatisfiesScattering] at hS
    rw [hS] at e
    have := h (V + (z0 : ℂ) • I)
    nlinarith
  · intro h v
    have hz : (z0 : ℂ) ≠ 0 := ofReal_ne_zero.2 hz0.ne'
    set V : n → ℂ := (2⁻¹ : ℂ) • (v + S *ᵥ v)
    set I : n → ℂ := (2 * (z0 : ℂ))⁻¹ • (v - S *ᵥ v)
    have ha : V + (z0 : ℂ) • I = v := by
      ext j
      simp only [V, I, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    have hb : V - (z0 : ℂ) • I = S *ᵥ v := by
      ext j
      simp only [V, I, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    have hP := h V I (by rw [SatisfiesScattering, ha, hb])
    have e := norm_add_sq_sub_norm_sub_sq z0 V I
    rw [ha, hb] at e
    nlinarith

end Complex

/-! ### Exact checks over `ℚ(i)` -/

open Cslib.LinearAlgebra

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

/-- The diagonal matrix of rationals `d`, over `ℚ(i)`. -/
def hermDiagonal (d : Fin n → ℚ) : Matrix (Fin n) (Fin n) ℚi :=
  diagonal fun j => ⟨d j, 0⟩

/-- **The factorization check**: `H = L * diagonal d * Lᴴ` exactly, with every `d j ≥ 0`, for
the factors of the elimination of `H`. -/
def hermPassCheck (H : Matrix (Fin n) (Fin n) ℚi) : Bool :=
  decide (∀ j, 0 ≤ hermPivots (n := n) (hermSteps H) j) &&
    decide (H = hermLower (hermSteps H) * hermDiagonal (hermPivots (hermSteps H)) *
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

/-- The verdict of a check at one point. -/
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
      AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply, hermDiagonal,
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

/-! ### Passivity, gain and reciprocity -/

variable {S : Matrix (Fin n) (Fin n) ℚi}

/-- The verdict on **passivity** `1 - Sᴴ S ⪰ 0`. -/
def passivityVerdict (S : Matrix (Fin n) (Fin n) ℚi) : PointVerdict :=
  hermVerdict (1 - Sᴴ * S)

/-- The verdict on the **gain bound** `c 1 - Sᴴ S ⪰ 0`, i.e. `‖S v‖² ≤ c ‖v‖²`. -/
def gainLeVerdict (c : ℚ) (S : Matrix (Fin n) (Fin n) ℚi) : PointVerdict :=
  hermVerdict (c • 1 - Sᴴ * S)

/-- The verdict on the **gain bound** `Sᴴ S - c 1 ⪰ 0`, i.e. `c ‖v‖² ≤ ‖S v‖²`. -/
def gainGeVerdict (c : ℚ) (S : Matrix (Fin n) (Fin n) ℚi) : PointVerdict :=
  hermVerdict (Sᴴ * S - c • 1)

private theorem map_smul_one_sub (c : ℚ) :
    ((c • 1 - Sᴴ * S : Matrix (Fin n) (Fin n) ℚi)).map toComplex =
      (((c : ℝ) : ℂ)) • 1 - (S.map toComplex)ᴴ * S.map toComplex := by
  rw [conjTranspose_map_toComplex, ← AlgHom.mapMatrix_apply, map_sub, map_smul, map_one,
    map_mul, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply]
  congr 1
  ext i j
  simp [Rat.smul_def]

private theorem map_sub_smul_one (c : ℚ) :
    ((Sᴴ * S - c • 1 : Matrix (Fin n) (Fin n) ℚi)).map toComplex =
      (S.map toComplex)ᴴ * S.map toComplex - (((c : ℝ) : ℂ)) • 1 := by
  rw [conjTranspose_map_toComplex, ← AlgHom.mapMatrix_apply, map_sub, map_smul, map_one,
    map_mul, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply]
  congr 1
  ext i j
  simp [Rat.smul_def]

/-- **`pass` on passivity**: the image `S'` of `S` in `ℂ` has `1 - S'ᴴ S' ⪰ 0`, i.e.
`‖S' v‖ ≤ ‖v‖` for every `v`. -/
theorem norm_mulVec_le_of_passivityVerdict (h : passivityVerdict S = .pass) :
    (1 - (S.map toComplex)ᴴ * S.map toComplex).PosSemidef ∧
      ∀ v : Fin n → ℂ,
        ‖WithLp.toLp 2 (S.map toComplex *ᵥ v)‖ ≤ ‖WithLp.toLp 2 v‖ := by
  have hP := posSemidef_of_hermVerdict_eq_pass (H := 1 - Sᴴ * S) h
  have e := map_smul_one_sub (S := S) 1
  simp only [one_smul, Rat.cast_one, ofReal_one] at e
  rw [e] at hP
  exact ⟨hP, (posSemidef_one_sub_iff _).1 hP⟩

/-- **A passivity witness**: a vector `v` accepted by the witness check for `1 - Sᴴ S` (from a
`fail` verdict, `hermWitnessCheck_of_hermVerdict_eq_fail`, or supplied by the caller) is
amplified, `‖v‖ < ‖S' v‖`, so `S'` is not passive. -/
theorem norm_lt_of_passivityWitness {v : List ℚi} (h : hermWitnessCheck (1 - Sᴴ * S) v = true) :
    ‖WithLp.toLp 2 ((⇑toComplex ∘ gaussVec (n := n) v))‖ <
        ‖WithLp.toLp 2 (S.map toComplex *ᵥ (⇑toComplex ∘ gaussVec (n := n) v))‖ ∧
      ¬ (1 - (S.map toComplex)ᴴ * S.map toComplex).PosSemidef := by
  have hf := re_lt_zero_of_hermWitnessCheck h
  have e := map_smul_one_sub (S := S) 1
  simp only [one_smul, Rat.cast_one, ofReal_one] at e
  rw [e] at hf
  refine ⟨?_, hf.2⟩
  have hq := quad_smul_one_sub 1 (S.map toComplex) ((⇑toComplex ∘ gaussVec (n := n) v))
  rw [ofReal_one, one_smul] at hq
  have h1 := hf.1
  rw [hq, ofReal_re, one_mul, sub_neg] at h1
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-- **A failing point has an amplified vector.** -/
theorem exists_norm_lt_of_passivityVerdict (h : (passivityVerdict S).isFail = true) :
    ∃ v : Fin n → ℂ, ‖WithLp.toLp 2 v‖ < ‖WithLp.toLp 2 (S.map toComplex *ᵥ v)‖ := by
  cases hv : passivityVerdict S with
  | fail v => exact ⟨_, (norm_lt_of_passivityWitness
      (hermWitnessCheck_of_hermVerdict_eq_fail hv)).1⟩
  | pass => rw [hv] at h; cases h
  | undecided => rw [hv] at h; cases h

/-- **`pass` on an upper gain bound**: `‖S' v‖² ≤ c ‖v‖²` for every `v`. -/
theorem sq_norm_mulVec_le_of_gainLeVerdict {c : ℚ} (h : gainLeVerdict c S = .pass) :
    ∀ v : Fin n → ℂ,
      ‖WithLp.toLp 2 (S.map toComplex *ᵥ v)‖ ^ 2 ≤ c * ‖WithLp.toLp 2 v‖ ^ 2 := by
  have hP := posSemidef_of_hermVerdict_eq_pass (H := c • 1 - Sᴴ * S) h
  rw [map_smul_one_sub] at hP
  exact (posSemidef_smul_one_sub_iff _ _).1 hP

/-- **An upper-gain witness** (for `c 1 - Sᴴ S`) has `c ‖v‖² < ‖S' v‖²`. -/
theorem lt_sq_norm_of_gainLeWitness {c : ℚ} {v : List ℚi}
    (h : hermWitnessCheck (c • 1 - Sᴴ * S) v = true) :
    c * ‖WithLp.toLp 2 ((⇑toComplex ∘ gaussVec (n := n) v))‖ ^ 2 <
      ‖WithLp.toLp 2 (S.map toComplex *ᵥ (⇑toComplex ∘ gaussVec (n := n) v))‖ ^ 2 := by
  have hf := (re_lt_zero_of_hermWitnessCheck h).1
  rw [map_smul_one_sub, quad_smul_one_sub, ofReal_re] at hf
  linarith

/-- **`pass` on a lower gain bound**: `c ‖v‖² ≤ ‖S' v‖²` for every `v`. -/
theorem le_sq_norm_mulVec_of_gainGeVerdict {c : ℚ} (h : gainGeVerdict c S = .pass) :
    ∀ v : Fin n → ℂ,
      c * ‖WithLp.toLp 2 v‖ ^ 2 ≤ ‖WithLp.toLp 2 (S.map toComplex *ᵥ v)‖ ^ 2 := by
  have hP := posSemidef_of_hermVerdict_eq_pass (H := Sᴴ * S - c • 1) h
  rw [map_sub_smul_one] at hP
  exact (posSemidef_sub_smul_one_iff _ _).1 hP

/-- **A lower-gain witness** (for `Sᴴ S - c 1`) has `‖S' v‖² < c ‖v‖²`. -/
theorem sq_norm_lt_of_gainGeWitness {c : ℚ} {v : List ℚi}
    (h : hermWitnessCheck (Sᴴ * S - c • 1) v = true) :
    ‖WithLp.toLp 2 (S.map toComplex *ᵥ (⇑toComplex ∘ gaussVec (n := n) v))‖ ^ 2 <
      c * ‖WithLp.toLp 2 ((⇑toComplex ∘ gaussVec (n := n) v))‖ ^ 2 := by
  have hf := (re_lt_zero_of_hermWitnessCheck h).1
  rw [map_sub_smul_one, ← neg_sub, neg_mulVec, dotProduct_neg, quad_smul_one_sub, neg_re,
    ofReal_re] at hf
  linarith

/-- The pairs `i < j` with `‖S i j - S j i‖ > ε`, decided on squared norms. -/
def nonReciprocalPairs (ε : ℚ) (S : Matrix (Fin n) (Fin n) ℚi) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => ((List.finRange n).filter fun j =>
    decide (i < j) && decide (ε ^ 2 < QuadraticAlgebra.norm (S i j - S j i))).map (i, ·)

private theorem norm_toComplex_sub (i j : Fin n) :
    ‖S.map toComplex i j - S.map toComplex j i‖ ^ 2 =
      ((QuadraticAlgebra.norm (S i j - S j i) : ℚ) : ℝ) := by
  rw [Complex.sq_norm, map_apply, map_apply, ← map_sub, normSq_toComplex]

/-- **Reciprocity within `ε`**: if no pair violates it, `‖S' i j - S' j i‖ ≤ ε` for all `i, j`
(for `ε = 0`, `S'ᵀ = S'`). -/
theorem norm_sub_le_of_nonReciprocalPairs_eq_nil {ε : ℚ} (hε : 0 ≤ ε)
    (h : nonReciprocalPairs ε S = []) (i j : Fin n) :
    ‖S.map toComplex i j - S.map toComplex j i‖ ≤ ε := by
  have key : ∀ i j : Fin n, i < j → ‖S.map toComplex i j - S.map toComplex j i‖ ≤ ε := by
    intro i j hij
    have hn : ¬ ε ^ 2 < QuadraticAlgebra.norm (S i j - S j i) := by
      intro hlt
      have : (i, j) ∈ nonReciprocalPairs ε S := by
        simp only [nonReciprocalPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_finRange, Bool.and_eq_true, decide_eq_true_eq, true_and]
        exact ⟨i, j, ⟨hij, hlt⟩, rfl⟩
      rw [h] at this
      simp at this
    rw [← sq_le_sq₀ (norm_nonneg _) (by exact_mod_cast hε), norm_toComplex_sub]
    exact_mod_cast not_lt.1 hn
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact key i j hij
  · simpa using (show (0 : ℝ) ≤ ε by exact_mod_cast hε)
  · rw [← norm_neg, neg_sub]
    exact key j i hij

/-- **A listed pair violates reciprocity within `ε`.** -/
theorem lt_norm_sub_of_mem_nonReciprocalPairs {ε : ℚ} (hε : 0 ≤ ε) {i j : Fin n}
    (h : (i, j) ∈ nonReciprocalPairs ε S) :
    (ε : ℝ) < ‖S.map toComplex i j - S.map toComplex j i‖ := by
  simp only [nonReciprocalPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, Bool.and_eq_true, decide_eq_true_eq, true_and, Prod.mk.injEq] at h
  obtain ⟨i', j', ⟨-, hlt⟩, rfl, rfl⟩ := h
  rw [← sq_lt_sq₀ (by exact_mod_cast hε) (norm_nonneg _), norm_toComplex_sub]
  exact_mod_cast hlt

end Cslib.Electrical
