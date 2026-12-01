/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate
public import CslibFrontier.Algorithms.LinearAlgebra.LyapunovCertificate
public import CslibFrontier.Foundations.Analysis.ODE.BoundedReal
import Mathlib.LinearAlgebra.Matrix.Integer

/-!
# Kernel-checked `H∞` bounds: bounded-real certificates and multichannel gain witnesses

For a rational model `G : Cslib.LinearAlgebra.RatLTI n m p` and a rational `γ²`, a
`Cslib.LinearAlgebra.BoundedRealCert` lists

* a Lyapunov certificate for `A` (`Cslib.LinearAlgebra.LyapunovCert`), so that `A` is Hurwitz;
* a storage matrix `P` with an `LDLᵀ` witness for `P ⪰ 0`;
* an `LDLᵀ` witness for the negated bounded-real matrix
  `-[[Aᵀ P + P A + Cᵀ C, P B + Cᵀ D], [Bᵀ P + Dᵀ C, Dᵀ D - γ² I]] ⪰ 0`, of size `n + m`.

The checker `BoundedRealCert.check` recomputes the four blocks of the negated matrix from `G`,
`P` and `γ²` (`Cslib.LinearAlgebra.RatLTI.boundedRealRows`, laid out by
`Cslib.LinearAlgebra.blockRows`) and runs the dense checkers of
`CslibFrontier.Algorithms.LinearAlgebra.LDLCertificate` on them. Acceptance gives, through the
bounded-real lemma of `CslibFrontier.Foundations.Analysis.ODE.BoundedReal`:

* `‖H(i ω)‖ ≤ √γ²` in the `ℓ²` operator norm for every real `ω`
  (`BoundedRealCert.norm_transferFunction_le`), and `‖H(i ω) v‖² ≤ γ² ‖v‖²` for every complex
  phasor `v` (`BoundedRealCert.sq_norm_transferFunction_mulVec_le`);
* the `L²` gain `∫₀^∞ ‖y‖² ≤ γ² ∫₀^∞ ‖u‖²` for zero initial state
  (`BoundedRealCert.integrableOn_Ioi_and_integral_output_le`);
* for two certified SISO systems with `σ² γ₁² γ₂² < 1`, internal stability of every well-posed
  feedback loop with sign or gain `σ` (`BoundedRealCert.feedback_isHurwitz`), by the small-gain
  theorem `LTISystem.feedback_isHurwitz_of_norm_loop_le`.

Unlike the per-entry checks of `CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate`,
which bound each `|H i j|` on a band, the certificate bounds the operator norm of the whole matrix
`H(i ω)` at once. Per-entry bounds `|H i j| ≤ gᵢⱼ` only give `‖H‖² ≤ Σ gᵢⱼ²`, which can be
much weaker; the tests contain a `2 × 2` example where the entry bounds give `‖H‖² ≤ 4` and the
certificate proves `‖H‖² ≤ 2`, attained.

## Multichannel gain witnesses

The bounded-real lemma is only proved in the soundness direction, so a rejected certificate
refutes nothing. A `Cslib.LinearAlgebra.GainWitness` refutes a gain bound directly: a rational
frequency `ω` and a phasor `v ∈ ℚ(i)ᵐ`, given by the rational real and imaginary parts of its
entries. `GainWitness.check` evaluates `H(i ω) v` exactly over `ℚ(i)`: with the resolvent of
`CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate`, `H(i ω) i j = num_ij(i ω) / χ(i ω)`,
and `num_ij(i ω) = E(ω²) + i ω O(ω²)` from the even and odd parts of the numerator. It accepts
when `i ω I - A` is invertible (`RatLTI.pointOk`, the check of the SISO witnesses of
`RatLTI.gainLeVerdict`) and `γ² ‖v‖² < ‖H(i ω) v‖²`. Then `γ² < ‖H(i ω)‖²`
(`GainWitness.lt_sq_norm_transferFunction`) and no bounded-real certificate for `γ²` is accepted
(`GainWitness.check_eq_false`). The witness says which inputs to drive together, and at which
relative amplitudes and phases. It generalizes the SISO witness: a `violated ω` verdict of
`RatLTI.gainLeVerdict` for the entry `(i, j)` gives an accepted multichannel witness that drives
input `j` alone (`GainWitness.check_single_of_gainLeVerdict`). The tests contain a model on which
every single-input witness fails and only a combined input refutes the bound. Witnesses are
supplied by an untrusted tool (for instance a singular vector of `H(i ω)`); no search is done here.

## Scope

Only the dense checker is used; the sparse `LDLᵀ` checkers would apply to the same recomputed
rows. The Kalman–Yakubovich–Popov converse (an accepted certificate exists whenever `A` is
Hurwitz and `‖H‖∞ < γ`) is not formalized; see `CslibFrontier.Foundations.Analysis.ODE.BoundedReal`.

## Main definitions

* `Cslib.LinearAlgebra.blockRows`, `Cslib.LinearAlgebra.RatLTI.boundedRealRows`
* `Cslib.LinearAlgebra.BoundedRealCert`, `BoundedRealCert.check`
* `Cslib.LinearAlgebra.GainWitness`, `GainWitness.check`, `GainWitness.single`

## Main results

* `Cslib.LinearAlgebra.RatLTI.map_ofLists_boundedRealRows`: the recomputed rows are the negated
  bounded-real matrix.
* `BoundedRealCert.sound`, `BoundedRealCert.norm_transferFunction_le`,
  `BoundedRealCert.sq_norm_transferFunction_mulVec_le`,
  `BoundedRealCert.integrableOn_Ioi_and_integral_output_le`, `BoundedRealCert.feedback_isHurwitz`
* `GainWitness.sq_norm_transferFunction_mulVec`, `GainWitness.lt_sq_norm_transferFunction`,
  `GainWitness.check_eq_false`, `GainWitness.check_single_of_gainLeVerdict`
-/

public section

open Matrix Mathlib.Tactic.Matrix Polynomial Complex Set MeasureTheory

namespace Cslib.LinearAlgebra

/-! ### Block rows -/

/-- The rows of the `(k + l) × (k + l)` block matrix `[[X, Y], [Z, W]]` for `X` read as `k × k`,
`Y` as `k × l`, `Z` as `l × k` and `W` as `l × l`. -/
@[expose] def blockRows (k l : ℕ) (X Y Z W : List (List ℚ)) : List (List ℚ) :=
  (List.range (k + l)).map fun i => (List.range (k + l)).map fun j =>
    if i < k then
      if j < k then (X.getD i []).getD j 0 else (Y.getD i []).getD (j - k) 0
    else
      if j < k then (Z.getD (i - k) []).getD j 0 else (W.getD (i - k) []).getD (j - k) 0

private theorem getD_blockRows {k l : ℕ} {X Y Z W : List (List ℚ)} {i j : ℕ} (hi : i < k + l)
    (hj : j < k + l) :
    ((blockRows k l X Y Z W).getD i []).getD j 0 =
      if i < k then
        if j < k then (X.getD i []).getD j 0 else (Y.getD i []).getD (j - k) 0
      else
        if j < k then (Z.getD (i - k) []).getD j 0 else (W.getD (i - k) []).getD (j - k) 0 := by
  simp only [blockRows, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    List.getElem?_range hj, Option.map_some, Option.getD_some]

/-- `blockRows` lays out the four blocks, read through `finSumFinEquiv`. -/
theorem submatrix_ofLists_blockRows (k l : ℕ) (X Y Z W : List (List ℚ)) :
    (ofLists (k + l) (k + l) (blockRows k l X Y Z W)).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (ofLists k k X) (ofLists k l Y) (ofLists l k Z) (ofLists l l W) := by
  ext (i | i) (j | j) <;>
    simp only [submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      ofLists_apply, ofList_apply] <;>
    rw [getD_blockRows (by first | (simp; done) | (simp; omega))
      (by first | (simp; done) | (simp; omega))] <;>
    simp

/-! ### The bounded-real rows -/

namespace RatLTI

variable {n m p : ℕ} (G : RatLTI n m p)

/-- The rows of the negated bounded-real matrix
`-[[Aᵀ P + P A + Cᵀ C, P B + Cᵀ D], [Bᵀ P + Dᵀ C, Dᵀ D - γ² I]]` of `G` for the storage matrix
with rows `P` and the squared gain `γsq`, recomputed blockwise. -/
@[expose] def boundedRealRows (P : List (List ℚ)) (γsq : ℚ) : List (List ℚ) :=
  blockRows n m
    (rowsMap₂ (· - ·) n n (lyapunovResidual n G.A P) (rowsGram n p G.C))
    (rowsMap₂ (fun x y => -(x + y)) n m (rowsMul n n m P G.B)
      (rowsMul n p m (ListMatrix.transpose n G.C) G.D))
    (rowsMap₂ (fun x y => -(x + y)) m n (rowsMul m n n (ListMatrix.transpose m G.B) P)
      (rowsMul m p n (ListMatrix.transpose m G.D) G.C))
    (rowsMap₂ (· - ·) m m (rowsScalar m γsq) (rowsGram m p G.D))

/-- **The recomputed rows are the negated bounded-real matrix**, over `ℝ`, read through
`finSumFinEquiv`. -/
theorem map_ofLists_boundedRealRows (P : List (List ℚ)) (γsq : ℚ) :
    ((ofLists (n + m) (n + m) (G.boundedRealRows P γsq)).map ((↑) : ℚ → ℝ)).submatrix
        finSumFinEquiv finSumFinEquiv =
      -G.toSystem.boundedRealMatrix ((ofLists n n P).map (↑)) γsq := by
  have hsub : ∀ {k l : ℕ} (X Y : List (List ℚ)),
      ofLists k l (rowsMap₂ (· - ·) k l X Y) = ofLists k l X - ofLists k l Y := fun X Y => by
    rw [ofLists_rowsMap₂]; rfl
  have hneg : ∀ {k l : ℕ} (X Y : List (List ℚ)),
      ofLists k l (rowsMap₂ (fun x y => -(x + y)) k l X Y) = -(ofLists k l X + ofLists k l Y) :=
    fun X Y => by rw [ofLists_rowsMap₂]; rfl
  have hγ : (γsq • (1 : Matrix (Fin m) (Fin m) ℚ)).map ((↑) : ℚ → ℝ) = (γsq : ℝ) • 1 := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [submatrix_map, boundedRealRows, submatrix_ofLists_blockRows, fromBlocks_map,
    LTISystem.boundedRealMatrix, fromBlocks_neg]
  simp only [hsub, hneg, ofLists_lyapunovResidual, ofLists_rowsGram, ofLists_rowsScalar,
    ofLists_rowsMul, ofLists_transpose, Matrix.map_sub _ Rat.cast_sub,
    Matrix.map_neg _ Rat.cast_neg, Matrix.map_add _ Rat.cast_add, Matrix.map_mul_ratCast,
    transpose_map, hγ, toSystem]
  congr 1 <;> abel

end RatLTI

/-! ### Bounded-real certificates -/

/-- A **bounded-real certificate** for a rational model and a squared gain `γ²`: a Lyapunov
certificate proving `A` Hurwitz, a storage matrix `P` with an `LDLᵀ` witness for `P ⪰ 0`, and an
`LDLᵀ` witness for the negated bounded-real matrix. -/
structure BoundedRealCert where
  /-- The rows of the Lyapunov matrix proving that `A` is Hurwitz (it may equal `P`). -/
  stableP : List (List ℚ)
  /-- The witnesses for `stableP ≻ 0` and `-(Aᵀ stableP + stableP A) ≻ 0`. -/
  stable : LyapunovCert
  /-- The rows of the storage matrix `P`. -/
  P : List (List ℚ)
  /-- A witness for `P ⪰ 0`. -/
  storage : LDLCert
  /-- A witness for `-[[Aᵀ P + P A + Cᵀ C, P B + Cᵀ D], [Bᵀ P + Dᵀ C, Dᵀ D - γ² I]] ⪰ 0`. -/
  lmi : LDLCert

namespace BoundedRealCert

variable {n m p : ℕ} (c : BoundedRealCert) (G : RatLTI n m p)

/-- Whether `c` certifies `‖H‖∞ ≤ √γsq` for `G`: `0 ≤ γsq`, the Lyapunov certificate is
accepted for `A`, `P ⪰ 0`, and the negated bounded-real matrix, recomputed from `G`, `P` and
`γsq`, is positive semidefinite. -/
@[expose] def check (γsq : ℚ) : Bool :=
  decide (0 ≤ γsq) && c.stable.check n G.A c.stableP && c.storage.checkPosSemidef n c.P &&
    c.lmi.checkPosSemidef (n + m) (G.boundedRealRows c.P γsq)

variable {c G} {γsq : ℚ}

/-- **Soundness of the checker.** An accepted certificate gives `0 ≤ γ²`, a Hurwitz `A`,
`P ⪰ 0` and a negative semidefinite bounded-real matrix, over `ℝ`. -/
theorem sound (h : c.check G γsq = true) :
    0 ≤ γsq ∧ G.toSystem.A.IsHurwitz ∧ ((ofLists n n c.P).map ((↑) : ℚ → ℝ)).PosSemidef ∧
      (-G.toSystem.boundedRealMatrix ((ofLists n n c.P).map (↑)) γsq).PosSemidef := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hγ, hs⟩, hP⟩, hM⟩ := h
  refine ⟨hγ, isHurwitz_of_isExponentiallyStable (LyapunovCert.isExponentiallyStable_of_check hs),
    c.storage.posSemidef_of_checkPosSemidef hP, ?_⟩
  rw [← G.map_ofLists_boundedRealRows]
  exact (c.lmi.posSemidef_of_checkPosSemidef hM).submatrix _

/-- **Gain on every input phasor.** If the kernel accepts `c` for `G` and `γ²`, then
`‖H(i ω) v‖² ≤ γ² ‖v‖²` for every real `ω` and every complex `v`, in Euclidean norms. -/
theorem sq_norm_transferFunction_mulVec_le (h : c.check G γsq = true) (ω : ℝ)
    (v : Fin m → ℂ) :
    ‖WithLp.toLp 2 (G.toSystem.transferFunction (ω * I) *ᵥ v)‖ ^ 2 ≤
      γsq * ‖WithLp.toLp 2 v‖ ^ 2 :=
  have ⟨_, hA, _, hM⟩ := sound h
  LTISystem.sq_norm_transferFunction_mulVec_le hM
    (LTISystem.isUnit_smul_one_sub_map_of_isHurwitz hA (by simp)) v

open scoped Matrix.Norms.L2Operator in
/-- **`H∞` bound from an accepted certificate.** If the kernel accepts `c` for `G` and `γ²`, then
`‖H(i ω)‖ ≤ √γ²` in the `ℓ²` operator norm for every real `ω`. -/
theorem norm_transferFunction_le (h : c.check G γsq = true) (ω : ℝ) :
    ‖G.toSystem.transferFunction (ω * I)‖ ≤ Real.sqrt γsq := by
  obtain ⟨hγ, hA, _, hM⟩ := sound h
  refine LTISystem.norm_transferFunction_le hA (P := (ofLists n n c.P).map (↑)) ?_
    (Real.sqrt_nonneg _) ω
  rwa [Real.sq_sqrt (by exact_mod_cast hγ)]

/-- **`L²` gain from an accepted certificate.** If the kernel accepts `c` for `G` and `γ²`, then
every solution on `[0, ∞)` from the zero initial state, driven by an input continuous on
`[0, ∞)` with `∫₀^∞ ‖u‖² < ∞`, has a square-integrable output with
`∫₀^∞ ‖y‖² ≤ γ² ∫₀^∞ ‖u‖²`. -/
theorem integrableOn_Ioi_and_integral_output_le (h : c.check G γsq = true)
    {u : ℝ → Fin m → ℝ} {x : ℝ → Fin n → ℝ} (hx : G.toSystem.IsSolutionOn u x (Ici 0))
    (hu : ContinuousOn u (Ici 0)) (hx₀ : x 0 = 0)
    (hu₂ : IntegrableOn (fun t => u t ⬝ᵥ u t) (Ioi 0)) :
    IntegrableOn (fun t => (G.toSystem.C *ᵥ x t + G.toSystem.D *ᵥ u t) ⬝ᵥ
        (G.toSystem.C *ᵥ x t + G.toSystem.D *ᵥ u t)) (Ioi 0) ∧
      ∫ t in Ioi 0, (G.toSystem.C *ᵥ x t + G.toSystem.D *ᵥ u t) ⬝ᵥ
          (G.toSystem.C *ᵥ x t + G.toSystem.D *ᵥ u t) ≤
        γsq * ∫ t in Ioi 0, u t ⬝ᵥ u t :=
  have ⟨hγ, _, hP, hM⟩ := sound h
  LTISystem.integrableOn_Ioi_and_integral_output_le hP hM (by exact_mod_cast hγ) hx hu hx₀ hu₂

/-- The single entry of a `1 × 1` transfer function is bounded by the certified gain. -/
private theorem sq_norm_apply_le {G : RatLTI n 1 1} (h : c.check G γsq = true) (ω : ℝ) :
    ‖G.toSystem.transferFunction (ω * I) 0 0‖ ^ 2 ≤ γsq := by
  have e := sq_norm_transferFunction_mulVec_le h ω (Pi.single 0 1)
  simpa [EuclideanSpace.norm_sq_eq, mulVec_single] using e

/-- **Small gain for two certified SISO systems.** If bounded-real certificates are accepted for
`G₁` with `γ₁²` and for `G₂` with `γ₂²`, and `σ² γ₁² γ₂² < 1`, then every well-posed feedback
loop of the two systems with sign or gain `σ` is internally stable: the state matrix of
`LTISystem.feedback` is Hurwitz. -/
theorem feedback_isHurwitz {n₁ n₂ : ℕ} {G₁ : RatLTI n₁ 1 1} {G₂ : RatLTI n₂ 1 1}
    {c₁ c₂ : BoundedRealCert} {γ₁sq γ₂sq σ : ℚ} (h₁ : c₁.check G₁ γ₁sq = true)
    (h₂ : c₂.check G₂ γ₂sq = true) (hσ : σ * σ * (γ₁sq * γ₂sq) < 1)
    (hw : G₁.toSystem.WellPosed G₂.toSystem σ) :
    (G₁.toSystem.feedback G₂.toSystem σ hw).A.IsHurwitz := by
  obtain ⟨hγ₁, hA₁, -, -⟩ := sound h₁
  obtain ⟨hγ₂, hA₂, -, -⟩ := sound h₂
  set ρ := Real.sqrt ((σ * σ * (γ₁sq * γ₂sq) : ℚ) : ℝ)
  have hρ : ρ < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact_mod_cast hσ
  refine LTISystem.feedback_isHurwitz_of_norm_loop_le hw hA₁ hA₂ hρ fun ω => ?_
  refine Real.le_sqrt_of_sq_le ?_
  have e₁ := sq_norm_apply_le h₁ ω
  have e₂ := sq_norm_apply_le h₂ ω
  rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc (σ : ℝ) ^ 2 * (‖G₂.toSystem.transferFunction (ω * I) default default‖ ^ 2 *
        ‖G₁.toSystem.transferFunction (ω * I) default default‖ ^ 2) ≤
        (σ : ℝ) ^ 2 * ((γ₂sq : ℝ) * γ₁sq) :=
        mul_le_mul_of_nonneg_left (mul_le_mul e₂ e₁ (sq_nonneg _) (by exact_mod_cast hγ₂))
          (sq_nonneg _)
    _ = ((σ * σ * (γ₁sq * γ₂sq) : ℚ) : ℝ) := by push_cast; ring

end BoundedRealCert

/-! ### Multichannel gain witnesses -/

/-- The value `E(ω²) + i ω O(ω²)` at `i ω` of the real polynomial with coefficients `cs`, as its
real and imaginary parts, computed over `ℚ` from the even and odd parts `evenOdd cs`. -/
@[expose] def evalImag (cs : List ℚ) (ω : ℚ) : ℚ × ℚ :=
  (Cslib.RealRoot.evalAt (evenOdd cs).1 (ω * ω), ω * Cslib.RealRoot.evalAt (evenOdd cs).2 (ω * ω))

/-- `evalImag` is the value of the polynomial at `i ω`, over `ℚ(i)`. -/
theorem aeval_evalImag (cs : List ℚ) (ω : ℚ) :
    aeval (((ω : ℝ) : ℂ) * I) (ofCoeffList cs) =
      (((evalImag cs ω).1 : ℝ) : ℂ) + (((evalImag cs ω).2 : ℝ) : ℂ) * I := by
  rw [aeval_evenOdd, RatLTI.aeval_sq_ratCast, RatLTI.aeval_sq_ratCast, evalImag]
  push_cast
  ring

/-- A **multichannel gain witness**: a rational angular frequency `ω` and an input phasor
`v ∈ ℚ(i)ᵐ`, whose entry `j` is `re[j] + i im[j]` (missing entries are `0`). -/
structure GainWitness where
  /-- The angular frequency. -/
  ω : ℚ
  /-- The real parts of the phasor's entries. -/
  re : List ℚ
  /-- The imaginary parts of the phasor's entries. -/
  im : List ℚ

namespace GainWitness

variable {n m p : ℕ} (w : GainWitness) (G : RatLTI n m p)

/-- The input phasor `v`, a complex `m`-vector. -/
@[expose] noncomputable def vec (m : ℕ) : Fin m → ℂ :=
  fun j => ((w.re.getD j 0 : ℚ) : ℂ) + ((w.im.getD j 0 : ℚ) : ℂ) * I

/-- The value `E(ω²) + i ω O(ω²)` of the numerator `num_ij` at `i ω`, as its real and imaginary
parts. -/
@[expose] def numAt (i j : ℕ) : ℚ × ℚ := evalImag (G.numCoeffs i j) w.ω

/-- The real part of entry `i` of `χ(i ω) H(i ω) v = Σⱼ num_ij(i ω) vⱼ`. -/
@[expose] def outRe (i : Fin p) : ℚ :=
  ((List.finRange m).map fun j : Fin m =>
    (w.numAt G i j).1 * w.re.getD j 0 - (w.numAt G i j).2 * w.im.getD j 0).sum

/-- The imaginary part of entry `i` of `χ(i ω) H(i ω) v`. -/
@[expose] def outIm (i : Fin p) : ℚ :=
  ((List.finRange m).map fun j : Fin m =>
    (w.numAt G i j).1 * w.im.getD j 0 + (w.numAt G i j).2 * w.re.getD j 0).sum

/-- `‖χ(i ω) H(i ω) v‖²`, exactly. -/
@[expose] def outNormSq : ℚ :=
  ((List.finRange p).map fun i : Fin p => w.outRe G i * w.outRe G i + w.outIm G i * w.outIm G i).sum

/-- `‖v‖²`, exactly. -/
@[expose] def inNormSq (m : ℕ) : ℚ :=
  ((List.finRange m).map fun j : Fin m =>
    w.re.getD j 0 * w.re.getD j 0 + w.im.getD j 0 * w.im.getD j 0).sum

/-- **The witness check**: `i ω I - A` is invertible (`RatLTI.pointOk` on the whole axis) and
`γ² Q(ω²) ‖v‖² < ‖χ(i ω) H(i ω) v‖²`, i.e. `γ² ‖v‖² < ‖H(i ω) v‖²` since `Q(ω²) = |χ(i ω)|²`. -/
@[expose] def check (γsq : ℚ) : Bool :=
  G.pointOk ⟨0, none⟩ w.ω &&
    decide (γsq * (Cslib.RealRoot.evalAt G.gainDen (w.ω * w.ω) * w.inNormSq m) < w.outNormSq G)

variable {w G}

private theorem sq_norm_vec : ‖WithLp.toLp 2 (w.vec m)‖ ^ 2 = (w.inNormSq m : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq, inNormSq, ← Fin.sum_univ_def]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, normSq_apply]
  simp [vec]

/-- **The response at a witness point, exactly over `ℚ(i)`.** If `i ω I - A` passes `pointOk`,
then it is invertible, `χ(i ω) ≠ 0` with `|χ(i ω)|² = Q(ω²)`, and entry `i` of `H(i ω) v` is
`(outRe i + i outIm i) / χ(i ω)`. -/
theorem transferFunction_mulVec_apply (h : G.pointOk ⟨0, none⟩ w.ω = true) :
    IsUnit ((((w.ω : ℝ) : ℂ) * I) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        G.toSystem.A.map (algebraMap ℝ ℂ)) ∧
      aeval (((w.ω : ℝ) : ℂ) * I) (ofCoeffList G.charCoeffs) ≠ 0 ∧
      normSq (aeval (((w.ω : ℝ) : ℂ) * I) (ofCoeffList G.charCoeffs)) =
        (Cslib.RealRoot.evalAt G.gainDen (w.ω * w.ω) : ℝ) ∧
      ∀ i : Fin p, (G.toSystem.transferFunction (((w.ω : ℝ) : ℂ) * I) *ᵥ w.vec m) i =
        (((w.outRe G i : ℝ) : ℂ) + ((w.outIm G i : ℝ) : ℂ) * I) /
          aeval (((w.ω : ℝ) : ℂ) * I) (ofCoeffList G.charCoeffs) := by
  simp only [RatLTI.pointOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hc, -⟩, hQ⟩ := h
  set ω' : ℝ := (w.ω : ℝ)
  have hQ' : aeval (ω' ^ 2) (ofCoeffList G.gainDen) ≠ 0 := by
    rw [RatLTI.aeval_sq_ratCast]; exact_mod_cast hQ
  set χ := aeval ((ω' : ℂ) * I) (ofCoeffList G.charCoeffs)
  have hχQ : normSq χ = (Cslib.RealRoot.evalAt G.gainDen (w.ω * w.ω) : ℝ) := by
    rw [normSq_aeval, ← RatLTI.aeval_sq_ratCast]; rfl
  have hχ : χ ≠ 0 := fun h0 => hQ (by
    have := hχQ; rw [h0, map_zero] at this; exact_mod_cast this.symm)
  refine ⟨(G.gainDen_ne_zero_iff hc ω').1 hQ', hχ, hχQ, fun i => ?_⟩
  simp only [mulVec, dotProduct, G.transferFunction_apply_eq hc hχ]
  have hsum : ∑ j : Fin m, ((((w.numAt G i j).1 : ℝ) : ℂ) + (((w.numAt G i j).2 : ℝ) : ℂ) * I) *
      w.vec m j = ((w.outRe G i : ℝ) : ℂ) + ((w.outIm G i : ℝ) : ℂ) * I := by
    simp only [outRe, outIm, ← Fin.sum_univ_def, vec]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination (((w.numAt G i j).2 : ℂ) * ((w.im.getD j 0 : ℚ) : ℂ)) * I_sq
  rw [← hsum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [numAt, ← aeval_evalImag]
  ring

/-- **Exact gain at a witness point.** If `i ω I - A` passes `pointOk`, then it is invertible and
`‖H(i ω) v‖² = ‖χ(i ω) H(i ω) v‖² / Q(ω²)`, computed exactly over `ℚ(i)`. -/
theorem sq_norm_transferFunction_mulVec (h : G.pointOk ⟨0, none⟩ w.ω = true) :
    IsUnit ((((w.ω : ℝ) : ℂ) * I) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        G.toSystem.A.map (algebraMap ℝ ℂ)) ∧
      ‖WithLp.toLp 2 (G.toSystem.transferFunction (((w.ω : ℝ) : ℂ) * I) *ᵥ w.vec m)‖ ^ 2 =
        (w.outNormSq G : ℝ) / (Cslib.RealRoot.evalAt G.gainDen (w.ω * w.ω) : ℝ) := by
  obtain ⟨hU, -, hχQ, hW⟩ := transferFunction_mulVec_apply h
  set ω' : ℝ := (w.ω : ℝ)
  refine ⟨hU, ?_⟩
  rw [EuclideanSpace.norm_sq_eq, outNormSq, ← Fin.sum_univ_def]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hW, Complex.sq_norm, normSq_div, hχQ, normSq_add_mul_I]
  ring

/-- The denominator `Q(ω²) = |χ(i ω)|²` is positive at an accepted point. -/
private theorem evalAt_gainDen_pos {ω : ℚ} (h : G.pointOk ⟨0, none⟩ ω = true) :
    0 < Cslib.RealRoot.evalAt G.gainDen (ω * ω) := by
  simp only [RatLTI.pointOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  have h0 := G.gainDen_eq_normSq_det h.1.1 (ω : ℝ)
  rw [RatLTI.aeval_sq_ratCast] at h0
  have h1 : (0 : ℝ) ≤ (Cslib.RealRoot.evalAt G.gainDen (ω * ω) : ℚ) := h0 ▸ normSq_nonneg _
  exact lt_of_le_of_ne (by exact_mod_cast h1) (Ne.symm h.2)

/-- **An accepted witness violates the gain bound.** If the kernel accepts `w` for `G` and `γ²`,
then `i ω I - A` is invertible and `γ² ‖v‖² < ‖H(i ω) v‖²` for the witness phasor `v`. -/
theorem lt_sq_norm_transferFunction_mulVec {γsq : ℚ} (h : w.check G γsq = true) :
    IsUnit ((((w.ω : ℝ) : ℂ) * I) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        G.toSystem.A.map (algebraMap ℝ ℂ)) ∧
      (γsq : ℝ) * ‖WithLp.toLp 2 (w.vec m)‖ ^ 2 <
        ‖WithLp.toLp 2 (G.toSystem.transferFunction (((w.ω : ℝ) : ℂ) * I) *ᵥ w.vec m)‖ ^ 2 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hU, he⟩ := sq_norm_transferFunction_mulVec h.1
  refine ⟨hU, ?_⟩
  have hQ : (0 : ℝ) < (Cslib.RealRoot.evalAt G.gainDen (w.ω * w.ω) : ℚ) := by
    exact_mod_cast evalAt_gainDen_pos h.1
  have h2 : ((γsq * (Cslib.RealRoot.evalAt G.gainDen (w.ω * w.ω) * w.inNormSq m) : ℚ) : ℝ) <
      (w.outNormSq G : ℝ) := by exact_mod_cast h.2
  push_cast at h2
  rw [he, sq_norm_vec, lt_div_iff₀ hQ]
  linarith

open scoped Matrix.Norms.L2Operator in
/-- **An accepted witness refutes the operator-norm bound**: `γ² < ‖H(i ω)‖²` in the `ℓ²`
operator norm, at a frequency where `i ω I - A` is invertible. -/
theorem lt_sq_norm_transferFunction {γsq : ℚ} (h : w.check G γsq = true) :
    (γsq : ℝ) < ‖G.toSystem.transferFunction (((w.ω : ℝ) : ℂ) * I)‖ ^ 2 := by
  obtain ⟨-, hlt⟩ := lt_sq_norm_transferFunction_mulVec h
  set H := G.toSystem.transferFunction (((w.ω : ℝ) : ℂ) * I)
  have hle : ‖WithLp.toLp 2 (H *ᵥ w.vec m)‖ ≤ ‖H‖ * ‖WithLp.toLp 2 (w.vec m)‖ := by
    rw [l2_opNorm_def]
    simpa [toLpLin_apply] using
      ((toEuclideanLin (𝕜 := ℂ)).trans LinearMap.toContinuousLinearMap H).le_opNorm
        (WithLp.toLp 2 (w.vec m))
  have hv : 0 < ‖WithLp.toLp 2 (w.vec m)‖ := by
    rcases (norm_nonneg (WithLp.toLp 2 (w.vec m))).lt_or_eq with h0 | h0
    · exact h0
    · have := (norm_nonneg (WithLp.toLp 2 (H *ᵥ w.vec m))).trans hle
      rw [← h0] at hle hlt
      nlinarith [norm_nonneg (WithLp.toLp 2 (H *ᵥ w.vec m))]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [mul_pow] at h2
  exact lt_of_mul_lt_mul_right (hlt.trans_le h2) (by positivity)

/-- **An accepted witness rules out every bounded-real certificate** for the same `γ²`. -/
theorem check_eq_false {γsq : ℚ} (h : w.check G γsq = true) (c : BoundedRealCert) :
    c.check G γsq = false := by
  by_contra hc
  rw [Bool.not_eq_false] at hc
  have := c.sq_norm_transferFunction_mulVec_le hc (w.ω : ℝ) (w.vec m)
  linarith [(lt_sq_norm_transferFunction_mulVec h).2]

/-- The witness that drives input `j` alone with unit amplitude, at `ω`. -/
@[expose] def single (ω : ℚ) (j : ℕ) : GainWitness :=
  ⟨ω, (List.range (j + 1)).map fun k => if k = j then 1 else 0, []⟩

private theorem vec_single (ω : ℚ) (j : Fin m) : (single ω j).vec m = Pi.single j 1 := by
  ext k
  by_cases hk : k = j
  · subst hk; simp [single, vec, List.getD_eq_getElem?_getD]
  · have hk' : (k : ℕ) ≠ j := fun e => hk (Fin.ext e)
    by_cases hlt : (k : ℕ) < j + 1
    · simp [single, vec, List.getD_eq_getElem?_getD, hlt, hk, hk']
    · simp [single, vec, List.getD_eq_getElem?_getD, hk, List.getElem?_eq_none, not_lt.1 hlt]

/-- **SISO witnesses are multichannel witnesses.** If the upper gain verdict for the entry
`(i, j)` on a band reports `violated ω`, then the multichannel witness that drives input `j`
alone at `ω` is accepted for the same `γ²`: `‖H(i ω) eⱼ‖² ≥ |H i j (i ω)|² > γ²`. -/
theorem check_single_of_gainLeVerdict {i : Fin p} {j : Fin m} {B : FreqBand} {γsq ω : ℚ}
    (h : G.gainLeVerdict i j B γsq = .violated ω) : (single ω j).check G γsq = true := by
  obtain ⟨hp, hbad⟩ := G.pointOk_of_ofCheck h
  have hp' : G.pointOk ⟨0, none⟩ ω = true := by
    simp only [RatLTI.pointOk, FreqBand.memRat, Bool.and_eq_true, decide_eq_true_eq,
      Option.all_none, abs_nonneg, and_true] at hp ⊢
    exact ⟨hp.1.1, hp.2⟩
  have hij := (G.sq_norm_eq_sqGainAt hp i j).2.2
  have hbad' : (γsq : ℝ) < G.sqGainAt i j ω := by exact_mod_cast of_decide_eq_true hbad
  have he : ‖WithLp.toLp 2 (G.toSystem.transferFunction (((ω : ℝ) : ℂ) * I) *ᵥ
      Pi.single j 1)‖ ^ 2 = ((single ω j).outNormSq G : ℝ) /
        (Cslib.RealRoot.evalAt G.gainDen (ω * ω) : ℝ) := by
    rw [← vec_single]
    exact (sq_norm_transferFunction_mulVec (w := single ω j) hp').2
  have hv : ((single ω j).inNormSq m : ℝ) = 1 := by
    rw [← sq_norm_vec, vec_single, EuclideanSpace.norm_sq_eq]
    simp [Pi.single_apply, apply_ite (fun z : ℂ => ‖z‖ ^ 2)]
  have hcol : ‖G.toSystem.transferFunction (((ω : ℝ) : ℂ) * I) i j‖ ^ 2 ≤
      ‖WithLp.toLp 2 (G.toSystem.transferFunction (((ω : ℝ) : ℂ) * I) *ᵥ Pi.single j 1)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp, mulVec_single_one]
    exact Finset.single_le_sum (f := fun k =>
      ‖(G.toSystem.transferFunction (((ω : ℝ) : ℂ) * I))ᵀ j k‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hQ : (0 : ℝ) < (Cslib.RealRoot.evalAt G.gainDen (ω * ω) : ℚ) := by
    exact_mod_cast evalAt_gainDen_pos hp'
  have hlt := hbad'.trans_le (hij ▸ hcol)
  rw [he, lt_div_iff₀ hQ] at hlt
  have hv' : (single ω j).inNormSq m = 1 := by exact_mod_cast hv
  change (G.pointOk ⟨0, none⟩ ω && decide (γsq * (Cslib.RealRoot.evalAt G.gainDen (ω * ω) *
    (single ω j).inNormSq m) < (single ω j).outNormSq G)) = true
  rw [hp', Bool.true_and, decide_eq_true_eq, hv', mul_one]
  exact_mod_cast hlt

end GainWitness

end Cslib.LinearAlgebra
