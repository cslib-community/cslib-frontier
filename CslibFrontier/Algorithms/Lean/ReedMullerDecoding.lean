/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Languages.Probabilistic.Plurality
public import CslibFrontier.Languages.Probabilistic.SampleEach
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Matrix.Mul
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Data.MvPolynomial.AffineSubstitution
import CslibFrontier.Probability.HashFamily.Matrix
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Symmetry
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Uniform
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.ChevalleyWarning

/-!
# Decoding Reed–Muller codes by random affine substitutions

Let `f` be a word on `F ^ m` that is close to a polynomial `P` of degree at most `r` over a field
with `q` elements, and let `s = ⌈(r + 1) / (q - 1)⌉`. To find `P x`, substitute a random affine form
`A` in `s` variables with `A 0 = x`. Every nonzero point of `F ^ s` is sent to a uniform point, so
if `f` has few errors then probably `f ∘ A` and `P ∘ A` agree on all nonzero points. The values on
the nonzero points determine `P ∘ A` at zero, since `r < s * (q - 1)`. So interpolation finds `P (A
0) = P x`.

The decoder repeats this trial, takes the most frequent answer at every point `x`, and interpolates
the answers. It is a probabilistic program that draws uniform matrices. The theorems bound its
success probability. They make no claim about its running time.

## Main definitions

* `Cslib.Code.interpolateOn`: a polynomial of bounded degree with given values on a set.
* `Cslib.Code.localDimension`: the number `s` of variables.
* `Cslib.Code.localDecodeTrial`, `Cslib.Code.localDecode`: one trial, and the plurality of `k`.
* `Cslib.Code.simpleReedMullerDecode`: the decoder.
* `Cslib.Code.simpleReedMullerDecodeWithin`: the decoder, with a final test of the distance.

## Main results

* `Cslib.Code.map_uniform_affine`, `Cslib.Code.map_uniform_affine_mulVec`,
  `Cslib.Code.probability_affine_ne_eq`: a random affine form
  samples uniformly.
* `Cslib.Code.eval_zero_eq_neg_sum`, `Cslib.Code.two_le_hammingDist_eval`: polynomials of low degree
  are determined by their values off one point.
* `Cslib.Code.one_sub_le_probability_localDecodeTrial`,
  `Cslib.Code.two_thirds_le_probability_localDecodeTrial`: one trial is probably correct.
* `Cslib.Code.two_thirds_le_probability_simpleReedMullerDecode`: the decoder is probably correct.

## References

* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*][GuruswamiRudraSudan2025],
  Section 13.1
-/

@[expose] public section

namespace Cslib.Code

open Finset MvPolynomial Cslib.Probability
open Cslib.ForMathlib.MvPolynomial (affineSubst eval_affineSubst totalDegree_affineSubst_le)
open scoped Matrix

section Polynomials

variable {F : Type*} [Field F] [Fintype F] {s r : ℕ}

/-- The value at zero is minus the sum of the other values, for a polynomial in `s` variables of
degree below `s * (q - 1)` [GuruswamiRudraSudan2025, Exercise 13.7, p. 287]. -/
theorem eval_zero_eq_neg_sum [DecidableEq F] {P : MvPolynomial (Fin s) F}
    (hP : P.totalDegree < s * (Fintype.card F - 1)) :
    eval 0 P = -∑ z ∈ univ.erase (0 : Fin s → F), eval z P := by
  have h := sum_eval_eq_zero P (by rwa [Fintype.card_fin, mul_comm])
  rw [← add_sum_erase _ _ (mem_univ 0)] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Two polynomials of degree at most `r < s * (q - 1)` with different values at some point differ
in at least two points [GuruswamiRudraSudan2025, Exercise 13.4, p. 287]. The source asks only for
distinct polynomials. That is not enough when `r ≥ q`, since `X ^ q` and `X` have the same values.
-/
theorem two_le_hammingDist_eval [DecidableEq F] {P Q : MvPolynomial (Fin s) F}
    (hr : r < s * (Fintype.card F - 1)) (hP : P.totalDegree ≤ r) (hQ : Q.totalDegree ≤ r)
    (h : ∃ x, eval x P ≠ eval x Q) :
    2 ≤ hammingDist (fun x => eval x P) (fun x => eval x Q) := by
  obtain ⟨x, hx⟩ := h
  by_contra hlt
  have hcard : #{y | eval y P ≠ eval y Q} ≤ 1 := by
    rw [hammingDist] at hlt
    omega
  have hother (y : Fin s → F) (hy : y ≠ x) : eval y P = eval y Q := by
    by_contra hne
    exact hy (card_le_one.mp hcard y (by simpa using hne) x (by simpa using hx))
  have hsum := sum_eval_eq_zero (P - Q) (by
    rw [Fintype.card_fin, mul_comm]
    exact ((totalDegree_sub _ _).trans (max_le hP hQ)).trans_lt hr)
  rw [sum_eq_single_of_mem x (mem_univ x) fun y _ hy => by rw [map_sub, hother y hy, sub_self],
    map_sub, sub_eq_zero] at hsum
  exact hx hsum

omit [Fintype F] in
open Classical in
/-- A polynomial of degree at most `r` with the values of `g` on `S`, if there is one. This is the
specification of the interpolation subroutine of [GuruswamiRudraSudan2025, Algorithm 13.1.1,
p. 275]. -/
noncomputable def interpolateOn (S : Set (Fin s → F)) (r : ℕ) (g : (Fin s → F) → F) :
    Option (MvPolynomial (Fin s) F) :=
  if h : ∃ P : MvPolynomial (Fin s) F, P.totalDegree ≤ r ∧ ∀ z ∈ S, eval z P = g z then
    some h.choose
  else none

omit [Fintype F] in
theorem interpolateOn_spec {S : Set (Fin s → F)} {g : (Fin s → F) → F}
    {Q : MvPolynomial (Fin s) F} (h : interpolateOn S r g = some Q) :
    Q.totalDegree ≤ r ∧ ∀ z ∈ S, eval z Q = g z := by
  unfold interpolateOn at h
  split_ifs at h with hex
  exact Option.some_injective _ h ▸ hex.choose_spec

omit [Fintype F] in
theorem exists_interpolateOn_eq_some {S : Set (Fin s → F)} {g : (Fin s → F) → F}
    {P : MvPolynomial (Fin s) F} (hP : P.totalDegree ≤ r) (h : ∀ z ∈ S, eval z P = g z) :
    ∃ Q, interpolateOn S r g = some Q :=
  ⟨_, dite_eq_left ⟨P, hP, h⟩⟩

end Polynomials

/-! ### Random affine forms -/

section Random

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m s : ℕ}

omit [DecidableEq F] in
/-- A uniform affine form `z ↦ M z + b` sends every fixed point to a uniform point
[GuruswamiRudraSudan2025, Proposition 13.1.4(1), p. 273]. -/
theorem map_uniform_affine (z : Fin s → F) :
    (PMF.uniformOfFintype (Matrix (Fin m) (Fin s) F × (Fin m → F))).map
      (fun A => A.1 *ᵥ z + A.2) = PMF.uniformOfFintype (Fin m → F) := by
  let φ : Matrix (Fin m) (Fin s) F × (Fin m → F) →+ (Fin m → F) :=
    { toFun := fun A => A.1 *ᵥ z + A.2
      map_zero' := by simp
      map_add' := fun A B => by
        simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mulVec]
        abel }
  exact PMF.uniformOfFintype_map_addHom φ fun y => ⟨(0, y), by simp [φ]⟩

/-- Under the condition `A 0 = x`, a uniform affine form is `z ↦ M z + x` for a uniform matrix
`M`. -/
theorem map_uniform_prodMk_eq (x : Fin m → F) :
    (PMF.uniformOfFintype (Matrix (Fin m) (Fin s) F)).map (fun M => (M, x)) =
      PMF.uniformOfFinset {A : Matrix (Fin m) (Fin s) F × (Fin m → F) | A.1 *ᵥ 0 + A.2 = x}
        ⟨(0, x), by simp⟩ := by
  refine PMF.uniformOfFintype_map_eq_uniformOfFinset_of_equiv _ _ _ (fun M => by simp) ?_
  rintro ⟨M₁, b₁⟩ h₁ ⟨M₂, b₂⟩ h₂
  obtain rfl : b₁ = x := by simpa using h₁
  obtain rfl : b₂ = b₁ := by simpa using h₂
  refine ⟨Equiv.addRight (M₂ - M₁), fun M => ?_⟩
  simp only [Equiv.coe_addRight, Prod.mk.injEq, and_true]
  constructor
  · intro h
    have := congrArg (· - (M₂ - M₁)) h
    simpa using this
  · rintro rfl
    simp

omit [DecidableEq F] in
/-- A uniform affine form with `A 0 = x` sends every fixed nonzero point to a uniform point
[GuruswamiRudraSudan2025, Proposition 13.1.4(2), p. 273]. -/
theorem map_uniform_affine_mulVec {z : Fin s → F} (hz : z ≠ 0) (x : Fin m → F) :
    (PMF.uniformOfFintype (Matrix (Fin m) (Fin s) F)).map (fun M => M *ᵥ z + x) =
      PMF.uniformOfFintype (Fin m → F) := by
  have h := uniformOfFintype_map_mulVec (ι := Fin m) z hz
  rw [show (fun M : Matrix (Fin m) (Fin s) F => M *ᵥ z + x) = (· + x) ∘ (· *ᵥ z) from rfl,
    ← PMF.map_comp, h]
  exact PMF.uniformOfFintype_map_equiv (Equiv.addRight x)

/-- Two words disagree at a random image point as often as on the whole space
[GuruswamiRudraSudan2025, Proposition 13.1.4(2), p. 273]. -/
theorem probability_affine_ne_eq {z : Fin s → F} (hz : z ≠ 0) (x : Fin m → F)
    (f g : (Fin m → F) → F) :
    Pr[PMF.uniformOfFintype (Matrix (Fin m) (Fin s) F), {M | f (M *ᵥ z + x) ≠ g (M *ᵥ z + x)}] =
      hammingDist f g / Fintype.card F ^ m := by
  rw [show {M : Matrix (Fin m) (Fin s) F | f (M *ᵥ z + x) ≠ g (M *ᵥ z + x)} =
      (fun M => M *ᵥ z + x) ⁻¹' {y | f y ≠ g y} from rfl, ← PMF.toOuterMeasure_map_apply,
    map_uniform_affine_mulVec hz, PMF.toOuterMeasure_uniformOfFintype_toReal]
  simp [hammingDist]

end Random

/-! ### The decoder -/

section Decoder

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

/-- The number `s = ⌈(r + 1) / (q - 1)⌉` of variables of the affine forms. -/
def localDimension (q r : ℕ) : ℕ := (r + 1) ⌈/⌉ (q - 1)

theorem lt_localDimension_mul {q : ℕ} (hq : 1 < q) (r : ℕ) :
    r < localDimension q r * (q - 1) := by
  have h : (r + 1 : ℕ) ≤ (q - 1) • localDimension q r := le_smul_ceilDiv (by omega)
  rw [smul_eq_mul, mul_comm] at h
  exact h

/-- The answer of one trial at `x` for the matrix `M`: interpolate `f` along `z ↦ M z + x` on the
nonzero points, and evaluate at zero. The answer is `0` if interpolation fails. -/
noncomputable def localDecodeAt {s : ℕ} (r : ℕ) (f : (Fin m → F) → F) (x : Fin m → F)
    (M : Matrix (Fin m) (Fin s) F) : F :=
  ((interpolateOn {0}ᶜ r fun z => f (M *ᵥ z + x)).map (eval 0)).getD 0

omit [DecidableEq F] in
/-- If `f` agrees with `P` at the images of the nonzero points, then the trial returns `P x`. -/
theorem localDecodeAt_eq {s r : ℕ} (hr : r < s * (Fintype.card F - 1)) {f : (Fin m → F) → F}
    {P : MvPolynomial (Fin m) F} (hP : P.totalDegree ≤ r) {x : Fin m → F}
    {M : Matrix (Fin m) (Fin s) F} (h : ∀ z ≠ 0, f (M *ᵥ z + x) = eval (M *ᵥ z + x) P) :
    localDecodeAt r f x M = eval x P := by
  classical
  have hPA := (totalDegree_affineSubst_le M x P).trans hP
  obtain ⟨Q, hQ⟩ := exists_interpolateOn_eq_some (S := {0}ᶜ) (g := fun z => f (M *ᵥ z + x)) hPA
    fun z hz => by rw [eval_affineSubst, h z hz]
  obtain ⟨hdeg, hval⟩ := interpolateOn_spec hQ
  rw [localDecodeAt, hQ, Option.map_some, Option.getD_some,
    eval_zero_eq_neg_sum (hdeg.trans_lt hr)]
  rw [show eval x P = eval 0 (affineSubst M x P) by
      rw [eval_affineSubst, Matrix.mulVec_zero, zero_add],
    eval_zero_eq_neg_sum (hPA.trans_lt hr)]
  refine congrArg _ (sum_congr rfl fun z hz => ?_)
  have hz := (mem_erase.mp hz).1
  rw [hval z hz, eval_affineSubst, h z hz]

/-- One trial of the local decoder at `x`, for a uniform affine form with value `x` at zero
[GuruswamiRudraSudan2025, Algorithm 13.1.1, p. 275]. -/
noncomputable def localDecodeTrial (r : ℕ) (f : (Fin m → F) → F) (x : Fin m → F) : ProbComp F :=
  localDecodeAt r f x <$>
    ProbComp.uniform (Matrix (Fin m) (Fin (localDimension (Fintype.card F) r)) F)

/-- The most frequent answer of `k` independent trials at `x`. -/
noncomputable def localDecode (k r : ℕ) (f : (Fin m → F) → F) (x : Fin m → F) : ProbComp F :=
  ProbComp.plurality 0 <$> OracleComp.replicate k (localDecodeTrial r f x)

/-- **The simple Reed–Muller decoder** [GuruswamiRudraSudan2025, Algorithm 13.1.1, p. 275]: run the
local decoder with `k` trials at every point, and interpolate the answers. -/
noncomputable def simpleReedMullerDecode (k r : ℕ) (f : (Fin m → F) → F) :
    ProbComp (Option (MvPolynomial (Fin m) F)) :=
  interpolateOn Set.univ r <$> ProbComp.sampleEach (localDecode k r f)

/-- The simple decoder followed by a test that the output is within distance `e` of the word. The
output specification of [GuruswamiRudraSudan2025, Algorithm 13.1.1, p. 275] asks for no output when
no polynomial of degree at most `r` is within distance `e`. The printed steps do not ensure this,
and the test does. -/
noncomputable def simpleReedMullerDecodeWithin (k r e : ℕ) (f : (Fin m → F) → F) :
    ProbComp (Option (MvPolynomial (Fin m) F)) :=
  Option.filter (fun Q => decide (hammingDist f (fun x => eval x Q) ≤ e)) <$>
    simpleReedMullerDecode k r f

/-- **Success probability of one trial** for any error level `ε`: if `f` differs from `P` in at most
`ε * q ^ (m - s)` points, then the trial at `x` returns `P x` with probability at least `1 - ε`. -/
theorem one_sub_le_probability_localDecodeTrial {r : ℕ} {f : (Fin m → F) → F}
    {P : MvPolynomial (Fin m) F} (hP : P.totalDegree ≤ r) {ε : ℝ}
    (he : (hammingDist f (fun x => eval x P) : ℝ) ≤
      ε * (Fintype.card F : ℝ) ^ (m - localDimension (Fintype.card F) r)) (x : Fin m → F) :
    1 - ε ≤ (ProbComp.eval (localDecodeTrial r f x) (eval x P)).toReal := by
  set s := localDimension (Fintype.card F) r with hs
  have hr : r < s * (Fintype.card F - 1) := lt_localDimension_mul Fintype.one_lt_card r
  set e := hammingDist f fun x => eval x P with hedef
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  let μ := PMF.uniformOfFintype (Matrix (Fin m) (Fin s) F)
  have hunion : Pr[μ, {M | localDecodeAt r f x M ≠ eval x P}] ≤
      #(univ.erase (0 : Fin s → F)) * (e / (Fintype.card F : ℝ) ^ m) := by
    refine PMF.toOuterMeasure_toReal_le_card_mul μ _
      (fun z => {M | f (M *ᵥ z + x) ≠ eval (M *ᵥ z + x) P}) (fun M hM => ?_) fun z hz =>
        (probability_affine_ne_eq (mem_erase.mp hz).1 x f fun x => eval x P).le
    by_contra! h
    exact hM (localDecodeAt_eq hr hP fun z hz => not_not.mp (h z (mem_erase.mpr ⟨hz, mem_univ z⟩)))
  have hcard : (#(univ.erase (0 : Fin s → F)) : ℝ) ≤ (Fintype.card F : ℝ) ^ s := by
    have : #(univ.erase (0 : Fin s → F)) ≤ Fintype.card F ^ s := by
      refine (card_le_card (erase_subset _ _)).trans_eq ?_
      rw [card_univ, Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast this
  have hbound : Pr[μ, {M | localDecodeAt r f x M ≠ eval x P}] ≤ ε := by
    rcases le_or_gt s m with hsm | hsm
    · refine hunion.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_)
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      calc (Fintype.card F : ℝ) ^ s * e
          ≤ (Fintype.card F : ℝ) ^ s * (ε * (Fintype.card F : ℝ) ^ (m - s)) := by gcongr
        _ = ε * (Fintype.card F : ℝ) ^ m := by
          rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hsm]
    · rw [Nat.sub_eq_zero_of_le hsm.le, pow_zero, mul_one] at he
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · rw [h0, Nat.cast_zero] at hunion he
        simpa using hunion.trans (by simpa using he)
      · exact (PMF.toOuterMeasure_toReal_le_one _ _).trans
          (le_trans (by exact_mod_cast h0) he)
  have hcompl := PMF.toOuterMeasure_toReal_compl μ {M | localDecodeAt r f x M ≠ eval x P}
  have hev : (ProbComp.eval (localDecodeTrial r f x) (eval x P)).toReal =
      Pr[μ, {M | localDecodeAt r f x M ≠ eval x P}ᶜ] := by
    rw [localDecodeTrial, ProbComp.eval_map, ProbComp.eval_uniform,
      PMF.map_apply_eq_toOuterMeasure]
    refine congrArg (fun S => (μ.toOuterMeasure S).toReal) (Set.ext fun M => ?_)
    exact not_not.symm
  rw [hev, hcompl]
  linarith

/-- **One trial succeeds with probability at least `2 / 3`** [GuruswamiRudraSudan2025, Lemma 13.1.5,
p. 276], if `f` differs from `P` in at most `q ^ (m - s) / 3` points for
`s = ⌈(r + 1) / (q - 1)⌉`. -/
theorem two_thirds_le_probability_localDecodeTrial {r : ℕ} {f : (Fin m → F) → F}
    {P : MvPolynomial (Fin m) F} (hP : P.totalDegree ≤ r)
    (he : (hammingDist f (fun x => eval x P) : ℝ) ≤
      1 / 3 * (Fintype.card F : ℝ) ^ (m - localDimension (Fintype.card F) r)) (x : Fin m → F) :
    2 / 3 ≤ (ProbComp.eval (localDecodeTrial r f x) (eval x P)).toReal := by
  have := one_sub_le_probability_localDecodeTrial hP he x
  linarith

/-- **One trial at a larger error level** [GuruswamiRudraSudan2025, Exercise 13.5, p. 287]: with at
most `(1 / 2 - γ) * q ^ (m - s)` errors, a trial succeeds with probability at least `1 / 2 + γ`. -/
theorem half_add_le_probability_localDecodeTrial {r : ℕ} {f : (Fin m → F) → F}
    {P : MvPolynomial (Fin m) F} (hP : P.totalDegree ≤ r) {γ : ℝ}
    (he : (hammingDist f (fun x => eval x P) : ℝ) ≤
      (1 / 2 - γ) * (Fintype.card F : ℝ) ^ (m - localDimension (Fintype.card F) r))
    (x : Fin m → F) :
    1 / 2 + γ ≤ (ProbComp.eval (localDecodeTrial r f x) (eval x P)).toReal := by
  have := one_sub_le_probability_localDecodeTrial hP he x
  linarith

/-- The plurality of `k` trials is wrong with probability at most `exp (- k / 18)`. -/
theorem probability_localDecode_ne_le {r : ℕ} {f : (Fin m → F) → F}
    {P : MvPolynomial (Fin m) F} (hP : P.totalDegree ≤ r)
    (he : (hammingDist f (fun x => eval x P) : ℝ) ≤
      1 / 3 * (Fintype.card F : ℝ) ^ (m - localDimension (Fintype.card F) r)) (k : ℕ)
    (x : Fin m → F) :
    Pr[ProbComp.eval (localDecode k r f x), {y | y ≠ eval x P}] ≤ Real.exp (-(k / 18)) := by
  refine (ProbComp.toOuterMeasure_plurality_replicate_ne_toReal_le 0 (eval x P) k _
    (γ := 1 / 6) (by norm_num)
    (by linarith [two_thirds_le_probability_localDecodeTrial hP he x])).trans_eq ?_
  congr 1
  ring

/-- **The simple Reed–Muller decoder is correct with probability at least `2 / 3`**
[GuruswamiRudraSudan2025, Theorem 13.1.6, p. 277, correctness part]. Let `f` differ from a
polynomial `P` of degree at most `r` in at most `q ^ (m - s) / 3` points, for `s = ⌈(r + 1) / (q -
1)⌉`. With `k ≥ 18 * log (3 * q ^ m)` trials at every point, the decoder returns a polynomial of
degree at most `r` with the values of `P`. The running time in the source is not claimed. -/
theorem two_thirds_le_probability_simpleReedMullerDecode {r k : ℕ} {f : (Fin m → F) → F}
    {P : MvPolynomial (Fin m) F} (hP : P.totalDegree ≤ r)
    (he : (hammingDist f (fun x => eval x P) : ℝ) ≤
      1 / 3 * (Fintype.card F : ℝ) ^ (m - localDimension (Fintype.card F) r))
    (hk : 18 * Real.log (3 * (Fintype.card F : ℝ) ^ m) ≤ k) :
    2 / 3 ≤ Pr[ProbComp.eval (simpleReedMullerDecode k r f),
      {o | ∃ Q, o = some Q ∧ Q.totalDegree ≤ r ∧ ∀ x, eval x Q = eval x P}] := by
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hexp : Real.exp (-(k / 18)) ≤ (3 * (Fintype.card F : ℝ) ^ m)⁻¹ := by
    rw [← Real.exp_log (by positivity : 0 < 3 * (Fintype.card F : ℝ) ^ m), ← Real.exp_neg,
      Real.exp_le_exp]
    linarith
  rw [simpleReedMullerDecode, ProbComp.eval_map, PMF.toOuterMeasure_map_apply,
    ProbComp.eval_sampleEach]
  set ν := PMF.pi fun x => ProbComp.eval (localDecode k r f x)
  have hbad : Pr[ν, {g | ∃ x, g x ≠ eval x P}] ≤ 1 / 3 := by
    refine (PMF.toOuterMeasure_toReal_le_card_mul ν univ (fun x => {g | g x ≠ eval x P})
      (c := (3 * (Fintype.card F : ℝ) ^ m)⁻¹) (fun g hg => by
        obtain ⟨x, hx⟩ := hg
        exact ⟨x, mem_univ x, hx⟩)
      fun x _ => ?_).trans_eq ?_
    · rw [show {g : (Fin m → F) → F | g x ≠ eval x P} = (fun g => g x) ⁻¹' {y | y ≠ eval x P} from
        rfl, ← PMF.toOuterMeasure_map_apply, PMF.pi_map_eval]
      exact (probability_localDecode_ne_le hP he k x).trans hexp
    · rw [card_univ, Fintype.card_fun, Fintype.card_fin]
      push_cast
      field_simp
  have hcompl := PMF.toOuterMeasure_toReal_compl ν {g | ∃ x, g x ≠ eval x P}
  refine le_trans (by linarith : (2 / 3 : ℝ) ≤ Pr[ν, {g | ∃ x, g x ≠ eval x P}ᶜ])
    (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (ν.toOuterMeasure.mono fun g hg => ?_))
  have hg' (x : Fin m → F) : g x = eval x P := by
    by_contra h
    exact hg ⟨x, h⟩
  obtain ⟨Q, hQ⟩ := exists_interpolateOn_eq_some (S := Set.univ) (g := g) hP
    fun x _ => (hg' x).symm
  obtain ⟨hdeg, hval⟩ := interpolateOn_spec hQ
  exact ⟨Q, hQ, hdeg, fun x => (hval x (Set.mem_univ x)).trans (hg' x)⟩

omit [DecidableEq F] in
/-- The number of trials in `two_thirds_le_probability_simpleReedMullerDecode` is at most
`18 * m * log q + 37`, which is `O (m * log q)` for `m ≥ 1`. -/
theorem natCeil_trials_le (m : ℕ) :
    (⌈18 * Real.log (3 * (Fintype.card F : ℝ) ^ m)⌉₊ : ℝ) ≤
      18 * (m * Real.log (Fintype.card F)) + 37 := by
  have hq : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have h0 : 0 ≤ 18 * Real.log (3 * (Fintype.card F : ℝ) ^ m) := by
    refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
    nlinarith [one_le_pow₀ hq (n := m)]
  have := (Nat.ceil_lt_add_one h0).le
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this ⊢
  linarith

/-- Every output of the decoder with a final test has degree at most `r` and is within distance `e`
of the word. So there is no output when no such polynomial exists. -/
theorem of_mem_support_simpleReedMullerDecodeWithin {k r e : ℕ} {f : (Fin m → F) → F}
    {Q : MvPolynomial (Fin m) F}
    (h : some Q ∈ (ProbComp.eval (simpleReedMullerDecodeWithin k r e f)).support) :
    Q.totalDegree ≤ r ∧ hammingDist f (fun x => eval x Q) ≤ e := by
  rw [simpleReedMullerDecodeWithin, ProbComp.eval_map, PMF.mem_support_map_iff] at h
  obtain ⟨o, ho, hQ⟩ := h
  rw [Option.filter_eq_some_iff] at hQ
  obtain ⟨rfl, hdist⟩ := hQ
  rw [simpleReedMullerDecode, ProbComp.eval_map, PMF.mem_support_map_iff] at ho
  obtain ⟨g, -, hg⟩ := ho
  exact ⟨(interpolateOn_spec hg).1, by simpa using hdist⟩

/-- The final test keeps the success probability: with `e ≤ q ^ (m - s) / 3`, if some polynomial `P`
of degree at most `r` is within distance `e` of `f`, then the output has the values of `P` with
probability at least `2 / 3`. -/
theorem two_thirds_le_probability_simpleReedMullerDecodeWithin {r k e : ℕ} {f : (Fin m → F) → F}
    {P : MvPolynomial (Fin m) F} (hP : P.totalDegree ≤ r)
    (hfP : hammingDist f (fun x => eval x P) ≤ e)
    (he : (e : ℝ) ≤ 1 / 3 * (Fintype.card F : ℝ) ^ (m - localDimension (Fintype.card F) r))
    (hk : 18 * Real.log (3 * (Fintype.card F : ℝ) ^ m) ≤ k) :
    2 / 3 ≤ Pr[ProbComp.eval (simpleReedMullerDecodeWithin k r e f),
      {o | ∃ Q, o = some Q ∧ Q.totalDegree ≤ r ∧ ∀ x, eval x Q = eval x P}] := by
  refine (two_thirds_le_probability_simpleReedMullerDecode hP
    ((Nat.cast_le.mpr hfP).trans he) hk).trans ?_
  rw [simpleReedMullerDecodeWithin, ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
  refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (MeasureTheory.OuterMeasure.mono _ ?_)
  rintro _ ⟨Q, rfl, hdeg, hval⟩
  refine ⟨Q, ?_, hdeg, hval⟩
  rw [Option.filter_eq_some_iff]
  exact ⟨rfl, by simpa [hval] using hfP⟩

end Decoder

end Cslib.Code
