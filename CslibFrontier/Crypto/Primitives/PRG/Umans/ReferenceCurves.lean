/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.PRG.Umans.AugmentedLDE
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Density

import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.Code.Johnson
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Foundations.GroupTheory.Perm.Fixing
import CslibFrontier.Probability.KWiseIndependent.Concentration
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Umans reference curves and without-replacement existence (Section 6.1)

This module formalizes Section 6.1 (Claims 18-20) of Umans's optimal-seed pseudorandom generator
reconstruction [Umans2003, pp. 17-19], together with the explicit Property `(0): C₁(0) ≠ 0`
required by the base-`q` digit-jumping construction in Section 6.3 [Umans2003, p. 22].

1. **Shifted reference curves and degree bounds (`curveEval`, `shiftCurveCoordPoly`,
   `shiftCurvePoly`)**: a degree-`< r` curve `C : Fin r → E` evaluates at `b : T.Kq` via
   `∑ t, C t * (b : E) ^ t`. Substituting the `T.Kq`-coordinates of
   `α ^ i * (σ ^ ℓ) (C(X))` into `umansAugLDETuple T x j` produces the univariate polynomial
   `shiftCurvePoly T x C i ℓ j : T.Kq[X]` of degree strictly less than `r * d * h`.
2. **Johnson list-recovery bound**: via
   `Cslib.Code.card_mul_le_two_mul_of_le_card_of_card_inter_le`, over any finite field `F`, at most
   `4 * L / ρ` polynomials of degree `< D` agree with `≤ L`-sized candidate lists on at least
   `(ρ / 2) * |F|` points whenever `8 * L * D ≤ ρ ^ 2 * |F|`.
3. **Exact without-replacement `(b, v)` coupling**: sampling `(b, v)` uniformly over injections
   `b : (Fin (d + 1) × Fin r') ↪ T.Kq` and value tuples `v : (Fin (d + 1) × Fin r') → E` and
   interpolating `C₁(b(k, u)) = v(k, u)` and `C₂(b(k, u)) = scale(k) * v(k, u)` eliminates the
   distinctness and conditioning gap in [Umans2003, pp. 18-19]: each of `(b, C₁)` and `(b, C₂)` is
   an exact uniform independent product on `((Fin (d + 1) × Fin r') ↪ T.Kq) × (Fin r → E)`.
4. **Property `(0)` and Claims 18-20 (`dens_curveEval_zero_eq_zero`,
   `dens_shiftCurve_badPredict_le`, `dens_disambig_fail_le`, `GoodReferenceCurves`,
   `exists_goodReferenceCurves`)**:
   - Property `(0)` fails with exact probability `1 / q ^ d`.
   - Claim 18 applies `isKWiseIndependentHash_polynomialHash` (restricted via
     `IsKWiseIndependentHash.mono` to `2 * (r / 2)`-wise independence) and Renfei Zhou's
     variance-sensitive moment concentration `dens_abs_sum_sub_expect_le_two_pow` to bound
     predictor failure along each shifted curve by `2 * (1 / 2) ^ (r / 2)`.
   - Claims 19-20 combine `Nat.descFactorial_mul_pow_le` with permutation fiber counting and the
     `4 * L / ρ` list-recovery bound to bound disambiguation failure by
     `(4 * L / ρ) * (r * d * h / q) ^ r'` per `(i, j, ℓ)`.
   - Union-bounding all events yields `exists_goodReferenceCurves`.

## Main definitions

* `Cslib.Crypto.PRG.Umans.curveEval`: evaluation of a degree-`< r` curve `Fin r → E` on `T.Kq`.
* `Cslib.Crypto.PRG.Umans.shiftCurveCoordPoly`, `Cslib.Crypto.PRG.Umans.shiftCurvePoly`: coordinate
  and composed univariate polynomials of `V_{i, ℓ}(C)`.
* `Cslib.Crypto.PRG.Umans.agreeThresh`: integer agreement threshold `⌈(ρ / 2) * q⌉`.
* `Cslib.Crypto.PRG.Umans.lastPredictHit`, `Cslib.Crypto.PRG.Umans.coordCandSet`: last-block
  predictor hit predicate and coordinate-`j` candidate symbol set.
* `Cslib.Crypto.PRG.Umans.disambigFail`: per-triple disambiguation failure event.
* `Cslib.Crypto.PRG.Umans.GoodReferenceCurves`: named-field record packaging `C₁`, `C₂`, and the
  `(d + 1)` intersection blocks satisfying Properties `(0)`-`(3)`.

## Main results

* `Cslib.Crypto.PRG.Umans.eval_shiftCurvePoly`, `Cslib.Crypto.PRG.Umans.degree_shiftCurvePoly_lt`:
  evaluation and strict `< r * d * h` degree bound for `shiftCurvePoly`.
* `Cslib.Crypto.PRG.Umans.dens_curveEval_zero_eq_zero`: Property `(0)` failure density `1 / q ^ d`.
* `Cslib.Crypto.PRG.Umans.dens_shiftCurve_badPredict_le`: Claim 18 concentration bound.
* `Cslib.Crypto.PRG.Umans.dens_disambig_fail_le`: Claims 19-20 per-triple disambiguation bound.
* `Cslib.Crypto.PRG.Umans.exists_goodReferenceCurves`: existence of `GoodReferenceCurves` by
  union bound [Umans2003, Section 6.1, pp. 17-19].

## References

* [C. Umans, *Pseudo-random generators for all hardnesses*][Umans2003], Section 6.1, Claims 18-20
  (pp. 17-19) and Section 6.3 (p. 22) in author preprint `U02-final.ps`.
* [M. Bellare, J. Rompel, *Randomness-Efficient Oblivious Sampling*][BellareRompel1994].
* Reuses `CslibFrontier/Crypto/Primitives/PRG/Umans/AugmentedLDE.lean` and
  `CslibFrontier/Foundations/FieldTheory/Finite/SubfieldBasis.lean` (Samuel Schlesinger, and
  transitively Brandon Weeks, Nick L. Leppelmeier, Karn Seth, Jiahao Zhang, Edward Lockhart,
  lean-canny contributors, and Erik Demaine),
  `CslibFrontier/Probability/KWiseIndependent/Concentration.lean` (Renfei Zhou),
  `CslibFrontier/Foundations/Data/Nat/Choose.lean` (Samuel Schlesinger, Aviv Bar Natan),
  `CslibFrontier/Foundations/Data/MvPolynomial/Substitution.lean`,
  `CslibFrontier/Foundations/Data/Code/Johnson.lean`,
  `CslibFrontier/Foundations/GroupTheory/Perm/Fixing.lean`,
  `CslibFrontier/Probability/KWiseIndependent/Polynomial.lean`,
  `CslibFrontier/Foundations/Data/Finset/Density.lean`, and
  `CslibFrontier/Foundations/Data/Finset/Expect.lean` (Samuel Schlesinger), and
  `CslibFrontier/Foundations/Algebra/Polynomial/RootCount.lean` (Erik Demaine, Samuel Schlesinger).
-/

public section

namespace Cslib.Crypto.PRG.Umans

open Finset Fintype Polynomial
open Cslib.BitString Cslib.FieldTheory.Finite Cslib.Probability
open scoped BigOperators Nat

section CurveBasics

variable {E : Type*} [Field E] [Fintype E] {h c d : ℕ}

/-! ### 1. Degree-`< r` reference curves and shifted-curve polynomials -/

/-- Evaluate a degree-`< r` curve `C : Fin r → E` at a base-field point `b : T.Kq` using the
ascending-coefficient polynomial hash `∑ t, C t * (b : E) ^ t`. -/
def curveEval (T : SubfieldTower E h c d) {r : ℕ} (C : Fin r → E) (b : T.Kq) : E :=
  ∑ t : Fin r, C t * (b : E) ^ t.val

/-- Defining equation of `curveEval`. -/
theorem curveEval_eq (T : SubfieldTower E h c d) {r : ℕ} (C : Fin r → E) (b : T.Kq) :
    curveEval T C b = ∑ t : Fin r, C t * (b : E) ^ t.val := by
  rfl

/-- Evaluating a degree-`< r` curve at `0` recovers its constant coefficient `C 0`. -/
@[simp, scoped grind =]
theorem curveEval_zero (T : SubfieldTower E h c d) {r : ℕ} (hr : 0 < r) (C : Fin r → E) :
    curveEval T C 0 = C ⟨0, hr⟩ := by
  rw [curveEval_eq, Finset.sum_eq_single ⟨0, hr⟩]
  · simp
  · intro t _ ht
    have ht0 : t.val ≠ 0 := fun h0 => ht (Fin.ext h0)
    simp [zero_pow ht0]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Univariate coordinate polynomial `k : Fin d` of the shifted curve
`b ↦ α ^ i * (σ ^ ℓ) (C b)` over `T.Kq`. -/
noncomputable def shiftCurveCoordPoly (T : SubfieldTower E h c d) {r : ℕ} (C : Fin r → E)
    (i : ℕ) (ℓ k : Fin d) : T.Kq[X] :=
  ∑ t : Fin r, Polynomial.C (T.coord (T.alpha ^ i * (T.sigma ^ ℓ.val) (C t)) k) *
    Polynomial.X ^ t.val

/-- Defining equation of `shiftCurveCoordPoly`. -/
theorem shiftCurveCoordPoly_eq (T : SubfieldTower E h c d) {r : ℕ} (C : Fin r → E)
    (i : ℕ) (ℓ k : Fin d) :
    shiftCurveCoordPoly T C i ℓ k =
      ∑ t : Fin r, Polynomial.C (T.coord (T.alpha ^ i * (T.sigma ^ ℓ.val) (C t)) k) *
        Polynomial.X ^ t.val := by
  rfl

/-- Evaluating `shiftCurveCoordPoly T C i ℓ k` at `b : T.Kq` recovers the `k`-th `T.Kq`-coordinate
of `α ^ i * (σ ^ ℓ) (C b)`. -/
@[simp, scoped grind =]
theorem eval_shiftCurveCoordPoly (T : SubfieldTower E h c d) {r : ℕ} (C : Fin r → E)
    (i : ℕ) (ℓ k : Fin d) (b : T.Kq) :
    (shiftCurveCoordPoly T C i ℓ k).eval b =
      T.coord (T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T C b)) k := by
  unfold shiftCurveCoordPoly
  change (Polynomial.evalRingHom b) (∑ t : Fin r,
    Polynomial.C (T.coord (T.alpha ^ i * (T.sigma ^ ℓ.val) (C t)) k) * Polynomial.X ^ t.val) = _
  rw [map_sum, curveEval_eq, map_sum, Finset.mul_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hfix : (T.sigma ^ ℓ.val) ((b : E) ^ t.val) = (b : E) ^ t.val := by
    rw [map_pow]
    exact congrArg (· ^ t.val) ((T.sigma ^ ℓ.val).commutes b)
  have hsmul : T.alpha ^ i * (T.sigma ^ ℓ.val) (C t * (b : E) ^ t.val) =
      (b ^ t.val) • (T.alpha ^ i * (T.sigma ^ ℓ.val) (C t)) := by
    rw [map_mul, hfix, Algebra.smul_def]
    change _ = (b : E) ^ t.val * _
    ring
  rw [hsmul, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul]
  change (Polynomial.C (T.coord (T.alpha ^ i * (T.sigma ^ ℓ.val) (C t)) k) *
    Polynomial.X ^ t.val).eval b = _
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]

private theorem natDegree_shiftCurveCoordPoly_le (T : SubfieldTower E h c d) {r : ℕ}
    (C : Fin r → E) (i : ℕ) (ℓ k : Fin d) :
    (shiftCurveCoordPoly T C i ℓ k).natDegree ≤ r - 1 :=
  (Polynomial.natDegree_sum_le _ _).trans <| Finset.sup_le fun t _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ t.val).trans (Nat.le_sub_one_of_lt t.isLt)

/-- Univariate polynomial `V_{i, ℓ}(C, j) : T.Kq[X]` obtained by restricting coordinate `j` of the
augmented low-degree extension `umansAugLDETuple T x j` to the shifted curve
`b ↦ α ^ i * (σ ^ ℓ) (C b)`. -/
noncomputable def shiftCurvePoly (T : SubfieldTower E h c d) {n r : ℕ} (x : Fin n → Bool)
    (C : Fin r → E) (i : ℕ) (ℓ j : Fin d) : T.Kq[X] :=
  MvPolynomial.aeval (shiftCurveCoordPoly T C i ℓ) (umansAugLDETuple T x j)

/-- Defining equation of `shiftCurvePoly`. -/
theorem shiftCurvePoly_eq (T : SubfieldTower E h c d) {n r : ℕ} (x : Fin n → Bool)
    (C : Fin r → E) (i : ℕ) (ℓ j : Fin d) :
    shiftCurvePoly T x C i ℓ j =
      MvPolynomial.aeval (shiftCurveCoordPoly T C i ℓ) (umansAugLDETuple T x j) := by
  rfl

/-- Evaluating `shiftCurvePoly T x C i ℓ j` at `b : T.Kq` gives coordinate `j` of
`umansAugLDEVal T x (α ^ i * (σ ^ ℓ) (C b))`. -/
@[simp, scoped grind =]
theorem eval_shiftCurvePoly (T : SubfieldTower E h c d) {n r : ℕ} (x : Fin n → Bool)
    (C : Fin r → E) (i : ℕ) (ℓ j : Fin d) (b : T.Kq) :
    (shiftCurvePoly T x C i ℓ j).eval b =
      umansAugLDEVal T x (T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T C b)) j := by
  rw [shiftCurvePoly, umansAugLDEVal_apply, Cslib.ForMathlib.MvPolynomial.eval_polynomial_aeval]
  simp only [eval_shiftCurveCoordPoly]

/-- **Strict degree bound for `shiftCurvePoly`**: for any `0 < r`, `shiftCurvePoly T x C i ℓ j`
has degree strictly below `r * d * h`. -/
theorem degree_shiftCurvePoly_lt (T : SubfieldTower E h c d) {n r : ℕ} (hr : 0 < r)
    (x : Fin n → Bool) (C : Fin r → E) (i : ℕ) (ℓ j : Fin d) :
    (shiftCurvePoly T x C i ℓ j).degree < (r * d * h : ℕ) := by
  have hnat : (shiftCurvePoly T x C i ℓ j).natDegree < r * d * h := by
    have h1 := MvPolynomial.natDegree_aeval_le_mul
      (natDegree_shiftCurveCoordPoly_le T C i ℓ) (umansAugLDETuple T x j)
    have h2 := totalDegree_umansAugLDETuple_le T x j
    have hd : 0 < d := T.d_pos
    have hh : 1 < h := T.one_lt_h
    have h3 : d * (h - 1) * (r - 1) < r * d * h := by
      have hdh : d * (h - 1) < d * h := Nat.mul_lt_mul_of_pos_left (by omega) hd
      calc d * (h - 1) * (r - 1) ≤ d * (h - 1) * r := Nat.mul_le_mul_left _ (Nat.sub_le r 1)
        _ < d * h * r := Nat.mul_lt_mul_of_pos_right hdh hr
        _ = r * d * h := by ring
    exact lt_of_le_of_lt (h1.trans (Nat.mul_le_mul_right (r - 1) h2)) h3
  by_cases h0 : shiftCurvePoly T x C i ℓ j = 0
  · rw [h0, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · rw [Polynomial.degree_eq_natDegree h0]
    exact_mod_cast hnat

/-- Reducing shift index `i` modulo `(h ^ c) ^ d - 1` leaves `shiftCurvePoly` unchanged. -/
theorem shiftCurvePoly_mod_order (T : SubfieldTower E h c d) {n r : ℕ} (x : Fin n → Bool)
    (C : Fin r → E) (i : ℕ) (ℓ j : Fin d) :
    shiftCurvePoly T x C (i % ((h ^ c) ^ d - 1)) ℓ j = shiftCurvePoly T x C i ℓ j := by
  have hpow : T.alpha ^ (i % ((h ^ c) ^ d - 1)) = T.alpha ^ i := by
    rw [← T.orderOf_alpha, pow_mod_orderOf]
  have hcoord : shiftCurveCoordPoly T C (i % ((h ^ c) ^ d - 1)) ℓ = shiftCurveCoordPoly T C i ℓ :=
    funext fun k => by simp only [shiftCurveCoordPoly, hpow]
  rw [shiftCurvePoly, shiftCurvePoly, hcoord]

/-! ### 2. Agreement threshold and predictor hit / candidate sets -/

/-- Integer agreement threshold `⌈(ρ / 2) * q⌉` used by both Section 6.1 concentration and
Section 6.2 Reed-Solomon list recovery. -/
noncomputable def agreeThresh (ρ : ℝ) (q : ℕ) : ℕ :=
  Nat.ceil ((ρ / 2) * (q : ℝ))

/-- Defining equation of `agreeThresh`. -/
theorem agreeThresh_eq (ρ : ℝ) (q : ℕ) : agreeThresh ρ q = Nat.ceil ((ρ / 2) * (q : ℝ)) := by
  rfl

/-- `(ρ / 2) * q ≤ agreeThresh ρ q`. -/
theorem le_agreeThresh (ρ : ℝ) (q : ℕ) : (ρ / 2) * (q : ℝ) ≤ (agreeThresh ρ q : ℝ) :=
  Nat.le_ceil _

/-- `agreeThresh ρ q ≤ k` whenever `(ρ / 2) * q ≤ k`. -/
theorem agreeThresh_le_of_le {ρ : ℝ} {q k : ℕ} (h : (ρ / 2) * (q : ℝ) ≤ (k : ℝ)) :
    agreeThresh ρ q ≤ k :=
  Nat.ceil_le.mpr h

/-- Last-element predictor hit event on seed `y : E` for `umansQaryPRGBits`. -/
def lastPredictHit (T : SubfieldTower E h c d) {kbar n m L : ℕ}
    (enc : (Fin d → T.Kq) ≃ BitString kbar) (x : Fin n → Bool) (hm : 1 ≤ m)
    (g : BitString ((m - 1) * kbar) → BitString (L * kbar)) (y : E) : Prop :=
  ∃ ℓ : Fin L,
    block (g (qaryPrefix (umansQaryPRGBits T enc x m) ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ y)) ℓ =
      umansQaryPRGBits T enc x m y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩

/-- Defining equivalence of `lastPredictHit`. -/
theorem lastPredictHit_iff (T : SubfieldTower E h c d) {kbar n m L : ℕ}
    (enc : (Fin d → T.Kq) ≃ BitString kbar) (x : Fin n → Bool) (hm : 1 ≤ m)
    (g : BitString ((m - 1) * kbar) → BitString (L * kbar)) (y : E) :
    lastPredictHit T enc x hm g y ↔
      ∃ ℓ : Fin L,
        block (g (qaryPrefix (umansQaryPRGBits T enc x m) ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ y))
          ℓ = umansQaryPRGBits T enc x m y ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
  rfl

noncomputable instance (T : SubfieldTower E h c d) {kbar n m L : ℕ}
    (enc : (Fin d → T.Kq) ≃ BitString kbar) (x : Fin n → Bool) (hm : 1 ≤ m)
    (g : BitString ((m - 1) * kbar) → BitString (L * kbar)) (y : E) :
    Decidable (lastPredictHit T enc x hm g y) :=
  decidable_of_iff _ (lastPredictHit_iff T enc x hm g y).symm

/-- Coordinate-`j` candidate symbol set in `T.Kq` produced by predictor `g` on the prefix at seed
`y : E`. -/
noncomputable def coordCandSet (T : SubfieldTower E h c d) [DecidableEq T.Kq] {kbar n m L : ℕ}
    (enc : (Fin d → T.Kq) ≃ BitString kbar) (x : Fin n → Bool) (hm : 1 ≤ m)
    (g : BitString ((m - 1) * kbar) → BitString (L * kbar)) (y : E) (j : Fin d) : Finset T.Kq :=
  Finset.univ.image fun ℓ : Fin L =>
    enc.symm (block (g (qaryPrefix (umansQaryPRGBits T enc x m)
      ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ y)) ℓ) j

/-- Membership characterization of `coordCandSet`. -/
theorem mem_coordCandSet_iff (T : SubfieldTower E h c d) [DecidableEq T.Kq] {kbar n m L : ℕ}
    (enc : (Fin d → T.Kq) ≃ BitString kbar) (x : Fin n → Bool) (hm : 1 ≤ m)
    (g : BitString ((m - 1) * kbar) → BitString (L * kbar)) (y : E) (j : Fin d) (a : T.Kq) :
    a ∈ coordCandSet T enc x hm g y j ↔
      ∃ ℓ : Fin L,
        enc.symm (block (g (qaryPrefix (umansQaryPRGBits T enc x m)
          ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ y)) ℓ) j = a := by
  simp [coordCandSet]

/-- Each `coordCandSet` contains at most `L` symbols. -/
theorem card_coordCandSet_le (T : SubfieldTower E h c d) [DecidableEq T.Kq] {kbar n m L : ℕ}
    (enc : (Fin d → T.Kq) ≃ BitString kbar) (x : Fin n → Bool) (hm : 1 ≤ m)
    (g : BitString ((m - 1) * kbar) → BitString (L * kbar)) (y : E) (j : Fin d) :
    #(coordCandSet T enc x hm g y j) ≤ L :=
  (Finset.card_image_le).trans_eq (by simp)

/-- Whenever `lastPredictHit` holds at `y`, every coordinate `j` of
`umansAugLDEVal T x (α ^ m * y)` lies in `coordCandSet`. -/
theorem eval_mem_coordCandSet_of_lastPredictHit (T : SubfieldTower E h c d) [DecidableEq T.Kq]
    {kbar n m L : ℕ} (enc : (Fin d → T.Kq) ≃ BitString kbar) (x : Fin n → Bool) (hm : 1 ≤ m)
    (g : BitString ((m - 1) * kbar) → BitString (L * kbar)) {y : E}
    (hy : lastPredictHit T enc x hm g y) (j : Fin d) :
    umansAugLDEVal T x (T.alpha ^ m * y) j ∈ coordCandSet T enc x hm g y j := by
  rw [mem_coordCandSet_iff]
  obtain ⟨ℓ, hℓ⟩ := hy
  refine ⟨ℓ, ?_⟩
  rw [hℓ, umansQaryPRGBits_apply, Equiv.symm_apply_apply]
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
  simp [hm1]

end CurveBasics

/-! ### 3. Johnson list-recovery cardinality bound (`≤ 4 * L / ρ`) -/

section ListRecoveryBound

private theorem card_listRecover_mul_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {D L A : ℕ} (cand : F → Finset F) (hcand : ∀ b, #(cand b) ≤ L)
    (S : Finset F[X]) (hdeg : ∀ P ∈ S, P.degree < (D : ℕ))
    (hagree : ∀ P ∈ S, A ≤ #{b : F | P.eval b ∈ cand b})
    (hcond : 2 * Fintype.card F * L * D ≤ A ^ 2) :
    #S * A ≤ 2 * Fintype.card F * L := by
  let agree (P : F[X]) : Finset (Σ b : F, cand b) :=
    Finset.univ.filter fun p => P.eval p.1 = p.2.val
  have hι : Fintype.card (Σ b : F, cand b) ≤ Fintype.card F * L := by
    simp only [Fintype.card_sigma, Fintype.card_coe]
    exact (Finset.sum_le_card_nsmul _ _ L fun b _ => hcand b).trans_eq (by simp)
  have hinj (P : F[X]) : Set.InjOn (fun p : Σ b : F, cand b => p.1) (agree P) := by
    rintro ⟨b, y₁, _⟩ hp ⟨_, y₂, _⟩ hq rfl
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext
      ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)))
  have ha : ∀ P ∈ S, A ≤ #(agree P) := fun P hP => (hagree P hP).trans_eq <|
    (Finset.card_bij (fun p _ => p.1)
      (fun p hp => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2 ▸ p.2.property⟩)
      (fun p hp q hq h => hinj P hp hq h)
      (fun b hb => ⟨⟨b, P.eval b, (Finset.mem_filter.mp hb).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)).symm
  have ht : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → #(agree P ∩ agree Q) ≤ D := fun P hP Q hQ hne =>
    (Finset.card_le_card_of_injOn (fun p => p.1) (fun p hp => by
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hp
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Polynomial.eval_sub, (Finset.mem_filter.mp h1).2,
          (Finset.mem_filter.mp h2).2, sub_self]⟩))
      ((hinj P).mono Finset.inter_subset_left)).trans <|
      (Polynomial.card_filter_eval_eq_zero_le (sub_ne_zero.mpr hne) Finset.univ).trans <|
        (Polynomial.natDegree_sub_le P Q).trans <| max_le
          (Polynomial.natDegree_le_of_degree_le (hdeg P hP).le)
          (Polynomial.natDegree_le_of_degree_le (hdeg Q hQ).le)
  exact (Cslib.Code.card_mul_le_two_mul_of_le_card_of_card_inter_le S agree ha ht
    (((Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 hι)).trans_eq (by ring)).trans hcond)).trans
    ((Nat.mul_le_mul_left 2 hι).trans_eq (Nat.mul_assoc 2 _ L).symm)

private theorem card_listRecover_le_four_mul_div {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {D L A : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hA : (ρ / 2) * (Fintype.card F : ℝ) ≤ (A : ℝ))
    (cand : F → Finset F) (hcand : ∀ b, #(cand b) ≤ L)
    (S : Finset F[X]) (hdeg : ∀ P ∈ S, P.degree < (D : ℕ))
    (hagree : ∀ P ∈ S, A ≤ #{b : F | P.eval b ∈ cand b})
    (hcond : 8 * (L : ℝ) * (D : ℝ) ≤ ρ ^ 2 * (Fintype.card F : ℝ)) :
    (#S : ℝ) ≤ 4 * (L : ℝ) / ρ := by
  have hFpos : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  have hcond_nat : 2 * Fintype.card F * L * D ≤ A ^ 2 := by
    have h1 : (ρ / 2 * (Fintype.card F : ℝ)) ^ 2 ≤ (A : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hA 2
    exact_mod_cast (by nlinarith : 2 * (Fintype.card F : ℝ) * (L : ℝ) * (D : ℝ) ≤ (A : ℝ) ^ 2)
  have hmul : (#S : ℝ) * (A : ℝ) ≤ 2 * (Fintype.card F : ℝ) * (L : ℝ) := by
    exact_mod_cast card_listRecover_mul_le cand hcand S hdeg hagree hcond_nat
  rw [le_div_iff₀ hρ]
  nlinarith [mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg #S)]

end ListRecoveryBound

/-! ### 4. Exact without-replacement slice bound -/

section WithoutReplacement

private theorem dens_embedding_slice_subset_le {K : Type*} [Fintype K] [DecidableEq K]
    {d r' : ℕ} (hr : (d + 1) * r' ≤ Fintype.card K) (k : Fin (d + 1)) (Z : Finset K) :
    (dens (Finset.univ.filter fun b : (Fin (d + 1) × Fin r') ↪ K =>
        ∀ u : Fin r', b (k, u) ∈ Z) : ℝ) ≤
      ((#Z : ℝ) / (Fintype.card K : ℝ)) ^ r' := by
  classical
  rcases Nat.eq_zero_or_pos r' with rfl | hr'
  · exact (by exact_mod_cast Finset.dens_le_one : _ ≤ (1 : ℝ)).trans_eq (pow_zero _).symm
  set q := Fintype.card K
  have hq_pos : 0 < q := lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos d) hr') hr
  have hdom : Fintype.card (Fin (d + 1) × Fin r') = (d + 1) * r' := by simp [Fintype.card_prod]
  obtain ⟨e₀⟩ := Function.Embedding.nonempty_of_card_le (hdom.le.trans hr)
  let S := Finset.univ.filter fun b : (Fin (d + 1) × Fin r') ↪ K => ∀ u : Fin r', b (k, u) ∈ Z
  let A := Finset.univ.image fun u : Fin r' => e₀ (k, u)
  have hA : #A = r' := by
    rw [Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.snd (e₀.injective h),
      Finset.card_univ, Fintype.card_fin]
  have hcount : #S * (q - (d + 1) * r')! = (#Z).descFactorial r' * (q - r')! := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun π : Equiv.Perm K => e₀.trans π.toEmbedding)
      (s := Finset.univ.filter fun π : Equiv.Perm K => ∀ x ∈ A, π x ∈ Z) (t := S) fun π hπ =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u =>
          (Finset.mem_filter.mp hπ).2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))⟩
    rw [Equiv.Perm.card_filter_forall_mem_eq, hA] at hfib
    rw [show (#Z).descFactorial r' * (q - r')! = _ from hfib,
      Finset.sum_congr rfl fun b hb => ?_, Finset.sum_const, smul_eq_mul]
    rw [← hdom, ← Equiv.Perm.card_filter_forall_embedding_eq e₀ b]
    refine congrArg Finset.card <| Finset.ext fun π => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.ext_iff,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
      exact ⟨fun h => h.2, fun h => ⟨fun x hx => by
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
        exact (h (k, u)).symm ▸ (Finset.mem_filter.mp hb).2 u, h⟩⟩
  have hfac (m : ℕ) (hm : m ≤ q) : q.descFactorial m * (q - m)! = q ! := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm m !,
      Nat.choose_mul_factorial_mul_factorial hm]
  have hmul : #S * q ^ r' ≤ (#Z) ^ r' * Fintype.card ((Fin (d + 1) × Fin r') ↪ K) :=
    Nat.le_of_mul_le_mul_right (c := (q - (d + 1) * r')!) (by
      calc #S * q ^ r' * (q - (d + 1) * r')!
          = (#Z).descFactorial r' * q ^ r' * (q - r')! := by
            rw [mul_right_comm, hcount]
            ring
        _ ≤ (#Z) ^ r' * q.descFactorial r' * (q - r')! :=
            Nat.mul_le_mul_right _ (Nat.descFactorial_mul_pow_le (Finset.card_le_univ Z) r')
        _ = (#Z) ^ r' * Fintype.card ((Fin (d + 1) × Fin r') ↪ K) * (q - (d + 1) * r')! := by
            rw [mul_assoc, hfac r' ((Nat.le_mul_of_pos_left r' (Nat.succ_pos d)).trans hr),
              ← hfac _ hr, Fintype.card_embedding_eq, hdom]
            ring) (Nat.factorial_pos _)
  rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
    div_pow, div_le_div_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨e₀⟩)) (by positivity)]
  exact_mod_cast hmul

end WithoutReplacement

/-! ### 5. Exact `(b, v)` curve coupling, Property `(0)`, and Claims 18-20 -/

section ReferenceCurveExistence

variable {E : Type*} [Field E] [Fintype E] {h c d : ℕ}

private theorem bijective_curveEval (T : SubfieldTower E h c d) {ι : Type*} [Fintype ι]
    {r : ℕ} (hcard : Fintype.card ι = r) (b : ι ↪ T.Kq) :
    Function.Bijective (fun (C : Fin r → E) (p : ι) => curveEval T C (b p)) := by
  classical
  rw [Fintype.bijective_iff_surjective_and_card, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, hcard]
  refine ⟨fun y => ?_, rfl⟩
  have hh := (isKWiseIndependentHash_polynomialHash (F := E) r).comp
    (Subtype.val_injective.comp b.injective)
  have hne : (Finset.univ.filter fun C : Fin r → E =>
      Finset.univ.restrict (fun p : ι => polynomialHash C ((Subtype.val ∘ b) p)) =
        fun p => y p.val).Nonempty :=
    Finset.dens_ne_zero.mp <| by
      rw [hh.dens_filter_restrict_eq (T := Finset.univ) (by rw [Finset.card_univ, hcard])
        (fun p => y p.val)]
      positivity
  obtain ⟨C, hC⟩ := hne
  exact ⟨C, funext fun p => congrFun (Finset.mem_filter.mp hC).2 ⟨p, Finset.mem_univ p⟩⟩

private noncomputable def curveEvalEquiv (T : SubfieldTower E h c d) {ι : Type*} [Fintype ι]
    {r : ℕ} (hcard : Fintype.card ι = r) (b : ι ↪ T.Kq) :
    (Fin r → E) ≃ (ι → E) :=
  Equiv.ofBijective (fun C p => curveEval T C (b p)) (bijective_curveEval T hcard b)

private theorem curveEvalEquiv_apply (T : SubfieldTower E h c d) {ι : Type*} [Fintype ι]
    {r : ℕ} (hcard : Fintype.card ι = r) (b : ι ↪ T.Kq) (C : Fin r → E) (p : ι) :
    curveEvalEquiv T hcard b C p = curveEval T C (b p) := by
  rw [curveEvalEquiv, Equiv.ofBijective_apply]

private noncomputable def blockScale (T : SubfieldTower E h c d) (k : Fin (d + 1)) : E :=
  if hk : k.val < d then T.sigmaInvPow ⟨k.val, hk⟩ T.alpha else 1

private theorem blockScale_ne_zero (T : SubfieldTower E h c d) (k : Fin (d + 1)) :
    blockScale T k ≠ 0 := by
  unfold blockScale
  split_ifs with hk
  · exact (map_ne_zero_iff _ (T.sigmaInvPow ⟨k.val, hk⟩).injective).mpr T.alpha_ne_zero
  · exact one_ne_zero

private noncomputable def curveCouplingEquiv (T : SubfieldTower E h c d) (r' : ℕ)
    (scale : Fin (d + 1) → E) (hscale : ∀ k, scale k ≠ 0) :
    (((Fin (d + 1) × Fin r') ↪ T.Kq) × ((Fin (d + 1) × Fin r') → E)) ≃
      (((Fin (d + 1) × Fin r') ↪ T.Kq) × (Fin ((d + 1) * r') → E)) :=
  (Equiv.sigmaEquivProd _ _).symm.trans <|
    (Equiv.sigmaCongrRight fun b =>
      (Equiv.piCongrRight fun p => Equiv.mulLeft₀ (scale p.1) (hscale p.1)).trans
      (curveEvalEquiv T (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
        b).symm).trans (Equiv.sigmaEquivProd _ _)

private theorem curveEval_curveCouplingEquiv (T : SubfieldTower E h c d) (r' : ℕ)
    (scale : Fin (d + 1) → E) (hscale : ∀ k, scale k ≠ 0)
    (ω : ((Fin (d + 1) × Fin r') ↪ T.Kq) × ((Fin (d + 1) × Fin r') → E))
    (p : Fin (d + 1) × Fin r') :
    curveEval T (curveCouplingEquiv T r' scale hscale ω).2 (ω.1 p) = scale p.1 * ω.2 p := by
  have hcard : Fintype.card (Fin (d + 1) × Fin r') = (d + 1) * r' := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [← curveEvalEquiv_apply T hcard ω.1]
  exact congrFun ((curveEvalEquiv T hcard ω.1).apply_symm_apply
    (fun q => scale q.1 * ω.2 q)) p

private theorem sigma_pow_sigmaInvPow (T : SubfieldTower E h c d) (ℓ : Fin d) (y : E) :
    (T.sigma ^ ℓ.val) (T.sigmaInvPow ℓ y) = y := by
  rw [T.sigmaInvPow_apply, T.sigma_pow_apply, ← pow_mul, ← pow_add, ← T.sigma_pow_apply,
    T.sigma_pow_mod_d, show ((d - ℓ.val) % d + ℓ.val) % d = 0 from by
      rcases Nat.eq_zero_or_pos ℓ.val with h0 | hpos
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (by omega : d - ℓ.val < d), Nat.sub_add_cancel ℓ.isLt.le,
          Nat.mod_self],
    pow_zero, AlgEquiv.one_apply]

/-- **Property `(0)` failure density**: for a uniformly random degree-`< r` curve `C : Fin r → E`
with `1 ≤ r`, `C(0) = 0` holds with exact density `1 / ((h ^ c) ^ d)`. -/
theorem dens_curveEval_zero_eq_zero (T : SubfieldTower E h c d) [DecidableEq E] {r : ℕ}
    (hr : 0 < r) :
    (dens (Finset.univ.filter fun C : Fin r → E => curveEval T C 0 = 0) : ℝ) =
      1 / ((h ^ c : ℝ) ^ d) := by
  have hset : (Finset.univ.filter fun C : Fin r → E => curveEval T C 0 = 0) =
      Finset.univ.filter fun C : Fin r → E => C ⟨0, hr⟩ = 0 := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, curveEval_zero T hr C]
  rw [hset]
  let e : (Fin r → E) ≃ E × ({t : Fin r // t ≠ ⟨0, hr⟩} → E) :=
    (Equiv.piEquivPiSubtypeProd (fun t : Fin r => t = ⟨0, hr⟩) (fun _ => E)).trans
      (Equiv.prodCongr (Equiv.funUnique _ E) (Equiv.refl _))
  have hdens := Fintype.dens_filter_comp_equiv e.symm (fun C : Fin r → E => C ⟨0, hr⟩ = 0)
  have hfilter :
      (Finset.univ.filter fun p : E × ({t : Fin r // t ≠ ⟨0, hr⟩} → E) => e.symm p ⟨0, hr⟩ = 0) =
        ({0} : Finset E) ×ˢ (Finset.univ : Finset ({t : Fin r // t ≠ ⟨0, hr⟩} → E)) := by
    ext ⟨a, rest⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton, and_true, e]
    simp [Equiv.piEquivPiSubtypeProd]
  rw [← hdens, hfilter, Finset.dens_eq_card_div_card, Finset.card_product, Finset.card_singleton,
    Finset.card_univ, one_mul, Fintype.card_prod, Nat.cast_mul,
    div_mul_cancel_right₀ (by exact_mod_cast Fintype.card_ne_zero :
      (Fintype.card ({t : Fin r // t ≠ ⟨0, hr⟩} → E) : ℚ≥0) ≠ 0), T.card_E]
  simp [one_div]

/-- **Umans Claim 18** [Umans2003, p. 18]: for any fixed shift `(i, ℓ)`, a uniformly random
degree-`< r` curve (`12 * r ≤ ρ * q`) fails to achieve at least `agreeThresh ρ q` predictor hits
along `b ↦ α ^ i * (σ ^ ℓ) (C b)` with density at most `2 * (1 / 2) ^ (r / 2)`. -/
theorem dens_shiftCurve_badPredict_le (T : SubfieldTower E h c d) [Fintype T.Kq]
    {kbar n m L r : ℕ} {ρ : ℝ} (enc : (Fin d → T.Kq) ≃ BitString kbar) (x : Fin n → Bool)
    (hm : 1 ≤ m) (g : BitString ((m - 1) * kbar) → BitString (L * kbar))
    (hprob : ρ ≤ qaryPredictProb (umansQaryPRGBits T enc x m)
      ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ g)
    (h12 : 12 * (r : ℝ) ≤ ρ * (h ^ c : ℝ))
    (i : ℕ) (ℓ : Fin d) :
    (dens (Finset.univ.filter fun C : Fin r → E => ¬ (agreeThresh ρ (h ^ c) ≤
        #(Finset.univ.filter fun b : T.Kq => lastPredictHit T enc x hm g
          (T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T C b))))) : ℝ) ≤
      2 * ((1 : ℝ) / 2) ^ (r / 2) := by
  classical
  rcases Nat.eq_zero_or_pos (r / 2) with hr0 | hr_half_pos
  · rw [hr0, pow_zero, mul_one]
    exact (by exact_mod_cast Finset.dens_le_one : _ ≤ (1 : ℝ)).trans (by norm_num)
  have hq : Fintype.card T.Kq = h ^ c := by rw [← Nat.card_eq_fintype_card, T.card_Kq]
  let eShift : E ≃ E :=
    (T.sigma ^ ℓ.val).toEquiv.trans (Equiv.mulLeft₀ (T.alpha ^ i) (pow_ne_zero i T.alpha_ne_zero))
  have hh : IsKWiseIndependentHash (2 * (r / 2))
      (fun (C : Fin r → E) (b : T.Kq) => T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T C b)) :=
    (((isKWiseIndependentHash_polynomialHash (F := E) r).comp
      (algebraMap T.Kq E).injective).map_equiv eShift).mono (Nat.mul_div_le r 2)
  let score : T.Kq → E → ℝ := fun _ y => if lastPredictHit T enc x hm g y then 1 else 0
  have hexp_one : ∀ b : T.Kq, 𝔼 y : E, score b y =
      qaryPredictProb (umansQaryPRGBits T enc x m) ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ g := by
    intro _
    simp only [score, Fintype.expect_eq_sum_div_card, Finset.sum_boole, qaryPredictProb_eq]
    congr 2
  set p := qaryPredictProb (umansQaryPRGBits T enc x m) ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ g
  set μ : ℝ := (h ^ c : ℝ) * p
  have hmean : ∑ b : T.Kq, 𝔼 y : E, score b y = μ := by
    simp only [hexp_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hq, Nat.cast_pow, μ]
  have hq_pos : (0 : ℝ) < (h ^ c : ℝ) := by exact_mod_cast lt_trans Nat.zero_lt_one T.one_lt_q
  have hρ : 0 < ρ := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega : 0 < r)
    nlinarith
  have hμ_ge : (h ^ c : ℝ) * ρ ≤ μ := mul_le_mul_of_nonneg_left hprob hq_pos.le
  have h6 : 6 * ((r / 2 : ℕ) : ℝ) * μ ≤ ((1 / 2 : ℝ) * μ) ^ 2 := by
    have hr_half : 2 * ((r / 2 : ℕ) : ℝ) ≤ (r : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        (Nat.cast_le (α := ℝ)).mpr (Nat.mul_div_le r 2)
    nlinarith
  have hconc := dens_abs_sum_sub_expect_le_two_pow hr_half_pos hh Finset.univ score
    (fun _ _ y => by
      dsimp only [score]
      split_ifs <;> norm_num)
    hmean.le (by nlinarith) (by linarith) h6
  refine le_trans ?_ hconc
  exact NNRat.cast_le.mpr <| Finset.dens_le_dens fun C hC => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
    have hlt : (#(Finset.univ.filter fun b : T.Kq => lastPredictHit T enc x hm g
        (T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T C b))) : ℝ) < (ρ / 2) * (h ^ c : ℝ) := by
      by_contra hge
      push Not at hge
      exact hC (agreeThresh_le_of_le (by simpa only [Nat.cast_pow] using hge))
    have hsum_eq : ∑ b : T.Kq, score b (T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T C b)) =
        (#(Finset.univ.filter fun b : T.Kq => lastPredictHit T enc x hm g
          (T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T C b))) : ℝ) := by
      simp [score, Finset.sum_boole]
    rw [Finset.sum_sub_distrib, hsum_eq, hmean, abs_sub_comm]
    exact (by linarith : (1 / 2 : ℝ) * μ ≤ _).trans (le_abs_self _)

private noncomputable def boundedDegreePolys (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (D : ℕ) : Finset K[X] :=
  Finset.univ.image fun c : Fin D → K => ((Polynomial.degreeLTEquiv K D).symm c).val

private theorem mem_boundedDegreePolys_iff {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {D : ℕ} (P : K[X]) : P ∈ boundedDegreePolys K D ↔ P.degree < (D : ℕ) := by
  refine ⟨fun hP => ?_, fun hdeg => Finset.mem_image.mpr
    ⟨Polynomial.degreeLTEquiv K D ⟨P, Polynomial.mem_degreeLT.mpr hdeg⟩, Finset.mem_univ _,
      congrArg Subtype.val ((Polynomial.degreeLTEquiv K D).symm_apply_apply _)⟩⟩
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hP
  exact Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv K D).symm c).property

/-- Disambiguation failure event at `(k, i, ℓ, j)` for sample `(b, C)`: some degree-`< r * d * h`
polynomial distinct from `shiftCurvePoly T x C (i + m) ℓ j` matches `coordCandSet` on at least
`agreeThresh ρ (h ^ c)` points and agrees with `shiftCurvePoly` on block `k`. -/
@[expose] def disambigFail (T : SubfieldTower E h c d) [Fintype T.Kq] [DecidableEq T.Kq]
    {kbar n m L : ℕ} (enc : (Fin d → T.Kq) ≃ BitString kbar) (x : Fin n → Bool) (hm : 1 ≤ m)
    (g : BitString ((m - 1) * kbar) → BitString (L * kbar)) (ρ : ℝ) (r' : ℕ)
    (k : Fin (d + 1)) (i : ℕ) (ℓ j : Fin d)
    (p : ((Fin (d + 1) × Fin r') ↪ T.Kq) × (Fin ((d + 1) * r') → E)) : Prop :=
  ∃ P : T.Kq[X], P.degree < ((d + 1) * r' * d * h : ℕ) ∧
    P ≠ shiftCurvePoly T x p.2 (i + m) ℓ j ∧
    agreeThresh ρ (h ^ c) ≤ #(Finset.univ.filter fun b : T.Kq => P.eval b ∈
      coordCandSet T enc x hm g (T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T p.2 b)) j) ∧
    ∀ u : Fin r', P.eval (p.1 (k, u)) =
      (shiftCurvePoly T x p.2 (i + m) ℓ j).eval (p.1 (k, u))

/-- **Claims 19 & 20 per-triple disambiguation failure bound** [Umans2003, pp. 18-19]: for fixed
`(k, i, ℓ, j)` and uniform independent `(b, C)`, the probability that `disambigFail` occurs is at
most `(4 * L / ρ) * (r * d * h / q) ^ r'`. -/
theorem dens_disambig_fail_le (T : SubfieldTower E h c d) [Fintype T.Kq] [DecidableEq T.Kq]
    {kbar n m L r' : ℕ} {ρ : ℝ} (enc : (Fin d → T.Kq) ≃ BitString kbar) (x : Fin n → Bool)
    (hm : 1 ≤ m) (g : BitString ((m - 1) * kbar) → BitString (L * kbar))
    (hρ : 0 < ρ) (hr_le : (d + 1) * r' ≤ h ^ c)
    (h8 : 8 * (L : ℝ) * (((d + 1) * r' * d * h : ℕ) : ℝ) ≤ ρ ^ 2 * (h ^ c : ℝ))
    (k : Fin (d + 1)) (i : ℕ) (ℓ j : Fin d)
    [DecidablePred (disambigFail T enc x hm g ρ r' k i ℓ j)] :
    (dens (Finset.univ.filter (disambigFail T enc x hm g ρ r' k i ℓ j)) : ℝ) ≤
      (4 * (L : ℝ) / ρ) * ((((d + 1) * r' * d * h : ℕ) : ℝ) / (h ^ c : ℝ)) ^ r' := by
  classical
  set q := h ^ c
  set r := (d + 1) * r'
  set D := r * d * h
  have hq : Fintype.card T.Kq = q := by rw [← Nat.card_eq_fintype_card, T.card_Kq]
  let bad := disambigFail T enc x hm g ρ r' k i ℓ j
  rw [show Finset.univ.filter (disambigFail T enc x hm g ρ r' k i ℓ j) =
      Finset.univ.filter bad from Finset.filter_congr_decidable ..,
    ← Fintype.expect_boole (𝕜 := ℝ), Fintype.expect_prod_type, Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun C _ => ?_
  rw [Fintype.expect_boole (𝕜 := ℝ)]
  let S : Finset T.Kq[X] := (boundedDegreePolys T.Kq D).filter fun P =>
    P ≠ shiftCurvePoly T x C (i + m) ℓ j ∧
    agreeThresh ρ q ≤ #(Finset.univ.filter fun b : T.Kq => P.eval b ∈
      coordCandSet T enc x hm g (T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T C b)) j)
  have hS_deg : ∀ P ∈ S, P.degree < (D : ℕ) :=
    fun P hP => (mem_boundedDegreePolys_iff P).mp (Finset.mem_filter.mp hP).1
  have hcover : (Finset.univ.filter fun b : (Fin (d + 1) × Fin r') ↪ T.Kq => bad (b, C)) ⊆
      S.biUnion fun P => Finset.univ.filter fun b : (Fin (d + 1) × Fin r') ↪ T.Kq =>
        ∀ u : Fin r', b (k, u) ∈ Finset.univ.filter fun z : T.Kq =>
          P.eval z = (shiftCurvePoly T x C (i + m) ℓ j).eval z := fun b hb => by
    obtain ⟨P, hPdeg, hPne, hPag, hPeq⟩ := (Finset.mem_filter.mp hb).2
    exact Finset.mem_biUnion.mpr ⟨P, Finset.mem_filter.mpr
      ⟨(mem_boundedDegreePolys_iff P).mpr hPdeg, hPne, hPag⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPeq u⟩⟩⟩
  refine le_trans (b := ∑ _P ∈ S, ((D : ℝ) / (q : ℝ)) ^ r')
    ((NNRat.cast_le.mpr ((Finset.dens_le_dens hcover).trans Finset.dens_biUnion_le)).trans ?_)
    (by
      rw [Finset.sum_const, nsmul_eq_mul, show (q : ℝ) = (h ^ c : ℝ) by simp [q]]
      refine mul_le_mul_of_nonneg_right (card_listRecover_le_four_mul_div hρ
        (hq.symm ▸ le_agreeThresh ρ q) _ (fun _ => card_coordCandSet_le T enc x hm g _ j)
        S hS_deg (fun P hP => (Finset.mem_filter.mp hP).2.2)
        (hq.symm ▸ (Nat.cast_pow (α := ℝ) h c).symm ▸ h8)) (by positivity))
  refine (map_sum (NNRat.castHom ℝ) _ S).trans_le <|
    Finset.sum_le_sum fun P hP => (dens_embedding_slice_subset_le (hq ▸ hr_le) k _).trans ?_
  by_cases hr' : r' = 0
  · simp [hr']
  have hZ_le : #(Finset.univ.filter fun z : T.Kq =>
      P.eval z = (shiftCurvePoly T x C (i + m) ℓ j).eval z) ≤ D := by
    have hnd := (Polynomial.natDegree_sub_le P _).trans (max_le
      (Polynomial.natDegree_le_of_degree_le (hS_deg P hP).le)
      (Polynomial.natDegree_le_of_degree_le (degree_shiftCurvePoly_lt T
        (Nat.mul_pos (Nat.succ_pos d) (Nat.pos_of_ne_zero hr')) x C (i + m) ℓ j).le))
    simpa only [Polynomial.eval_sub, sub_eq_zero] using (Polynomial.card_filter_eval_eq_zero_le
      (sub_ne_zero.mpr (Finset.mem_filter.mp hP).2.1) Finset.univ).trans hnd
  rw [hq]
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hZ_le) (by positivity)) r'

/-- **Umans Section 6.1 good reference curves** [Umans2003, pp. 17-19, Claims 18-20] augmented with
Property `(0): C₁(0) ≠ 0` needed in Section 6.3 [Umans2003, p. 22]. -/
structure GoodReferenceCurves (T : SubfieldTower E h c d) [Fintype T.Kq] [DecidableEq T.Kq]
    {kbar n m L : ℕ} (enc : (Fin d → T.Kq) ≃ BitString kbar) (x : Fin n → Bool) (hm : 1 ≤ m)
    (g : BitString ((m - 1) * kbar) → BitString (L * kbar)) (ρ : ℝ) (r' : ℕ) where
  /-- Degree-`< (d + 1) * r'` coefficients of the first reference curve `C₁`. -/
  C1 : Fin ((d + 1) * r') → E
  /-- Degree-`< (d + 1) * r'` coefficients of the second reference curve `C₂`. -/
  C2 : Fin ((d + 1) * r') → E
  /-- Disjoint `(d + 1)` blocks of `r'` base-field points witnessing Properties `(2)` and `(3)`. -/
  pts : (Fin (d + 1) × Fin r') ↪ T.Kq
  /-- Property `(0)`: `C₁(0) ≠ 0` (so `C₁(0) = α ^ c₀` for some `c₀ < q ^ d - 1`). -/
  C1_zero_ne_zero : curveEval T C1 0 ≠ 0
  /-- Coupling on block `ℓ : Fin d`: `(σ ^ ℓ) (C₂ b) = α * (σ ^ ℓ) (C₁ b)`. -/
  shift_inter_eq : ∀ (ℓ : Fin d) (u : Fin r'),
    (T.sigma ^ ℓ.val) (curveEval T C2 (pts (ℓ.castSucc, u))) =
      T.alpha * (T.sigma ^ ℓ.val) (curveEval T C1 (pts (ℓ.castSucc, u)))
  /-- Coupling on block `Fin.last d`: `C₂ b = C₁ b`. -/
  same_inter_eq : ∀ u : Fin r',
    curveEval T C2 (pts (Fin.last d, u)) = curveEval T C1 (pts (Fin.last d, u))
  /-- Property `(1)` for `C₁`: predictor `g` hits at least `agreeThresh ρ (h ^ c)` points along
  every shifted curve `α ^ i * (σ ^ ℓ) (C₁)`. -/
  good_C1 : ∀ (i : ℕ) (ℓ : Fin d),
    agreeThresh ρ (h ^ c) ≤
      #(Finset.univ.filter fun b : T.Kq => lastPredictHit T enc x hm g
        (T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T C1 b)))
  /-- Property `(1)` for `C₂`: predictor `g` hits at least `agreeThresh ρ (h ^ c)` points along
  every shifted curve `α ^ i * (σ ^ ℓ) (C₂)`. -/
  good_C2 : ∀ (i : ℕ) (ℓ : Fin d),
    agreeThresh ρ (h ^ c) ≤
      #(Finset.univ.filter fun b : T.Kq => lastPredictHit T enc x hm g
        (T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T C2 b)))
  /-- Property `(2)`: unique disambiguation of `shiftCurvePoly T x C1 (i + m) ℓ j` on block
  `ℓ.castSucc` among all degree-`< r * d * h` polynomials agreeing with `coordCandSet` on at least
  `agreeThresh ρ (h ^ c)` points. -/
  unique_C1 : ∀ (i : ℕ) (ℓ j : Fin d) (P : T.Kq[X]),
    P.degree < ((d + 1) * r' * d * h : ℕ) →
    agreeThresh ρ (h ^ c) ≤
      #(Finset.univ.filter fun b : T.Kq => P.eval b ∈ coordCandSet T enc x hm g
        (T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T C1 b)) j) →
    (∀ u : Fin r', P.eval (pts (ℓ.castSucc, u)) =
      (shiftCurvePoly T x C1 (i + m) ℓ j).eval (pts (ℓ.castSucc, u))) →
    P = shiftCurvePoly T x C1 (i + m) ℓ j
  /-- Property `(3)`: unique disambiguation of `shiftCurvePoly T x C2 (i + m) ℓ j` on block
  `Fin.last d` among all degree-`< r * d * h` polynomials agreeing with `coordCandSet` on at least
  `agreeThresh ρ (h ^ c)` points. -/
  unique_C2 : ∀ (i : ℕ) (ℓ j : Fin d) (P : T.Kq[X]),
    P.degree < ((d + 1) * r' * d * h : ℕ) →
    agreeThresh ρ (h ^ c) ≤
      #(Finset.univ.filter fun b : T.Kq => P.eval b ∈ coordCandSet T enc x hm g
        (T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T C2 b)) j) →
    (∀ u : Fin r', P.eval (pts (Fin.last d, u)) =
      (shiftCurvePoly T x C2 (i + m) ℓ j).eval (pts (Fin.last d, u))) →
    P = shiftCurvePoly T x C2 (i + m) ℓ j

/-- Consequence of `shift_inter_eq`: on block `ℓ.castSucc`, `shiftCurvePoly` for `C₁` at shift
`i + m` equals `shiftCurvePoly` for `C₂` at shift `i + m - 1`. -/
theorem GoodReferenceCurves.eval_shiftCurvePoly_C1_eq_C2 {T : SubfieldTower E h c d}
    [Fintype T.Kq] [DecidableEq T.Kq] {kbar n m L r' : ℕ} {ρ : ℝ}
    {enc : (Fin d → T.Kq) ≃ BitString kbar} {x : Fin n → Bool}
    {hm : 1 ≤ m} {g : BitString ((m - 1) * kbar) → BitString (L * kbar)}
    (R : GoodReferenceCurves T enc x hm g ρ r') (i : ℕ) (ℓ j : Fin d) (u : Fin r') :
    (shiftCurvePoly T x R.C1 (i + m) ℓ j).eval (R.pts (ℓ.castSucc, u)) =
      (shiftCurvePoly T x R.C2 (i + m - 1) ℓ j).eval (R.pts (ℓ.castSucc, u)) := by
  simp only [eval_shiftCurvePoly, R.shift_inter_eq ℓ u]
  rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ i + m)]

/-- Consequence of `same_inter_eq`: on block `Fin.last d`, `shiftCurvePoly` for `C₂` at shift
`i + m` equals `shiftCurvePoly` for `C₁` at shift `i + m`. -/
theorem GoodReferenceCurves.eval_shiftCurvePoly_C2_eq_C1 {T : SubfieldTower E h c d}
    [Fintype T.Kq] [DecidableEq T.Kq] {kbar n m L r' : ℕ} {ρ : ℝ}
    {enc : (Fin d → T.Kq) ≃ BitString kbar} {x : Fin n → Bool}
    {hm : 1 ≤ m} {g : BitString ((m - 1) * kbar) → BitString (L * kbar)}
    (R : GoodReferenceCurves T enc x hm g ρ r') (i : ℕ) (ℓ j : Fin d) (u : Fin r') :
    (shiftCurvePoly T x R.C2 (i + m) ℓ j).eval (R.pts (Fin.last d, u)) =
      (shiftCurvePoly T x R.C1 (i + m) ℓ j).eval (R.pts (Fin.last d, u)) := by
  simp only [eval_shiftCurvePoly, R.same_inter_eq u]

private theorem dens_comp_snd_equiv {Ω A B : Type*} [Fintype Ω] [Finite A] [Fintype B]
    [Nonempty A] (e : Ω ≃ A × B) (P : B → Prop) [DecidablePred P] :
    dens (Finset.univ.filter fun ω : Ω => P (e ω).2) =
      dens (Finset.univ.filter fun b : B => P b) := by
  let _ := Fintype.ofFinite A
  have h1 := Fintype.expect_boole (𝕜 := ℚ≥0) (fun p : A × B => P p.2)
  have h2 := Fintype.expect_boole (𝕜 := ℚ≥0) P
  simp only [NNRat.cast_id] at h1 h2
  rw [Fintype.dens_filter_comp_equiv e fun p : A × B => P p.2, ← h1, ← h2]
  exact Fintype.expect_comp_snd fun b => if P b then (1 : ℚ≥0) else 0

private theorem dens_exists_or_comp_equiv_le {Ω A J : Type*} [Fintype Ω] [Fintype A] [Fintype J]
    (e₁ e₂ : Ω ≃ A) (P₁ P₂ : J → A → Prop)
    [∀ j, DecidablePred (P₁ j)] [∀ j, DecidablePred (P₂ j)]
    [DecidablePred fun ω => ∃ j, P₁ j (e₁ ω) ∨ P₂ j (e₂ ω)]
    {B : ℝ} (h₁ : ∀ j, ((Finset.univ.filter (P₁ j)).dens : ℝ) ≤ B)
    (h₂ : ∀ j, ((Finset.univ.filter (P₂ j)).dens : ℝ) ≤ B) :
    ((Finset.univ.filter fun ω => ∃ j, P₁ j (e₁ ω) ∨ P₂ j (e₂ ω)).dens : ℝ) ≤
      (Fintype.card J : ℝ) * (2 * B) := by
  classical
  let S (j : J) :=
    (Finset.univ.filter fun ω => P₁ j (e₁ ω)) ∪ (Finset.univ.filter fun ω => P₂ j (e₂ ω))
  have hcov : (Finset.univ.filter fun ω => ∃ j, P₁ j (e₁ ω) ∨ P₂ j (e₂ ω)) ⊆
      Finset.univ.biUnion S := fun ω hω => by
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hω).2
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ?_⟩
    rcases hj with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  refine (NNRat.cast_le.mpr ((Finset.dens_le_dens hcov).trans Finset.dens_biUnion_le)).trans ?_
  change (NNRat.castHom ℝ) (∑ j : J, (S j).dens) ≤ _
  rw [map_sum]
  refine (Finset.sum_le_sum fun j _ => (NNRat.cast_le.mpr (Finset.dens_union_le _ _)).trans ?_)
    |>.trans_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  rw [NNRat.cast_add, Fintype.dens_filter_comp_equiv e₁ (P₁ j),
    Fintype.dens_filter_comp_equiv e₂ (P₂ j)]
  linarith [h₁ j, h₂ j]

private theorem exists_not_three_of_dens_lt_one {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P Q R : Ω → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (h : ((Finset.univ.filter P).dens : ℝ) + ((Finset.univ.filter Q).dens : ℝ) +
      ((Finset.univ.filter R).dens : ℝ) < 1) :
    ∃ ω : Ω, ¬ P ω ∧ ¬ Q ω ∧ ¬ R ω := by
  classical
  have h1 := (NNRat.cast_le (K := ℝ)).mpr
    ((Finset.dens_union_le (Finset.univ.filter P) _).trans
      (add_le_add le_rfl (Finset.dens_union_le (Finset.univ.filter Q) (Finset.univ.filter R))))
  simp only [NNRat.cast_add] at h1
  by_contra hall
  push Not at hall
  have huniv : (Finset.univ.filter P) ∪ ((Finset.univ.filter Q) ∪ (Finset.univ.filter R)) =
      Finset.univ := Finset.eq_univ_iff_forall.mpr fun ω => by
    have := hall ω
    by_cases hP : P ω <;> by_cases hQ : Q ω <;> simp_all
  rw [huniv, Finset.dens_univ, NNRat.cast_one] at h1
  linarith

private theorem params_of_twelve_mul_le (T : SubfieldTower E h c d)
    {r' : ℕ} {ρ : ℝ} (hr' : 1 ≤ r') (hρ1 : ρ ≤ 1)
    (h12 : 12 * (((d + 1) * r' : ℕ) : ℝ) ≤ ρ * (h ^ c : ℝ)) :
    0 < ρ ∧ (d + 1) * r' ≤ h ^ c ∧ Nonempty ((Fin (d + 1) × Fin r') ↪ T.Kq) := by
  let _ : Fintype T.Kq := Fintype.ofFinite T.Kq
  have hr_pos : (0 : ℝ) < (((d + 1) * r' : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.succ_pos d) hr'
  have hq_pos : (0 : ℝ) < (h ^ c : ℝ) := by exact_mod_cast lt_trans Nat.zero_lt_one T.one_lt_q
  have hρ : 0 < ρ := by nlinarith
  have hr_le : (d + 1) * r' ≤ h ^ c := by
    have : (((d + 1) * r' : ℕ) : ℝ) ≤ (h ^ c : ℝ) := by nlinarith
    exact_mod_cast this
  refine ⟨hρ, hr_le, ?_⟩
  rw [← Fintype.card_pos_iff, Fintype.card_embedding_eq, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, ← Nat.card_eq_fintype_card, T.card_Kq]
  exact Nat.descFactorial_pos.mpr hr_le

private def coupledBadPredict (T : SubfieldTower E h c d) [Fintype T.Kq]
    {kbar n m L : ℕ} (enc : (Fin d → T.Kq) ≃ BitString kbar) (x : Fin n → Bool) (hm : 1 ≤ m)
    (g : BitString ((m - 1) * kbar) → BitString (L * kbar)) (ρ : ℝ) (r' : ℕ)
    (s₁ s₂ : Fin (d + 1) → E) (hs₁ : ∀ k, s₁ k ≠ 0) (hs₂ : ∀ k, s₂ k ≠ 0)
    (ω : ((Fin (d + 1) × Fin r') ↪ T.Kq) × ((Fin (d + 1) × Fin r') → E)) : Prop :=
  ∃ p : Fin ((h ^ c) ^ d - 1) × Fin d,
    ¬ (agreeThresh ρ (h ^ c) ≤ #(Finset.univ.filter fun b : T.Kq => lastPredictHit T enc x hm g
      (T.alpha ^ p.1.val * (T.sigma ^ p.2.val)
        (curveEval T (curveCouplingEquiv T r' s₁ hs₁ ω).2 b)))) ∨
    ¬ (agreeThresh ρ (h ^ c) ≤ #(Finset.univ.filter fun b : T.Kq => lastPredictHit T enc x hm g
      (T.alpha ^ p.1.val * (T.sigma ^ p.2.val)
        (curveEval T (curveCouplingEquiv T r' s₂ hs₂ ω).2 b))))

private theorem dens_coupled_badPredict_le (T : SubfieldTower E h c d) [Fintype T.Kq]
    {kbar n m L r' : ℕ} {ρ : ℝ} (enc : (Fin d → T.Kq) ≃ BitString kbar) (x : Fin n → Bool)
    (hm : 1 ≤ m) (g : BitString ((m - 1) * kbar) → BitString (L * kbar))
    (hprob : ρ ≤ qaryPredictProb (umansQaryPRGBits T enc x m)
      ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ g)
    (hr' : 1 ≤ r') (h12 : 12 * (((d + 1) * r' : ℕ) : ℝ) ≤ ρ * (h ^ c : ℝ))
    (s₁ s₂ : Fin (d + 1) → E) (hs₁ : ∀ k, s₁ k ≠ 0) (hs₂ : ∀ k, s₂ k ≠ 0)
    [DecidablePred (coupledBadPredict T enc x hm g ρ r' s₁ s₂ hs₁ hs₂)] :
    ((Finset.univ.filter (coupledBadPredict T enc x hm g ρ r' s₁ s₂ hs₁ hs₂)).dens : ℝ) ≤
      4 * (d : ℝ) * ((h ^ c : ℝ) ^ d) * ((1 : ℝ) / 2) ^ (((d + 1) * r') / 2) := by
  classical
  have ⟨_, _, hEmb⟩ :=
    params_of_twelve_mul_le T hr' (hprob.trans (qaryPredictProb_le_one _ _ _)) h12
  have hord_le : (((h ^ c) ^ d - 1 : ℕ) : ℝ) ≤ (h ^ c : ℝ) ^ d := by
    exact_mod_cast Nat.sub_le ((h ^ c) ^ d) 1
  let Q (p : Fin ((h ^ c) ^ d - 1) × Fin d) (C : Fin ((d + 1) * r') → E) : Prop :=
    ¬ (agreeThresh ρ (h ^ c) ≤ #(Finset.univ.filter fun b : T.Kq => lastPredictHit T enc x hm g
      (T.alpha ^ p.1.val * (T.sigma ^ p.2.val) (curveEval T C b))))
  have hbound : ∀ p, ((Finset.univ.filter fun q : ((Fin (d + 1) × Fin r') ↪ T.Kq) ×
      (Fin ((d + 1) * r') → E) => Q p q.2).dens : ℝ) ≤
      2 * ((1 : ℝ) / 2) ^ (((d + 1) * r') / 2) := fun p =>
    (congrArg NNRat.cast (dens_comp_snd_equiv (Equiv.refl _) (Q p))).trans_le
      (dens_shiftCurve_badPredict_le T enc x hm g hprob h12 p.1.val p.2)
  rw [show Finset.univ.filter (coupledBadPredict T enc x hm g ρ r' s₁ s₂ hs₁ hs₂) =
      Finset.univ.filter fun ω => ∃ p, Q p (curveCouplingEquiv T r' s₁ hs₁ ω).2 ∨
        Q p (curveCouplingEquiv T r' s₂ hs₂ ω).2 from
    Finset.ext fun ω => by simp [coupledBadPredict, Q]]
  refine (dens_exists_or_comp_equiv_le (curveCouplingEquiv T r' s₁ hs₁)
    (curveCouplingEquiv T r' s₂ hs₂) (fun p q => Q p q.2) (fun p q => Q p q.2)
    hbound hbound).trans ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  nlinarith [show 0 ≤ (d : ℝ) * ((1 : ℝ) / 2) ^ (((d + 1) * r') / 2) by positivity]

private def coupledBadDisambig (T : SubfieldTower E h c d) [Fintype T.Kq] [DecidableEq T.Kq]
    {kbar n m L : ℕ} (enc : (Fin d → T.Kq) ≃ BitString kbar) (x : Fin n → Bool) (hm : 1 ≤ m)
    (g : BitString ((m - 1) * kbar) → BitString (L * kbar)) (ρ : ℝ) (r' : ℕ)
    (s₁ s₂ : Fin (d + 1) → E) (hs₁ : ∀ k, s₁ k ≠ 0) (hs₂ : ∀ k, s₂ k ≠ 0)
    (ω : ((Fin (d + 1) × Fin r') ↪ T.Kq) × ((Fin (d + 1) × Fin r') → E)) : Prop :=
  ∃ p : Fin ((h ^ c) ^ d - 1) × Fin d × Fin d,
    disambigFail T enc x hm g ρ r' p.2.1.castSucc p.1.val p.2.1 p.2.2
      (curveCouplingEquiv T r' s₁ hs₁ ω) ∨
    disambigFail T enc x hm g ρ r' (Fin.last d) p.1.val p.2.1 p.2.2
      (curveCouplingEquiv T r' s₂ hs₂ ω)

private theorem dens_coupled_badDisambig_le (T : SubfieldTower E h c d) [Fintype T.Kq]
    [DecidableEq T.Kq] {kbar n m L r' : ℕ} {ρ : ℝ}
    (enc : (Fin d → T.Kq) ≃ BitString kbar) (x : Fin n → Bool) (hm : 1 ≤ m)
    (g : BitString ((m - 1) * kbar) → BitString (L * kbar))
    (hρ : 0 < ρ) (hr_le : (d + 1) * r' ≤ h ^ c)
    (h8 : 8 * (L : ℝ) * (((d + 1) * r' * d * h : ℕ) : ℝ) ≤ ρ ^ 2 * (h ^ c : ℝ))
    (s₁ s₂ : Fin (d + 1) → E) (hs₁ : ∀ k, s₁ k ≠ 0) (hs₂ : ∀ k, s₂ k ≠ 0)
    [DecidablePred (coupledBadDisambig T enc x hm g ρ r' s₁ s₂ hs₁ hs₂)] :
    ((Finset.univ.filter (coupledBadDisambig T enc x hm g ρ r' s₁ s₂ hs₁ hs₂)).dens : ℝ) ≤
      8 * (d : ℝ) ^ 2 * ((h ^ c : ℝ) ^ d) * ((L : ℝ) / ρ) *
        ((((d + 1) * r' * d * h : ℕ) : ℝ) / (h ^ c : ℝ)) ^ r' := by
  classical
  have hord_le : (((h ^ c) ^ d - 1 : ℕ) : ℝ) ≤ (h ^ c : ℝ) ^ d := by
    exact_mod_cast Nat.sub_le ((h ^ c) ^ d) 1
  let P₁ (p : Fin ((h ^ c) ^ d - 1) × Fin d × Fin d) :=
    disambigFail T enc x hm g ρ r' p.2.1.castSucc p.1.val p.2.1 p.2.2
  let P₂ (p : Fin ((h ^ c) ^ d - 1) × Fin d × Fin d) :=
    disambigFail T enc x hm g ρ r' (Fin.last d) p.1.val p.2.1 p.2.2
  rw [show Finset.univ.filter (coupledBadDisambig T enc x hm g ρ r' s₁ s₂ hs₁ hs₂) =
      Finset.univ.filter fun ω => ∃ p, P₁ p (curveCouplingEquiv T r' s₁ hs₁ ω) ∨
        P₂ p (curveCouplingEquiv T r' s₂ hs₂ ω) from
    Finset.ext fun ω => by simp [coupledBadDisambig, P₁, P₂]]
  refine (dens_exists_or_comp_equiv_le (curveCouplingEquiv T r' s₁ hs₁)
    (curveCouplingEquiv T r' s₂ hs₂) P₁ P₂
    (fun p => dens_disambig_fail_le T enc x hm g hρ hr_le h8 p.2.1.castSucc p.1.val p.2.1 p.2.2)
    (fun p => dens_disambig_fail_le T enc x hm g hρ hr_le h8 (Fin.last d) p.1.val p.2.1 p.2.2))
    |>.trans ?_
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_mul]
  exact (by ring : _ = (((h ^ c) ^ d - 1 : ℕ) : ℝ) * (8 * (d : ℝ) ^ 2 * ((L : ℝ) / ρ) *
    ((((d + 1) * r' * d * h : ℕ) : ℝ) / (h ^ c : ℝ)) ^ r')).trans_le
    ((mul_le_mul_of_nonneg_right hord_le (by positivity)).trans_eq (by ring))

/-- **Existence of good reference curves** [Umans2003, Section 6.1, pp. 17-19, Claims 18-20]
augmented with Property `(0): C₁(0) ≠ 0`: under the explicit union-bound budget over the exact
without-replacement `(b, v)` coupling, there exists a `GoodReferenceCurves` instance. -/
theorem exists_goodReferenceCurves (T : SubfieldTower E h c d) [Fintype T.Kq] [DecidableEq T.Kq]
    {kbar n m L r' : ℕ} {ρ : ℝ}
    (enc : (Fin d → T.Kq) ≃ BitString kbar) (x : Fin n → Bool) (hm : 1 ≤ m)
    (g : BitString ((m - 1) * kbar) → BitString (L * kbar))
    (hprob : ρ ≤ qaryPredictProb (umansQaryPRGBits T enc x m)
      ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ g)
    (h12 : 12 * (((d + 1) * r' : ℕ) : ℝ) ≤ ρ * (h ^ c : ℝ))
    (h8 : 8 * (L : ℝ) * (((d + 1) * r' * d * h : ℕ) : ℝ) ≤ ρ ^ 2 * (h ^ c : ℝ))
    (hunion :
      (1 : ℝ) / ((h ^ c : ℝ) ^ d) +
      4 * (d : ℝ) * ((h ^ c : ℝ) ^ d) * ((1 : ℝ) / 2) ^ (((d + 1) * r') / 2) +
      8 * (d : ℝ) ^ 2 * ((h ^ c : ℝ) ^ d) * ((L : ℝ) / ρ) *
        ((((d + 1) * r' * d * h : ℕ) : ℝ) / (h ^ c : ℝ)) ^ r' < 1) :
    Nonempty (GoodReferenceCurves T enc x hm g ρ r') := by
  classical
  have hr' : 1 ≤ r' := Nat.pos_of_ne_zero fun hr0 => by
    subst hr0
    simp only [mul_zero, zero_mul, Nat.cast_zero, Nat.zero_div, pow_zero, mul_one] at h12 hunion
    have hh1 : (1 : ℝ) ≤ (h : ℝ) := Nat.one_le_cast.mpr T.one_lt_h.le
    have hρ0 : 0 ≤ ρ := nonneg_of_mul_nonneg_left h12 (by positivity)
    have h4 : (1 : ℝ) ≤ 4 * (d : ℝ) * (h ^ c : ℝ) ^ d :=
      one_le_mul_of_one_le_of_one_le (by linarith [Nat.one_le_cast (α := ℝ) |>.mpr T.d_pos])
        (one_le_pow₀ (one_le_pow₀ hh1))
    linarith [show (0 : ℝ) ≤ 1 / ((h ^ c : ℝ) ^ d) by positivity,
      show (0 : ℝ) ≤ 8 * (d : ℝ) ^ 2 * ((h ^ c : ℝ) ^ d) * ((L : ℝ) / ρ) by positivity]
  have ⟨hρ, hr_le, hEmb⟩ :=
    params_of_twelve_mul_le T hr' (hprob.trans (qaryPredictProb_le_one _ _ _)) h12
  have hr_pos : 0 < (d + 1) * r' := Nat.mul_pos (Nat.succ_pos d) hr'
  have hord_pos : 0 < (h ^ c) ^ d - 1 := Nat.sub_pos_of_lt T.one_lt_card_E
  have : Nonempty (((Fin (d + 1) × Fin r') ↪ T.Kq) × ((Fin (d + 1) × Fin r') → E)) :=
    ⟨(Classical.arbitrary _, fun _ => 0)⟩
  let e1 := curveCouplingEquiv T r' (fun _ => 1) (fun _ => one_ne_zero)
  let e2 := curveCouplingEquiv T r' (blockScale T) (blockScale_ne_zero T)
  have h0 : ((Finset.univ.filter fun ω => curveEval T (e1 ω).2 0 = 0).dens : ℝ) =
      1 / ((h ^ c : ℝ) ^ d) := by
    rw [dens_comp_snd_equiv e1 (fun C => curveEval T C 0 = 0)]
    exact dens_curveEval_zero_eq_zero T hr_pos
  have h12' := dens_coupled_badPredict_le T enc x hm g hprob hr' h12
    (fun _ => 1) (blockScale T) (fun _ => one_ne_zero) (blockScale_ne_zero T)
  have h34' := dens_coupled_badDisambig_le T enc x hm g hρ hr_le h8
    (fun _ => 1) (blockScale T) (fun _ => one_ne_zero) (blockScale_ne_zero T)
  obtain ⟨ω, hω0, hω12, hω34⟩ := exists_not_three_of_dens_lt_one _ _ _
    (lt_of_le_of_lt (add_le_add (add_le_add h0.le h12') h34') hunion)
  have hpow_mod : ∀ i : ℕ, T.alpha ^ i = T.alpha ^ (i % ((h ^ c) ^ d - 1)) := fun i => by
    rw [← T.orderOf_alpha, pow_mod_orderOf]
  have hsh_mod : ∀ (C : Fin ((d + 1) * r') → E) i ℓ j, shiftCurvePoly T x C (i + m) ℓ j =
      shiftCurvePoly T x C (i % ((h ^ c) ^ d - 1) + m) ℓ j := fun C i ℓ j => by
    rw [← shiftCurvePoly_mod_order T x C (i + m), ← shiftCurvePoly_mod_order T x C (_ + m),
      Nat.mod_add_mod]
  refine ⟨⟨(e1 ω).2, (e2 ω).2, ω.1, hω0,
    fun ℓ u => by
      rw [curveEval_curveCouplingEquiv, curveEval_curveCouplingEquiv]
      simp only [blockScale, Fin.val_castSucc, ℓ.isLt, ↓reduceDIte, one_mul, map_mul,
        sigma_pow_sigmaInvPow],
    fun u => by
      rw [curveEval_curveCouplingEquiv, curveEval_curveCouplingEquiv]
      simp [blockScale],
    fun i ℓ => by_contra fun hb =>
      hω12 ⟨(⟨i % _, Nat.mod_lt i hord_pos⟩, ℓ), Or.inl (by simpa only [← hpow_mod i] using hb)⟩,
    fun i ℓ => by_contra fun hb =>
      hω12 ⟨(⟨i % _, Nat.mod_lt i hord_pos⟩, ℓ), Or.inr (by simpa only [← hpow_mod i] using hb)⟩,
    fun i ℓ j P hPdeg hPag hPeq => by_contra fun hne =>
      hω34 ⟨(⟨i % _, Nat.mod_lt i hord_pos⟩, ℓ, j), Or.inl ⟨P, hPdeg, hsh_mod _ i ℓ j ▸ hne,
        by simpa only [← hpow_mod i] using hPag, fun u => hsh_mod _ i ℓ j ▸ hPeq u⟩⟩,
    fun i ℓ j P hPdeg hPag hPeq => by_contra fun hne =>
      hω34 ⟨(⟨i % _, Nat.mod_lt i hord_pos⟩, ℓ, j), Or.inr ⟨P, hPdeg, hsh_mod _ i ℓ j ▸ hne,
        by simpa only [← hpow_mod i] using hPag, fun u => hsh_mod _ i ℓ j ▸ hPeq u⟩⟩⟩⟩

end ReferenceCurveExistence

/-! ### 6. Concrete non-vacuity and boundary witnesses -/

section Witnesses

-- Non-vacuity witness for `agreeThresh`.
private example : agreeThresh (1 / 2) 10 = 3 := by
  rw [agreeThresh_eq, Nat.ceil_eq_iff (by norm_num)]
  norm_num

-- Concrete non-vacuity witness instantiating `exists_goodReferenceCurves` at admitted binary
-- subfield-tower parameters (`h = 2`, `c = 32`, `d = 3`, `r' = 60`, `m = 1`, `L = 1`, `ρ = 1`,
-- `n = 0`) with a constant predictor `g`.
private example :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (T : SubfieldTower E 2 32 3)
      (_ : Fintype T.Kq) (_ : DecidableEq T.Kq)
      (enc : (Fin 3 → T.Kq) ≃ BitString 96)
      (g : BitString ((1 - 1) * 96) → BitString (1 * 96)),
      Nonempty (GoodReferenceCurves T enc Fin.elim0 (le_refl 1) g 1 60) := by
  obtain ⟨E, hFieldE, hFinE, _, ⟨T⟩⟩ :=
    exists_binarySubfieldTower (b := 1) (d := 3) (by norm_num) ⟨1, rfl⟩
  let : Field E := hFieldE
  let : Fintype E := hFinE
  have hT : SubfieldTower E 2 32 3 := by simpa using T
  let : Fintype hT.Kq := Fintype.ofFinite hT.Kq
  let : DecidableEq hT.Kq := Classical.decEq hT.Kq
  let : Fintype hT.Kh := Fintype.ofFinite hT.Kh
  let : DecidableEq hT.Kh := Classical.decEq hT.Kh
  have hcard_enc : Fintype.card (Fin 3 → hT.Kq) = Fintype.card (BitString 96) := by
    rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card, hT.card_Kq,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  obtain ⟨enc⟩ := Fintype.card_eq.mp hcard_enc
  let c0 : BitString 96 := enc fun _ => 0
  let g : BitString ((1 - 1) * 96) → BitString (1 * 96) :=
    fun _ => blocksEquiv.symm fun _ : Fin 1 => c0
  have hval0 : ∀ y : E, umansQaryPRGBits hT enc Fin.elim0 1 y ⟨0, by decide⟩ = c0 := fun y => by
    rw [umansQaryPRGBits_apply]
    refine congrArg enc (funext fun j => ?_)
    rw [umansAugLDEVal_apply, eval_umansAugLDETuple, eval_umansLDE]
    simp
  have hprob : (1 : ℝ) ≤ qaryPredictProb (umansQaryPRGBits hT enc Fin.elim0 1)
      ⟨0, by decide⟩ g := by
    rw [qaryPredictProb_eq]
    have hfilt : (Finset.univ.filter fun y : E =>
        ∃ ℓ : Fin 1, block (g (qaryPrefix (umansQaryPRGBits hT enc Fin.elim0 1)
          ⟨0, by decide⟩ y)) ℓ = umansQaryPRGBits hT enc Fin.elim0 1 y ⟨0, by decide⟩) =
        Finset.univ := Finset.filter_true_of_mem fun y _ => by
      refine ⟨⟨0, by decide⟩, ?_⟩
      rw [hval0 y]
      exact congrFun (block_blocksEquiv_symm (fun _ : Fin 1 => c0)) ⟨0, by decide⟩
    rw [hfilt, Finset.card_univ, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  refine ⟨E, hFieldE, hFinE, hT, inferInstance, inferInstance, enc, g,
    exists_goodReferenceCurves hT enc Fin.elim0 (le_refl 1) g hprob
      (by norm_num) (by norm_num) ?_⟩
  have hpow : ((2 : ℝ) ^ 32) ^ 3 * ((1 : ℝ) / 2) ^ 120 = ((1 : ℝ) / 2) ^ 24 := by
    rw [← pow_mul, show (120 : ℕ) = 96 + 24 by norm_num, pow_add, ← mul_assoc, ← mul_pow]
    norm_num
  have hfrac : ((((3 + 1) * 60 * 3 * 2 : ℕ) : ℝ) / (2 : ℝ) ^ 32) ^ 60 ≤ ((1 : ℝ) / 2) ^ 120 := by
    calc _ ≤ ((1 : ℝ) / 4) ^ 60 := pow_le_pow_left₀ (by positivity) (by norm_num) 60
      _ = ((1 : ℝ) / 2) ^ 120 := by
        rw [show (1 : ℝ) / 4 = ((1 : ℝ) / 2) ^ 2 by norm_num, ← pow_mul]
  have h1 : (1 : ℝ) / ((2 : ℝ) ^ 32) ^ 3 < 1 / 2 := by norm_num
  have h2 : 4 * (3 : ℝ) * ((2 : ℝ) ^ 32) ^ 3 * ((1 : ℝ) / 2) ^ (((3 + 1) * 60) / 2) =
      12 * ((1 : ℝ) / 2) ^ 24 := by
    rw [show ((3 + 1) * 60) / 2 = 120 by norm_num, mul_assoc, mul_assoc, hpow]
    ring
  have h3 : 8 * (3 : ℝ) ^ 2 * ((2 : ℝ) ^ 32) ^ 3 * ((1 : ℝ) / 1) *
      ((((3 + 1) * 60 * 3 * 2 : ℕ) : ℝ) / (2 : ℝ) ^ 32) ^ 60 ≤ 72 * ((1 : ℝ) / 2) ^ 24 := by
    calc _ ≤ 8 * (3 : ℝ) ^ 2 * ((2 : ℝ) ^ 32) ^ 3 * ((1 : ℝ) / 1) * ((1 : ℝ) / 2) ^ 120 := by
          gcongr
      _ = 72 * (((2 : ℝ) ^ 32) ^ 3 * ((1 : ℝ) / 2) ^ 120) := by ring
      _ = 72 * ((1 : ℝ) / 2) ^ 24 := by rw [hpow]
  have hsum : (1 : ℝ) / 2 + 12 * ((1 : ℝ) / 2) ^ 24 + 72 * ((1 : ℝ) / 2) ^ 24 < 1 := by norm_num
  linarith

end Witnesses

end Cslib.Crypto.PRG.Umans
