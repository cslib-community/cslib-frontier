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
import CslibFrontier.Foundations.Data.Finset.Density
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
   `polynomialHash C (b : E)`. Substituting the `T.Kq`-coordinates of
   `α ^ i * (σ ^ ℓ) (C(X))` into `umansAugLDETuple T x j` produces the univariate polynomial
   `shiftCurvePoly T x C i ℓ j : T.Kq[X]` of degree strictly less than `r * d * h`.
2. **Johnson list-recovery bound (`card_listRecover_mul_le`, `card_listRecover_le_four_mul_div`)**:
   over any finite field `F`, at most `4 * L / ρ` polynomials of degree `< D` agree with
   `≤ L`-sized candidate lists on at least `(ρ / 2) * |F|` points whenever
   `8 * L * D ≤ ρ ^ 2 * |F|`.
3. **Exact without-replacement `(b, v)` coupling (`descFactorial_div_le_pow`,
   `dens_embedding_slice_subset_le`)**: sampling `(b, v)` uniformly over injections
   `b : (Fin (d + 1) × Fin r') ↪ T.Kq` and value tuples `v : (Fin (d + 1) × Fin r') → E` and
   interpolating `C₁(b(k, u)) = v(k, u)` and `C₂(b(k, u)) = scale(k) * v(k, u)` eliminates the
   distinctness and conditioning gap in [Umans2003, pp. 18-19]: each of `(b, C₁)` and `(b, C₂)` is
   an exact uniform independent product on `((Fin (d + 1) × Fin r') ↪ T.Kq) × (Fin r → E)`.
4. **Property `(0)` and Claims 18-20 (`dens_curveEval_zero_eq_zero`,
   `dens_shiftCurve_badPredict_le`, `dens_disambig_fail_le`, `GoodReferenceCurves`,
   `exists_goodReferenceCurves`)**:
   - Property `(0)` fails with exact probability `1 / q ^ d`.
   - Claim 18 applies `isKWiseIndependentHash_polynomialHash` and Renfei Zhou's variance-sensitive
     moment concentration `dens_abs_sum_sub_expect_le_two_pow` to bound predictor failure along each
     shifted curve by `2 * (1 / 2) ^ (r / 2)`.
   - Claims 19-20 combine the exact without-replacement bound `(#Z).descFactorial r' /
     q.descFactorial r' ≤ (#Z / q) ^ r'` with the `4 * L / ρ` list-recovery bound to bound
     disambiguation failure by `(4 * L / ρ) * (r * d * h / q) ^ r'` per `(i, j, ℓ)`.
   - Union-bounding all events yields `exists_goodReferenceCurves`.

## Main definitions

* `Cslib.Crypto.PRG.Umans.curveEval`: evaluation of a degree-`< r` curve `Fin r → E` on `T.Kq`.
* `Cslib.Crypto.PRG.Umans.shiftCurveCoordPoly`, `Cslib.Crypto.PRG.Umans.shiftCurvePoly`: coordinate
  and composed univariate polynomials of `V_{i, ℓ}(C)`.
* `Cslib.Crypto.PRG.Umans.agreeThresh`: integer agreement threshold `⌈(ρ / 2) * q⌉`.
* `Cslib.Crypto.PRG.Umans.lastPredictHit`, `Cslib.Crypto.PRG.Umans.coordCandSet`: last-block
  predictor hit predicate and coordinate-`j` candidate symbol set.
* `Cslib.Crypto.PRG.Umans.GoodReferenceCurves`: named-field record packaging `C₁`, `C₂`, and the
  `(d + 1)` intersection blocks satisfying Properties `(0)`-`(3)`.

## Main results

* `Cslib.Crypto.PRG.Umans.eval_shiftCurvePoly`, `Cslib.Crypto.PRG.Umans.degree_shiftCurvePoly_lt`:
  evaluation and strict `< r * d * h` degree bound for `shiftCurvePoly`.
* `Cslib.Crypto.PRG.Umans.card_listRecover_mul_le`,
  `Cslib.Crypto.PRG.Umans.card_listRecover_le_four_mul_div`: Johnson list-recovery bound
  `4 * L / ρ`.
* `Cslib.Crypto.PRG.Umans.descFactorial_div_le_pow`,
  `Cslib.Crypto.PRG.Umans.dens_embedding_slice_subset_le`: exact without-replacement bounds.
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
  `CslibFrontier/Probability/KWiseIndependent/Polynomial.lean`,
  `CslibFrontier/Probability/HashFamily/Polynomial.lean`,
  `CslibFrontier/Foundations/Data/Finset/Density.lean`, and
  `CslibFrontier/Foundations/Data/Finset/Expect.lean` (Samuel Schlesinger), and
  `CslibFrontier/Foundations/Algebra/Polynomial/RootCount.lean` (Erik Demaine, Samuel Schlesinger).
-/

public section

namespace Cslib.Crypto.PRG.Umans

open Finset Fintype Polynomial
open Cslib.BitString Cslib.FieldTheory.Finite Cslib.Probability
open scoped BigOperators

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
  rw [shiftCurvePoly, umansAugLDEVal_apply]
  change (Polynomial.aeval b) (MvPolynomial.aeval (shiftCurveCoordPoly T C i ℓ)
    (umansAugLDETuple T x j)) = _
  rw [← AlgHom.comp_apply]
  have heq : (Polynomial.aeval b).comp (MvPolynomial.aeval (shiftCurveCoordPoly T C i ℓ)) =
      MvPolynomial.aeval (T.coord (T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T C b))) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp [eval_shiftCurveCoordPoly]
  rw [heq]
  rfl

private theorem natDegree_mvAeval_le {K : Type*} [CommSemiring K] {d B : ℕ}
    (f : Fin d → K[X]) (hf : ∀ k, (f k).natDegree ≤ B) (P : MvPolynomial (Fin d) K) :
    (MvPolynomial.aeval f P).natDegree ≤ P.totalDegree * B := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs => ?_)
  dsimp only [Function.comp_apply]
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Finsupp.prod]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ k ∈ s.support, (f k ^ s k).natDegree
      ≤ ∑ k ∈ s.support, s k * B :=
        Finset.sum_le_sum fun k _ => (Polynomial.natDegree_pow_le).trans
          (Nat.mul_le_mul_left (s k) (hf k))
    _ = (s.sum fun _ e => e) * B := by rw [← Finset.sum_mul, Finsupp.sum]
    _ ≤ P.totalDegree * B := Nat.mul_le_mul_right B (MvPolynomial.le_totalDegree hs)

/-- **Strict degree bound for `shiftCurvePoly`**: for any `0 < r`, `shiftCurvePoly T x C i ℓ j`
has degree strictly below `r * d * h`. -/
theorem degree_shiftCurvePoly_lt (T : SubfieldTower E h c d) {n r : ℕ} (hr : 0 < r)
    (x : Fin n → Bool) (C : Fin r → E) (i : ℕ) (ℓ j : Fin d) :
    (shiftCurvePoly T x C i ℓ j).degree < (r * d * h : ℕ) := by
  have hnat : (shiftCurvePoly T x C i ℓ j).natDegree < r * d * h := by
    have h1 := natDegree_mvAeval_le (shiftCurveCoordPoly T C i ℓ)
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

private theorem sum_eval_sigma_cand {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (cand : F → Finset F) (S : Finset F[X]) :
    ∑ p ∈ Finset.univ.sigma cand, #{P ∈ S | P.eval p.1 = p.2} =
      ∑ P ∈ S, #{b : F | P.eval b ∈ cand b} := by
  simp only [Finset.card_filter, Finset.sum_comm (s := Finset.univ.sigma cand) (t := S)]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : P.eval b ∈ cand b
  · rw [Finset.sum_eq_single (P.eval b) (fun _ _ hy => by simp [Ne.symm hy]) (fun h => absurd hb h)]
    simp [hb]
  · rw [Finset.sum_eq_zero fun _ hy => by simp [show P.eval b ≠ _ from fun h => hb (h ▸ hy)]]
    simp [hb]

private theorem sum_pairs_sigma_cand_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {D : ℕ} (cand : F → Finset F) (S : Finset F[X]) (hdeg : ∀ P ∈ S, P.degree < (D : ℕ)) :
    ∑ p ∈ Finset.univ.sigma cand,
        #{P ∈ S | P.eval p.1 = p.2} * (#{P ∈ S | P.eval p.1 = p.2} - 1) ≤
      #S * #S * D := by
  let B := Finset.univ.sigma cand
  have hsub : ∀ p ∈ B, #{P ∈ S | P.eval p.1 = p.2} * (#{P ∈ S | P.eval p.1 = p.2} - 1) =
      #{q ∈ S.offDiag | q.1.eval p.1 = p.2 ∧ q.2.eval p.1 = p.2} := fun p _ => by
    rw [Nat.mul_sub_left_distrib, mul_one, ← Finset.offDiag_card]
    refine congrArg Finset.card <| Finset.ext fun ⟨P, Q⟩ => by
      simp only [Finset.mem_offDiag, Finset.mem_filter]
      tauto
  rw [Finset.sum_congr rfl hsub]
  simp only [Finset.card_filter, Finset.sum_comm (s := B) (t := S.offDiag)]
  have hstep : ∀ q ∈ S.offDiag,
      ∑ p ∈ B, (if q.1.eval p.1 = p.2 ∧ q.2.eval p.1 = p.2 then 1 else 0) ≤ D := fun q hq => by
    obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hq
    refine le_trans ?_ ((Polynomial.card_filter_eval_eq_zero_le (sub_ne_zero.mpr hne)
      Finset.univ).trans ((Polynomial.natDegree_sub_le _ _).trans (max_le
        (Polynomial.natDegree_le_of_degree_le (hdeg q.1 h1).le)
        (Polynomial.natDegree_le_of_degree_le (hdeg q.2 h2).le))))
    rw [Finset.sum_sigma, Finset.card_filter]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hsame : q.1.eval b = q.2.eval b
    · rw [ite_eq_left (by simp [hsame] : (q.1 - q.2).eval b = 0)]
      by_cases hmem : q.1.eval b ∈ cand b
      · rw [Finset.sum_eq_single (q.1.eval b) (fun _ _ hy => by simp [Ne.symm hy])
          (fun h => absurd hmem h)]
        simp [hsame]
      · rw [Finset.sum_eq_zero fun _ hy => by
          simp [show q.1.eval b ≠ _ from fun h => hmem (h ▸ hy)]]
        exact Nat.zero_le 1
    · rw [Finset.sum_eq_zero fun _ _ => by
        simp [show ¬(q.1.eval b = _ ∧ q.2.eval b = _) from fun h => hsame (h.1.trans h.2.symm)]]
      exact Nat.zero_le _
  exact (Finset.sum_le_sum hstep).trans (by
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right D ((le_of_eq (Finset.offDiag_card S)).trans (Nat.sub_le _ _)))

/-- Double-counting Johnson bound for Reed-Solomon list recovery: over a finite field `F`, any
set `S` of degree-`< D` polynomials each agreeing with `≤ L`-sized coordinate lists `cand b` on at
least `A` points satisfies `#S * A ≤ 2 * |F| * L` whenever `2 * |F| * L * D ≤ A ^ 2`. -/
theorem card_listRecover_mul_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {D L A : ℕ} (cand : F → Finset F) (hcand : ∀ b, #(cand b) ≤ L)
    (S : Finset F[X]) (hdeg : ∀ P ∈ S, P.degree < (D : ℕ))
    (hagree : ∀ P ∈ S, A ≤ #{b : F | P.eval b ∈ cand b})
    (hcond : 2 * Fintype.card F * L * D ≤ A ^ 2) :
    #S * A ≤ 2 * Fintype.card F * L := by
  rcases Nat.eq_zero_or_pos #S with hS0 | hSpos
  · simp [hS0]
  rcases Nat.eq_zero_or_pos A with rfl | hApos
  · simp
  let B := Finset.univ.sigma cand
  let m : (b : F) × F → ℕ := fun p => #{P ∈ S | P.eval p.1 = p.2}
  have hB_card : #B ≤ Fintype.card F * L :=
    (Finset.card_sigma _ _).trans_le <|
      (Finset.sum_le_card_nsmul _ _ L fun b _ => hcand b).trans_eq (by
        rw [Finset.card_univ, smul_eq_mul])
  have hsum_m : #S * A ≤ ∑ p ∈ B, m p := by
    rw [sum_eval_sigma_cand, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum S _ A hagree
  have hcs : (∑ p ∈ B, m p) ^ 2 ≤ #B * ∑ p ∈ B, m p ^ 2 := by
    have hE := Finset.sq_expect_le_expect_sq B (fun p => (m p : ℝ))
    simp only [Finset.expect_eq_sum_div_card] at hE
    rcases Nat.eq_zero_or_pos #B with hB0 | hBpos
    · rw [Finset.card_eq_zero.mp hB0]
      simp
    · have hBp : (0 : ℝ) < #B := Nat.cast_pos.mpr hBpos
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hBp) hBp] at hE
      exact_mod_cast (by nlinarith : (∑ p ∈ B, (m p : ℝ)) ^ 2 ≤ (#B : ℝ) * ∑ p ∈ B, (m p : ℝ) ^ 2)
  have hsq_split : ∑ p ∈ B, m p ^ 2 = ∑ p ∈ B, m p * (m p - 1) + ∑ p ∈ B, m p := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases Nat.eq_zero_or_pos (m p) with h0 | hpos
    · simp [h0]
    · zify [hpos]
      ring
  set M := ∑ p ∈ B, m p
  have hM_sq : M ^ 2 ≤ Fintype.card F * L * (#S * #S * D + M) := hcs.trans <| hsq_split ▸
    Nat.mul_le_mul hB_card (Nat.add_le_add_right (sum_pairs_sigma_cand_le cand S hdeg) M)
  have hterm : 2 * (Fintype.card F * L) * (#S * #S * D) ≤ M ^ 2 :=
    (show 2 * (Fintype.card F * L) * (#S * #S * D) = #S * #S * (2 * Fintype.card F * L * D) by
      ring) ▸ (Nat.mul_le_mul_left _ hcond).trans ((by ring : #S * #S * A ^ 2 = (#S * A) ^ 2) ▸
        Nat.pow_le_pow_left hsum_m 2)
  have hM_le : M ≤ 2 * (Fintype.card F * L) :=
    Nat.le_of_mul_le_mul_right (by nlinarith : M * M ≤ (2 * (Fintype.card F * L)) * M)
      (lt_of_lt_of_le (Nat.mul_pos hSpos hApos) hsum_m)
  exact hsum_m.trans (hM_le.trans_eq (by ring))

/-- Real-valued `4 * L / ρ` consequence of `card_listRecover_mul_le`. -/
theorem card_listRecover_le_four_mul_div {F : Type*} [Field F] [Fintype F] [DecidableEq F]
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
    have hR : 2 * (Fintype.card F : ℝ) * (L : ℝ) * (D : ℝ) ≤ (A : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hcond hFpos.le
      linarith
    exact_mod_cast hR
  have hmul : (#S : ℝ) * (A : ℝ) ≤ 2 * (Fintype.card F : ℝ) * (L : ℝ) := by
    exact_mod_cast card_listRecover_mul_le cand hcand S hdeg hagree hcond_nat
  rw [le_div_iff₀ hρ]
  have hstep : (#S : ℝ) * (ρ / 2 * (Fintype.card F : ℝ)) ≤ (#S : ℝ) * (A : ℝ) :=
    mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)
  have hcomb : ((#S : ℝ) * ρ - 4 * (L : ℝ)) * (Fintype.card F : ℝ) ≤ 0 := by linarith
  nlinarith

end ListRecoveryBound

/-! ### 4. Exact without-replacement falling-factorial bound and `(b, v)` coupling -/

section WithoutReplacement

private theorem descFactorial_add (q a : ℕ) :
    ∀ b : ℕ, q.descFactorial (a + b) = q.descFactorial a * (q - a).descFactorial b
  | 0 => by simp
  | b + 1 => by
    rw [← Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, descFactorial_add q a b,
      Nat.sub_sub]
    ring

/-- Exact without-replacement upper bound: for `z ≤ q` and `r' ≤ q`,
`z.descFactorial r' / q.descFactorial r' ≤ (z / q) ^ r'`. -/
theorem descFactorial_div_le_pow {z q : ℕ} (hz : z ≤ q) :
    ∀ {r' : ℕ}, r' ≤ q →
      (z.descFactorial r' : ℝ) / (q.descFactorial r' : ℝ) ≤ ((z : ℝ) / (q : ℝ)) ^ r'
  | 0, _ => by simp
  | r' + 1, hr' => by
    have ih := descFactorial_div_le_pow hz (Nat.le_of_succ_le hr')
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ', Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_comm]
    rcases Nat.lt_or_ge z (r' + 1) with hlt | hge
    · have h0 : z.descFactorial (r' + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      rw [Nat.descFactorial_succ] at h0
      rw [← mul_div_mul_comm, ← Nat.cast_mul, h0, Nat.cast_zero, zero_div]
      positivity
    · have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hqrpos : (0 : ℝ) < ((q - r' : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - r')
      have hstep : ((z - r' : ℕ) : ℝ) / ((q - r' : ℕ) : ℝ) ≤ (z : ℝ) / (q : ℝ) := by
        rw [div_le_div_iff₀ hqrpos hqpos, Nat.cast_sub (by omega : r' ≤ z),
          Nat.cast_sub (by omega : r' ≤ q)]
        have hzR : (z : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hz
        nlinarith [Nat.cast_nonneg (α := ℝ) r']
      exact mul_le_mul hstep ih (by positivity) (by positivity)

private theorem card_embedding_slice_fiber {K : Type*} [Fintype K] [DecidableEq K]
    {d r' : ℕ} (k : Fin (d + 1)) (f : Fin r' ↪ K) :
    #(Finset.univ.filter fun b : (Fin (d + 1) × Fin r') ↪ K => ∀ u : Fin r', b (k, u) = f u) =
      (Fintype.card K - r').descFactorial (d * r') := by
  let Rest := {p : Fin (d + 1) × Fin r' // p.1 ≠ k}
  let Rem := {y : K // y ∉ Finset.univ.image f}
  let toRest : {b : (Fin (d + 1) × Fin r') ↪ K // ∀ u, b (k, u) = f u} ≃ (Rest ↪ Rem) :=
    { toFun := fun b =>
        ⟨fun p => ⟨b.val p.val, fun hy => by
          obtain ⟨u, -, hu⟩ := Finset.mem_image.mp hy
          exact p.property (congrArg Prod.fst (b.val.injective (hu ▸ (b.property u).symm)))⟩,
         fun _ _ h => Subtype.ext (b.val.injective (congrArg Subtype.val h))⟩
      invFun := fun g =>
        ⟨⟨fun p => if hp : p.1 = k then f p.2 else (g ⟨p, hp⟩).val, fun p₁ p₂ h => by
          dsimp only at h
          split_ifs at h with h1 h2 h2
          · exact Prod.ext (h1.trans h2.symm) (f.injective h)
          · exact absurd (Finset.mem_image.mpr ⟨p₁.2, Finset.mem_univ _, h⟩) (g ⟨p₂, h2⟩).property
          · exact absurd (Finset.mem_image.mpr ⟨p₂.2, Finset.mem_univ _, h.symm⟩)
              (g ⟨p₁, h1⟩).property
          · exact congrArg Subtype.val (g.injective (Subtype.ext h))⟩,
         fun u => by simp⟩
      left_inv := fun b => by
        ext ⟨j, u⟩
        by_cases hj : j = k
        · subst hj
          simp [b.property u]
        · simp only [Function.Embedding.coeFn_mk, hj, ↓reduceDIte]
          rfl
      right_inv := fun g => by
        ext ⟨⟨j, u⟩, hj⟩
        simp [hj] }
  let eR : Rest ≃ ({j : Fin (d + 1) // j ≠ k} × Fin r') :=
    ⟨fun p => (⟨p.val.1, p.property⟩, p.val.2), fun q => ⟨(q.1.val, q.2), q.1.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hcard_Rest : Fintype.card Rest = d * r' := by
    rw [Fintype.card_congr eR, Fintype.card_prod, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_unique, Nat.add_sub_cancel, Fintype.card_fin]
  have hcard_Rem : Fintype.card Rem = Fintype.card K - r' := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe,
      Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  rw [← Fintype.card_subtype, Fintype.card_congr toRest, Fintype.card_embedding_eq, hcard_Rest,
    hcard_Rem]

/-- For a uniform injection `b : (Fin (d + 1) × Fin r') ↪ K`, the probability that slice `k`
lands entirely inside `Z : Finset K` is at most `(#Z / |K|) ^ r'`. -/
theorem dens_embedding_slice_subset_le {K : Type*} [Fintype K] [DecidableEq K]
    {d r' : ℕ} (hr : (d + 1) * r' ≤ Fintype.card K) (k : Fin (d + 1)) (Z : Finset K) :
    (dens (Finset.univ.filter fun b : (Fin (d + 1) × Fin r') ↪ K =>
        ∀ u : Fin r', b (k, u) ∈ Z) : ℝ) ≤
      ((#Z : ℝ) / (Fintype.card K : ℝ)) ^ r' := by
  classical
  set q := Fintype.card K
  have htot : Fintype.card ((Fin (d + 1) × Fin r') ↪ K) =
      q.descFactorial r' * (q - r').descFactorial (d * r') := by
    rw [Fintype.card_embedding_eq, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      show (d + 1) * r' = r' + d * r' by ring, descFactorial_add]
  have hfib_pos : 0 < (q - r').descFactorial (d * r') :=
    Nat.descFactorial_pos.mpr (Nat.le_sub_of_add_le (by nlinarith : d * r' + r' ≤ q))
  have hgood_card :
      #(Finset.univ.filter fun b : (Fin (d + 1) × Fin r') ↪ K => ∀ u : Fin r', b (k, u) ∈ Z) =
        (#Z).descFactorial r' * (q - r').descFactorial (d * r') := by
    let sliceOf : ((Fin (d + 1) × Fin r') ↪ K) → (Fin r' ↪ K) :=
      fun b => ⟨fun u => b (k, u), fun _ _ h => congrArg Prod.snd (b.injective h)⟩
    let S := Finset.univ.filter fun b : (Fin (d + 1) × Fin r') ↪ K => ∀ u : Fin r', b (k, u) ∈ Z
    let Tset := Finset.univ.filter fun f : Fin r' ↪ K => ∀ u : Fin r', f u ∈ Z
    rw [show #S = ∑ f ∈ Tset, #{b ∈ S | sliceOf b = f} from
      Finset.card_eq_sum_card_fiberwise (fun b hb =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)]
    have hterm : ∀ f ∈ Tset, #{b ∈ S | sliceOf b = f} = (q - r').descFactorial (d * r') :=
      fun f hf => by
      rw [show S.filter (fun b => sliceOf b = f) = Finset.univ.filter fun b =>
          ∀ u : Fin r', b (k, u) = f u from by
        ext b
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, sliceOf,
          Function.Embedding.ext_iff]
        exact ⟨fun h => h.2, fun h => ⟨fun u => h u ▸ (Finset.mem_filter.mp hf).2 u, h⟩⟩,
        card_embedding_slice_fiber]
    let eZ : {f : Fin r' ↪ K // ∀ u : Fin r', f u ∈ Z} ≃ (Fin r' ↪ Z) :=
      ⟨fun f => ⟨fun u => ⟨f.val u, f.property u⟩,
          fun _ _ h => f.val.injective (congrArg Subtype.val h)⟩,
       fun g => ⟨⟨fun u => (g u).val, fun _ _ h => g.injective (Subtype.ext h)⟩,
          fun u => (g u).property⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, ← Fintype.card_subtype,
      Fintype.card_congr eZ, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
  rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
    hgood_card, htot, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ (by exact_mod_cast hfib_pos.ne')]
  exact descFactorial_div_le_pow (Finset.card_le_univ Z)
    (le_trans (Nat.le_mul_of_pos_left r' (Nat.succ_pos d)) hr)

end WithoutReplacement

/-! ### 5. Exact `(b, v)` curve coupling, Property `(0)`, and Claims 18-20 -/

section ReferenceCurveExistence

variable {E : Type*} [Field E] [Fintype E] {h c d : ℕ}

private theorem bijective_curveEval (T : SubfieldTower E h c d) {ι : Type*} [Fintype ι]
    {r : ℕ} (hcard : Fintype.card ι = r) (b : ι ↪ T.Kq) :
    Function.Bijective (fun (C : Fin r → E) (p : ι) => curveEval T C (b p)) := by
  classical
  rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, hcard]
  refine ⟨fun C₁ C₂ heq => ?_, rfl⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact funext fun t => t.elim0
  let P : E[X] := ∑ t : Fin r, Polynomial.C (C₁ t - C₂ t) * Polynomial.X ^ t.val
  have hP_eval : ∀ p : ι, P.eval (b p : E) = 0 := fun p => by
    change (Polynomial.evalRingHom (b p : E)) P = 0
    rw [map_sum]
    simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, sub_mul,
      Finset.sum_sub_distrib, sub_eq_zero]
    simpa only [curveEval_eq] using congrFun heq p
  have hP_deg : P.natDegree < r :=
    lt_of_le_of_lt ((Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun t _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ t.val).trans (Nat.le_sub_one_of_lt t.isLt)))
      (Nat.sub_lt hr Nat.one_pos)
  have hP0 : P = 0 := by
    by_contra hne
    have hle := Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hne (s := Finset.univ)
      (fun _ _ _ _ h => b.injective (Subtype.ext h)) fun p _ => hP_eval p
    rw [Finset.card_univ, hcard] at hle
    omega
  funext t
  have hc := congrArg (Polynomial.lcoeff E t.val) hP0
  rw [show P = ∑ s : Fin r, Polynomial.C (C₁ s - C₂ s) * Polynomial.X ^ s.val from rfl,
    map_sum, map_zero, Finset.sum_eq_single t] at hc
  · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl] at hc
    exact sub_eq_zero.mp hc
  · intro s _ hst
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow,
      ite_eq_right (fun h => hst (Fin.ext h.symm))]
  · exact fun h => absurd (Finset.mem_univ t) h

/-- **Lagrange interpolation equivalence for `T.Kq`-indexed `E`-valued curves**: evaluating a
degree-`< r` curve `C : Fin r → E` at `r` distinct points `b : ι ↪ T.Kq` is a bijection
`(Fin r → E) ≃ (ι → E)`. -/
noncomputable def curveEvalEquiv (T : SubfieldTower E h c d) {ι : Type*} [Fintype ι]
    {r : ℕ} (hcard : Fintype.card ι = r) (b : ι ↪ T.Kq) :
    (Fin r → E) ≃ (ι → E) :=
  Equiv.ofBijective (fun C p => curveEval T C (b p)) (bijective_curveEval T hcard b)

/-- Defining equation for `curveEvalEquiv`. -/
@[simp, scoped grind =]
theorem curveEvalEquiv_apply (T : SubfieldTower E h c d) {ι : Type*} [Fintype ι]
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

/-- Exact `(b, v)` coupling equivalence sending a uniform `(d + 1)`-block point embedding and
target-value assignment `(b, v)` to `(b, C)` where `C` is the unique degree-`< (d + 1) * r'` curve
satisfying `C(b(k, u)) = scale k * v(k, u)`. -/
noncomputable def curveCouplingEquiv (T : SubfieldTower E h c d) (r' : ℕ)
    (scale : Fin (d + 1) → E) (hscale : ∀ k, scale k ≠ 0) :
    (((Fin (d + 1) × Fin r') ↪ T.Kq) × ((Fin (d + 1) × Fin r') → E)) ≃
      (((Fin (d + 1) × Fin r') ↪ T.Kq) × (Fin ((d + 1) * r') → E)) :=
  (Equiv.sigmaEquivProd _ _).symm.trans <|
    (Equiv.sigmaCongrRight fun b =>
      (Equiv.piCongrRight fun p => Equiv.mulLeft₀ (scale p.1) (hscale p.1)).trans
      (curveEvalEquiv T (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
        b).symm).trans (Equiv.sigmaEquivProd _ _)

/-- First-coordinate projection of `curveCouplingEquiv`: preserves the point embedding `ω.1`. -/
@[simp, scoped grind =]
theorem fst_curveCouplingEquiv (T : SubfieldTower E h c d) (r' : ℕ)
    (scale : Fin (d + 1) → E) (hscale : ∀ k, scale k ≠ 0)
    (ω : ((Fin (d + 1) × Fin r') ↪ T.Kq) × ((Fin (d + 1) × Fin r') → E)) :
    (curveCouplingEquiv T r' scale hscale ω).1 = ω.1 := by
  rfl

/-- Evaluation identity for `curveCouplingEquiv`: the interpolated curve takes value
`scale p.1 * ω.2 p` at `ω.1 p`. -/
@[simp, scoped grind =]
theorem curveEval_curveCouplingEquiv (T : SubfieldTower E h c d) (r' : ℕ)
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
degree-`< r` curve (`r` even, `2 ≤ r`, `12 * r ≤ ρ * q`) fails to achieve at least
`agreeThresh ρ q` predictor hits along `b ↦ α ^ i * (σ ^ ℓ) (C b)` with density at most
`2 * (1 / 2) ^ (r / 2)`. -/
theorem dens_shiftCurve_badPredict_le (T : SubfieldTower E h c d) [Fintype T.Kq]
    {kbar n m L r : ℕ} {ρ : ℝ} (enc : (Fin d → T.Kq) ≃ BitString kbar) (x : Fin n → Bool)
    (hm : 1 ≤ m) (g : BitString ((m - 1) * kbar) → BitString (L * kbar))
    (hprob : ρ ≤ qaryPredictProb (umansQaryPRGBits T enc x m)
      ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ g)
    (hr_even : Even r) (hr2 : 2 ≤ r) (h12 : 12 * (r : ℝ) ≤ ρ * (h ^ c : ℝ))
    (i : ℕ) (ℓ : Fin d) :
    (dens (Finset.univ.filter fun C : Fin r → E => ¬ (agreeThresh ρ (h ^ c) ≤
        #(Finset.univ.filter fun b : T.Kq => lastPredictHit T enc x hm g
          (T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T C b))))) : ℝ) ≤
      2 * ((1 : ℝ) / 2) ^ (r / 2) := by
  classical
  have hq : Fintype.card T.Kq = h ^ c := by rw [← Nat.card_eq_fintype_card, T.card_Kq]
  let eShift : E ≃ E :=
    (T.sigma ^ ℓ.val).toEquiv.trans (Equiv.mulLeft₀ (T.alpha ^ i) (pow_ne_zero i T.alpha_ne_zero))
  have h2r : 2 * (r / 2) = r := by
    obtain ⟨k, rfl⟩ := hr_even
    omega
  have hh : IsKWiseIndependentHash (2 * (r / 2))
      (fun (C : Fin r → E) (b : T.Kq) => T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T C b)) := by
    rw [h2r]
    exact ((isKWiseIndependentHash_polynomialHash (F := E) r).comp
      (algebraMap T.Kq E).injective).map_equiv eShift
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
  have hq_pos : (0 : ℝ) < (h ^ c : ℝ) := by
    have hq0 : 0 < h ^ c := lt_trans Nat.zero_lt_one T.one_lt_q
    exact_mod_cast hq0
  have hρ : 0 < ρ := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega : 0 < r)
    nlinarith
  have hμ_ge : (h ^ c : ℝ) * ρ ≤ μ := mul_le_mul_of_nonneg_left hprob hq_pos.le
  have h6 : 6 * ((r / 2 : ℕ) : ℝ) * μ ≤ ((1 / 2 : ℝ) * μ) ^ 2 := by
    have hr_half : ((r / 2 : ℕ) : ℝ) * 2 = (r : ℝ) := by
      exact_mod_cast (by omega : r / 2 * 2 = r)
    nlinarith
  have hconc := dens_abs_sum_sub_expect_le_two_pow (by omega : 1 ≤ r / 2) hh Finset.univ score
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
  Finset.univ.image fun coeffs : Fin D → K =>
    ∑ t : Fin D, Polynomial.C (coeffs t) * Polynomial.X ^ t.val

private theorem mem_boundedDegreePolys_iff {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {D : ℕ} (P : K[X]) : P ∈ boundedDegreePolys K D ↔ P.degree < (D : ℕ) := by
  refine ⟨fun hP => ?_, fun hdeg => Finset.mem_image.mpr ⟨fun t => P.coeff t.val, Finset.mem_univ _,
    by
      ext t
      rw [← Polynomial.lcoeff_apply, map_sum]
      by_cases ht : t < D
      · rw [Finset.sum_eq_single ⟨t, ht⟩ (fun _ _ hs => by
          rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow,
            ite_eq_right fun h => hs (Fin.ext h.symm)]) (fun h => absurd (Finset.mem_univ _) h),
          Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
      · rw [Finset.sum_eq_zero fun _ _ => by
          rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]]
        exact (Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hdeg (by exact_mod_cast Nat.le_of_not_lt ht))).symm⟩⟩
  obtain ⟨coeffs, -, rfl⟩ := Finset.mem_image.mp hP
  by_cases h0 : (∑ t : Fin D, Polynomial.C (coeffs t) * Polynomial.X ^ t.val) = 0
  · rw [h0, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · rcases Nat.eq_zero_or_pos D with rfl | hD
    · exact absurd (by simp) h0
    · rw [Polynomial.degree_eq_natDegree h0]
      exact_mod_cast lt_of_le_of_lt ((Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le
        fun (t : Fin D) _ => (Polynomial.natDegree_C_mul_X_pow_le _ t.val).trans
          (Nat.le_sub_one_of_lt t.isLt))) (Nat.sub_lt hD Nat.one_pos)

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
    (hρ : 0 < ρ) (hr' : 1 ≤ r') (hr_le : (d + 1) * r' ≤ h ^ c)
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
  have hr_pos : 0 < r := Nat.mul_pos (Nat.succ_pos d) hr'
  let bad := disambigFail T enc x hm g ρ r' k i ℓ j
  have hrew : (dens (Finset.univ.filter bad) : ℝ) =
      𝔼 C : Fin r → E, (dens (Finset.univ.filter fun b : (Fin (d + 1) × Fin r') ↪ T.Kq =>
        bad (b, C)) : ℝ) := by
    rw [← Fintype.expect_boole (𝕜 := ℝ), Fintype.expect_prod_type, Finset.expect_comm]
    exact Finset.expect_congr rfl fun C _ => Fintype.expect_boole (𝕜 := ℝ) _
  refine (congrArg (fun s : Finset _ => (s.dens : ℝ)) (Finset.ext fun p => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl)).trans_le (hrew.trans_le (Finset.expect_le Finset.univ_nonempty fun C _ => ?_))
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
        (hq.symm ▸ le_agreeThresh ρ q) _ (fun b => card_coordCandSet_le T enc x hm g _ j)
        S hS_deg (fun P hP => (Finset.mem_filter.mp hP).2.2)
        (hq.symm ▸ (Nat.cast_pow (α := ℝ) h c).symm ▸ h8)) (by positivity))
  change (NNRat.castHom ℝ) (∑ P ∈ S, _) ≤ ∑ P ∈ S, ((D : ℝ) / (q : ℝ)) ^ r'
  rw [map_sum]
  refine Finset.sum_le_sum fun P hP => (dens_embedding_slice_subset_le (hq ▸ hr_le) k _).trans ?_
  have hZ_le : #(Finset.univ.filter fun z : T.Kq =>
      P.eval z = (shiftCurvePoly T x C (i + m) ℓ j).eval z) ≤ D := by
    have hnd := (Polynomial.natDegree_sub_le P _).trans (max_le
      (Polynomial.natDegree_le_of_degree_le (hS_deg P hP).le)
      (Polynomial.natDegree_le_of_degree_le
        (degree_shiftCurvePoly_lt T hr_pos x C (i + m) ℓ j).le))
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
  rw [Fintype.dens_filter_comp_equiv e (fun p : A × B => P p.2)]
  have hprod : (Finset.univ.filter fun p : A × B => P p.2) =
      (Finset.univ : Finset A) ×ˢ (Finset.univ.filter fun b : B => P b) := by
    ext ⟨a, b⟩
    simp
  rw [hprod, Finset.dens_eq_card_div_card, Finset.dens_eq_card_div_card, Finset.card_product,
    Finset.card_univ, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card A : ℚ≥0) ≠ 0)]

private theorem dens_biUnion_const_le {Ω J : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype J]
    (S : J → Finset Ω) (bound : ℝ) (hS : ∀ j, ((S j).dens : ℝ) ≤ bound) :
    ((Finset.univ.biUnion S).dens : ℝ) ≤ (Fintype.card J : ℝ) * bound := by
  refine (NNRat.cast_le.mpr Finset.dens_biUnion_le).trans ?_
  change (NNRat.castHom ℝ) (∑ j : J, (S j).dens) ≤ _
  rw [map_sum]
  exact (Finset.sum_le_sum fun j _ => hS j).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])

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

/-- Uniform prediction-failure event for two coupled curves `(s₁, s₂)`: at some shift `(i, ℓ)`,
either curve fails to reach `agreeThresh ρ (h ^ c)` predictor hits. -/
@[expose] def coupledBadPredict (T : SubfieldTower E h c d) [Fintype T.Kq]
    {kbar n m L : ℕ} (enc : (Fin d → T.Kq) ≃ BitString kbar) (x : Fin n → Bool) (hm : 1 ≤ m)
    (g : BitString ((m - 1) * kbar) → BitString (L * kbar)) (ρ : ℝ) (r' : ℕ)
    (s₁ s₂ : Fin (d + 1) → E) (hs₁ : ∀ k, s₁ k ≠ 0) (hs₂ : ∀ k, s₂ k ≠ 0)
    (ω : ((Fin (d + 1) × Fin r') ↪ T.Kq) × ((Fin (d + 1) × Fin r') → E)) : Prop :=
  ∃ (i : Fin ((h ^ c) ^ d - 1)) (ℓ : Fin d),
    ¬ (agreeThresh ρ (h ^ c) ≤ #(Finset.univ.filter fun b : T.Kq => lastPredictHit T enc x hm g
      (T.alpha ^ i.val * (T.sigma ^ ℓ.val)
        (curveEval T (curveCouplingEquiv T r' s₁ hs₁ ω).2 b)))) ∨
    ¬ (agreeThresh ρ (h ^ c) ≤ #(Finset.univ.filter fun b : T.Kq => lastPredictHit T enc x hm g
      (T.alpha ^ i.val * (T.sigma ^ ℓ.val)
        (curveEval T (curveCouplingEquiv T r' s₂ hs₂ ω).2 b))))

/-- **Claim 18 uniform union bound** [Umans2003, p. 18] over all shifts `(i, ℓ)` for two coupled
curves `(s₁, s₂)`: the density of `coupledBadPredict` is at most
`4 * d * q ^ d * (1 / 2) ^ (r / 2)`. -/
theorem dens_coupled_badPredict_le (T : SubfieldTower E h c d) [Fintype T.Kq]
    {kbar n m L r' : ℕ} {ρ : ℝ} (enc : (Fin d → T.Kq) ≃ BitString kbar) (x : Fin n → Bool)
    (hm : 1 ≤ m) (g : BitString ((m - 1) * kbar) → BitString (L * kbar))
    (hprob : ρ ≤ qaryPredictProb (umansQaryPRGBits T enc x m)
      ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ g)
    (hr' : 1 ≤ r') (hr_even : Even ((d + 1) * r'))
    (h12 : 12 * (((d + 1) * r' : ℕ) : ℝ) ≤ ρ * (h ^ c : ℝ))
    (s₁ s₂ : Fin (d + 1) → E) (hs₁ : ∀ k, s₁ k ≠ 0) (hs₂ : ∀ k, s₂ k ≠ 0)
    [DecidablePred (coupledBadPredict T enc x hm g ρ r' s₁ s₂ hs₁ hs₂)] :
    ((Finset.univ.filter (coupledBadPredict T enc x hm g ρ r' s₁ s₂ hs₁ hs₂)).dens : ℝ) ≤
      4 * (d : ℝ) * ((h ^ c : ℝ) ^ d) * ((1 : ℝ) / 2) ^ (((d + 1) * r') / 2) := by
  classical
  have ⟨_, _, hEmb⟩ :=
    params_of_twelve_mul_le T hr' (hprob.trans (qaryPredictProb_le_one _ _ _)) h12
  have hr2 : 2 ≤ (d + 1) * r' :=
    le_trans (Nat.succ_le_succ T.d_pos) (Nat.le_mul_of_pos_right _ hr')
  have hord_le : (((h ^ c) ^ d - 1 : ℕ) : ℝ) ≤ (h ^ c : ℝ) ^ d := by
    exact_mod_cast Nat.sub_le ((h ^ c) ^ d) 1
  let P (i : ℕ) (ℓ : Fin d) (C : Fin ((d + 1) * r') → E) : Prop := ¬ (agreeThresh ρ (h ^ c) ≤
    #(Finset.univ.filter fun b : T.Kq => lastPredictHit T enc x hm g
      (T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T C b))))
  let S (p : Fin ((h ^ c) ^ d - 1) × Fin d) :=
    (Finset.univ.filter fun ω => P p.1.val p.2 (curveCouplingEquiv T r' s₁ hs₁ ω).2) ∪
    (Finset.univ.filter fun ω => P p.1.val p.2 (curveCouplingEquiv T r' s₂ hs₂ ω).2)
  refine (NNRat.cast_le.mpr
    (Finset.dens_le_dens (t := Finset.univ.biUnion S) fun ω hω => ?_)).trans ?_
  · obtain ⟨i, ℓ, h⟩ := (Finset.mem_filter.mp hω).2
    refine Finset.mem_biUnion.mpr ⟨(i, ℓ), Finset.mem_univ _, ?_⟩
    rcases h with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  refine (dens_biUnion_const_le S (4 * ((1 : ℝ) / 2) ^ (((d + 1) * r') / 2)) fun p => ?_).trans ?_
  · refine (NNRat.cast_le.mpr (Finset.dens_union_le _ _)).trans ?_
    rw [NNRat.cast_add, dens_comp_snd_equiv (curveCouplingEquiv T r' s₁ hs₁) (P p.1.val p.2),
      dens_comp_snd_equiv (curveCouplingEquiv T r' s₂ hs₂) (P p.1.val p.2)]
    have h := dens_shiftCurve_badPredict_le T enc x hm g hprob hr_even hr2 h12 p.1.val p.2
    linarith
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
    nlinarith [show 0 ≤ (d : ℝ) * ((1 : ℝ) / 2) ^ (((d + 1) * r') / 2) by positivity]

/-- Uniform disambiguation-failure event for two coupled curves `(s₁, s₂)`: at some `(i, ℓ, j)`,
either curve triggers `disambigFail` on its designated disambiguation block. -/
@[expose] def coupledBadDisambig (T : SubfieldTower E h c d) [Fintype T.Kq] [DecidableEq T.Kq]
    {kbar n m L : ℕ} (enc : (Fin d → T.Kq) ≃ BitString kbar) (x : Fin n → Bool) (hm : 1 ≤ m)
    (g : BitString ((m - 1) * kbar) → BitString (L * kbar)) (ρ : ℝ) (r' : ℕ)
    (s₁ s₂ : Fin (d + 1) → E) (hs₁ : ∀ k, s₁ k ≠ 0) (hs₂ : ∀ k, s₂ k ≠ 0)
    (ω : ((Fin (d + 1) × Fin r') ↪ T.Kq) × ((Fin (d + 1) × Fin r') → E)) : Prop :=
  ∃ (i : Fin ((h ^ c) ^ d - 1)) (ℓ j : Fin d),
    disambigFail T enc x hm g ρ r' ℓ.castSucc i.val ℓ j (curveCouplingEquiv T r' s₁ hs₁ ω) ∨
    disambigFail T enc x hm g ρ r' (Fin.last d) i.val ℓ j (curveCouplingEquiv T r' s₂ hs₂ ω)

/-- **Claims 19 & 20 uniform union bound** [Umans2003, pp. 18-19] over all `(i, ℓ, j)` for two
coupled curves `(s₁, s₂)`: the density of `coupledBadDisambig` is at most
`8 * d ^ 2 * q ^ d * (L / ρ) * (r * d * h / q) ^ r'`. -/
theorem dens_coupled_badDisambig_le (T : SubfieldTower E h c d) [Fintype T.Kq] [DecidableEq T.Kq]
    {kbar n m L r' : ℕ} {ρ : ℝ} (enc : (Fin d → T.Kq) ≃ BitString kbar) (x : Fin n → Bool)
    (hm : 1 ≤ m) (g : BitString ((m - 1) * kbar) → BitString (L * kbar))
    (hρ : 0 < ρ) (hr' : 1 ≤ r') (hr_le : (d + 1) * r' ≤ h ^ c)
    (h8 : 8 * (L : ℝ) * (((d + 1) * r' * d * h : ℕ) : ℝ) ≤ ρ ^ 2 * (h ^ c : ℝ))
    (s₁ s₂ : Fin (d + 1) → E) (hs₁ : ∀ k, s₁ k ≠ 0) (hs₂ : ∀ k, s₂ k ≠ 0)
    [DecidablePred (coupledBadDisambig T enc x hm g ρ r' s₁ s₂ hs₁ hs₂)] :
    ((Finset.univ.filter (coupledBadDisambig T enc x hm g ρ r' s₁ s₂ hs₁ hs₂)).dens : ℝ) ≤
      8 * (d : ℝ) ^ 2 * ((h ^ c : ℝ) ^ d) * ((L : ℝ) / ρ) *
        ((((d + 1) * r' * d * h : ℕ) : ℝ) / (h ^ c : ℝ)) ^ r' := by
  classical
  set B := (4 * (L : ℝ) / ρ) * ((((d + 1) * r' * d * h : ℕ) : ℝ) / (h ^ c : ℝ)) ^ r'
  have hord_le : (((h ^ c) ^ d - 1 : ℕ) : ℝ) ≤ (h ^ c : ℝ) ^ d := by
    exact_mod_cast Nat.sub_le ((h ^ c) ^ d) 1
  let S (p : Fin ((h ^ c) ^ d - 1) × Fin d × Fin d) :=
    (Finset.univ.filter fun ω =>
      disambigFail T enc x hm g ρ r' p.2.1.castSucc p.1.val p.2.1 p.2.2
        (curveCouplingEquiv T r' s₁ hs₁ ω)) ∪
    (Finset.univ.filter fun ω =>
      disambigFail T enc x hm g ρ r' (Fin.last d) p.1.val p.2.1 p.2.2
        (curveCouplingEquiv T r' s₂ hs₂ ω))
  refine (NNRat.cast_le.mpr
    (Finset.dens_le_dens (t := Finset.univ.biUnion S) fun ω hω => ?_)).trans ?_
  · obtain ⟨i, ℓ, j, h⟩ := (Finset.mem_filter.mp hω).2
    refine Finset.mem_biUnion.mpr ⟨(i, ℓ, j), Finset.mem_univ _, ?_⟩
    rcases h with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  refine (dens_biUnion_const_le S (2 * B) fun p => ?_).trans ?_
  · refine (NNRat.cast_le.mpr (Finset.dens_union_le _ _)).trans ?_
    rw [NNRat.cast_add, Fintype.dens_filter_comp_equiv (curveCouplingEquiv T r' s₁ hs₁)
        (disambigFail T enc x hm g ρ r' p.2.1.castSucc p.1.val p.2.1 p.2.2),
      Fintype.dens_filter_comp_equiv (curveCouplingEquiv T r' s₂ hs₂)
        (disambigFail T enc x hm g ρ r' (Fin.last d) p.1.val p.2.1 p.2.2)]
    have h1 := dens_disambig_fail_le T enc x hm g hρ hr' hr_le h8 p.2.1.castSucc p.1.val p.2.1 p.2.2
    have h2 := dens_disambig_fail_le T enc x hm g hρ hr' hr_le h8 (Fin.last d) p.1.val p.2.1 p.2.2
    linarith
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_mul, mul_assoc]
    have hcalc : (d : ℝ) * (d : ℝ) * (2 * B) = 8 * (d : ℝ) ^ 2 * ((L : ℝ) / ρ) *
        ((((d + 1) * r' * d * h : ℕ) : ℝ) / (h ^ c : ℝ)) ^ r' := by
      simp only [B]
      ring
    rw [hcalc]
    have hnn : 0 ≤ 8 * (d : ℝ) ^ 2 * ((L : ℝ) / ρ) *
        ((((d + 1) * r' * d * h : ℕ) : ℝ) / (h ^ c : ℝ)) ^ r' := by positivity
    exact (mul_le_mul_of_nonneg_right hord_le hnn).trans_eq (by ring)

/-- **Existence of good reference curves** [Umans2003, Section 6.1, pp. 17-19, Claims 18-20]
augmented with Property `(0): C₁(0) ≠ 0`: under the explicit union-bound budget over the exact
without-replacement `(b, v)` coupling, there exists a `GoodReferenceCurves` instance. -/
theorem exists_goodReferenceCurves (T : SubfieldTower E h c d) [Fintype T.Kq] [DecidableEq T.Kq]
    {kbar n m L r' : ℕ} {ρ : ℝ}
    (enc : (Fin d → T.Kq) ≃ BitString kbar) (x : Fin n → Bool) (hm : 1 ≤ m)
    (g : BitString ((m - 1) * kbar) → BitString (L * kbar))
    (hprob : ρ ≤ qaryPredictProb (umansQaryPRGBits T enc x m)
      ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ g)
    (hr' : 1 ≤ r') (hr_even : Even ((d + 1) * r'))
    (h12 : 12 * (((d + 1) * r' : ℕ) : ℝ) ≤ ρ * (h ^ c : ℝ))
    (h8 : 8 * (L : ℝ) * (((d + 1) * r' * d * h : ℕ) : ℝ) ≤ ρ ^ 2 * (h ^ c : ℝ))
    (hunion :
      (1 : ℝ) / ((h ^ c : ℝ) ^ d) +
      4 * (d : ℝ) * ((h ^ c : ℝ) ^ d) * ((1 : ℝ) / 2) ^ (((d + 1) * r') / 2) +
      8 * (d : ℝ) ^ 2 * ((h ^ c : ℝ) ^ d) * ((L : ℝ) / ρ) *
        ((((d + 1) * r' * d * h : ℕ) : ℝ) / (h ^ c : ℝ)) ^ r' < 1) :
    Nonempty (GoodReferenceCurves T enc x hm g ρ r') := by
  classical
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
  have h12' := dens_coupled_badPredict_le T enc x hm g hprob hr' hr_even h12
    (fun _ => 1) (blockScale T) (fun _ => one_ne_zero) (blockScale_ne_zero T)
  have h34' := dens_coupled_badDisambig_le T enc x hm g hρ hr' hr_le h8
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
      hω12 ⟨⟨i % _, Nat.mod_lt i hord_pos⟩, ℓ, Or.inl (by simpa only [← hpow_mod i] using hb)⟩,
    fun i ℓ => by_contra fun hb =>
      hω12 ⟨⟨i % _, Nat.mod_lt i hord_pos⟩, ℓ, Or.inr (by simpa only [← hpow_mod i] using hb)⟩,
    fun i ℓ j P hPdeg hPag hPeq => by_contra fun hne =>
      hω34 ⟨⟨i % _, Nat.mod_lt i hord_pos⟩, ℓ, j, Or.inl ⟨P, hPdeg, hsh_mod _ i ℓ j ▸ hne,
        by simpa only [← hpow_mod i] using hPag, fun u => hsh_mod _ i ℓ j ▸ hPeq u⟩⟩,
    fun i ℓ j P hPdeg hPag hPeq => by_contra fun hne =>
      hω34 ⟨⟨i % _, Nat.mod_lt i hord_pos⟩, ℓ, j, Or.inr ⟨P, hPdeg, hsh_mod _ i ℓ j ▸ hne,
        by simpa only [← hpow_mod i] using hPag, fun u => hsh_mod _ i ℓ j ▸ hPeq u⟩⟩⟩⟩

end ReferenceCurveExistence

/-! ### 6. Concrete non-vacuity and boundary witnesses -/

section Witnesses

-- Non-vacuity witness for the without-replacement falling-factorial inequality and `agreeThresh`.
private example :
    ((3 : ℕ).descFactorial 2 : ℝ) / ((5 : ℕ).descFactorial 2 : ℝ) ≤ ((3 : ℝ) / 5) ^ 2 ∧
    agreeThresh (1 / 2) 10 = 3 := by
  refine ⟨descFactorial_div_le_pow (by decide : 3 ≤ 5) (by decide : 2 ≤ 5), ?_⟩
  rw [agreeThresh_eq, Nat.ceil_eq_iff (by norm_num)]
  norm_num

end Witnesses

end Cslib.Crypto.PRG.Umans
