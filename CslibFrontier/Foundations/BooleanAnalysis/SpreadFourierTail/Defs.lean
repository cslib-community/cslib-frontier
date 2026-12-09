/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.BiasedFourier
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.PMF.KWiseIndependentCoords
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.Spread.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions, Normalized Conjunction Expansion, and `q`-Biased Moment Duality

Core definitions and foundational identities for the `q`-biased (`0 < q < 1`) degree-`≥ k` Fourier
tail of arbitrary signed real-weighted `r`-support-spread families of width-`≤ w` conjunctions
on `ι → Bool`:

* `SignedConjunction` represents a consistent signed conjunction with disjoint positive and
  negative literal sets `pos`, `neg` and real weight `coeff`, and `SpreadFamily ι M w r` bundles
  `M` indexed width-`≤ w` signed conjunctions satisfying the `r`-support-spread condition
  `∑_{T ⊆ supp(c_i)} |c_i.coeff| ≤ r⁻¹ ^ #T` (whose `T = ∅` case is `L¹` normalization `≤ 1`).
  Indexing over `Fin M` rather than passing a single weight function on `Finset ι` lets clauses on
  the same variable support carry distinct literal polarities and weights whose absolute masses sum
  without cancellation; `SpreadFamily.isSpread_suppMass` identifies the pushforward absolute mass
  `SpreadFamily.suppMass` with `Cslib.Probability.Spread.IsSpread r⁻¹`.
* For `0 < q < 1`, using the centered `q`-biased coordinate
  `biasedXi q b = X / q - 1 = -√((1 - q) / q) * biasedBasis q b` (`biasedXi_eq_mul_biasedBasis`),
  the true-`Pr_q`-normalized conjunction indicator expands identically into the `q`-biased Fourier
  sum `signedConjunction_normalizedEval_eq_sum`, splitting cleanly at level `k` into
  `fourierLow F q k + fourierTail F q k` (`normalizedEval_eq_fourierLow_add_fourierTail`) and
  agreeing with the truncation of `biasedFourierCoeff q (normalizedEval F q)` onto `biasedChi q`
  (`biasedFourierCoeff_fourierTail`, [O'Donnell, §8.4, Defs. 8.39–8.40]).
* `biasedXiMoment_bounds` establishes exact coordinate moment domination for both `0 < q ≤ 1/2`
  (`|𝔼[ξ^j]| ≤ u_q * u_q^(j - 2)`) and `1/2 < q < 1` (`|𝔼[ξ^j]| ≤ u_q * 1^(j - 2)`), where
  `u_q = (1 - q) / q`.
* `tWiseBer_of_isKWiseIndependentCoords` shows that any `t`-wise independent coordinate
  distribution (`Cslib.Probability.PMF.IsKWiseIndependentCoords t D`) with `Ber(q)` single-bit
  marginals (`t = 0` included) satisfies `TWiseBer q t D`, and `product_bernoulli_tWiseBer`
  instantiates this on the product coin law `PMF.pi (fun _ => PMF.coin _)`.
* Bitwise negation `x ↦ !x` induces an exact involution (`SpreadFamily.flip`, `flipPMF`) sending
  `fourierTail F q k` to `fourierTail F.flip (1 - q) k` (`fourierTail_flip`) and preserving
  `TWiseBer`, transferring results between `q ∈ (0, 1/2]` and `q ∈ (1/2, 1)` and between positive-
  and negative-literal families.

## Main definitions

* `Cslib.BitString.SignedConjunction`, `Cslib.BitString.SpreadFamily`,
  `Cslib.BitString.SpreadFamily.suppMass`: signed conjunctions, `r`-support-spread width-`≤ w`
  families, and support-pushforward absolute mass.
* `Cslib.BitString.biasedXi`, `Cslib.BitString.biasedXiMoment`: centered `q`-biased coordinate
  (`0 < q < 1`) and its `d`-th `Ber(q)` moment.
* `Cslib.BitString.normalizedEval`, `Cslib.BitString.fourierLow`, `Cslib.BitString.fourierTail`:
  true-`Pr_q`-normalized evaluation (`0 < q < 1`) and its degree-`< k` / degree-`≥ k` Fourier split.
* `Cslib.BitString.TWiseBer`, `Cslib.BitString.productBerPMF`, `Cslib.BitString.flipPMF`:
  `t`-wise independent `Ber(q)` moment factorization, product `PMF.coin` witness, and `PMF.map`
  bitwise-flip pushforward.

## Main results

* `Cslib.BitString.SpreadFamily.isSpread_suppMass`: equivalence of `SpreadFamily.spread` with
  `Cslib.Probability.Spread.IsSpread r⁻¹`.
* `Cslib.BitString.biasedXi_eq_mul_biasedBasis`, `Cslib.BitString.biasedFourierCoeff_fourierTail`:
  bridge to O'Donnell's orthonormal `q`-biased basis `biasedBasis`/`biasedChi`/`biasedFourierCoeff`.
* `Cslib.BitString.signedConjunction_normalizedEval_eq_sum`,
  `Cslib.BitString.normalizedEval_eq_fourierLow_add_fourierTail`: exact `q`-biased Fourier
  expansion (`0 < q < 1`) and level-`k` decomposition of normalized signed conjunctions.
* `Cslib.BitString.biasedXiMoment_bounds`: unified `0 < q ≤ 1/2` and `1/2 < q < 1` coordinate
  moment domination.
* `Cslib.BitString.tWiseBer_of_isKWiseIndependentCoords`,
  `Cslib.BitString.product_bernoulli_tWiseBer`, `Cslib.BitString.fourierTail_flip`,
  `Cslib.BitString.tWiseBer_flipPMF`: coordinate-independence bridge, product `Ber(q)` witness,
  and exact `(q, x) ↔ (1 - q, !x)` duality.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

noncomputable section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*} [DecidableEq ι] {M w : ℕ} {r : ℝ}

/-- Consistent signed conjunction with disjoint positive and negative literal sets. -/
structure SignedConjunction (ι : Type*) where
  /-- Positive literal variables. -/
  pos : Finset ι
  /-- Negative literal variables. -/
  neg : Finset ι
  /-- Positive and negative literal sets are disjoint. -/
  disjoint : Disjoint pos neg
  /-- Signed clause weight. -/
  coeff : ℝ

/-- Variable support `pos ∪ neg` of a signed conjunction. -/
abbrev SignedConjunction.supp (c : SignedConjunction ι) : Finset ι :=
  c.pos ∪ c.neg

/-- Dual signed conjunction obtained by swapping positive and negative literal sets. -/
@[expose] def SignedConjunction.flip (c : SignedConjunction ι) : SignedConjunction ι where
  pos := c.neg
  neg := c.pos
  disjoint := c.disjoint.symm
  coeff := c.coeff

/-- Swapping `pos` and `neg` preserves the variable support of a signed conjunction. -/
theorem SignedConjunction.supp_flip (c : SignedConjunction ι) : c.flip.supp = c.supp := by
  simp only [SignedConjunction.supp, SignedConjunction.flip, union_comm]

/-- True-`Pr_q`-normalized evaluation of a signed conjunction:
`(∏_{v ∈ pos} X_v / q) * (∏_{v ∈ neg} (1 - X_v) / (1 - q))`. -/
@[expose] def SignedConjunction.normalizedEval (c : SignedConjunction ι) (q : ℝ)
    (x : ι → Bool) : ℝ :=
  (∏ v ∈ c.pos, if x v then 1 / q else 0) * (∏ v ∈ c.neg, if x v then 0 else 1 / (1 - q))

/-- `r`-support-spread family of `M` width-`≤ w` signed conjunctions (`T = ∅` gives `L¹ ≤ 1`). -/
structure SpreadFamily (ι : Type*) [DecidableEq ι] (M w : ℕ) (r : ℝ) where
  /-- Clauses of the family. -/
  clauses : Fin M → SignedConjunction ι
  /-- Each clause has support size at most `w`. -/
  width_le : ∀ i, #(clauses i).supp ≤ w
  /-- Spread parameter `r` is strictly positive. -/
  r_pos : 0 < r
  /-- Support-spread condition for every subset `T` (`T = ∅` yields `∑ |coeff| ≤ 1`). -/
  spread : ∀ T, ∑ i ∈ univ.filter (fun i => T ⊆ (clauses i).supp), |(clauses i).coeff| ≤ r⁻¹ ^ #T

/-- Dual `SpreadFamily` obtained by flipping every clause's positive and negative literal sets. -/
@[expose] def SpreadFamily.flip (F : SpreadFamily ι M w r) : SpreadFamily ι M w r where
  clauses := fun i => (F.clauses i).flip
  width_le := fun i => by simpa only [SignedConjunction.supp_flip] using F.width_le i
  r_pos := F.r_pos
  spread := fun T => by
    simpa only [SignedConjunction.supp, SignedConjunction.flip, union_comm] using F.spread T

/-- Pushforward absolute clause mass of `F` onto support sets `J : Finset ι`. -/
@[expose] def SpreadFamily.suppMass (F : SpreadFamily ι M w r) (J : Finset ι) : ℝ :=
  ∑ i ∈ univ.filter (fun i => (F.clauses i).supp = J), |(F.clauses i).coeff|

/-- For `[Fintype ι]`, `F.suppMass` satisfies `Cslib.Probability.Spread.IsSpread r⁻¹`. -/
theorem SpreadFamily.isSpread_suppMass [Fintype ι] (F : SpreadFamily ι M w r) :
    Probability.Spread.IsSpread r⁻¹ F.suppMass := by
  intro T
  have hsum : ∑ J : Finset ι, (if T ⊆ J then F.suppMass J else 0) =
      ∑ i ∈ univ.filter (fun i => T ⊆ (F.clauses i).supp), |(F.clauses i).coeff| := by
    simp only [SpreadFamily.suppMass]
    calc ∑ J : Finset ι, (if T ⊆ J then
          ∑ i ∈ univ.filter (fun i => (F.clauses i).supp = J), |(F.clauses i).coeff| else 0)
        = ∑ J : Finset ι, ∑ i : Fin M,
            if T ⊆ J ∧ (F.clauses i).supp = J then |(F.clauses i).coeff| else 0 := by
          refine sum_congr rfl fun J _ => ?_
          by_cases hT : T ⊆ J
          · simp only [hT, true_and, ↓reduceIte, sum_filter]
          · simp only [hT, false_and, ↓reduceIte, sum_const_zero]
      _ = ∑ i : Fin M, ∑ J : Finset ι,
            if T ⊆ J ∧ (F.clauses i).supp = J then |(F.clauses i).coeff| else 0 := sum_comm
      _ = ∑ i ∈ univ.filter (fun i => T ⊆ (F.clauses i).supp), |(F.clauses i).coeff| := by
          rw [sum_filter]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_eq_single (F.clauses i).supp]
          · by_cases hT : T ⊆ (F.clauses i).supp <;> simp [hT]
          · intro J _ hne
            exact ite_eq_right fun h => hne h.2.symm
          · intro hnot; exact absurd (mem_univ _) hnot
  exact hsum ▸ F.spread T

/-- Setting `T = ∅` in `SpreadFamily.spread` yields `L¹` normalization `∑ |coeff| ≤ 1`. -/
theorem SpreadFamily.l1_le_one (F : SpreadFamily ι M w r) :
    ∑ i, |(F.clauses i).coeff| ≤ 1 := by
  have h0 := F.spread ∅
  simp only [empty_subset, filter_true, card_empty, pow_zero] at h0
  exact h0

/-- Centered `q`-biased coordinate `ξ^{(q)}(b) = X / q - 1` (probability-normalized for
`0 < q < 1`). -/
@[expose] def biasedXi (q : ℝ) (b : Bool) : ℝ :=
  if b then (1 - q) / q else -1

/-- Exact scaling relation to O'Donnell's orthonormal `q`-biased basis
[ODonnell2014, §8.4, Def. 8.39]: `biasedXi q b = -√((1 - q) / q) * biasedBasis q b` for
`0 < q < 1`. -/
theorem biasedXi_eq_mul_biasedBasis {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (b : Bool) :
    biasedXi q b = -√((1 - q) / q) * biasedBasis q b := by
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  cases b
  · rw [biasedXi, ite_eq_right Bool.false_ne_true, biasedBasis_false hq0 hq1]
    rw [neg_mul, ← Real.sqrt_mul (div_pos h1q hq0).le]
    have hmul : (1 - q) / q * (q / (1 - q)) = 1 := by field_simp [hq0.ne', h1q.ne']
    rw [hmul, Real.sqrt_one]
  · rw [biasedXi, ite_eq_left rfl, biasedBasis_true hq0 hq1]
    rw [neg_mul_neg, Real.mul_self_sqrt (div_pos h1q hq0).le]

omit [DecidableEq ι] in
/-- Product scaling between `biasedXi` and O'Donnell's orthonormal `q`-biased character
`biasedChi` [ODonnell2014, §8.4, Def. 8.40]:
`∏ v ∈ S, biasedXi q (x v) = (-√((1 - q) / q)) ^ #S * biasedChi q S x`. -/
theorem prod_biasedXi_eq_mul_biasedChi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (S : Finset ι)
    (x : ι → Bool) :
    ∏ v ∈ S, biasedXi q (x v) = (-√((1 - q) / q)) ^ #S * biasedChi q S x := by
  simp_rw [biasedXi_eq_mul_biasedBasis hq0 hq1, prod_mul_distrib, prod_const]
  rfl

/-- Exact `d`-th moment of `biasedXi q` under `Ber(q)`. -/
@[expose] def biasedXiMoment (q : ℝ) (d : ℕ) : ℝ :=
  q * ((1 - q) / q) ^ d + (1 - q) * (-1) ^ d

/-- True-`Pr_q`-normalized evaluation `∑ i, c_i * ind_i(x) / Pr_q[ind_i]` of `F`. -/
@[expose] def normalizedEval (F : SpreadFamily ι M w r) (q : ℝ) (x : ι → Bool) : ℝ :=
  ∑ i, (F.clauses i).coeff * (F.clauses i).normalizedEval q x

/-- Degree-`< k` `q`-biased Fourier part `P_q^{(< k)}` of `F`. -/
@[expose] def fourierLow (F : SpreadFamily ι M w r) (q : ℝ) (k : ℕ) (x : ι → Bool) : ℝ :=
  ∑ i, (F.clauses i).coeff * ∑ S ∈ (F.clauses i).supp.powerset.filter (#· < k),
    (-(q / (1 - q))) ^ #(S ∩ (F.clauses i).neg) * ∏ v ∈ S, biasedXi q (x v)

/-- True-`Pr_q`-normalized degree-`≥ k` `q`-biased Fourier tail `P_q^{(≥ k)}` of `F`. -/
@[expose] def fourierTail (F : SpreadFamily ι M w r) (q : ℝ) (k : ℕ) (x : ι → Bool) : ℝ :=
  ∑ i, (F.clauses i).coeff * ∑ S ∈ (F.clauses i).supp.powerset.filter (k ≤ #·),
    (-(q / (1 - q))) ^ #(S ∩ (F.clauses i).neg) * ∏ v ∈ S, biasedXi q (x v)

/-- `t`-wise independent `Ber(q)` moment factorization on `biasedXi q`. -/
@[expose] def TWiseBer [Fintype ι] (q : ℝ) (t : ℕ) (D : PMF (ι → Bool)) : Prop :=
  ∀ (U : Finset ι) (d : ι → ℕ), #U ≤ t →
    ∑ x, (D x).toReal * ∏ v ∈ U, biasedXi q (x v) ^ d v = ∏ v ∈ U, biasedXiMoment q (d v)

/-- Exact `q`-biased Fourier expansion of a normalized signed conjunction. -/
theorem signedConjunction_normalizedEval_eq_sum (c : SignedConjunction ι) {q : ℝ}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (x : ι → Bool) :
    c.normalizedEval q x =
      ∑ S ∈ c.supp.powerset,
        (-(q / (1 - q))) ^ #(S ∩ c.neg) * ∏ v ∈ S, biasedXi q (x v) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.2 hq1.symm
  have hpos : ∀ v ∈ c.pos, (if x v then 1 / q else (0 : ℝ)) =
      1 + (if v ∈ c.neg then -(q / (1 - q)) else 1) * biasedXi q (x v) := by
    intro v hv
    have hvn : v ∉ c.neg := Finset.disjoint_left.1 c.disjoint hv
    cases x v <;> simp only [hvn, ↓reduceIte, Bool.false_eq_true, biasedXi, one_mul]
    · ring
    · field_simp [hq0]; ring
  have hneg : ∀ v ∈ c.neg, (if x v then (0 : ℝ) else 1 / (1 - q)) =
      1 + (if v ∈ c.neg then -(q / (1 - q)) else 1) * biasedXi q (x v) := by
    intro v hv
    cases x v <;> simp only [hv, ↓reduceIte, Bool.false_eq_true, biasedXi]
    · field_simp [h1q]; ring
    · field_simp [hq0, h1q]; ring
  rw [SignedConjunction.normalizedEval, prod_congr rfl hpos, prod_congr rfl hneg,
    ← prod_union c.disjoint, Finset.prod_one_add]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_mul_distrib]
  congr 1
  rw [← prod_filter_mul_prod_filter_not S (· ∈ c.neg)]
  have hp1 : ∏ v ∈ S.filter (· ∈ c.neg), (if v ∈ c.neg then -(q / (1 - q)) else (1 : ℝ)) =
      (-(q / (1 - q))) ^ #(S ∩ c.neg) := by
    have hf : S.filter (· ∈ c.neg) = S ∩ c.neg := by ext v; simp only [mem_filter, mem_inter]
    rw [hf, prod_congr rfl fun v hv => ite_eq_left (mem_inter.1 hv).2, prod_const]
  have hp2 : ∏ v ∈ S.filter (· ∉ c.neg), (if v ∈ c.neg then -(q / (1 - q)) else (1 : ℝ)) = 1 :=
    prod_eq_one fun v hv => ite_eq_right (mem_filter.1 hv).2
  rw [hp1, hp2, mul_one]

/-- Exact level-`k` decomposition: `normalizedEval F q = fourierLow F q k + fourierTail F q k`. -/
theorem normalizedEval_eq_fourierLow_add_fourierTail (F : SpreadFamily ι M w r) {q : ℝ}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (k : ℕ) (x : ι → Bool) :
    normalizedEval F q x = fourierLow F q k x + fourierTail F q k x := by
  unfold normalizedEval fourierLow fourierTail
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [signedConjunction_normalizedEval_eq_sum (F.clauses i) hq0 hq1 x, ← mul_add]
  congr 1
  have hsplit := sum_filter_add_sum_filter_not (F.clauses i).supp.powerset (fun S => #S < k)
    (fun S => (-(q / (1 - q))) ^ #(S ∩ (F.clauses i).neg) * ∏ v ∈ S, biasedXi q (x v))
  simpa only [not_lt] using hsplit.symm

private theorem biasedFourierCoeff_subSum_zero [Fintype ι] (F : SpreadFamily ι M w r) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (P : Finset ι → Prop) [DecidablePred P] {S : Finset ι}
    (hS : ¬ P S) :
    biasedFourierCoeff q (fun x => ∑ i, (F.clauses i).coeff *
      ∑ T ∈ (F.clauses i).supp.powerset.filter P,
        (-(q / (1 - q))) ^ #(T ∩ (F.clauses i).neg) * ∏ v ∈ T, biasedXi q (x v)) S = 0 := by
  have hfun : (fun x => ∑ i, (F.clauses i).coeff *
      ∑ T ∈ (F.clauses i).supp.powerset.filter P,
        (-(q / (1 - q))) ^ #(T ∩ (F.clauses i).neg) * ∏ v ∈ T, biasedXi q (x v)) =
      fun x => ∑ i, (F.clauses i).coeff * ∑ T ∈ (F.clauses i).supp.powerset.filter P,
        (-(q / (1 - q))) ^ #(T ∩ (F.clauses i).neg) * (-√((1 - q) / q)) ^ #T *
          biasedChi q T x := by
    funext x
    refine sum_congr rfl fun i _ => congrArg _ (sum_congr rfl fun T _ => ?_)
    rw [prod_biasedXi_eq_mul_biasedChi hq0 hq1 T x]; ring
  rw [hfun]
  simp only [biasedFourierCoeff, bernoulliAverage, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun T hT => ?_
  have hne : T ≠ S := fun h => hS (h ▸ (mem_filter.1 hT).2)
  have ho : ∑ x, bernoulliWeight q x * (biasedChi q T x * biasedChi q S x) = 0 := by
    simpa only [bernoulliAverage, hne, ↓reduceIte] using
      bernoulliAverage_biasedChi_mul_biasedChi hq0 hq1 T S
  calc ∑ x, bernoulliWeight q x * ((F.clauses i).coeff *
          ((-(q / (1 - q))) ^ #(T ∩ (F.clauses i).neg) * (-√((1 - q) / q)) ^ #T *
            biasedChi q T x) * biasedChi q S x)
      = (F.clauses i).coeff * (-(q / (1 - q))) ^ #(T ∩ (F.clauses i).neg) *
          (-√((1 - q) / q)) ^ #T *
            ∑ x, bernoulliWeight q x * (biasedChi q T x * biasedChi q S x) := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [ho, mul_zero]

/-- For `0 < q < 1`, the `q`-biased Fourier coefficients of `fourierTail F q k` match those of
`normalizedEval F q` on sets of size `≥ k` and vanish below `k` [ODonnell2014, §8.4, Def. 8.40]. -/
theorem biasedFourierCoeff_fourierTail [Fintype ι] (F : SpreadFamily ι M w r) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) (S : Finset ι) :
    biasedFourierCoeff q (fourierTail F q k) S =
      if k ≤ #S then biasedFourierCoeff q (normalizedEval F q) S else 0 := by
  have hsplit : ∀ x, normalizedEval F q x = fourierLow F q k x + fourierTail F q k x :=
    fun x => normalizedEval_eq_fourierLow_add_fourierTail F hq0.ne' hq1.ne k x
  by_cases hS : k ≤ #S
  · rw [ite_eq_left hS]
    have horth : biasedFourierCoeff q (fourierLow F q k) S = 0 :=
      biasedFourierCoeff_subSum_zero F hq0 hq1 (#· < k) (by omega)
    have hadd : biasedFourierCoeff q (normalizedEval F q) S =
        biasedFourierCoeff q (fourierLow F q k) S + biasedFourierCoeff q (fourierTail F q k) S := by
      simp only [biasedFourierCoeff, hsplit, add_mul, bernoulliAverage_add]
    rw [hadd, horth, zero_add]
  · rw [ite_eq_right hS]
    exact biasedFourierCoeff_subSum_zero F hq0 hq1 (k ≤ #·) hS

/-- `biasedXiMoment q 0 = 1`. -/
theorem biasedXiMoment_zero (q : ℝ) : biasedXiMoment q 0 = 1 := by
  unfold biasedXiMoment; ring

/-- `biasedXiMoment q 1 = 0` for `q ≠ 0`. -/
theorem biasedXiMoment_one {q : ℝ} (hq : q ≠ 0) : biasedXiMoment q 1 = 0 := by
  unfold biasedXiMoment; field_simp; ring

/-- Exact factorization of `biasedXiMoment q (m + 2)` in terms of `u = (1 - q) / q`. -/
private theorem biasedXiMoment_add_two {q : ℝ} (hq0 : q ≠ 0) (m : ℕ) :
    biasedXiMoment q (m + 2) =
      (1 - q) / q * ((1 - q) * ((1 - q) / q) ^ m + q * (-1) ^ (m + 2)) := by
  unfold biasedXiMoment
  set u := (1 - q) / q
  have hqu : q * u = 1 - q := mul_div_cancel₀ (1 - q) hq0
  have h1 : q * u ^ (m + 2) = u * ((1 - q) * u ^ m) := by
    calc q * u ^ (m + 2) = (q * u) * (u * u ^ m) := by ring
      _ = (1 - q) * (u * u ^ m) := by rw [hqu]
      _ = u * ((1 - q) * u ^ m) := by ring
  have h2 : (1 - q) * (-1) ^ (m + 2) = u * (q * (-1) ^ (m + 2)) := by
    calc (1 - q) * (-1) ^ (m + 2) = (q * u) * (-1) ^ (m + 2) := by rw [hqu]
      _ = u * (q * (-1) ^ (m + 2)) := by ring
  rw [h1, h2, ← mul_add]

/-- Exact coordinate moment domination for both `q ≤ 1/2` (`u_q * u_q^(j - 2)`) and
`1/2 < q` (`u_q * 1^(j - 2)`). -/
theorem biasedXiMoment_bounds {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (q ≤ 1 / 2 → ∀ j ≥ 2, |biasedXiMoment q j| ≤ (1 - q) / q * ((1 - q) / q) ^ (j - 2)) ∧
    (1 / 2 < q → ∀ j ≥ 2, |biasedXiMoment q j| ≤ (1 - q) / q * 1 ^ (j - 2)) := by
  set u := (1 - q) / q
  have hu_pos : 0 < u := div_pos (by linarith) hq0
  have htri : ∀ m : ℕ, |(1 - q) * u ^ m + q * (-1) ^ (m + 2)| ≤ (1 - q) * u ^ m + q := fun m =>
    (abs_add_le _ _).trans_eq (by
      rw [abs_of_nonneg (mul_nonneg (by linarith) (pow_nonneg hu_pos.le m)),
        abs_mul, abs_of_pos hq0, abs_pow, abs_neg, abs_one, one_pow, mul_one])
  refine ⟨fun hq j hj => ?_, fun hq j hj => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have hpow : 1 ≤ u ^ m := one_le_pow₀ ((one_le_div hq0).2 (by linarith))
    rw [Nat.add_sub_cancel, biasedXiMoment_add_two hq0.ne' m, abs_mul, abs_of_pos hu_pos]
    exact mul_le_mul_of_nonneg_left ((htri m).trans (by nlinarith)) hu_pos.le
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have hpow : u ^ m ≤ 1 := pow_le_one₀ hu_pos.le ((div_le_one hq0).2 (by linarith))
    rw [Nat.add_sub_cancel, biasedXiMoment_add_two hq0.ne' m, abs_mul, abs_of_pos hu_pos, one_pow]
    exact mul_le_mul_of_nonneg_left ((htri m).trans (by nlinarith)) hu_pos.le

/-- Bitwise-negation scaling of `biasedXi`: `ξ^{(1 - q)}(!b) = -(q / (1 - q)) * ξ^{(q)}(b)`. -/
theorem biasedXi_one_sub_not {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (b : Bool) :
    biasedXi (1 - q) (!b) = -(q / (1 - q)) * biasedXi q b := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.2 hq1.symm
  cases b
  · simp only [biasedXi, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    field_simp [h1q]; ring
  · simp only [biasedXi, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    field_simp [hq0, h1q]

/-- Bitwise-negation scaling of `biasedXiMoment`:
`(-(q / (1 - q))) ^ d * biasedXiMoment q d = biasedXiMoment (1 - q) d`. -/
theorem biasedXiMoment_one_sub {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (d : ℕ) :
    (-(q / (1 - q))) ^ d * biasedXiMoment q d = biasedXiMoment (1 - q) d := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.2 hq1.symm
  unfold biasedXiMoment
  rw [mul_add, mul_left_comm _ q, ← mul_pow, mul_left_comm _ (1 - q), ← mul_pow]
  have h1 : -(q / (1 - q)) * ((1 - q) / q) = -1 := by field_simp [hq0, h1q]
  have h2 : -(q / (1 - q)) * (-1) = (1 - (1 - q)) / (1 - q) := by field_simp [h1q]; ring
  rw [h1, h2, sub_sub_cancel, add_comm]

/-- Exact `(q, x) ↔ (1 - q, !x)` duality for `fourierTail` on arbitrary signed families. -/
theorem fourierTail_flip (F : SpreadFamily ι M w r) {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (k : ℕ) (x : ι → Bool) :
    fourierTail F q k x = fourierTail F.flip (1 - q) k (fun v => !x v) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.2 hq1.symm
  unfold fourierTail
  refine sum_congr rfl fun i _ => ?_
  simp only [SpreadFamily.flip, SignedConjunction.supp_flip]
  have hcoeff : (F.clauses i).flip.coeff = (F.clauses i).coeff := rfl
  have hneg_flip : (F.clauses i).flip.neg = (F.clauses i).pos := rfl
  rw [hcoeff, hneg_flip]
  congr 1
  refine sum_congr rfl fun S hS => ?_
  have hSA : S ⊆ (F.clauses i).pos ∪ (F.clauses i).neg := mem_powerset.1 (mem_filter.1 hS).1
  have hsplit : S = (S ∩ (F.clauses i).pos) ∪ (S ∩ (F.clauses i).neg) := by
    rw [← inter_union_distrib_left, inter_eq_left.2 hSA]
  have hdisj : Disjoint (S ∩ (F.clauses i).pos) (S ∩ (F.clauses i).neg) :=
    (F.clauses i).disjoint.mono inter_subset_right inter_subset_right
  have hprod_flip : ∏ v ∈ S, biasedXi (1 - q) (!x v) =
      (-(q / (1 - q))) ^ #S * ∏ v ∈ S, biasedXi q (x v) := by
    simp_rw [biasedXi_one_sub_not hq0 hq1, prod_mul_distrib, prod_const]
  have hcard : #S = #(S ∩ (F.clauses i).pos) + #(S ∩ (F.clauses i).neg) := by
    conv_lhs => rw [hsplit]
    exact card_union_of_disjoint hdisj
  have hinv : (-((1 - q) / (1 - (1 - q)))) * (-(q / (1 - q))) = 1 := by
    field_simp [hq0, h1q]; ring
  rw [hprod_flip, hcard, pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow, hinv, one_pow, one_mul]

/-- Product `Ber(q)` distribution on `ι → Bool` built from `PMF.pi` and `PMF.coin`. -/
abbrev productBerPMF [Fintype ι] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF (ι → Bool) :=
  Probability.PMF.pi (fun _ : ι => Probability.PMF.coin ⟨q, hq0, hq1⟩)

/-- Any `t`-wise independent coordinate law (`IsKWiseIndependentCoords t D`, `t = 0` included)
with `Ber(q)` marginals satisfies `TWiseBer q t D`. -/
theorem tWiseBer_of_isKWiseIndependentCoords [Fintype ι] {q : ℝ} {t : ℕ}
    {D : PMF (ι → Bool)} (hdep : Probability.PMF.IsKWiseIndependentCoords t D)
    (hmarg : ∀ v : ι, (D.toOuterMeasure {x | x v = true}).toReal = q) :
    TWiseBer q t D := by
  classical
  have htoR (p : (ι → Bool) → Prop) [DecidablePred p] :
      (D.toOuterMeasure {x | p x}).toReal = ∑ x ∈ univ.filter p, (D x).toReal := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype,
      ← ENNReal.toReal_sum (fun x _ => D.apply_ne_top x)]
    congr 1
    rw [Finset.sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : p x <;> simp [Set.indicator, hx]
  have hsingle (v : ι) (b : Bool) :
      (D.toOuterMeasure {x | x v = b}).toReal = if b then q else 1 - q := by
    cases b
    · rw [ite_eq_right Bool.false_ne_true, htoR]
      have hadd : (∑ x ∈ univ.filter (fun x : ι → Bool => x v = false), (D x).toReal) +
          (∑ x ∈ univ.filter (fun x : ι → Bool => x v = true), (D x).toReal) = 1 := by
        simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
        rw [← Probability.PMF.sum_toReal D]
        refine sum_congr rfl fun x _ => ?_
        cases x v <;> simp
      have hq : ∑ x ∈ univ.filter (fun x : ι → Bool => x v = true), (D x).toReal = q :=
        (htoR (fun x => x v = true)).symm.trans (hmarg v)
      linarith
    · rw [ite_eq_left rfl]; exact hmarg v
  intro U d hU
  let restr : (ι → Bool) → (U → Bool) := fun x v => x v.val
  let extA : (U → Bool) → (ι → Bool) := fun a i => if hi : i ∈ U then a ⟨i, hi⟩ else false
  have hmaps : ∀ x ∈ (univ : Finset (ι → Bool)), restr x ∈ (univ : Finset (U → Bool)) :=
    fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfib (a : U → Bool) :
      ∑ x ∈ univ.filter (fun x : ι → Bool => restr x = a),
          (D x).toReal * ∏ v ∈ U, biasedXi q (x v) ^ d v =
        ∏ v : U, (if a v then q else 1 - q) * biasedXi q (a v) ^ d v.val := by
    have hval : ∀ x ∈ univ.filter (fun x : ι → Bool => restr x = a),
        (D x).toReal * ∏ v ∈ U, biasedXi q (x v) ^ d v =
        (D x).toReal * ∏ v : U, biasedXi q (a v) ^ d v.val := fun x hx => by
      have hax : ∀ v : U, x v.val = a v := congrFun (mem_filter.1 hx).2
      congr 1
      rw [← Finset.prod_coe_sort U (fun v => biasedXi q (x v) ^ d v)]
      exact prod_congr rfl fun v _ => by rw [hax v]
    rw [sum_congr rfl hval, ← sum_mul]
    have hfset : univ.filter (fun x : ι → Bool => restr x = a) =
        univ.filter (fun x : ι → Bool => ∀ i ∈ U, x i = extA a i) := by
      ext x; simp only [mem_filter, mem_univ, true_and, funext_iff, restr, extA, Subtype.forall]
      refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
      · simp only [hi, ↓reduceDIte]; exact h i hi
      · have hi' := h i hi; simp only [hi, ↓reduceDIte] at hi'; exact hi'
    have hprob : ∑ x ∈ univ.filter (fun x : ι → Bool => restr x = a), (D x).toReal =
        ∏ v : U, (if a v then q else 1 - q) := by
      rw [hfset, ← htoR, hdep U hU (extA a), ENNReal.toReal_prod,
        ← Finset.prod_coe_sort U (fun i => (D.toOuterMeasure {f | f i = extA a i}).toReal)]
      exact prod_congr rfl fun v _ => by
        have hv := v.property
        simp only [extA, hv, ↓reduceDIte, hsingle v.val (a v)]
    rw [hprob, prod_mul_distrib, mul_comm]
  simp_rw [hfib]
  rw [← Fintype.prod_sum (fun (v : U) (b : Bool) => (if b then q else 1 - q) *
    biasedXi q b ^ d v.val)]
  have hcoord (v : U) :
      ∑ b : Bool, (if b then q else 1 - q) * biasedXi q b ^ d v.val =
        biasedXiMoment q (d v.val) := by
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, biasedXi, biasedXiMoment]
  simp_rw [hcoord]
  exact Finset.prod_coe_sort U (fun i => biasedXiMoment q (d i))

/-- Product `PMF.coin` (`productBerPMF`) satisfies `TWiseBer q t` for every `t`. -/
theorem product_bernoulli_tWiseBer [Fintype ι] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : ℕ) :
    TWiseBer q t (productBerPMF (ι := ι) hq0 hq1) := by
  intro U d _
  have htoR (x : ι → Bool) :
      ((productBerPMF (ι := ι) hq0 hq1) x).toReal = ∏ i, if x i then q else 1 - q := by
    simp only [productBerPMF, Probability.PMF.pi_apply, ENNReal.toReal_prod,
      Probability.PMF.coin_apply_toReal]
  simp_rw [htoR]
  have hfac (x : ι → Bool) :
      (∏ i, if x i then q else 1 - q) * (∏ v ∈ U, biasedXi q (x v) ^ d v) =
      ∏ i, (if x i then q else 1 - q) * (if i ∈ U then biasedXi q (x i) ^ d i else 1) := by
    rw [prod_mul_distrib, prod_ite_mem, univ_inter]
  simp_rw [hfac]
  rw [← Fintype.prod_sum
    (fun (i : ι) (b : Bool) =>
      (if b then q else 1 - q) * (if i ∈ U then biasedXi q b ^ d i else 1))]
  have hcoord (i : ι) :
      ∑ b : Bool, (if b then q else 1 - q) * (if i ∈ U then biasedXi q b ^ d i else 1) =
      if i ∈ U then biasedXiMoment q (d i) else 1 := by
    by_cases hi : i ∈ U
    · simp only [hi, ↓reduceIte, Fintype.sum_bool, Bool.false_eq_true, biasedXi, biasedXiMoment]
    · simp only [hi, ↓reduceIte, mul_one, Fintype.sum_bool, Bool.false_eq_true, add_sub_cancel]
  simp_rw [hcoord, prod_ite_mem, univ_inter]

/-- Bitwise-negation pushforward `D.map (fun x v => !x v)`. -/
abbrev flipPMF (D : PMF (ι → Bool)) : PMF (ι → Bool) :=
  D.map (fun x v => !x v)

/-- Reindexing expectation under `flipPMF D` back to `D` via `Cslib.Probability.PMF.sum_map_mul`. -/
theorem sum_flipPMF_mul [Fintype ι] (D : PMF (ι → Bool)) (f : (ι → Bool) → ℝ) :
    ∑ x, (flipPMF D x).toReal * f x = ∑ y, (D y).toReal * f (fun v => !y v) :=
  Probability.PMF.sum_map_mul D (fun x v => !x v) f

/-- Bitwise negation preserves `TWiseBer`, sending rate `q` to `1 - q`. -/
theorem tWiseBer_flipPMF [Fintype ι] {q : ℝ} {t : ℕ} {D : PMF (ι → Bool)}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hD : TWiseBer q t D) :
    TWiseBer (1 - q) t (flipPMF D) := by
  intro U d hU
  rw [sum_flipPMF_mul]
  have hscale (y : ι → Bool) : ∏ v ∈ U, biasedXi (1 - q) (!y v) ^ d v =
      (∏ v ∈ U, (-(q / (1 - q))) ^ d v) * ∏ v ∈ U, biasedXi q (y v) ^ d v := by
    simp_rw [biasedXi_one_sub_not hq0 hq1, mul_pow, prod_mul_distrib]
  simp_rw [hscale, mul_left_comm _ (∏ v ∈ U, (-(q / (1 - q))) ^ d v)]
  rw [← mul_sum, hD U d hU, ← prod_mul_distrib]
  exact prod_congr rfl fun v _ => biasedXiMoment_one_sub hq0 hq1 (d v)

end Cslib.BitString
