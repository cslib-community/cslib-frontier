/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Product
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.SubGaussian
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Foundations.Probability.AzumaPi
import CslibFrontier.Probability.HoeffdingStep
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Product.Resample
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# McDiarmid's bounded-differences inequality

A real function of several coordinates has bounded differences `c` when changing coordinate `i`
alone changes its value by at most `c i`. If the coordinates are independent, such a function
concentrates around its mean: it exceeds the mean by `ε`, or falls short of it by `ε`, each with
probability at most `exp (-2 ε² / ∑ i, c i ^ 2)` [McDiarmid, Lemma 1.2][McDiarmid1989]. For a sum
of bounded independent scores this is Hoeffding's inequality [Hoeffding1963].

The proof bounds the moment generating function of `f - 𝔼 f` by `exp (t² ∑ i, c i ^ 2 / 8)`, by
induction on the set of coordinates already averaged out. Averaging out one more coordinate `i`
changes the partial average by a mean-zero amount that lies in an interval of length `c i`, so
Hoeffding's lemma (Mathlib's `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`) bounds its
contribution by `exp (t² c i ^ 2 / 8)`. This is the Doob martingale argument, with the martingale
written as iterated finite averages. The tail bounds are finite-PMF event probabilities;
`HasBoundedDifferences.hasSubgaussianMGF_pi` records the sub-Gaussian bound in Mathlib's form.

## Main definitions

* `Cslib.Probability.HasBoundedDifferences`: changing one coordinate changes the value boundedly.

## Main results

* `Cslib.Probability.hasBoundedDifferences_sum`: sums of bounded coordinate scores.
* `Cslib.Probability.HasBoundedDifferences.ciSup`, `Cslib.Probability.HasBoundedDifferences.expect`:
  pointwise suprema and uniform averages of families with bounded differences.
* `Cslib.Probability.HasBoundedDifferences.sum_pi_mul_exp_le`: the moment generating function
  bound.
* `Cslib.Probability.HasBoundedDifferences.hasSubgaussianMGF_pi`: the sub-Gaussian form.
* `Cslib.Probability.HasBoundedDifferences.pi_ge_mean_add`,
  `Cslib.Probability.HasBoundedDifferences.pi_le_mean_sub`: McDiarmid's inequality for the upper
  and lower tails.
* `Cslib.Probability.HasBoundedDifferences.pi_abs_sub_mean_ge`: the two-sided bound.
* `Cslib.Probability.hasSubgaussianMGF_sub_integral_of_boundedDifferences_pi`: McDiarmid's
  sub-Gaussian bound on arbitrary product probability spaces `Measure.pi μ`.

## References

* [C. McDiarmid, *On the method of bounded differences*][McDiarmid1989], Lemma 1.2
* [W. Hoeffding, *Probability inequalities for sums of bounded random
  variables*][Hoeffding1963]
-/

@[expose] public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Cslib.Probability.PMF
open scoped BigOperators

variable {ι : Type*} [DecidableEq ι] {α : ι → Type*}

/-- A function of several coordinates has bounded differences `c` if changing coordinate `i`
alone changes its value by at most `c i`. -/
def HasBoundedDifferences (f : (∀ i, α i) → ℝ) (c : ι → ℝ) : Prop :=
  ∀ x i (a : α i), |f (Function.update x i a) - f x| ≤ c i

namespace HasBoundedDifferences

variable {f : (∀ i, α i) → ℝ} {c : ι → ℝ}

/-- Negation preserves bounded differences. -/
theorem neg (hf : HasBoundedDifferences f c) : HasBoundedDifferences (fun x => -f x) c :=
  fun x i a => by simpa only [neg_sub_neg, abs_sub_comm] using hf x i a

/-- A pointwise supremum of a family of functions with bounded differences `c` has bounded
differences `c`, provided the family is bounded above at every point. -/
theorem ciSup {κ : Type*} {g : κ → (∀ i, α i) → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hg : ∀ k, HasBoundedDifferences (g k) c) (hbdd : ∀ x, BddAbove (Set.range fun k => g k x)) :
    HasBoundedDifferences (fun x => ⨆ k, g k x) c := by
  intro x i a
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simpa only [Real.iSup_of_isEmpty, sub_self, abs_zero] using hc i
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
  constructor
  · refine ciSup_le fun k => ?_
    linarith [(abs_sub_le_iff.1 (hg k x i a)).1, le_ciSup (hbdd x) k]
  · refine ciSup_le fun k => ?_
    linarith [(abs_sub_le_iff.1 (hg k x i a)).2, le_ciSup (hbdd (Function.update x i a)) k]

/-- A uniform average of functions with bounded differences `c` has bounded differences `c`. -/
theorem expect {κ : Type*} [Fintype κ] {g : κ → (∀ i, α i) → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hg : ∀ k, HasBoundedDifferences (g k) c) :
    HasBoundedDifferences (fun x => 𝔼 k, g k x) c := by
  intro x i a
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simpa only [Finset.univ_eq_empty, Finset.expect_empty] using hc i
  · exact Finset.expect_le Finset.univ_nonempty fun k _ => hg k x i a

end HasBoundedDifferences

/-- A sum of coordinate scores whose `i`-th score varies by at most `c i` has bounded
differences `c`. -/
theorem hasBoundedDifferences_sum [Fintype ι] {score : ∀ i, α i → ℝ} {c : ι → ℝ}
    (hscore : ∀ i a b, |score i a - score i b| ≤ c i) :
    HasBoundedDifferences (fun x => ∑ i, score i (x i)) c := by
  intro x i a
  have hrest : ∑ j ∈ Finset.univ.erase i, score j (Function.update x i a j) =
      ∑ j ∈ Finset.univ.erase i, score j (x j) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  change |∑ j, score j (Function.update x i a j) - ∑ j, score j (x j)| ≤ c i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, hrest,
    add_sub_add_right_eq_sub]
  exact hscore i a (x i)

/-! ### Partial averages -/

/-- The coordinates of `y` outside `s` do not affect `s.piecewise y z`. -/
private theorem piecewise_update_left {s : Finset ι} {i : ι} (hi : i ∉ s) (y z : ∀ i, α i)
    (v : α i) : s.piecewise (Function.update y i v) z = s.piecewise y z :=
  s.piecewise_congr (fun _ hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) ..)
    fun _ _ => rfl

variable [Fintype ι] [∀ i, Fintype (α i)]

/-- Averaging over a product while overwriting the coordinates in `insert i s` is averaging
first over coordinate `i` and then over the coordinates in `s`. -/
private theorem sum_pi_piecewise_insert (p : ∀ i, PMF (α i)) {s : Finset ι} {i : ι}
    (hi : i ∉ s) (x : ∀ i, α i) (F : (∀ i, α i) → ℝ) :
    ∑ y, (pi p y).toReal * F ((insert i s).piecewise y x) =
      ∑ v, (p i v).toReal *
        ∑ y, (pi p y).toReal * F (s.piecewise y (Function.update x i v)) := by
  have hsplit (y : ∀ i, α i) :
      (insert i s).piecewise y x = s.piecewise y (Function.update x i (y i)) := by
    rw [Finset.piecewise_insert, Finset.update_piecewise_of_notMem _ _ _ hi]
  simp only [hsplit]
  conv_lhs => rw [← pi_bind_update p i]
  rw [sum_bind_mul]
  refine Finset.sum_congr rfl fun v _ => congrArg _ ?_
  rw [pi_update_pure, sum_map_mul]
  simp only [Function.update_self, piecewise_update_left hi]

/-- The moment generating function bound after averaging out the coordinates in `s`, with the
remaining coordinates fixed to those of `x`. -/
private theorem sum_mul_exp_piecewise_le {f : (∀ i, α i) → ℝ} {c : ι → ℝ}
    (hf : HasBoundedDifferences f c) (p : ∀ i, PMF (α i)) (t : ℝ) (s : Finset ι)
    (x : ∀ i, α i) :
    ∑ y, (pi p y).toReal * Real.exp (t * (f (s.piecewise y x) -
      ∑ z, (pi p z).toReal * f (s.piecewise z x))) ≤
        Real.exp (t ^ 2 * (∑ i ∈ s, c i ^ 2) / 8) := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.piecewise_empty, ← Finset.sum_mul, sum_toReal, one_mul, sub_self,
      mul_zero, Real.exp_zero, Finset.sum_empty, zero_div, le_refl]
  | insert i s hi ih =>
    let g (v : α i) := ∑ z, (pi p z).toReal * f (s.piecewise z (Function.update x i v))
    have hrange (v w : α i) : g v ≤ g w + c i := by
      have hdiff : g v - g w = ∑ z, (pi p z).toReal *
          (f (s.piecewise z (Function.update x i v)) -
            f (s.piecewise z (Function.update x i w))) := by
        simp only [g, ← Finset.sum_sub_distrib, mul_sub]
      rw [← sub_le_iff_le_add', hdiff]
      refine sum_mul_le _ _ _ fun z => ?_
      rw [← Finset.update_piecewise_of_notMem _ _ _ hi,
        ← Finset.update_piecewise_of_notMem _ _ _ hi,
        ← Function.update_idem w v (s.piecewise z x)]
      exact (le_abs_self _).trans (hf _ i v)
    obtain ⟨least, -, hleast⟩ := Finset.univ.exists_min_image g
      (Finset.univ_nonempty_iff.mpr ⟨(p i).support_nonempty.some⟩)
    have hhoeffding := sum_mul_exp_sub_mean_le (p i) g
      (fun v _ => ⟨hleast v (Finset.mem_univ v), hrange v least⟩) t
    rw [add_sub_cancel_left] at hhoeffding
    have hstep (v : α i) : ∑ y, (pi p y).toReal * Real.exp (t * (f (s.piecewise y
        (Function.update x i v)) - ∑ w, (p i w).toReal * g w)) ≤
          Real.exp (t * (g v - ∑ w, (p i w).toReal * g w)) *
            Real.exp (t ^ 2 * (∑ j ∈ s, c j ^ 2) / 8) := by
      calc
        _ = Real.exp (t * (g v - ∑ w, (p i w).toReal * g w)) * ∑ y, (pi p y).toReal *
            Real.exp (t * (f (s.piecewise y (Function.update x i v)) - g v)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [mul_left_comm, ← Real.exp_add]
          ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_left (ih (Function.update x i v)) (Real.exp_pos _).le
    rw [sum_pi_piecewise_insert p hi x f,
      sum_pi_piecewise_insert p hi x fun z => Real.exp (t * (f z - ∑ v, (p i v).toReal * g v))]
    calc
      _ ≤ ∑ v, (p i v).toReal * (Real.exp (t * (g v - ∑ w, (p i w).toReal * g w)) *
          Real.exp (t ^ 2 * (∑ j ∈ s, c j ^ 2) / 8)) :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hstep v) ENNReal.toReal_nonneg
      _ = (∑ v, (p i v).toReal * Real.exp (t * (g v - ∑ w, (p i w).toReal * g w))) *
          Real.exp (t ^ 2 * (∑ j ∈ s, c j ^ 2) / 8) := by
        simp only [Finset.sum_mul, mul_assoc]
      _ ≤ Real.exp (t ^ 2 * c i ^ 2 / 8) * Real.exp (t ^ 2 * (∑ j ∈ s, c j ^ 2) / 8) :=
        mul_le_mul_of_nonneg_right hhoeffding (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add, Finset.sum_insert hi]
        ring_nf

/-! ### McDiarmid's inequality -/

namespace HasBoundedDifferences

variable {f : (∀ i, α i) → ℝ} {c : ι → ℝ}

/-- **The bounded-differences moment bound.** For independent coordinates, a function with
bounded differences `c` has centered moment generating function at most
`exp (t² ∑ i, c i ^ 2 / 8)`. -/
theorem sum_pi_mul_exp_le (hf : HasBoundedDifferences f c) (p : ∀ i, PMF (α i)) (t : ℝ) :
    ∑ x, (pi p x).toReal * Real.exp (t * (f x - ∑ y, (pi p y).toReal * f y)) ≤
      Real.exp (t ^ 2 * (∑ i, c i ^ 2) / 8) := by
  obtain ⟨x, -⟩ := (pi p).support_nonempty
  simpa only [Finset.piecewise_univ] using sum_mul_exp_piecewise_le hf p t Finset.univ x

/-- A function of independent coordinates with bounded differences `c` is sub-Gaussian about
its mean with variance proxy `∑ i, (c i / 2) ^ 2`. -/
theorem hasSubgaussianMGF_pi [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (hf : HasBoundedDifferences f c) (p : ∀ i, PMF (α i)) :
    HasSubgaussianMGF (fun x => f x - ∑ y, (pi p y).toReal * f y)
      (∑ i, (‖c i‖₊ / 2) ^ 2) (pi p).toMeasure where
  integrable_exp_mul _ := Integrable.of_finite
  mgf_le t := by
    rw [mgf, PMF.integral_eq_sum]
    refine (hf.sum_pi_mul_exp_le p t).trans_eq (congrArg Real.exp ?_)
    simp only [NNReal.coe_sum, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm,
      Real.norm_eq_abs, NNReal.coe_ofNat, div_pow, sq_abs, ← Finset.sum_div]
    ring

/-- **McDiarmid's inequality**, upper tail [McDiarmid, Lemma 1.2][McDiarmid1989]: a function of
independent coordinates with bounded differences `c` satisfying `0 < ∑ i, c i ^ 2` exceeds its mean
by `ε` with probability at most `exp (-2 ε² / ∑ i, c i ^ 2)`. -/
theorem pi_ge_mean_add (hf : HasBoundedDifferences f c) (p : ∀ i, PMF (α i))
    (hc : 0 < ∑ i, c i ^ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    ((pi p).toOuterMeasure {x | (∑ y, (pi p y).toReal * f y) + ε ≤ f x}).toReal ≤
      Real.exp (-2 * ε ^ 2 / ∑ i, c i ^ 2) := by
  let (i : ι) : MeasurableSpace (α i) := ⊤
  have h := (hf.hasSubgaussianMGF_pi p).measure_ge_le hε
  simp only [le_sub_iff_add_le'] at h
  rw [measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
    ((Set.to_countable _).measurableSet)] at h
  refine h.trans_eq (congrArg Real.exp ?_)
  simp only [NNReal.coe_sum, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
    NNReal.coe_ofNat, div_pow, sq_abs, ← Finset.sum_div]
  exact (div_eq_div_iff (by linarith) hc.ne').mpr (by ring)

/-- **McDiarmid's inequality**, lower tail: a function of independent coordinates with bounded
differences `c` satisfying `0 < ∑ i, c i ^ 2` falls below its mean by `ε` with probability at most
`exp (-2 ε² / ∑ i, c i ^ 2)`. -/
theorem pi_le_mean_sub (hf : HasBoundedDifferences f c) (p : ∀ i, PMF (α i))
    (hc : 0 < ∑ i, c i ^ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    ((pi p).toOuterMeasure {x | f x ≤ (∑ y, (pi p y).toReal * f y) - ε}).toReal ≤
      Real.exp (-2 * ε ^ 2 / ∑ i, c i ^ 2) := by
  have h := hf.neg.pi_ge_mean_add p hc hε
  have hevent : {x : ∀ i, α i | (∑ y, (pi p y).toReal * -f y) + ε ≤ -f x} =
      {x | f x ≤ (∑ y, (pi p y).toReal * f y) - ε} := by
    ext x
    simp only [Set.mem_ofPred_eq, mul_neg, Finset.sum_neg_distrib]
    constructor <;> intro h <;> linarith
  rwa [hevent] at h

/-- **McDiarmid's inequality**, two-sided: a function of independent coordinates with bounded
differences `c` satisfying `0 < ∑ i, c i ^ 2` deviates from its mean by `ε` with probability at most
`2 exp (-2 ε² / ∑ i, c i ^ 2)`. -/
theorem pi_abs_sub_mean_ge (hf : HasBoundedDifferences f c) (p : ∀ i, PMF (α i))
    (hc : 0 < ∑ i, c i ^ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    ((pi p).toOuterMeasure {x | ε ≤ |f x - ∑ y, (pi p y).toReal * f y|}).toReal ≤
      2 * Real.exp (-2 * ε ^ 2 / ∑ i, c i ^ 2) := by
  linarith [toOuterMeasure_abs_sub_ge_toReal_le (pi p) f (∑ y, (pi p y).toReal * f y) ε,
    hf.pi_ge_mean_add p hc hε, hf.pi_le_mean_sub p hc hε]

end HasBoundedDifferences

/-! ### Product-measure McDiarmid inequality -/

section MeasurePi

open scoped NNReal

/-- Prefix-spliced Doob average of a measurable function on a product probability space. -/
private noncomputable def prefixAvg {m : ℕ} {α : Fin m → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) (f : (∀ i, α i) → ℝ) (k : ℕ) (v : ∀ i, α i) : ℝ :=
  ∫ w, f (fun j => if j.val < k then v j else w j) ∂Measure.pi μ

private theorem prefixAvg_update_of_le {m : ℕ} {α : Fin m → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) (f : (∀ i, α i) → ℝ) {k : ℕ} {j : Fin m} (hk : k ≤ j.val)
    (v : ∀ i, α i) (z : α j) :
    prefixAvg μ f k (Function.update v j z) = prefixAvg μ f k v :=
  integral_congr_ae (Filter.Eventually.of_forall fun w => congrArg f (funext fun r => by
    by_cases hr : r.val < k
    · have hne : r ≠ j := fun h => by subst h; omega
      simp only [hr, ↓reduceIte, Function.update_of_ne hne]
    · simp only [hr, ↓reduceIte]))

private theorem integral_prefixAvg_succ_update {m : ℕ} {α : Fin m → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (i : Fin m) (v : ∀ j, α j)
    (hint : Integrable (fun w => f (fun j => if j.val < i.val then v j else w j)) (Measure.pi μ)) :
    (∫ z, prefixAvg μ f (i.val + 1) (Function.update v i z) ∂μ i) = prefixAvg μ f i.val v := by
  have hupd (z : α i) (w : ∀ j, α j) :
      (fun j : Fin m => if j.val < i.val + 1 then Function.update v i z j else w j) =
        fun j : Fin m => if j.val < i.val then v j else Function.update w i z j := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · have hiff : j.val < i.val + 1 ↔ j.val < i.val := by
        have : j.val ≠ i.val := fun e => hji (Fin.ext e); omega
      by_cases hj : j.val < i.val
      · simp only [hiff.mpr hj, hj, ↓reduceIte, Function.update_of_ne hji]
      · simp only [mt hiff.mp hj, hj, ↓reduceIte, Function.update_of_ne hji]
  simp_rw [prefixAvg, hupd]
  exact integral_integral_update_swap μ hint i

private theorem abs_sub_le_sum_of_boundedDifferences {m : ℕ} {α : Fin m → Type*}
    {f : (∀ i, α i) → ℝ} {c : Fin m → ℝ} (hdiff : HasBoundedDifferences f c)
    (v v₀ : ∀ i, α i) :
    |f v - f v₀| ≤ ∑ i : Fin m, c i := by
  have hstep (k : ℕ) (hk : k ≤ m) :
      |f (fun j => if j.val < k then v j else v₀ j) - f v₀| ≤
        ∑ j : Fin m with j.val < k, c j := by
    induction k with
    | zero => simp
    | succ k ih =>
      let i : Fin m := ⟨k, hk⟩
      have hupd : (fun j : Fin m => if j.val < k + 1 then v j else v₀ j) =
          Function.update (fun j : Fin m => if j.val < k then v j else v₀ j) i (v i) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [i]
        · have : j.val ≠ k := fun e => hji (Fin.ext e)
          have hiff : j.val < k + 1 ↔ j.val < k := by omega
          simp only [hiff, Function.update_of_ne hji]
      have hfilt : (Finset.univ.filter fun j : Fin m => j.val < k + 1) =
          insert i (Finset.univ.filter fun j : Fin m => j.val < k) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, i]
        omega
      have hi_not : i ∉ Finset.univ.filter fun j : Fin m => j.val < k := by simp [i]
      rw [hupd, hfilt, Finset.sum_insert hi_not]
      calc |f (Function.update (fun j : Fin m => if j.val < k then v j else v₀ j) i (v i)) -
              f v₀|
          ≤ |f (Function.update (fun j : Fin m => if j.val < k then v j else v₀ j) i (v i)) -
              f (fun j : Fin m => if j.val < k then v j else v₀ j)| +
            |f (fun j : Fin m => if j.val < k then v j else v₀ j) - f v₀| := abs_sub_le _ _ _
        _ ≤ c i + ∑ j : Fin m with j.val < k, c j :=
            add_le_add (hdiff _ i (v i)) (ih (Nat.le_of_succ_le hk))
  simpa [Fin.is_lt] using hstep m le_rfl

/-- **McDiarmid's bounded-differences sub-Gaussian inequality on general product probability
spaces** [McDiarmid, Lemma 1.2][McDiarmid1989], extending
`Cslib.Probability.HasBoundedDifferences.hasSubgaussianMGF_pi` from finite PMFs to arbitrary
product probability measures `Measure.pi μ` via `ProbabilityTheory.hasSubgaussianMGF_sum_pi`. -/
theorem hasSubgaussianMGF_sub_integral_of_boundedDifferences_pi {m : ℕ} {α : Fin m → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} {c : Fin m → ℝ≥0} (hf : Measurable f)
    (hdiff : HasBoundedDifferences f fun i => (c i : ℝ)) :
    HasSubgaussianMGF (fun v => f v - ∫ w, f w ∂Measure.pi μ)
      (∑ i : Fin m, (c i / 2) ^ 2) (Measure.pi μ) := by
  let v₀ : ∀ i, α i := fun i => (nonempty_of_isProbabilityMeasure (μ i)).some
  let B : ℝ := |f v₀| + ∑ i : Fin m, (c i : ℝ)
  have hB (v : ∀ i, α i) : |f v| ≤ B := by
    have h := abs_sub_le_sum_of_boundedDifferences hdiff v v₀
    linarith [abs_sub_abs_le_abs_sub (f v) (f v₀)]
  have hsplice_meas (k : ℕ) :
      Measurable (fun p : (∀ i, α i) × (∀ i, α i) =>
        f (fun j => if j.val < k then p.1 j else p.2 j)) :=
    hf.comp (Measurable.of_eval fun j => by
      by_cases hj : j.val < k
      · have h : (fun p : (∀ i, α i) × (∀ i, α i) => if j.val < k then p.1 j else p.2 j) =
            fun p => p.1 j := funext fun _ => by simp only [hj, ↓reduceIte]
        exact h ▸ (measurable_pi_apply j).comp measurable_fst
      · have h : (fun p : (∀ i, α i) × (∀ i, α i) => if j.val < k then p.1 j else p.2 j) =
            fun p => p.2 j := funext fun _ => by simp only [hj, ↓reduceIte]
        exact h ▸ (measurable_pi_apply j).comp measurable_snd)
  have havg_meas (k : ℕ) : Measurable (prefixAvg μ f k) :=
    (hsplice_meas k).stronglyMeasurable.integral_prod_right'.measurable
  have hsplice_int (k : ℕ) (v : ∀ i, α i) :
      Integrable (fun w => f (fun j => if j.val < k then v j else w j)) (Measure.pi μ) :=
    Integrable.of_bound
      ((hsplice_meas k).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun _ => by simpa [Real.norm_eq_abs] using hB _)
  let Y (i : Fin m) (v : ∀ j, α j) : ℝ := prefixAvg μ f (i.val + 1) v - prefixAvg μ f i.val v
  have hadapted : ∀ i j : Fin m, i < j → ∀ v z, Y i (Function.update v j z) = Y i v :=
    fun i j hij v z => by
      simp only [Y, prefixAvg_update_of_le μ f hij v z,
        prefixAvg_update_of_le μ f (Nat.le_of_lt hij) v z]
  have hmean : ∀ i v, ∫ z, Y i (Function.update v i z) ∂μ i = 0 := fun i v => by
    have hint1 : Integrable (fun z => prefixAvg μ f (i.val + 1) (Function.update v i z)) (μ i) :=
      Integrable.of_bound (((havg_meas _).comp
        (measurable_update'.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable B
        (Filter.Eventually.of_forall fun _ => (norm_integral_le_integral_norm _).trans
          ((integral_mono (hsplice_int _ _).norm (integrable_const B)
            fun _ => by simpa [Real.norm_eq_abs] using hB _).trans_eq (by simp)))
    simp_rw [Y, prefixAvg_update_of_le μ f le_rfl v]
    rw [integral_sub hint1 (integrable_const _),
      integral_prefixAvg_succ_update μ i v (hsplice_int i.val v), integral_const]
    simp
  have hrange : ∀ i v, ∃ a : ℝ, ∀ z, Y i (Function.update v i z) ∈ Set.Icc a (a + c i) :=
    fun i v => by
      have : Nonempty (α i) := nonempty_of_isProbabilityMeasure (μ i)
      have hstep (z₁ z₂ : α i) :
          |Y i (Function.update v i z₁) - Y i (Function.update v i z₂)| ≤ c i := by
        dsimp only [Y]
        rw [prefixAvg_update_of_le μ f le_rfl v, prefixAvg_update_of_le μ f le_rfl v,
          sub_sub_sub_cancel_right]
        dsimp only [prefixAvg]
        rw [← integral_sub (hsplice_int _ _) (hsplice_int _ _), ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans
          ((integral_mono ((hsplice_int _ _).sub (hsplice_int _ _)).norm
            (integrable_const (c i : ℝ)) fun w => ?_).trans_eq (by simp))
        have heq : (fun j : Fin m => if j.val < i.val + 1 then Function.update v i z₁ j else w j) =
            Function.update
              (fun j : Fin m =>
                if j.val < i.val + 1 then Function.update v i z₂ j else w j) i z₁ := by
          ext j
          by_cases hji : j = i
          · subst hji; simp
          · simp only [Function.update_of_ne hji]
        rw [Real.norm_eq_abs, Pi.sub_apply, heq]; exact hdiff _ i z₁
      let z₀ : α i := Classical.arbitrary (α i)
      have hbdd : BddBelow (Set.range fun z => Y i (Function.update v i z)) :=
        ⟨Y i (Function.update v i z₀) - c i, by
          rintro _ ⟨z, rfl⟩; linarith [(abs_le.mp (hstep z z₀)).1]⟩
      refine ⟨⨅ z, Y i (Function.update v i z), fun z => ⟨ciInf_le hbdd z, ?_⟩⟩
      linarith [show Y i (Function.update v i z) - c i ≤ ⨅ z', Y i (Function.update v i z') from
        le_ciInf fun z' => by linarith [(abs_le.mp (hstep z z')).2]]
  have htel : (fun v => f v - ∫ w, f w ∂Measure.pi μ) = fun v => ∑ i : Fin m, Y i v := by
    ext v
    rw [Fin.sum_univ_eq_sum_range (fun k => prefixAvg μ f (k + 1) v - prefixAvg μ f k v) m,
      Finset.sum_range_sub (fun k => prefixAvg μ f k v) m]
    simp [prefixAvg]
  exact htel ▸ ProbabilityTheory.hasSubgaussianMGF_sum_pi (μ := μ) (c := c)
    (fun _ => (havg_meas _).sub (havg_meas _)) hadapted hmean hrange

end MeasurePi

end Cslib.Probability
