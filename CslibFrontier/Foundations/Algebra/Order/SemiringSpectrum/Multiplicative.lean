/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.Ring.Real
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Order.Compact

/-!
# Multiplicative points of compact convex sets of normalized functions

Let `S` be a commutative monoid with zero and `K` a nonempty compact convex set of functions
`f : S → ℝ` with `f 0 = 0` and `f 1 = 1`, pointwise bounded, bounded below by a positive constant
at each nonzero element, and closed under the normalized multiplications
`f ↦ (x ↦ f (z * x) / f z)` for `z ≠ 0`. Then `K` contains a multiplicative function
(`Cslib.SemiringSpectrum.exists_mul_of_isCompact_convex`).

The proof needs no general fixed-point theorem.

* For one `z`, weighted averages `∑ k ≤ n, f₀ (z ^ k * x) / s ^ k` of the orbit of `f₀`, with `s`
  just below the exponential growth rate `r` of `f₀ (z ^ k)`, are approximate eigenvectors:
  `f (z * x) ≈ r * f x`. Compactness gives an exact one, which is multiplicative at `z`.
* Fixing the eigenvalue at one `z` cuts out a compact convex slice of `K` that is still closed
  under every normalized multiplication. Slicing repeatedly makes a function multiplicative at
  finitely many elements, and compactness then gives one multiplicative at all of them.

## Main results

* `Cslib.SemiringSpectrum.exists_mul_of_isCompact_convex`.

## References

* [OpenAI2026EuclideanSpectrum], §2.4, proof of Lemma 2.2
-/

public section

namespace Cslib.SemiringSpectrum

open Set Finset

/-! ### Geometric growth rates of a scalar sequence -/

/-- A geometrically weighted partial sum `∑ k ≤ n, a k / s ^ k`. -/
private noncomputable def weightedSum (a : ℕ → ℝ) (s : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), a k / s ^ k

private theorem weightedSum_succ (a : ℕ → ℝ) (s : ℝ) (n : ℕ) :
    weightedSum a s (n + 1) = weightedSum a s n + a (n + 1) / s ^ (n + 1) :=
  sum_range_succ _ _

private theorem weightedSum_mono {a : ℕ → ℝ} {s : ℝ} (ha : ∀ n, 0 ≤ a n) (hs : 0 < s) :
    Monotone (weightedSum a s) :=
  monotone_nat_of_le_succ fun n => by
    rw [weightedSum_succ]
    exact le_add_of_nonneg_right (div_nonneg (ha _) (pow_pos hs _).le)

private theorem one_le_weightedSum {a : ℕ → ℝ} {s : ℝ} (ha : ∀ n, 0 ≤ a n) (ha0 : 1 ≤ a 0)
    (hs : 0 < s) (n : ℕ) : 1 ≤ weightedSum a s n :=
  (show 1 ≤ weightedSum a s 0 by simpa [weightedSum] using ha0).trans
    (weightedSum_mono ha hs n.zero_le)

/-- A faster geometric sequence is not dominated by a slower one. -/
private theorem not_geometric_le {u v A B : ℝ} (hv : 0 < v) (hvu : v < u) (hA : 0 < A) :
    ¬∀ n : ℕ, A * u ^ n ≤ B * v ^ n := by
  intro h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B / A) ((one_lt_div hv).mpr hvu)
  rw [div_pow, div_lt_div_iff₀ hA (pow_pos hv n)] at hn
  linarith [h n]

/-- The rates `t` with `a n ≤ C * t ^ n` for some `C > 0`. -/
private def rates (a : ℕ → ℝ) : Set ℝ :=
  {t | 0 < t ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, a n ≤ C * t ^ n}

private theorem bddBelow_rates (a : ℕ → ℝ) : BddBelow (rates a) :=
  ⟨0, fun _ h => h.1.le⟩

private theorem mem_rates_of_lt {a : ℕ → ℝ} (hne : (rates a).Nonempty) {t : ℝ}
    (ht : sInf (rates a) < t) : t ∈ rates a := by
  obtain ⟨q, hq, hqt⟩ := (csInf_lt_iff (bddBelow_rates a) hne).mp ht
  obtain ⟨hq0, C, hC, h⟩ := hq
  exact ⟨hq0.trans hqt, C, hC, fun n =>
    (h n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0.le hqt.le n) hC.le)⟩

/-- Below the critical rate the weighted sums are unbounded. -/
private theorem weightedSum_unbounded {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (ha0 : 1 ≤ a 0) {s : ℝ}
    (hs : 0 < s) (hsr : s < sInf (rates a)) (L : ℝ) : ∃ n, L < weightedSum a s n := by
  by_contra! h
  have hL : 0 < L := zero_lt_one.trans_le ((one_le_weightedSum ha ha0 hs 0).trans (h 0))
  refine hsr.not_ge (csInf_le (bddBelow_rates a) ⟨hs, L, hL, fun n => ?_⟩)
  have := (single_le_sum (fun k _ => div_nonneg (ha k) (pow_pos hs k).le)
    (self_mem_range_succ n)).trans (h n)
  rwa [div_le_iff₀ (pow_pos hs n)] at this

/-- Just below the critical rate there are weighted sums of any size whose last term is a small
fraction of the sum. -/
private theorem exists_small_last {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (ha0 : 1 ≤ a 0)
    (hne : (rates a).Nonempty) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (hsr : s < sInf (rates a)) (hgap : sInf (rates a) < s * (1 + ε)) (L : ℝ) :
    ∃ n, L < weightedSum a s n ∧ a (n + 1) / s ^ (n + 1) < ε * weightedSum a s n := by
  by_contra! hnot
  set r := sInf (rates a)
  set u := s * (1 + ε)
  obtain ⟨ht0, C, hC, hCb⟩ := mem_rates_of_lt hne (show r < (r + u) / 2 by linarith)
  obtain ⟨N, hN⟩ := weightedSum_unbounded ha ha0 hs hsr L
  have hW := weightedSum_mono ha hs
  have hlast (k : ℕ) : ε * weightedSum a s (N + k) ≤ a (N + k + 1) / s ^ (N + k + 1) :=
    hnot _ (hN.trans_le (hW (N.le_add_right k)))
  have hgrowth (k : ℕ) : weightedSum a s N * (1 + ε) ^ k ≤ weightedSum a s (N + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, weightedSum_succ, pow_succ, ← mul_assoc]
      nlinarith [hlast k]
  have hpos : 0 < weightedSum a s N := zero_lt_one.trans_le (one_le_weightedSum ha ha0 hs N)
  refine not_geometric_le (B := C * ((r + u) / 2) ^ (N + 1)) ht0
    (show (r + u) / 2 < u by linarith)
    (show 0 < ε * weightedSum a s N * s ^ (N + 1) by positivity) fun k => ?_
  calc ε * weightedSum a s N * s ^ (N + 1) * u ^ k
      = ε * (weightedSum a s N * (1 + ε) ^ k) * s ^ (N + k + 1) := by
        simp only [u, mul_pow, pow_add]; ring
    _ ≤ ε * weightedSum a s (N + k) * s ^ (N + k + 1) := by gcongr; exact hgrowth k
    _ ≤ a (N + k + 1) := (le_div_iff₀ (pow_pos hs _)).mp (hlast k)
    _ ≤ C * ((r + u) / 2) ^ (N + k + 1) := hCb _
    _ = C * ((r + u) / 2) ^ (N + 1) * ((r + u) / 2) ^ k := by ring

/-- The scalar input of the fixed-point argument: a rate `r`, fixed in advance, and weights at
rates `s` arbitrarily close below `r`, with arbitrarily large mass and small last term. -/
private theorem exists_approximate_weights {a : ℕ → ℝ} {δ M : ℝ} (hδ : 0 < δ)
    (ha : ∀ n, δ ^ n ≤ a n) (haM : ∀ n, a n ≤ M ^ n) :
    ∃ r, 0 < r ∧ r ≤ M ∧ ∀ ε, 0 < ε → ∀ L, ∃ s n, 0 < s ∧ s < r ∧ r - s < ε ∧
      L < weightedSum a s n ∧ a (n + 1) / s ^ (n + 1) < ε * weightedSum a s n := by
  have ha' (n : ℕ) : 0 ≤ a n := (pow_pos hδ n).le.trans (ha n)
  have ha0 : 1 ≤ a 0 := by simpa using ha 0
  have hM : 0 < M := by
    have := (ha 1).trans (haM 1)
    rw [pow_one, pow_one] at this
    exact hδ.trans_le this
  have hMr : M ∈ rates a := ⟨hM, 1, one_pos, by simpa using haM⟩
  have hne : (rates a).Nonempty := ⟨M, hMr⟩
  have hδr : δ ≤ sInf (rates a) := le_csInf hne fun t ⟨ht0, C, _, h⟩ => le_of_not_gt fun htδ =>
    not_geometric_le ht0 htδ one_pos fun n => by simpa using (ha n).trans (h n)
  set r := sInf (rates a)
  have hr0 : 0 < r := hδ.trans_le hδr
  refine ⟨r, hr0, csInf_le (bddBelow_rates a) hMr, fun ε hε L => ?_⟩
  set e := min (ε / (2 * r)) (ε / 2)
  have he0 : 0 < e := by positivity
  have hre : r * e ≤ ε / 2 := by
    have := (le_div_iff₀ (by positivity)).mp (min_le_left (ε / (2 * r)) (ε / 2))
    linarith
  have hee : e ≤ ε / 2 := min_le_right _ _
  set s := r / (1 + e)
  have hs : 0 < s := by positivity
  have hse : s * (1 + e) = r := div_mul_cancel₀ r (by positivity)
  have hsr : s < r := by nlinarith
  obtain ⟨n, h⟩ := exists_small_last ha' ha0 hne hs hε hsr (by nlinarith) L
  exact ⟨s, n, hs, hsr, by nlinarith, h⟩

/-! ### Orbits of normalized multiplication -/

variable {S : Type*} [CommMonoidWithZero S]

/-- Normalized multiplication by `z`. -/
private noncomputable def projective (z : S) (f : S → ℝ) : S → ℝ :=
  fun x => f (z * x) / f z

/-- The orbit of `f₀` under normalized multiplication by `z`. -/
private noncomputable def orbit (z : S) (f₀ : S → ℝ) : ℕ → S → ℝ
  | 0 => f₀
  | n + 1 => projective z (orbit z f₀ n)

/-- Undoing the normalizations along the orbit. -/
private theorem orbit_normalized {z : S} {f₀ : S → ℝ} (h1 : f₀ 1 = 1)
    (hz : ∀ n, orbit z f₀ n z ≠ 0) (n : ℕ) (x : S) :
    f₀ (z ^ n * x) = f₀ (z ^ n) * orbit z f₀ n x := by
  induction n generalizing x with
  | zero => simp [orbit, h1]
  | succ n ih =>
    have hm : f₀ (z ^ (n + 1)) = f₀ (z ^ n) * orbit z f₀ n z := by
      simpa [pow_succ] using ih z
    calc f₀ (z ^ (n + 1) * x) = f₀ (z ^ n * (z * x)) := by rw [pow_succ, mul_assoc]
      _ = f₀ (z ^ n) * orbit z f₀ n (z * x) := ih _
      _ = f₀ (z ^ (n + 1)) * orbit z f₀ (n + 1) x := by
        rw [hm]
        simp only [orbit, projective]
        field_simp [hz n]

/-- The error of an approximate eigenvector, as an explicit inequality between real numbers. -/
private theorem abs_sub_le_of_residual {t u v w q d s r M B η : ℝ}
    (hu : u ∈ Icc 0 B) (hv : v ∈ Icc 0 B) (hw : w ∈ Icc 0 B) (hq : q ∈ Icc 0 η)
    (hd : d ∈ Icc 0 η) (hs : s ∈ Icc 0 M) (hr : r - s ∈ Icc 0 η)
    (hres : t - s * u = s * (q * v - d * w)) : |t - r * u| ≤ (2 * M + 1) * η * B := by
  have hη : 0 ≤ η := hq.1.trans hq.2
  have hqv : q * v ≤ η * B := mul_le_mul hq.2 hv.2 hv.1 hη
  have hdw : d * w ≤ η * B := mul_le_mul hd.2 hw.2 hw.1 hη
  have h1 : s * (q * v) ≤ M * (η * B) :=
    mul_le_mul hs.2 hqv (mul_nonneg hq.1 hv.1) (hs.1.trans hs.2)
  have h2 : s * (d * w) ≤ M * (η * B) :=
    mul_le_mul hs.2 hdw (mul_nonneg hd.1 hw.1) (hs.1.trans hs.2)
  have h3 : (r - s) * u ≤ η * B := mul_le_mul hr.2 hu.2 hu.1 hη
  have h4 : 0 ≤ s * (q * v) := mul_nonneg hs.1 (mul_nonneg hq.1 hv.1)
  have h5 : 0 ≤ s * (d * w) := mul_nonneg hs.1 (mul_nonneg hd.1 hw.1)
  have h6 : 0 ≤ (r - s) * u := mul_nonneg hr.1 hu.1
  rw [abs_le]
  constructor <;> nlinarith

/-- A nonempty compact convex set of normalized functions that is closed under normalized
multiplication by `z` contains a function multiplicative at `z`. -/
private theorem exists_mul_at (K : Set (S → ℝ)) (z : S) (B : S → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hK : K.Nonempty) (hcompact : IsCompact K) (hconvex : Convex ℝ K)
    (hunit : ∀ f ∈ K, f 1 = 1) (hbound : ∀ f ∈ K, ∀ x, f x ∈ Icc 0 (B x))
    (hlower : ∀ f ∈ K, δ ≤ f z) (hinv : MapsTo (projective z) K K) :
    ∃ f ∈ K, ∀ x, f (z * x) = f z * f x := by
  obtain ⟨f₀, hf₀⟩ := hK
  have h1 := hunit f₀ hf₀
  have hB (x : S) : 0 ≤ B x := (hbound f₀ hf₀ x).1.trans (hbound f₀ hf₀ x).2
  have ho (n : ℕ) : orbit z f₀ n ∈ K := by
    induction n with
    | zero => exact hf₀
    | succ n ih => exact hinv ih
  have hz (n : ℕ) : orbit z f₀ n z ≠ 0 := (hδ.trans_le (hlower _ (ho n))).ne'
  -- The masses `f₀ (z ^ n)` grow at least like `δ ^ n` and at most like `B z ^ n`.
  have hmass (n : ℕ) : f₀ (z ^ (n + 1)) = f₀ (z ^ n) * orbit z f₀ n z := by
    simpa [pow_succ] using orbit_normalized h1 hz n z
  have hlo (n : ℕ) : δ ^ n ≤ f₀ (z ^ n) := by
    induction n with
    | zero => simp [h1]
    | succ n ih =>
      rw [hmass, pow_succ]
      exact mul_le_mul ih (hlower _ (ho n)) hδ.le ((pow_pos hδ n).le.trans ih)
  have hhi (n : ℕ) : f₀ (z ^ n) ≤ B z ^ n := by
    induction n with
    | zero => simp [h1]
    | succ n ih =>
      rw [hmass, pow_succ]
      exact mul_le_mul ih (hbound _ (ho n) z).2 (hbound _ (ho n) z).1 (pow_nonneg (hB z) n)
  obtain ⟨r, hr0, hrM, hweights⟩ := exists_approximate_weights hδ hlo hhi
  -- Weighted averages of the orbit are approximate eigenvectors with eigenvalue `r`.
  have happrox (ε : ℝ) (hε : 0 < ε) : ∃ f ∈ K, ∀ x, |f (z * x) - r * f x| ≤ ε * B x := by
    set η := ε / (2 * B z + 1)
    have hη : 0 < η := div_pos hε (by linarith [hB z])
    have hηε : (2 * B z + 1) * η = ε := mul_div_cancel₀ _ (by linarith [hB z])
    obtain ⟨s, n, hs, hsr, hrs, hlarge, hlast⟩ := hweights η hη (1 / η)
    set W := weightedSum (fun k => f₀ (z ^ k)) s n
    have hW : 0 < W := one_pos.trans_le
      (one_le_weightedSum (fun k => (pow_pos hδ k).le.trans (hlo k)) (by simp [h1]) hs n)
    let w (k : ℕ) := f₀ (z ^ k) / s ^ k
    let f : S → ℝ := (range (n + 1)).centerMass w (orbit z f₀)
    have hf : f ∈ K := hconvex.centerMass_mem (fun k _ => div_nonneg
      ((pow_pos hδ k).le.trans (hlo k)) (pow_pos hs k).le) hW fun k _ => ho k
    have hfx (x : S) : f x = (∑ k ∈ range (n + 1), f₀ (z ^ k * x) / s ^ k) / W := by
      simp only [f, centerMass, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, w,
        orbit_normalized h1 hz]
      rw [div_eq_inv_mul]
      exact congrArg₂ _ rfl (sum_congr rfl fun k _ => by ring)
    refine ⟨f, hf, fun x => ?_⟩
    have hres : f (z * x) - s * f x = s * ((f₀ (z ^ (n + 1)) / s ^ (n + 1) / W) *
        orbit z f₀ (n + 1) x - 1 / W * f₀ x) := by
      have hshift : ∑ k ∈ range (n + 1), f₀ (z ^ k * (z * x)) / s ^ k =
          s * ∑ k ∈ range (n + 1), f₀ (z ^ (k + 1) * x) / s ^ (k + 1) := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [← mul_assoc, ← pow_succ, pow_succ s]
        field_simp
      have htel := sum_range_succ' (fun k => f₀ (z ^ k * x) / s ^ k) (n + 1)
      rw [sum_range_succ] at htel
      simp only [pow_zero, one_mul, div_one] at htel
      have hsum : ∑ k ∈ range (n + 1), f₀ (z ^ (k + 1) * x) / s ^ (k + 1) =
          ∑ k ∈ range (n + 1), f₀ (z ^ k * x) / s ^ k +
            f₀ (z ^ (n + 1)) * orbit z f₀ (n + 1) x / s ^ (n + 1) - f₀ x := by
        rw [← orbit_normalized h1 hz]
        linarith
      rw [hfx, hfx, hshift, hsum]
      field_simp
      ring
    refine (abs_sub_le_of_residual (hbound f hf x) (hbound _ (ho (n + 1)) x)
      (hbound f₀ hf₀ x) ⟨div_nonneg (div_nonneg ((pow_pos hδ _).le.trans (hlo _))
        (pow_pos hs _).le) hW.le, ?_⟩ ⟨(one_div_pos.mpr hW).le, ?_⟩ ⟨hs.le, hsr.le.trans hrM⟩
      ⟨by linarith, hrs.le⟩ hres).trans_eq (by rw [hηε])
    · rw [div_le_iff₀ hW]; exact hlast.le
    · rw [div_le_iff₀ hW]
      have := (div_lt_iff₀ hη).mp hlarge
      nlinarith
  -- Compactness turns approximate eigenvectors into an exact one.
  let A (n : ℕ) := K ∩ {f | ∀ x, |f (z * x) - r * f x| ≤ (1 / (n + 1)) * B x}
  have hAc (n : ℕ) : IsClosed {f : S → ℝ | ∀ x, |f (z * x) - r * f x| ≤ (1 / (n + 1)) * B x} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le (by fun_prop) continuous_const
  have hA : (⋂ n, A n).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A
      (fun n => inter_subset_inter_right _ fun f hf x => (hf x).trans ?_)
      (fun n => ?_) ?_ fun n => ?_
    · exact mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (by positivity) (by cast_linarith)) (hB x)
    · obtain ⟨f, hf, h⟩ := happrox (1 / (n + 1)) (by positivity)
      exact ⟨f, hf, h⟩
    · exact hcompact.inter_right (hAc 0)
    · exact hcompact.isClosed.inter (hAc n)
  obtain ⟨f, hf⟩ := hA
  have hfK : f ∈ K := (mem_iInter.mp hf 0).1
  have heig (x : S) : f (z * x) = r * f x := by
    refine sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨n, hn⟩ := exists_nat_gt (B x / ε)
    have h := (mem_iInter.mp hf n).2 x
    have : 1 / ((n : ℝ) + 1) * B x ≤ ε := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      nlinarith [(div_lt_iff₀ hε).mp hn]
    linarith
  refine ⟨f, hfK, fun x => ?_⟩
  rw [heig, show f z = r by simpa [hunit f hfK] using heig 1]

/-- **Multiplicative points of compact convex sets.** Let `K` be a nonempty compact convex set of
functions `f : S → ℝ` with `f 0 = 0`, `f 1 = 1` and `0 ≤ f x ≤ B x`, bounded below by a positive
constant at each nonzero element, and closed under normalized multiplication
`f ↦ (x ↦ f (z * x) / f z)` for `z ≠ 0`. Then `K` contains a multiplicative function. -/
theorem exists_mul_of_isCompact_convex (K : Set (S → ℝ)) (B : S → ℝ) (hK : K.Nonempty)
    (hcompact : IsCompact K) (hconvex : Convex ℝ K) (hzero : ∀ f ∈ K, f 0 = 0)
    (hunit : ∀ f ∈ K, f 1 = 1) (hbound : ∀ f ∈ K, ∀ x, f x ∈ Icc 0 (B x))
    (hpos : ∀ z, z ≠ 0 → ∃ δ, 0 < δ ∧ ∀ f ∈ K, δ ≤ f z)
    (hinv : ∀ z, z ≠ 0 → ∀ f ∈ K, (fun x => f (z * x) / f z) ∈ K) :
    ∃ f ∈ K, ∀ z x, f (z * x) = f z * f x := by
  classical
  let M (z : S) : Set (S → ℝ) := {f | ∀ x, f (z * x) = f z * f x}
  have hM (z : S) : IsClosed (M z) := by
    simp only [M, ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (by fun_prop) (by fun_prop)
  -- Slicing: finitely many multiplicativity conditions hold on a nonempty compact convex slice.
  have hslice (F : Finset {z : S // z ≠ 0}) : ∃ L ⊆ K, L.Nonempty ∧ IsCompact L ∧
      Convex ℝ L ∧ (∀ z : S, z ≠ 0 → MapsTo (projective z) L L) ∧ ∀ f ∈ L, ∀ z ∈ F, f ∈ M z := by
    induction F using Finset.induction_on with
    | empty => exact ⟨K, subset_rfl, hK, hcompact, hconvex, hinv, by simp⟩
    | @insert z F _ ih =>
      obtain ⟨L, hLK, hL, hLc, hLv, hLi, hLF⟩ := ih
      obtain ⟨δ, hδ, hδK⟩ := hpos z z.property
      obtain ⟨f, hf, hfz⟩ := exists_mul_at L z B hδ hL hLc hLv (fun g hg => hunit g (hLK hg))
        (fun g hg => hbound g (hLK hg)) (fun g hg => hδK g (hLK hg)) (hLi z z.property)
      let E : Set (S → ℝ) := {g | ∀ x, g (z * x) = f z * g x}
      refine ⟨L ∩ E, fun g hg => hLK hg.1, ⟨f, hf, hfz⟩,
        hLc.inter_right (by
          simp only [E, ofPred_forall]
          exact isClosed_iInter fun x => isClosed_eq (by fun_prop) (by fun_prop)),
        hLv.inter fun g hg h hh a b _ _ _ x => ?_, fun w hw g hg => ⟨hLi w hw hg.1, fun x => ?_⟩,
        fun g hg y hy => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hg x, hh x]
        ring
      · simp only [projective]
        rw [mul_left_comm, hg.2, mul_div_assoc]
      · rcases mem_insert.mp hy with rfl | hy
        · intro x
          rw [hg.2 x, show g y = f y by simpa [hunit g (hLK hg.1)] using hg.2 1]
        · exact hLF g hg.1 y hy
  obtain ⟨f, hfK, hf⟩ := hcompact.inter_iInter_nonempty (fun z : {z : S // z ≠ 0} => M z)
    (fun z => hM z) fun F => by
      obtain ⟨L, hLK, ⟨f, hf⟩, -, -, -, hLF⟩ := hslice F
      exact ⟨f, hLK hf, mem_iInter₂.mpr fun z hz => hLF f hf z hz⟩
  refine ⟨f, hfK, fun z x => ?_⟩
  by_cases hz : z = 0
  · simp [hz, hzero f hfK]
  · exact (mem_iInter.mp hf ⟨z, hz⟩) x

end Cslib.SemiringSpectrum
