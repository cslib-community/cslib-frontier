/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Exp
public import CslibFrontier.Foundations.Combinatorics.LacunaryLittlewoodOfford
public import CslibFrontier.Foundations.Data.Finset.Expect.Chebyshev
public import CslibFrontier.Foundations.Data.Finset.Expect
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.LTF
public import CslibFrontier.Foundations.BooleanAnalysis.RademacherBerryEsseen
import CslibFrontier.Probability.BitString.Rademacher

/-!
# Regularity lemma for halfspaces (critical index)

For weights `w₀, w₁, …` sorted by absolute value and tail masses `σ_i² = ∑_{i ≤ j < n} w_j²`, the
`τ`-critical index `critIdx τ w n` is the first `i` with `w_i² ≤ τ² σ_i²` (or `n`)
[Servedio2007], [DiakonikolasGopalanJaiswalServedioViola2010].

* Before the critical index the tail mass decays geometrically (`tail_le_geom`,
  `tail_small_of_le_critIdx`), and head weights `m` apart are `2`-lacunary
  (`two_mul_abs_le_of_heads`).
* From the critical index on all weights are small (`regular_of_critIdx_lt`).
* Dichotomy for `ltfEval` (`ltf_regularity`, with explicit parameters `ltf_regularity_param`):
  either the tail after `k* < K` is `τ`-regular, or outside an exceptional set of heads of density
  at most `2^(-⌊(K - M)/m⌋)` (via the lacunary Littlewood–Offord bound
  `card_filter_sum_bool_le_of_twoLacunary`) the restriction to the tail is `1/(4t²)`-close to a
  constant (Chebyshev).
* In the regular case Rademacher sums are anti-concentrated (`anticonc_regular`, from
  `rademacher_antiConcentration`).

Coordinates are split as `Fin K ⊕ Fin (n - K)` (head ⊕ tail).
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.WeightedThreshold.Regularity

open Finset

/-- Tail mass `σ_i² = ∑_{i ≤ j < n} w_j²`. -/
noncomputable def tail (w : ℕ → ℝ) (n i : ℕ) : ℝ := ∑ j ∈ Ico i n, w j ^ 2

lemma tail_nonneg (w : ℕ → ℝ) (n i : ℕ) : 0 ≤ tail w n i :=
  by unfold tail; positivity

lemma tail_succ (w : ℕ → ℝ) {n i : ℕ} (h : i < n) :
    tail w n i = w i ^ 2 + tail w n (i + 1) := by
  unfold tail
  rw [sum_eq_sum_Ico_succ_bot h]

/-- **Geometric decay of the tail mass.** If every index `i < k` is a head index
(`τ² σ_i² ≤ w_i²`), then `σ_k² ≤ (1 - τ²)^k σ_0²`. -/
theorem tail_le_geom (τ : ℝ) (hτ : τ ^ 2 ≤ 1) (w : ℕ → ℝ) (n : ℕ) :
    ∀ k, k ≤ n → (∀ i < k, τ ^ 2 * tail w n i ≤ w i ^ 2) →
      tail w n k ≤ (1 - τ ^ 2) ^ k * tail w n 0 := by
  intro k
  induction k with
  | zero => intro _ _; simp
  | succ k ih =>
    intro hk hhead
    have hk' : k < n := hk
    have h1 := tail_succ w hk'
    have h2 := hhead k (Nat.lt_succ_self k)
    have ih' := ih (le_of_lt hk') (fun i hi => hhead i (Nat.lt_succ_of_lt hi))
    have h3 : 0 ≤ 1 - τ ^ 2 := by linarith
    calc tail w n (k + 1) = tail w n k - w k ^ 2 := by linarith
      _ ≤ (1 - τ ^ 2) * tail w n k := by nlinarith
      _ ≤ (1 - τ ^ 2) * ((1 - τ ^ 2) ^ k * tail w n 0) :=
          mul_le_mul_of_nonneg_left ih' h3
      _ = (1 - τ ^ 2) ^ (k + 1) * tail w n 0 := by ring

/-- **The tail is regular.** If the weights from `k` on are non-increasing in absolute value and
`k` is not a head index (`w_k² ≤ τ² σ_k²`), then every later weight is small: `w_j² ≤ τ² σ_k²`. -/
theorem tail_regular (τ : ℝ) (w : ℕ → ℝ) {n k : ℕ}
    (hsorted : ∀ j, k ≤ j → j < n → |w j| ≤ |w k|)
    (hnot : w k ^ 2 ≤ τ ^ 2 * tail w n k) :
    ∀ j, k ≤ j → j < n → w j ^ 2 ≤ τ ^ 2 * tail w n k := by
  intro j hkj hjn
  have h := hsorted j hkj hjn
  have h' : |w j| * |w j| ≤ |w k| * |w k| := mul_self_le_mul_self (abs_nonneg _) h
  nlinarith [sq_abs (w j), sq_abs (w k)]

/-! ## The critical index -/

/-- The `τ`-critical index: the least `i` that is not a head index (`w_i² ≤ τ² σ_i²`), or `n`. -/
noncomputable def critIdx (τ : ℝ) (w : ℕ → ℝ) (n : ℕ) : ℕ :=
  Nat.find (⟨n, Or.inl le_rfl⟩ : ∃ i, n ≤ i ∨ w i ^ 2 ≤ τ ^ 2 * tail w n i)

variable {τ : ℝ} {w : ℕ → ℝ} {n : ℕ}

lemma critIdx_le : critIdx τ w n ≤ n :=
  Nat.find_min' _ (Or.inl le_rfl)

lemma head_of_lt_critIdx {i : ℕ} (hi : i < critIdx τ w n) :
    τ ^ 2 * tail w n i ≤ w i ^ 2 := by
  unfold critIdx at hi
  have h := Nat.find_min _ hi
  push Not at h
  exact le_of_lt h.2

lemma not_head_critIdx (h : critIdx τ w n < n) :
    w (critIdx τ w n) ^ 2 ≤ τ ^ 2 * tail w n (critIdx τ w n) := by
  have hs := Nat.find_spec (⟨n, Or.inl le_rfl⟩ : ∃ i, n ≤ i ∨ w i ^ 2 ≤ τ ^ 2 * tail w n i)
  unfold critIdx at h ⊢
  rcases hs with hs | hs
  · omega
  · exact hs

/-- **Small critical index.** From `k*` on every weight is small against the tail mass. -/
theorem regular_of_critIdx_lt (hsorted : ∀ i j, i ≤ j → j < n → |w j| ≤ |w i|)
    (h : critIdx τ w n < n) :
    ∀ j, critIdx τ w n ≤ j → j < n → w j ^ 2 ≤ τ ^ 2 * tail w n (critIdx τ w n) :=
  tail_regular τ w (fun j hj hjn => hsorted _ j hj hjn) (not_head_critIdx h)

/-- `(1 - τ²)^K ≤ exp(-τ² K)`. -/
lemma one_sub_pow_le_exp (hτ : τ ^ 2 ≤ 1) (K : ℕ) :
    (1 - τ ^ 2) ^ K ≤ Real.exp (-(τ ^ 2 * K)) := by
  have h0 : 0 ≤ 1 - τ ^ 2 := by linarith
  have h1 : 1 - τ ^ 2 ≤ Real.exp (-(τ ^ 2)) := by linarith [Real.add_one_le_exp (-(τ ^ 2))]
  calc (1 - τ ^ 2) ^ K ≤ (Real.exp (-(τ ^ 2))) ^ K := pow_le_pow_left₀ h0 h1 K
    _ = Real.exp (-(τ ^ 2 * K)) := by rw [← Real.exp_natCast_mul]; congr 1; ring

/-- **Large critical index.** If `K ≤ k*`, the tail mass from `K` on is at most `exp(-τ² K)` times
the total mass. -/
theorem tail_small_of_le_critIdx (hτ : τ ^ 2 ≤ 1) {K : ℕ} (hK : K ≤ critIdx τ w n) :
    tail w n K ≤ Real.exp (-(τ ^ 2 * K)) * tail w n 0 := by
  have h := tail_le_geom τ hτ w n K (le_trans hK critIdx_le)
    (fun i hi => head_of_lt_critIdx (lt_of_lt_of_le hi hK))
  exact le_trans h (mul_le_mul_of_nonneg_right (one_sub_pow_le_exp hτ K) (tail_nonneg w n 0))

/-! ## Lacunarity of the head weights -/

lemma sq_le_tail {j : ℕ} (hj : j < n) : w j ^ 2 ≤ tail w n j := by
  rw [tail_succ w hj]; linarith [tail_nonneg w n (j + 1)]

/-- `tail_le_geom` from an arbitrary starting index `i`. -/
theorem tail_shift_geom (hτ : τ ^ 2 ≤ 1) (i : ℕ) :
    ∀ d, i + d ≤ n → (∀ l, i ≤ l → l < i + d → τ ^ 2 * tail w n l ≤ w l ^ 2) →
      tail w n (i + d) ≤ (1 - τ ^ 2) ^ d * tail w n i := by
  intro d
  induction d with
  | zero => intro _ _; simp
  | succ d ih =>
    intro hd hhead
    have hd' : i + d < n := by omega
    have h1 := tail_succ w hd'
    have h2 := hhead (i + d) (by omega) (by omega)
    have ih' := ih (by omega) (fun l hl hl' => hhead l hl (by omega))
    have h3 : 0 ≤ 1 - τ ^ 2 := by linarith
    calc tail w n (i + (d + 1)) = tail w n (i + d) - w (i + d) ^ 2 := by
          rw [show i + (d + 1) = i + d + 1 by omega]; linarith
      _ ≤ (1 - τ ^ 2) * tail w n (i + d) := by nlinarith
      _ ≤ (1 - τ ^ 2) * ((1 - τ ^ 2) ^ d * tail w n i) := mul_le_mul_of_nonneg_left ih' h3
      _ = (1 - τ ^ 2) ^ (d + 1) * tail w n i := by ring

/-- If `i` is a head index, all indices between `i` and `j` are head indices and
`(1 - τ²)^(j - i) ≤ τ²/4`, then `2|w_j| ≤ |w_i|`: head weights `m` apart are `2`-lacunary. -/
theorem two_mul_abs_le_of_heads (hτ : τ ^ 2 ≤ 1) {i j : ℕ} (hij : i ≤ j) (hj : j < n)
    (hhead : ∀ l, i ≤ l → l < j → τ ^ 2 * tail w n l ≤ w l ^ 2)
    (hm : (1 - τ ^ 2) ^ (j - i) ≤ τ ^ 2 / 4) (hi : τ ^ 2 * tail w n i ≤ w i ^ 2) :
    2 * |w j| ≤ |w i| := by
  have hgeom := tail_shift_geom hτ i (j - i) (by omega) (fun l hl hl' => hhead l hl (by omega))
  rw [show i + (j - i) = j by omega] at hgeom
  have hsq := sq_le_tail (w := w) hj
  have ht := tail_nonneg w n i
  have hmul : (1 - τ ^ 2) ^ (j - i) * tail w n i ≤ τ ^ 2 / 4 * tail w n i :=
    mul_le_mul_of_nonneg_right hm ht
  have h4 : 4 * w j ^ 2 ≤ w i ^ 2 := by nlinarith
  have h5 : (2 * |w j|) ^ 2 ≤ |w i| ^ 2 := by
    rw [mul_pow, sq_abs, sq_abs]; linarith
  by_contra hc
  push Not at hc
  nlinarith [abs_nonneg (w i), abs_nonneg (w j)]

/-! ## Anti-concentration of the head sum (lacunary Littlewood–Offord) -/

open Cslib.Combinatorics.LittlewoodOfford in
/-- If the weights on `S` are `2`-lacunary and all at least `2r` in absolute value, the bit sum lies
in the open window `(θ - r, θ + r)` for at most `2^|ι| / 2^|S|` inputs. -/
theorem card_window_le {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (S : Finset ι)
    (θ r : ℝ) (hr : ∀ i ∈ S, 2 * r ≤ |a i|)
    (hl : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 * |a i| ≤ |a j| ∨ 2 * |a j| ≤ |a i|) :
    (#{x : ι → Bool | |∑ i : ι, a i * (x i).toNat - θ| < r} : ℝ) ≤
      (2 : ℝ) ^ Fintype.card ι / (2 : ℝ) ^ #S :=
  card_filter_sum_bool_le_of_twoLacunary a S (fun s => |s - θ| < r) hr hl
    (fun x y hx hy => by
      rw [abs_sub_lt_iff] at hx hy ⊢
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])

/-! ## A lacunary subset below the critical index -/

lemma add_le_of_mod {m i j : ℕ} (hi : i % m = 0) (hj : j % m = 0) (hij : i < j) : i + m ≤ j := by
  obtain ⟨a, rfl⟩ := Nat.dvd_of_mod_eq_zero hi
  obtain ⟨b, rfl⟩ := Nat.dvd_of_mod_eq_zero hj
  have hab : a < b := Nat.lt_of_mul_lt_mul_left hij
  have h := Nat.mul_le_mul_left m hab
  rw [Nat.mul_succ] at h
  exact h

/-- If `K ≤ k*`, the head sum `∑_{i<K} wᵢ xᵢ` (bits `xᵢ ∈ {0,1}`) hits a window `(θ - r, θ + r)`
with `r ≤ t σ_K` for at most `2^K / 2^|S|` heads, where `S = {i < K | m ∣ i, i + M ≤ K}`, provided
`(1 - τ²)^m ≤ τ²/4` and `4 t² (1 - τ²)^M ≤ τ²`. -/
theorem card_head_window_le (hτ : τ ^ 2 ≤ 1) {K m M : ℕ} (hK : K ≤ critIdx τ w n)
    (hm : (1 - τ ^ 2) ^ m ≤ τ ^ 2 / 4) (t r θ : ℝ)
    (hr : r ^ 2 ≤ t ^ 2 * tail w n K) (hM : 4 * t ^ 2 * (1 - τ ^ 2) ^ M ≤ τ ^ 2) :
    (#{x : Fin K → Bool | |∑ i : Fin K, w i * (x i).toNat - θ| < r} : ℝ) ≤
      (2 : ℝ) ^ K / (2 : ℝ) ^ #{i : Fin K | i.val % m = 0 ∧ i.val + M ≤ K} := by
  have h0 : 0 ≤ 1 - τ ^ 2 := by linarith
  have h1 : 1 - τ ^ 2 ≤ 1 := by nlinarith [sq_nonneg τ]
  have hKn : K ≤ n := le_trans hK critIdx_le
  have key := card_window_le (fun i : Fin K => w i)
    {i : Fin K | i.val % m = 0 ∧ i.val + M ≤ K} θ r ?_ ?_
  · simpa using key
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hiK : i.val < K := i.isLt
    have hg := tail_shift_geom (w := w) (n := n) hτ i.val (K - i.val) (by omega)
      (fun l hl hl' => head_of_lt_critIdx (i := l) (by omega))
    rw [show i.val + (K - i.val) = K by omega] at hg
    have hp : (1 - τ ^ 2) ^ (K - i.val) ≤ (1 - τ ^ 2) ^ M :=
      pow_le_pow_of_le_one h0 h1 (by omega)
    have hti := tail_nonneg w n i.val
    have hhi := head_of_lt_critIdx (τ := τ) (w := w) (n := n) (lt_of_lt_of_le hiK hK)
    have e1 : tail w n K ≤ (1 - τ ^ 2) ^ M * tail w n i.val :=
      le_trans hg (mul_le_mul_of_nonneg_right hp hti)
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    have e1' := mul_le_mul_of_nonneg_left e1 ht2
    have e1'' := mul_le_mul_of_nonneg_right hM hti
    have e2 : 4 * r ^ 2 ≤ τ ^ 2 * tail w n i.val := by nlinarith
    have e3 : (2 * r) ^ 2 ≤ |w i.val| ^ 2 := by rw [sq_abs]; nlinarith
    change 2 * r ≤ |w i.val|
    by_contra hc
    push Not at hc
    nlinarith [abs_nonneg (w i.val)]
  · intro i hi j hj hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hiK := i.isLt
    have hjK := j.isLt
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · right
      have hgap := add_le_of_mod hi.1 hj.1 hlt
      exact two_mul_abs_le_of_heads (w := w) (n := n) hτ hlt.le (by omega)
        (fun l hl hl' => head_of_lt_critIdx (i := l) (by omega))
        (le_trans (pow_le_pow_of_le_one h0 h1 (by omega)) hm)
        (head_of_lt_critIdx (i := i.val) (by omega))
    · left
      have hgap := add_le_of_mod hj.1 hi.1 hlt
      exact two_mul_abs_le_of_heads (w := w) (n := n) hτ hlt.le (by omega)
        (fun l hl hl' => head_of_lt_critIdx (i := l) (by omega))
        (le_trans (pow_le_pow_of_le_one h0 h1 (by omega)) hm)
        (head_of_lt_critIdx (i := j.val) (by omega))

/-! ## The tail is close to constant (Chebyshev) -/

section Tail
open Function Cslib.BitString
open scoped BigOperators

/-- A Rademacher sum `∑ ±cᵢ` is at least `s` away from `0` on at most a `(∑ cᵢ²)/s²` fraction of
the inputs. -/
theorem dens_tail_dev_le {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    (dens {y : ι → Bool | s ≤ |∑ i : ι, signVal (y i) * c i|} : ℝ) ≤
      (∑ i : ι, c i ^ 2) / s ^ 2 := by
  have h := Fintype.dens_le_abs_le_expect_sq_div_sq
    (fun y : ι → Bool => ∑ i : ι, signVal (y i) * c i) hs
  have e : (𝔼 y : ι → Bool, (∑ i : ι, signVal (y i) * c i) ^ 2) = ∑ i : ι, c i ^ 2 := by
    rw [← expect_sq_sum_mul_signVal c]
    refine Finset.expect_congr rfl fun y _ => ?_
    rw [sum_congr rfl fun i _ => mul_comm (signVal (y i)) (c i)]
  rwa [e] at h

/-- If the head value `h` is at least `r > 0` away from `θ`, the restriction `y ↦ [θ ≤ h + ∑ ±cⱼ]`
agrees with the constant `[θ ≤ h]` outside a `(∑ cⱼ²)/r²` fraction of the inputs. -/
theorem dens_restrict_ne_const_le {β : Type*} [Fintype β] [DecidableEq β] (c : β → ℝ)
    {h θ r : ℝ} (hr : 0 < r) (hgood : r ≤ |h - θ|) :
    (dens {y : β → Bool | decide (θ ≤ h + ∑ j : β, signVal (y j) * c j) ≠ decide (θ ≤ h)} : ℝ) ≤
      (∑ j : β, c j ^ 2) / r ^ 2 := by
  refine le_trans ?_ (dens_tail_dev_le c hr)
  have hsub : (univ.filter fun y : β → Bool =>
      decide (θ ≤ h + ∑ j : β, signVal (y j) * c j) ≠ decide (θ ≤ h)) ⊆
      (univ.filter fun y : β → Bool => r ≤ |∑ j : β, signVal (y j) * c j|) := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    by_contra hc
    push Not at hc
    apply hy
    rw [abs_lt] at hc
    rw [decide_eq_decide]
    rcases le_total 0 (h - θ) with h0 | h0
    · rw [abs_of_nonneg h0] at hgood
      constructor <;> intro _ <;> linarith [hc.1, hc.2]
    · rw [abs_of_nonpos h0] at hgood
      constructor <;> intro hh <;> exfalso <;> linarith [hc.1, hc.2]
  exact_mod_cast dens_le_dens hsub

end Tail

/-! ## The dichotomy -/

open Cslib.BitString in
lemma signVal_eq (b : Bool) : signVal b = 1 - 2 * (b.toNat : ℝ) := by
  cases b <;> norm_num [signVal]

lemma sum_tail_eq (w : ℕ → ℝ) (n K : ℕ) :
    ∑ j : Fin (n - K), w (K + j) ^ 2 = tail w n K := by
  rw [tail, sum_Ico_eq_sum_range, ← Fin.sum_univ_eq_sum_range (fun j => w (K + j) ^ 2)]

open Cslib.BitString in
/-- The head window in `±1` form. -/
lemma head_window_iff (w : ℕ → ℝ) (K : ℕ) (θ r : ℝ) (x : Fin K → Bool) :
    |∑ i : Fin K, w i * signVal (x i) - θ| < r ↔
      |∑ i : Fin K, w i * (x i).toNat - (∑ i : Fin K, w i - θ) / 2| < r / 2 := by
  have h : ∑ i : Fin K, w i * signVal (x i) =
      ∑ i : Fin K, w i - 2 * ∑ i : Fin K, w i * (x i).toNat := by
    simp_rw [signVal_eq, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h]
  have e : ∑ i : Fin K, w i - 2 * ∑ i : Fin K, w i * ((x i).toNat : ℝ) - θ =
      -2 * (∑ i : Fin K, w i * ((x i).toNat : ℝ) - (∑ i : Fin K, w i - θ) / 2) := by ring
  rw [e, abs_mul, abs_neg, abs_two]
  constructor <;> intro hh <;> linarith

open Cslib.BitString in
/-- **Regularity lemma, dichotomy form.** Let the weights be non-increasing in absolute value and
consider the halfspace `[θ ≤ ∑_{i<K} wᵢ xᵢ + ∑_{j<n-K} w_{K+j} yⱼ]` with signs `xᵢ, yⱼ = ±1`.
Either the critical index is `k* < K` and every weight from `k*` on is small
(`wⱼ² ≤ τ² σ_{k*}²`), or there is an exceptional set `B` of heads with `|B| ≤ 2^K / 2^|S|` outside
of which the restriction to the tail is constant up to a `σ_K² / r²` fraction. -/
theorem regularity_dichotomy (hτ : τ ^ 2 ≤ 1) (hsorted : ∀ i j, i ≤ j → j < n → |w j| ≤ |w i|)
    {K m M : ℕ} (hKn : K ≤ n) (hm : (1 - τ ^ 2) ^ m ≤ τ ^ 2 / 4)
    (t r θ : ℝ) (hr : 0 < r) (hr2 : (r / 2) ^ 2 ≤ t ^ 2 * tail w n K)
    (hM : 4 * t ^ 2 * (1 - τ ^ 2) ^ M ≤ τ ^ 2) :
    (critIdx τ w n < K ∧
      ∀ j, critIdx τ w n ≤ j → j < n → w j ^ 2 ≤ τ ^ 2 * tail w n (critIdx τ w n)) ∨
    (K ≤ critIdx τ w n ∧ ∃ B : Finset (Fin K → Bool),
      (#B : ℝ) ≤ (2 : ℝ) ^ K / (2 : ℝ) ^ #{i : Fin K | i.val % m = 0 ∧ i.val + M ≤ K} ∧
      ∀ x ∉ B, (dens {y : Fin (n - K) → Bool |
        decide (θ ≤ ∑ i : Fin K, w i * signVal (x i) +
          ∑ j : Fin (n - K), signVal (y j) * w (K + j)) ≠
        decide (θ ≤ ∑ i : Fin K, w i * signVal (x i))} : ℝ) ≤ tail w n K / r ^ 2) := by
  rcases lt_or_ge (critIdx τ w n) K with hlt | hge
  · exact Or.inl ⟨hlt, regular_of_critIdx_lt hsorted (by omega)⟩
  · right
    refine ⟨hge,
      univ.filter (fun x : Fin K → Bool => |∑ i : Fin K, w i * signVal (x i) - θ| < r), ?_, ?_⟩
    · have hc := card_head_window_le (w := w) (n := n) hτ hge hm t (r / 2)
        ((∑ i : Fin K, w i - θ) / 2) hr2 hM
      have hEq : univ.filter (fun x : Fin K → Bool => |∑ i : Fin K, w i * signVal (x i) - θ| < r) =
          univ.filter (fun x : Fin K → Bool =>
            |∑ i : Fin K, w i * (x i).toNat - (∑ i : Fin K, w i - θ) / 2| < r / 2) := by
        ext x; simp only [mem_filter, mem_univ, true_and]; exact head_window_iff w K θ r x
      rw [hEq]; exact hc
    · intro x hx
      simp only [mem_filter, mem_univ, true_and, not_lt] at hx
      have h := dens_restrict_ne_const_le (fun j : Fin (n - K) => w (K + j)) hr hx
      rw [sum_tail_eq] at h
      exact h

/-! ## The regularity lemma for `WeightedThreshold.ltfEval` -/

lemma tail_neg (w : ℕ → ℝ) (n k : ℕ) : tail (fun i => -w i) n k = tail w n k := by
  simp [tail]

lemma critIdx_neg : critIdx τ (fun i => -w i) n = critIdx τ w n := by
  have h : ∀ i, (n ≤ i ∨ (fun i => -w i) i ^ 2 ≤ τ ^ 2 * tail (fun i => -w i) n i) ↔
      (n ≤ i ∨ w i ^ 2 ≤ τ ^ 2 * tail w n i) := by
    intro i; simp [tail_neg]
  unfold critIdx
  exact le_antisymm (Nat.find_mono fun i hi => (h i).2 hi) (Nat.find_mono fun i hi => (h i).1 hi)

open Cslib.BitString Cslib.Circuits.Boolean.WeightedThreshold in
/-- `ltfEval` on the head/tail split, in `±1` form. -/
lemma ltfEval_split (w : ℕ → ℝ) (K L : ℕ) (θ : ℝ) (x : Fin K → Bool) (y : Fin L → Bool) :
    ltfEval (Sum.elim (fun i : Fin K => w i) (fun j : Fin L => w (K + j))) θ (Sum.elim x y) =
      decide (2 * θ - (∑ i : Fin K, w i + ∑ j : Fin L, w (K + j)) ≤
        ∑ i : Fin K, (-w i) * signVal (x i) + ∑ j : Fin L, signVal (y j) * (-w (K + j))) := by
  unfold ltfEval
  apply decide_eq_decide.mpr
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have e1 : ∑ i : Fin K, (-w i) * signVal (x i) =
      2 * ∑ i : Fin K, w i * ((x i).toNat : ℝ) - ∑ i : Fin K, w i := by
    simp_rw [signVal_eq, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ j : Fin L, signVal (y j) * (-w (K + j)) =
      2 * ∑ j : Fin L, w (K + j) * ((y j).toNat : ℝ) - ∑ j : Fin L, w (K + j) := by
    simp_rw [signVal_eq, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e1, e2]
  constructor <;> intro hh <;> linarith

open Cslib.BitString Cslib.Circuits.Boolean.WeightedThreshold in
/-- **Regularity lemma for `ltfEval`.** Let the weights be non-increasing in absolute value, with
coordinates split into head `Fin K` and tail `Fin (n - K)`. Either the weights from the critical
index on are `τ`-regular, or outside an exceptional set `B` of heads (`|B| ≤ 2^K / 2^|S|`) the
restriction of `ltfEval` to the tail is constant up to a `σ_K² / r²` fraction. -/
theorem ltf_regularity (hτ : τ ^ 2 ≤ 1) (hsorted : ∀ i j, i ≤ j → j < n → |w j| ≤ |w i|)
    {K m M : ℕ} (hKn : K ≤ n) (hm : (1 - τ ^ 2) ^ m ≤ τ ^ 2 / 4)
    (t r θ : ℝ) (hr : 0 < r) (hr2 : (r / 2) ^ 2 ≤ t ^ 2 * tail w n K)
    (hM : 4 * t ^ 2 * (1 - τ ^ 2) ^ M ≤ τ ^ 2) :
    (critIdx τ w n < K ∧
      ∀ j, critIdx τ w n ≤ j → j < n → w j ^ 2 ≤ τ ^ 2 * tail w n (critIdx τ w n)) ∨
    (K ≤ critIdx τ w n ∧ ∃ (B : Finset (Fin K → Bool)) (c : (Fin K → Bool) → Bool),
      (#B : ℝ) ≤ (2 : ℝ) ^ K / (2 : ℝ) ^ #{i : Fin K | i.val % m = 0 ∧ i.val + M ≤ K} ∧
      ∀ x ∉ B, (dens (univ.filter fun y : Fin (n - K) → Bool =>
        ltfEval (Sum.elim (fun i : Fin K => w i) (fun j : Fin (n - K) => w (K + j))) θ
          (Sum.elim x y) ≠ c x) : ℝ) ≤ tail w n K / r ^ 2) := by
  have hsorted' : ∀ i j, i ≤ j → j < n → |(fun i => -w i) j| ≤ |(fun i => -w i) i| := by
    intro i j hij hj; simp only [abs_neg]; exact hsorted i j hij hj
  rcases regularity_dichotomy (w := fun i => -w i) hτ hsorted' hKn hm t r
      (2 * θ - (∑ i : Fin K, w i + ∑ j : Fin (n - K), w (K + j))) hr
      (by rw [tail_neg]; exact hr2) hM with ha | ⟨hge, B, hB, hx⟩
  · left
    rw [critIdx_neg] at ha
    refine ⟨ha.1, fun j hj hjn => ?_⟩
    have := ha.2 j hj hjn
    simpa [tail_neg] using this
  · right
    rw [critIdx_neg] at hge
    refine ⟨hge, B, fun x => decide (2 * θ - (∑ i : Fin K, w i + ∑ j : Fin (n - K), w (K + j)) ≤
      ∑ i : Fin K, (-w i) * signVal (x i)), hB, fun x hxB => ?_⟩
    have h := hx x hxB
    rw [tail_neg] at h
    refine le_of_eq_of_le ?_ h
    congr 3
    ext y
    rw [ltfEval_split]

/-- The lacunary index set of `card_head_window_le` has at least `⌊(K - M)/m⌋` elements. -/
theorem card_lacunary_ge {K m M : ℕ} (hm : 0 < m) :
    (K - M) / m ≤ #{i : Fin K | i.val % m = 0 ∧ i.val + M ≤ K} := by
  have hb : ∀ l : Fin ((K - M) / m), l.val * m + m ≤ K - M := by
    intro l
    have h1 := le_trans (Nat.mul_le_mul_right m (Nat.succ_le_of_lt l.isLt))
      (Nat.div_mul_le_self (K - M) m)
    rw [Nat.succ_mul] at h1
    exact h1
  let f : Fin ((K - M) / m) → Fin K := fun l => ⟨l.val * m, by have := hb l; omega⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have h : a.val * m = b.val * m := congrArg Fin.val hab
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hm h)
  calc (K - M) / m = #(univ.map ⟨f, hinj⟩) := by simp
    _ ≤ _ := by
      apply card_le_card
      intro x hx
      simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk] at hx
      obtain ⟨l, rfl⟩ := hx
      simp only [mem_filter, mem_univ, true_and, f]
      exact ⟨by simp, by have := hb l; omega⟩

/-! ## Explicit parameters -/

/-- A number of steps `N` with `(1 - τ²)^N ≤ q` (see `one_sub_pow_steps_le`). -/
noncomputable def steps (τ q : ℝ) : ℕ := ⌈Real.log (1 / q) / τ ^ 2⌉₊

lemma one_sub_pow_steps_le (hτ0 : 0 < τ ^ 2) (hτ : τ ^ 2 ≤ 1) {q : ℝ} (hq : 0 < q) :
    (1 - τ ^ 2) ^ steps τ q ≤ q := by
  refine le_trans (one_sub_pow_le_exp hτ _) ?_
  have hN : Real.log (1 / q) / τ ^ 2 ≤ (steps τ q : ℝ) := Nat.le_ceil _
  have hN' : Real.log (1 / q) ≤ τ ^ 2 * (steps τ q : ℝ) := by
    rw [div_le_iff₀ hτ0] at hN; linarith
  calc Real.exp (-(τ ^ 2 * (steps τ q : ℝ))) ≤ Real.exp (-Real.log (1 / q)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = q := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

open Cslib.BitString Cslib.Circuits.Boolean.WeightedThreshold in
/-- **Regularity lemma with explicit parameters.** Let `0 < τ² ≤ 1`, `t > 0`,
`m = steps τ (τ²/4)`, `M = steps τ (τ²/(4t²))` and window radius `r = 2t σ_K`. Either the weights
from `k* < K` on are `τ`-regular, or outside an exceptional set of heads of density at most
`2^(-⌊(K - M)/m⌋)` the restriction to the tail is constant up to a `1/(4t²)` fraction. -/
theorem ltf_regularity_param (hτ0 : 0 < τ ^ 2) (hτ : τ ^ 2 ≤ 1)
    (hsorted : ∀ i j, i ≤ j → j < n → |w j| ≤ |w i|) {K : ℕ} (hKn : K ≤ n)
    {t : ℝ} (ht : 0 < t) (θ : ℝ) (htail : 0 < tail w n K) :
    (critIdx τ w n < K ∧
      ∀ j, critIdx τ w n ≤ j → j < n → w j ^ 2 ≤ τ ^ 2 * tail w n (critIdx τ w n)) ∨
    (K ≤ critIdx τ w n ∧ ∃ (B : Finset (Fin K → Bool)) (c : (Fin K → Bool) → Bool),
      (#B : ℝ) ≤ (2 : ℝ) ^ K /
        (2 : ℝ) ^ ((K - steps τ (τ ^ 2 / (4 * t ^ 2))) / steps τ (τ ^ 2 / 4)) ∧
      ∀ x ∉ B, (dens (univ.filter fun y : Fin (n - K) → Bool =>
        ltfEval (Sum.elim (fun i : Fin K => w i) (fun j : Fin (n - K) => w (K + j))) θ
          (Sum.elim x y) ≠ c x) : ℝ) ≤ 1 / (4 * t ^ 2)) := by
  set m := steps τ (τ ^ 2 / 4)
  set M := steps τ (τ ^ 2 / (4 * t ^ 2))
  have ht2 : 0 < t ^ 2 := by positivity
  have hm : (1 - τ ^ 2) ^ m ≤ τ ^ 2 / 4 := one_sub_pow_steps_le hτ0 hτ (by positivity)
  have hM' : (1 - τ ^ 2) ^ M ≤ τ ^ 2 / (4 * t ^ 2) := one_sub_pow_steps_le hτ0 hτ (by positivity)
  have hM : 4 * t ^ 2 * (1 - τ ^ 2) ^ M ≤ τ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hM' (by positivity : (0 : ℝ) ≤ 4 * t ^ 2)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  have hm0 : 0 < m := by
    by_contra h0
    have h0' : m = 0 := by omega
    rw [h0', pow_zero] at hm
    nlinarith
  set r := 2 * t * Real.sqrt (tail w n K)
  have hs : Real.sqrt (tail w n K) ^ 2 = tail w n K := Real.sq_sqrt htail.le
  have hr : 0 < r := by positivity
  have hr2 : (r / 2) ^ 2 ≤ t ^ 2 * tail w n K := by
    rw [show r / 2 = t * Real.sqrt (tail w n K) by ring, mul_pow, hs]
  rcases ltf_regularity hτ hsorted hKn hm t r θ hr hr2 hM with ha | ⟨hge, B, c, hB, hx⟩
  · exact Or.inl ha
  · right
    refine ⟨hge, B, c, le_trans hB ?_, fun x hxB => le_trans (hx x hxB) (le_of_eq ?_)⟩
    · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast pow_le_pow_right₀ (by norm_num) (card_lacunary_ge hm0)
    · rw [show r ^ 2 = 4 * t ^ 2 * tail w n K by
        rw [show r = 2 * t * Real.sqrt (tail w n K) from rfl, mul_pow, mul_pow, hs]; ring]
      field_simp

section AntiConcentration
open Cslib.BitString
open scoped BigOperators

/-- **Anti-concentration in the regular case.** If `∑ cᵣ² = 1` and every `|cᵣ| ≤ τ`, the
Rademacher sum `∑ ±cᵣ` lies in `[a, b]` with probability at most `(b - a) + 8τ`. -/
theorem anticonc_regular {ℓ : ℕ} (c : Fin ℓ → ℝ) {τ : ℝ} (hsum : ∑ r, c r ^ 2 = 1)
    (hreg : ∀ r, |c r| ≤ τ) {a b : ℝ} (hab : a ≤ b) :
    (𝔼 ε : Fin ℓ → Bool,
      if a ≤ ∑ r, signVal (ε r) * c r ∧ ∑ r, signVal (ε r) * c r ≤ b then (1 : ℝ) else 0) ≤
    (b - a) + 8 * τ := by
  let s : Fin ℓ → Bool := fun r => decide (c r < 0)
  let e : (Fin ℓ → Bool) ≃ (Fin ℓ → Bool) :=
    { toFun := fun ε r => xor (ε r) (s r)
      invFun := fun ε r => xor (ε r) (s r)
      left_inv := fun ε => by funext r; simp
      right_inv := fun ε => by funext r; simp }
  have hflip : ∀ ε : Fin ℓ → Bool,
      ∑ r, signVal (ε r) * c r = ∑ r, signVal (e ε r) * |c r| := by
    intro ε
    refine sum_congr rfl fun r _ => ?_
    simp only [e, s, Equiv.coe_fn_mk]
    by_cases h : c r < 0
    · rw [abs_of_neg h]; cases ε r <;> simp [signVal, h]
    · rw [abs_of_nonneg (not_lt.mp h)]; cases ε r <;> simp [signVal, h]
  have hsum' : ∑ r, |c r| ^ 2 = 1 := by simpa [sq_abs] using hsum
  have hBE := rademacher_antiConcentration (c := fun r => |c r|) (fun r => abs_nonneg _) hsum' hab
  have hcube : ∑ r, |c r| ^ 3 ≤ τ := by
    calc ∑ r, |c r| ^ 3 = ∑ r, |c r| * |c r| ^ 2 := sum_congr rfl fun r _ => by ring
      _ ≤ ∑ r, τ * |c r| ^ 2 :=
          sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hreg r) (sq_nonneg _)
      _ = τ := by rw [← mul_sum, hsum', mul_one]
  have hEq : (𝔼 ε : Fin ℓ → Bool,
      if a ≤ ∑ r, signVal (ε r) * c r ∧ ∑ r, signVal (ε r) * c r ≤ b then (1 : ℝ) else 0) =
      𝔼 ε : Fin ℓ → Bool, (if a ≤ ∑ r, signVal (ε r) * |c r| ∧
        ∑ r, signVal (ε r) * |c r| ≤ b then (1 : ℝ) else 0) := by
    simp_rw [hflip]
    exact Fintype.expect_equiv e _ _ fun _ => rfl
  rw [hEq]
  linarith

end AntiConcentration

end Cslib.Circuits.Boolean.WeightedThreshold.Regularity

end
