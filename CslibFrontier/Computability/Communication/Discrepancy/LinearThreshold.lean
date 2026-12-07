/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.LTF
public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Foundations.Data.BitString.Discriminator
import CslibFrontier.Probability.PMF
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrepancy Bounds for Linear Threshold Gates and Majority-of-Threshold Circuits

This module bounds the correlation of arbitrary real-weight linear threshold predicates with a
two-party Boolean function `g : X → Y → Bool` in terms of the distributional discrepancy
`discrepancy ν g`, and deduces a discriminator-lemma lower bound on the size of depth-2
majority-of-threshold circuits.

Sorting Alice's inputs `X` (of cardinality `2 ^ K`) by her linear contribution reduces any
separable real threshold predicate `θ ≤ A x + B y` to a `K`-bit integer comparison, whose
indicator decomposes into `K + 1` disjoint prefix-equality events. Expanding each equality in the
Fourier basis splits its signed expectation into at most four combinatorial rectangles per Fourier
character, yielding a `(8 * K + 9) * discrepancy ν g` correlation bound without weight rounding.
Combining this with a uniform pointwise margin for `Cslib.majority` gives a general size lower
bound for majority-of-threshold circuits.

The discriminator-lemma reduction from majority-of-threshold circuits to threshold-gate
correlation follows [Hajnal et al.][HMPST1993]; the `(8 * K + 9) * discrepancy ν g` bound for
separable real linear threshold gates is proved via a self-contained Fourier-rectangle argument
(in the spirit of Nisan's 1993 communication and discrepancy bounds for threshold gates).

## Main results

* `Cslib.Communication.abs_sum_mul_signVal_ltf_le`: correlation of any separable real
  threshold gate on `X × Y` (`|X| = 2 ^ K`) with `g` under `ν` is at most
  `(8 * K + 9) * discrepancy ν g`.
* `Cslib.Communication.half_le_signVal_majority_mul_sum_sub_half`: uniform pointwise
  margin `1 / 2` for `Cslib.majority S` across all `S : ℕ`.
* `Cslib.Communication.one_le_majOfLtf_size_mul_discrepancy`: discriminator-lemma size
  lower bound for depth-2 majority-of-threshold circuits from discrepancy.

## References

* [A. Hajnal, W. Maass, P. Pudlák, M. Szegedy, G. Turán, *Threshold circuits of bounded
  depth*][HMPST1993]
-/

public section

namespace Cslib.Communication

open Finset Cslib Cslib.BitString Cslib.Communication Cslib.Circuits.Boolean.WeightedThreshold
open scoped BigOperators

/-- Splitting a weighted sum against a masked character `1_{p z} * χ_S(w z)` into the difference
of the sums over its even-parity (`+1`) and odd-parity (`-1`) fibers. -/
private theorem sum_mul_ite_chi_eq_sub {Z ι : Type*} [Fintype Z]
    (f : Z → ℝ) (S : Finset ι) (w : Z → ι → Bool) (p : Z → Prop) [DecidablePred p] :
    ∑ z : Z, f z * (if p z then chi ℝ S (w z) else 0) =
      (∑ z ∈ univ.filter fun z => p z ∧ parityOn S (w z) = false, f z) -
      (∑ z ∈ univ.filter fun z => p z ∧ parityOn S (w z) = true, f z) := by
  have hterm (z : Z) : (if p z then chi ℝ S (w z) else 0) =
      (if p z ∧ parityOn S (w z) = false then (1 : ℝ) else 0) -
      (if p z ∧ parityOn S (w z) = true then 1 else 0) := by
    rw [chi_eq_neg_one_pow_parityOn]
    by_cases hp : p z <;> cases parityOn S (w z) <;> simp [hp]
  simp only [hterm, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, ← sum_filter]

/-- Fourier-rectangle bound for an equality predicate restricted to local subsets `p` and `q`:
`|𝔼_ν[g(x, y) * 1_{p x ∧ q y ∧ u x = v y}]| ≤ 4 * discrepancy ν g`. -/
private theorem abs_sum_mul_indicator_eq_le {X Y α : Type*} [Fintype X] [Fintype Y]
    (ν : PMF (X × Y)) (g : X → Y → Bool) (u : X → α) (v : Y → α)
    (p : X → Prop) (q : Y → Prop) [DecidablePred p] [DecidablePred q] [DecidableEq α] :
    |∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
      (if p x ∧ q y ∧ u x = v y then (1 : ℝ) else 0)| ≤ 4 * discrepancy ν g := by
  let e (a : α) : X → Bool := fun x' => decide (a = u x')
  have he (x : X) (y : Y) : e (u x) = e (v y) ↔ u x = v y :=
    ⟨fun h => Eq.symm (by simpa [e] using (congrFun h x).symm), fun h => h ▸ rfl⟩
  have hind (x : X) (y : Y) :
      (if p x ∧ q y ∧ u x = v y then (1 : ℝ) else 0) =
        ((2 : ℝ) ^ Fintype.card X)⁻¹ * ∑ S : Finset X,
          (if p x then chi ℝ S (e (u x)) else 0) * (if q y then chi ℝ S (e (v y)) else 0) := by
    by_cases hpx : p x <;> by_cases hqy : q y <;> simp only [hpx, hqy, true_and, false_and,
      ↓reduceIte, zero_mul, mul_zero, sum_const_zero]
    rw [sum_chi_mul_chi]
    simp only [he]
    split_ifs <;> simp
  have hswap :
      ∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
        (if p x ∧ q y ∧ u x = v y then (1 : ℝ) else 0) =
      ((2 : ℝ) ^ Fintype.card X)⁻¹ * ∑ S : Finset X,
        ∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
          ((if p x then chi ℝ S (e (u x)) else 0) * (if q y then chi ℝ S (e (v y)) else 0)) := by
    simp_rw [hind, mul_left_comm _ (((2 : ℝ) ^ Fintype.card X)⁻¹), ← mul_sum]
    congr 1
    simp_rw [mul_sum]
    exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
  have hS_le (S : Finset X) :
      |∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
        ((if p x then chi ℝ S (e (u x)) else 0) * (if q y then chi ℝ S (e (v y)) else 0))| ≤
      4 * discrepancy ν g := by
    have hrew :
        (∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
          ((if p x then chi ℝ S (e (u x)) else 0) * (if q y then chi ℝ S (e (v y)) else 0))) =
        ∑ x : X, (∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
          (if q y then chi ℝ S (e (v y)) else 0)) * (if p x then chi ℝ S (e (u x)) else 0) :=
      sum_congr rfl fun x _ => by
        rw [sum_mul]
        exact sum_congr rfl fun y _ => by
          rw [mul_comm (if p x then chi ℝ S (e (u x)) else 0), ← mul_assoc]
    rw [hrew, sum_mul_ite_chi_eq_sub]
    simp_rw [sum_mul_ite_chi_eq_sub, sum_sub_distrib]
    let A (b : Bool) := univ.filter fun x => p x ∧ parityOn S (e (u x)) = b
    let B (b : Bool) := univ.filter fun y => q y ∧ parityOn S (e (v y)) = b
    let R (b₁ b₂ : Bool) := ∑ x ∈ A b₁, ∑ y ∈ B b₂, (ν (x, y)).toReal * signVal (g x y)
    change |(R false false - R false true) - (R true false - R true true)| ≤ 4 * discrepancy ν g
    calc |(R false false - R false true) - (R true false - R true true)|
        ≤ |R false false - R false true| + |R true false - R true true| := abs_sub _ _
      _ ≤ (|R false false| + |R false true|) + (|R true false| + |R true true|) :=
          add_le_add (abs_sub _ _) (abs_sub _ _)
      _ ≤ 4 * discrepancy ν g := by
          linarith [abs_sum_le_discrepancy ν g (A false) (B false),
            abs_sum_le_discrepancy ν g (A false) (B true),
            abs_sum_le_discrepancy ν g (A true) (B false),
            abs_sum_le_discrepancy ν g (A true) (B true)]
  rw [hswap, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ ((2 : ℝ) ^ Fintype.card X)⁻¹ * ∑ _S : Finset X, (4 * discrepancy ν g) := by
        gcongr
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ => hS_le S)
    _ = 4 * discrepancy ν g := by
        rw [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
          ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Binary-prefix disjoint decomposition of `1_{b ≤ a}` for `a < 2 ^ K` and arbitrary `b : ℕ`. -/
private theorem indicator_le_decomp :
    ∀ (K a b : ℕ), a < 2 ^ K →
      (if b ≤ a then (1 : ℝ) else 0) =
        (if a = b then (1 : ℝ) else 0) +
          ∑ l : Fin K,
            if (a / 2 ^ l.val) % 2 = 1 ∧ (b / 2 ^ l.val) % 2 = 0 ∧
                a / 2 ^ (l.val + 1) = b / 2 ^ (l.val + 1) then (1 : ℝ) else 0
  | 0, a, b, ha => by
    have : a = 0 := by omega
    subst this
    by_cases hb : b = 0 <;> simp [hb, eq_comm]
  | K + 1, a, b, ha => by
    have ha' : a / 2 < 2 ^ K := Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
    have ih := indicator_le_decomp K (a / 2) (b / 2) ha'
    rw [Fin.sum_univ_succ]
    have hdiv (n m : ℕ) : n / 2 ^ (m + 1) = (n / 2) / 2 ^ m := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    have htail :
        (∑ j : Fin K,
          if (a / 2 ^ j.succ.val) % 2 = 1 ∧ (b / 2 ^ j.succ.val) % 2 = 0 ∧
              a / 2 ^ (j.succ.val + 1) = b / 2 ^ (j.succ.val + 1) then (1 : ℝ) else 0) =
        (if b / 2 ≤ a / 2 then (1 : ℝ) else 0) - (if a / 2 = b / 2 then 1 else 0) := by
      conv_lhs =>
        arg 2; ext j
        rw [Fin.val_succ, hdiv a (j.val + 1), hdiv b (j.val + 1), hdiv a j.val, hdiv b j.val]
      linarith
    rw [htail]
    simp only [Fin.val_zero, zero_add, pow_one, pow_zero, Nat.div_one]
    by_cases hq : a / 2 = b / 2
    · simp only [hq, le_refl, ↓reduceIte, sub_self, add_zero, and_true]
      by_cases hlt : b < a
      · simp [hlt.le, hlt.ne', show a % 2 = 1 ∧ b % 2 = 0 by omega]
      · simp [show ¬ (a % 2 = 1 ∧ b % 2 = 0) by omega, show (b ≤ a ↔ a = b) by omega]
    · simp [hq, show a ≠ b by omega, show (b ≤ a ↔ b / 2 ≤ a / 2) by omega]

/-- **Linear-threshold correlation bound via discrepancy**: for finite `X, Y` with `|X| = 2 ^ K`,
any distribution `ν` on `X × Y`, any `g : X → Y → Bool`, and any separable real linear threshold
predicate `θ ≤ A x + B y`,
`|𝔼_ν[g(x, y) * signVal (decide (θ ≤ A x + B y))]| ≤ (8 * K + 9) * discrepancy ν g`. -/
theorem abs_sum_mul_signVal_ltf_le {X Y : Type*} [Fintype X] [Fintype Y]
    {K : ℕ} (hcard : Fintype.card X = 2 ^ K) (ν : PMF (X × Y)) (g : X → Y → Bool)
    (A : X → ℝ) (B : Y → ℝ) (θ : ℝ) :
    |∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
      signVal (decide (θ ≤ A x + B y))| ≤ (8 * (K : ℝ) + 9) * discrepancy ν g := by
  classical
  let e0 : X ≃ Fin (2 ^ K) := Fintype.equivOfCardEq (by rw [hcard, Fintype.card_fin])
  let rank : X ≃ Fin (2 ^ K) := e0.trans (Tuple.sort (A ∘ e0.symm)).symm
  have hmono : Monotone (A ∘ rank.symm) := Tuple.monotone_sort (A ∘ e0.symm)
  let S (y : Y) : Finset (Fin (2 ^ K)) := univ.filter fun i => θ ≤ A (rank.symm i) + B y
  let cut (y : Y) : ℕ := if h : (S y).Nonempty then ((S y).min' h).val else 2 ^ K
  have hcut_iff (x : X) (y : Y) : (θ ≤ A x + B y) ↔ cut y ≤ (rank x).val := by
    by_cases hne : (S y).Nonempty
    · simp only [cut, hne, ↓reduceDIte]
      refine ⟨fun hθ =>
          Fin.le_def.1 (min'_le _ (rank x) (mem_filter.2 ⟨mem_univ _, by simpa using hθ⟩)),
        fun hle => ?_⟩
      have hmin : θ ≤ A (rank.symm ((S y).min' hne)) + B y := (mem_filter.1 (min'_mem _ hne)).2
      have hA : A (rank.symm ((S y).min' hne)) ≤ A x := by simpa using hmono (Fin.le_def.2 hle)
      linarith
    · simp only [cut, hne, ↓reduceDIte]
      exact ⟨fun hθ => (hne ⟨rank x, mem_filter.2 ⟨mem_univ _, by simpa using hθ⟩⟩).elim,
        fun hle => absurd hle (not_le_of_gt (rank x).isLt)⟩
  let S_ind : ℝ := ∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
    (if θ ≤ A x + B y then (1 : ℝ) else 0)
  let S_full : ℝ := ∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y)
  have hind_bound : |S_ind| ≤ ((K : ℝ) + 1) * (4 * discrepancy ν g) := by
    have hsplit :
        S_ind =
        (∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
          (if True ∧ True ∧ (rank x).val = cut y then (1 : ℝ) else 0)) +
        ∑ l : Fin K, ∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) *
          (if ((rank x).val / 2 ^ l.val) % 2 = 1 ∧ (cut y / 2 ^ l.val) % 2 = 0 ∧
              (rank x).val / 2 ^ (l.val + 1) = cut y / 2 ^ (l.val + 1) then (1 : ℝ) else 0) := by
      simp_rw [S_ind, hcut_iff, fun x y => indicator_le_decomp K (rank x).val (cut y) (rank x).isLt,
        mul_add, sum_add_distrib, mul_sum, true_and]
      congr 1
      exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
    rw [hsplit]
    have h0 := abs_sum_mul_indicator_eq_le ν g (fun x => (rank x).val) cut
      (fun _ => True) (fun _ => True)
    have hl (l : Fin K) := abs_sum_mul_indicator_eq_le ν g
      (fun x => (rank x).val / 2 ^ (l.val + 1)) (fun y => cut y / 2 ^ (l.val + 1))
      (fun x => ((rank x).val / 2 ^ l.val) % 2 = 1) (fun y => (cut y / 2 ^ l.val) % 2 = 0)
    calc _ ≤ |_| + ∑ l : Fin K, |_| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
      _ ≤ 4 * discrepancy ν g + ∑ _l : Fin K, (4 * discrepancy ν g) :=
          add_le_add h0 (sum_le_sum fun l _ => hl l)
      _ = ((K : ℝ) + 1) * (4 * discrepancy ν g) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsign_rew :
      ∑ x : X, ∑ y : Y, (ν (x, y)).toReal * signVal (g x y) * signVal (decide (θ ≤ A x + B y)) =
      S_full - 2 * S_ind := by
    dsimp only [S_full, S_ind]
    simp_rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h : θ ≤ A x + B y <;>
      simp only [h, decide_true, decide_false, signVal_true, signVal_false, ↓reduceIte] <;> ring
  rw [hsign_rew]
  have hfull : |S_full| ≤ discrepancy ν g := abs_sum_le_discrepancy ν g univ univ
  calc |S_full - 2 * S_ind|
      ≤ |S_full| + |2 * S_ind| := abs_sub _ _
    _ = |S_full| + 2 * |S_ind| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ discrepancy ν g + 2 * (((K : ℝ) + 1) * (4 * discrepancy ν g)) := by linarith
    _ = (8 * (K : ℝ) + 9) * discrepancy ν g := by ring

/-- Pointwise margin for `Cslib.majority`: for every `S : ℕ` (even, odd, or zero) and every
`v : BitString S`, `1 / 2 ≤ signVal (Cslib.majority S v) * ((∑ k, signVal (v k)) - 1 / 2)`. -/
theorem half_le_signVal_majority_mul_sum_sub_half {S : ℕ} (v : BitString S) :
    (1 / 2 : ℝ) ≤ signVal (Cslib.majority S v) * ((∑ k : Fin S, signVal (v k)) - 1 / 2) := by
  rw [BitString.sum_signVal_eq_sub_two_mul_weight]
  by_cases hge : (S + 1) / 2 ≤ BitString.weight v
  · rw [Cslib.majority_eq_true_iff.2 hge, signVal_true, neg_one_mul]
    cast_linarith only [(by omega : S ≤ 2 * BitString.weight v)]
  · have hm : Cslib.majority S v = false :=
      Bool.eq_false_iff.2 (mt Cslib.majority_eq_true_iff.1 hge)
    rw [hm, signVal_false, one_mul]
    cast_linarith only [(by omega : 2 * BitString.weight v + 1 ≤ S)]

/-- **Discriminator-lemma lower bound for majority-of-threshold circuits**: if a majority of `S`
real-weight linear threshold gates on `mA + mB` bits computes `g` on `BitString mA × BitString mB`,
then for every distribution `ν`, `1 ≤ (1 + 2 * S * (8 * mA + 9)) * discrepancy ν g`. -/
theorem one_le_majOfLtf_size_mul_discrepancy {mA mB S : ℕ}
    (g : BitString mA → BitString mB → Bool)
    (weights : Fin S → Fin (mA + mB) → ℝ) (thresholds : Fin S → ℝ)
    (hC : ∀ u : BitString (mA + mB),
      Cslib.majority S (fun k => ltfEval (weights k) (thresholds k) u) =
        g (fun i => u (Fin.castAdd mB i)) (fun j => u (Fin.natAdd mA j)))
    (ν : PMF (BitString mA × BitString mB)) :
    1 ≤ (1 + 2 * (S : ℝ) * (8 * (mA : ℝ) + 9)) * discrepancy ν g := by
  let f (k : Fin S) (x : BitString mA) (y : BitString mB) : Bool :=
    ltfEval (weights k) (thresholds k) (Fin.append x y)
  have hC_xy (x : BitString mA) (y : BitString mB) :
      Cslib.majority S (fun k => f k x y) = g x y := by
    simpa only [f, Fin.append_left, Fin.append_right] using hC (Fin.append x y)
  have hltf_split (k : Fin S) (x : BitString mA) (y : BitString mB) :
      f k x y = decide (thresholds k ≤
        (∑ i : Fin mA, weights k (Fin.castAdd mB i) * (x i).toNat) +
        (∑ j : Fin mB, weights k (Fin.natAdd mA j) * (y j).toNat)) := by
    simp only [f, ltfEval, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  have havg : (1 / 2 : ℝ) ≤
      ∑ x : BitString mA, ∑ y : BitString mB, (ν (x, y)).toReal *
        (signVal (g x y) * ((∑ k : Fin S, signVal (f k x y)) - 1 / 2)) := by
    calc (1 / 2 : ℝ) = (∑ p : BitString mA × BitString mB, (ν p).toReal) * (1 / 2) := by
          rw [Cslib.Probability.PMF.sum_toReal ν, one_mul]
      _ = ∑ x : BitString mA, ∑ y : BitString mB, (ν (x, y)).toReal * (1 / 2) := by
          rw [Fintype.sum_prod_type]; simp_rw [sum_mul]
      _ ≤ _ := sum_le_sum fun x _ => sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left
            (hC_xy x y ▸ half_le_signVal_majority_mul_sum_sub_half (fun k => f k x y))
            ENNReal.toReal_nonneg
  let T : ℝ := ∑ k : Fin S, ∑ x : BitString mA, ∑ y : BitString mB,
    (ν (x, y)).toReal * signVal (g x y) * signVal (f k x y)
  let U : ℝ := ∑ x : BitString mA, ∑ y : BitString mB, (ν (x, y)).toReal * signVal (g x y)
  have hexp :
      ∑ x : BitString mA, ∑ y : BitString mB, (ν (x, y)).toReal *
        (signVal (g x y) * ((∑ k : Fin S, signVal (f k x y)) - 1 / 2)) =
      T - (1 / 2 : ℝ) * U := by
    have hsplit (x : BitString mA) (y : BitString mB) :
        (ν (x, y)).toReal * (signVal (g x y) * ((∑ k : Fin S, signVal (f k x y)) - 1 / 2)) =
        (∑ k : Fin S, (ν (x, y)).toReal * signVal (g x y) * signVal (f k x y)) -
        (1 / 2 : ℝ) * ((ν (x, y)).toReal * signVal (g x y)) := by
      rw [← mul_assoc, mul_sub, mul_sum, mul_comm ((ν (x, y)).toReal * signVal (g x y)) (1 / 2)]
    simp_rw [hsplit, sum_sub_distrib]
    congr 1
    · exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
    · simp_rw [← mul_sum]
      rfl
  have hcardA : Fintype.card (BitString mA) = 2 ^ mA := by
    simp [Fintype.card_fin, Fintype.card_bool]
  have hk_bound (k : Fin S) :
      |∑ x : BitString mA, ∑ y : BitString mB,
        (ν (x, y)).toReal * signVal (g x y) * signVal (f k x y)| ≤
      (8 * (mA : ℝ) + 9) * discrepancy ν g := by
    simp_rw [hltf_split k]
    exact abs_sum_mul_signVal_ltf_le hcardA ν g _ _ (thresholds k)
  have hhalf_le : (1 / 2 : ℝ) ≤ ((S : ℝ) * (8 * (mA : ℝ) + 9) + 1 / 2) * discrepancy ν g := by
    calc (1 / 2 : ℝ)
        ≤ T - (1 / 2 : ℝ) * U := hexp ▸ havg
      _ ≤ |T - (1 / 2 : ℝ) * U| := le_abs_self _
      _ ≤ |T| + |(1 / 2 : ℝ) * U| := abs_sub _ _
      _ ≤ (∑ k : Fin S, |∑ x : BitString mA, ∑ y : BitString mB,
            (ν (x, y)).toReal * signVal (g x y) * signVal (f k x y)|) + (1 / 2 : ℝ) * |U| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          exact add_le_add (abs_sum_le_sum_abs _ _) le_rfl
      _ ≤ (∑ _k : Fin S, ((8 * (mA : ℝ) + 9) * discrepancy ν g)) +
            (1 / 2 : ℝ) * discrepancy ν g :=
          add_le_add (sum_le_sum fun k _ => hk_bound k)
            (mul_le_mul_of_nonneg_left (abs_sum_le_discrepancy ν g univ univ) (by norm_num))
      _ = ((S : ℝ) * (8 * (mA : ℝ) + 9) + 1 / 2) * discrepancy ν g := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  linarith

end Cslib.Communication
