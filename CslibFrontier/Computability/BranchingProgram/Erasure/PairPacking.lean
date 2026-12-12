/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Counting increases by comparing two destinations

In a batch of `k` trailing-ones counters, a destination with `z` zero coordinates has
weight `2^z`. This counts the two-letter histories ending there. Compare the actual
copy count at a destination to its share of the total width two steps earlier.

## Main definitions

* `zeros` counts the zero coordinates of a destination.

## Main results

* `card_le_of_gain_bound` controls the number of increases below a given threshold
  using a lower bound on the ratio of history counts for well-separated pairs.
* `card_le_of_history_bounds` bounds the number of disjoint increases with the
  proportional lower bounds and individual caps supplied by the history counts.

## Proof idea

At least one twelfth of ordered pairs have a difference in zero counts of at least
`√k / 3` in the given direction. Their weights satisfy `v / u ≥ 2 ^ (√k / 3)`.
This follows from the second and fourth moments of the difference in zero counts.
For any increase in `[a, 2a)`, at least one twenty-fourth of pairs have both this
separation and small rounding errors at both endpoints.

Fix such a pair and write `v = h * u`. The copy counts `p, q` then satisfy
`|h * p - q| ≤ 128 * a * h / 3^k`. These two integers together with a quantized
rounding error at the second destination identify the increase. Summing over
pairs bounds the number of increases on this scale by a constant times
`(4/3)^k * (a/3^k + 2^(-√k / 3))`. The first term sums geometrically and the
second is paid at most `4k` times. A weaker ratio `k/18` suffices to bound the
total number of increases.
-/

public section

namespace Cslib.BranchingPrograms.Erasure.trailingOnes

open Finset

private abbrev Dest (k : ℕ) := Fin k → Fin 3

variable {k : ℕ}

/-- Number of coordinates where the trailing run has length zero. -/
@[expose] def zeros (x : Fin k → Fin 3) : ℕ := ∑ i, if x i = 0 then 1 else 0

private def moment (k : ℕ) (f : ℤ → ℤ) : ℤ :=
  ∑ x : Dest k, ∑ y : Dest k, f (zeros x - (zeros y : ℤ))

private theorem split_sum (f : Dest (k + 1) → ℤ) :
    ∑ x, f x = ∑ x : Dest k, ∑ i : Fin 3, f (Fin.cons i x) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (n := k) (fun _ => Fin 3)) f,
    Fintype.sum_prod_type, sum_comm]
  rfl

private theorem zeros_cons (i : Fin 3) (x : Dest k) :
    zeros (Fin.cons i x) = (if i = 0 then 1 else 0) + zeros x := by
  simp only [zeros, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private theorem sum_two_pow_zeros (k : ℕ) : ∑ y : Dest k, 2 ^ zeros y = 4 ^ k := by
  simp_rw [zeros, ← prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (a : Fin 3) => 2 ^ if a = 0 then 1 else 0)]
  simp [Fin.sum_univ_three]

private theorem moment_succ (f : ℤ → ℤ) :
    moment (k + 1) f = moment k (fun d => 5 * f d + 2 * (f (d + 1) + f (d - 1))) := by
  unfold moment
  rw [split_sum]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [split_sum (k := k) (fun y => f (_ - (zeros y : ℤ)))]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp [Fin.sum_univ_three, zeros_cons, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide]
  ring_nf

private theorem moments (k : ℕ) :
    9 * moment k (· ^ 2) = 4 * k * ((3 : ℤ) ^ k) ^ 2 ∧
    27 * moment k (· ^ 4) = (16 * (k : ℤ) ^ 2 - 4 * k) * ((3 : ℤ) ^ k) ^ 2 := by
  induction k with
  | zero => simp [moment, Dest, zeros]
  | succ k ih =>
    have second (d : ℤ) : 5 * d ^ 2 + 2 * ((d + 1) ^ 2 + (d - 1) ^ 2) =
        9 * d ^ 2 + 4 := by ring
    have fourth (d : ℤ) : 5 * d ^ 4 + 2 * ((d + 1) ^ 4 + (d - 1) ^ 4) =
        9 * d ^ 4 + 24 * d ^ 2 + 4 := by ring
    rw [moment_succ, moment_succ, pow_succ (3 : ℤ) k]
    unfold moment at *
    simp only [second, fourth, sum_add_distrib, ← mul_sum, sum_const, card_univ, Dest,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    constructor
    · linarith only [ih.1]
    · linarith only [ih.2, ih.1]

-- Separate by the difference in zero counts before choosing a weight ratio.
private def far (k a b : ℕ) : ℕ := if a ≤ b ∧ k ≤ 9 * (b - a) ^ 2 then 1 else 0

private theorem sq_le_pow (n : ℕ) : n ^ 2 ≤ 2 * 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases h : n < 3
    · have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    rw [pow_succ 2]
    nlinarith

private theorem near_bound {a b : ℕ} (hab : a ≤ b) (h : far k a b = 0) :
    9 * ((a : ℤ) - b) ^ 2 ≤ k := by
  have hlt : 9 * (b - a) ^ 2 < k := by simpa [far, hab] using h
  rw [show ((a : ℤ) - b) ^ 2 = ((b : ℤ) - a) ^ 2 by ring, ← Nat.cast_sub hab]
  exact_mod_cast hlt.le

private theorem indicator (k a b : ℕ) :
    36 * (k : ℤ) * ((a : ℤ) - b) ^ 2 ≤
    9 * ((a : ℤ) - b) ^ 4 + 4 * (k : ℤ) ^ 2 +
    36 * (k : ℤ) ^ 2 * ((far k a b : ℤ) + far k b a) := by
  by_cases h : far k a b = 0 ∧ far k b a = 0
  · have near : 9 * ((a : ℤ) - b) ^ 2 ≤ k := by
      rcases le_total a b with h' | h'
      · exact near_bound h' h.1
      · rw [show ((a : ℤ) - b) ^ 2 = ((b : ℤ) - a) ^ 2 by ring]
        exact near_bound h' h.2
    rw [h.1, h.2]
    nlinarith [mul_le_mul_of_nonneg_left near (Int.natCast_nonneg k), sq_nonneg (((a : ℤ) - b) ^ 2)]
  · have pos : 1 ≤ (far k a b : ℤ) + far k b a := by omega
    nlinarith [mul_le_mul_of_nonneg_left pos (sq_nonneg (k : ℤ)),
      sq_nonneg (((a : ℤ) - b) ^ 2 - 2 * k)]

private theorem many_far (hk : 0 < k) :
    3 ^ k * 3 ^ k ≤ 12 * ∑ x : Dest k, ∑ y : Dest k, far k (zeros x) (zeros y) := by
  have h := sum_le_sum (s := univ) fun x : Dest k => fun _ =>
    sum_le_sum (s := univ) fun y : Dest k => fun _ => indicator k (zeros x) (zeros y)
  have sw :
      (∑ x : Dest k, ∑ y : Dest k, (far k (zeros y) (zeros x) : ℤ)) =
      ∑ x : Dest k, ∑ y : Dest k, (far k (zeros x) (zeros y) : ℤ) := sum_comm
  simp only [sum_add_distrib, ← mul_sum, sw, sum_const, card_univ, nsmul_eq_mul, Dest,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h
  have m := moments k
  unfold moment at m
  have final : (3 : ℤ) ^ k * 3 ^ k ≤ 12 *
      ∑ x : Dest k, ∑ y : Dest k, (far k (zeros x) (zeros y) : ℤ) := by
    apply le_of_mul_le_mul_left _ (show 0 < (k : ℤ) ^ 2 by positivity)
    have h2 := congrArg (fun n => (k : ℤ) * n) m.1
    linarith only [h, h2, m.2, show (0 : ℤ) ≤ k * ((3 : ℤ) ^ k) ^ 2 by positivity,
      show (0 : ℤ) ≤ (k : ℤ) ^ 2 * ((3 : ℤ) ^ k) ^ 2 by positivity]
  exact_mod_cast final

-- For a pair of weights u and v = h * u the two rounded counts determine
-- an integer near zero. It lies in a much shorter range than the second count.
private theorem close_counts {d n a h u v x p q r s : ℕ} (hd : 0 < d) (hh : 0 < h)
    (hv : v = h * u) (hr : d * p = x * u + r) (hs : d * q = x * v + s)
    (lr : n * r ≤ 128 * d * a) (ls : n * s ≤ 128 * d * a) :
    n * (h * p) ≤ n * q + 128 * a * h ∧ n * q ≤ n * (h * p) + 128 * a * h := by
  rw [hv] at hs
  have one : n * s ≤ (128 * d * a) * h := ls.trans (Nat.le_mul_of_pos_right _ hh)
  have two := Nat.mul_le_mul_right h lr
  have eq : d * (n * (h * p)) + n * s = d * (n * q) + n * r * h := by
    calc
      _ = n * h * (d * p) + n * s := by ring
      _ = n * (d * q) + n * r * h := by rw [hr, hs]; ring
      _ = _ := by ring
  constructor <;> apply Nat.le_of_mul_le_mul_left _ hd <;>
    linarith only [eq, one, two, Nat.zero_le (n * s), Nat.zero_le (n * r * h)]

private theorem count_codes {u v h c l a : ℕ} (s : Finset ℕ) (p q r : ℕ → ℕ)
    (hav : 0 < a * v)
    (hp : ∀ i ∈ s, 0 < p i ∧ p i ≤ u)
    (hc : ∀ i ∈ s, h * p i ≤ q i + c ∧ q i ≤ h * p i + c)
    (hl : ∀ i ∈ s, r i / (a * v) ≤ l)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i < j → q i = q j → r j + a * v ≤ r i) :
    s.card ≤ u * ((2 * c + 1) * (l + 1)) := by
  let code := fun i => (p i - 1, h * p i + c - q i, r i / (a * v))
  have ne (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (hij : i < j) : code i ≠ code j := by
    intro eq
    obtain ⟨eq1, eq'⟩ := Prod.mk.inj eq
    obtain ⟨eq2, eq3⟩ := Prod.mk.inj eq'
    have pi := hp i hi
    have pj := hp j hj
    have ci := hc i hi
    have cj := hc j hj
    have ep : p i = p j := by omega
    rw [ep] at eq2 ci
    have div := Nat.div_le_div_right (c := a * v) (sep i hi j hj hij (by omega))
    rw [Nat.add_div_right _ hav] at div
    omega
  let target := range u ×ˢ (range (2 * c + 1) ×ˢ range (l + 1))
  suffices s.card ≤ target.card by simpa [target] using this
  refine card_le_card_of_injOn code ?_ ?_
  · intro i hi
    have pi := hp i hi
    have ci := hc i hi
    have hv := hl i hi
    apply mem_product.mpr
    refine ⟨mem_range.mpr ?_, mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩⟩ <;>
      simp only [code] <;> omega
  · intro i hi j hj he
    exact le_antisymm (le_of_not_gt fun h => ne j hj i hi h he.symm)
      (le_of_not_gt fun h => ne i hi j hj h he)

private theorem code_bound {n d k u v h a c l : ℕ} (hv : v = h * u) (hv' : 0 < v)
    (hk : k * u ≤ 18 * v) (hc : n * c ≤ 128 * a * h) (hl : n * v * l ≤ 128 * d) :
    k * n * n * (u * ((2 * c + 1) * (l + 1))) ≤
      (256 * k * a + 18 * n) * (n * v + 128 * d) := by
  have left : k * n * u * (2 * c + 1) ≤ (256 * k * a + 18 * n) * v := by
    rw [hv] at hk ⊢
    linarith only [Nat.mul_le_mul_left (k * u) hc, Nat.mul_le_mul_left n hk]
  have right : n * v * (l + 1) ≤ n * v + 128 * d := by rw [Nat.mul_succ]; omega
  apply Nat.le_of_mul_le_mul_right _ hv'
  convert Nat.mul_le_mul left right using 1 <;> ring

private theorem count_pair {n d k u v h a H : ℕ} (hn : 0 < n) (hd : 0 < d)
    (ha : 0 < a) (hh : 0 < h) (hv : v = h * u) (hv' : 0 < v) (hk : k * u ≤ 18 * v)
    (s : Finset ℕ) (x p q e r : ℕ → ℕ)
    (hp : ∀ i ∈ s, 0 < p i ∧ d * p i ≤ H * u)
    (he : ∀ i ∈ s, d * p i = x i * u + e i ∧ n * e i ≤ 128 * d * a)
    (hr : ∀ i ∈ s, d * q i = x i * v + r i ∧ n * r i ≤ 128 * d * a)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i < j → q i = q j → r j + a * v ≤ r i) :
    d * (k * n * n * s.card) ≤ H * ((256 * k * a + 18 * n) * (n * v + 128 * d)) := by
  let c := 128 * a * h / n
  let l := 128 * d / (n * v)
  have small {i j : ℕ} (hij : n * i ≤ n * j + 128 * a * h) : i ≤ j + c := by
    have sub : i - j ≤ c := by
      unfold c
      rw [Nat.le_div_iff_mul_le hn, mul_comm, Nat.mul_sub]
      omega
    omega
  have hc (i : ℕ) (hi : i ∈ s) : h * p i ≤ q i + c ∧ q i ≤ h * p i + c := by
    have near := close_counts hd hh hv (he i hi).1 (hr i hi).1 (he i hi).2 (hr i hi).2
    exact ⟨small near.1, small near.2⟩
  have hl (i : ℕ) (hi : i ∈ s) : r i / (a * v) ≤ l := by
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos hn hv')).mpr
    apply Nat.le_of_mul_le_mul_right _ ha
    calc
      _ = n * (r i / (a * v) * (a * v)) := by ring
      _ ≤ n * r i := Nat.mul_le_mul_left n (Nat.div_mul_le_self _ _)
      _ ≤ _ := (hr i hi).2
  have cap (i : ℕ) (hi : i ∈ s) : 0 < p i ∧ p i ≤ H * u / d :=
    ⟨(hp i hi).1, (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact (hp i hi).2)⟩
  have codes := count_codes s p q r (Nat.mul_pos ha hv') cap hc hl sep
  have slots := Nat.div_mul_le_self (H * u) d
  calc
    _ ≤ d * (k * n * n * (H * u / d * ((2 * c + 1) * (l + 1)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ codes)
    _ = k * n * n * ((H * u / d * d) * ((2 * c + 1) * (l + 1))) := by ac_rfl
    _ ≤ k * n * n * (H * u * ((2 * c + 1) * (l + 1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ slots)
    _ = H * (k * n * n * (u * ((2 * c + 1) * (l + 1)))) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (code_bound hv hv' hk (Nat.mul_div_le _ _) (Nat.mul_div_le _ _))

private def mark (k a u v r s : ℕ) : ℕ :=
  if far k u v = 1 ∧ 3 ^ k * r ≤ 128 * 4 ^ k * a ∧ 3 ^ k * s ≤ 128 * 4 ^ k * a
  then 1 else 0

private theorem many_marked (hk : 0 < k) {a : ℕ} (ha : 0 < a)
    (r : Dest k → ℕ) (hr : ∑ y, r y ≤ 2 * 4 ^ k * a) :
    3 ^ k * 3 ^ k ≤ 24 * ∑ x : Dest k, ∑ y : Dest k,
      mark k a (zeros x) (zeros y) (r x) (r y) := by
  let d := 4 ^ k * a
  have h (x y : Dest k) : 128 * d * far k (zeros x) (zeros y) ≤
      128 * d * mark k a (zeros x) (zeros y) (r x) (r y) + 3 ^ k * r x + 3 ^ k * r y := by
    unfold mark
    rw [mul_assoc 128 (4 ^ k) a]
    have hf : far k (zeros x) (zeros y) ≤ 1 := by unfold far; split <;> omega
    have cases : far k (zeros x) (zeros y) = 0 ∨ far k (zeros x) (zeros y) = 1 := by omega
    unfold d
    rcases cases with he | he <;> rw [he] <;> split <;> simp only [mul_one, mul_zero] <;> omega
  have bound := sum_le_sum (s := univ) fun x => fun _ =>
    sum_le_sum (s := univ) fun y => fun _ => h x y
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul,
    Dest, Fintype.card_fun, Fintype.card_fin] at bound
  have lower := Nat.mul_le_mul_left (128 * d) (many_far hk)
  have upper := Nat.mul_le_mul_left (3 ^ k * 3 ^ k) hr
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d by unfold d; positivity)
  dsimp only [d] at bound lower ⊢
  linarith only [bound, lower, upper, Nat.zero_le (3 ^ k * 3 ^ k * (4 ^ k * a))]

variable (w g : ℕ → ℕ) (p r : ℕ → (Fin k → Fin 3) → ℕ)
  (hp : ∀ i y, p i y ≤ 2 ^ zeros y)
  (hr : ∀ i y, 4 ^ k * p i y = w i * 2 ^ zeros y + r i y)
  (hsum : ∀ i, ∑ y, r i y = 4 ^ k * g i)
  (hsep : ∀ i j, i < j → w i + g i ≤ w j)

include hsep in
private theorem sum_le_of_sep {M : ℕ} (s : Finset ℕ) (hM : ∀ i ∈ s, w i + g i ≤ M) :
    ∑ i ∈ s, g i ≤ M := by
  induction s using Finset.induction_on_max generalizing M with
  | empty => simp
  | insert m t hmax ih =>
    rw [sum_insert (fun hm => (hmax m hm).false)]
    have ht := ih (M := w m) fun i hi => hsep i m (hmax i hi)
    have hm := hM m (mem_insert_self m t)
    omega

variable {R : ℕ} (hR : ∀ n : ℕ, k ≤ 9 * n ^ 2 → R ≤ 18 * 2 ^ n)

variable {H : ℕ}

include hr hsep hR in
private theorem few_marked {a : ℕ} (ha : 0 < a) (s : Finset ℕ)
    (hs : ∀ i ∈ s, a ≤ g i)
    (hcap : ∀ i ∈ s, ∀ y, 3 ^ k * r i y ≤ 128 * 4 ^ k * g i →
      0 < p i y ∧ 4 ^ k * p i y ≤ H * 2 ^ zeros y) (x y : Dest k) :
    4 ^ k * (R * 3 ^ k * 3 ^ k * (∑ i ∈ s, mark k a (zeros x) (zeros y) (r i x) (r i y))) ≤
      H * ((256 * R * a + 18 * 3 ^ k) * (3 ^ k * 2 ^ zeros y + 128 * 4 ^ k)) := by
  by_cases hf : far k (zeros x) (zeros y) = 1
  · have h : zeros x ≤ zeros y ∧ k ≤ 9 * (zeros y - zeros x) ^ 2 := by
      simpa [far] using hf
    have ratio : R * 2 ^ zeros x ≤ 18 * 2 ^ zeros y := by
      have le := Nat.mul_le_mul_right (2 ^ zeros x) (hR _ h.2)
      rwa [mul_assoc, Nat.pow_sub_mul_pow 2 h.1] at le
    unfold mark
    rw [← card_filter]
    refine count_pair (by positivity) (by positivity) ha (Nat.two_pow_pos (zeros y - zeros x))
      (Nat.pow_sub_mul_pow 2 h.1).symm (Nat.two_pow_pos _) ratio _ w (fun i => p i x)
      (fun i => p i y) (fun i => r i x) (fun i => r i y)
      (fun i hi => hcap i (mem_filter.mp hi).1 x ((mem_filter.mp hi).2.2.1.trans
        (Nat.mul_le_mul_left _ (hs i (mem_filter.mp hi).1))))
      (fun i hi => ⟨hr i x, (mem_filter.mp hi).2.2.1⟩)
      (fun i hi => ⟨hr i y, (mem_filter.mp hi).2.2.2⟩) ?_
    intro i hi j _ hij he
    have le := Nat.mul_le_mul_right (2 ^ zeros y)
      ((Nat.add_le_add_left (hs i (mem_filter.mp hi).1) _).trans (hsep i j hij))
    rw [add_mul] at le
    have eq := hr i y
    rw [he, hr j y] at eq
    omega
  · simp [mark, hf]

include hr hsum hsep

include hR in
private theorem bound_scale {a : ℕ} (ha : 0 < a) (s : Finset ℕ)
    (hs : ∀ i ∈ s, a ≤ g i ∧ g i < 2 * a)
    (hcap : ∀ i ∈ s, ∀ y, 3 ^ k * r i y ≤ 128 * 4 ^ k * g i →
      0 < p i y ∧ 4 ^ k * p i y ≤ H * 2 ^ zeros y) :
    R * 3 ^ k * 3 ^ k * s.card ≤ 3096 * (256 * R * a + 18 * 3 ^ k) * H := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hcard : s.card ≤ H :=
      calc s.card = ∑ _ ∈ s, 1 := by simp
        _ ≤ ∑ i ∈ s, g i := sum_le_sum fun i hi => ha.trans_le (hs i hi).1
        _ ≤ H := sum_le_of_sep w g hsep s fun i hi => by
          have h0 : p i Fin.elim0 = w i + r i Fin.elim0 := by
            simpa [zeros] using hr i Fin.elim0
          have hs0 : r i Fin.elim0 = g i := by
            rw [← Fintype.sum_subsingleton (r i) Fin.elim0, hsum i, pow_zero, one_mul]
          have hc : p i Fin.elim0 ≤ H := by
            simpa [zeros] using
              (hcap i hi Fin.elim0 (by simp only [pow_zero, one_mul, hs0]; omega)).2
          omega
    have hR0 : R ≤ 18 := by simpa using hR 0 (by simp)
    simpa only [pow_zero, mul_one] using
      (Nat.mul_le_mul hR0 hcard).trans (Nat.mul_le_mul_right H (by omega))
  have lo := sum_le_sum (s := s) fun i hi => many_marked hk ha (r i) (by
    rw [hsum]
    exact (Nat.mul_le_mul_left _ (hs i hi).2.le).trans_eq (by ring))
  rw [sum_const, smul_eq_mul, ← mul_sum, sum_comm] at lo
  have hi := sum_le_sum (s := univ) fun x => fun _ =>
    sum_le_sum (s := univ) fun y => fun _ =>
      few_marked w g p r hr hsep hR ha s (fun i hi => (hs i hi).1) hcap x y
  simp only [← mul_sum, sum_add_distrib, sum_two_pow_zeros, sum_const, card_univ, smul_eq_mul] at hi
  simp only [Dest, Fintype.card_fun, Fintype.card_fin] at hi
  let c := 4 ^ k * (R * 3 ^ k * 3 ^ k)
  simp_rw [← mul_assoc (4 ^ k) (R * 3 ^ k * 3 ^ k)] at hi
  have rearr : ∀ x : Dest k,
      (∑ i ∈ s, ∑ y, mark k a (zeros x) (zeros y) (r i x) (r i y)) =
      ∑ y, ∑ i ∈ s, mark k a (zeros x) (zeros y) (r i x) (r i y) := fun _ => sum_comm
  simp_rw [rearr] at lo
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4 ^ k * (3 ^ k * 3 ^ k) by positivity)
  calc
    _ = c * (s.card * (3 ^ k * 3 ^ k)) := by unfold c; ring
    _ ≤ _ := Nat.mul_le_mul_left c lo
    _ = 24 * (c * _) := by rw [mul_left_comm c]
    _ ≤ _ := Nat.mul_le_mul_left 24 hi
    _ = _ := by ring

include hR in
/-- Count disjoint positive increases below `2^b`. The parameter `R/18` is a lower
bound on the ratio of weights when the squared difference of zero counts is at
least `k/9`. Choosing `R = 18 * 2^m` for `9 * m^2 ≤ k` keeps the accumulated
cost of the `b` scales small even when the gains are tiny. The cap `H` only needs
to control copy counts at destinations whose slack is at most 128 times the mean. -/
theorem card_le_of_gain_bound (b : ℕ) (s : Finset ℕ)
    (hs : ∀ i ∈ s, 0 < g i ∧ g i < 2 ^ b)
    (hcap : ∀ i ∈ s, ∀ y, 3 ^ k * r i y ≤ 128 * 4 ^ k * g i →
      0 < p i y ∧ 4 ^ k * p i y ≤ H * 2 ^ zeros y) :
    R * 3 ^ k * 3 ^ k * s.card ≤ 3096 * (256 * R * 2 ^ b + 18 * 3 ^ k * b) * H := by
  induction b generalizing s with
  | zero =>
    have he : s = ∅ := eq_empty_of_forall_notMem fun i hi =>
      (Nat.not_lt_of_le (hs i hi).1) (hs i hi).2
    simp [he]
  | succ b ih =>
    let test := fun i => g i < 2 ^ b
    rw [← card_filter_add_card_filter_not (s := s) test, mul_add]
    have lo := ih (s.filter test)
      (fun i hi => ⟨(hs i (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩)
      (fun i hi => hcap i (mem_filter.mp hi).1)
    have hi := bound_scale w g p r hr hsum hsep hR (Nat.two_pow_pos b)
      (s.filter fun i => ¬test i) (fun i hi => by
        obtain ⟨hi, ht⟩ := mem_filter.mp hi
        rw [← pow_succ']
        exact ⟨not_lt.mp ht, (hs i hi).2⟩) (fun i hi => hcap i (mem_filter.mp hi).1)
    exact (Nat.add_le_add lo hi).trans_eq (by rw [pow_succ 2 b]; ring)

include hp in
/-- Bound the number of disjoint increases in total width. Each increase `g i`
starts at `w i`. Counts `p i` are bounded by the two-letter history counts and
overshoot the ideal proportional allocation by `r i / 4^k` in each coordinate.
The separation hypothesis orders the intervals by increasing width. -/
theorem card_le_of_history_bounds (s : Finset ℕ) (hs : ∀ i ∈ s, 0 < g i) :
    s.card * 3 ^ k ≤ 2 ^ 22 * 4 ^ k := by
  have hbound (i : ℕ) : w i + g i ≤ 4 ^ k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 ^ k by positivity)
    calc 4 ^ k * (w i + g i) = ∑ y : Dest k, 4 ^ k * p i y := by
          simp only [hr, sum_add_distrib, ← mul_sum, sum_two_pow_zeros, hsum]
          ring
      _ ≤ 4 ^ k * 4 ^ k := by
          rw [← sum_two_pow_zeros, mul_sum]
          exact sum_le_sum fun y _ => Nat.mul_le_mul_left _ (hp i y)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hcard : s.card ≤ 1 := by
      simpa using (sum_le_sum hs).trans (sum_le_of_sep w g hsep s fun i _ => hbound i)
    omega
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  let m := s.min' hne
  let s' := s.erase m
  have hpos (i : ℕ) (hi : i ∈ s') (y : Dest k) : 0 < p i y := by
    have hmi : m < i :=
      lt_of_le_of_ne (min'_le s i (mem_of_mem_erase hi)) (ne_of_mem_erase hi).symm
    have hw : 0 < w i :=
      (hs m (min'_mem s hne)).trans_le ((Nat.le_add_left _ _).trans (hsep m i hmi))
    exact Nat.pos_of_mul_pos_left (by rw [hr i y]; positivity)
  let s₁ := s'.filter fun i => g i ≤ 2 * 3 ^ k
  let s₂ := s'.filter fun i => ¬g i ≤ 2 * 3 ^ k
  have hlarge : s₂.card * 3 ^ k ≤ 4 ^ k := by
    simpa only [sum_const, smul_eq_mul] using (sum_le_sum fun i hi => Nat.le_of_lt <|
      (Nat.le_mul_of_pos_left _ (by decide)).trans_lt (not_le.mp (mem_filter.mp hi).2)).trans
      (sum_le_of_sep w g hsep s₂ fun i _ => hbound i)
  let b := (2 * 3 ^ k).log2 + 1
  have hb : b ≤ 4 * k := by
    have hl : (2 * 3 ^ k).log2 < 2 * k + 2 := (Nat.log2_lt (by positivity)).mpr <|
      (Nat.mul_lt_mul_of_pos_right (by decide : 2 < 2 ^ 2) (by positivity)).trans_le <| by
        rw [pow_add, pow_mul, mul_comm]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 3 ≤ 2 ^ 2 by decide) k)
    omega
  have hb' : 2 ^ b ≤ 4 * 3 ^ k :=
    (pow_succ 2 _).le.trans <|
      (Nat.mul_le_mul_right 2 (Nat.log2_self_le (by positivity))).trans_eq (by ring)
  have ratio (n : ℕ) (hn : k ≤ 9 * n ^ 2) : k ≤ 18 * 2 ^ n :=
    hn.trans ((Nat.mul_le_mul_left 9 (sq_le_pow n)).trans_eq (by ring))
  have bound := card_le_of_gain_bound w g p r hr hsum hsep ratio b s₁
    (fun i hi => ⟨hs i (mem_of_mem_erase (mem_filter.mp hi).1),
      (mem_filter.mp hi).2.trans_lt Nat.lt_log2_self⟩)
    (fun i hi y _ => ⟨hpos i (mem_filter.mp hi).1 y, Nat.mul_le_mul_left (4 ^ k) (hp i y)⟩)
  have hsmall : s₁.card * 3 ^ k ≤ 3393216 * 4 ^ k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k * 3 ^ k by positivity)
    linarith only [bound, Nat.mul_le_mul_right (k * 4 ^ k) hb',
      Nat.mul_le_mul_right (3 ^ k * 4 ^ k) hb]
  calc s.card * 3 ^ k = (s₁.card + s₂.card + 1) * 3 ^ k := by
        rw [← card_erase_add_one (min'_mem s hne), card_filter_add_card_filter_not]
    _ = s₁.card * 3 ^ k + s₂.card * 3 ^ k + 3 ^ k := by ring
    _ ≤ 3393216 * 4 ^ k + 4 ^ k + 4 ^ k :=
        Nat.add_le_add (Nat.add_le_add hsmall hlarge) (Nat.pow_le_pow_left (by decide) k)
    _ ≤ 2 ^ 22 * 4 ^ k := by linarith only [Nat.zero_le (4 ^ k)]
end Cslib.BranchingPrograms.Erasure.trailingOnes
