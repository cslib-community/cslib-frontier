/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Ring.Defs
import CslibFrontier.Foundations.NumberTheory.FiniteField.Enumeration
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# A four-function bound on a dyadic cyclic group

For a power of two `D`, each of four players assigns a value in `[-1, 1]`
in a linearly ordered commutative ring to each residue modulo `2 * D`.
Only the first player must give opposite values to
antipodal residues. They score the product on a uniform quadruple summing to zero.

In the four-player modular parity game, every player uses signs, recording the answer
bit on the first half of the group and its negation on the second half. The expected
score then equals the probability of winning minus that of losing.

## Main result

* `four_sign_bound` is an original upper bound of `((2 * D) ^ 3 + 16 * D) / 3` on
  the absolute total score. Optimizing one argument at a time reduces to antipodal
  signs. The proof splits each sign sequence into its even and odd subsequences and
  bounds the sum of squared autocorrelations by induction. The two contributions
  at an odd shift differ by four modulo eight.
-/

open Finset

namespace Cslib

variable {G : Type} [AddCommGroup G] [Fintype G]

private def corr (g h : G → ℤ) (s : G) : ℤ := ∑ x, g x * h (x + s)

private theorem corr_sq_sum (g h : G → ℤ) :
    ∑ s, corr g h s ^ 2 = ∑ s, corr g g s * corr h h s := by
  simp only [corr, sq, sum_mul]
  simp only [mul_sum]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  symm
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun d => ?_
  symm
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun s => ?_
  simp only [Equiv.coe_addLeft, add_right_comm x d s]
  ring

private theorem combine_energy (g h : G → ℤ) (a : G)
    (gap : ∀ s, 16 ≤ (corr g h s - corr h g (s + a)) ^ 2) :
    (∑ s, ((corr g g s + corr h h s) ^ 2 + (corr g h s + corr h g (s + a)) ^ 2)) +
      16 * Fintype.card G ≤ 4 * ((∑ s, corr g g s ^ 2) + ∑ s, corr h h s ^ 2) := by
  have shift : ∑ s, corr h g (s + a) ^ 2 = ∑ s, corr g g s * corr h h s := by
    rw [← sum_congr rfl (fun s _ => mul_comm (corr h h s) (corr g g s)), ← corr_sq_sum]
    exact Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl
  have he (s : G) :
      (corr g g s + corr h h s) ^ 2 + (corr g h s + corr h g (s + a)) ^ 2 + 16 ≤
        (corr g g s ^ 2 + corr h h s ^ 2) + 2 * (corr g g s * corr h h s) +
          2 * (corr g h s ^ 2 + corr h g (s + a) ^ 2) := by
    linarith only [gap s]
  have hh (s : G) : 2 * (corr g g s * corr h h s) ≤ corr g g s ^ 2 + corr h h s ^ 2 := by
    linarith only [sq_nonneg (corr g g s - corr h h s)]
  have h₁ := sum_le_sum (s := univ) fun s _ => he s
  have h₂ := sum_le_sum (s := univ) fun s _ => hh s
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, shift,
    corr_sq_sum] at h₁ h₂ ⊢
  linarith only [h₁, h₂]

variable {n : ℕ} [NeZero n]

private def anti (f : ZMod (2 * n) → ℤ) :=
  ∀ x, (f x = 1 ∨ f x = -1) ∧ f (x + ↑n) = -f x

private theorem half_corr {g h : ZMod (2 * n) → ℤ} (hg : anti g) (hh : anti h)
    (s : ZMod (2 * n)) :
    corr g h s = 2 * ∑ x ∈ range n, g x * h (x + s) := by
  unfold corr
  rw [← ZMod.sum_range_natCast]
  conv_lhs => arg 1; arg 1; rw [two_mul]
  rw [sum_range_add, two_mul (∑ x ∈ range n, g x * h (x + s))]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_add, add_comm (n : ZMod (2 * n)), (hg _).2, add_right_comm, (hh _).2, neg_mul_neg]

-- On half the period, replacing the first sign by one costs a multiple of four.
-- The remaining differences telescope to twice a sign.
private theorem corr_step {g h : ZMod (2 * n) → ℤ} (hg : anti g) (hh : anti h)
    (s : ZMod (2 * n)) : (corr g h (s + 1) - corr g h s) % 8 = 4 := by
  let f := fun x : ℕ => h (x + s)
  have hd : 4 ∣ ∑ x ∈ range n, (g x - 1) * (f (x + 1) - f x) := by
    apply dvd_sum
    intro x _
    unfold f
    rcases (hg x).1 with a | a <;> rcases (hh ((↑(x + 1 : ℕ)) + s)).1 with b | b <;>
      rcases (hh (x + s)).1 with c | c <;> rw [a, b, c] <;> decide
  have he : (∑ x ∈ range n, (g x - 1) * (f (x + 1) - f x)) =
      (∑ x ∈ range n, g x * f (x + 1)) - (∑ x ∈ range n, g x * f x) -
      (f n - f 0) := by
    simp only [sub_mul, one_mul, mul_sub, sum_sub_distrib]
    have hr := (sum_range_succ' f n).symm.trans (sum_range_succ f n)
    omega
  have ha : f n = -f 0 := by simp [f, add_comm (n : ZMod (2 * n)), (hh s).2]
  have hb : f 0 = 1 ∨ f 0 = -1 := (hh _).1
  have ht : corr g h (s + 1) = 2 * ∑ x ∈ range n, g x * f (x + 1) := by
    rw [half_corr hg hh]
    simp only [f, Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ZMod (2 * n)) s]
  rw [he] at hd
  rw [ht, half_corr hg hh]
  change (2 * _ - 2 * ∑ x ∈ range n, g x * f x) % 8 = 4
  omega

private theorem corr_gap {g h : ZMod (2 * n) → ℤ} (hg : anti g) (hh : anti h)
    (s : ZMod (2 * n)) : 16 ≤ (corr g h s - corr h g (s + 1)) ^ 2 := by
  have hs : (corr g h s - corr h g s) % 8 = 0 := by
    rw [← ZMod.natCast_zmod_val s]
    generalize s.val = k
    induction k with
    | zero =>
      simp only [corr, Nat.cast_zero, add_zero, mul_comm]
      omega
    | succ k ih =>
      rw [Nat.cast_succ]
      have h₁ := corr_step hg hh k
      have h₂ := corr_step hh hg k
      omega
  have ht := corr_step hh hg s
  have ha : corr g h s - corr h g (s + 1) ≤ -4 ∨ 4 ≤ corr g h s - corr h g (s + 1) := by omega
  rcases ha with h | h <;> nlinarith

private def dbl (m : ℕ) : ZMod m →+ ZMod (2 * m) :=
  ZMod.lift m ⟨{ toFun := fun x : ℤ => 2 * (x : ZMod (2 * m))
                 map_zero' := by simp
                 map_add' := by simp [mul_add] }, by
    change 2 * ((m : ℤ) : ZMod (2 * m)) = 0
    simpa only [Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat] using ZMod.natCast_self (2 * m)⟩

private theorem dbl_nat (m x : ℕ) : dbl m x = (↑(2 * x) : ZMod (2 * m)) := by
  rw [← Int.cast_natCast x, dbl, ZMod.lift_coe]
  change 2 * ((x : ℤ) : ZMod (2 * m)) = _
  simp

private theorem split_sum (f : ZMod (2 * n) → ℤ) :
    ∑ x, f x = ∑ i, (f (dbl n i) + f (dbl n i + 1)) := by
  have h (m : ℕ) : ∑ i ∈ range (2 * m), f i =
      ∑ i ∈ range m, (f (dbl n i) + f (dbl n i + 1)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, dbl_nat,
        Nat.cast_succ, add_assoc]
  rw [← ZMod.sum_range_natCast, ← ZMod.sum_range_natCast (n := n)]
  exact h n

omit [NeZero n] in
private theorem sub_sign {f : ZMod (2 * (2 * n)) → ℤ} (hf : anti f)
    (a : ZMod (2 * (2 * n))) : anti (fun x => f (dbl (2 * n) x + a)) := by
  intro x
  refine ⟨(hf _).1, ?_⟩
  dsimp only
  rw [map_add, dbl_nat, add_right_comm, (hf _).2]

private theorem split_corr (f : ZMod (2 * n) → ℤ) (s : ZMod n) :
    let g := fun x => f (dbl n x)
    let h := fun x => f (dbl n x + 1)
    corr f f (dbl n s) = corr g g s + corr h h s ∧
      corr f f (dbl n s + 1) = corr g h s + corr h g (s + 1) := by
  have h1 : dbl n 1 = 1 + 1 := by simpa [one_add_one_eq_two] using dbl_nat n 1
  dsimp only [corr]
  constructor
  · rw [split_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [map_add, add_right_comm (dbl n x) 1]
  · rw [split_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [map_add, h1, add_assoc,
      add_left_comm (1 : ZMod (2 * n)) (dbl n s)]

private theorem energy_step {f : ZMod (2 * (2 * n)) → ℤ} (hf : anti f)
    (ih : ∀ g : ZMod (2 * n) → ℤ, anti g →
      3 * (∑ s, corr g g s ^ 2) ≤ (2 * (n : ℤ)) ^ 3 + 16 * n) :
    3 * (∑ s, corr f f s ^ 2) ≤ (2 * (↑(2 * n) : ℤ)) ^ 3 + 16 * ↑(2 * n) := by
  let g := fun x => f (dbl (2 * n) x)
  let h := fun x => f (dbl (2 * n) x + 1)
  have hg : anti g := by simpa only [add_zero] using sub_sign hf 0
  have hh : anti h := sub_sign hf 1
  have hc := combine_energy g h 1 (corr_gap hg hh)
  rw [ZMod.card] at hc
  rw [split_sum]
  simp only [(split_corr f _).1, (split_corr f _).2]
  change 3 * (∑ s, ((corr g g s + corr h h s) ^ 2 + (corr g h s + corr h g (s + 1)) ^ 2)) ≤ _
  push_cast at hc ⊢
  linarith only [hc, ih g hg, ih h hh]

private def energyClaim (m : ℕ) [NeZero m] :=
  ∀ f : ZMod (2 * m) → ℤ, anti f →
    3 * (∑ s, corr f f s ^ 2) ≤ (2 * (m : ℤ)) ^ 3 + 16 * m

private theorem dyadic_energy (d : ℕ) : energyClaim (2 ^ d) := by
  induction d with
  | zero =>
    change energyClaim 1
    intro f hf
    rw [← ZMod.sum_range_natCast]
    have hu (s) : corr f f s ^ 2 = 4 := by
      rw [half_corr hf hf]
      simp only [range_one, sum_singleton, Nat.cast_zero, zero_add]
      rcases (hf 0).1 with h | h <;> rcases (hf s).1 with h' | h' <;>
        rw [h, h'] <;> decide
    simp only [hu, sum_const, card_range, nsmul_eq_mul]
    decide
  | succ d ih =>
    simp only [pow_succ']
    exact fun _ hf => energy_step (n := 2 ^ d) hf ih

private theorem sign_energy_bound (d : ℕ) (f : ZMod (2 * 2 ^ d) → ℤ) (hf : anti f) :
    3 * (∑ s, corr f f s ^ 2) ≤ (2 * (2 : ℤ) ^ d) ^ 3 + 16 * 2 ^ d := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using dyadic_energy d f hf

omit [AddCommGroup G] in
private theorem sum_product_bound (f g : G → ℤ) {M : ℤ}
    (hf : 3 * (∑ x, f x ^ 2) ≤ M) (hg : 3 * (∑ x, g x ^ 2) ≤ M) :
    3 * (∑ x, f x * g x) ≤ M := by
  have h := sum_le_sum (s := univ) fun x _ => two_mul_le_add_sq (f x) (g x)
  simp only [mul_assoc, ← mul_sum, sum_add_distrib] at h
  omega

private theorem pair_bound (f g : G → ℤ) {M : ℤ}
    (hf : 3 * (∑ s, corr f f s ^ 2) ≤ M) (hg : 3 * (∑ s, corr g g s ^ 2) ≤ M) :
    3 * (∑ s, corr f (fun x => g (-x)) s ^ 2) ≤ M := by
  rw [corr_sq_sum]
  refine sum_product_bound _ _ hf (le_trans (le_of_eq ?_) hg)
  congr 1
  refine Fintype.sum_equiv (Equiv.neg G) _ _ fun s => ?_
  unfold corr
  congr 1
  refine Fintype.sum_equiv (Equiv.neg G) _ _ fun x => ?_
  simp only [Equiv.neg_apply, neg_add]

private theorem four_sum_eq (f g h k : G → ℤ) :
    (∑ x, ∑ y, ∑ z, f x * g y * h z * k (-(x + y + z))) =
      ∑ s, corr f (fun x => g (-x)) s * corr h (fun z => k (-z)) (-s) := by
  unfold corr
  simp only [sum_mul]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ =>
    Fintype.sum_equiv ((Equiv.addLeft x).trans (Equiv.neg G)) _ _ fun y =>
      sum_congr rfl fun z _ => ?_
  simp only [Equiv.trans_apply, Equiv.coe_addLeft, Equiv.neg_apply, neg_neg,
    show -(x + -(x + y)) = y by abel, add_comm z (x + y), mul_assoc]

variable {R : Type*} [CommRing R]

private def four (f g h k : G → R) :=
  ∑ x, ∑ y, ∑ z, f x * g y * h z * k (-(x + y + z))

private theorem rotate_four (f g h k : G → R) : four f g h k = four g h k f := by
  unfold four
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  refine Fintype.sum_equiv ((Equiv.addRight (y + z)).trans (Equiv.neg G)) _ _ fun x => ?_
  simp only [Equiv.trans_apply, Equiv.coe_addRight, Equiv.neg_apply, add_assoc,
    show -(y + (z + -(x + (y + z)))) = x by abel]
  ring

variable [LinearOrder R] [IsOrderedRing R]

-- Optimize one argument against an antipodal coefficient. On a tie, give
-- opposite answers to the two points of the same half-period class.
private theorem best_response (f c : ZMod (2 * n) → R) (hf : ∀ x, |f x| ≤ 1)
    (hc : ∀ x, c (x + ↑n) = -c x) :
    ∃ u, anti u ∧ (∑ x, f x * c x) ≤ ∑ x, (u x : R) * c x := by
  let u := fun x => if 0 < c x then (1 : ℤ) else if c x < 0 then -1 else
    if x.val < n then 1 else -1
  refine ⟨u, fun x => ⟨?_, ?_⟩, sum_le_sum fun x _ => ?_⟩
  · unfold u
    split_ifs <;> simp
  · have h : (x + ↑n).val < n ↔ n ≤ x.val := by
      have hn := NeZero.pos n
      have hx := x.val_lt
      have he : (n : ZMod (2 * n)).val = n := ZMod.val_natCast_of_lt (by omega)
      by_cases h : x.val < n
      · rw [ZMod.val_add_of_lt (by omega : x.val + (n : ZMod (2 * n)).val < 2 * n)]
        omega
      · have := ZMod.val_add_val_of_le (a := x) (b := (n : ZMod (2 * n))) (by omega)
        omega
    simp only [u, hc, h]
    simp only [neg_pos, neg_lt_zero]
    rcases lt_trichotomy (c x) 0 with h | h | h
    · simp [h, h.not_gt]
    · by_cases hx : x.val < n
      · simp [h, hx, not_le.mpr hx]
      · simp [h, hx, le_of_not_gt hx]
    · simp [h, h.not_gt]
  · have he := abs_le.mp (hf x)
    rcases lt_trichotomy (c x) 0 with hl | hz | hr
    · simpa [u, hl, hl.not_gt] using mul_le_mul_of_nonpos_right he.1 hl.le
    · simp [hz]
    · simpa [u, hr] using mul_le_mul_of_nonneg_right he.2 hr.le

private theorem improve_four (f g h k : ZMod (2 * n) → R) (hf : ∀ x, |f x| ≤ 1)
    (hk : ∀ x, k (x + ↑n) = -k x) :
    ∃ u, anti u ∧ four f g h k ≤ four g h k (fun x => (u x : R)) := by
  let c := fun x => ∑ y, ∑ z, g y * h z * k (-(x + y + z))
  have hc (x) : c (x + ↑n) = -c x := by
    have he : -(n : ZMod (2 * n)) = ↑n := by
      apply neg_eq_of_add_eq_zero_left
      rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
    have ht (y z : ZMod (2 * n)) : -(x + ↑n + y + z) = -(x + y + z) + ↑n := by
      rw [add_right_comm x, add_right_comm (x + y), neg_add, he]
    simp only [c, ht, hk, mul_neg, sum_neg_distrib]
  obtain ⟨u, hu, hle⟩ := best_response f c hf hc
  refine ⟨u, hu, ?_⟩
  rw [← rotate_four (fun x => (u x : R))]
  simpa only [four, c, mul_sum, mul_assoc] using hle

private theorem bounded_four (d : ℕ) (f g h k : ZMod (2 * 2 ^ d) → R)
    (hf : ∀ x, |f x| ≤ 1) (ha : ∀ x, f (x + ↑(2 ^ d : ℕ)) = -f x)
    (hg : ∀ x, |g x| ≤ 1) (hh : ∀ x, |h x| ≤ 1) (hk : ∀ x, |k x| ≤ 1) :
    3 * four f g h k ≤ (2 * (2 : R) ^ d) ^ 3 + 16 * 2 ^ d := by
  obtain ⟨b, hb, h₁⟩ := improve_four g h k f hg ha
  obtain ⟨c, hc, h₂⟩ := improve_four h k f (fun x => (b x : R)) hh
    fun x => by rw [(hb x).2, Int.cast_neg]
  obtain ⟨e, he, h₃⟩ := improve_four k f (fun x => (b x : R)) (fun x => (c x : R)) hk
    fun x => by rw [(hc x).2, Int.cast_neg]
  obtain ⟨a, ha', h₄⟩ := improve_four f
    (fun x => (b x : R)) (fun x => (c x : R)) (fun x => (e x : R)) hf
    fun x => by rw [(he x).2, Int.cast_neg]
  rw [rotate_four]
  have hle := h₁.trans (h₂.trans (h₃.trans h₄))
  refine le_trans (mul_le_mul_of_nonneg_left hle (by norm_num)) ?_
  suffices h : 3 * four b c e a ≤ (2 * (2 : ℤ) ^ d) ^ 3 + 16 * 2 ^ d by
    simpa only [four, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_ofNat]
      using (Int.cast_mono (R := R) h)
  unfold four
  rw [four_sum_eq]
  apply sum_product_bound
  · exact pair_bound b c (sign_energy_bound d b hb) (sign_energy_bound d c hc)
  · refine le_trans (le_of_eq ?_) (pair_bound e a (sign_energy_bound d e he)
      (sign_energy_bound d a ha'))
    congr 1
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => rfl

/-- The absolute signed sum on zero-sum quadruples for four bounded functions
into a linearly ordered commutative ring. Only the first must negate on antipodal points. -/
public theorem four_sign_bound (d : ℕ) (f g h k : ZMod (2 * 2 ^ d) → R)
    (hf : ∀ x, |f x| ≤ 1) (ha : ∀ x, f (x + ↑(2 ^ d : ℕ)) = -f x)
    (hg : ∀ x, |g x| ≤ 1) (hh : ∀ x, |h x| ≤ 1) (hk : ∀ x, |k x| ≤ 1) :
    3 * |∑ x, ∑ y, ∑ z, f x * g y * h z * k (-(x + y + z))| ≤
      (2 * (2 : R) ^ d) ^ 3 + 16 * 2 ^ d := by
  have hp := bounded_four d f g h k hf ha hg hh hk
  have hn := bounded_four d (fun x => -f x) g h k
    (fun x => by simpa using hf x) (fun x => by rw [ha]) hg hh hk
  simp only [four, neg_mul, sum_neg_distrib] at hn hp
  rw [abs_eq_max_neg]
  rw [mul_max_of_nonneg _ _ (by norm_num)]
  exact max_le hp hn

end Cslib
