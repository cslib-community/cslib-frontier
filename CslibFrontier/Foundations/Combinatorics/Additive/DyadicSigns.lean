/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Four signs in a dyadic cyclic group

For a power of two `D`, each player assigns a sign to each residue modulo `2 * D`.
Antipodal residues must receive opposite signs. The players score the product of their
signs on a uniform quadruple summing to zero. In the four-player modular parity game,
a sign records the answer bit on the first half of the group and its negation on the
second half. The expected score is the probability of winning minus that of losing.

## Main result

* `four_sign_bound` bounds the total score by `((2 * D) ^ 3 + 16 * D) / 3`.
  The proof splits each sign sequence into its even and odd subsequences and bounds
  the sum of squared autocorrelations by induction. The crucial saving comes from
  the two contributions at an odd shift differing by four modulo eight.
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

private theorem cyclic_sum {m : ℕ} [NeZero m] (f : ZMod m → ℤ) :
    ∑ i, f i = ∑ j ∈ range m, f j := by
  symm
  rw [← Fin.sum_univ_eq_sum_range (fun j => f j)]
  refine Fintype.sum_equiv (ZMod.finEquiv m) _ _ fun i => ?_
  have h : (ZMod.finEquiv m i).val = i.val := by
    cases m with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m => rfl
  rw [← h, ZMod.natCast_zmod_val]
  rfl

variable {n : ℕ} [NeZero n]

private def anti (f : ZMod (2 * n) → ℤ) :=
  ∀ x, (f x = 1 ∨ f x = -1) ∧ f (x + ↑n) = -f x

private theorem half_corr {g h : ZMod (2 * n) → ℤ} (hg : anti g) (hh : anti h)
    (s : ZMod (2 * n)) :
    corr g h s = 2 * ∑ x ∈ range n, g x * h (x + s) := by
  unfold corr
  rw [cyclic_sum]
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
  rw [cyclic_sum, cyclic_sum (m := n)]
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
    rw [cyclic_sum]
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

/-- The signed sum over four residues adding to zero modulo twice a power
of two is bounded uniformly over independent choices of antipodal signs.
Dividing by the number of triples bounds the corresponding classical bias. -/
public theorem four_sign_bound (d : ℕ) (f g h k : ZMod (2 * 2 ^ d) → ℤ)
    (hf : ∀ x, (f x = 1 ∨ f x = -1) ∧ f (x + ↑(2 ^ d : ℕ)) = -f x)
    (hg : ∀ x, (g x = 1 ∨ g x = -1) ∧ g (x + ↑(2 ^ d : ℕ)) = -g x)
    (hh : ∀ x, (h x = 1 ∨ h x = -1) ∧ h (x + ↑(2 ^ d : ℕ)) = -h x)
    (hk : ∀ x, (k x = 1 ∨ k x = -1) ∧ k (x + ↑(2 ^ d : ℕ)) = -k x) :
    3 * (∑ x, ∑ y, ∑ z, f x * g y * h z * k (-(x + y + z))) ≤
      (2 * (2 : ℤ) ^ d) ^ 3 + 16 * 2 ^ d := by
  rw [four_sum_eq]
  apply sum_product_bound
  · exact pair_bound f g (sign_energy_bound d f hf) (sign_energy_bound d g hg)
  · refine le_trans (le_of_eq ?_) (pair_bound h k (sign_energy_bound d h hh)
      (sign_energy_bound d k hk))
    congr 1
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => rfl

end Cslib
