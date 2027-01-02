/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.InteractiveTesting.Grid
public import CslibFrontier.Probability.InteractiveTesting.OneSided
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A label path with small charges for any serial testing policy

Track the two cumulative charges above a linear budget. At each launch, the two
positive excesses prescribe weights for choosing a grid label. The label controls
both possible finishes before the policy chooses one. The sum of squared positive
excesses can therefore increase by only a bounded amount.

## Main results

* `IsSerial.exists_small_charges` constructs the path by induction on the horizon.
* `IsSerial.errorSum_lower` charges the probability of this single uniform path.

These are original estimates for the finite one-sided flag experiment.
-/

public section

namespace Cslib.Probability.InteractiveTesting

variable {k n : ℕ}

private noncomputable def potential (u v : ℝ) : ℝ :=
  max 0 u ^ 2 + max 0 v ^ 2

private theorem square_step {u a c K : ℝ} (ha : 0 ≤ a) (ha' : a ≤ K)
    (hc : 0 ≤ c) (hc' : c ≤ K) :
    max 0 (u + a - c) ^ 2 ≤ max 0 u ^ 2 + 2 * max 0 u * (a - c) + K ^ 2 := by
  have hs : (a - c) ^ 2 ≤ K ^ 2 := by
    have h : |a - c| ≤ K := abs_le.mpr ⟨by linarith, by linarith⟩
    simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  have h : max 0 (u + a - c) ^ 2 ≤ (max 0 u + (a - c)) ^ 2 := by
    rcases le_total (u + a - c) 0 with h | h
    · rw [max_eq_left h, zero_pow (by decide)]
      exact sq_nonneg _
    · rw [max_eq_right h]
      apply pow_le_pow_left₀ h
      linarith only [le_max_right (0 : ℝ) u]
  linarith only [h, hs]

private theorem potential_step (hk : 2 ≤ k) (u v : ℝ) :
    ∃ i : Fin (k - 1), ∀ b : Bool,
      potential (u + (if b then leftCost i else 0) - (k : ℝ) / (k - 1 : ℝ))
        (v + (if b then 0 else rightCost i) - (k : ℝ) / (k - 1 : ℝ)) ≤
        potential u v + 2 * (k : ℝ) ^ 2 := by
  let c := (k : ℝ) / (k - 1 : ℝ)
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hc : 0 ≤ c := div_nonneg (by linarith) (by linarith)
  have hc' : c ≤ k := div_le_self (by positivity) (by linarith)
  obtain ⟨i, hu, hv⟩ := exists_cost_le hk (le_max_left 0 u) (le_max_left 0 v)
  obtain ⟨hl, hl', hr, hr', _⟩ := cost_bounds i
  have hz := Nat.cast_nonneg (α := ℝ) k
  refine ⟨i, ?_⟩
  intro b
  unfold potential
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    linarith only [square_step (u := u) (le_refl 0) hz hc hc',
      square_step (u := v) hr hr' hc hc', hv]
  · simp only [↓reduceIte]
    linarith only [square_step (u := u) hl hl' hc hc',
      square_step (u := v) (le_refl 0) hz hc hc', hu]

private theorem path_potential (hk : 2 ≤ k)
    {π : (Fin n → Fin (k - 1)) → Fin n → Bool} (hπ : IsSerial π) (u v : ℝ) :
    ∃ s, potential (u + leftSum leftCost s (π s) - n * ((k : ℝ) / (k - 1 : ℝ)))
      (v + rightSum rightCost s (π s) - n * ((k : ℝ) / (k - 1 : ℝ))) ≤
      potential u v + n * (2 * (k : ℝ) ^ 2) := by
  induction n generalizing u v with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp [leftSum, rightSum]
  | succ n ih =>
    obtain ⟨a, ha⟩ := potential_step hk u v
    specialize ha (π (fun _ => a) 0)
    let c := (k : ℝ) / (k - 1 : ℝ)
    obtain ⟨t, ht⟩ := ih (hπ.tail a)
      (u + (if π (fun _ => a) 0 then leftCost a else 0) - c)
      (v + (if π (fun _ => a) 0 then 0 else rightCost a) - c)
    refine ⟨Fin.cons a t, ?_⟩
    unfold leftSum rightSum at ht ⊢
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Nat.cast_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hπ.head]
    have he (x y z : ℝ) :
        x + (y + z) - (↑n + 1) * c = x + y - c + z - ↑n * c := by ring
    rw [he, he]
    apply ht.trans
    dsimp [c]
    linarith only [ha]

/-- A serial policy has a label path on which both charges are at most the linear
budget plus any nonnegative radius covering the squared potential. -/
theorem IsSerial.exists_small_charges {π : (Fin n → Fin (k - 1)) → Fin n → Bool}
    (hπ : IsSerial π) (hk : 2 ≤ k) {r : ℝ} (hr : 0 ≤ r)
    (hr' : n * (2 * (k : ℝ) ^ 2) ≤ r ^ 2) :
    ∃ s, max (leftSum leftCost s (π s)) (rightSum rightCost s (π s)) ≤
      n * ((k : ℝ) / (k - 1 : ℝ)) + r := by
  obtain ⟨s, hs⟩ := path_potential hk hπ 0 0
  have hzero : potential 0 0 = 0 := by simp [potential]
  rw [hzero, zero_add, zero_add, zero_add] at hs
  unfold potential at hs
  refine ⟨s, max_le ?_ ?_⟩
  · rw [add_comm, ← sub_le_iff_le_add]
    exact (le_max_right 0 _).trans (le_of_sq_le_sq
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (hs.trans hr')) hr)
  · rw [add_comm, ← sub_le_iff_le_add]
    exact (le_max_right 0 _).trans (le_of_sq_le_sq
      ((le_add_of_nonneg_left (sq_nonneg _)).trans (hs.trans hr')) hr)

/-- The probability of one path already forces a lower bound on the error of any
serial policy. The first term in the exponent pays for its uniform labels. -/
theorem IsSerial.errorSum_lower {π : (Fin n → Fin (k - 1)) → Fin n → Bool}
    (hπ : IsSerial π) (hk : 2 ≤ k) {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hr' : n * (2 * (k : ℝ) ^ 2) ≤ r ^ 2) :
    Real.exp (-(n * Real.log (k - 1 : ℝ)) - B * (n * ((k : ℝ) / (k - 1 : ℝ)) + r)) ≤
      errorSum B leftCost rightCost π := by
  obtain ⟨s, hs⟩ := hπ.exists_small_charges hk hr hr'
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 < (k : ℝ) - 1 := by linarith
  unfold errorSum
  have he : ((k : ℝ) - 1) ^ n = Real.exp (n * Real.log (k - 1 : ℝ)) := by
    rw [Real.exp_natCast_mul, Real.exp_log hpos]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one,
    le_div_iff₀ (pow_pos hpos n), he, ← Real.exp_add]
  apply le_trans _ (Finset.single_le_sum
    (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ s))
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hs hB]

end Cslib.Probability.InteractiveTesting
