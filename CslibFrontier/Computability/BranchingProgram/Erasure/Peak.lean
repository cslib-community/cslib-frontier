/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.Erasure
import CslibFrontier.Computability.BranchingProgram.Erasure.PairPacking
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Peak width for a fixed three-state computation

Each of `k` streams counts its trailing ones, capped at two. A tracker must report the
whole tuple after each step. For each fixed input vector, the next physical state and a
discarded `k`-bit tag must determine the previous physical state. The encoding may change
with the layer and may mix the streams.

No fixed batch size detects all savings in peak width for this one machine. Increasing
the horizon can make any prescribed range of small batches cost the full product, yet
all sufficiently large batches at that same horizon still save states.

## Main definitions

* `peak` takes the maximum of the optimal layer widths over a finite horizon.
* `trailingOnes` is the fixed transition table.
* `trailingOnes.space` measures the peak width for the batched table starting at zero.

## Main results

* `isLeast_peak` identifies the optimum over trackers with positive tag capacities.
* `trailingOnes.space_two` gives the exact width after two steps.
* `trailingOnes.space_bounds` bounds the width by counting histories and rounding losses.
* `trailingOnes.space_eq_four_pow` gives an upper bound on the time to reach full width.
* `trailingOnes.delayed_savings` gives a logarithmic window between full width and savings.
* `trailingOnes.card_small_gains` bounds the time spent making small two-step gains.
* `trailingOnes.card_small_gains_below` scales this estimate to a given width budget.
* `trailingOnes.space_eq_four_pow_of_long` removes the linear factor in the time bound.
* `trailingOnes.constant_window` makes the window independent of the cutoff.

## Proof idea

A destination determines the latest input vector, so incoming counts add linearly.
Two inputs determine the destination irrespective of the starting state. Thus before
rounding, the two-step transfer distributes the total width proportionally to the
numbers of two-letter histories ending at each destination. Their sum is `4^k`.

Rounding makes the total width nondecreasing. To bound the time until it reaches
`4^k`, group two-step increases by powers of two. For each increase in `[a, 2a)`,
at least half the destinations have small rounding error. At a given destination,
if two such increases end with the same copy count, the error drops by at least
`a` times the destination's share of histories. Counting these possibilities bounds
the number of increases at each scale by `10 * 4^k / 3^k`.

The stronger bound counts pairs of destinations. Each zero coordinate doubles the
number of histories. A pair whose history counts have a large ratio gives a tighter
bound on the possible copy counts. Applying `card_le_of_history_bounds` to the even
layers bounds the total number of increases by `2^22 * 4^k / 3^k`. This gives a
window of 56 streams regardless of the cutoff. The earlier estimate gives a
smaller time bound when `40 * k < 2^23`.

Keeping the threshold in the counting argument controls slow progress separately.
Among even layers before saturation, the number at which the next two steps add
fewer than `2^b` states is at most a constant times
`(4/3)^k * (2^b / 3^k + b / 2^m)` whenever `9 * m^2 ≤ k`.
If `256 * 2^b ≤ 3^k`, each selected destination has rounding error at most half
a copy. Since its count is positive, it needs at most twice its proportional
share. Up to width `w`, this replaces the factor `4^k` by `2 * w`.
-/

public section

namespace Cslib.BranchingPrograms.Erasure

open Finset

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  (δ : ℕ → S → A → S) (start : S) (d : ℕ → ℕ)

/-- Maximum optimal width through layer `T`, including layer zero. See `isLeast_peak`. -/
@[expose] def peak (T : ℕ) : ℕ := (range (T + 1)).sup (width δ start d)

/-- One tracker attains the minimum peak, allowing arbitrary layer-dependent encodings. -/
theorem isLeast_peak (hd : ∀ i, 0 < d i) (T : ℕ) :
    IsLeast {p | ∃ w, Tracks δ start d w ∧ ∀ t ≤ T, w t ≤ p} (peak δ start d T) := by
  obtain ⟨attain, least⟩ := isLeast_width δ start d hd
  constructor
  · exact ⟨_, attain, fun t ht => le_sup (mem_range.mpr (Nat.lt_succ_of_le ht))⟩
  · rintro p ⟨w, hw, hp⟩
    exact Finset.sup_le fun t ht => (least hw t).trans (hp t (Nat.le_of_lt_succ (mem_range.mp ht)))

/-- Count the ones since the last zero, saturating at two. -/
@[expose] def trailingOnes (_ : ℕ) (x : Fin 3) (a : Bool) : Fin 3 :=
  if a then (if x = 0 then 1 else 2) else 0

namespace trailingOnes

/-- The optimum peak through time `t` for `k` streams with a shared `k`-bit tag. -/
@[expose] def space (k t : ℕ) : ℕ :=
  peak (batch trailingOnes k) (fun _ => 0) (fun _ => 2 ^ k) t

-- Every destination determines the last letter. This turns the maximum in
-- `incoming` into a sum and gives the following counting identity.
private theorem sum_incoming (f : S → A → S) (letter : S → A)
    (hl : ∀ x a, letter (f x a) = a) (m g : S → ℕ) :
    (∑ y, incoming f m y * g y) = ∑ x, m x * ∑ a, g (f x a) := by
  have h (y : S) : incoming f m y = ∑ a, ∑ x, if f x a = y then m x else 0 := by
    refine le_antisymm (Finset.sup_le fun a ha => ?_) ?_
    · exact single_le_sum (f := fun b => ∑ x, if f x b = y then m x else 0)
        (fun _ _ => Nat.zero_le _) ha
    rw [sum_eq_single (letter y)]
    · exact Finset.le_sup_of_le (mem_univ (letter y)) le_rfl
    · intro a _ ha
      refine sum_eq_zero fun x _ => ite_eq_right ?_
      exact fun he => ha ((hl x a).symm.trans (congrArg letter he))
    · simp
  simp only [h, sum_mul, ite_mul, zero_mul, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun a _ => by
    rw [sum_comm]
    simp

variable (k : ℕ)

private abbrev X := Fin k → Fin 3
private abbrev L := Fin k → Bool

private def step : X k → L k → X k := batch trailingOnes k 0
private def mass (t : ℕ) : X k → ℕ :=
  copies (batch trailingOnes k) (fun _ => 0) (fun _ => 2 ^ k) t
private def total (t : ℕ) : ℕ := ∑ y, mass k t y

private theorem next (t : ℕ) (y : X k) :
    mass k (t + 1) y = incoming (step k) (mass k t) y ⌈/⌉ 2 ^ k := by
  rw [mass, copies]
  rfl

private theorem flow (m g : X k → ℕ) :
    (∑ y, incoming (step k) m y * g y) = ∑ x, m x * ∑ a, g (step k x a) := by
  refine sum_incoming _ (fun y i => decide (y i ≠ 0)) ?_ _ _
  intro x a
  funext i
  change decide (trailingOnes 0 (x i) (a i) ≠ 0) = a i
  cases a i <;> by_cases hx : x i = 0 <;> simp [trailingOnes, hx]

private theorem conserve (m : X k → ℕ) :
    (∑ y, incoming (step k) m y) = 2 ^ k * ∑ x, m x := by
  simpa [L, Fintype.card_fun, ← sum_mul, mul_comm] using flow k m (fun _ => 1)

private theorem forget (x : X k) (a b : L k) :
    step k (step k x a) b = step k (step k (fun _ => 0) a) b := by
  funext i
  change trailingOnes 0 (trailingOnes 0 (x i) (a i)) (b i) =
    trailingOnes 0 (trailingOnes 0 0 (a i)) (b i)
  cases a i <;> cases b i <;> by_cases hx : x i = 0 <;> simp [trailingOnes, hx]

-- The number of two-letter histories giving the destination, independent of the old state.
private def weight (y : X k) : ℕ :=
  ∑ a : L k, ∑ b : L k, if step k (step k (fun _ => 0) a) b = y then 1 else 0

private theorem weight_pow (y : X k) : weight k y = 2 ^ zeros y := by
  let f := fun (i : Fin k) (ab : Bool × Bool) =>
    if trailingOnes 0 (trailingOnes 0 0 ab.1) ab.2 = y i then 1 else 0
  have count (i : Fin k) : ∑ ab, f i ab = 2 ^ (if y i = 0 then 1 else 0) := by
    have h : y i = 0 ∨ y i = 1 ∨ y i = 2 := by omega
    rw [Fintype.sum_prod_type]
    rcases h with h | h | h <;> simp only [f, h] <;> decide
  unfold zeros
  rw [← prod_pow_eq_pow_sum]
  simp_rw [← count]
  rw [Fintype.prod_sum]
  let e := Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Bool) (fun _ => Bool)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  change (if step k (step k (fun _ => 0) a) b = y then 1 else 0) =
    ∏ i, if step k (step k (fun _ => 0) a) b i = y i then 1 else 0
  split
  · rename_i h
    simp [h]
  · rename_i h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

private theorem incoming_step_eq (m : X k → ℕ) (y : X k) :
    incoming (step k) m y = ∑ x, m x * ∑ a, if step k x a = y then 1 else 0 := by
  simpa only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte] using
    flow k m (fun z => if z = y then 1 else 0)

private theorem mix (m : X k → ℕ) (y : X k) :
    incoming (step k) (incoming (step k) m) y = (∑ x, m x) * weight k y := by
  rw [incoming_step_eq, flow, sum_mul]
  exact sum_congr rfl fun x _ => by simp only [forget k x, weight]

private theorem initial : total k 0 = 1 := by simp [total, mass, copies]

private theorem weight_eq :
    weight k = incoming (step k) (incoming (step k) (mass k 0)) := by
  funext y
  rw [mix, show (∑ x, mass k 0 x) = 1 from initial k, one_mul]

private theorem weight_sum : ∑ y, weight k y = 4 ^ k := by
  rw [weight_eq, conserve, conserve, show (∑ x, mass k 0 x) = 1 from initial k, mul_one, ← mul_pow]
  rfl

private theorem stationary (y : X k) : incoming (step k) (weight k) y = 2 ^ k * weight k y := by
  conv_lhs => rw [weight_eq]
  rw [mix, conserve, show (∑ x, mass k 0 x) = 1 from initial k, mul_one]

private theorem weight_pos (y : X k) : 0 < weight k y := by
  let a : L k := fun i => decide (y i = 2)
  let b : L k := fun i => decide (y i ≠ 0)
  have h : step k (step k (fun _ => 0) a) b = y := by
    funext i
    have h' : y i = 0 ∨ y i = 1 ∨ y i = 2 := by omega
    rcases h' with h' | h' | h' <;> simp [step, batch, trailingOnes, a, b, h']
  unfold weight
  exact Finset.sum_pos_iff.mpr ⟨a, mem_univ _, Finset.sum_pos_iff.mpr ⟨b, mem_univ _, by simp [h]⟩⟩

private theorem unit_weight : weight k (fun _ => 1) = 1 := by
  have h (a b : L k) : step k (step k (fun _ => 0) a) b = (fun _ => 1) ↔
      a = (fun _ => false) ∧ b = (fun _ => true) := by
    constructor
    · intro he
      have hu (i : Fin k) : a i = false ∧ b i = true := by
        have hi := congrFun he i
        simp only [step, batch, trailingOnes] at hi
        cases ha : a i <;> cases hb : b i <;> simp_all
      exact ⟨funext fun i => (hu i).1, funext fun i => (hu i).2⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  simp [weight, h, ite_and]

private theorem scaled (t : ℕ) (y : X k) :
    incoming (step k) (mass k t) y ≤ 2 ^ k * mass k (t + 1) y := by
  rw [next]
  exact (ceilDiv_le_iff_le_mul (Nat.two_pow_pos k)).mp le_rfl

private theorem total_mono : Monotone (total k) := by
  refine monotone_nat_of_le_succ fun t => ?_
  have h := sum_le_sum (s := univ) fun y _ => scaled k t y
  rw [conserve, ← mul_sum] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.two_pow_pos k)

private theorem total_pos (t : ℕ) : 0 < total k t :=
  lt_of_lt_of_le (by rw [initial]; decide) (total_mono k (Nat.zero_le t))

private theorem space_eq (t : ℕ) : space k t = total k t := by
  apply le_antisymm
  · exact Finset.sup_le fun i hi => total_mono k (Nat.le_of_lt_succ (mem_range.mp hi))
  · exact Finset.le_sup_of_le (mem_range.mpr (Nat.lt_succ_self t)) le_rfl

private theorem mass_le (t : ℕ) (y : X k) : mass k t y ≤ weight k y := by
  induction t generalizing y with
  | zero =>
    simp only [mass, copies]
    split
    · exact weight_pos k y
    · exact Nat.zero_le _
  | succ t ih =>
    rw [next, ceilDiv_le_iff_le_mul (Nat.two_pow_pos k), ← stationary,
      incoming_step_eq, incoming_step_eq]
    exact sum_le_sum fun x _ => Nat.mul_le_mul_right _ (ih x)

private theorem total_le (t : ℕ) : total k t ≤ 4 ^ k := by
  exact (sum_le_sum fun y _ => mass_le k t y).trans_eq (weight_sum k)

private theorem gain_le (t : ℕ) : total k (t + 1) ≤ total k t + 3 ^ k := by
  have loss (y : X k) : 2 ^ k * mass k (t + 1) y ≤ incoming (step k) (mass k t) y + 2 ^ k := by
    rw [next, Nat.ceilDiv_eq_add_pred_div, mul_comm]
    exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have h := sum_le_sum (s := univ) fun y _ => loss y
  rw [← mul_sum, sum_add_distrib, conserve, sum_const, card_univ, smul_eq_mul, mul_comm _ (2 ^ k),
    ← mul_add] at h
  simpa only [total, X, Fintype.card_fun, Fintype.card_fin] using Nat.le_of_mul_le_mul_left h
    (Nat.two_pow_pos k)

private theorem mix_le (t : ℕ) (y : X k) :
    total k t * weight k y ≤ 4 ^ k * mass k (t + 2) y := by
  calc
    total k t * weight k y = incoming (step k) (incoming (step k) (mass k t)) y :=
      (mix k _ y).symm
    _ ≤ 2 ^ k * incoming (step k) (mass k (t + 1)) y := by
      rw [incoming_step_eq, incoming_step_eq, mul_sum]
      exact sum_le_sum fun x _ => by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (scaled k t x)
    _ ≤ 2 ^ k * (2 ^ k * mass k (t + 2) y) := Nat.mul_le_mul_left _ (scaled k (t + 1) y)
    _ = 4 ^ k * mass k (t + 2) y := by rw [← mul_assoc, ← mul_pow]; rfl

private theorem strict (t : ℕ) (ht : total k t < 4 ^ k) : total k t < total k (t + 2) := by
  have h : (∑ y, total k t * weight k y) < ∑ y, 4 ^ k * mass k (t + 2) y := by
    refine sum_lt_sum (fun y _ => mix_le k t y) ⟨fun _ => 1, mem_univ _, ?_⟩
    rw [unit_weight, mul_one]
    have hp := mix_le k t (fun _ => 1)
    rw [unit_weight, mul_one] at hp
    have hpos : 0 < mass k (t + 2) (fun _ => 1) := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hp
      exact (total_pos k t).not_ge hp
    exact ht.trans_le (Nat.le_mul_of_pos_right _ hpos)
  rw [← mul_sum, ← mul_sum, weight_sum, mul_comm (total k t)] at h
  exact Nat.lt_of_mul_lt_mul_left h

/-- Lower and upper bounds on the peak width `space k t`: from step two onward it is
at least `3 ^ k` (one physical state per logical tuple), and for all `t` it is bounded
above by `4 ^ k` (the two-letter histories) and `1 + t * 3 ^ k` (accumulated rounding
losses). -/
theorem space_bounds (t : ℕ) :
    (2 ≤ t → 3 ^ k ≤ space k t) ∧ space k t ≤ 4 ^ k ∧ space k t ≤ 1 + t * 3 ^ k := by
  rw [space_eq]
  refine ⟨fun ht => le_trans ?_ (total_mono k ht), total_le k t, ?_⟩
  · have h (y : X k) : 1 ≤ mass k 2 y := by
      have h' := mix_le k 0 y
      rw [initial, one_mul] at h'
      exact Nat.pos_of_mul_pos_left ((weight_pos k y).trans_le h')
    simpa only [sum_const, card_univ, smul_eq_mul, mul_one, total, X,
      Fintype.card_fun, Fintype.card_fin]
      using (sum_le_sum (s := univ) fun y _ => h y)
  · induction t with
    | zero => simp [initial]
    | succ t ih =>
      rw [Nat.succ_mul, ← add_assoc]
      exact (gain_le k t).trans (Nat.add_le_add_right ih _)

/-- Two steps already populate all logical tuples, with one physical state per tuple. -/
theorem space_two : space k 2 = 3 ^ k := by
  refine le_antisymm ?_ ((space_bounds k 2).1 le_rfl)
  have one : total k 1 ≤ 2 ^ k := by
    have h (y : X k) : mass k 1 y ≤ incoming (step k) (mass k 0) y := by
      rw [next, ceilDiv_le_iff_le_mul (Nat.two_pow_pos k)]
      exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)
    have hs := sum_le_sum (s := univ) fun y _ => h y
    rw [conserve, show (∑ x, mass k 0 x) = 1 from initial k, mul_one] at hs
    exact hs
  have two (y : X k) : mass k 2 y ≤ 1 := by
    rw [next, ceilDiv_le_iff_le_mul (Nat.two_pow_pos k), mul_one]
    refine le_trans ?_ one
    exact Finset.sup_le fun a _ => sum_le_sum fun x _ => by split <;> simp
  rw [space_eq]
  simpa only [total, sum_const, card_univ, smul_eq_mul, mul_one, X,
    Fintype.card_fun, Fintype.card_fin]
    using sum_le_sum (s := univ) fun y _ => two y

-- Each jump whose size is in [a,2a) moves the unrounded numerator for a
-- destination of weight m by at least a*m. While the rounded value stays
-- fixed, the quotient of its slack by a*m must strictly decrease.
private theorem count_slots {n d a m : ℕ} (hn : 0 < n) (ha : 0 < a) (hm : 0 < m)
    (s : Finset ℕ) (p r : ℕ → ℕ)
    (hp : ∀ i ∈ s, 0 < p i ∧ p i ≤ m) (hr : ∀ i ∈ s, n * r i ≤ 4 * d * a)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i < j → p i = p j → r j + a * m ≤ r i) :
    n * s.card ≤ n * m + 4 * d := by
  let l := 4 * d * a / (n * (a * m))
  let code := fun i => (p i - 1, r i / (a * m))
  have pos := Nat.mul_pos ha hm
  have lt (i : ℕ) (hi : i ∈ s) : r i / (a * m) ≤ l := by
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos hn pos)).mpr
    rw [Nat.mul_left_comm]
    exact (Nat.mul_le_mul_left n (Nat.div_mul_le_self _ _)).trans (hr i hi)
  have ne (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (h : i < j) : code i ≠ code j := by
    intro eq
    have e := Prod.mk.inj eq
    have pi := hp i hi
    have pj := hp j hj
    have hq := Nat.div_le_div_right (c := a * m) (sep i hi j hj h (by omega))
    rw [Nat.add_div_right _ pos] at hq
    omega
  have hcard : s.card ≤ ((range m) ×ˢ (range (l + 1))).card := by
    refine card_le_card_of_injOn code ?_ ?_
    · intro i hi
      have h := hp i hi
      exact mem_product.mpr ⟨mem_range.mpr (by dsimp [code]; omega),
        mem_range.mpr (Nat.lt_succ_of_le (lt i hi))⟩
    · intro i hi j hj he
      exact le_antisymm (le_of_not_gt fun h => ne j hj i hi h he.symm)
        (le_of_not_gt fun h => ne i hi j hj h he)
  rw [card_product, card_range, card_range] at hcard
  refine (Nat.mul_le_mul_left n hcard).trans ?_
  rw [← mul_assoc, Nat.mul_succ, Nat.add_comm]
  apply Nat.add_le_add_left
  apply Nat.le_of_mul_le_mul_right _ ha
  calc
    _ = n * (a * m) * l := by ac_rfl
    _ ≤ _ := Nat.mul_div_le _ _

-- The slack at a destination measures its contribution to the two-step increase.
private def slack (i : ℕ) (y : X k) : ℕ :=
  4 ^ k * mass k (2 * i + 2) y - total k (2 * i) * weight k y

private def jump (i : ℕ) : ℕ := total k (2 * i + 2) - total k (2 * i)

private theorem slack_sum (i : ℕ) : ∑ y, slack k i y = 4 ^ k * jump k i := by
  unfold slack jump
  rw [sum_tsub_distrib univ (fun y _ => mix_le k (2 * i) y), ← mul_sum, ← mul_sum,
    weight_sum, mul_comm (total k (2 * i)), Nat.mul_sub]
  rfl

private theorem slack_sep (a i j : ℕ) (hi : a ≤ jump k i) (hij : i < j) (y : X k)
    (he : mass k (2 * i + 2) y = mass k (2 * j + 2) y) :
    slack k j y + a * weight k y ≤ slack k i y := by
  have h1 := total_mono k (show 2 * i + 2 ≤ 2 * j by omega)
  have h2 := total_mono k (show 2 * i ≤ 2 * i + 2 by omega)
  unfold jump at hi
  have h := Nat.mul_le_mul_right (weight k y)
    (show total k (2 * i) + a ≤ total k (2 * j) by omega)
  rw [add_mul] at h
  have hj := mix_le k (2 * j) y
  unfold slack
  rw [he]
  omega

-- When the jump is smaller than 2a, at least half the destinations have
-- at most twice the average allowed slack.
private def small (a i : ℕ) (y : X k) : ℕ :=
  if 3 ^ k * slack k i y ≤ 4 * 4 ^ k * a then 1 else 0

private theorem many_small {a i : ℕ} (ha : 0 < a) (hi : jump k i < 2 * a) :
    3 ^ k ≤ 2 * ∑ y, small k a i y := by
  let c := 2 * 4 ^ k * a
  have hc : 0 < c := Nat.mul_pos (Nat.mul_pos Nat.zero_lt_two (Nat.pow_pos (by decide))) ha
  have cap : 4 * 4 ^ k * a = c + c := by
    unfold c
    rw [← add_mul, ← add_mul]
  have h (y : X k) : c + c ≤ (c + c) * small k a i y + 3 ^ k * slack k i y := by
    unfold small
    rw [cap]
    split <;> simp only [mul_one, mul_zero] <;> omega
  have room : (∑ y, slack k i y) ≤ c := by
    rw [slack_sum]
    exact (Nat.mul_le_mul_left _ hi.le).trans_eq (by unfold c; ac_rfl)
  have hs := sum_le_sum (s := univ) fun y _ => h y
  rw [sum_const, card_univ, smul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum] at hs
  simp only [X, Fintype.card_fun, Fintype.card_fin] at hs
  have bound := hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ room) _)
  rw [mul_add, add_mul] at bound
  apply Nat.le_of_mul_le_mul_left _ hc
  rw [mul_comm c (3 ^ k), two_mul, mul_add]
  exact Nat.le_of_add_le_add_right bound

private theorem few_small {a : ℕ} (ha : 0 < a) (s : Finset ℕ)
    (hs : ∀ i ∈ s, a ≤ jump k i) (y : X k) :
    3 ^ k * (∑ i ∈ s, small k a i y) ≤ 3 ^ k * weight k y + 4 * 4 ^ k := by
  unfold small
  rw [← card_filter]
  refine count_slots (Nat.pow_pos (by decide)) ha (weight_pos k y) _
    (fun i => mass k (2 * i + 2) y) (fun i => slack k i y) ?_ ?_ ?_
  · intro i _
    exact ⟨Nat.pos_of_mul_pos_left ((Nat.mul_pos (total_pos k _) (weight_pos k y)).trans_le
      (mix_le k (2 * i) y)), mass_le k _ y⟩
  · exact fun _ hi => (mem_filter.mp hi).2
  · exact fun i hi j _ hij => slack_sep k a i j (hs i (mem_filter.mp hi).1) hij y

private theorem count_scale {a : ℕ} (ha : 0 < a) (s : Finset ℕ)
    (hs : ∀ i ∈ s, a ≤ jump k i ∧ jump k i < 2 * a) :
    s.card * 3 ^ k ≤ 10 * 4 ^ k := by
  have hin := sum_le_sum (s := s) fun i hi => many_small k ha (hs i hi).2
  rw [sum_const, smul_eq_mul, ← mul_sum, sum_comm] at hin
  have hout := sum_le_sum (s := univ) fun y => fun _ =>
    few_small k ha s (fun i hi => (hs i hi).1) y
  rw [← mul_sum, sum_add_distrib, ← mul_sum, weight_sum, sum_const, card_univ,
    smul_eq_mul] at hout
  simp only [X, Fintype.card_fun, Fintype.card_fin] at hout
  rw [← mul_add] at hout
  refine hin.trans ((Nat.mul_le_mul_left 2 (Nat.le_of_mul_le_mul_left hout
    (Nat.pow_pos (by decide)))).trans ?_)
  omega

private theorem count_jumps (b : ℕ) (s : Finset ℕ)
    (hs : ∀ i ∈ s, 0 < jump k i ∧ jump k i < 2 ^ b) :
    s.card * 3 ^ k ≤ b * (10 * 4 ^ k) := by
  induction b generalizing s with
  | zero =>
    have he : s = ∅ := eq_empty_of_forall_notMem fun i hi => by
      have := hs i hi
      rw [pow_zero] at this
      omega
    simp [he]
  | succ b ih =>
    let p := fun i => jump k i < 2 ^ b
    rw [← card_filter_add_card_filter_not (s := s) p, add_mul, Nat.succ_mul]
    apply Nat.add_le_add
    · refine ih _ fun i hi => ?_
      exact ⟨(hs i (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩
    · refine count_scale k (Nat.two_pow_pos b) _ fun i hi => ?_
      obtain ⟨hi, hp⟩ := mem_filter.mp hi
      rw [← pow_succ']
      exact ⟨not_lt.mp hp, (hs i hi).2⟩

/-- For long enough horizons the optimum equals the number of two-letter histories.
This is a cardinality statement. The decoder need only recover the current state.
The onset is exponential in the batch size, within a linear factor of the time
lower bound from `space_bounds`. -/
theorem space_eq_four_pow {t : ℕ} (ht : 40 * k * 4 ^ k ≤ t * 3 ^ k) :
    space k t = 4 ^ k := by
  rw [space_eq]
  refine le_antisymm (total_le k t) (le_of_not_gt fun h => ?_)
  have hcount := count_jumps k (2 * k) (range (t / 2 + 1)) (by
    intro i hi
    have hi' := mem_range.mp hi
    have hi'' := total_mono k (show 2 * i ≤ t by omega)
    have hp := strict k (2 * i) (hi''.trans_lt h)
    have hu := total_le k (2 * i + 2)
    have hl := total_pos k (2 * i)
    unfold jump
    rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by rfl]
    omega)
  rw [card_range] at hcount
  have lt := Nat.mul_lt_mul_of_pos_right (show t < 2 * (t / 2 + 1) by omega)
    (show 0 < 3 ^ k from Nat.pow_pos (by decide))
  rw [mul_assoc] at lt
  have bad := lt.trans_le (Nat.mul_le_mul_left 2 hcount)
  rw [show 2 * (2 * k * (10 * 4 ^ k)) = 40 * k * 4 ^ k by
    rw [show 40 = 2 * 2 * 10 by rfl]
    ac_rfl] at bad
  exact bad.not_ge ht

private theorem pair_counts (i : ℕ) (y : X k) :
    0 < mass k (2 * i + 2) y ∧ mass k (2 * i + 2) y ≤ 2 ^ zeros y := by
  rw [← weight_pow]
  exact ⟨Nat.pos_of_mul_pos_left ((Nat.mul_pos (total_pos k _) (weight_pos k y)).trans_le
    (mix_le k (2 * i) y)), mass_le k _ y⟩

private theorem pair_slack (i : ℕ) (y : X k) :
    4 ^ k * mass k (2 * i + 2) y = total k (2 * i) * 2 ^ zeros y + slack k i y := by
  rw [← weight_pow, slack, Nat.add_sub_of_le (mix_le k (2 * i) y)]

private theorem ordered (i j : ℕ) (hij : i < j) :
    total k (2 * i) + jump k i ≤ total k (2 * j) := by
  rw [jump, Nat.add_sub_of_le (total_mono k (show 2 * i ≤ 2 * i + 2 by omega))]
  exact total_mono k (by omega)

private theorem count_below {m b H : ℕ} (hm : 9 * m ^ 2 ≤ k) (s : Finset ℕ)
    (hs : ∀ i ∈ s, space k (2 * i) < 4 ^ k ∧
      space k (2 * i + 2) - space k (2 * i) < 2 ^ b)
    (hcap : ∀ i ∈ s, ∀ y, 3 ^ k * slack k i y ≤ 128 * 4 ^ k * jump k i →
      4 ^ k * mass k (2 * i + 2) y ≤ H * 2 ^ zeros y) :
    2 ^ m * 3 ^ k * 3 ^ k * s.card ≤
      3096 * (256 * 2 ^ m * 2 ^ b + 3 ^ k * b) * H := by
  by_cases hk : k = 0
  · have he : s = ∅ := eq_empty_of_forall_notMem fun i hi =>
      (hs i hi).1.ne (space_eq_four_pow k (by simp [hk]))
    simp [he]
  have ratio (n : ℕ) (hn : k ≤ 9 * n ^ 2) : 18 * 2 ^ m ≤ 18 * 2 ^ n := by
    have h : m ≤ n := Nat.le_of_not_gt fun bad => by
      have := Nat.pow_lt_pow_left bad (show 2 ≠ 0 by decide)
      omega
    exact Nat.mul_le_mul_left 18 (Nat.pow_le_pow_right (by decide) h)
  have bound := card_le_of_gain_bound (k := k)
    (fun i => total k (2 * i)) (jump k) (fun i => mass k (2 * i + 2)) (slack k)
    (pair_slack k) (slack_sum k) (ordered k) ratio
    (by simp_rw [← weight_pow]; exact weight_sum k)
    (Nat.pos_of_ne_zero hk) b s (by
      intro i hi
      have h := hs i hi
      rw [space_eq, space_eq] at h
      exact ⟨Nat.sub_pos_of_lt (strict k _ h.1), h.2⟩)
    (fun i hi y h => ⟨(pair_counts k i y).1, hcap i hi y h⟩)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 18 by decide)
  rw [show 256 * (18 * 2 ^ m) * 2 ^ b + 18 * 3 ^ k * b =
      18 * (256 * 2 ^ m * 2 ^ b + 3 ^ k * b) by
        rw [mul_add]
        congr 1 <;> ac_rfl] at bound
  convert bound using 1 <;> ac_rfl

/-- Count even layers before saturation with two-step gain below `2^b`.
The bound is uniform in the horizon. Taking `m` of order the square root of
the batch size makes the second term small even across linearly many scales. -/
theorem card_small_gains {m b : ℕ} (hm : 9 * m ^ 2 ≤ k) (s : Finset ℕ)
    (hs : ∀ i ∈ s, space k (2 * i) < 4 ^ k ∧
      space k (2 * i + 2) - space k (2 * i) < 2 ^ b) :
    2 ^ m * 3 ^ k * 3 ^ k * s.card ≤
      3096 * (256 * 2 ^ m * 2 ^ b + 3 ^ k * b) * 4 ^ k := by
  exact count_below k hm s hs fun i _ y _ => Nat.mul_le_mul_left _ (pair_counts k i y).2

/-- Local bound on slow progress. For a sufficiently small gain threshold,
count only the even layers starting at width at most `w`. The estimate scales
with `w`, even when this is a tiny fraction of the final width. -/
theorem card_small_gains_below {m b w : ℕ} (hm : 9 * m ^ 2 ≤ k) (hb : 256 * 2 ^ b ≤ 3 ^ k)
    (s : Finset ℕ) (hs : ∀ i ∈ s, space k (2 * i) ≤ w ∧ space k (2 * i) < 4 ^ k ∧
      space k (2 * i + 2) - space k (2 * i) < 2 ^ b) :
    2 ^ m * 3 ^ k * 3 ^ k * s.card ≤
      3096 * (256 * 2 ^ m * 2 ^ b + 3 ^ k * b) * (2 * w) := by
  refine count_below k hm s (fun i hi => (hs i hi).2) ?_
  intro i hi y hy
  obtain ⟨hw, _, hj⟩ := hs i hi
  rw [space_eq] at hw
  rw [space_eq, space_eq] at hj
  have small : 2 * slack k i y ≤ 4 ^ k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 ^ k from Nat.pow_pos (by decide))
    calc
      _ = 2 * (3 ^ k * slack k i y) := by ac_rfl
      _ ≤ 2 * (128 * 4 ^ k * jump k i) := Nat.mul_le_mul_left _ hy
      _ = 256 * jump k i * 4 ^ k := by rw [show 256 = 2 * 128 by rfl]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 256 hj.le).trans hb)
  have pos := Nat.le_mul_of_pos_right (4 ^ k) (pair_counts k i y).1
  rw [pair_slack] at pos ⊢
  have le := Nat.mul_le_mul_right (2 ^ zeros y) hw
  rw [mul_assoc 2 w]
  omega

/-- The first time at full width is within a constant factor of `(4/3)^k`.
This removes the factor of `k` from `space_eq_four_pow` at the cost of a larger
constant. The lower bound follows from `space_bounds`. -/
theorem space_eq_four_pow_of_long {t : ℕ} (ht : 2 ^ 23 * 4 ^ k ≤ t * 3 ^ k) :
    space k t = 4 ^ k := by
  by_cases hk : k = 0
  · exact space_eq_four_pow k (by simp [hk])
  rw [space_eq]
  refine le_antisymm (total_le k t) (le_of_not_gt fun h => ?_)
  have count := card_le_of_history_bounds (k := k)
    (fun i => total k (2 * i)) (jump k) (fun i => mass k (2 * i + 2)) (slack k)
    (pair_counts k) (pair_slack k) (slack_sum k) (ordered k)
    (by simp_rw [← weight_pow]; exact weight_sum k)
    (Nat.pos_of_ne_zero hk) (range (t / 2 + 1)) (by
      intro i hi
      have hi' := mem_range.mp hi
      have hs := strict k (2 * i) ((total_mono k (show 2 * i ≤ t by omega)).trans_lt h)
      have h1 := gain_le k (2 * i)
      have h2 : total k (2 * i + 2) ≤ total k (2 * i + 1) + 3 ^ k := gain_le k _
      unfold jump
      omega)
  rw [card_range] at count
  have lt := Nat.mul_lt_mul_of_pos_right (show t < 2 * (t / 2 + 1) by omega)
    (show 0 < 3 ^ k from Nat.pow_pos (by decide))
  rw [mul_assoc] at lt
  exact ht.not_gt (lt.trans_le ((Nat.mul_le_mul_left 2 count).trans_eq (mul_assoc 2 (2 ^ 22)
    (4 ^ k)).symm))

private theorem ratio_mono {i j a b : ℕ} (h : i ≤ j) (hj : a * 4 ^ j ≤ b * 3 ^ j) :
    a * 4 ^ i ≤ b * 3 ^ i := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc] at hj
  exact Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) r)).trans hj)
    (Nat.pow_pos (by decide))

private theorem window (K b : ℕ) :
    (2 ^ b * (40 * K + 55)) * 3 ^ (3 * (K.log2 + 7 + b)) <
      4 ^ (3 * (K.log2 + 7 + b)) := by
  have gap : 40 * K + 55 < 2 ^ (K.log2 + 7) := by
    have h := Nat.lt_log2_self (n := K)
    rw [show K.log2 + 7 = K.log2 + 1 + 6 by omega, pow_add _ _ 6]
    omega
  have gap' : 2 ^ b * (40 * K + 55) < 2 ^ (K.log2 + 7 + b) := by
    rw [pow_add, mul_comm _ (2 ^ b)]
    exact Nat.mul_lt_mul_of_pos_left gap (Nat.two_pow_pos _)
  refine (Nat.mul_lt_mul_of_pos_right gap' (Nat.pow_pos (by decide))).trans_le ?_
  rw [pow_mul, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

private theorem delayed_of_bounds (K A : ℕ) (f : ℕ → ℕ)
    (sat : ∀ i ≤ K, ∀ {t}, A * 4 ^ i ≤ t * 3 ^ i → space i t = 4 ^ i)
    (gap : ∀ b, 2 ^ b * (A + 55) * 3 ^ f b < 4 ^ f b) :
    ∃ t, space 1 t = 4 ∧ (∀ k ≤ K, space k t = 4 ^ k) ∧
      ∀ b : ℕ, ∀ k ≥ K + f b, 2 ^ b * space k t < 4 ^ k := by
  let t := A * 4 ^ K / 3 ^ K + 54
  have full (i : ℕ) (hi : i ≤ K) : space i t = 4 ^ i := by
    apply sat i hi
    have h : A * 4 ^ K < t * 3 ^ K :=
      (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (by omega)
    exact ratio_mono hi h.le
  have one : space 1 t = 4 :=
    space_eq_four_pow 1 (Nat.le_trans (by decide) (Nat.mul_le_mul_right 3 (Nat.le_add_left 54 _)))
  refine ⟨t, one, full, ?_⟩
  have upper : (t + 1) * 3 ^ K ≤ (A + 55) * 4 ^ K := by
    dsimp only [t]
    rw [Nat.add_assoc, add_mul, add_mul A]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _)
      (Nat.mul_le_mul_left 55 (Nat.pow_le_pow_left (by decide) K))
  intro b
  let r := f b
  have cross : 2 ^ b * (t + 1) * 3 ^ (K + r) < 4 ^ (K + r) := by
    rw [pow_add, pow_add, ← mul_assoc, mul_assoc (2 ^ b)]
    refine lt_of_le_of_lt (Nat.mul_le_mul_right (3 ^ r) (Nat.mul_le_mul_left _ upper)) ?_
    rw [← mul_assoc, mul_comm _ (4 ^ K), mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (gap b) (Nat.pow_pos (by decide))
  intro i hi
  have h : 2 ^ b * (t + 1) * 3 ^ i < 4 ^ i := by
    apply lt_of_not_ge
    intro he
    have fail := ratio_mono (a := 1) hi (by rw [one_mul]; exact he)
    exact cross.not_ge (by simpa only [one_mul] using fail)
  rw [mul_assoc] at h
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ((space_bounds i t).2.2.trans ?_)) h
  rw [Nat.succ_mul t (3 ^ i), Nat.add_comm 1]
  exact Nat.add_le_add_left (show 1 ≤ 3 ^ i from Nat.pow_pos (by decide)) _

/-- A single time-independent three-state machine defeats every fixed cutoff for
detecting a peak saving. At the same horizon a single stream needs `4` states and
every batch of size at most `K` costs the full product width `4 ^ k`. Beyond a
logarithmic window, every three additional streams increase the guaranteed saving
by one bit. -/
theorem delayed_savings (K : ℕ) :
    ∃ t, space 1 t = 4 ∧ (∀ k ≤ K, space k t = 4 ^ k) ∧
      ∀ b : ℕ, ∀ k ≥ K + 3 * (K.log2 + 7 + b), 2 ^ b * space k t < 4 ^ k :=
  delayed_of_bounds K (40 * K) (fun b => 3 * (K.log2 + 7 + b))
    (fun i hi _ ht => space_eq_four_pow i
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40 hi)).trans ht)) (window K)

/-- A constant batch-size window suffices at every cutoff. Each additional
three streams after that window buy another guaranteed bit of peak savings. -/
theorem constant_window (K : ℕ) :
    ∃ t, space 1 t = 4 ∧ (∀ k ≤ K, space k t = 4 ^ k) ∧
      ∀ b : ℕ, ∀ k ≥ K + (56 + 3 * b), 2 ^ b * space k t < 4 ^ k := by
  refine delayed_of_bounds K (2 ^ 23) (fun b => 56 + 3 * b)
    (fun i _ _ ht => space_eq_four_pow_of_long i ht) ?_
  intro b
  have h : (2 ^ 23 + 55) * 3 ^ 56 < 4 ^ 56 := by decide
  have h' : 2 ^ b * 3 ^ (3 * b) ≤ 4 ^ (3 * b) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  rw [pow_add, pow_add]
  rw [mul_comm (2 ^ b), mul_mul_mul_comm]
  exact (Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos (Nat.two_pow_pos b)
    (show 0 < 3 ^ (3 * b) from Nat.pow_pos (by decide)))).trans_le (Nat.mul_le_mul_left _ h')

end trailingOnes

end Cslib.BranchingPrograms.Erasure
