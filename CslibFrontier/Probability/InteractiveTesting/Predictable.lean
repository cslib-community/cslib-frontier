/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.InteractiveTesting.Score
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From predictable signed controls to absolute scores

A signed control chooses a drift before the next fair sign is known. Flip that
sign whenever the current score is negative. The transformation is a permutation
of the sign vectors. In the resulting coordinates the absolute score evolves by
reflection, and choosing the current direction of the score gives constant
outward control.

## Main results

* `IsPredictableControl.exists_reflected` realizes the signed cost as the cost of
  a bounded control on the reflected path.
* `signedMean_outward` constructs the outward policy and identifies its exact cost.
* `predictable_score_bounds` bounds the infimum of the signed costs by the biased
  excursion formula with a loss of at most one step.
* `binary_window_ratio` also averages over the first window of fair signs.
-/

public section

namespace Cslib.Probability.InteractiveTesting

open scoped BigOperators

noncomputable section

variable {n : ℕ} {p r : ℝ} {u : (Fin n → Bool) → Fin n → ℝ}

/-- At step `i`, the chosen drift multiplier can use exactly the preceding signs. -/
@[expose] def IsPredictableControl (u : (Fin n → Bool) → Fin n → ℝ) : Prop :=
  ∀ (s t : Fin n → Bool) (i : Fin n), (∀ j < i, s j = t j) → u s i = u t i

/-- Signed score after `k` steps, held constant after the end of the path. -/
@[expose] def signedWalk (p r : ℝ) (u : (Fin n → Bool) → Fin n → ℝ)
    (s : Fin n → Bool) : ℕ → ℝ
  | 0 => r
  | k + 1 =>
    let z := signedWalk p r u s k
    if h : k < n then
      z + (centeringDrift p * u s ⟨k, h⟩ + if s ⟨k, h⟩ then halfLogOdds p else -halfLogOdds p)
    else z

/-- The final signed score is the initial score plus the signed noise and
the total controlled drift. -/
theorem signedWalk_eq_sum (p r : ℝ) (u : (Fin n → Bool) → Fin n → ℝ) (s : Fin n → Bool) :
    signedWalk p r u s n =
      r + (∑ i, if s i then halfLogOdds p else -halfLogOdds p) +
        centeringDrift p * ∑ i, u s i := by
  let xs := controlledSteps p s (u s)
  have hlen : xs.length = n := List.length_ofFn
  have h (k : ℕ) (hk : k ≤ n) : signedWalk p r u s k = r + (xs.take k).sum := by
    induction k with
    | zero => simp [signedWalk]
    | succ k ih =>
      have hlt : k < xs.length := hlen.symm ▸ (show k < n from hk)
      rw [signedWalk, dite_eq_left (show k < n from hk), ih (Nat.le_of_succ_le hk),
        List.take_succ_eq_append_getElem hlt, List.sum_append, List.sum_singleton, add_assoc]
      simp only [xs, controlledSteps, List.getElem_ofFn]
  rw [h n le_rfl, List.take_of_length_le hlen.le]
  unfold xs controlledSteps
  rw [List.sum_ofFn, Finset.sum_add_distrib, ← Finset.mul_sum, add_comm (_ * _), add_assoc]

/-- Exponential cost of the terminal absolute value, under fair signs. -/
@[expose] def signedMean (p r : ℝ) (u : (Fin n → Bool) → Fin n → ℝ) : ℝ :=
  𝔼 s, Real.exp (-|signedWalk p r u s n|)

private theorem walk_congr (hu : IsPredictableControl u) (p r : ℝ) (s t : Fin n → Bool)
    (k : ℕ) (hst : ∀ j : Fin n, j.val < k → s j = t j) :
    signedWalk p r u s k = signedWalk p r u t k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h (j : Fin n) (hj : j.val < k) := hst j (Nat.lt_succ_of_lt hj)
    rw [signedWalk, signedWalk, ih h]
    by_cases hk : k < n
    · simp only [dite_eq_left hk, hu s t ⟨k, hk⟩ h, hst ⟨k, hk⟩ (Nat.lt_succ_self k)]
    · simp only [dite_eq_right hk]

private def flipMask (p r : ℝ) (u : (Fin n → Bool) → Fin n → ℝ)
    (s : Fin n → Bool) (i : Fin n) : Bool :=
  decide (signedWalk p r u s i < 0)

private theorem predictable_mask (hu : IsPredictableControl u) (p r : ℝ) :
    IsPredictableFlip (flipMask p r u) := by
  intro s t i h
  simp only [flipMask, walk_congr hu p r s t i h]

/-- Reverse the action when the current score is negative. -/
@[expose] def orient (z a : ℝ) : ℝ := if z < 0 then -a else a

private def reflectedControl (p r : ℝ) (u : (Fin n → Bool) → Fin n → ℝ)
    (s : Fin n → Bool) (i : Fin n) : ℝ :=
  orient (signedWalk p r u s i) (u s i)

private theorem step_abs (z a g d : ℝ) (e : Bool) :
    |z + (g * a + if e then d else -d)| =
      |(|z| + (g * orient z a + if decide (z < 0) ^^ e then d else -d))| := by
  by_cases hz : z < 0
  · rw [abs_of_neg hz]
    cases e <;> simp only [orient, hz, ite_true, decide_true, Bool.true_xor, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ite_false]
    all_goals
      rw [← abs_neg (z + _)]
      congr 1
      ring
  · simp [orient, hz, abs_of_nonneg (le_of_not_gt hz)]

private theorem abs_eq_reflected (p r : ℝ) (u : (Fin n → Bool) → Fin n → ℝ)
    (s : Fin n → Bool) :
    |signedWalk p r u s n| = absoluteScore |r|
      (controlledSteps p (fun i => flipMask p r u s i ^^ s i) (reflectedControl p r u s)) := by
  let xs := controlledSteps p (fun i => flipMask p r u s i ^^ s i) (reflectedControl p r u s)
  have hlen : xs.length = n := List.length_ofFn
  have h (k : ℕ) (hk : k ≤ n) :
      |signedWalk p r u s k| = absoluteScore |r| (xs.take k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hlt : k < xs.length := hlen.symm ▸ (show k < n from hk)
      rw [signedWalk, dite_eq_left (show k < n from hk), step_abs,
        List.take_succ_eq_append_getElem hlt]
      unfold absoluteScore at ih ⊢
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih (Nat.le_of_succ_le hk)]
      simp only [xs, controlledSteps, List.getElem_ofFn, reflectedControl, flipMask]
      rfl
  simpa only [List.take_of_length_le hlen.le] using h n le_rfl

/-- A predictable signed control has the same fair expected cost as a bounded
control on the reflected path. No predictability of the new control is needed. -/
theorem IsPredictableControl.exists_reflected (hu : IsPredictableControl u)
    (hv : ∀ s i, |u s i| ≤ 1) (p r : ℝ) :
    ∃ v : (Fin n → Bool) → Fin n → ℝ, (∀ s i, |v s i| ≤ 1) ∧
      signedMean p r u = scoreMean p |r| v := by
  let e := Equiv.ofBijective _ (predictable_mask hu p r).bijective
  refine ⟨fun t => reflectedControl p r u (e.symm t), ?_, ?_⟩
  · intro t i
    dsimp only [reflectedControl, orient]
    split <;> simpa only [abs_neg] using hv (e.symm t) i
  · apply Fintype.expect_equiv e
    intro s
    simp only [e.symm_apply_apply, abs_eq_reflected]
    rfl

/-- Signed path under the feedback that moves outward at every step. -/
@[expose] def outwardWalk (p r : ℝ) (s : Fin n → Bool) : ℕ → ℝ
  | 0 => r
  | k + 1 =>
    let z := outwardWalk p r s k
    if h : k < n then
      z + (centeringDrift p * orient z 1 + if s ⟨k, h⟩ then halfLogOdds p else -halfLogOdds p)
    else z

/-- Move in the direction of the current signed score, taking the positive
direction on a tie. This policy uses only the signs already seen. -/
@[expose] def outwardControl (p r : ℝ) (s : Fin n → Bool) (i : Fin n) : ℝ :=
  orient (outwardWalk p r s i) 1

/-- The outward control is predictable. -/
theorem outwardControl_predictable (p r : ℝ) :
    IsPredictableControl (outwardControl (n := n) p r) := by
  intro s t i h
  have he (k : ℕ) (hk : k ≤ i) : outwardWalk p r s k = outwardWalk p r t k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hkn : k < n := lt_trans (show k < i.val from hk) i.isLt
      rw [outwardWalk, outwardWalk, ih (Nat.le_of_succ_le hk)]
      simp only [dite_eq_left hkn, h ⟨k, hkn⟩ hk]
  rw [outwardControl, outwardControl, he i le_rfl]

/-- Every outward action is one of the two unit signs. -/
theorem abs_outwardControl (p r : ℝ) (s : Fin n → Bool) (i : Fin n) :
    |outwardControl p r s i| = 1 := by
  unfold outwardControl orient
  split <;> simp

private theorem walk_outward (p r : ℝ) (s : Fin n → Bool) (k : ℕ) :
    signedWalk p r (outwardControl p r) s k = outwardWalk p r s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [signedWalk, outwardWalk, ih]
    rfl

/-- The explicit outward policy for the signed walk has exactly the cost of
the constant outward control for the reflected walk. -/
theorem signedMean_outward (p r : ℝ) :
    signedMean p r (outwardControl (n := n) p r) = scoreMean (n := n) p |r| 1 := by
  have hπ := predictable_mask (outwardControl_predictable (n := n) p r) p r
  have he (s : Fin n → Bool) : reflectedControl p r (outwardControl p r) s = 1 := by
    funext i
    rw [reflectedControl, walk_outward, outwardControl]
    unfold orient
    split <;> simp
  apply Fintype.expect_bijective _ hπ.bijective
  intro s
  rw [abs_eq_reflected, he]
  rfl

/-- Bound the infimum for any class of predictable controls with magnitude at
most one containing the explicit outward control. This includes both binary
actions and arbitrary actions in the closed unit interval. -/
theorem predictable_score_bounds (hp : 1 / 2 ≤ p) (hp' : p < 1) (r : ℝ)
    (A : Set ((Fin n → Bool) → Fin n → ℝ)) (ho : outwardControl p r ∈ A)
    (hA : ∀ u ∈ A, IsPredictableControl u ∧ ∀ s i, |u s i| ≤ 1) :
    let base := Real.exp ((coinCost p - centeringDrift p) * n) * excursionMean p |r| n
    sInf (signedMean p r '' A) ∈
      Set.Icc (Real.exp (-(halfLogOdds p + centeringDrift p)) * base) base := by
  intro base
  have hb : Real.exp (-(halfLogOdds p + centeringDrift p)) * base ∈
      lowerBounds (signedMean p r '' A) := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, hv, h⟩ := (hA u hu).1.exists_reflected (hA u hu).2 p r
    rw [h]
    exact (scoreMean_bounds hp hp' (abs_nonneg r) v hv).1
  refine ⟨le_csInf (Set.image_nonempty.mpr ⟨_, ho⟩) hb,
    (csInf_le ⟨_, hb⟩ (Set.mem_image_of_mem _ ho)).trans ?_⟩
  rw [signedMean_outward]
  exact (scoreMean_bounds hp hp' (abs_nonneg r) (n := n) 1 (by simp)).2

/-- Binary predictable actions meet both bounds with no additional hypotheses
on the policy class. -/
theorem binary_score_bounds (hp : 1 / 2 ≤ p) (hp' : p < 1) (r : ℝ) (n : ℕ) :
    let base := Real.exp ((coinCost p - centeringDrift p) * n) * excursionMean p |r| n
    let A := {u : (Fin n → Bool) → Fin n → ℝ | IsPredictableControl u ∧ ∀ s i, |u s i| = 1}
    sInf (signedMean p r '' A) ∈
      Set.Icc (Real.exp (-(halfLogOdds p + centeringDrift p)) * base) base :=
  predictable_score_bounds hp hp' r _
    ⟨outwardControl_predictable p r, abs_outwardControl p r⟩
    (fun _ hu => ⟨hu.1, fun s i => (hu.2 s i).le⟩)

/-- Allowing every predictable control of magnitude at most one obeys the same bounds. -/
theorem bounded_score_bounds (hp : 1 / 2 ≤ p) (hp' : p < 1) (r : ℝ) (n : ℕ) :
    let base := Real.exp ((coinCost p - centeringDrift p) * n) * excursionMean p |r| n
    let A := {u : (Fin n → Bool) → Fin n → ℝ | IsPredictableControl u ∧ ∀ s i, |u s i| ≤ 1}
    sInf (signedMean p r '' A) ∈
      Set.Icc (Real.exp (-(halfLogOdds p + centeringDrift p)) * base) base :=
  predictable_score_bounds hp hp' r _
    ⟨outwardControl_predictable p r, fun s i => (abs_outwardControl p r s i).le⟩
    (fun _ hu => hu)

/-- After `w` fair signs, the controller chooses a predictable binary rule for
the remaining `n` signs. The ratio includes the deterministic exponential factor
from the final `w` outward choices. -/
theorem binary_window_ratio (hp : 1 / 2 ≤ p) (hp' : p < 1) (w n : ℕ) :
    let initial := fun x : Fin w → Bool => ∑ i, if x i then halfLogOdds p else -halfLogOdds p
    let A := {u : (Fin n → Bool) → Fin n → ℝ | IsPredictableControl u ∧ ∀ s i, |u s i| = 1}
    let cost := Real.exp (-((n : ℝ) + w) * (coinCost p + centeringDrift p) -
      w * centeringDrift p) * 𝔼 x, sInf (signedMean p (initial x) '' A)
    let base := Real.exp (-2 * ((n : ℝ) + w) * centeringDrift p - w * coinCost p) *
      𝔼 x, excursionMean p |initial x| n
    cost / base ∈ Set.Icc (Real.exp (-(halfLogOdds p + centeringDrift p))) 1 := by
  intro initial A cost base
  have hp₀ : 0 < p := by linarith
  have hbase : 0 < base := by
    apply mul_pos (Real.exp_pos _)
    apply Finset.expect_pos _ Finset.univ_nonempty
    intro x _
    exact Finset.sum_pos (fun s _ => mul_pos (signMass_pos hp₀ hp' s)
      (Real.exp_pos _)) Finset.univ_nonempty
  let f := Real.exp (-((n : ℝ) + w) * (coinCost p + centeringDrift p) -
      w * centeringDrift p)
  have hf : 0 ≤ f := (Real.exp_pos _).le
  have he : base = f * (Real.exp ((coinCost p - centeringDrift p) * n) *
      𝔼 x, excursionMean p |initial x| n) := by
    dsimp only [base, f]
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  have hb (x : Fin w → Bool) := binary_score_bounds hp hp' (initial x) n
  rw [Set.mem_Icc, le_div_iff₀ hbase, div_le_iff₀ hbase, one_mul, he, mul_left_comm]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hf
    simp only [Finset.mul_expect]
    exact Finset.expect_le_expect fun x _ => (hb x).1
  · apply mul_le_mul_of_nonneg_left _ hf
    rw [Finset.mul_expect]
    exact Finset.expect_le_expect fun x _ => (hb x).2

end

end Cslib.Probability.InteractiveTesting
