/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Entropy.Pi
public import CslibFrontier.Probability.PMF.Coin
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.Product.Estimator
import CslibFrontier.Probability.PMF.Simplex

/-!
# Finite log partition functions and mean-field bounds

The entropy API uses bits, so multiplying by the natural logarithm of two
converts the entropy bonus to nats.
-/

public section

namespace Cslib.Probability.PMF

open Real Finset
open scoped unitInterval

/-- The unrestricted finite variational formula in [PolyanskiyWu2025],
CUP prepublication 2024-08-16, Example 4.1, p. 75. The maximum is attained
for any finite nonempty state space and any real potential. -/
theorem isGreatest_log_partition {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) :
    IsGreatest (Set.range fun p : PMF X =>
      (∑ x, (p x).toReal * f x) + entropy p * log 2) (log (∑ x, exp (f x))) := by
  let Z := ∑ x, exp (f x)
  have hz : 0 < Z := sum_pos (fun x _ => exp_pos _) univ_nonempty
  have hw : (∀ x, 0 ≤ exp (f x) / Z) ∧ ∑ x, exp (f x) / Z = 1 :=
    ⟨fun x => (div_pos (exp_pos _) hz).le, by rw [← sum_div]; exact div_self hz.ne'⟩
  let q := ofRealWeights hw
  have hq (x : X) : (q x).toReal = exp (f x) / Z := ofRealWeights_toReal hw x
  have hs (p : PMF X) : (∑ x, (p x).toReal * surprisal q x) * log 2 =
      log Z - ∑ x, (p x).toReal * f x := by
    have hx (x : X) : surprisal q x * log 2 = log Z - f x := by
      rw [surprisal, logb, hq, log_div (exp_pos _).ne' hz.ne', log_exp,
        neg_mul, div_mul_cancel₀ _ (log_pos one_lt_two).ne', neg_sub]
    simp only [sum_mul, mul_assoc, hx, mul_sub, sum_sub_distrib]
    rw [← sum_mul, sum_toReal, one_mul]
  constructor
  · refine ⟨q, ?_⟩
    dsimp only
    rw [entropy_eq_sum_surprisal, hs, add_sub_cancel]
  rintro _ ⟨p, rfl⟩
  have hp : p.support ⊆ q.support := by
    intro x _
    change q x ≠ 0
    intro h
    have hx := hq x
    rw [h, ENNReal.toReal_zero] at hx
    exact (div_pos (exp_pos _) hz).ne hx
  have h := mul_le_mul_of_nonneg_right (entropy_le_sum_mul_surprisal hp) (log_pos one_lt_two).le
  rw [hs] at h
  exact le_sub_iff_add_le'.mp h

variable {ι : Type*} [Fintype ι]

/-- Binary Ising energy in the zero-one convention, extended to real
coordinates for evaluating the mean-field objective. Both orientations
of each interaction are included. -/
@[expose] noncomputable def binaryEnergy (A : ι → ι → ℝ) (b x : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, A i j * (x i * x j)) + ∑ i, b i * x i

variable [DecidableEq ι]

/-- Product restriction in [PolyanskiyWu2025], CUP prepublication
2024-08-16, Example 4.1, p. 75. The energy of the means equals the mean
energy when the diagonal vanishes. Symmetry is unnecessary here. -/
theorem meanField_eq (A : ι → ι → ℝ) (hA : ∀ i, A i i = 0) (b : ι → ℝ) (p : ι → I) :
    (∑ x : ι → Bool, (pi (fun i => coin (p i)) x).toReal *
      binaryEnergy A b (fun i => if x i then 1 else 0)) +
      entropy (pi fun i => coin (p i)) * log 2 =
    binaryEnergy A b (fun i => p i) + ∑ i, binEntropy (p i) := by
  let q := fun i => coin (p i)
  let v := fun a : Bool => if a then (1 : ℝ) else 0
  have hv (i : ι) : ∑ a, (q i a).toReal * v a = p i := by
    simp [q, v, coin_apply_toReal]
  congr 1
  · unfold binaryEnergy
    simp only [mul_add, Finset.mul_sum, sum_add_distrib]
    congr 1
    · rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · simp [hij, hA]
      simp_rw [mul_left_comm _ (A i j), ← Finset.mul_sum]
      rw [sum_pi_mul_pair q (fun _ => v) hij, hv, hv]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [mul_left_comm _ (b i), ← Finset.mul_sum]
    rw [sum_pi_mul_eval q i v, hv]
  simp only [entropy_pi, entropy_coin, sum_mul, div_mul_cancel₀ _ (log_pos one_lt_two).ne']

/-- Each product law supplies a lower bound on the log partition function. -/
theorem meanField_le_log_partition (A : ι → ι → ℝ) (hA : ∀ i, A i i = 0) (b : ι → ℝ)
    (p : ι → I) :
    binaryEnergy A b (fun i => p i) + ∑ i, binEntropy (p i) ≤
      log (∑ x : ι → Bool, exp (binaryEnergy A b fun i => if x i then 1 else 0)) := by
  rw [← meanField_eq A hA b p]
  exact (isGreatest_log_partition (fun x : ι → Bool =>
    binaryEnergy A b fun i => if x i then 1 else 0)).2 ⟨pi fun i => coin (p i), rfl⟩

private lemma sigmoid_optimal (p : I) (t : ℝ)
    (h : sigmoid t * t + binEntropy (sigmoid t) ≤ (p : ℝ) * t + binEntropy p) :
    (p : ℝ) = sigmoid t := by
  let q := unitInterval.sigmoid t
  have hp : (coin p).support ⊆ (coin q).support := by
    intro a _
    change coin q a ≠ 0
    have ha : 0 < (coin q a).toReal := by
      rw [coin_apply_toReal]
      split
      · exact sigmoid_pos _
      exact sub_pos.mpr (sigmoid_lt_one _)
    exact fun hx => by simp [hx] at ha
  suffices coin p = coin q by
    have he := congrArg (fun r : PMF Bool => (r true).toReal) this
    change (p : ℝ) = (q : ℝ)
    simpa [coin_apply_toReal] using he
  apply (sum_mul_log_div_eq_zero_iff hp).mp
  refine le_antisymm ?_ (sum_mul_log_div_nonneg hp)
  have he (x y : ℝ) (hy : y ≠ 0) : x * log (x / y) = x * (log x - log y) := by
    by_cases hx : x = 0
    · simp [hx]
    rw [log_div hx hy]
  have hq : (q : ℝ) = sigmoid t := rfl
  simp only [Fintype.sum_bool, coin_apply_toReal, hq, Bool.false_eq_true, ↓reduceIte,
    he _ _ (sigmoid_pos t).ne', he _ _ (sub_pos.mpr (sigmoid_lt_one t)).ne']
  have hl : log (1 - sigmoid t) = log (sigmoid t) - t := by
    rw [← sigmoid_neg, ← sigmoid_mul_rexp_neg, log_mul (sigmoid_pos _).ne' (exp_pos _).ne',
      log_exp, sub_eq_add_neg]
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, hl] at h ⊢
  linarith

private lemma sum_update_diff (p : ι → I) (i : ι) (r : I) (g : ι → I → ℝ) :
    (∑ j, g j (Function.update p i r j)) =
      (∑ j, g j (p j)) + (g i r - g i (p i)) := by
  rw [← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ (fun j => g j (p j)) (mem_univ i), Function.update_self]
  have he : ∑ j ∈ univ.erase i, g j (Function.update p i r j) =
      ∑ j ∈ univ.erase i, g j (p j) := by
    refine sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he]
  ring

private lemma energy_update (A : ι → ι → ℝ) (hA : ∀ i, A i i = 0)
    (hs : ∀ i j, A i j = A j i) (b : ι → ℝ) (p : ι → I) (i : ι) (r : I) :
    binaryEnergy A b (fun j => Function.update p i r j) =
      binaryEnergy A b (fun j => p j) +
        ((r : ℝ) - p i) * (b i + 2 * ∑ j, A i j * (p j : ℝ)) := by
  let q := Function.update p i r
  have hrow (j : ι) : (∑ k, A j k * ((q j : ℝ) * q k)) =
      (∑ k, A j k * ((q j : ℝ) * p k)) + ((r : ℝ) - p i) * (A i j * (q j : ℝ)) := by
    rw [sum_update_diff p i r (fun k t => A j k * ((q j : ℝ) * t)), hs j i]
    ring
  have hsame : (∑ j, A i j * (q j : ℝ)) = ∑ j, A i j * (p j : ℝ) := by
    rw [sum_update_diff p i r (fun j t => A i j * (t : ℝ)), hA]
    ring
  unfold binaryEnergy
  change (∑ j, ∑ k, A j k * ((q j : ℝ) * q k)) + _ = _
  simp_rw [hrow]
  rw [sum_add_distrib, ← Finset.mul_sum, hsame,
    sum_update_diff p i r (fun j t => ∑ k, A j k * ((t : ℝ) * p k)),
    sum_update_diff p i r (fun j t => b j * (t : ℝ))]
  simp_rw [mul_left_comm (A i _) (r : ℝ), mul_left_comm (A i _) (p i : ℝ), ← Finset.mul_sum]
  ring

omit [DecidableEq ι] in
/-- Mean-field equations of [PolyanskiyWu2025], CUP prepublication
2024-08-16, Example 4.1, p. 75. Each coordinate maximization is a binary
Gibbs problem. No global concavity assumption is needed for necessity. -/
theorem meanField_eq_sigmoid (A : ι → ι → ℝ) (hA : ∀ i, A i i = 0)
    (hs : ∀ i j, A i j = A j i) (b : ι → ℝ) (p : ι → I)
    (h : ∀ q : ι → I, binaryEnergy A b (fun j => q j) + ∑ j, binEntropy (q j) ≤
      binaryEnergy A b (fun j => p j) + ∑ j, binEntropy (p j)) (i : ι) :
    (p i : ℝ) = sigmoid (b i + 2 * ∑ j, A i j * (p j : ℝ)) := by
  classical
  apply sigmoid_optimal
  let t := b i + 2 * ∑ j, A i j * (p j : ℝ)
  specialize h (Function.update p i (unitInterval.sigmoid t))
  rw [energy_update A hA hs, sum_update_diff p i _ (fun _ x => binEntropy x)] at h
  rw [show (unitInterval.sigmoid t : ℝ) = sigmoid t from rfl] at h
  unfold t at h
  linarith

omit [DecidableEq ι] in
/-- A maximizing product distribution exists, so the mean-field equations
always have a solution, including at large interaction strengths. -/
theorem exists_meanField_maximizer (A : ι → ι → ℝ) (hA : ∀ i, A i i = 0)
    (hs : ∀ i j, A i j = A j i) (b : ι → ℝ) :
    ∃ p : ι → I, (∀ q : ι → I, binaryEnergy A b (fun j => q j) + ∑ j, binEntropy (q j) ≤
      binaryEnergy A b (fun j => p j) + ∑ j, binEntropy (p j)) ∧
      ∀ i, (p i : ℝ) = sigmoid (b i + 2 * ∑ j, A i j * (p j : ℝ)) := by
  let F := fun p : ι → I => binaryEnergy A b (fun j => p j) + ∑ j, binEntropy (p j)
  have hc : Continuous F := by unfold F binaryEnergy; fun_prop
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have hm : ∀ q, F q ≤ F p := fun q => hp (Set.mem_univ q)
  exact ⟨p, hm, meanField_eq_sigmoid A hA hs b p hm⟩

/-- Counterexample to the strong concavity assertion in [PolyanskiyWu2025],
CUP prepublication 2024-08-16, Example 4.1, p. 75. For two sites with
interaction four, the midpoint solves both mean-field equations but scores
strictly below the average of the two constant endpoint vectors. -/
theorem exists_meanField_midpoint_lt :
    ∃ (A : Bool → Bool → ℝ) (b : Bool → ℝ), (∀ i, A i i = 0) ∧
      (∀ i j, A i j = A j i) ∧
      (∀ i, (2 : ℝ)⁻¹ = sigmoid (b i + 2 * ∑ j, A i j * 2⁻¹)) ∧
      let F := fun t : ℝ => binaryEnergy A b (fun _ => t) + ∑ _ : Bool, binEntropy t
      F 2⁻¹ < (F 0 + F 1) / 2 := by
  refine ⟨fun i j => if i = j then 0 else 4, fun _ => -4, by simp, ?_, ?_, ?_⟩
  · intro i j
    simp [eq_comm]
  · intro i
    cases i <;> norm_num [Fintype.sum_bool, sigmoid_def]
  have h := log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)
  simp only [binaryEnergy, Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false,
    ↓reduceIte, binEntropy_two_inv, binEntropy_zero, binEntropy_one]
  linarith

variable {κ : Type*} [Fintype κ]

omit [DecidableEq ι] in
private lemma binaryEnergy_sum (A : ι ⊕ κ → ι ⊕ κ → ℝ) (hs : ∀ i j, A i j = A j i)
    (b : ι ⊕ κ → ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    binaryEnergy A b (Sum.elim x y) =
      binaryEnergy (fun i j => A (.inl i) (.inl j))
        (fun i => b (.inl i) + 2 * ∑ j, A (.inl i) (.inr j) * y j) x +
      binaryEnergy (fun i j => A (.inr i) (.inr j)) (fun i => b (.inr i)) y := by
  have he (j : κ) (i : ι) : A (.inr j) (.inl i) * (y j * x i) =
      A (.inl i) (.inr j) * (x i * y j) := by rw [hs, mul_comm (y j)]
  have hc (i : ι) : (b (.inl i) + 2 * ∑ j, A (.inl i) (.inr j) * y j) * x i =
      b (.inl i) * x i + 2 * ∑ j, A (.inl i) (.inr j) * (x i * y j) := by
    rw [add_mul, mul_assoc, sum_mul]
    simp only [mul_assoc, mul_comm (x i)]
  simp only [binaryEnergy, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, he, hc,
    sum_add_distrib, ← Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset κ)) (t := (univ : Finset ι))]
  ring

/-- Conditioning on the observed block in [PolyanskiyWu2025], CUP prepublication
2024-08-16, Example 4.1, p. 75. The joint law lists observations first to
use `conditionalSnd`. In the interaction matrix the hidden block comes
first. The field shift counts both directions of the cross interaction. -/
theorem conditionalSnd_binaryEnergy (A : ι ⊕ κ → ι ⊕ κ → ℝ) (hs : ∀ i j, A i j = A j i)
    (b : ι ⊕ κ → ℝ) (P : PMF ((κ → Bool) × (ι → Bool))) {Z : ℝ} (hz : 0 < Z)
    (hp : ∀ y x, (P (y, x)).toReal = exp (binaryEnergy A b
      (Sum.elim (fun i => if x i then 1 else 0) (fun j => if y j then 1 else 0))) / Z)
    (y : κ → Bool) (x : ι → Bool) :
    let f := fun u : ι → Bool => binaryEnergy (fun i j => A (.inl i) (.inl j))
      (fun i => b (.inl i) + 2 * ∑ j, A (.inl i) (.inr j) * (if y j then 1 else 0))
      (fun i => if u i then 1 else 0)
    (conditionalSnd P y x).toReal = exp (f x) / ∑ u, exp (f u) := by
  intro f
  have hy : y ∈ (P.map Prod.fst).support := by
    refine (PMF.mem_support_map_iff _ _ _).mpr ⟨(y, x), ?_, rfl⟩
    change P (y, x) ≠ 0
    have h : 0 < (P (y, x)).toReal := by rw [hp]; exact div_pos (exp_pos _) hz
    exact fun he => by simp [he] at h
  let c := exp (binaryEnergy (fun i j => A (.inr i) (.inr j)) (fun i => b (.inr i))
    (fun j => if y j then 1 else 0)) / Z / (P.map Prod.fst y).toReal
  have he (u : ι → Bool) : (conditionalSnd P y u).toReal = exp (f u) * c := by
    rw [conditionalSnd_apply P y hy, ENNReal.toReal_div, hp, binaryEnergy_sum A hs, exp_add]
    unfold c f
    ring
  have hn := sum_toReal (conditionalSnd P y)
  simp_rw [he, ← sum_mul] at hn
  rw [he, eq_div_iff (sum_pos (fun _ _ => exp_pos _) univ_nonempty).ne',
    mul_assoc, mul_comm c, hn, mul_one]

end Cslib.Probability.PMF
