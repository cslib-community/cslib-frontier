/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.SDPI.BinaryChannel
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error-Entropy Bounds and Heterogeneous Vector Channel SDPI

Proves Fano and Hellman–Raviv MAP prediction-error bounds for joint distributions on `α × Bool`,
together with the heterogeneous vector binary symmetric vs. erasure channel strong data processing
inequalities `I(U; N_ρ(X)) ≤ I(U; E_{ρ²}(X))` and `H(g(X) | E_{ρ²}(X)) ≤ H(g(X) | N_ρ(X))`
for arbitrary per-coordinate biases `ρ : Fin k → [0, 1]`.
-/

public section

namespace Cslib.Probability

open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

variable {α : Type*}

section ErrorEntropyLemma

private lemma two_mul_le_binEntropy_div_log_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    2 * x ≤ Real.binEntropy x / Real.log 2 := by
  have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) Real.binEntropy :=
    Real.strictConcave_binEntropy.concaveOn
  have h1 := hconc.2 ⟨(le_rfl : (0 : ℝ) ≤ 0), zero_le_one⟩
    ⟨(by norm_num : (0 : ℝ) ≤ 2⁻¹), (by norm_num : (2⁻¹ : ℝ) ≤ 1)⟩
    (by linarith : 0 ≤ 1 - 2 * x) (by linarith : 0 ≤ 2 * x) (by ring : (1 - 2 * x) + 2 * x = 1)
  have harg : (1 - 2 * x) • (0 : ℝ) + (2 * x) • (2⁻¹ : ℝ) = x := by
    simp only [smul_eq_mul]; ring
  rw [harg, Real.binEntropy_zero, Real.binEntropy_two_inv, smul_zero, zero_add,
    smul_eq_mul] at h1
  rw [le_div_iff₀ (Real.log_pos one_lt_two)]
  exact h1

/-- MAP predictor given observation `a` under joint distribution `ν : PMF (α × Bool)`. -/
noncomputable def mapPredictor (ν : PMF (α × Bool)) (a : α) : Bool :=
  decide ((1 / 2 : ℝ) ≤ (conditionalSnd ν a true).toReal)

/-- Boolean Fano upper bound on conditional entropy from error probability: if a predictor
`h : α → Bool` on `(A, B) ~ ν` has error probability `p_err ≤ 1/2`, then
`H(B | A) ≤ h_2(p_err) / log 2`. -/
theorem conditionalEntropy_le_binEntropy_error [Fintype α] (ν : PMF (α × Bool)) (h : α → Bool)
    (_herr_le : (∑ p : α × Bool, (ν p).toReal * if h p.1 = p.2 then 0 else 1) ≤ 1 / 2) :
    let p_err := ∑ p : α × Bool, (ν p).toReal * if h p.1 = p.2 then 0 else 1
    conditionalEntropy ν ≤ Real.binEntropy p_err / Real.log 2 := by
  intro p_err
  let w : α → ℝ := fun a => ((ν.map Prod.fst) a).toReal
  let e : α → ℝ := fun a => (conditionalSnd ν a !(h a)).toReal
  have he_mem : ∀ a ∈ Finset.univ, e a ∈ Set.Icc (0 : ℝ) 1 := fun a _ =>
    ⟨ENNReal.toReal_nonneg, toReal_apply_le_one _ _⟩
  have hw_nn : ∀ a ∈ Finset.univ, 0 ≤ w a := fun _ _ => ENNReal.toReal_nonneg
  have hw_sum : ∑ a : α, w a = 1 := sum_toReal (ν.map Prod.fst)
  have hp_eq : ∑ a : α, w a * e a = p_err := by
    dsimp [p_err, w, e]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← ENNReal.toReal_mul, marginal_mul_conditionalSnd, Fintype.sum_bool]
    cases ha : h a <;> simp
  have hent_eq : ∀ a : α, Real.binEntropy ((conditionalSnd ν a true).toReal) =
      Real.binEntropy (e a) := fun a => by
    dsimp [e]
    cases ha : h a
    · simp
    · have h1 := toReal_false_eq_one_sub (conditionalSnd ν a)
      simp only [Bool.not_true]
      rw [h1, Real.binEntropy_one_sub]
  have hjensen := Real.strictConcave_binEntropy.concaveOn.le_map_sum
    hw_nn hw_sum he_mem
  simp only [smul_eq_mul, hp_eq] at hjensen
  rw [conditionalEntropy_eq_sum]
  have hsum_eq : (∑ a : α, w a * entropy (conditionalSnd ν a)) =
      (∑ a : α, w a * Real.binEntropy (e a)) / Real.log 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [entropy_eq_sum, Fintype.sum_bool, toReal_false_eq_one_sub,
      ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← hent_eq a, mul_div_assoc]
  rw [hsum_eq]
  exact div_le_div_of_nonneg_right hjensen (Real.log_pos one_lt_two).le

/-- Hellman–Raviv MAP lower bound on conditional entropy: the MAP predictor on `(A, B) ~ ν` has
error probability at most `(1 / 2) * H(B | A)`. -/
theorem two_mul_mapError_le_conditionalEntropy [Fintype α] (ν : PMF (α × Bool)) :
    2 * (∑ p : α × Bool, (ν p).toReal * if mapPredictor ν p.1 = p.2 then 0 else 1) ≤
      conditionalEntropy ν := by
  let w : α → ℝ := fun a => ((ν.map Prod.fst) a).toReal
  let q : α → ℝ := fun a => (conditionalSnd ν a true).toReal
  have herr_eq : (∑ p : α × Bool, (ν p).toReal * if mapPredictor ν p.1 = p.2 then 0 else 1) =
      ∑ a : α, w a * min (q a) (1 - q a) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : w a * q a = (ν (a, true)).toReal := by
      dsimp [w, q]
      rw [← ENNReal.toReal_mul, marginal_mul_conditionalSnd]
    have h0 : w a * (1 - q a) = (ν (a, false)).toReal := by
      dsimp [w, q]
      rw [← toReal_false_eq_one_sub (conditionalSnd ν a), ← ENNReal.toReal_mul,
        marginal_mul_conditionalSnd]
    rw [Fintype.sum_bool]
    dsimp [mapPredictor]
    by_cases hqa : (1 / 2 : ℝ) ≤ (conditionalSnd ν a true).toReal
    · have hmp : decide ((1 / 2 : ℝ) ≤ (conditionalSnd ν a true).toReal) = true :=
        decide_eq_true hqa
      simp only [hmp, ↓reduceIte, Bool.true_eq_false, mul_zero, zero_add, mul_one]
      rw [min_eq_right (by linarith), h0]
    · have hmp : decide ((1 / 2 : ℝ) ≤ (conditionalSnd ν a true).toReal) = false :=
        decide_eq_false hqa
      simp only [hmp, Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, add_zero]
      rw [min_eq_left (by linarith), h1]
  rw [herr_eq, Finset.mul_sum, conditionalEntropy_eq_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hqa0 : 0 ≤ q a := ENNReal.toReal_nonneg
  have hqa1 : q a ≤ 1 := toReal_apply_le_one _ _
  have hent_a : entropy (conditionalSnd ν a) = Real.binEntropy (q a) / Real.log 2 := by
    rw [entropy_eq_sum, Fintype.sum_bool, toReal_false_eq_one_sub,
      ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rw [hent_a, show 2 * (w a * min (q a) (1 - q a)) = w a * (2 * min (q a) (1 - q a)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  by_cases hhalf : q a ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    exact two_mul_le_binEntropy_div_log_two hqa0 hhalf
  · rw [min_eq_right (by linarith), ← Real.binEntropy_one_sub]
    exact two_mul_le_binEntropy_div_log_two (sub_nonneg.mpr hqa1) (by linarith)

lemma binEntropy_div_log_two_le_tenth {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 11 / 1000) :
    Real.binEntropy p / Real.log 2 ≤ 1 / 10 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hmono := Real.binEntropy_strictMonoOn.monotoneOn
  have hle : Real.binEntropy p ≤ Real.binEntropy (11 / 1000) :=
    hmono ⟨hp0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hp
  have ht1 : Real.log ((1000 / 11 : ℝ)) ≤ 7 * Real.log 2 := by
    have hpow : Real.log ((1000 / 11 : ℝ)) ≤ Real.log ((2 : ℝ) ^ 7) :=
      Real.log_le_log (by norm_num) (by norm_num)
    simpa [Real.log_pow] using hpow
  have ht2 : Real.log ((1000 / 989 : ℝ)) ≤ 11 / 989 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1000 / 989 by norm_num)
    linarith
  have hbe : Real.binEntropy (11 / 1000) =
      (11 / 1000 : ℝ) * Real.log (1000 / 11) + (989 / 1000 : ℝ) * Real.log (1000 / 989) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
    rw [show (1 - (11 / 1000 : ℝ)) = 989 / 1000 by norm_num]
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
    ring
  have hbe_le : Real.binEntropy (11 / 1000) ≤ (11 / 1000) * (7 * Real.log 2) + 11 / 1000 := by
    rw [hbe]
    nlinarith
  have hlog_gt : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  rw [div_le_iff₀ hlog2]
  nlinarith [hle.trans hbe_le]

end ErrorEntropyLemma

section HeterogeneousSDPI

private def splitVec {α : Type*} {n : ℕ} : (Fin (n + 1) → α) ≃ α × (Fin n → α) where
  toFun f := (f 0, Fin.tail f)
  invFun p := Fin.cons p.1 p.2
  left_inv := Fin.cons_self_tail
  right_inv p := Prod.ext rfl (by ext i; simp [Fin.tail])

/-- Heterogeneous `k`-bit BSC channel `N_ρ(x)` with coordinate biases `ρ : Fin k → ℝ`. -/
noncomputable def noisyVecChannel (k : ℕ) (ρ : Fin k → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) (x : Fin k → Bool) : PMF (Fin k → Bool) :=
  pi fun i => noisyBitChannel (ρ i) (hρ i) (x i)

lemma noisyVecChannel_apply (k : ℕ) (ρ : Fin k → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) (x y : Fin k → Bool) :
    noisyVecChannel k ρ hρ x y = ∏ i : Fin k, noisyBitChannel (ρ i) (hρ i) (x i) (y i) :=
  pi_apply _ _

/-- Heterogeneous `k`-bit erasure channel `E_η(x)` with keep probabilities `η : Fin k → ℝ`. -/
noncomputable def erasureVecChannel (k : ℕ) (η : Fin k → ℝ)
    (hη : ∀ i, η i ∈ Set.Icc (0 : ℝ) 1) (x : Fin k → Bool) : PMF (Fin k → Option Bool) :=
  pi fun i => erasureBitChannel (η i) (hη i) (x i)

lemma erasureVecChannel_apply (k : ℕ) (η : Fin k → ℝ)
    (hη : ∀ i, η i ∈ Set.Icc (0 : ℝ) 1) (x : Fin k → Bool) (z : Fin k → Option Bool) :
    erasureVecChannel k η hη x z = ∏ i : Fin k, erasureBitChannel (η i) (hη i) (x i) (z i) :=
  pi_apply _ _

lemma erasureBitChannel_apply (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) (b : Bool) (z : Option Bool) :
    erasureBitChannel η hη b z =
      ((coin ⟨η, hη⟩).map fun keep => if keep then some b else none) z := by
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  rw [erasureBitChannel_apply_toReal, PMF.map_apply, tsum_fintype, Fintype.sum_bool,
    ENNReal.toReal_add (by split_ifs <;> simp [PMF.apply_ne_top])
      (by split_ifs <;> simp [PMF.apply_ne_top])]
  cases z with
  | none => simp [coin_apply_toReal]
  | some c => by_cases hbc : b = c <;> simp [hbc, eq_comm, coin_apply_toReal]

private lemma noisyVecChannel_succ_apply (k : ℕ) (ρ : Fin (k + 1) → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) (x y : Fin (k + 1) → Bool) :
    noisyVecChannel (k + 1) ρ hρ x y =
      noisyBitChannel (ρ 0) (hρ 0) (x 0) (y 0) *
        noisyVecChannel k (Fin.tail ρ) (fun i => hρ i.succ) (Fin.tail x) (Fin.tail y) := by
  rw [noisyVecChannel_apply, Fin.prod_univ_succ]
  congr 1

private lemma erasureVecChannel_succ_apply (k : ℕ) (η : Fin (k + 1) → ℝ)
    (hη : ∀ i, η i ∈ Set.Icc (0 : ℝ) 1) (x : Fin (k + 1) → Bool)
    (z : Fin (k + 1) → Option Bool) :
    erasureVecChannel (k + 1) η hη x z =
      erasureBitChannel (η 0) (hη 0) (x 0) (z 0) *
        erasureVecChannel k (Fin.tail η) (fun i => hη i.succ) (Fin.tail x) (Fin.tail z) := by
  rw [erasureVecChannel_apply, Fin.prod_univ_succ]
  congr 1

lemma vecSq_mem_unit {k : ℕ} {ρ : Fin k → ℝ} (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ i, (ρ i) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := fun i =>
  sq_mem_unit (hρ i)

/-- Coupled joint law `(U, X, Y, Z)` with `Y ~ N_ρ(X)` and `Z ~ E_{ρ²}(X)`. -/
noncomputable def coupledVecChannels (k : ℕ) (ρ : Fin k → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) {υ : Type*} (μ : PMF (υ × (Fin k → Bool))) :
    PMF (υ × (Fin k → Bool) × (Fin k → Bool) × (Fin k → Option Bool)) :=
  let ρ2 : Fin k → ℝ := fun i => (ρ i) ^ 2
  have hρ2 : ∀ i, ρ2 i ∈ Set.Icc (0 : ℝ) 1 := vecSq_mem_unit hρ
  μ.bind fun ux =>
    (noisyVecChannel k ρ hρ ux.2).bind fun y =>
      (erasureVecChannel k ρ2 hρ2 ux.2).map fun z => (ux.1, ux.2, y, z)

private lemma coupledVecChannels_apply (k : ℕ) (ρ : Fin k → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) {υ : Type*} (μ : PMF (υ × (Fin k → Bool)))
    (u : υ) (x y : Fin k → Bool) (z : Fin k → Option Bool) :
    coupledVecChannels k ρ hρ μ (u, x, y, z) =
      μ (u, x) * noisyVecChannel k ρ hρ x y *
        erasureVecChannel k (fun i => (ρ i) ^ 2) (vecSq_mem_unit hρ) x z := by
  classical
  rw [coupledVecChannels, PMF.bind_apply, tsum_eq_single (u, x)]
  · rw [PMF.bind_apply, tsum_eq_single y]
    · rw [PMF.map_apply, tsum_eq_single z]
      · simp [mul_assoc]
      · intro z' hz'; simp [Ne.symm hz']
    · intro y' hy'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun z' => by simp [hy'.symm], mul_zero]
  · intro ux' hux'
    rw [PMF.bind_apply]
    have h0 : (∑' y', noisyVecChannel k ρ hρ ux'.2 y' *
        ((erasureVecChannel k (fun i => (ρ i) ^ 2) (vecSq_mem_unit hρ) ux'.2).map
          fun z' => (ux'.1, ux'.2, y', z')) (u, x, y, z)) = 0 := by
      refine tsum_eq_zero_iff.mpr fun y' => ?_
      rw [PMF.map_apply]
      have h1 : (∑' a, if (u, x, y, z) = (ux'.1, ux'.2, y', a) then
          erasureVecChannel k (fun i => (ρ i) ^ 2) (vecSq_mem_unit hρ) ux'.2 a else 0) = 0 := by
        refine tsum_eq_zero_iff.mpr fun z' => ?_
        split_ifs with h
        · exfalso
          exact hux' (Prod.ext (congrArg Prod.fst h).symm (congrArg (Prod.fst ∘ Prod.snd) h).symm)
        · rfl
      convert mul_zero _
      convert h1
    rw [h0, mul_zero]

private lemma coupledVecChannels_map_UY {υ : Type*} (k : ℕ) (ρ : Fin k → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) (μ : PMF (υ × (Fin k → Bool))) :
    (coupledVecChannels k ρ hρ μ).map (fun t => (t.1, t.2.2.1)) =
      μ.bind fun ux => (noisyVecChannel k ρ hρ ux.2).map (ux.1, ·) := by
  dsimp [coupledVecChannels]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine bind_congr_on_support μ _ _ fun ux _ => ?_
  have hc : ∀ (y : Fin k → Bool),
      (erasureVecChannel k (fun i => (ρ i) ^ 2) (vecSq_mem_unit hρ) ux.2).map
        (fun _ => (ux.1, y)) = PMF.pure (ux.1, y) := fun y => PMF.map_const _ _
  simp_rw [hc]
  exact PMF.bind_pure_comp (ux.1, ·) (noisyVecChannel k ρ hρ ux.2)

private lemma coupledVecChannels_map_UZ {υ : Type*} (k : ℕ) (ρ : Fin k → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) (μ : PMF (υ × (Fin k → Bool))) :
    (coupledVecChannels k ρ hρ μ).map (fun t => (t.1, t.2.2.2)) =
      μ.bind fun ux =>
        (erasureVecChannel k (fun i => (ρ i) ^ 2) (vecSq_mem_unit hρ) ux.2).map (ux.1, ·) := by
  dsimp [coupledVecChannels]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]

private lemma cond_vec_map_eval {Ω γ δ : Type*} [Fintype Ω] [DecidableEq γ]
    [DecidableEq δ] (C : PMF Ω) (proj : Ω → γ) (c : γ) (hc : (C.map proj) c ≠ 0)
    (g : Ω → δ) (a : δ) :
    ((conditionalSnd (C.map fun t => (proj t, t)) c).map g) a =
      (∑ t : Ω, if proj t = c ∧ g t = a then C t else 0) / (C.map proj) c := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [conditionalSnd_map_prodMk_apply _ _ hc]
  have hterm (t : Ω) :
      (if a = g t then (if proj t = c then C t else 0) / (C.map proj) c else 0) =
        (if proj t = c ∧ g t = a then C t else 0) / (C.map proj) c := by
    by_cases h1 : proj t = c <;> by_cases h2 : g t = a
    · simp [h1, h2]
    · simp [h1, h2, Ne.symm h2]
    · simp [h1, h2]
    · simp [h1, h2, Ne.symm h2]
  simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul]

private lemma cond_vec_Y'_law {υ : Type*} [Finite υ] (k : ℕ) (ρ : Fin (k + 1) → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) (μ : PMF (υ × (Fin (k + 1) → Bool)))
    (y' : Fin k → Bool)
    (hy' : ((coupledVecChannels (k + 1) ρ hρ μ).map fun t => Fin.tail t.2.2.1) y' ≠ 0) :
    let C := coupledVecChannels (k + 1) ρ hρ μ
    let cond := conditionalSnd (C.map fun t => (Fin.tail t.2.2.1, t)) y'
    cond.map (fun t => (t.1, t.2.2.1 0)) =
      (cond.map fun t => (t.1, t.2.1 0)).bind
        (fun p => (noisyBitChannel (ρ 0) (hρ 0) p.2).map (p.1, ·)) ∧
    cond.map (fun t => (t.1, t.2.2.2 0)) =
      (cond.map fun t => (t.1, t.2.1 0)).bind
        (fun p => (erasureBitChannel ((ρ 0) ^ 2) (sq_mem_unit (hρ 0)) p.2).map (p.1, ·)) := by
  classical
  let := Fintype.ofFinite υ
  have hρ2 : ∀ i, (ρ i) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := vecSq_mem_unit hρ
  let ρ' := Fin.tail ρ
  have hρ' : ∀ i, ρ' i ∈ Set.Icc (0 : ℝ) 1 := fun i => hρ i.succ
  let ρ'2 : Fin k → ℝ := fun i => (ρ' i) ^ 2
  have hρ'2 : ∀ i, ρ'2 i ∈ Set.Icc (0 : ℝ) 1 := vecSq_mem_unit hρ'
  set C := coupledVecChannels (k + 1) ρ hρ μ
  set cond := conditionalSnd (C.map fun t => (Fin.tail t.2.2.1, t)) y'
  let marg := (C.map fun t => Fin.tail t.2.2.1) y'
  have hbase (u : υ) (x0 : Bool) :
      (cond.map fun t => (t.1, t.2.1 0)) (u, x0) =
        (∑ x' : Fin k → Bool, μ (u, Fin.cons x0 x') * noisyVecChannel k ρ' hρ' x' y') / marg := by
    rw [cond_vec_map_eval C (fun t => Fin.tail t.2.2.1) y' hy']
    refine congrArg (· / marg) ?_
    calc (∑ t, if Fin.tail t.2.2.1 = y' ∧ (t.1, t.2.1 0) = (u, x0) then C t else 0)
        = ∑ u₁ : υ, ∑ x : Fin (k + 1) → Bool, ∑ y : Fin (k + 1) → Bool,
            ∑ z : Fin (k + 1) → Option Bool,
              if Fin.tail y = y' ∧ (u₁, x 0) = (u, x0) then C (u₁, x, y, z) else 0 := by
            simp only [Fintype.sum_prod_type]
      _ = ∑ x : Fin (k + 1) → Bool, ∑ y : Fin (k + 1) → Bool,
            if Fin.tail y = y' ∧ x 0 = x0 then
              μ (u, x) * noisyVecChannel (k + 1) ρ hρ x y else 0 := by
            rw [Finset.sum_eq_single u]
            · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              simp only [Prod.mk.injEq, true_and]
              split_ifs with h
              · have hsum : (∑ z : Fin (k + 1) → Option Bool, C (u, x, y, z)) =
                    (μ (u, x) * noisyVecChannel (k + 1) ρ hρ x y) *
                      ∑ z : Fin (k + 1) → Option Bool,
                        erasureVecChannel (k + 1) (fun i => (ρ i) ^ 2) hρ2 x z := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun z _ => by dsimp [C]; rw [coupledVecChannels_apply]
                have hz : (∑ z : Fin (k + 1) → Option Bool,
                    erasureVecChannel (k + 1) (fun i => (ρ i) ^ 2) hρ2 x z) = 1 := by
                  simpa [tsum_fintype] using
                    (erasureVecChannel (k + 1) (fun i => (ρ i) ^ 2) hρ2 x).tsum_coe
                rw [hsum, hz, mul_one]
              · exact Finset.sum_const_zero
            · intro u₁ _ hu₁
              refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
                Finset.sum_eq_zero fun z _ => by simp [hu₁]
            · intro hu; exact absurd (Finset.mem_univ _) hu
      _ = ∑ p : Bool × (Fin k → Bool), ∑ q : Bool × (Fin k → Bool),
            if q.2 = y' ∧ p.1 = x0 then
              μ (u, Fin.cons p.1 p.2) *
                (noisyBitChannel (ρ 0) (hρ 0) p.1 q.1 *
                  noisyVecChannel k ρ' hρ' p.2 q.2) else 0 := by
            symm
            refine Fintype.sum_equiv splitVec.symm _ _ fun p =>
              Fintype.sum_equiv splitVec.symm _ _ fun q => ?_
            have hq2 : Fin.tail (splitVec.symm q) = q.2 := by ext i; simp [splitVec, Fin.tail]
            have hp1 : (splitVec.symm p) 0 = p.1 := rfl
            rw [hq2, hp1]
            split_ifs
            · rw [noisyVecChannel_succ_apply]; rfl
            · rfl
      _ = ∑ x' : Fin k → Bool, μ (u, Fin.cons x0 x') * noisyVecChannel k ρ' hρ' x' y' := by
            rw [Fintype.sum_prod_type, Finset.sum_eq_single x0]
            · refine Finset.sum_congr rfl fun x' _ => ?_
              rw [Fintype.sum_prod_type]
              have hy0 : (∑ y₀ : Bool, ∑ q' : Fin k → Bool,
                  if q' = y' ∧ x0 = x0 then
                    μ (u, Fin.cons x0 x') *
                      (noisyBitChannel (ρ 0) (hρ 0) x0 y₀ * noisyVecChannel k ρ' hρ' x' q')
                  else 0) =
                  (μ (u, Fin.cons x0 x') * noisyVecChannel k ρ' hρ' x' y') *
                    ∑ y₀ : Bool, noisyBitChannel (ρ 0) (hρ 0) x0 y₀ := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y₀ _ => ?_
                rw [Finset.sum_eq_single y']
                · split_ifs with h
                  · ring
                  · exact absurd ⟨rfl, rfl⟩ h
                · intro q' _ hq'; simp [hq']
                · intro hy'm; exact absurd (Finset.mem_univ _) hy'm
              have hyb : (∑ y₀ : Bool, noisyBitChannel (ρ 0) (hρ 0) x0 y₀) = 1 := by
                simpa [tsum_fintype] using (noisyBitChannel (ρ 0) (hρ 0) x0).tsum_coe
              rw [hy0, hyb, mul_one]
            · intro b _ hb
              refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun q _ =>
                ite_eq_right fun h => absurd h.2 hb
            · intro hx0; exact absurd (Finset.mem_univ _) hx0
  constructor
  · ext ⟨u, y0⟩
    rw [cond_vec_map_eval C (fun t => Fin.tail t.2.2.1) y' hy', PMF.bind_apply, tsum_fintype]
    conv_rhs => rw [Fintype.sum_prod_type]
    have hrhs : (∑ u₁ : υ, ∑ x0 : Bool, (cond.map fun t => (t.1, t.2.1 0)) (u₁, x0) *
        ((noisyBitChannel (ρ 0) (hρ 0) x0).map (u₁, ·)) (u, y0)) =
        ∑ x0 : Bool, ((∑ x' : Fin k → Bool, μ (u, Fin.cons x0 x') *
          noisyVecChannel k ρ' hρ' x' y') * noisyBitChannel (ρ 0) (hρ 0) x0 y0) / marg := by
      rw [Finset.sum_eq_single u]
      · refine Finset.sum_congr rfl fun x0 _ => ?_
        rw [hbase, PMF.map_apply, tsum_eq_single y0 (fun b hb => by simp [Ne.symm hb])]
        simp [div_eq_mul_inv, mul_right_comm]
      · intro u₁ _ hu₁
        refine Finset.sum_eq_zero fun x0 _ => by simp [PMF.map_apply, hu₁.symm]
      · intro hu; exact absurd (Finset.mem_univ _) hu
    rw [hrhs]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    refine congrArg (· * marg⁻¹) ?_
    calc (∑ t, if Fin.tail t.2.2.1 = y' ∧ (t.1, t.2.2.1 0) = (u, y0) then C t else 0)
        = ∑ u₁ : υ, ∑ x : Fin (k + 1) → Bool, ∑ y : Fin (k + 1) → Bool,
            ∑ z : Fin (k + 1) → Option Bool,
              if Fin.tail y = y' ∧ (u₁, y 0) = (u, y0) then C (u₁, x, y, z) else 0 := by
            simp only [Fintype.sum_prod_type]
      _ = ∑ x : Fin (k + 1) → Bool, ∑ y : Fin (k + 1) → Bool,
            if Fin.tail y = y' ∧ y 0 = y0 then
              μ (u, x) * noisyVecChannel (k + 1) ρ hρ x y else 0 := by
            rw [Finset.sum_eq_single u]
            · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              simp only [Prod.mk.injEq, true_and]
              split_ifs with h
              · have hsum : (∑ z : Fin (k + 1) → Option Bool, C (u, x, y, z)) =
                    (μ (u, x) * noisyVecChannel (k + 1) ρ hρ x y) *
                      ∑ z : Fin (k + 1) → Option Bool,
                        erasureVecChannel (k + 1) (fun i => (ρ i) ^ 2) hρ2 x z := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun z _ => by dsimp [C]; rw [coupledVecChannels_apply]
                have hz : (∑ z : Fin (k + 1) → Option Bool,
                    erasureVecChannel (k + 1) (fun i => (ρ i) ^ 2) hρ2 x z) = 1 := by
                  simpa [tsum_fintype] using
                    (erasureVecChannel (k + 1) (fun i => (ρ i) ^ 2) hρ2 x).tsum_coe
                rw [hsum, hz, mul_one]
              · exact Finset.sum_const_zero
            · intro u₁ _ hu₁
              refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
                Finset.sum_eq_zero fun z _ => by simp [hu₁]
            · intro hu; exact absurd (Finset.mem_univ _) hu
      _ = ∑ p : Bool × (Fin k → Bool), ∑ q : Bool × (Fin k → Bool),
            if q.2 = y' ∧ q.1 = y0 then
              μ (u, Fin.cons p.1 p.2) *
                (noisyBitChannel (ρ 0) (hρ 0) p.1 q.1 *
                  noisyVecChannel k ρ' hρ' p.2 q.2) else 0 := by
            symm
            refine Fintype.sum_equiv splitVec.symm _ _ fun p =>
              Fintype.sum_equiv splitVec.symm _ _ fun q => ?_
            have hq1 : (splitVec.symm q) 0 = q.1 := rfl
            have hq2 : Fin.tail (splitVec.symm q) = q.2 := by ext i; simp [splitVec, Fin.tail]
            rw [hq1, hq2]
            split_ifs
            · rw [noisyVecChannel_succ_apply]; rfl
            · rfl
      _ = ∑ x0 : Bool, (∑ x' : Fin k → Bool,
            μ (u, Fin.cons x0 x') * noisyVecChannel k ρ' hρ' x' y') *
            noisyBitChannel (ρ 0) (hρ 0) x0 y0 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x0 _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x' _ => ?_
            rw [Fintype.sum_prod_type, Finset.sum_eq_single y0]
            · rw [Finset.sum_eq_single y']
              · simp only [and_self, ↓reduceIte]; ring
              · intro q' _ hq'; simp [hq']
              · intro hy'm; exact absurd (Finset.mem_univ _) hy'm
            · intro y₁ _ hy₁
              refine Finset.sum_eq_zero fun q' _ => by simp [hy₁]
            · intro hy0m; exact absurd (Finset.mem_univ _) hy0m
  · ext ⟨u, z0⟩
    rw [cond_vec_map_eval C (fun t => Fin.tail t.2.2.1) y' hy', PMF.bind_apply, tsum_fintype]
    conv_rhs => rw [Fintype.sum_prod_type]
    have hrhs : (∑ u₁ : υ, ∑ x0 : Bool, (cond.map fun t => (t.1, t.2.1 0)) (u₁, x0) *
        ((erasureBitChannel ((ρ 0) ^ 2) (hρ2 0) x0).map (u₁, ·)) (u, z0)) =
        ∑ x0 : Bool, ((∑ x' : Fin k → Bool, μ (u, Fin.cons x0 x') *
          noisyVecChannel k ρ' hρ' x' y') *
            erasureBitChannel ((ρ 0) ^ 2) (hρ2 0) x0 z0) / marg := by
      rw [Finset.sum_eq_single u]
      · refine Finset.sum_congr rfl fun x0 _ => ?_
        rw [hbase, PMF.map_apply, tsum_eq_single z0 (fun b hb => by simp [Ne.symm hb])]
        simp [div_eq_mul_inv, mul_right_comm]
      · intro u₁ _ hu₁
        refine Finset.sum_eq_zero fun x0 _ => by simp [PMF.map_apply, hu₁.symm]
      · intro hu; exact absurd (Finset.mem_univ _) hu
    rw [hrhs]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    refine congrArg (· * marg⁻¹) ?_
    calc (∑ t, if Fin.tail t.2.2.1 = y' ∧ (t.1, t.2.2.2 0) = (u, z0) then C t else 0)
        = ∑ u₁ : υ, ∑ x : Fin (k + 1) → Bool, ∑ y : Fin (k + 1) → Bool,
            ∑ z : Fin (k + 1) → Option Bool,
              if Fin.tail y = y' ∧ (u₁, z 0) = (u, z0) then C (u₁, x, y, z) else 0 := by
            simp only [Fintype.sum_prod_type]
      _ = ∑ p : Bool × (Fin k → Bool), ∑ q : Bool × (Fin k → Bool),
            ∑ r : Option Bool × (Fin k → Option Bool),
              if q.2 = y' ∧ r.1 = z0 then
                μ (u, Fin.cons p.1 p.2) *
                  (noisyBitChannel (ρ 0) (hρ 0) p.1 q.1 * noisyVecChannel k ρ' hρ' p.2 q.2) *
                  (erasureBitChannel ((ρ 0) ^ 2) (hρ2 0) p.1 r.1 *
                    erasureVecChannel k ρ'2 hρ'2 p.2 r.2) else 0 := by
            rw [Finset.sum_eq_single u]
            · symm
              refine Fintype.sum_equiv splitVec.symm _ _ fun p =>
                Fintype.sum_equiv splitVec.symm _ _ fun q =>
                  Fintype.sum_equiv splitVec.symm _ _ fun r => ?_
              have hq2 : Fin.tail (splitVec.symm q) = q.2 := by ext i; simp [splitVec, Fin.tail]
              have hr1 : (splitVec.symm r) 0 = r.1 := rfl
              rw [hq2, hr1]
              simp only [Prod.mk.injEq, true_and]
              split_ifs
              · dsimp only [C]
                rw [coupledVecChannels_apply, noisyVecChannel_succ_apply,
                  erasureVecChannel_succ_apply]
                rfl
              · rfl
            · intro u₁ _ hu₁
              refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
                Finset.sum_eq_zero fun z _ => by simp [hu₁]
            · intro hu; exact absurd (Finset.mem_univ _) hu
      _ = ∑ x0 : Bool, (∑ x' : Fin k → Bool,
            μ (u, Fin.cons x0 x') * noisyVecChannel k ρ' hρ' x' y') *
            erasureBitChannel ((ρ 0) ^ 2) (hρ2 0) x0 z0 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x0 _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x' _ => ?_
            rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y']
            · simp_rw [Fintype.sum_prod_type]
              have hinner (q0 : Bool) :
                  (∑ r0 : Option Bool, ∑ r' : Fin k → Option Bool,
                    if True ∧ r0 = z0 then
                      μ (u, Fin.cons x0 x') *
                        (noisyBitChannel (ρ 0) (hρ 0) x0 q0 * noisyVecChannel k ρ' hρ' x' y') *
                        (erasureBitChannel ((ρ 0) ^ 2) (hρ2 0) x0 r0 *
                          erasureVecChannel k ρ'2 hρ'2 x' r') else 0) =
                    (μ (u, Fin.cons x0 x') * noisyVecChannel k ρ' hρ' x' y' *
                      erasureBitChannel ((ρ 0) ^ 2) (hρ2 0) x0 z0) *
                      noisyBitChannel (ρ 0) (hρ 0) x0 q0 *
                      ∑ r' : Fin k → Option Bool, erasureVecChannel k ρ'2 hρ'2 x' r' := by
                rw [Finset.sum_eq_single z0]
                · rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r' _ => ?_
                  split_ifs with h
                  · ring
                  · exact absurd ⟨trivial, rfl⟩ h
                · intro r0 _ hr0; refine Finset.sum_eq_zero fun r' _ => by simp [hr0]
                · intro hz0m; exact absurd (Finset.mem_univ _) hz0m
              have hsum1 :
                  (∑ q0 : Bool, ∑ r0 : Option Bool, ∑ r' : Fin k → Option Bool,
                    if True ∧ r0 = z0 then
                      μ (u, Fin.cons x0 x') *
                        (noisyBitChannel (ρ 0) (hρ 0) x0 q0 * noisyVecChannel k ρ' hρ' x' y') *
                        (erasureBitChannel ((ρ 0) ^ 2) (hρ2 0) x0 r0 *
                          erasureVecChannel k ρ'2 hρ'2 x' r') else 0) =
                    (μ (u, Fin.cons x0 x') * noisyVecChannel k ρ' hρ' x' y' *
                      erasureBitChannel ((ρ 0) ^ 2) (hρ2 0) x0 z0) *
                      ((∑ q0 : Bool, noisyBitChannel (ρ 0) (hρ 0) x0 q0) *
                        (∑ r' : Fin k → Option Bool, erasureVecChannel k ρ'2 hρ'2 x' r')) := by
                calc _ = ∑ q0 : Bool, (μ (u, Fin.cons x0 x') * noisyVecChannel k ρ' hρ' x' y' *
                        erasureBitChannel ((ρ 0) ^ 2) (hρ2 0) x0 z0) *
                        noisyBitChannel (ρ 0) (hρ 0) x0 q0 *
                        ∑ r' : Fin k → Option Bool, erasureVecChannel k ρ'2 hρ'2 x' r' :=
                      Finset.sum_congr rfl fun q0 _ => hinner q0
                  _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
              have hq0 : (∑ q0 : Bool, noisyBitChannel (ρ 0) (hρ 0) x0 q0) = 1 := by
                simpa [tsum_fintype] using (noisyBitChannel (ρ 0) (hρ 0) x0).tsum_coe
              have hr' : (∑ r' : Fin k → Option Bool, erasureVecChannel k ρ'2 hρ'2 x' r') = 1 := by
                simpa [tsum_fintype] using (erasureVecChannel k ρ'2 hρ'2 x').tsum_coe
              rw [hsum1, hq0, hr', mul_one, mul_one]
            · intro q' _ hq'
              refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hq']
            · intro hy'm; exact absurd (Finset.mem_univ _) hy'm

private lemma cond_vec_Z0_law {υ : Type*} [Finite υ] (k : ℕ) (ρ : Fin (k + 1) → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) (μ : PMF (υ × (Fin (k + 1) → Bool)))
    (z0 : Option Bool)
    (hz0 : ((coupledVecChannels (k + 1) ρ hρ μ).map fun t => t.2.2.2 0) z0 ≠ 0) :
    (conditionalSnd ((coupledVecChannels (k + 1) ρ hρ μ).map fun t => (t.2.2.2 0, t)) z0).map
        (fun t => (t.1, Fin.tail t.2.1, Fin.tail t.2.2.1, Fin.tail t.2.2.2)) =
      coupledVecChannels k (Fin.tail ρ) (fun i => hρ i.succ)
        ((conditionalSnd
          ((coupledVecChannels (k + 1) ρ hρ μ).map fun t => (t.2.2.2 0, t)) z0).map
          fun t => (t.1, Fin.tail t.2.1)) := by
  classical
  let := Fintype.ofFinite υ
  have hρ2 : ∀ i, (ρ i) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := vecSq_mem_unit hρ
  let ρ' : Fin k → ℝ := Fin.tail ρ
  have hρ' : ∀ i, ρ' i ∈ Set.Icc (0 : ℝ) 1 := fun i => hρ i.succ
  let ρ'2 : Fin k → ℝ := fun i => (ρ' i) ^ 2
  have hρ'2 : ∀ i, ρ'2 i ∈ Set.Icc (0 : ℝ) 1 := vecSq_mem_unit hρ'
  set C := coupledVecChannels (k + 1) ρ hρ μ
  set cond := conditionalSnd (C.map fun t => (t.2.2.2 0, t)) z0
  let marg := (C.map fun t => t.2.2.2 0) z0
  have hbase (u : υ) (x' : Fin k → Bool) :
      (cond.map fun t => (t.1, Fin.tail t.2.1)) (u, x') =
        (∑ x0 : Bool, μ (u, Fin.cons x0 x') * erasureBitChannel ((ρ 0) ^ 2) (hρ2 0) x0 z0) /
          marg := by
    rw [cond_vec_map_eval C (fun t => t.2.2.2 0) z0 hz0]
    refine congrArg (· / marg) ?_
    calc (∑ t, if t.2.2.2 0 = z0 ∧ (t.1, Fin.tail t.2.1) = (u, x') then C t else 0)
        = ∑ u₁ : υ, ∑ x : Fin (k + 1) → Bool, ∑ y : Fin (k + 1) → Bool,
            ∑ z : Fin (k + 1) → Option Bool,
              if z 0 = z0 ∧ (u₁, Fin.tail x) = (u, x') then C (u₁, x, y, z) else 0 := by
            simp only [Fintype.sum_prod_type]
      _ = ∑ x : Fin (k + 1) → Bool, ∑ z : Fin (k + 1) → Option Bool,
            if z 0 = z0 ∧ Fin.tail x = x' then
              μ (u, x) * erasureVecChannel (k + 1) (fun i => (ρ i) ^ 2) hρ2 x z else 0 := by
            rw [Finset.sum_eq_single u]
            · refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => ?_
              simp only [Prod.mk.injEq, true_and]
              split_ifs with h
              · have hsum : (∑ y : Fin (k + 1) → Bool, C (u, x, y, z)) =
                    (μ (u, x) * erasureVecChannel (k + 1) (fun i => (ρ i) ^ 2) hρ2 x z) *
                      ∑ y : Fin (k + 1) → Bool, noisyVecChannel (k + 1) ρ hρ x y := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun y _ => by
                    dsimp [C]; rw [coupledVecChannels_apply]; ring
                have hy : (∑ y : Fin (k + 1) → Bool, noisyVecChannel (k + 1) ρ hρ x y) = 1 := by
                  simpa [tsum_fintype] using (noisyVecChannel (k + 1) ρ hρ x).tsum_coe
                rw [hsum, hy, mul_one]
              · exact Finset.sum_const_zero
            · intro u₁ _ hu₁
              refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
                Finset.sum_eq_zero fun z _ => by simp [hu₁]
            · intro hu; exact absurd (Finset.mem_univ _) hu
      _ = ∑ p : Bool × (Fin k → Bool), ∑ r : Option Bool × (Fin k → Option Bool),
            if r.1 = z0 ∧ p.2 = x' then
              μ (u, Fin.cons p.1 p.2) *
                (erasureBitChannel ((ρ 0) ^ 2) (hρ2 0) p.1 r.1 *
                  erasureVecChannel k ρ'2 hρ'2 p.2 r.2) else 0 := by
            symm
            refine Fintype.sum_equiv splitVec.symm _ _ fun p =>
              Fintype.sum_equiv splitVec.symm _ _ fun r => ?_
            have hr1 : (splitVec.symm r) 0 = r.1 := rfl
            have hp2 : Fin.tail (splitVec.symm p) = p.2 := by ext i; simp [splitVec, Fin.tail]
            rw [hr1, hp2]
            split_ifs
            · rw [erasureVecChannel_succ_apply]; rfl
            · rfl
      _ = ∑ x0 : Bool, μ (u, Fin.cons x0 x') * erasureBitChannel ((ρ 0) ^ 2) (hρ2 0) x0 z0 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x0 _ => ?_
            rw [Finset.sum_eq_single x']
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single z0]
              · have hsum : (∑ r' : Fin k → Option Bool, if z0 = z0 ∧ x' = x' then
                    μ (u, Fin.cons x0 x') *
                      (erasureBitChannel ((ρ 0) ^ 2) (hρ2 0) x0 z0 *
                        erasureVecChannel k ρ'2 hρ'2 x' r') else 0) =
                    (μ (u, Fin.cons x0 x') * erasureBitChannel ((ρ 0) ^ 2) (hρ2 0) x0 z0) *
                      ∑ r' : Fin k → Option Bool, erasureVecChannel k ρ'2 hρ'2 x' r' := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r' _ => by
                    simp only [eq_self, and_self, ↓reduceIte]; ring
                have hr' : (∑ r' : Fin k → Option Bool,
                    erasureVecChannel k ρ'2 hρ'2 x' r') = 1 := by
                  simpa [tsum_fintype] using (erasureVecChannel k ρ'2 hρ'2 x').tsum_coe
                rw [hsum, hr', mul_one]
              · intro r0 _ hr0; refine Finset.sum_eq_zero fun r' _ => by simp [hr0]
              · intro hz0m; exact absurd (Finset.mem_univ _) hz0m
            · intro p' _ hp'; refine Finset.sum_eq_zero fun r _ => by simp [hp']
            · intro hx'm; exact absurd (Finset.mem_univ _) hx'm
  ext ⟨u, x', y', z'⟩
  change _ = (coupledVecChannels k ρ' hρ' (cond.map fun t => (t.1, Fin.tail t.2.1))) (u, x', y', z')
  rw [coupledVecChannels_apply k ρ' hρ', hbase, cond_vec_map_eval C (fun t => t.2.2.2 0) z0 hz0]
  simp only [div_eq_mul_inv, mul_right_comm _ marg⁻¹]
  refine congrArg (· * marg⁻¹) ?_
  calc (∑ t, if t.2.2.2 0 = z0 ∧ (t.1, Fin.tail t.2.1, Fin.tail t.2.2.1, Fin.tail t.2.2.2) =
          (u, x', y', z') then C t else 0)
      = ∑ u₁ : υ, ∑ x : Fin (k + 1) → Bool, ∑ y : Fin (k + 1) → Bool,
          ∑ z : Fin (k + 1) → Option Bool,
            if z 0 = z0 ∧ (u₁, Fin.tail x, Fin.tail y, Fin.tail z) = (u, x', y', z') then
              C (u₁, x, y, z) else 0 := by
          simp only [Fintype.sum_prod_type]
    _ = ∑ p : Bool × (Fin k → Bool), ∑ q : Bool × (Fin k → Bool),
          ∑ r : Option Bool × (Fin k → Option Bool),
            if r.1 = z0 ∧ (p.2, q.2, r.2) = (x', y', z') then
              μ (u, Fin.cons p.1 p.2) *
                (noisyBitChannel (ρ 0) (hρ 0) p.1 q.1 * noisyVecChannel k ρ' hρ' p.2 q.2) *
                (erasureBitChannel ((ρ 0) ^ 2) (hρ2 0) p.1 r.1 *
                  erasureVecChannel k ρ'2 hρ'2 p.2 r.2) else 0 := by
          rw [Finset.sum_eq_single u]
          · symm
            refine Fintype.sum_equiv splitVec.symm _ _ fun p =>
              Fintype.sum_equiv splitVec.symm _ _ fun q =>
                Fintype.sum_equiv splitVec.symm _ _ fun r => ?_
            have hr1 : (splitVec.symm r) 0 = r.1 := rfl
            have hp2 : Fin.tail (splitVec.symm p) = p.2 := by ext i; simp [splitVec, Fin.tail]
            have hq2 : Fin.tail (splitVec.symm q) = q.2 := by ext i; simp [splitVec, Fin.tail]
            have hr2 : Fin.tail (splitVec.symm r) = r.2 := by ext i; simp [splitVec, Fin.tail]
            rw [hr1, hp2, hq2, hr2]
            simp only [Prod.mk.injEq, true_and]
            split_ifs
            · dsimp only [C]
              rw [coupledVecChannels_apply, noisyVecChannel_succ_apply,
                erasureVecChannel_succ_apply]
              rfl
            · rfl
          · intro u₁ _ hu₁
            refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
              Finset.sum_eq_zero fun z _ => by simp [hu₁]
          · intro hu; exact absurd (Finset.mem_univ _) hu
    _ = (∑ x0 : Bool, μ (u, Fin.cons x0 x') * erasureBitChannel ((ρ 0) ^ 2) (hρ2 0) x0 z0) *
          noisyVecChannel k ρ' hρ' x' y' * erasureVecChannel k ρ'2 hρ'2 x' z' := by
          rw [Fintype.sum_prod_type]
          dsimp only
          have hmain : (∑ x0 : Bool, ∑ p2 : Fin k → Bool, ∑ q : Bool × (Fin k → Bool),
                ∑ r : Option Bool × (Fin k → Option Bool),
                  if r.1 = z0 ∧ (p2, q.2, r.2) = (x', y', z') then
                    μ (u, Fin.cons x0 p2) *
                      (noisyBitChannel (ρ 0) (hρ 0) x0 q.1 * noisyVecChannel k ρ' hρ' p2 q.2) *
                      (erasureBitChannel ((ρ 0) ^ 2) (hρ2 0) x0 r.1 *
                        erasureVecChannel k ρ'2 hρ'2 p2 r.2) else 0) =
              ∑ x0 : Bool, (μ (u, Fin.cons x0 x') *
                erasureBitChannel ((ρ 0) ^ 2) (hρ2 0) x0 z0) *
                noisyVecChannel k ρ' hρ' x' y' * erasureVecChannel k ρ'2 hρ'2 x' z' := by
            refine Finset.sum_congr rfl fun x0 _ => ?_
            rw [Finset.sum_eq_single x']
            · rw [Fintype.sum_prod_type]
              have hinner (q0 : Bool) :
                  (∑ q2 : Fin k → Bool, ∑ r : Option Bool × (Fin k → Option Bool),
                    if r.1 = z0 ∧ (x', q2, r.2) = (x', y', z') then
                      μ (u, Fin.cons x0 x') *
                        (noisyBitChannel (ρ 0) (hρ 0) x0 q0 * noisyVecChannel k ρ' hρ' x' q2) *
                        (erasureBitChannel ((ρ 0) ^ 2) (hρ2 0) x0 r.1 *
                          erasureVecChannel k ρ'2 hρ'2 x' r.2) else 0) =
                    (μ (u, Fin.cons x0 x') * erasureBitChannel ((ρ 0) ^ 2) (hρ2 0) x0 z0 *
                      noisyVecChannel k ρ' hρ' x' y' * erasureVecChannel k ρ'2 hρ'2 x' z') *
                      noisyBitChannel (ρ 0) (hρ 0) x0 q0 := by
                rw [Finset.sum_eq_single y']
                · rw [Fintype.sum_prod_type, Finset.sum_eq_single z0]
                  · rw [Finset.sum_eq_single z']
                    · simp only [and_self, ↓reduceIte]; ring
                    · intro r2 _ hr2; simp [hr2]
                    · intro hz'm; exact absurd (Finset.mem_univ _) hz'm
                  · intro r0 _ hr0; refine Finset.sum_eq_zero fun r2 _ => by simp [hr0]
                  · intro hz0m; exact absurd (Finset.mem_univ _) hz0m
                · intro q2 _ hq2; refine Finset.sum_eq_zero fun r _ => by simp [hq2]
                · intro hy'm; exact absurd (Finset.mem_univ _) hy'm
              simp_rw [hinner, ← Finset.mul_sum]
              have hq0 : (∑ q0 : Bool, noisyBitChannel (ρ 0) (hρ 0) x0 q0) = 1 := by
                simpa [tsum_fintype] using (noisyBitChannel (ρ 0) (hρ 0) x0).tsum_coe
              rw [hq0, mul_one]
            · intro p2 _ hp2
              refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => by simp [hp2]
            · intro hx'm; exact absurd (Finset.mem_univ _) hx'm
          rw [hmain]
          simp_rw [← Finset.sum_mul]

/-- Heterogeneous SDPI for mutual information: for `Y ~ N_ρ(X)` and `Z ~ E_{ρ²}(X)` with
coordinate biases `ρ : Fin k → [0, 1]`, we have `I(U; Y) ≤ I(U; Z)`. -/
theorem mutualInfo_noisyVecChannel_le_erasureVecChannel {υ : Type*} [Finite υ]
    (k : ℕ) (ρ : Fin k → ℝ) (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1)
    (μ : PMF (υ × (Fin k → Bool))) :
    mutualInfo (μ.bind fun ux => (noisyVecChannel k ρ hρ ux.2).map (ux.1, ·)) ≤
      mutualInfo (μ.bind fun ux =>
        (erasureVecChannel k (fun i => (ρ i) ^ 2) (vecSq_mem_unit hρ) ux.2).map (ux.1, ·)) := by
  classical
  let := Fintype.ofFinite υ
  induction k with
  | zero =>
    have hsub : ∀ {α : Type} [Finite α] [Subsingleton α] (m : PMF (υ × α)),
        mutualInfo m = 0 := fun {α} _ _ m => by
      have hsnd : (m.map Prod.snd).support.Subsingleton := fun a _ b _ => Subsingleton.elim a b
      have h0 := mutualInfo_nonneg m
      have hle := mutualInfo_le_entropy_map_snd m
      rw [entropy_eq_zero_of_subsingleton_support _ hsnd] at hle
      linarith
    rw [hsub (α := Fin 0 → Bool), hsub (α := Fin 0 → Option Bool)]
  | succ k ih =>
    let C := coupledVecChannels (k + 1) ρ hρ μ
    rw [← coupledVecChannels_map_UY (k + 1) ρ hρ μ, ← coupledVecChannels_map_UZ (k + 1) ρ hρ μ]
    have hsplitY :
        mutualInfo (C.map fun t => (t.1, t.2.2.1)) =
          mutualInfo (C.map fun t => (t.1, (t.2.2.1 0, Fin.tail t.2.2.1))) :=
      (mutualInfo_map_congr C (fun t => t.1) splitVec.injective (fun _ _ => rfl)).symm
    have hsplitZ :
        mutualInfo (C.map fun t => (t.1, t.2.2.2)) =
          mutualInfo (C.map fun t => (t.1, (t.2.2.2 0, Fin.tail t.2.2.2))) :=
      (mutualInfo_map_congr C (fun t => t.1) splitVec.injective (fun _ _ => rfl)).symm
    have hstep1 :
        mutualInfo (C.map fun t => (t.1, (t.2.2.1 0, Fin.tail t.2.2.1))) ≤
          mutualInfo (C.map fun t => (t.1, (t.2.2.2 0, Fin.tail t.2.2.1))) := by
      have hchainY := mutualInfo_map_eq_add_sum C (fun t => t.1)
        (fun t => (t.2.2.1 0, Fin.tail t.2.2.1)) (fun t => Fin.tail t.2.2.1) Prod.snd (fun _ => rfl)
      have hchainZ := mutualInfo_map_eq_add_sum C (fun t => t.1)
        (fun t => (t.2.2.2 0, Fin.tail t.2.2.1)) (fun t => Fin.tail t.2.2.1) Prod.snd (fun _ => rfl)
      rw [hchainY, hchainZ]
      refine add_le_add_right (Finset.sum_le_sum fun y' _ => ?_) _
      by_cases hy' : (C.map fun t => Fin.tail t.2.2.1) y' = 0
      · simp [hy']
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      let cond := conditionalSnd (C.map fun t => (Fin.tail t.2.2.1, t)) y'
      have hfix : ∀ t ∈ cond.support, Fin.tail t.2.2.1 = y' := fun t ht =>
        eq_of_mem_support_conditionalSnd_map C (fun t => Fin.tail t.2.2.1) hy' ht
      have hLHS : mutualInfo (cond.map fun t => (t.1, (t.2.2.1 0, Fin.tail t.2.2.1))) =
          mutualInfo (cond.map fun t => (t.1, t.2.2.1 0)) :=
        mutualInfo_map_congr cond (fun t => t.1) (e := fun b => (b, y'))
          (fun _ _ h => (Prod.mk.inj h).1) (fun t ht => by rw [hfix t ht])
      have hRHS : mutualInfo (cond.map fun t => (t.1, (t.2.2.2 0, Fin.tail t.2.2.1))) =
          mutualInfo (cond.map fun t => (t.1, t.2.2.2 0)) :=
        mutualInfo_map_congr cond (fun t => t.1) (e := fun z0 => (z0, y'))
          (fun _ _ h => (Prod.mk.inj h).1) (fun t ht => by rw [hfix t ht])
      rw [hLHS, hRHS]
      obtain ⟨hY_law, hZ_law⟩ := cond_vec_Y'_law k ρ hρ μ y' hy'
      rw [hY_law, hZ_law, mutualInfo_erasureBit_eq]
      exact mutualInfo_noisyBit_le _ (ρ 0) (hρ 0)
    have hstep2 :
        mutualInfo (C.map fun t => (t.1, (t.2.2.2 0, Fin.tail t.2.2.1))) ≤
          mutualInfo (C.map fun t => (t.1, (t.2.2.2 0, Fin.tail t.2.2.2))) := by
      have hswap1 :
          mutualInfo (C.map fun t => (t.1, (t.2.2.2 0, Fin.tail t.2.2.1))) =
            mutualInfo (C.map fun t => (t.1, (Fin.tail t.2.2.1, t.2.2.2 0))) :=
        mutualInfo_map_congr C (fun t => t.1) Prod.swap_injective (fun _ _ => rfl)
      have hswap2 :
          mutualInfo (C.map fun t => (t.1, (t.2.2.2 0, Fin.tail t.2.2.2))) =
            mutualInfo (C.map fun t => (t.1, (Fin.tail t.2.2.2, t.2.2.2 0))) :=
        mutualInfo_map_congr C (fun t => t.1) Prod.swap_injective (fun _ _ => rfl)
      rw [hswap1, hswap2]
      have hchainY := mutualInfo_map_eq_add_sum C (fun t => t.1)
        (fun t => (Fin.tail t.2.2.1, t.2.2.2 0)) (fun t => t.2.2.2 0) Prod.snd (fun _ => rfl)
      have hchainZ := mutualInfo_map_eq_add_sum C (fun t => t.1)
        (fun t => (Fin.tail t.2.2.2, t.2.2.2 0)) (fun t => t.2.2.2 0) Prod.snd (fun _ => rfl)
      rw [hchainY, hchainZ]
      refine add_le_add_right (Finset.sum_le_sum fun z0 _ => ?_) _
      by_cases hz0 : (C.map fun t => t.2.2.2 0) z0 = 0
      · simp [hz0]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      let cond := conditionalSnd (C.map fun t => (t.2.2.2 0, t)) z0
      have hfix : ∀ t ∈ cond.support, t.2.2.2 0 = z0 := fun t ht =>
        eq_of_mem_support_conditionalSnd_map C (fun t => t.2.2.2 0) hz0 ht
      have hLHS : mutualInfo (cond.map fun t => (t.1, (Fin.tail t.2.2.1, t.2.2.2 0))) =
          mutualInfo (cond.map fun t => (t.1, Fin.tail t.2.2.1)) :=
        mutualInfo_map_congr cond (fun t => t.1) (e := fun y' => (y', z0))
          (fun _ _ h => (Prod.mk.inj h).1) (fun t ht => by rw [hfix t ht])
      have hRHS : mutualInfo (cond.map fun t => (t.1, (Fin.tail t.2.2.2, t.2.2.2 0))) =
          mutualInfo (cond.map fun t => (t.1, Fin.tail t.2.2.2)) :=
        mutualInfo_map_congr cond (fun t => t.1) (e := fun z' => (z', z0))
          (fun _ _ h => (Prod.mk.inj h).1) (fun t ht => by rw [hfix t ht])
      rw [hLHS, hRHS]
      have hlaw := cond_vec_Z0_law k ρ hρ μ z0 hz0
      let C' := coupledVecChannels k (Fin.tail ρ) (fun i => hρ i.succ)
        (cond.map fun t => (t.1, Fin.tail t.2.1))
      have hmY : cond.map (fun t => (t.1, Fin.tail t.2.2.1)) = C'.map fun q => (q.1, q.2.2.1) := by
        calc cond.map (fun t => (t.1, Fin.tail t.2.2.1))
            = (cond.map fun t => (t.1, Fin.tail t.2.1, Fin.tail t.2.2.1, Fin.tail t.2.2.2)).map
                (fun q => (q.1, q.2.2.1)) := by rw [PMF.map_comp]; rfl
          _ = C'.map fun q => (q.1, q.2.2.1) := by rw [hlaw]
      have hmZ : cond.map (fun t => (t.1, Fin.tail t.2.2.2)) = C'.map fun q => (q.1, q.2.2.2) := by
        calc cond.map (fun t => (t.1, Fin.tail t.2.2.2))
            = (cond.map fun t => (t.1, Fin.tail t.2.1, Fin.tail t.2.2.1, Fin.tail t.2.2.2)).map
                (fun q => (q.1, q.2.2.2)) := by rw [PMF.map_comp]; rfl
          _ = C'.map fun q => (q.1, q.2.2.2) := by rw [hlaw]
      rw [hmY, hmZ]
      change mutualInfo (C'.map fun q => (q.1, q.2.2.1)) ≤
        mutualInfo (C'.map fun q => (q.1, q.2.2.2))
      rw [coupledVecChannels_map_UY k (Fin.tail ρ) (fun i => hρ i.succ),
        coupledVecChannels_map_UZ k (Fin.tail ρ) (fun i => hρ i.succ)]
      exact ih (Fin.tail ρ) (fun i => hρ i.succ) (cond.map fun t => (t.1, Fin.tail t.2.1))
    rw [hsplitY, hsplitZ]
    exact hstep1.trans hstep2

/-- Heterogeneous SDPI for conditional entropy: for any Boolean function `g : (Fin k → Bool) → Bool`
and `ρ : Fin k → [0, 1]`, `H(g(X) | E_{ρ²}(X)) ≤ H(g(X) | N_ρ(X))`. -/
theorem conditionalEntropy_erasureVecChannel_le_noisyVecChannel (k : ℕ) (ρ : Fin k → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) (g : (Fin k → Bool) → Bool)
    (μ : PMF (Fin k → Bool)) :
    let jointZ := μ.bind fun x =>
      (erasureVecChannel k (fun i => (ρ i) ^ 2) (vecSq_mem_unit hρ) x).map (·, g x)
    let jointY := μ.bind fun x => (noisyVecChannel k ρ hρ x).map (·, g x)
    conditionalEntropy jointZ ≤ conditionalEntropy jointY := by
  intro jointZ jointY
  let ν : PMF (Bool × (Fin k → Bool)) := μ.map fun x => (g x, x)
  have hsdpi := mutualInfo_noisyVecChannel_le_erasureVecChannel k ρ hρ ν
  have hswap_Y : (ν.bind fun ux => (noisyVecChannel k ρ hρ ux.2).map (ux.1, ·)).map Prod.swap =
      jointY := by
    dsimp [jointY, ν]; rw [PMF.bind_map, PMF.map_bind]
    exact bind_congr_on_support μ _ _ fun x _ => by simp only [Function.comp_def, PMF.map_comp]; rfl
  have hswap_Z :
      (ν.bind fun ux =>
        (erasureVecChannel k (fun i => (ρ i) ^ 2) (vecSq_mem_unit hρ) ux.2).map
          (ux.1, ·)).map Prod.swap = jointZ := by
    dsimp [jointZ, ν]; rw [PMF.bind_map, PMF.map_bind]
    exact bind_congr_on_support μ _ _ fun x _ => by simp only [Function.comp_def, PMF.map_comp]; rfl
  have hf_Y : jointY.map Prod.snd = μ.map g := by
    have hc : ∀ x, ((noisyVecChannel k ρ hρ x).map (·, g x)).map Prod.snd = PMF.pure (g x) :=
      fun x => by rw [PMF.map_comp]; exact PMF.map_const _ _
    dsimp [jointY]; rw [PMF.map_bind]; simp_rw [hc]; rfl
  have hf_Z : jointZ.map Prod.snd = μ.map g := by
    have hc : ∀ x, ((erasureVecChannel k (fun i => (ρ i) ^ 2) (vecSq_mem_unit hρ) x).map
        (·, g x)).map Prod.snd = PMF.pure (g x) := fun x => by
      rw [PMF.map_comp]; exact PMF.map_const _ _
    dsimp [jointZ]; rw [PMF.map_bind]; simp_rw [hc]; rfl
  have hmut_swap : ∀ {γ : Type} [Finite γ] (m : PMF (Bool × γ)),
      mutualInfo m = mutualInfo (m.map Prod.swap) := fun {γ} _ m => by
    have h1 : m = m.map fun p => (p.1, p.2) := (PMF.map_id m).symm
    nth_rw 1 [h1]
    rw [show m.map Prod.swap = m.map fun p => (p.2, p.1) from rfl, mutualInfo_map,
      mutualInfo_map, show (m.map fun p : Bool × γ => (p.2, p.1)) = m.map Prod.swap
        from rfl, show (m.map fun p : Bool × γ => (p.1, p.2)) = m from PMF.map_id m,
      entropy_map_of_injective m Prod.swap_injective]
    ring
  have hY_eq : mutualInfo (ν.bind fun ux => (noisyVecChannel k ρ hρ ux.2).map (ux.1, ·)) =
      entropy (μ.map g) - conditionalEntropy jointY := by
    rw [hmut_swap, hswap_Y, mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, hf_Y]
  have hZ_eq :
      mutualInfo (ν.bind fun ux =>
        (erasureVecChannel k (fun i => (ρ i) ^ 2) (vecSq_mem_unit hρ) ux.2).map (ux.1, ·)) =
        entropy (μ.map g) - conditionalEntropy jointZ := by
    rw [hmut_swap, hswap_Z, mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, hf_Z]
  rw [hY_eq, hZ_eq] at hsdpi
  linarith

end HeterogeneousSDPI


end Cslib.Probability
