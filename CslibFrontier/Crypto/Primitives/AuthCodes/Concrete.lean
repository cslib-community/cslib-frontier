/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.AuthCodes
public import CslibFrontier.Crypto.Game.Concrete
import Mathlib.Data.Finset.Card

/-!
# Concrete Game-Based Security for Unconditional Authentication Codes

Game-based concrete impersonation (`impersonationGame`) and adaptive substitution
(`substitutionGame`) experiments for the uniform-key unconditional authentication codes in
`CslibFrontier/Crypto/Primitives/AuthCodes.lean`, phrased directly in terms of `Game.SuccWithin`:

* `succWithin_impersonationGame_of_impProb_le`,
  `succWithin_impersonationGame_of_isPairwiseIndependentHash`,
  `succWithin_impersonationGame_affineAuthCode`: concrete `Game.SuccWithin` impersonation upper
  bounds for arbitrary randomized adversaries against general, pairwise-independent Cartesian, and
  affine authentication codes (`|T n|⁻¹`).
* `not_succWithin_impersonationGame_of_exists_ge`,
  `not_succWithin_impersonationGame_cartesian`: point-mass refutations proving that no general
  authentication code beats `|S n| / |M n|` and no Cartesian code beats `|T n|⁻¹`.
* `succWithin_substitutionGame_of_subJointProb_le`,
  `succWithin_substitutionGame_of_isPairwiseIndependentHash`,
  `succWithin_substitutionGame_affineAuthCode`: concrete `Game.SuccWithin` adaptive substitution
  bounds (`|T n|⁻¹`) for arbitrary source distributions and randomized tag-observing adversaries.
* `not_succWithin_substitutionGame_cartesian`: deterministic adaptive refutation proving that no
  Cartesian code with `1 < |S n|` beats substitution error `|T n|⁻¹`.
-/

@[expose] public section

namespace Cslib.Crypto.Primitives.AuthCodes

open Cslib.Probability
open scoped BigOperators ENNReal NNReal

section Impersonation

/-- Concrete impersonation experiment against a family of authentication codes `c`: draw a uniform
key `k ← K n`, sample the adversary's forged message `m ← adv n`, and output whether `m` is valid
under `k`. -/
noncomputable def impersonationGame {S M K : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Fintype (S n)] [∀ n, DecidableEq (M n)]
    (c : ∀ n, AuthCode (S n) (M n) (K n)) (adv : ∀ n, PMF (M n)) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (K n)).bind fun k =>
    (adv n).bind fun m => PMF.pure (decide ((c n).valid k m))

private theorem impProb_eq_sum_uniform {S M K : Type}
    [Fintype K] [Nonempty K] [Fintype S] [DecidableEq M]
    (c : AuthCode S M K) (m : M) :
    ((PMF.uniformOfFintype K).bind fun k => PMF.pure (decide (c.valid k m))) true =
      impProb c m := by
  classical
  rw [PMF.bind_apply, tsum_fintype, impProb, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
  have hsum :
      ∑ k : K, (PMF.uniformOfFintype K) k * (PMF.pure (decide (c.valid k m))) true =
        ((Finset.univ.filter fun k : K => c.valid k m).card : ℝ≥0∞) *
          (Fintype.card K : ℝ≥0∞)⁻¹ := by
    simp only [PMF.uniformOfFintype_apply, PMF.pure_apply, @eq_comm Bool true, decide_eq_true_eq,
      mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simpa only [Set.mem_ofPred_eq] using hsum

private theorem impersonationGame_apply_true {S M K : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Fintype (S n)] [∀ n, DecidableEq (M n)]
    (c : ∀ n, AuthCode (S n) (M n) (K n)) (adv : ∀ n, PMF (M n)) (n : ℕ) :
    (impersonationGame c adv n) true = ∑' m : M n, (adv n) m * impProb (c n) m := by
  have hcomm : impersonationGame c adv n =
      (adv n).bind fun m => (PMF.uniformOfFintype (K n)).bind fun k =>
        PMF.pure (decide ((c n).valid k m)) := by
    unfold impersonationGame
    exact PMF.bind_comm (PMF.uniformOfFintype (K n)) (adv n)
      (fun k m => PMF.pure (decide ((c n).valid k m)))
  rw [hcomm, PMF.bind_apply]
  refine tsum_congr fun m => ?_
  rw [impProb_eq_sum_uniform (c n) m]

/-- Pointwise impersonation success bound at parameter `n` for arbitrary randomized adversaries. -/
theorem succProbability_impersonationGame_le_of_impProb_le {S M K : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Fintype (S n)] [∀ n, DecidableEq (M n)]
    {c : ∀ n, AuthCode (S n) (M n) (K n)} {adv : ∀ n, PMF (M n)} {n : ℕ} {p : ℝ≥0}
    (hp : ∀ m : M n, impProb (c n) m ≤ p) :
    Game.succProbability (impersonationGame c adv n) ≤ p := by
  have htrue : (impersonationGame c adv n) true ≤ p := by
    rw [impersonationGame_apply_true]
    calc ∑' m : M n, (adv n) m * impProb (c n) m
        ≤ ∑' m : M n, (adv n) m * (p : ℝ≥0∞) :=
          tsum_le_tsum fun m => mul_le_mul_right (hp m) _
      _ = (∑' m : M n, (adv n) m) * (p : ℝ≥0∞) := ENNReal.tsum_mul_right
      _ = p := by rw [PMF.tsum_coe, one_mul]
  simpa only [Game.succProbability, ENNReal.toNNReal_coe] using
    ENNReal.toNNReal_mono ENNReal.coe_ne_top htrue

/-- Concrete `Game.SuccWithin` impersonation bound for an authentication code family whenever every
message has impersonation probability at most `ε n r`. -/
theorem succWithin_impersonationGame_of_impProb_le {Resource : Type*} {S M K : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Fintype (S n)] [∀ n, DecidableEq (M n)]
    (c : ∀ n, AuthCode (S n) (M n) (K n))
    (Within : ℕ → Resource → (∀ n, PMF (M n)) → Prop) (ε : ℕ → Resource → ℝ≥0)
    (hp : ∀ n r adv, Within n r adv → ∀ m : M n, impProb (c n) m ≤ ε n r) :
    Game.SuccWithin (impersonationGame c) Within ε :=
  fun n r adv hadv => succProbability_impersonationGame_le_of_impProb_le (hp n r adv hadv)

/-- Any Cartesian code with a pairwise-independent tag family satisfies `Game.SuccWithin`
impersonation security with concrete error `(Fintype.card (T n) : ℝ≥0)⁻¹`. -/
theorem succWithin_impersonationGame_of_isPairwiseIndependentHash {Resource : Type*}
    {S T K : ℕ → Type} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Fintype (S n)]
    [∀ n, DecidableEq (S n)] [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    [∀ n, DecidableEq (T n)]
    (c : ∀ n, CartesianAuthCode (S n) (T n) (K n))
    (hhash : ∀ n, IsPairwiseIndependentHash (c n).tag)
    (Within : ℕ → Resource → (∀ n, PMF (S n × T n)) → Prop) :
    Game.SuccWithin (impersonationGame fun n => (c n).toAuthCode) Within
      (fun n _ => (Fintype.card (T n) : ℝ≥0)⁻¹) := by
  refine succWithin_impersonationGame_of_impProb_le (fun n => (c n).toAuthCode) Within _ ?_
  intro n _ _ _ ⟨s, t⟩
  rw [impProb_of_isPairwiseIndependentHash (c n) (hhash n) s t,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]

/-- Concrete `Game.SuccWithin` impersonation bound `(Fintype.card (F n) : ℝ≥0)⁻¹` for
`affineAuthCode`. -/
theorem succWithin_impersonationGame_affineAuthCode {Resource : Type*} (F : ℕ → Type)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (Within : ℕ → Resource → (∀ n, PMF (F n × F n)) → Prop) :
    Game.SuccWithin (impersonationGame fun n => (affineAuthCode (F n)).toAuthCode) Within
      (fun n _ => (Fintype.card (F n) : ℝ≥0)⁻¹) :=
  succWithin_impersonationGame_of_isPairwiseIndependentHash
    (fun n => affineAuthCode (F n)) (fun n => isPairwiseIndependentHash_affineAuthCode (F n))
    Within

/-- General impersonation refutation: if `Within` permits point-mass forgeries at `(n, r₀)` and
`ε n r₀ < |S n| / |M n|`, then `Game.SuccWithin` fails. -/
theorem not_succWithin_impersonationGame_of_exists_ge {Resource : Type*} {S M K : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Fintype (S n)]
    [∀ n, Fintype (M n)] [∀ n, Nonempty (M n)] [∀ n, DecidableEq (M n)]
    (c : ∀ n, AuthCode (S n) (M n) (K n))
    (Within : ℕ → Resource → (∀ n, PMF (M n)) → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r₀ : Resource}
    (hWithin : ∀ f : ∀ m, M m, Within n r₀ (fun m => PMF.pure (f m)))
    (hε : ε n r₀ < (Fintype.card (S n) : ℝ≥0) / (Fintype.card (M n) : ℝ≥0)) :
    ¬ Game.SuccWithin (impersonationGame c) Within ε := by
  classical
  obtain ⟨mBad, hmBad⟩ := exists_impProb_ge (c n)
  let adv : ∀ m, PMF (M m) := fun m =>
    PMF.pure (if hm : m = n then hm ▸ mBad else Classical.arbitrary (M m))
  have hadv : Within n r₀ adv :=
    hWithin fun m => if hm : m = n then hm ▸ mBad else Classical.arbitrary (M m)
  intro hsucc
  have hbound : Game.succProbability (impersonationGame c adv n) ≤ ε n r₀ :=
    hsucc n r₀ adv hadv
  have himp : (Fintype.card (S n) : ℝ≥0) / (Fintype.card (M n) : ℝ≥0) ≤
      Game.succProbability (impersonationGame c adv n) := by
    have htrue : (((Fintype.card (S n) : ℝ≥0) / (Fintype.card (M n) : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ≤
        (impersonationGame c adv n) true := by
      rw [impersonationGame_apply_true, tsum_eq_single mBad]
      · simp only [adv, dite_true, PMF.pure_apply, ite_true, one_mul]
        simpa only [div_eq_mul_inv, ENNReal.coe_mul,
          ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
          ENNReal.coe_natCast] using hmBad
      · intro m hm
        have hzero : (adv n) m = 0 := by
          simp only [adv, dite_true, PMF.pure_apply, hm, ↓reduceIte]
        rw [hzero, zero_mul]
    have hne : (impersonationGame c adv n) true ≠ ⊤ := PMF.apply_ne_top _ true
    simpa only [Game.succProbability, ENNReal.toNNReal_coe] using
      ENNReal.toNNReal_mono hne htrue
  exact not_lt_of_ge (himp.trans hbound) hε

/-- Cartesian impersonation refutation: if `Within` permits point-mass forgeries at `(n, r₀)` and
`ε n r₀ < |T n|⁻¹`, then no Cartesian authentication code achieves `Game.SuccWithin`. -/
theorem not_succWithin_impersonationGame_cartesian {Resource : Type*} {S T K : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    [∀ n, DecidableEq (S n)] [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    [∀ n, DecidableEq (T n)]
    (c : ∀ n, CartesianAuthCode (S n) (T n) (K n))
    (Within : ℕ → Resource → (∀ n, PMF (S n × T n)) → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r₀ : Resource}
    (hWithin : ∀ f : ∀ m, S m × T m, Within n r₀ (fun m => PMF.pure (f m)))
    (hε : ε n r₀ < (Fintype.card (T n) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (impersonationGame fun n => (c n).toAuthCode) Within ε := by
  classical
  let s₀ : S n := Classical.arbitrary (S n)
  obtain ⟨tBad, htBad⟩ := (c n).exists_impProb_ge s₀
  let adv : ∀ m, PMF (S m × T m) := fun m =>
    PMF.pure (if hm : m = n then hm ▸ (s₀, tBad) else Classical.arbitrary (S m × T m))
  have hadv : Within n r₀ adv :=
    hWithin fun m => if hm : m = n then hm ▸ (s₀, tBad) else Classical.arbitrary (S m × T m)
  intro hsucc
  have hbound : Game.succProbability (impersonationGame (fun n => (c n).toAuthCode) adv n) ≤
      ε n r₀ := hsucc n r₀ adv hadv
  have himp : (Fintype.card (T n) : ℝ≥0)⁻¹ ≤
      Game.succProbability (impersonationGame (fun n => (c n).toAuthCode) adv n) := by
    have htrue : (((Fintype.card (T n) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
        (impersonationGame (fun n => (c n).toAuthCode) adv n) true := by
      rw [impersonationGame_apply_true, tsum_eq_single (s₀, tBad)]
      · simp only [adv, dite_true, PMF.pure_apply, ite_true, one_mul]
        simpa only [ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
          ENNReal.coe_natCast] using htBad
      · intro m hm
        have hzero : (adv n) m = 0 := by
          simp only [adv, dite_true, PMF.pure_apply, hm, ↓reduceIte]
        rw [hzero, zero_mul]
    have hne : (impersonationGame (fun n => (c n).toAuthCode) adv n) true ≠ ⊤ :=
      PMF.apply_ne_top _ true
    simpa only [Game.succProbability, ENNReal.toNNReal_coe] using
      ENNReal.toNNReal_mono hne htrue
  exact not_lt_of_ge (himp.trans hbound) hε

end Impersonation

section Substitution

/-- Concrete adaptive substitution experiment against a Cartesian authentication code family `c`:
sample a source message `s ← msgDist n` and a uniform key `k ← K n`, show `(s, (c n).tag k s)`
to the adversary `adv n`, and accept if `adv n` outputs `(s', t')` with `s' ≠ s` and
`(c n).tag k s' = t'`. -/
noncomputable def substitutionGame {S T K : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (S n)] [∀ n, DecidableEq (T n)]
    (c : ∀ n, CartesianAuthCode (S n) (T n) (K n)) (msgDist : ∀ n, PMF (S n))
    (adv : ∀ n, S n × T n → PMF (S n × T n)) (n : ℕ) : Game :=
  (msgDist n).bind fun s =>
    (PMF.uniformOfFintype (K n)).bind fun k =>
      (adv n (s, (c n).tag k s)).bind fun forgery =>
        PMF.pure (decide (forgery.1 ≠ s ∧ (c n).tag k forgery.1 = forgery.2))

private theorem subJointProb_cartesian_eq {S T K : Type}
    [Fintype K] [Nonempty K] [DecidableEq T]
    (c : CartesianAuthCode S T K) (s : S) (t : T) (forgery : S × T) :
    subJointProb c.toAuthCode (s, t) forgery =
      ((Finset.univ.filter fun k : K => c.tag k s = t ∧ c.tag k forgery.1 = forgery.2).card :
          ℝ≥0∞) *
        (Fintype.card K : ℝ≥0∞)⁻¹ := by
  classical
  have hfilt : Finset.univ.filter (fun k : K => c.toAuthCode.valid k (s, t) ∧
      c.toAuthCode.valid k forgery) =
      Finset.univ.filter fun k : K => c.tag k s = t ∧ c.tag k forgery.1 = forgery.2 := by
    ext k
    rcases forgery with ⟨s', t'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, c.valid_iff]
  rw [subJointProb, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
  simp only [Set.mem_ofPred_eq, hfilt]

private theorem substitutionGiven_apply_true {S T K : Type}
    [Fintype K] [Nonempty K] [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (c : CartesianAuthCode S T K) (adv : S × T → PMF (S × T)) (s : S) :
    ((PMF.uniformOfFintype K).bind fun k =>
        (adv (s, c.tag k s)).bind fun forgery =>
          PMF.pure (decide (forgery.1 ≠ s ∧ c.tag k forgery.1 = forgery.2))) true =
      ∑ t : T, ∑ forgery : S × T, adv (s, t) forgery *
        (if forgery.1 ≠ s then subJointProb c.toAuthCode (s, t) forgery else 0) := by
  rw [PMF.bind_apply, tsum_fintype]
  have hfiber :
      ∑ k : K, (PMF.uniformOfFintype K) k *
          ((adv (s, c.tag k s)).bind fun forgery =>
            PMF.pure (decide (forgery.1 ≠ s ∧ c.tag k forgery.1 = forgery.2))) true =
        ∑ t : T, ∑ k ∈ Finset.univ.filter (fun k : K => c.tag k s = t),
          (PMF.uniformOfFintype K) k *
            ((adv (s, t)).bind fun forgery =>
              PMF.pure (decide (forgery.1 ≠ s ∧ c.tag k forgery.1 = forgery.2))) true := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset T))
      (fun _ _ => Finset.mem_univ _) (g := fun k => c.tag k s)]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k hk => ?_
    rw [(Finset.mem_filter.mp hk).2]
  rw [hfiber]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hinner :
      ∑ k ∈ Finset.univ.filter (fun k : K => c.tag k s = t),
          (PMF.uniformOfFintype K) k *
            ((adv (s, t)).bind fun forgery =>
              PMF.pure (decide (forgery.1 ≠ s ∧ c.tag k forgery.1 = forgery.2))) true =
        ∑ k ∈ Finset.univ.filter (fun k : K => c.tag k s = t), ∑ forgery : S × T,
          adv (s, t) forgery * ((PMF.uniformOfFintype K) k *
            (PMF.pure (decide (forgery.1 ≠ s ∧ c.tag k forgery.1 = forgery.2))) true) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PMF.bind_apply, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun forgery _ => ?_
    rw [mul_left_comm]
  rw [hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun forgery _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  by_cases hs : forgery.1 = s
  · simp only [hs, ne_eq, not_true_eq_false, false_and, PMF.pure_apply, decide_false,
      reduceCtorEq, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  · simp only [ne_eq, hs, not_false_eq_true, true_and, ↓reduceIte, subJointProb_cartesian_eq,
      PMF.uniformOfFintype_apply, PMF.pure_apply, @eq_comm Bool true, decide_eq_true_eq,
      mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]

private theorem substitutionGame_apply_true {S T K : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (c : ∀ n, CartesianAuthCode (S n) (T n) (K n)) (msgDist : ∀ n, PMF (S n))
    (adv : ∀ n, S n × T n → PMF (S n × T n)) (n : ℕ) :
    (substitutionGame c msgDist adv n) true =
      ∑ s : S n, (msgDist n) s *
        ∑ t : T n, ∑ forgery : S n × T n, adv n (s, t) forgery *
          (if forgery.1 ≠ s then subJointProb (c n).toAuthCode (s, t) forgery else 0) := by
  rw [substitutionGame, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [substitutionGiven_apply_true (c n) (adv n) s]

/-- Pointwise adaptive substitution bound at parameter `n` from a uniform `subJointProb` bound on
distinct source pairs `s' ≠ s`. -/
theorem succProbability_substitutionGame_le_of_subJointProb_le {S T K : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Finite (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    {c : ∀ n, CartesianAuthCode (S n) (T n) (K n)} {msgDist : ∀ n, PMF (S n)}
    {adv : ∀ n, S n × T n → PMF (S n × T n)} {n : ℕ} {p : ℝ≥0}
    (hp : ∀ s : S n, ∀ t : T n, ∀ s' t', s' ≠ s →
      subJointProb (c n).toAuthCode (s, t) (s', t') ≤ p) :
    Game.succProbability (substitutionGame c msgDist adv n) ≤ Fintype.card (T n) * p := by
  have : ∀ m, Fintype (S m) := fun m => Fintype.ofFinite (S m)
  have hrow : ∀ s : S n, ∀ t : T n,
      (∑ forgery : S n × T n, adv n (s, t) forgery *
        (if forgery.1 ≠ s then subJointProb (c n).toAuthCode (s, t) forgery else 0)) ≤ p := by
    intro s t
    have htsumF : (∑ forgery : S n × T n, adv n (s, t) forgery) = 1 := by
      rw [← PMF.tsum_coe (adv n (s, t)), tsum_fintype]
    calc ∑ forgery : S n × T n, adv n (s, t) forgery *
            (if forgery.1 ≠ s then subJointProb (c n).toAuthCode (s, t) forgery else 0)
        ≤ ∑ forgery : S n × T n, adv n (s, t) forgery * (p : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun forgery _ => mul_le_mul_right ?_ _
          split_ifs with hs
          · exact hp s t forgery.1 forgery.2 hs
          · exact zero_le
      _ = (∑ forgery : S n × T n, adv n (s, t) forgery) * (p : ℝ≥0∞) := by
          rw [← Finset.sum_mul]
      _ = p := by rw [htsumF, one_mul]
  have hsumS : (∑ s : S n, (msgDist n) s) = 1 := by
    rw [← PMF.tsum_coe (msgDist n), tsum_fintype]
  have htrue : (substitutionGame c msgDist adv n) true ≤
      ((Fintype.card (T n) * p : ℝ≥0) : ℝ≥0∞) := by
    rw [substitutionGame_apply_true]
    calc ∑ s : S n, (msgDist n) s *
            ∑ t : T n, ∑ forgery : S n × T n, adv n (s, t) forgery *
              (if forgery.1 ≠ s then subJointProb (c n).toAuthCode (s, t) forgery else 0)
        ≤ ∑ s : S n, (msgDist n) s * ((Fintype.card (T n) : ℝ≥0∞) * p) := by
          refine Finset.sum_le_sum fun s _ => mul_le_mul_right ?_ _
          calc ∑ t : T n, ∑ forgery : S n × T n, adv n (s, t) forgery *
                (if forgery.1 ≠ s then subJointProb (c n).toAuthCode (s, t) forgery else 0)
              ≤ ∑ _t : T n, (p : ℝ≥0∞) := Finset.sum_le_sum fun t _ => hrow s t
            _ = (Fintype.card (T n) : ℝ≥0∞) * p := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (∑ s : S n, (msgDist n) s) * ((Fintype.card (T n) : ℝ≥0∞) * p) := by
          rw [← Finset.sum_mul]
      _ = ((Fintype.card (T n) * p : ℝ≥0) : ℝ≥0∞) := by
          rw [hsumS, one_mul, ENNReal.coe_mul, ENNReal.coe_natCast]
  simpa only [Game.succProbability, ENNReal.toNNReal_coe] using
    ENNReal.toNNReal_mono ENNReal.coe_ne_top htrue

/-- Concrete `Game.SuccWithin` adaptive substitution bound from a `subJointProb` upper bound. -/
theorem succWithin_substitutionGame_of_subJointProb_le {Resource : Type*} {S T K : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Finite (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (c : ∀ n, CartesianAuthCode (S n) (T n) (K n)) (msgDist : ∀ n, PMF (S n))
    (Within : ℕ → Resource → (∀ n, S n × T n → PMF (S n × T n)) → Prop)
    (p : ℕ → Resource → ℝ≥0)
    (hp : ∀ n r adv, Within n r adv →
      ∀ s : S n, ∀ t : T n, ∀ s' t', s' ≠ s →
        subJointProb (c n).toAuthCode (s, t) (s', t') ≤ p n r) :
    Game.SuccWithin (substitutionGame c msgDist) Within (fun n r => Fintype.card (T n) * p n r) :=
  fun n r adv hadv => succProbability_substitutionGame_le_of_subJointProb_le (hp n r adv hadv)

/-- Any Cartesian code with a pairwise-independent tag family satisfies `Game.SuccWithin`
adaptive substitution security with error `(Fintype.card (T n) : ℝ≥0)⁻¹` for every `msgDist`. -/
theorem succWithin_substitutionGame_of_isPairwiseIndependentHash {Resource : Type*}
    {S T K : ℕ → Type} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Finite (S n)]
    [∀ n, DecidableEq (S n)] [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)]
    [∀ n, DecidableEq (T n)]
    (c : ∀ n, CartesianAuthCode (S n) (T n) (K n))
    (hhash : ∀ n, IsPairwiseIndependentHash (c n).tag)
    (msgDist : ∀ n, PMF (S n))
    (Within : ℕ → Resource → (∀ n, S n × T n → PMF (S n × T n)) → Prop) :
    Game.SuccWithin (substitutionGame c msgDist) Within
      (fun n _ => (Fintype.card (T n) : ℝ≥0)⁻¹) := by
  have : ∀ m, Fintype (S m) := fun m => Fintype.ofFinite (S m)
  have hsub : Game.SuccWithin (substitutionGame c msgDist) Within
      (fun n _ => Fintype.card (T n) *
        ((Fintype.card (T n) : ℝ≥0)⁻¹ * (Fintype.card (T n) : ℝ≥0)⁻¹)) := by
    refine succWithin_substitutionGame_of_subJointProb_le c msgDist Within _ ?_
    intro n _ _ _ s t s' t' hne
    have hm := CartesianAuthCode.consistentKeys_nonempty (c n) (hhash n) s t
    rw [← subCondProb_mul_impProb (c n).toAuthCode (s, t) (s', t') hm,
      subCondProb_of_isPairwiseIndependentHash (c n) (hhash n) hne.symm t t' hm,
      impProb_of_isPairwiseIndependentHash (c n) (hhash n) s t,
      ENNReal.coe_mul, ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
      ENNReal.coe_natCast]
  intro n r adv hadv
  have hcard : (Fintype.card (T n) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa only [← mul_assoc, mul_inv_cancel₀ hcard, one_mul] using hsub n r adv hadv

/-- Concrete `Game.SuccWithin` adaptive substitution bound `(Fintype.card (F n) : ℝ≥0)⁻¹` for
`affineAuthCode` and any message distribution `msgDist`. -/
theorem succWithin_substitutionGame_affineAuthCode {Resource : Type*} (F : ℕ → Type)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (msgDist : ∀ n, PMF (F n))
    (Within : ℕ → Resource → (∀ n, F n × F n → PMF (F n × F n)) → Prop) :
    Game.SuccWithin (substitutionGame (fun n => affineAuthCode (F n)) msgDist) Within
      (fun n _ => (Fintype.card (F n) : ℝ≥0)⁻¹) :=
  succWithin_substitutionGame_of_isPairwiseIndependentHash
    (fun n => affineAuthCode (F n)) (fun n => isPairwiseIndependentHash_affineAuthCode (F n))
    msgDist Within

private theorem cartesian_subJointProb_ge_of_exists {S T K : Type}
    [Fintype K] [Nonempty K] [Fintype S] [DecidableEq S] [Fintype T] [Nonempty T] [DecidableEq T]
    (c : CartesianAuthCode S T K) (hS : 1 < Fintype.card S) (s : S) (t : T) :
    let s' := Classical.choose (@exists_ne S (Fintype.one_lt_card_iff_nontrivial.mp hS) s)
    let t' := if hm : (c.toAuthCode.consistentKeys (s, t)).Nonempty then
      Classical.choose (c.exists_subCondProb_ge s s' t hm) else Classical.arbitrary T
    s' ≠ s ∧ (Fintype.card T : ℝ≥0∞)⁻¹ * impProb c.toAuthCode (s, t) ≤
      subJointProb c.toAuthCode (s, t) (s', t') := by
  intro s' t'
  refine ⟨Classical.choose_spec (@exists_ne S (Fintype.one_lt_card_iff_nontrivial.mp hS) s), ?_⟩
  by_cases hm : (c.toAuthCode.consistentKeys (s, t)).Nonempty
  · have ht' : (Fintype.card T : ℝ≥0∞)⁻¹ ≤ subCondProb c.toAuthCode (s, t) (s', t') hm := by
      simpa only [t', hm, ↓reduceDIte] using
        Classical.choose_spec (c.exists_subCondProb_ge s s' t hm)
    rw [← subCondProb_mul_impProb c.toAuthCode (s, t) (s', t') hm]
    exact mul_le_mul_left ht' _
  · have hzero : impProb c.toAuthCode (s, t) = 0 := by
      have hcard : (c.toAuthCode.consistentKeys (s, t)).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hm)
      rw [impProb, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
      have hfilt : Finset.univ.filter (fun k : K => c.toAuthCode.valid k (s, t)) =
          c.toAuthCode.consistentKeys (s, t) := rfl
      simp only [Set.mem_ofPred_eq, hfilt, hcard, Nat.cast_zero, zero_mul]
    rw [hzero, mul_zero]
    exact zero_le

/-- Adaptive substitution refutation: for any Cartesian code with `1 < |S n|` and any source
distribution `msgDist`, if `Within` admits deterministic strategies at `(n, r₀)` and
`ε n r₀ < |T n|⁻¹`, then `Game.SuccWithin` fails. -/
theorem not_succWithin_substitutionGame_cartesian {Resource : Type*} {S T K : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, Fintype (T n)] [∀ n, Nonempty (T n)] [∀ n, DecidableEq (T n)]
    (c : ∀ n, CartesianAuthCode (S n) (T n) (K n)) (msgDist : ∀ n, PMF (S n))
    (Within : ℕ → Resource → (∀ n, S n × T n → PMF (S n × T n)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} {r₀ : Resource} (hS : 1 < Fintype.card (S n))
    (hWithin : ∀ f : ∀ m, S m × T m → S m × T m, Within n r₀ (fun m p => PMF.pure (f m p)))
    (hε : ε n r₀ < (Fintype.card (T n) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (substitutionGame c msgDist) Within ε := by
  classical
  let fAtk : ∀ m, S m × T m → S m × T m := fun m p =>
    if hm : m = n then
      let s := (hm ▸ p).1
      let t := (hm ▸ p).2
      let s' := Classical.choose (@exists_ne (S n) (Fintype.one_lt_card_iff_nontrivial.mp hS) s)
      let t' := if hc : ((c n).toAuthCode.consistentKeys (s, t)).Nonempty then
        Classical.choose ((c n).exists_subCondProb_ge s s' t hc) else Classical.arbitrary (T n)
      hm.symm ▸ (s', t')
    else p
  let adv : ∀ m, S m × T m → PMF (S m × T m) := fun m p => PMF.pure (fAtk m p)
  intro hsucc
  have hbound : Game.succProbability (substitutionGame c msgDist adv n) ≤ ε n r₀ :=
    hsucc n r₀ adv (hWithin fAtk)
  have hsuccGe : (Fintype.card (T n) : ℝ≥0)⁻¹ ≤
      Game.succProbability (substitutionGame c msgDist adv n) := by
    have hsum1 : (∑ s : S n, (msgDist n) s) = 1 := by
      rw [← PMF.tsum_coe (msgDist n), tsum_fintype]
    have htrue : (((Fintype.card (T n) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
        (substitutionGame c msgDist adv n) true := by
      rw [substitutionGame_apply_true]
      calc (((Fintype.card (T n) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)
          = (∑ s : S n, (msgDist n) s) * (Fintype.card (T n) : ℝ≥0∞)⁻¹ := by
            rw [hsum1, one_mul,
              ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]
        _ = ∑ s : S n, (msgDist n) s *
              ∑ t : T n, (Fintype.card (T n) : ℝ≥0∞)⁻¹ * impProb (c n).toAuthCode (s, t) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [← Finset.mul_sum, (c n).sum_impProb s, mul_one]
        _ ≤ ∑ s : S n, (msgDist n) s * ∑ t : T n, ∑ forgery : S n × T n,
              adv n (s, t) forgery *
                (if forgery.1 ≠ s then subJointProb (c n).toAuthCode (s, t) forgery else 0) := by
            refine Finset.sum_le_sum fun s _ => mul_le_mul_right (Finset.sum_le_sum fun t _ => ?_) _
            have hge := cartesian_subJointProb_ge_of_exists (c n) hS s t
            let g := fAtk n (s, t)
            have hsingle : (∑ forgery : S n × T n, adv n (s, t) forgery *
                  (if forgery.1 ≠ s then subJointProb (c n).toAuthCode (s, t) forgery else 0)) =
                if g.1 ≠ s then subJointProb (c n).toAuthCode (s, t) g else 0 := by
              rw [Finset.sum_eq_single g]
              · simp only [adv, g, PMF.pure_apply, ↓reduceIte, one_mul]
              · intro forgery _ hne
                have hzero : (adv n (s, t)) forgery = 0 := by
                  change (PMF.pure g) forgery = 0
                  rw [PMF.pure_apply]
                  split_ifs with h
                  · exact absurd h hne
                  · rfl
                rw [hzero, zero_mul]
              · intro hg
                exact absurd (Finset.mem_univ g) hg
            rw [hsingle]
            have hsne : (fAtk n (s, t)).1 ≠ s := by
              simpa only [fAtk, dite_true] using hge.1
            rw [ite_eq_left_iff.mpr fun h => absurd hsne h]
            simpa only [g, fAtk, dite_true] using hge.2
    have hne : (substitutionGame c msgDist adv n) true ≠ ⊤ := PMF.apply_ne_top _ true
    simpa only [Game.succProbability, ENNReal.toNNReal_coe] using
      ENNReal.toNNReal_mono hne htrue
  exact not_lt_of_ge (hsuccGe.trans hbound) hε

end Substitution

end Cslib.Crypto.Primitives.AuthCodes
