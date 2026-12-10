/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.PIR.Basic
public import CslibFrontier.Crypto.Protocols.PIR.Indexed
public import CslibFrontier.Crypto.Protocols.PIR.Statistical
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Languages.Probabilistic.Semantics
import CslibFrontier.Probability.PMF.Map
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shared PIR Bridge and Bound Plumbing

This internal support module provides small shared lemmas used across the PIR lower bounds and
their canonical `PIR.IndexedScheme` / `PIR.Scheme` bridges (`TwoServerQuantum`,
`TwoServerQuantumBridge`, `TwoServer`, `TwoServerBridge`, `ThreeServer`, `ThreeServerBridge`).

## Main results

* `Cslib.Crypto.Protocols.PIR.logb_card_le_of_card_le`:
  `log₂ |A| ≤ a` from `Nonempty A` and `|A| ≤ 2 ^ a`.
* `Cslib.Crypto.Protocols.PIR.support_ncard_le_pow_clog`:
  `|supp(π)| ≤ 2 ^ clog 2 |Q|` for any `PMF Q`.
* `Cslib.Crypto.Protocols.PIR.entropy_le_of_support_ncard_le`:
  `H(π) ≤ t` from `|supp(π)| ≤ 2 ^ t`.
* `Cslib.Crypto.Protocols.PIR.binEntropy_half_div_log_two`: `h₂(1/2) / ln 2 = 1`.
-/

public section

namespace Cslib.Crypto.Protocols.PIR

open Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

section SharedHelpers

theorem logb_card_le_of_card_le {A : Type*} [Fintype A] (hA_ne : Nonempty A)
    {a : ℕ} (hA : Fintype.card A ≤ 2 ^ a) :
    Real.logb 2 (Fintype.card A) ≤ (a : ℝ) := by
  have h1 := Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr Fintype.card_pos)
    (show (Fintype.card A : ℝ) ≤ (2 : ℝ) ^ a from by exact_mod_cast hA)
  rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h1

theorem support_ncard_le_pow_clog {Q : Type*} [Fintype Q] (π : PMF Q) :
    π.support.ncard ≤ 2 ^ Nat.clog 2 (Fintype.card Q) := by
  classical
  let S : Finset Q := π.support.toFinite.toFinset
  have hS : (S : Set Q) = π.support := Set.Finite.coe_toFinset _
  have heq : S.card = π.support.ncard := (Set.ncard_coe_finset S).symm.trans (congrArg Set.ncard hS)
  exact (heq ▸ Finset.card_le_univ S).trans (Nat.le_pow_clog (by decide) (Fintype.card Q))

theorem support_filter_card_le {Q : Type*} [Fintype Q] (π : PMF Q) {t : ℕ}
    (hQ : π.support.ncard ≤ 2 ^ t) :
    (Finset.univ.filter fun q => π q ≠ 0).card ≤ 2 ^ t := by
  classical
  let Q' : Finset Q := Finset.univ.filter fun q => π q ≠ 0
  have hsupp : π.support = (Q' : Set Q) := by ext q; simp [Q', PMF.mem_support_iff]
  rwa [← Set.ncard_coe_finset Q', ← hsupp]

theorem entropy_le_of_support_ncard_le {Q : Type*} [Finite Q] (π : PMF Q) {t : ℕ}
    (hQ : π.support.ncard ≤ 2 ^ t) : entropy π ≤ (t : ℝ) := by
  classical
  let _ := Fintype.ofFinite Q
  obtain ⟨q₀, hq₀⟩ := π.support_nonempty
  let S : Finset Q := Finset.univ.filter fun q => π q ≠ 0
  have hS : ∀ q, q ∈ S ↔ q ∈ π.support := fun q => by simp [S, PMF.mem_support_iff]
  let f : Q → ↥S := fun q => if h : q ∈ S then ⟨q, h⟩ else ⟨q₀, (hS q₀).mpr hq₀⟩
  have hf_inj : Set.InjOn f π.support := fun a ha b hb hab => by
    have ha' : a ∈ S := (hS a).mpr ha
    have hb' : b ∈ S := (hS b).mpr hb
    dsimp only [f] at hab
    rw [dite_eq_left ha', dite_eq_left hb'] at hab
    exact congrArg Subtype.val hab
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨q₀, (hS q₀).mpr hq₀⟩
  have hS_le : S.card ≤ 2 ^ t := by
    have hsupp : (S : Set Q) = π.support := by ext q; exact hS q
    rwa [← Set.ncard_coe_finset S, hsupp]
  have hent_le : entropy (π.map f) ≤ Real.logb 2 S.card := by
    simpa only [Fintype.card_coe] using entropy_le_log_card (π.map f)
  have hlog_le : Real.logb 2 S.card ≤ (t : ℝ) := by
    have h := Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr hS_pos)
      (show (S.card : ℝ) ≤ (2 : ℝ) ^ t from by exact_mod_cast hS_le)
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h
  rw [← entropy_map_of_injOn π hf_inj]
  exact hent_le.trans hlog_le

theorem binEntropy_half_div_log_two : Real.binEntropy (1 / 2 : ℝ) / Real.log 2 = 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have heq : Real.binEntropy (1 / 2 : ℝ) = Real.log 2 := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
    rw [show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, one_div, Real.log_inv]
    ring
  rw [heq, div_self hlog2_pos.ne']

theorem scheme_toIndexed_serverQuery_closeTo {ι S R Q A : Type}
    (P : Scheme ι S R Q A) (s : S) (i₀ : ι) {δ : ℝ} (hpriv : P.IsStatPrivateAt i₀ δ) :
    ∀ i, CloseTo (ProbComp.eval (P.toIndexed.serverQuery s i))
      (ProbComp.eval (P.serverQuery s i₀)) (ENNReal.ofReal δ) := fun i => by
  rw [IndexedScheme.eval_serverQuery, Scheme.query_toIndexed, ← Scheme.eval_serverQuery]
  exact hpriv s i

end SharedHelpers

end Cslib.Crypto.Protocols.PIR
