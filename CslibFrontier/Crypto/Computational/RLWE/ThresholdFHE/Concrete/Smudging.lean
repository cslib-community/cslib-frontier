/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Smudging
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Sharing
public import CslibFrontier.Probability.IID.Fintype

import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete Smudging, Multi-Ciphertext Composition, and Tightness for Threshold RLWE FHE

Provides concrete `ℝ≥0` smudging bounds (`smudgingError`), exact `< 1` regime criteria,
single-ciphertext and shared-key `Q`-ciphertext `CloseTo` / `Game.advantage` bridges for additive
and replicated secret sharing, tail-bounded noise-law smudging, 1D exact tightness, and `B_sm = 0`
exact `Game.advantage = 1` sharpness witnesses.

## Main Definitions & Results

* `Cslib.Crypto.RLWE.ThresholdFHE.smudgingError`: concrete `ℝ≥0` polynomial smudging error
  `(d * B_e) / (2 * B_sm + 1)` with exact `< 1` criteria (`smudgingError_lt_one_iff`,
  `mul_smudgingError_lt_one_iff`).
* `Cslib.Crypto.RLWE.ThresholdFHE.additive_closeTo`,
  `Cslib.Crypto.RLWE.ThresholdFHE.replicated_closeTo`,
  `Cslib.Crypto.RLWE.ThresholdFHE.multiAdditive_closeTo`,
  `Cslib.Crypto.RLWE.ThresholdFHE.multiReplicated_closeTo`: single- and `Q`-ciphertext shared-key
  simulation bounds for additive and general monotone replicated secret sharing.
* `Cslib.Crypto.RLWE.ThresholdFHE.polySmudging_advantage_eq_of_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.polySmudging_advantage_eq_one_of_ge`,
  `Cslib.Crypto.RLWE.ThresholdFHE.multiAdditive_zeroSmudging_advantage_eq_one`,
  `Cslib.Crypto.RLWE.ThresholdFHE.multiReplicated_zeroSmudging_advantage_eq_one`: exact tightness
  and `advantage = 1` breaks.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Section 1: Concrete `ℝ≥0` Smudging Bounds, Multi-Ciphertext Composition, and Tightness -/

/-- Concrete `ℝ≥0` polynomial noise-smudging error `(d * B_e) / (2 * B_sm + 1)`. -/
@[expose] noncomputable def smudgingError (d B_e B_sm : ℕ) : ℝ≥0 :=
  ((d * B_e : ℕ) : ℝ≥0) / ((2 * B_sm + 1 : ℕ) : ℝ≥0)

/-- Real-valued form of `smudgingError d B_e B_sm`. -/
theorem coe_smudgingError (d B_e B_sm : ℕ) :
    (smudgingError d B_e B_sm : ℝ) = ((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1) := by
  simp only [smudgingError, NNReal.coe_div, NNReal.coe_natCast]
  push_cast
  rfl

/-- Exact `< 1` regime criterion for single-ciphertext polynomial smudging. -/
theorem smudgingError_lt_one_iff (d B_e B_sm : ℕ) :
    smudgingError d B_e B_sm < 1 ↔ d * B_e < 2 * B_sm + 1 := by
  have hden : (0 : ℝ≥0) < ((2 * B_sm + 1 : ℕ) : ℝ≥0) := by positivity
  rw [smudgingError, div_lt_one hden, Nat.cast_lt]

/-- Exact `< 1` regime criterion for `Q`-ciphertext smudging composition `Q * smudgingError`. -/
theorem mul_smudgingError_lt_one_iff (Q d B_e B_sm : ℕ) :
    (Q : ℝ≥0) * smudgingError d B_e B_sm < 1 ↔ Q * (d * B_e) < 2 * B_sm + 1 := by
  have hden : (0 : ℝ≥0) < ((2 * B_sm + 1 : ℕ) : ℝ≥0) := by positivity
  rw [smudgingError, ← mul_div_assoc, div_lt_one hden, ← Nat.cast_mul, Nat.cast_lt]

private theorem closeTo_smudgingError_of_dist_le {α : Type} [Fintype α] {μ ν : PMF α}
    {d B_e B_sm : ℕ} (h : dist μ ν ≤ ((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1)) :
    CloseTo μ ν (smudgingError d B_e B_sm) := by
  have hreal : dist μ ν ≤ (smudgingError d B_e B_sm : ℝ) :=
    h.trans_eq (coe_smudgingError _ _ _).symm
  exact closeTo_of_dist_le hreal

/-- Concrete `ℝ≥0` `CloseTo` simulation bound for additive `n`-of-`n` partial decryption. -/
theorem additive_closeTo {d q n B_e B_sm : ℕ} [NeZero q]
    (scale : ℤ) (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (target_pub : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d)
    (hphase : ct.phase s = target_pub + castPoly (scale • e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    CloseTo (additiveReal scale B_sm s ct C) (additiveSim scale B_sm ct target_pub C hC)
      (smudgingError d B_e B_sm) :=
  closeTo_smudgingError_of_dist_le
    (partialDecrypt_sim_dist_le scale s ct target_pub e hphase he C hC)

/-- Concrete `ℝ≥0` `CloseTo` simulation bound for additive `n`-of-`n` threshold BFV decryption. -/
theorem bfvAdditive_closeTo {d t q n B_e B_sm : ℕ} [NeZero q]
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    CloseTo (bfvAdditiveReal B_sm s ct C) (bfvAdditiveSim B_sm ct m C hC)
      (smudgingError d B_e B_sm) :=
  closeTo_smudgingError_of_dist_le (bfv_partialDecrypt_sim_dist_le s ct m e hphase he C hC)

/-- Concrete `ℝ≥0` `CloseTo` simulation bound for additive `n`-of-`n` threshold BGV decryption. -/
theorem bgvAdditive_closeTo {d t q n B_e B_sm : ℕ} [NeZero q]
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly (centerLiftPoly m + (t : ℤ) • e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    CloseTo (bgvAdditiveReal t B_sm s ct C) (bgvAdditiveSim t B_sm ct m C hC)
      (smudgingError d B_e B_sm) :=
  closeTo_smudgingError_of_dist_le (bgv_partialDecrypt_sim_dist_le s ct m e hphase he C hC)

/-- Any randomized distinguisher on additive `n`-of-`n` partial-decryption transcripts has
`Game.advantage ≤ smudgingError d B_e B_sm`. -/
theorem additive_advantage_le {d q n B_e B_sm : ℕ} [NeZero q]
    (scale : ℤ) (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (target_pub : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d)
    (hphase : ct.phase s = target_pub + castPoly (scale • e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (D : AdditiveView d q C → ProbComp Bool) :
    Game.advantage
        ((additiveReal scale B_sm s ct C).bind fun v => ProbComp.eval (D v))
        ((additiveSim scale B_sm ct target_pub C hC).bind fun v => ProbComp.eval (D v)) ≤
      smudgingError d B_e B_sm :=
  Game.advantage_bind_le_of_closeTo (additive_closeTo scale s ct target_pub e hphase he C hC) _

/-- Concrete `ℝ≥0` `CloseTo` simulation bound for general monotone access structures under
`replicatedAccessScheme`. -/
theorem replicated_closeTo {Party : Type} [Fintype Party] [DecidableEq Party]
    {d q B_e B_sm : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (target_pub : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d)
    (hphase : ct.phase s = target_pub + castPoly (scale • e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (C : Finset Party) (hC : ¬ A.authorized C) :
    CloseTo (replicatedReal A hempty S hS scale B_sm s ct C)
      (replicatedSim A S hS scale B_sm ct target_pub C hC)
      (smudgingError d B_e B_sm) :=
  closeTo_smudgingError_of_dist_le
    (replicated_partialDecrypt_sim_dist_le A hempty S hS scale s ct target_pub e hphase he C hC)

/-- Concrete `ℝ≥0` `CloseTo` simulation bound for replicated threshold BFV decryption. -/
theorem bfvReplicated_closeTo {Party : Type} [Fintype Party] [DecidableEq Party]
    {d t q B_e B_sm : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (C : Finset Party) (hC : ¬ A.authorized C) :
    CloseTo (bfvReplicatedReal A hempty S hS B_sm s ct C)
      (bfvReplicatedSim A S hS B_sm ct m C hC)
      (smudgingError d B_e B_sm) :=
  closeTo_smudgingError_of_dist_le
    (bfv_replicated_partialDecrypt_sim_dist_le A hempty S hS s ct m e hphase he C hC)

/-- Concrete `ℝ≥0` `CloseTo` simulation bound for replicated threshold BGV decryption. -/
theorem bgvReplicated_closeTo {Party : Type} [Fintype Party] [DecidableEq Party]
    {d q t B_e B_sm : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly (centerLiftPoly m + (t : ℤ) • e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (C : Finset Party) (hC : ¬ A.authorized C) :
    CloseTo (bgvReplicatedReal A hempty S hS t B_sm s ct C)
      (bgvReplicatedSim A S hS t B_sm ct m C hC)
      (smudgingError d B_e B_sm) :=
  closeTo_smudgingError_of_dist_le
    (bgv_replicated_partialDecrypt_sim_dist_le A hempty S hS s ct m e hphase he C hC)

/-- Any randomized distinguisher on replicated-SS partial-decryption transcripts has
`Game.advantage ≤ smudgingError d B_e B_sm`. -/
theorem replicated_advantage_le {Party : Type} [Fintype Party] [DecidableEq Party]
    {d q B_e B_sm : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (target_pub : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d)
    (hphase : ct.phase s = target_pub + castPoly (scale • e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (C : Finset Party) (hC : ¬ A.authorized C)
    (D : ReplicatedView A d q S C → ProbComp Bool) :
    Game.advantage
        ((replicatedReal A hempty S hS scale B_sm s ct C).bind fun v => ProbComp.eval (D v))
        ((replicatedSim A S hS scale B_sm ct target_pub C hC).bind fun v => ProbComp.eval (D v)) ≤
      smudgingError d B_e B_sm :=
  Game.advantage_bind_le_of_closeTo
    (replicated_closeTo A hempty S hS scale s ct target_pub e hphase he C hC) _

/-! #### Tail-Bounded Random Ciphertext Noise Smudging -/

private theorem closeTo_bind_of_tail {α β : Type} (μ : PMF α) (bad : Set α)
    {f g : α → PMF β} {δ ε : ℝ≥0}
    (htail : μ.toOuterMeasure bad ≤ δ)
    (hgood : ∀ a ∈ μ.support, a ∉ bad → CloseTo (f a) (g a) ε) :
    CloseTo (μ.bind f) (μ.bind g) ((δ + ε : ℝ≥0) : ℝ≥0∞) := by
  classical
  have h1 : CloseTo (μ.bind f) (μ.bind g)
      (∑' a, μ a * if a ∈ bad then (1 : ℝ≥0∞) else (ε : ℝ≥0∞)) := by
    refine CloseTo.bind_right_tsum μ fun a ha => ?_
    by_cases hbad : a ∈ bad
    · simp only [hbad, ↓reduceIte]
      intro E
      exact (PMF.toOuterMeasure_le_one _ _).trans le_add_self
    · simp only [hbad, ↓reduceIte]
      exact hgood a ha hbad
  refine h1.mono ?_
  have hle : ∑' a, μ a * (if a ∈ bad then (1 : ℝ≥0∞) else (ε : ℝ≥0∞)) ≤
      ∑' a, (bad.indicator μ a + μ a * (ε : ℝ≥0∞)) := by
    refine tsum_le_tsum fun a => ?_
    by_cases hbad : a ∈ bad
    · simp only [hbad, ↓reduceIte, mul_one, Set.indicator_of_mem hbad]
      exact le_self_add
    · simp only [hbad, ↓reduceIte, Set.indicator_of_notMem hbad, zero_add, le_rfl]
  refine hle.trans ?_
  rw [tsum_add, ← PMF.toOuterMeasure_apply,
    ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.coe_add]
  exact add_le_add htail le_rfl

/-- Additive `n`-of-`n` threshold BFV simulation under a tail-bounded error distribution `errLaw`
(`Pr[‖e‖_∞ > B_e] ≤ δ_e`): joint `(ct, transcript)` closeness is at most
`δ_e + smudgingError d B_e B_sm`. -/
theorem bfvAdditive_randomErr_closeTo {d t q n B_e B_sm : ℕ} [NeZero q]
    (s a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (errLaw : PMF (Negacyclic ℤ d)) (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    {δ_e : ℝ≥0}
    (htail : errLaw.toOuterMeasure {e | ¬ ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ)} ≤ δ_e) :
    CloseTo
      (errLaw.bind fun e =>
        let ct := BFV.encrypt t s a e m
        (bfvAdditiveReal B_sm s ct C).map (ct, ·))
      (errLaw.bind fun e =>
        let ct := BFV.encrypt t s a e m
        (bfvAdditiveSim B_sm ct m C hC).map (ct, ·))
      ((δ_e + smudgingError d B_e B_sm : ℝ≥0) : ℝ≥0∞) :=
  closeTo_bind_of_tail errLaw _ htail fun e _ hgood =>
    (bfvAdditive_closeTo s (BFV.encrypt t s a e m) m e (BFV.phase_encrypt t s a e m)
      (not_not.mp hgood) C hC).map _

/-- Additive `n`-of-`n` threshold BGV simulation under a tail-bounded error distribution `errLaw`
(`Pr[‖e‖_∞ > B_e] ≤ δ_e`): joint `(ct, transcript)` closeness is at most
`δ_e + smudgingError d B_e B_sm`. -/
theorem bgvAdditive_randomErr_closeTo {d t q n B_e B_sm : ℕ} [NeZero q]
    (s a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (errLaw : PMF (Negacyclic ℤ d)) (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    {δ_e : ℝ≥0}
    (htail : errLaw.toOuterMeasure {e | ¬ ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ)} ≤ δ_e) :
    CloseTo
      (errLaw.bind fun e =>
        let ct := BGV.encrypt t s a e m
        (bgvAdditiveReal t B_sm s ct C).map (ct, ·))
      (errLaw.bind fun e =>
        let ct := BGV.encrypt t s a e m
        (bgvAdditiveSim t B_sm ct m C hC).map (ct, ·))
      ((δ_e + smudgingError d B_e B_sm : ℝ≥0) : ℝ≥0∞) :=
  closeTo_bind_of_tail errLaw _ htail fun e _ hgood =>
    (bgvAdditive_closeTo s (BGV.encrypt t s a e m) m e (BGV.phase_encrypt t s a e m)
      (not_not.mp hgood) C hC).map _

/-- Replicated-SS threshold BFV simulation under a tail-bounded error distribution `errLaw`
(`Pr[‖e‖_∞ > B_e] ≤ δ_e`). -/
theorem bfvReplicated_randomErr_closeTo {Party : Type} [Fintype Party] [DecidableEq Party]
    {d t q B_e B_sm : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S)
    (s a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (errLaw : PMF (Negacyclic ℤ d)) (C : Finset Party) (hC : ¬ A.authorized C)
    {δ_e : ℝ≥0}
    (htail : errLaw.toOuterMeasure {e | ¬ ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ)} ≤ δ_e) :
    CloseTo
      (errLaw.bind fun e =>
        let ct := BFV.encrypt t s a e m
        (bfvReplicatedReal A hempty S hS B_sm s ct C).map (ct, ·))
      (errLaw.bind fun e =>
        let ct := BFV.encrypt t s a e m
        (bfvReplicatedSim A S hS B_sm ct m C hC).map (ct, ·))
      ((δ_e + smudgingError d B_e B_sm : ℝ≥0) : ℝ≥0∞) :=
  closeTo_bind_of_tail errLaw _ htail fun e _ hgood =>
    (bfvReplicated_closeTo A hempty S hS s (BFV.encrypt t s a e m) m e
      (BFV.phase_encrypt t s a e m) (not_not.mp hgood) C hC).map _

/-- Replicated-SS threshold BGV simulation under a tail-bounded error distribution `errLaw`
(`Pr[‖e‖_∞ > B_e] ≤ δ_e`). -/
theorem bgvReplicated_randomErr_closeTo {Party : Type} [Fintype Party] [DecidableEq Party]
    {d q t B_e B_sm : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S)
    (s a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (errLaw : PMF (Negacyclic ℤ d)) (C : Finset Party) (hC : ¬ A.authorized C)
    {δ_e : ℝ≥0}
    (htail : errLaw.toOuterMeasure {e | ¬ ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ)} ≤ δ_e) :
    CloseTo
      (errLaw.bind fun e =>
        let ct := BGV.encrypt t s a e m
        (bgvReplicatedReal A hempty S hS t B_sm s ct C).map (ct, ·))
      (errLaw.bind fun e =>
        let ct := BGV.encrypt t s a e m
        (bgvReplicatedSim A S hS t B_sm ct m C hC).map (ct, ·))
      ((δ_e + smudgingError d B_e B_sm : ℝ≥0) : ℝ≥0∞) :=
  closeTo_bind_of_tail errLaw _ htail fun e _ hgood =>
    (bgvReplicated_closeTo A hempty S hS s (BGV.encrypt t s a e m) m e
      (BGV.phase_encrypt t s a e m) (not_not.mp hgood) C hC).map _

/-! #### Multi-Ciphertext (`Q`-Query) Shared-Key Threshold Simulation -/

private def splitEraseEquiv {α : Type*} [DecidableEq α] {G : Type*} {U A : Finset α}
    (hAU : A ⊆ U) {x₀ : α} (hx₀A : x₀ ∉ A) :
    (((i : A) → G) × ((i : ↥((U \ A).erase x₀)) → G)) ≃ ((i : ↥(U.erase x₀)) → G) where
  toFun p i :=
    if hi : i.val ∈ A then p.1 ⟨i.val, hi⟩
    else p.2 ⟨i.val, Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp i.property).1,
        Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp i.property).2, hi⟩⟩⟩
  invFun f :=
    (fun i => f ⟨i.val, Finset.mem_erase.mpr ⟨fun h => hx₀A (h ▸ i.property), hAU i.property⟩⟩,
     fun i => f ⟨i.val, Finset.mem_erase.mpr
       ⟨(Finset.mem_erase.mp i.property).1,
         (Finset.mem_sdiff.mp (Finset.mem_erase.mp i.property).2).1⟩⟩)
  left_inv p := by
    ext ⟨i, hi⟩
    · simp [hi]
    · have hiA : i ∉ A := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hi).2).2
      simp [hiA]
  right_inv f := by
    ext ⟨i, hi⟩
    by_cases hiA : i ∈ A <;> simp [hiA]

private def pivotSingleRow {Party : Type*} [DecidableEq Party] {d q : ℕ}
    (S C : Finset Party) (hstar : Party) (scale : ℤ) (ct : Ciphertext d q)
    (target_pub : Negacyclic (ZMod q) d) (eff : Party → Negacyclic (ZMod q) d)
    (e_rem : ↥((S \ C).erase hstar) → Negacyclic ℤ d) (z : Negacyclic ℤ d) :
    ↥(S \ C) → Negacyclic (ZMod q) d :=
  fun i =>
    if hi : i.val = hstar then
      ct.body - target_pub - (∑ j ∈ S.erase hstar, ct.mask * eff j) + castPoly (scale • z)
    else
      partialScaled scale ct (eff i.val)
        (e_rem ⟨i.val, Finset.mem_erase.mpr ⟨hi, i.property⟩⟩)

private theorem pivot_singleRow_closeTo {Party : Type} [DecidableEq Party]
    {d q B_e B_sm : ℕ} (S C : Finset Party) {hstar : Party} (hhstar : hstar ∈ S \ C)
    (scale : ℤ) (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (target_pub : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d)
    (hphase : ct.phase s = target_pub + castPoly (scale • e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (eff : Party → Negacyclic (ZMod q) d) :
    CloseTo
      ((piFintype fun _ : ↥(S \ C) => polyUniformPMF d B_sm).map fun e_sm i =>
        partialScaled scale ct
          (if i.val = hstar then s - ∑ j ∈ S.erase hstar, eff j else eff i.val) (e_sm i))
      ((piFintype fun _ : ↥(S \ C) => polyUniformPMF d B_sm).map fun e_sm i =>
        if i.val = hstar then
          ct.body - target_pub - (∑ j ∈ S.erase hstar, ct.mask * eff j) +
            castPoly (scale • e_sm i)
        else partialScaled scale ct (eff i.val) (e_sm i))
      (smudgingError d B_e B_sm) := by
  let hstar_sdiff : ↥(S \ C) := ⟨hstar, hhstar⟩
  have hct1s : ct.mask * s = ct.body - target_pub - castPoly (scale • e) := by
    have := congrArg (ct.body - ·) hphase
    simp only [Ciphertext.phase] at this
    linear_combination this
  have hsplit {f : (↥(S \ C) → Negacyclic ℤ d) → ↥(S \ C) → Negacyclic (ZMod q) d}
      {g : (↥((S \ C).erase hstar) → Negacyclic ℤ d) → Negacyclic ℤ d →
        ↥(S \ C) → Negacyclic (ZMod q) d}
      (hg : ∀ e_rem z, f (combineFinsetElem hstar_sdiff z e_rem) = g e_rem z) :
      (piFintype fun _ : ↥(S \ C) => polyUniformPMF d B_sm).map f =
        (piFintype fun _ : ↥((S \ C).erase hstar) => polyUniformPMF d B_sm).bind fun e_rem =>
          (polyUniformPMF d B_sm).map (g e_rem) := by
    rw [piFintype_finset_eq_bind_erase hstar_sdiff (fun _ => polyUniformPMF d B_sm), PMF.map_bind]
    exact congrArg _ (funext fun e_rem => by
      rw [PMF.map_comp]
      exact congrArg (fun h => PMF.map h (polyUniformPMF d B_sm)) (funext (hg e_rem)))
  rw [hsplit (g := fun e_rem z => pivotSingleRow S C hstar scale ct target_pub eff e_rem (z - e))
    fun e_rem z => funext fun ⟨i, hiSC⟩ => by
      by_cases hih : i = hstar
      · subst hih
        simp only [pivotSingleRow, combineFinsetElem, hstar_sdiff, ite_true, dite_true,
          partialScaled, mul_sub, Finset.mul_sum, smul_sub, map_sub]
        rw [hct1s]; abel
      · have hne : (⟨i, hiSC⟩ : ↥(S \ C)) ≠ hstar_sdiff := fun h => hih (congrArg Subtype.val h)
        simp [pivotSingleRow, combineFinsetElem, hih, hne],
    hsplit (g := pivotSingleRow S C hstar scale ct target_pub eff) fun e_rem z =>
      funext fun ⟨i, hiSC⟩ => by
        by_cases hih : i = hstar
        · subst hih; simp [pivotSingleRow, combineFinsetElem, hstar_sdiff]
        · have hne : (⟨i, hiSC⟩ : ↥(S \ C)) ≠ hstar_sdiff := fun h => hih (congrArg Subtype.val h)
          simp [pivotSingleRow, combineFinsetElem, hih, hne]]
  peel_binds e_rem
  have hL : (polyUniformPMF d B_sm).map
      (fun z => pivotSingleRow S C hstar scale ct target_pub eff e_rem (z - e)) =
      ((polyUniformPMF d B_sm).map (· - e)).map
        (pivotSingleRow S C hstar scale ct target_pub eff e_rem) := by
    rw [PMF.map_comp]; rfl
  rw [hL]
  have hsm := ((polySmudging_sub_closeTo (B_sm := B_sm) e he).map
    (pivotSingleRow S C hstar scale ct target_pub eff e_rem)).symm
  refine hsm.mono (le_of_eq ?_)
  rw [← coe_smudgingError, ENNReal.ofReal_coe_nnreal]

private theorem pivot_multiPartialDecrypt_closeTo {Party α β V : Type} [DecidableEq Party]
    {d q Q B_sm : ℕ} (S C : Finset Party) {hstar : Party} (hhstar : hstar ∈ S \ C)
    (scale : ℤ) (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d)
    (errs : Fin Q → Negacyclic ℤ d) (B_e : Fin Q → ℕ)
    (hphase : ∀ k : Fin Q, (cts k).phase s = targets k + castPoly (scale • errs k))
    (he : ∀ k : Fin Q, ∀ j : Fin d, |(errs k).coeffs j| ≤ (B_e k : ℤ))
    (visLaw : PMF α) (hidLaw : α → PMF β)
    (visOf : α → V) (eff : α → β → Party → Negacyclic (ZMod q) d)
    (realLaw simLaw : PMF (V × (Fin Q → ↥(S \ C) → Negacyclic (ZMod q) d)))
    (hreal : realLaw = visLaw.bind fun a => (hidLaw a).bind fun b =>
      (PMF.piFin fun k : Fin Q =>
        (piFintype fun _ : ↥(S \ C) => polyUniformPMF d B_sm).map fun e_sm i =>
          partialScaled scale (cts k)
            (if i.val = hstar then s - ∑ j ∈ S.erase hstar, eff a b j else eff a b i.val)
            (e_sm i)).map (visOf a, ·))
    (hsim : simLaw = visLaw.bind fun a => (hidLaw a).bind fun b =>
      (PMF.piFin fun k : Fin Q =>
        (piFintype fun _ : ↥(S \ C) => polyUniformPMF d B_sm).map fun e_sm i =>
          if i.val = hstar then
            (cts k).body - targets k - (∑ j ∈ S.erase hstar, (cts k).mask * eff a b j) +
              castPoly (scale • e_sm i)
          else partialScaled scale (cts k) (eff a b i.val) (e_sm i)).map (visOf a, ·)) :
    CloseTo realLaw simLaw (∑ k : Fin Q, (smudgingError d (B_e k) B_sm : ℝ≥0∞)) := by
  rw [hreal, hsim]
  peel_binds a b
  exact (CloseTo.piFin_sum fun k =>
    pivot_singleRow_closeTo S C hhstar scale s (cts k) (targets k) (errs k)
      (hphase k) (he k) (eff a b)).map (visOf a, ·)

/-- Adversary transcript space for `Q`-ciphertext shared-key additive `n`-of-`n` threshold
decryption: corrupt shares `(s_i)_{i ∈ C}` paired with `Q` honest partial-decryption tuples. -/
abbrev MultiAdditiveView (d q Q : ℕ) {n : ℕ} (C : Finset (Fin n)) : Type :=
  ((i : C) → Negacyclic (ZMod q) d) × (Fin Q → (i : ↥(Finset.univ \ C)) → Negacyclic (ZMod q) d)

private def canonHonest {n : ℕ} (C : Finset (Fin n)) (hC : C ≠ Finset.univ) : Fin n :=
  (Finset.univ \ C).min' (Finset.sdiff_nonempty.mpr fun h => hC (Finset.eq_univ_iff_forall.mpr
    fun i => h (Finset.mem_univ i)))

private def addEff {G : Type*} [Zero G] {n : ℕ} (C : Finset (Fin n)) (hstar : Fin n)
    (s_C : (i : C) → G) (s_rem : (i : ↥((Finset.univ \ C).erase hstar)) → G) (i : Fin n) : G :=
  if hi : i ∈ C then s_C ⟨i, hi⟩
  else if h : i = hstar then 0
  else s_rem ⟨i, Finset.mem_erase.mpr ⟨h, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩⟩

/-- Real `Q`-ciphertext shared-key additive `n`-of-`n` partial-decryption transcript: one uniform
additive secret sharing `shares` of `s` is reused across all `Q` ciphertexts with fresh independent
smudging polynomials per decryption. -/
noncomputable def multiAdditiveReal {d q n Q : ℕ} [NeZero q]
    (scale : ℤ) (B_sm : ℕ) (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (C : Finset (Fin n)) : PMF (MultiAdditiveView d q Q C) :=
  (ProbComp.eval (ProbComp.sampleAdditiveShares n s)).bind fun shares =>
    (PMF.piFin fun k : Fin Q =>
      (piFintype fun _ : ↥(Finset.univ \ C) => polyUniformPMF d B_sm).map fun e_sm i =>
        partialScaled scale (cts k) (shares i.val) (e_sm i)).map (fun i : C => shares i.val, ·)

/-- Simulated `Q`-ciphertext shared-key additive `n`-of-`n` partial-decryption transcript given
only `(cts, targets)`: samples corrupt shares `s_C` and non-pivot honest shares `s_rem` once, then
simulates all `Q` honest partial-decryption tuples consistently with fresh smudging noise. -/
noncomputable def multiAdditiveSim {d q n Q : ℕ} [NeZero q]
    (scale : ℤ) (B_sm : ℕ) (cts : Fin Q → Ciphertext d q)
    (targets : Fin Q → Negacyclic (ZMod q) d)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) : PMF (MultiAdditiveView d q Q C) :=
  let hstar := canonHonest C hC
  (PMF.uniformOfFintype ((i : C) → Negacyclic (ZMod q) d)).bind fun s_C =>
    (PMF.uniformOfFintype ((i : ↥((Finset.univ \ C).erase hstar)) → Negacyclic (ZMod q) d)).bind
      fun s_rem =>
        (PMF.piFin fun k : Fin Q =>
          (piFintype fun _ : ↥(Finset.univ \ C) => polyUniformPMF d B_sm).map fun e_sm i =>
            if hi : i.val = hstar then
              (cts k).body - targets k - (∑ j : C, (cts k).mask * s_C j) -
                (∑ j : ↥((Finset.univ \ C).erase hstar), (cts k).mask * s_rem j) +
                castPoly (scale • e_sm i)
            else
              partialScaled scale (cts k)
                (s_rem ⟨i.val, Finset.mem_erase.mpr ⟨hi, i.property⟩⟩) (e_sm i)).map (s_C, ·)

/-- Heterogeneous `Q`-ciphertext shared-key additive simulation: reusing one additive secret sharing
across `Q` ciphertexts with error bounds `B_e k` incurs `CloseTo` distance at most
`∑ k : Fin Q, smudgingError d (B_e k) B_sm`. -/
theorem multiAdditive_closeTo_sum {d q n Q B_sm : ℕ} [NeZero q]
    (scale : ℤ) (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d)
    (errs : Fin Q → Negacyclic ℤ d) (B_e : Fin Q → ℕ)
    (hphase : ∀ k : Fin Q, (cts k).phase s = targets k + castPoly (scale • errs k))
    (he : ∀ k : Fin Q, ∀ j : Fin d, |(errs k).coeffs j| ≤ (B_e k : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    CloseTo (multiAdditiveReal scale B_sm s cts C)
      (multiAdditiveSim scale B_sm cts targets C hC)
      (∑ k : Fin Q, (smudgingError d (B_e k) B_sm : ℝ≥0∞)) := by
  classical
  have : NeZero n := ⟨fun h => by subst h; exact hC (Finset.eq_univ_of_forall fun i => i.elim0)⟩
  let Rq := Negacyclic (ZMod q) d
  let hstar := canonHonest C hC
  have hhstar : hstar ∈ Finset.univ \ C := Finset.min'_mem _ _
  have hnotC : hstar ∉ C := (Finset.mem_sdiff.mp hhstar).2
  let eqv := splitEraseEquiv (G := Rq) (Finset.subset_univ C) hnotC
  let eff := addEff (G := Rq) C hstar
  have heff_sum (s_C : (i : C) → Rq) (s_rem : (i : ↥((Finset.univ \ C).erase hstar)) → Rq) :
      ∑ j ∈ Finset.univ.erase hstar, eff s_C s_rem j =
        ∑ k : ↥(Finset.univ.erase hstar), eqv (s_C, s_rem) k := by
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ => by
      by_cases hjC : j ∈ C <;>
        simp [eff, addEff, eqv, splitEraseEquiv, hjC, (Finset.mem_erase.mp hj).1]
  refine pivot_multiPartialDecrypt_closeTo Finset.univ C hhstar scale s cts targets errs B_e
    hphase he (PMF.uniformOfFintype _) (fun _ => PMF.uniformOfFintype _) id eff _ _ ?_ ?_
  · rw [multiAdditiveReal, ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase hstar s]
    relabel_uniform ← eqv with p
    rcases p with ⟨s_C, s_rem⟩
    refine congrArg₂ PMF.map ?_ (congrArg PMF.piFin (funext fun k => congrArg (PMF.map · _)
      (funext fun e_sm => funext fun ⟨i, hi⟩ => ?_)))
    · funext rest
      refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) rfl
      have hne : i ≠ hstar := fun h => hnotC (h ▸ hi)
      simp [ProbComp.completeSharesErase, hne, eqv, splitEraseEquiv, hi]
    · by_cases hih : i = hstar
      · simp [hih, ProbComp.completeSharesErase, heff_sum]
      · simp [hih, ProbComp.completeSharesErase, eff, addEff, eqv, splitEraseEquiv,
          (Finset.mem_sdiff.mp hi).2]
  · simp only [multiAdditiveSim]
    refine congrArg _ (funext fun s_C => congrArg _ (funext fun s_rem =>
      congrArg (PMF.map (s_C, ·)) (congrArg PMF.piFin (funext fun k =>
        congrArg (PMF.map · _) (funext fun e_sm => funext fun ⟨i, hi⟩ => ?_)))))
    by_cases hih : i = hstar
    · subst hih
      have hsub : C ⊆ Finset.univ.erase hstar :=
        Finset.subset_erase.mpr ⟨Finset.subset_univ _, hnotC⟩
      have h1 : ∑ j : C, (cts k).mask * eff s_C s_rem j.val = ∑ j : C, (cts k).mask * s_C j :=
        Finset.sum_congr rfl fun ⟨j, hj⟩ _ => by simp [eff, addEff, hj]
      have h2 : ∑ j : ↥((Finset.univ \ C).erase hstar), (cts k).mask * eff s_C s_rem j.val =
          ∑ j : ↥((Finset.univ \ C).erase hstar), (cts k).mask * s_rem j :=
        Finset.sum_congr rfl fun ⟨j, hj⟩ _ => by
          simp [eff, addEff, (Finset.mem_sdiff.mp (Finset.mem_erase.mp hj).2).2,
            (Finset.mem_erase.mp hj).1]
      rw [dite_eq_left (rfl : hstar = canonHonest C hC), ite_eq_left rfl, ← Finset.sum_sdiff hsub,
        show Finset.univ.erase hstar \ C = (Finset.univ \ C).erase hstar by ext; simp,
        ← Finset.sum_coe_sort C (fun j => (cts k).mask * eff s_C s_rem j), h1,
        ← Finset.sum_coe_sort ((Finset.univ \ C).erase hstar)
          (fun j => (cts k).mask * eff s_C s_rem j), h2]
      abel
    · rw [dite_eq_right (show i ≠ canonHonest C hC from hih), ite_eq_right hih]
      simp [eff, addEff, hih, (Finset.mem_sdiff.mp hi).2]

/-- Uniform `Q`-ciphertext shared-key additive simulation: `CloseTo` distance is at most
`Q * smudgingError d B_e B_sm`. -/
theorem multiAdditive_closeTo {d q n Q B_e B_sm : ℕ} [NeZero q]
    (scale : ℤ) (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d)
    (errs : Fin Q → Negacyclic ℤ d)
    (hphase : ∀ k : Fin Q, (cts k).phase s = targets k + castPoly (scale • errs k))
    (he : ∀ k : Fin Q, ∀ j : Fin d, |(errs k).coeffs j| ≤ (B_e : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    CloseTo (multiAdditiveReal scale B_sm s cts C)
      (multiAdditiveSim scale B_sm cts targets C hC)
      (((Q : ℝ≥0) * smudgingError d B_e B_sm : ℝ≥0) : ℝ≥0∞) := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.coe_mul, ENNReal.coe_natCast] using
    multiAdditive_closeTo_sum scale s cts targets errs (fun _ => B_e) hphase he C hC

/-- Any randomized distinguisher on `Q`-ciphertext shared-key additive partial decryptions has
`Game.advantage ≤ Q * smudgingError d B_e B_sm`. -/
theorem multiAdditive_advantage_le {d q n Q B_e B_sm : ℕ} [NeZero q]
    (scale : ℤ) (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d)
    (errs : Fin Q → Negacyclic ℤ d)
    (hphase : ∀ k : Fin Q, (cts k).phase s = targets k + castPoly (scale • errs k))
    (he : ∀ k : Fin Q, ∀ j : Fin d, |(errs k).coeffs j| ≤ (B_e : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (D : MultiAdditiveView d q Q C → ProbComp Bool) :
    Game.advantage
        ((multiAdditiveReal scale B_sm s cts C).bind fun v => ProbComp.eval (D v))
        ((multiAdditiveSim scale B_sm cts targets C hC).bind fun v => ProbComp.eval (D v)) ≤
      (Q : ℝ≥0) * smudgingError d B_e B_sm :=
  Game.advantage_bind_le_of_closeTo
    (multiAdditive_closeTo scale s cts targets errs hphase he C hC) _

section MultiReplicated

variable {Party : Type} [Fintype Party] [DecidableEq Party]

/-- Adversary transcript space for `Q`-ciphertext shared-key replicated-SS threshold decryption:
`C`'s replicated shares paired with `Q` honest partial-decryption tuples over `S \ C`. -/
abbrev MultiReplicatedView (A : AccessStructure Party) [DecidablePred A.authorized]
    (d q Q : ℕ) (S C : Finset Party) : Type :=
  ((i : C) → ReplicatedShare A (Negacyclic (ZMod q) d) i.val) ×
    (Fin Q → (i : ↥(S \ C)) → Negacyclic (ZMod q) d)

private noncomputable def canonHidden (A : AccessStructure Party) [DecidablePred A.authorized]
    (C : Finset Party) (hC : ¬ A.authorized C) : Finset Party :=
  Classical.choose (hiddenShares_nonempty A hC)

private theorem canonHidden_mem (A : AccessStructure Party) [DecidablePred A.authorized]
    (C : Finset Party) (hC : ¬ A.authorized C) : canonHidden A C hC ∈ hiddenShares A C :=
  Classical.choose_spec (hiddenShares_nonempty A hC)

/-- Combine visible shares on `visibleShares A C` and non-pivot hidden shares outside `Tstar` into
a map on `(maxUnqual A).erase Tstar`. -/
@[expose] noncomputable def replicatedPivotVal {G : Type*} (A : AccessStructure Party)
    [DecidablePred A.authorized] (C : Finset Party) (Tstar : Finset Party)
    (vis : (T : visibleShares A C) → G)
    (hid_rem : (T : ↥((hiddenShares A C).erase Tstar)) → G)
    (U : ↥((maxUnqual A).erase Tstar)) : G :=
  if hvis : U.val ∈ visibleShares A C then vis ⟨U.val, hvis⟩
  else
    hid_rem ⟨U.val, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp U.property).1,
      (mem_hiddenShares A C U.val).mpr ⟨(Finset.mem_erase.mp U.property).2,
        by_contra fun hnot => hvis ((mem_visibleShares A C U.val).mpr
          ⟨(Finset.mem_erase.mp U.property).2, hnot⟩)⟩⟩⟩

private noncomputable def repEff {G : Type*} [AddCommGroup G] (A : AccessStructure Party)
    [DecidablePred A.authorized] (S : Finset Party) (hS : A.authorized S)
    (C : Finset Party) (hC : ¬ A.authorized C)
    (vis : (T : visibleShares A C) → G)
    (hid_rem : (T : ↥((hiddenShares A C).erase (canonHidden A C hC))) → G)
    (i : Party) : G :=
  ∑ U : ↥((maxUnqual A).erase (canonHidden A C hC)),
    if replicatedOwner A S hS ⟨U.val, (Finset.mem_erase.mp U.property).2⟩ = i then
      replicatedPivotVal A C (canonHidden A C hC) vis hid_rem U
    else 0

/-- Real `Q`-ciphertext shared-key replicated-SS partial-decryption transcript: one replicated
sharing of `s` under `replicatedAccessScheme` is reused across all `Q` ciphertexts with fresh
independent smudging polynomials per decryption. -/
noncomputable def multiReplicatedReal {d q Q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ) (B_sm : ℕ)
    (s : Negacyclic (ZMod q) d) (cts : Fin Q → Ciphertext d q) (C : Finset Party) :
    PMF (MultiReplicatedView A d q Q S C) :=
  (PMF.uniformOfFintype (ReplicatedKey A (Negacyclic (ZMod q) d))).bind fun r =>
    (PMF.piFin fun k : Fin Q =>
      (piFintype fun _ : ↥(S \ C) => polyUniformPMF d B_sm).map fun e_sm i =>
        partialScaled scale (cts k)
          (replicatedEffectiveShare A S hS i.val
            ((replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i.val))
          (e_sm i)).map
      (fun i : C => (replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i.val, ·)

/-- Simulated `Q`-ciphertext shared-key replicated-SS partial-decryption transcript given only
`(cts, targets)`: samples `C`'s visible shares and the remaining hidden shares outside the pivot
hidden set once, then simulates all `Q` honest partial-decryption tuples consistently. -/
noncomputable def multiReplicatedSim {d q Q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ) (B_sm : ℕ)
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d)
    (C : Finset Party) (hC : ¬ A.authorized C) : PMF (MultiReplicatedView A d q Q S C) :=
  let Tstar := canonHidden A C hC
  let hTstar : Tstar ∈ maxUnqual A := ((mem_hiddenShares A C _).mp (canonHidden_mem A C hC)).1
  let hstar := replicatedOwner A S hS ⟨Tstar, hTstar⟩
  (PMF.uniformOfFintype ((T : visibleShares A C) → Negacyclic (ZMod q) d)).bind fun vis =>
    (PMF.uniformOfFintype ((T : ↥((hiddenShares A C).erase Tstar)) → Negacyclic (ZMod q) d)).bind
      fun hid_rem =>
        let eff := repEff A S hS C hC vis hid_rem
        (PMF.piFin fun k : Fin Q =>
          (piFintype fun _ : ↥(S \ C) => polyUniformPMF d B_sm).map fun e_sm i =>
            if i.val = hstar then
              (cts k).body - targets k - (∑ j ∈ S.erase hstar, (cts k).mask * eff j) +
                castPoly (scale • e_sm i)
            else partialScaled scale (cts k) (eff i.val) (e_sm i)).map (replicateView A C vis, ·)

private theorem sum_maxUnqual_split {G : Type*} [AddCommMonoid G]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (Tstar : Finset Party) (hTstar : Tstar ∈ maxUnqual A) (f : maxUnqual A → G) :
    ∑ U : maxUnqual A, f U = f ⟨Tstar, hTstar⟩ +
      ∑ U : ↥((maxUnqual A).erase Tstar), f ⟨U.val, (Finset.mem_erase.mp U.property).2⟩ := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (⟨Tstar, hTstar⟩ : maxUnqual A))]
  refine congrArg (f ⟨Tstar, hTstar⟩ + ·) ?_
  let eqv : ↥(Finset.univ.erase (⟨Tstar, hTstar⟩ : maxUnqual A)) ≃ ↥((maxUnqual A).erase Tstar) :=
    { toFun := fun ⟨U, hU⟩ => ⟨U.val, Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hU).1 (Subtype.ext h), U.property⟩⟩
      invFun := fun ⟨U, hU⟩ => ⟨⟨U, (Finset.mem_erase.mp hU).2⟩, Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hU).1 (congrArg Subtype.val h), Finset.mem_univ _⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Finset.sum_attach (Finset.univ.erase (⟨Tstar, hTstar⟩ : maxUnqual A))]
  exact Fintype.sum_equiv eqv _ _ fun _ => rfl

/-- Decomposition of uniform replicated secret sharing for any unauthorized coalition `C` and
pivot hidden set `Tstar ∈ hiddenShares A C`: `replicatedAllShares A r s` factors into independent
uniform visible shares on `visibleShares A C` and remaining hidden shares outside `Tstar`, with
`Tstar` completed to `s - ∑`. -/
theorem replicatedAllShares_uniform_eq_bind {G : Type} [AddCommGroup G] [Fintype G]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (C Tstar : Finset Party) (hTstar : Tstar ∈ hiddenShares A C) (s : G) :
    (PMF.uniformOfFintype (ReplicatedKey A G)).map (fun r => replicatedAllShares A r s) =
      (PMF.uniformOfFintype ((T : visibleShares A C) → G)).bind fun vis =>
        (PMF.uniformOfFintype ((T : ↥((hiddenShares A C).erase Tstar)) → G)).map
          fun hid_rem (T : maxUnqual A) =>
            if h : T.val = Tstar then
              s - ∑ U : ↥((maxUnqual A).erase Tstar), replicatedPivotVal A C Tstar vis hid_rem U
            else replicatedPivotVal A C Tstar vis hid_rem
              ⟨T.val, Finset.mem_erase.mpr ⟨h, T.property⟩⟩ := by
  classical
  have hTstar_mem := (mem_hiddenShares A C Tstar).mp hTstar
  have hvis_Tstar : visibleShares A Tstar = (maxUnqual A).erase Tstar := by
    ext U; simp only [mem_visibleShares, Finset.mem_erase]
    exact ⟨fun ⟨hU, hns⟩ => ⟨fun h => hns (h ▸ Finset.Subset.rfl), hU⟩,
      fun ⟨hne, hU⟩ => ⟨hU, fun hs => hne (maxUnqual_eq_of_subset A hTstar_mem.1 hU hs).symm⟩⟩
  let eqVis : visibleShares A Tstar ≃ ↥((maxUnqual A).erase Tstar) :=
    Equiv.subtypeEquivRight fun U => by simp [hvis_Tstar]
  let eqSplit :
      (((T : visibleShares A C) → G) × ((T : ↥((hiddenShares A C).erase Tstar)) → G)) ≃
      ((U : ↥((maxUnqual A).erase Tstar)) → G) :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrLeft' (fun _ => G)
      (Equiv.subtypeEquivRight fun T => by
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_filter, mem_hiddenShares]
        tauto))).trans
      (splitEraseEquiv (Finset.filter_subset _ _) fun h =>
        ((mem_visibleShares A C Tstar).mp h).2 hTstar_mem.2)
  have hcomp : (fun r : ReplicatedKey A G => replicatedAllShares A r s) =
      (fun f T => if h : T.val = Tstar then s - ∑ U : ↥((maxUnqual A).erase Tstar), f U
        else f ⟨T.val, Finset.mem_erase.mpr ⟨h, T.property⟩⟩) ∘
        (Equiv.piCongrLeft' (fun _ => G) eqVis) ∘ fun r (T : visibleShares A Tstar) =>
          replicatedAllShares A r s ⟨T.val,
            ((mem_visibleShares A Tstar T.val).mp T.property).1⟩ := by
    funext r; ext ⟨T, hT⟩
    by_cases hEq : T = Tstar
    · subst T
      have hsum := sum_replicatedAllShares A hempty r s
      rw [sum_maxUnqual_split A Tstar hT] at hsum
      simpa [eqVis] using eq_sub_of_add_eq hsum
    · simp [eqVis, hEq]
  rw [hcomp, ← PMF.map_comp, ← PMF.map_comp,
    replicatedUniform_visibleSharesDist_eq A G ((mem_maxUnqual A Tstar).mp hTstar_mem.1).1 s]
  relabel_uniform ← ((Equiv.piCongrLeft' (fun _ => G) eqVis).trans eqSplit.symm).symm with p

/-- Heterogeneous `Q`-ciphertext shared-key simulation for arbitrary monotone access structures
under `replicatedAccessScheme`: `CloseTo` distance is at most
`∑ k : Fin Q, smudgingError d (B_e k) B_sm`. -/
theorem multiReplicated_closeTo_sum {d q Q B_sm : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ)
    (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d)
    (errs : Fin Q → Negacyclic ℤ d) (B_e : Fin Q → ℕ)
    (hphase : ∀ k : Fin Q, (cts k).phase s = targets k + castPoly (scale • errs k))
    (he : ∀ k : Fin Q, ∀ j : Fin d, |(errs k).coeffs j| ≤ (B_e k : ℤ))
    (C : Finset Party) (hC : ¬ A.authorized C) :
    CloseTo (multiReplicatedReal A hempty S hS scale B_sm s cts C)
      (multiReplicatedSim A S hS scale B_sm cts targets C hC)
      (∑ k : Fin Q, (smudgingError d (B_e k) B_sm : ℝ≥0∞)) := by
  let Rq := Negacyclic (ZMod q) d
  let Tstar := canonHidden A C hC
  have hTstar_mem := (mem_hiddenShares A C Tstar).mp (canonHidden_mem A C hC)
  let hstar := replicatedOwner A S hS ⟨Tstar, hTstar_mem.1⟩
  have hhstar : hstar ∈ S \ C := Finset.mem_sdiff.mpr
    ⟨replicatedOwner_mem A S hS _, fun hiC =>
      replicatedOwner_not_mem A S hS _ (hTstar_mem.2 hiC)⟩
  let eff := repEff (G := Rq) A S hS C hC
  refine pivot_multiPartialDecrypt_closeTo S C hhstar scale s cts targets errs B_e hphase he
    (PMF.uniformOfFintype _) (fun _ => PMF.uniformOfFintype _) (replicateView A C) eff _ _ ?_ rfl
  have hreal_map : multiReplicatedReal A hempty S hS scale B_sm s cts C =
      ((PMF.uniformOfFintype (ReplicatedKey A Rq)).map (fun r => replicatedAllShares A r s)).bind
        fun shares => (PMF.piFin fun k : Fin Q => (piFintype fun _ : ↥(S \ C) =>
          polyUniformPMF d B_sm).map fun e_sm i => partialScaled scale (cts k)
          (replicatedEffectiveShare A S hS i.val (replicatedShareOfAdditive A shares i.val))
          (e_sm i)).map (fun i : C => replicatedShareOfAdditive A shares i.val, ·) := by
    simp only [multiReplicatedReal, replicatedAccessScheme, replicatedShare_eq_ofAdditive,
      PMF.bind_map, Function.comp_def, Rq]
  rw [hreal_map, replicatedAllShares_uniform_eq_bind A hempty C Tstar (canonHidden_mem A C hC) s,
    PMF.bind_bind]
  refine congrArg _ (funext fun vis => ?_)
  rw [PMF.bind_map]
  refine congrArg _ (funext fun hid_rem => congrArg₂ PMF.map ?_ (congrArg PMF.piFin (funext fun k =>
    congrArg (PMF.map · _) (funext fun e_sm => funext fun ⟨i, _⟩ =>
      congrArg (fun x => partialScaled scale (cts k) x (e_sm ⟨i, _⟩)) ?_))))
  · funext rest
    refine Prod.ext (funext fun ⟨i, hiC⟩ => funext fun ⟨T, hT⟩ => ?_) rfl
    have hT' := (mem_maxUnqualNotMem A i T).mp hT
    simp [replicateView, replicatedShareOfAdditive, replicatedPivotVal,
      (show T ≠ Tstar from fun heq => hT'.2 (heq ▸ hTstar_mem.2 hiC)),
      (mem_visibleShares_iff_exists A C T).mpr ⟨hT'.1, i, hiC, hT'.2⟩]
  · simp only [replicatedEffectiveShare, replicatedShareOfAdditive]
    rw [sum_maxUnqual_split A Tstar hTstar_mem.1]
    have hrest : (∑ U : ↥((maxUnqual A).erase Tstar), if _h : replicatedOwner A S hS
        ⟨U.val, (Finset.mem_erase.mp U.property).2⟩ = i then if h : U.val = Tstar then
          s - ∑ V : ↥((maxUnqual A).erase Tstar), replicatedPivotVal A C Tstar vis hid_rem V
        else replicatedPivotVal A C Tstar vis hid_rem
          ⟨U.val, Finset.mem_erase.mpr ⟨h, (Finset.mem_erase.mp U.property).2⟩⟩ else 0) =
        eff vis hid_rem i := by
      dsimp only [eff, repEff]
      refine Finset.sum_congr rfl fun U _ => ?_
      by_cases hown : replicatedOwner A S hS ⟨U.val, (Finset.mem_erase.mp U.property).2⟩ = i
      · simp [hown, (Finset.mem_erase.mp U.property).1]; rfl
      · simp [hown]
    dsimp only; simp only [dite_true]; rw [hrest]
    have heff_sum := (Finset.add_sum_erase S (eff vis hid_rem) (Finset.mem_sdiff.mp hhstar).1).trans
      (sum_replicatedOwner_ite A S hS
        (fun U : ↥((maxUnqual A).erase Tstar) => ⟨U.val, (Finset.mem_erase.mp U.property).2⟩)
        (replicatedPivotVal A C Tstar vis hid_rem))
    by_cases hih : i = hstar
    · subst hih; simp only [hstar, ↓reduceDIte, ite_true, ← heff_sum]; dsimp only [eff]; abel
    · simp only [hih, show replicatedOwner A S hS ⟨Tstar, hTstar_mem.1⟩ ≠ i from Ne.symm hih,
        ↓reduceDIte, ite_false, zero_add]

/-- Uniform `Q`-ciphertext shared-key replicated-SS simulation: `CloseTo` distance is at most
`Q * smudgingError d B_e B_sm`. -/
theorem multiReplicated_closeTo {d q Q B_e B_sm : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ)
    (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d)
    (errs : Fin Q → Negacyclic ℤ d)
    (hphase : ∀ k : Fin Q, (cts k).phase s = targets k + castPoly (scale • errs k))
    (he : ∀ k : Fin Q, ∀ j : Fin d, |(errs k).coeffs j| ≤ (B_e : ℤ))
    (C : Finset Party) (hC : ¬ A.authorized C) :
    CloseTo (multiReplicatedReal A hempty S hS scale B_sm s cts C)
      (multiReplicatedSim A S hS scale B_sm cts targets C hC)
      (((Q : ℝ≥0) * smudgingError d B_e B_sm : ℝ≥0) : ℝ≥0∞) := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.coe_mul, ENNReal.coe_natCast] using
    multiReplicated_closeTo_sum A hempty S hS scale s cts targets errs (fun _ => B_e) hphase he C hC

/-- Any randomized distinguisher on `Q`-ciphertext shared-key replicated-SS partial decryptions has
`Game.advantage ≤ Q * smudgingError d B_e B_sm`. -/
theorem multiReplicated_advantage_le {d q Q B_e B_sm : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ)
    (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d)
    (errs : Fin Q → Negacyclic ℤ d)
    (hphase : ∀ k : Fin Q, (cts k).phase s = targets k + castPoly (scale • errs k))
    (he : ∀ k : Fin Q, ∀ j : Fin d, |(errs k).coeffs j| ≤ (B_e : ℤ))
    (C : Finset Party) (hC : ¬ A.authorized C)
    (D : MultiReplicatedView A d q Q S C → ProbComp Bool) :
    Game.advantage
        ((multiReplicatedReal A hempty S hS scale B_sm s cts C).bind fun v => ProbComp.eval (D v))
        ((multiReplicatedSim A S hS scale B_sm cts targets C hC).bind fun v =>
          ProbComp.eval (D v)) ≤
      (Q : ℝ≥0) * smudgingError d B_e B_sm :=
  Game.advantage_bind_le_of_closeTo
    (multiReplicated_closeTo A hempty S hS scale s cts targets errs hphase he C hC) _

end MultiReplicated

/-! #### Exact 1D Smudging Tightness and `≥ 1` Regime Break -/

private theorem polySmudging_1d_succProb_unshifted (B_sm : ℕ) :
    Game.succProbability
      ((polyUniformPMF 1 B_sm).map fun p : Negacyclic ℤ 1 => decide ((B_sm : ℤ) < p.coeffs 0)) =
      0 := by
  have hfalse : (polyUniformPMF 1 B_sm).map
      (fun p : Negacyclic ℤ 1 => decide ((B_sm : ℤ) < p.coeffs 0)) = PMF.pure false := by
    rw [← PMF.bind_pure_comp]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun p hp => ?_
    have hbd := (mem_support_polyUniformPMF 1 B_sm p).mp hp 0
    have hnot : ¬ ((B_sm : ℤ) < p.coeffs 0) := by linarith [(abs_le.mp hbd).2]
    simp [hnot]
  rw [hfalse]
  simp [Game.succProbability]

private theorem polySmudging_1d_shifted_true (B_e B_sm : ℕ) :
    let e : Negacyclic ℤ 1 := Negacyclic.ofCoeffs fun _ => (B_e : ℤ)
    let N := 2 * B_sm + 1
    Game.succProbability
      (((polyUniformPMF 1 B_sm).map (· + e)).map fun p => decide ((B_sm : ℤ) < p.coeffs 0)) =
      (((Finset.univ.filter fun x : ZMod N => N ≤ x.val + B_e).card : ℕ) : ℝ≥0) / (N : ℝ≥0) := by
  intro e N
  have : NeZero N := ⟨by positivity⟩
  let pred : ZMod N → Bool := fun x => decide (N ≤ x.val + B_e)
  have hlaw : ((polyUniformPMF 1 B_sm).map (· + e)).map
      (fun p => decide ((B_sm : ℤ) < p.coeffs 0)) =
      (PMF.uniformOfFintype (ZMod N)).map pred := by
    unfold polyUniformPMF sampleBox
    rw [ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    relabel_uniform (Equiv.funUnique (Fin 1) (ZMod N)) with x
    simp only [Function.comp_apply, Equiv.funUnique_apply, Fin.default_eq_zero,
      Negacyclic.coeffs_add, Pi.add_apply, e, pred]
    congr 1
    exact propext (by omega)
  rw [hlaw]
  classical
  have hmass : ((PMF.uniformOfFintype (ZMod N)).map pred) true =
      (((Finset.univ.filter fun x : ZMod N => N ≤ x.val + B_e).card : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) := by
    have hfilt : (Finset.univ.filter fun x : ZMod N => x ∈ pred ⁻¹' {true}) =
        Finset.univ.filter fun x : ZMod N => N ≤ x.val + B_e := by
      ext x; simp [pred]
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_uniformOfFintype, ZMod.card, div_eq_mul_inv, mul_comm, hfilt, mul_comm]
  ennreal_to_nnreal [Game.succProbability] using hmass

/-- Exact 1D tightness of polynomial noise smudging: for `d = 1` and `B_e ≤ 2 * B_sm + 1`, the
threshold test `p.coeffs 0 > B_sm` achieves exact `Game.advantage = smudgingError 1 B_e B_sm`. -/
theorem polySmudging_advantage_eq_of_le {B_e B_sm : ℕ} (hle : B_e ≤ 2 * B_sm + 1) :
    let e : Negacyclic ℤ 1 := Negacyclic.ofCoeffs fun _ => (B_e : ℤ)
    let test : Negacyclic ℤ 1 → Bool := fun p => decide ((B_sm : ℤ) < p.coeffs 0)
    Game.advantage ((polyUniformPMF 1 B_sm).map test)
        (((polyUniformPMF 1 B_sm).map (· + e)).map test) =
      smudgingError 1 B_e B_sm := by
  intro e test
  set N := 2 * B_sm + 1
  have : NeZero N := ⟨by positivity⟩
  have hcard : (Finset.univ.filter fun x : ZMod N => N ≤ x.val + B_e).card = B_e := by
    have hinj : Set.InjOn (fun x : ZMod N => x.val) (Finset.univ.filter fun x : ZMod N =>
        N ≤ x.val + B_e) := fun x _ y _ h => ZMod.val_injective N h
    have himg : (Finset.univ.filter fun x : ZMod N => N ≤ x.val + B_e).image ZMod.val =
        Finset.Ico (N - B_e) N := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨by omega, ZMod.val_lt x⟩
      · rintro ⟨hk1, hk2⟩
        refine ⟨(k : ZMod N), ?_, ZMod.val_natCast_of_lt hk2⟩
        rw [ZMod.val_natCast_of_lt hk2]
        omega
    rw [← Finset.card_image_of_injOn hinj, himg, Nat.card_Ico]
    omega
  rw [Game.advantage, polySmudging_1d_succProb_unshifted, polySmudging_1d_shifted_true, hcard,
    NNReal.nnDist_eq]
  simp [smudgingError]

/-- Exact `= 1` break of 1D smudging outside the `< 1` regime (`2 * B_sm + 1 ≤ B_e`): the threshold
test separates `polyUniformPMF 1 B_sm` from its `+ B_e` shift with `Game.advantage = 1`. -/
theorem polySmudging_advantage_eq_one_of_ge {B_e B_sm : ℕ} (hge : 2 * B_sm + 1 ≤ B_e) :
    let e : Negacyclic ℤ 1 := Negacyclic.ofCoeffs fun _ => (B_e : ℤ)
    let test : Negacyclic ℤ 1 → Bool := fun p => decide ((B_sm : ℤ) < p.coeffs 0)
    Game.advantage ((polyUniformPMF 1 B_sm).map test)
        (((polyUniformPMF 1 B_sm).map (· + e)).map test) = 1 := by
  intro e test
  set N := 2 * B_sm + 1
  have : NeZero N := ⟨by positivity⟩
  have hcard : (Finset.univ.filter fun x : ZMod N => N ≤ x.val + B_e).card = N := by
    have hall : Finset.univ.filter (fun x : ZMod N => N ≤ x.val + B_e) = Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [hall, Finset.card_univ, ZMod.card]
  rw [Game.advantage, polySmudging_1d_succProb_unshifted, polySmudging_1d_shifted_true, hcard,
    NNReal.nnDist_eq]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  apply NNReal.coe_injective
  push_cast
  simp [N]


/-! #### Zero-Smudging (`B_sm = 0`) Exact `Game.advantage = 1` Breaks -/

private theorem polyUniformPMF_zero_eq_pure (d : ℕ) :
    polyUniformPMF d 0 = PMF.pure 0 := by
  ext p
  rw [polyUniformPMF_apply, PMF.pure_apply]
  by_cases hp : p = 0
  · subst hp; simp
  · have hex : ∃ i : Fin d, ¬ p.coeffs i = 0 := by
      by_contra h
      push Not at h
      exact hp (Negacyclic.ext (funext h))
    simpa [hp] using hex

private theorem piFintype_polyUniformPMF_zero {ι : Type*} [Fintype ι] (d : ℕ) :
    (piFintype fun _ : ι => polyUniformPMF d 0) = PMF.pure (fun _ => 0) := by
  simp_rw [polyUniformPMF_zero_eq_pure]
  ext f
  rw [piFintype_apply, PMF.pure_apply]
  by_cases hf : f = fun _ => 0
  · subst hf; simp
  · rw [ite_eq_right hf]
    obtain ⟨i, hi⟩ : ∃ i : ι, f i ≠ 0 := by
      by_contra hall; push Not at hall; exact hf (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [PMF.pure_apply, hi])

private theorem piFin_pure {Q : ℕ} {α : Type} (f : Fin Q → α) :
    (PMF.piFin fun k : Fin Q => PMF.pure (f k)) = PMF.pure f := by
  ext g
  rw [PMF.piFin_apply, PMF.pure_apply]
  by_cases h : g = f
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨k, hk⟩ : ∃ k : Fin Q, g k ≠ f k := by
      by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [PMF.pure_apply, hk])

private theorem sum_sdiff_erase_pivot {ι G : Type*} [DecidableEq ι] [AddCommMonoid G]
    (D : Finset ι) {p : ι} (hp : p ∈ D) (pivot : G)
    (f : (x : ι) → x ∈ D → x ≠ p → G) :
    (∑ i : ↥D, if hi : i.val = p then pivot else f i.val i.property hi) =
      pivot + ∑ j : ↥(D.erase p),
        f j.val (Finset.mem_erase.mp j.property).2 (Finset.mem_erase.mp j.property).1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨p, hp⟩ : ↥D))]
  simp only [dite_true]
  refine congrArg (pivot + ·) ?_
  let eqv : ↥(Finset.univ.erase (⟨p, hp⟩ : ↥D)) ≃ ↥(D.erase p) :=
    { toFun := fun ⟨x, hx⟩ => ⟨x.val, Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h), x.property⟩⟩
      invFun := fun ⟨x, hx⟩ => ⟨⟨x, (Finset.mem_erase.mp hx).2⟩, Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hx).1 (congrArg Subtype.val h), Finset.mem_univ _⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Finset.sum_attach (Finset.univ.erase (⟨p, hp⟩ : ↥D))]
  refine Fintype.sum_equiv eqv _ _ fun ⟨x, hx⟩ => ?_
  have hne : x.val ≠ p := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
  simp only [hne, ↓reduceDIte]
  dsimp only [eqv]
  rfl

/-- Typed zero-smudging break for `Q`-ciphertext shared-key additive `n`-of-`n` partial decryption:
when `B_sm = 0` and any ciphertext `k₀ : Fin Q` satisfies `castPoly (scale • e) ≠ 0`, combining
corrupt shares and honest partial decryptions distinguishes real from simulated transcripts with
exact `Game.advantage = 1` for EVERY `cts` and EVERY proper coalition `C ≠ Finset.univ`. -/
theorem multiAdditive_zeroSmudging_advantage_eq_one {d q n Q : ℕ} [NeZero q]
    (scale : ℤ) (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d)
    (k₀ : Fin Q) (e : Negacyclic ℤ d)
    (hphase : (cts k₀).phase s = targets k₀ + castPoly (scale • e))
    (hne : castPoly (q := q) (scale • e) ≠ 0)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    let test : MultiAdditiveView d q Q C → Bool := fun v =>
      decide ((cts k₀).body - (∑ i : C, (cts k₀).mask * v.1 i) -
        (∑ i : ↥(Finset.univ \ C), v.2 k₀ i) ≠ targets k₀)
    Game.advantage ((multiAdditiveReal scale 0 s cts C).map test)
        ((multiAdditiveSim scale 0 cts targets C hC).map test) = 1 := by
  intro test
  have : NeZero n := ⟨fun hn => by
    subst hn
    exact hC (Finset.eq_univ_of_forall fun x => x.elim0)⟩
  have hreal : (multiAdditiveReal scale 0 s cts C).map test = PMF.pure true := by
    unfold multiAdditiveReal
    simp_rw [piFintype_polyUniformPMF_zero, PMF.pure_map, piFin_pure, PMF.pure_map, PMF.map_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun shares hsh => ?_
    rw [PMF.pure_map]
    have hsum := ProbComp.sum_sampleAdditiveShares s hsh
    have htot : (∑ i : C, (cts k₀).mask * shares i.val) +
        (∑ i : ↥(Finset.univ \ C), partialScaled scale (cts k₀) (shares i.val) 0) =
        (cts k₀).mask * s := by
      simp_rw [fun i : ↥(Finset.univ \ C) => show partialScaled scale (cts k₀) (shares i.val) 0 =
        (cts k₀).mask * shares i.val by simp [partialScaled]]
      rw [Finset.sum_coe_sort C (fun i => (cts k₀).mask * shares i),
        Finset.sum_coe_sort (Finset.univ \ C) (fun i => (cts k₀).mask * shares i),
        add_comm, Finset.sum_sdiff (Finset.subset_univ C), ← Finset.mul_sum, hsum]
    have hval : (cts k₀).body - (∑ i : C, (cts k₀).mask * shares i.val) -
        (∑ i : ↥(Finset.univ \ C), partialScaled scale (cts k₀) (shares i.val) 0) =
        targets k₀ + castPoly (scale • e) := by rw [sub_sub, htot]; exact hphase
    dsimp only [test]
    rw [hval]
    exact congrArg PMF.pure (decide_eq_true_eq.mpr
      (by simpa only [ne_eq, add_eq_left] using hne))
  have hsim : (multiAdditiveSim scale 0 cts targets C hC).map test = PMF.pure false := by
    unfold multiAdditiveSim
    simp_rw [piFintype_polyUniformPMF_zero, PMF.pure_map, piFin_pure, PMF.pure_map, PMF.map_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun s_C _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun s_rem _ => ?_
    rw [PMF.pure_map]
    have hhstar : canonHonest C hC ∈ Finset.univ \ C := Finset.min'_mem _ _
    have hsum_hon : (∑ i : ↥(Finset.univ \ C),
        if hi : i.val = canonHonest C hC then
          (cts k₀).body - targets k₀ - (∑ j : C, (cts k₀).mask * s_C j) -
            (∑ j : ↥((Finset.univ \ C).erase (canonHonest C hC)), (cts k₀).mask * s_rem j) +
            castPoly (scale • (0 : Negacyclic ℤ d))
        else partialScaled scale (cts k₀)
          (s_rem ⟨i.val, Finset.mem_erase.mpr ⟨hi, i.property⟩⟩) 0) =
        (cts k₀).body - targets k₀ - (∑ j : C, (cts k₀).mask * s_C j) := by
      simp_rw [smul_zero, map_zero, add_zero]
      rw [sum_sdiff_erase_pivot (Finset.univ \ C) hhstar _
        (fun x hx hne' => partialScaled scale (cts k₀)
          (s_rem ⟨x, Finset.mem_erase.mpr ⟨hne', hx⟩⟩) 0)]
      have hrest : (∑ j : ↥((Finset.univ \ C).erase (canonHonest C hC)),
          partialScaled scale (cts k₀)
            (s_rem ⟨j.val, Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp j.property).1, (Finset.mem_erase.mp j.property).2⟩⟩) 0) =
          ∑ j : ↥((Finset.univ \ C).erase (canonHonest C hC)), (cts k₀).mask * s_rem j :=
        Finset.sum_congr rfl fun j _ => by simp [partialScaled]
      rw [hrest]; abel
    dsimp only [test]
    rw [hsum_hon]
    simp
  rw [hreal, hsim]; simp [Game.advantage, Game.succProbability]

/-- First-honest-row characterization at `Q = 1, B_sm = 0, mask = 0`: every honest partial
decryption in the real game is `0`, while the simulated honest row contains a nonzero entry
whenever `castPoly (scale • e) ≠ 0`. -/
theorem multiAdditive_zeroSmudging_firstRowAllZero_eq_pure {d q n : ℕ} [NeZero q]
    (scale : ℤ) (s : Negacyclic (ZMod q) d)
    (target_pub : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d)
    (hne : castPoly (q := q) (scale • e) ≠ 0)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    let cts : Fin 1 → Ciphertext d q := fun _ => ⟨0, target_pub + castPoly (scale • e)⟩
    let pred : MultiAdditiveView d q 1 C → Bool := fun v =>
      decide (∀ i : ↥(Finset.univ \ C), ∀ k : Fin d, (v.2 0 i).coeffs k = 0)
    (multiAdditiveReal scale 0 s cts C).map pred = PMF.pure true ∧
      (multiAdditiveSim scale 0 cts (fun _ => target_pub) C hC).map pred = PMF.pure false := by
  intro cts pred
  refine ⟨?_, ?_⟩
  · unfold multiAdditiveReal
    simp_rw [piFintype_polyUniformPMF_zero, PMF.pure_map, piFin_pure, PMF.pure_map, PMF.map_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
    rw [PMF.pure_map]
    refine congrArg PMF.pure (decide_eq_true_eq.mpr fun i k => by simp [partialScaled, cts])
  · unfold multiAdditiveSim
    simp_rw [piFintype_polyUniformPMF_zero, PMF.pure_map, piFin_pure, PMF.pure_map, PMF.map_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
    rw [PMF.pure_map]
    refine congrArg PMF.pure (decide_eq_false ?_)
    intro hall
    apply hne
    ext k
    have hk := hall ⟨canonHonest C hC, Finset.min'_mem _ _⟩ k
    simpa [cts] using hk

private theorem repEff_corrupt_eq {Party : Type} [Fintype Party] [DecidableEq Party]
    {G : Type*} [AddCommGroup G] (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (C : Finset Party) (hC : ¬ A.authorized C)
    (vis : (T : visibleShares A C) → G)
    (hid_rem : (T : ↥((hiddenShares A C).erase (canonHidden A C hC))) → G)
    {i : Party} (hi : i ∈ S ∩ C) :
    replicatedEffectiveShare A S hS i (replicateView A C vis ⟨i, (Finset.mem_inter.mp hi).2⟩) =
      repEff A S hS C hC vis hid_rem i := by
  let Tstar := canonHidden A C hC
  have hTstar_mem := (mem_hiddenShares A C Tstar).mp (canonHidden_mem A C hC)
  have hne_star : replicatedOwner A S hS ⟨Tstar, hTstar_mem.1⟩ ≠ i := fun h =>
    replicatedOwner_not_mem A S hS _ (h ▸ hTstar_mem.2 (Finset.mem_inter.mp hi).2)
  simp only [replicatedEffectiveShare, replicateView, repEff]
  rw [sum_maxUnqual_split A Tstar hTstar_mem.1]
  simp only [hne_star, ↓reduceDIte, zero_add]
  refine Finset.sum_congr rfl fun U _ => ?_
  by_cases hown : replicatedOwner A S hS ⟨U.val, (Finset.mem_erase.mp U.property).2⟩ = i
  · have hvis := (mem_visibleShares_iff_exists A C U.val).mpr ⟨(Finset.mem_erase.mp U.property).2,
      i, (Finset.mem_inter.mp hi).2, hown ▸ replicatedOwner_not_mem A S hS _⟩
    simp [hown, replicatedPivotVal, hvis]
  · simp [hown]

private theorem sum_erase_eq_inter_add_sdiff {Party G : Type*} [DecidableEq Party]
    [AddCommMonoid G] (S C : Finset Party) {p : Party} (hp : p ∈ S \ C) (f : Party → G) :
    ∑ j ∈ S.erase p, f j = (∑ i ∈ S ∩ C, f i) + ∑ i ∈ (S \ C).erase p, f i := by
  have hunion : (S ∩ C) ∪ (S \ C).erase p = S.erase p := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_erase, Finset.mem_sdiff]
    constructor
    · rintro (⟨hxS, hxC⟩ | ⟨hxne, hxS, _⟩)
      · exact ⟨fun h => (Finset.mem_sdiff.mp hp).2 (h ▸ hxC), hxS⟩
      · exact ⟨hxne, hxS⟩
    · rintro ⟨hxne, hxS⟩
      by_cases hxC : x ∈ C
      · exact Or.inl ⟨hxS, hxC⟩
      · exact Or.inr ⟨hxne, hxS, hxC⟩
  rw [← hunion, Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 =>
    (Finset.mem_sdiff.mp (Finset.mem_erase.mp hx2).2).2 (Finset.mem_inter.mp hx1).2)]

/-- Typed zero-smudging break for `Q`-ciphertext shared-key replicated-SS partial decryption:
when `B_sm = 0` and any ciphertext `k₀ : Fin Q` satisfies `castPoly (scale • e) ≠ 0`, combining
corrupt effective shares and honest partial decryptions over `S` achieves exact
`Game.advantage = 1`. -/
theorem multiReplicated_zeroSmudging_advantage_eq_one {Party : Type} [Fintype Party]
    [DecidableEq Party] {d q Q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ) (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d)
    (k₀ : Fin Q) (e : Negacyclic ℤ d)
    (hphase : (cts k₀).phase s = targets k₀ + castPoly (scale • e))
    (hne : castPoly (q := q) (scale • e) ≠ 0)
    (C : Finset Party) (hC : ¬ A.authorized C) :
    let test : MultiReplicatedView A d q Q S C → Bool := fun v =>
      decide ((cts k₀).body - (∑ i ∈ S ∩ C, (cts k₀).mask *
        if h : i ∈ C then replicatedEffectiveShare A S hS i (v.1 ⟨i, h⟩) else 0) -
        (∑ i : ↥(S \ C), v.2 k₀ i) ≠ targets k₀)
    Game.advantage ((multiReplicatedReal A hempty S hS scale 0 s cts C).map test)
        ((multiReplicatedSim A S hS scale 0 cts targets C hC).map test) = 1 := by
  intro test
  have hreal : (multiReplicatedReal A hempty S hS scale 0 s cts C).map test = PMF.pure true := by
    unfold multiReplicatedReal
    simp_rw [piFintype_polyUniformPMF_zero, PMF.pure_map, piFin_pure, PMF.pure_map, PMF.map_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun r _ => ?_
    rw [PMF.pure_map]
    let eff : Party → Negacyclic (ZMod q) d := fun i => replicatedEffectiveShare A S hS i
      ((replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i)
    have h1 : (∑ i ∈ S ∩ C, (cts k₀).mask * if h : i ∈ C then eff i else 0) =
        ∑ i ∈ S ∩ C, (cts k₀).mask * eff i :=
      Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_inter.mp hi).2]
    have h2 : (∑ i : ↥(S \ C), partialScaled scale (cts k₀) (eff i.val) 0) =
        ∑ i ∈ S \ C, (cts k₀).mask * eff i := by
      rw [← Finset.sum_coe_sort (S \ C) (fun i => (cts k₀).mask * eff i)]
      exact Finset.sum_congr rfl fun i _ => by simp [partialScaled]
    have hsplit : (∑ i ∈ S ∩ C, (cts k₀).mask * eff i) + (∑ i ∈ S \ C, (cts k₀).mask * eff i) =
        (cts k₀).mask * s := by
      rw [Finset.sum_inter_add_sum_sdiff S C (fun i => (cts k₀).mask * eff i), ← Finset.mul_sum,
        sum_replicatedEffectiveShare A hempty S hS r s]
    dsimp only [test]; rw [h1, h2, sub_sub, hsplit]
    have hph : (cts k₀).body - (cts k₀).mask * s = targets k₀ + castPoly (scale • e) := hphase
    rw [hph]
    exact congrArg PMF.pure (decide_eq_true_eq.mpr
      (by simpa only [ne_eq, add_eq_left] using hne))
  have hsim : (multiReplicatedSim A S hS scale 0 cts targets C hC).map test = PMF.pure false := by
    unfold multiReplicatedSim
    simp_rw [piFintype_polyUniformPMF_zero, PMF.pure_map, piFin_pure, PMF.pure_map, PMF.map_bind]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun vis _ =>
      Probability.PMF.bind_eq_pure_of_forall_mem_support fun hid_rem _ => ?_
    rw [PMF.pure_map]
    let hstar := replicatedOwner A S hS
      ⟨canonHidden A C hC, ((mem_hiddenShares A C _).mp (canonHidden_mem A C hC)).1⟩
    have hhstar : hstar ∈ S \ C := Finset.mem_sdiff.mpr ⟨replicatedOwner_mem A S hS _,
      fun hiC => replicatedOwner_not_mem A S hS _
        (((mem_hiddenShares A C _).mp (canonHidden_mem A C hC)).2 hiC)⟩
    let eff := repEff (G := Negacyclic (ZMod q) d) A S hS C hC vis hid_rem
    have h1 : (∑ i ∈ S ∩ C, (cts k₀).mask * if h : i ∈ C then
        replicatedEffectiveShare A S hS i (replicateView A C vis ⟨i, h⟩) else 0) =
        ∑ i ∈ S ∩ C, (cts k₀).mask * eff i := Finset.sum_congr rfl fun i hi => by
      simp only [(Finset.mem_inter.mp hi).2, ↓reduceDIte, eff,
        repEff_corrupt_eq A S hS C hC vis hid_rem hi]
    have h2 : (∑ i : ↥(S \ C), if i.val = hstar then (cts k₀).body - targets k₀ -
        (∑ j ∈ S.erase hstar, (cts k₀).mask * eff j) + castPoly (scale • (0 : Negacyclic ℤ d))
        else partialScaled scale (cts k₀) (eff i.val) 0) =
        (cts k₀).body - targets k₀ - (∑ i ∈ S ∩ C, (cts k₀).mask * eff i) := by
      simp_rw [smul_zero, map_zero, add_zero, ← dite_eq_ite]
      rw [sum_sdiff_erase_pivot (S \ C) hhstar _
          (fun i _ _ => partialScaled scale (cts k₀) (eff i) 0),
        Finset.sum_coe_sort ((S \ C).erase hstar) (fun i => partialScaled scale (cts k₀) (eff i) 0),
        sum_erase_eq_inter_add_sdiff S C hhstar (fun j => (cts k₀).mask * eff j)]
      have hrest : (∑ i ∈ (S \ C).erase hstar, partialScaled scale (cts k₀) (eff i) 0) =
          ∑ i ∈ (S \ C).erase hstar, (cts k₀).mask * eff i :=
        Finset.sum_congr rfl fun _ _ => by simp [partialScaled]
      rw [hrest]; abel
    dsimp only [test]; rw [h1, h2]; simp
  rw [hreal, hsim]; simp [Game.advantage, Game.succProbability]

end Cslib.Crypto.RLWE.ThresholdFHE
