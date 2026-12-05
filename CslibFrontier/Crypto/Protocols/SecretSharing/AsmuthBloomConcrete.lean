/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.AsmuthBloom
-- Reads the unexposed `asmuthBloomShareDist` body from unmodified `AsmuthBloom.lean`.
import all CslibFrontier.Crypto.Protocols.SecretSharing.AsmuthBloom
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.PMFSwap

/-!
# Concrete statistical privacy and threshold attacks for Asmuth–Bloom and Mignotte sharing

`CslibFrontier.Crypto.Protocols.SecretSharing.AsmuthBloom` bounds the finite statistical
distance between Asmuth–Bloom share distributions (`asmuthBloom_dist_le_min`,
`asmuthBloom_dist_le_topProd_div_two_of_lt`, `asmuthBloomShareDist_eq_of_dvd`) and proves Chinese
remainder reconstruction on authorized sets (`asmuthBloomReconstruct_asmuthBloomShare`). This
module packages those bounds into `Cslib.Crypto.Game.IndistinguishableWithin` statements and pairs
them with explicit deterministic distinguishers attaining advantage `1`.

* **Asmuth–Bloom statistical privacy:** For any coalition `U`, arbitrary distinguishers (of any
  resource class `Within`) achieve advantage at most
  `min (A % M_U) (M_U - A % M_U) / A`, where `A = params.liftBound` and
  `M_U = ∏ i ∈ U, params.modulus i` (`asmuthBloom_indistinguishableWithin_min`). For every
  unauthorized coalition `U.card < params.threshold`, this specializes to `(params.topProd / 2) / A`
  (`asmuthBloom_indistinguishableWithin_of_lt`), and collapses to exact `0`-error privacy whenever
  `M_U ∣ A` (`asmuthBloom_indistinguishableWithin_of_dvd`).
* **Uniform-secret unpredictability:** When the secret is drawn uniformly from `ZMod secretMod`,
  no adversary given an unauthorized coalition's shares predicts the secret with probability above
  `(params.secretMod : ℝ≥0)⁻¹ + (params.topProd / 2 : ℕ) / A`
  (`asmuthBloom_succWithin_predict`).
* **Threshold sharpness:** On any authorized coalition `params.threshold ≤ U.card`, CRT
  reconstruction gives a distinguisher `asmuthBloomReconstructTest` attaining advantage `1`
  between distinct secrets (`advantage_asmuthBloomShareGame_reconstructTest`) and refuting
  `Game.IndistinguishableWithin` below `1` for every class admitting it
  (`not_indistinguishableWithin_asmuthBloom`).
* **Contrast with Mignotte sharing:** Deterministic Mignotte sharing ([Mignotte1982]) has no
  blinding nonce, so even a single party `i` whose residue `s % m i` differs between two secrets
  distinguishes them with advantage `1` (`advantage_mignotteSingleShareGame_eq_one`,
  `not_indistinguishableWithin_mignotteSingleShare`), whereas single shares in Asmuth–Bloom remain
  statistically private.

All statements are information-theoretic and apply no computational hardness assumption.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.asmuthBloomShareGame`: distinguisher game on Asmuth–Bloom
  coalition shares.
* `Cslib.Crypto.Protocols.SecretSharing.asmuthBloomReconstructTest`: CRT threshold
  reconstruction test.
* `Cslib.Crypto.Protocols.SecretSharing.asmuthBloomPredictGame`: random-secret prediction game
  on coalition shares.
* `Cslib.Crypto.Protocols.SecretSharing.mignotteSingleShareGame`,
  `Cslib.Crypto.Protocols.SecretSharing.mignotteSingleShareTest`: single-share distinguishing game
  and residue test for deterministic Mignotte sharing.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.asmuthBloom_indistinguishableWithin_min`,
  `Cslib.Crypto.Protocols.SecretSharing.asmuthBloom_indistinguishableWithin_of_lt`,
  `Cslib.Crypto.Protocols.SecretSharing.asmuthBloom_indistinguishableWithin_of_dvd`:
  concrete `Game.IndistinguishableWithin` bounds for Asmuth–Bloom sharing.
* `Cslib.Crypto.Protocols.SecretSharing.asmuthBloom_succWithin_predict`: secret-unpredictability
  bound on unauthorized coalitions via `Game.SuccWithin`.
* `Cslib.Crypto.Protocols.SecretSharing.advantage_asmuthBloomShareGame_reconstructTest`,
  `Cslib.Crypto.Protocols.SecretSharing.not_indistinguishableWithin_asmuthBloom`: exact
  advantage `1` and threshold refutation on authorized coalitions.
* `Cslib.Crypto.Protocols.SecretSharing.advantage_mignotteSingleShareGame_eq_one`,
  `Cslib.Crypto.Protocols.SecretSharing.not_indistinguishableWithin_mignotteSingleShare`:
  exact advantage `1` and single-share leakage refutation for Mignotte sharing.

## References

* [M. Mignotte, *How to Share a Secret*][Mignotte1982] (via
  `CslibFrontier/Crypto/Protocols/SecretSharing/AsmuthBloom.lean`).
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib Cslib.Probability
open scoped NNReal ENNReal Cslib.Probability.PMF

section Helpers

private theorem advantage_bind_le_div_of_dist_le {α : Type} [Fintype α] {μ ν : PMF α}
    {a b : ℕ} (h : dist μ ν ≤ (a : ℝ) / (b : ℝ)) (test : α → Game) :
    Game.advantage (μ.bind test) (ν.bind test) ≤ (a : ℝ≥0) / (b : ℝ≥0) := by
  have hc : CloseTo μ ν (ENNReal.ofReal ((a : ℝ) / (b : ℝ))) := closeTo_of_dist_le_ofReal h
  have hcast : (((a : ℝ≥0) / (b : ℝ≥0) : ℝ≥0) : ℝ) = (a : ℝ) / (b : ℝ) := by
    push_cast
    rfl
  rw [← hcast, ENNReal.ofReal_coe_nnreal] at hc
  exact Game.advantage_bind_le_of_closeTo hc test

end Helpers

section AsmuthBloom

variable {Resource : Type*} {n : ℕ → ℕ}

/-- The coalition share view in Asmuth–Bloom sharing of `s κ` for coalition `U κ`, judged by `D κ`.
-/
@[expose] noncomputable def asmuthBloomShareGame (params : ∀ κ, AsmuthBloomParams (n κ))
    (U : ∀ κ, Finset (Fin (n κ))) (s : ∀ κ, ZMod (params κ).secretMod)
    (D : (κ : ℕ) → ((i : U κ) → ZMod ((params κ).modulus i.val)) → ProbComp Bool) (κ : ℕ) :
    Game :=
  (asmuthBloomShareDist (params κ) (U κ) (s κ)).bind fun v => (D κ v).eval

/-- **General remainder statistical-privacy bound for Asmuth–Bloom sharing.** Every distinguisher
class achieves advantage at most `min (A % M_U) (M_U - A % M_U) / A`, where `A = liftBound` and
`M_U = ∏ i ∈ U, m_i`. -/
theorem asmuthBloom_indistinguishableWithin_min (params : ∀ κ, AsmuthBloomParams (n κ))
    (U : ∀ κ, Finset (Fin (n κ))) (s₀ s₁ : ∀ κ, ZMod (params κ).secretMod)
    (Within : ℕ → Resource →
      ((κ : ℕ) → ((i : U κ) → ZMod ((params κ).modulus i.val)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (asmuthBloomShareGame params U s₀)
      (asmuthBloomShareGame params U s₁) Within
      (fun κ _ =>
        let M := ∏ i ∈ U κ, (params κ).modulus i
        let A := (params κ).liftBound
        ((min (A % M) (M - A % M) : ℕ) : ℝ≥0) / (A : ℝ≥0)) := fun κ _ D _ =>
  advantage_bind_le_div_of_dist_le (asmuthBloom_dist_le_min (params κ) (U κ) (s₀ κ) (s₁ κ))
    fun v => (D κ v).eval

/-- **Unauthorized-threshold privacy for Asmuth–Bloom sharing.** Any coalition strictly below
`params.threshold` has distinguishing advantage at most `(params.topProd / 2) / params.liftBound`
against every class of distinguishers. -/
theorem asmuthBloom_indistinguishableWithin_of_lt (params : ∀ κ, AsmuthBloomParams (n κ))
    (U : ∀ κ, Finset (Fin (n κ))) (hU : ∀ κ, (U κ).card < (params κ).threshold)
    (s₀ s₁ : ∀ κ, ZMod (params κ).secretMod)
    (Within : ℕ → Resource →
      ((κ : ℕ) → ((i : U κ) → ZMod ((params κ).modulus i.val)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (asmuthBloomShareGame params U s₀)
      (asmuthBloomShareGame params U s₁) Within
      (fun κ _ => (((params κ).topProd / 2 : ℕ) : ℝ≥0) / ((params κ).liftBound : ℝ≥0)) :=
  fun κ _ D _ =>
    advantage_bind_le_div_of_dist_le
      (asmuthBloom_dist_le_topProd_div_two_of_lt (params κ) (U κ) (hU κ) (s₀ κ) (s₁ κ))
      fun v => (D κ v).eval

/-- **Exact zero-error privacy under divisibility.** Whenever the coalition's modulus product
divides `params.liftBound`, every distinguisher class has exact advantage `0`. -/
theorem asmuthBloom_indistinguishableWithin_of_dvd (params : ∀ κ, AsmuthBloomParams (n κ))
    (U : ∀ κ, Finset (Fin (n κ)))
    (hdvd : ∀ κ, ∏ i ∈ U κ, (params κ).modulus i ∣ (params κ).liftBound)
    (s₀ s₁ : ∀ κ, ZMod (params κ).secretMod)
    (Within : ℕ → Resource →
      ((κ : ℕ) → ((i : U κ) → ZMod ((params κ).modulus i.val)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (asmuthBloomShareGame params U s₀)
      (asmuthBloomShareGame params U s₁) Within (fun _ _ => 0) := fun κ _ D _ =>
  le_of_eq (by
    rw [asmuthBloomShareGame, asmuthBloomShareGame,
      asmuthBloomShareDist_eq_of_dvd (params κ) (U κ) (hdvd κ) (s₀ κ) (s₁ κ)]
    exact Game.advantage_self _)

/-- The CRT reconstruction distinguisher: computes `asmuthBloomReconstruct` on the coalition's
shares and tests equality with `target κ`. -/
@[expose] noncomputable def asmuthBloomReconstructTest (params : ∀ κ, AsmuthBloomParams (n κ))
    (U : ∀ κ, Finset (Fin (n κ))) (target : ∀ κ, ZMod (params κ).secretMod) (κ : ℕ)
    (v : (i : U κ) → ZMod ((params κ).modulus i.val)) : ProbComp Bool :=
  pure (decide (asmuthBloomReconstruct (params κ) (U κ) v = target κ))

/-- **Privacy fails at threshold.** On any authorized coalition `params.threshold ≤ U.card`, CRT
reconstruction distinguishes `s₀ κ` from any other secret `s₁ κ ≠ s₀ κ` with advantage `1`. -/
theorem advantage_asmuthBloomShareGame_reconstructTest (params : ∀ κ, AsmuthBloomParams (n κ))
    (U : ∀ κ, Finset (Fin (n κ))) (s₀ s₁ : ∀ κ, ZMod (params κ).secretMod) (κ : ℕ)
    (hU : (params κ).threshold ≤ (U κ).card) (hne : s₁ κ ≠ s₀ κ) :
    Game.advantage (asmuthBloomShareGame params U s₀ (asmuthBloomReconstructTest params U s₀) κ)
      (asmuthBloomShareGame params U s₁ (asmuthBloomReconstructTest params U s₀) κ) = 1 := by
  have hcollapse : ∀ s : ZMod (params κ).secretMod,
      (asmuthBloomShareDist (params κ) (U κ) s).bind
        (fun v => (asmuthBloomReconstructTest params U s₀ κ v).eval) =
        PMF.pure (decide (s = s₀ κ)) := fun s => by
    have : Nonempty (Fin (params κ).liftBound) := ⟨⟨0, (params κ).liftBound_pos⟩⟩
    unfold asmuthBloomShareDist
    rw [PMF.bind_map]
    conv_lhs =>
      arg 2
      ext α
      dsimp only [Function.comp_def, asmuthBloomReconstructTest]
      rw [ProbComp.eval_pure, asmuthBloomReconstruct_asmuthBloomShare (params κ) (U κ) hU s α]
    exact PMF.bind_const _ _
  rw [asmuthBloomShareGame, asmuthBloomShareGame, hcollapse, hcollapse,
    decide_eq_true_eq.mpr rfl, decide_eq_false_iff_not.mpr hne]
  simp [Game.advantage, Game.succProbability]

/-- **Threshold refutation for arbitrary resource classes.** Any resource class `Within` admitting
`asmuthBloomReconstructTest` fails `Game.IndistinguishableWithin` for every bound `< 1` on an
authorized coalition separating `s₀ κ` from `s₁ κ`. -/
theorem not_indistinguishableWithin_asmuthBloom (params : ∀ κ, AsmuthBloomParams (n κ))
    (U : ∀ κ, Finset (Fin (n κ))) (s₀ s₁ : ∀ κ, ZMod (params κ).secretMod)
    (Within : ℕ → Resource →
      ((κ : ℕ) → ((i : U κ) → ZMod ((params κ).modulus i.val)) → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (κ : ℕ) (r : Resource)
    (hU : (params κ).threshold ≤ (U κ).card) (hne : s₁ κ ≠ s₀ κ)
    (hA : Within κ r (asmuthBloomReconstructTest params U s₀)) (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin (asmuthBloomShareGame params U s₀)
      (asmuthBloomShareGame params U s₁) Within ε := by
  intro h
  have hle := h κ r (asmuthBloomReconstructTest params U s₀) hA
  rw [advantage_asmuthBloomShareGame_reconstructTest params U s₀ s₁ κ hU hne] at hle
  exact not_le_of_gt hε hle

/-- The uniform-secret prediction game on coalition `U κ`: a uniform secret `s` is shared, and the
adversary `A κ` wins when its guess equals `s`. -/
@[expose] noncomputable def asmuthBloomPredictGame (params : ∀ κ, AsmuthBloomParams (n κ))
    (U : ∀ κ, Finset (Fin (n κ)))
    (A : (κ : ℕ) → ((i : U κ) → ZMod ((params κ).modulus i.val)) →
      ProbComp (ZMod (params κ).secretMod))
    (κ : ℕ) : Game :=
  letI : NeZero (params κ).secretMod := ⟨(params κ).secretMod_pos.ne'⟩
  (PMF.uniformOfFintype (ZMod (params κ).secretMod)).bind fun s =>
    (asmuthBloomShareDist (params κ) (U κ) s).bind fun v =>
      (A κ v).eval.map fun s' => decide (s' = s)

private theorem succProbability_uniform_predict {α : Type} [Fintype α] [Nonempty α]
    [DecidableEq α] {β : Type} (μ_v : PMF β) (A : β → PMF α) :
    Game.succProbability
      ((PMF.uniformOfFintype α).bind fun s => μ_v.bind fun v =>
        (A v).map fun s' => decide (s' = s)) = (Fintype.card α : ℝ≥0)⁻¹ := by
  let invC : ℝ≥0∞ := (Fintype.card α : ℝ≥0∞)⁻¹
  have hrow : ∀ s' : α,
      ((PMF.uniformOfFintype α).map fun s => decide (s' = s)) true = invC := fun s' => by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single s']
    · simp [PMF.uniformOfFintype_apply, invC]
    · intro a _ ha
      simp [ha.symm]
    · intro h
      exact absurd (Finset.mem_univ s') h
  have hcomm :
      ((PMF.uniformOfFintype α).bind fun s => μ_v.bind fun v =>
          (A v).map fun s' => decide (s' = s)) =
        μ_v.bind fun v => (A v).bind fun s' =>
          (PMF.uniformOfFintype α).map fun s => decide (s' = s) := by
    pmf_swap
  rw [hcomm, Game.succProbability]
  have htrue :
      (μ_v.bind fun v => (A v).bind fun s' =>
          (PMF.uniformOfFintype α).map fun s => decide (s' = s)) true = invC := by
    rw [PMF.bind_apply]
    simp_rw [PMF.bind_apply, hrow, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
      ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [htrue, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- **Secret unpredictability on unauthorized coalitions.** Given fewer than `threshold` shares of
a uniform secret, every guessing adversary succeeds with probability at most
`1 / secretMod + (topProd / 2) / liftBound`. -/
theorem asmuthBloom_succWithin_predict (params : ∀ κ, AsmuthBloomParams (n κ))
    (U : ∀ κ, Finset (Fin (n κ))) (hU : ∀ κ, (U κ).card < (params κ).threshold)
    (Within : ℕ → Resource →
      ((κ : ℕ) → ((i : U κ) → ZMod ((params κ).modulus i.val)) →
        ProbComp (ZMod (params κ).secretMod)) → Prop) :
    Game.SuccWithin (asmuthBloomPredictGame params U) Within
      (fun κ _ => ((params κ).secretMod : ℝ≥0)⁻¹ +
        (((params κ).topProd / 2 : ℕ) : ℝ≥0) / ((params κ).liftBound : ℝ≥0)) := by
  intro κ _ A _
  let : NeZero (params κ).secretMod := ⟨(params κ).secretMod_pos.ne'⟩
  let err : ℝ≥0 := (((params κ).topProd / 2 : ℕ) : ℝ≥0) / ((params κ).liftBound : ℝ≥0)
  have herr_real : (err : ℝ) = ((params κ).topProd / 2 : ℕ) / ((params κ).liftBound : ℝ) := by
    dsimp [err]
    push_cast
    rfl
  let realJoint := (PMF.uniformOfFintype (ZMod (params κ).secretMod)).bind fun s =>
    (asmuthBloomShareDist (params κ) (U κ) s).map fun v => (s, v)
  let idealJoint := (PMF.uniformOfFintype (ZMod (params κ).secretMod)).bind fun s =>
    (asmuthBloomShareDist (params κ) (U κ) 0).map fun v => (s, v)
  have hclose : CloseTo realJoint idealJoint (err : ℝ≥0∞) := by
    refine CloseTo.bind_right (PMF.uniformOfFintype _) fun s _ => ?_
    have hmap : CloseTo (asmuthBloomShareDist (params κ) (U κ) s)
        (asmuthBloomShareDist (params κ) (U κ) 0) (err : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, herr_real]
      exact closeTo_of_dist_le_ofReal
        (asmuthBloom_dist_le_topProd_div_two_of_lt (params κ) (U κ) (hU κ) s 0)
    exact hmap.map fun v => (s, v)
  let test : ZMod (params κ).secretMod × ((i : U κ) → ZMod ((params κ).modulus i.val)) → Game :=
    fun ⟨s, v⟩ => (A κ v).eval.map fun s' => decide (s' = s)
  have hreal : asmuthBloomPredictGame params U A κ = realJoint.bind test := by
    simp only [asmuthBloomPredictGame, realJoint, test, pmf_norm]
  have hideal_eq :
      idealJoint.bind test =
        (PMF.uniformOfFintype (ZMod (params κ).secretMod)).bind fun s =>
          (asmuthBloomShareDist (params κ) (U κ) 0).bind fun v =>
            (A κ v).eval.map fun s' => decide (s' = s) := by
    simp only [idealJoint, test, pmf_norm]
  have hideal : Game.succProbability (idealJoint.bind test) = ((params κ).secretMod : ℝ≥0)⁻¹ := by
    rw [hideal_eq, succProbability_uniform_predict, ZMod.card]
  have hadv := Game.advantage_bind_le_of_closeTo hclose test
  rw [← hreal] at hadv
  calc
    Game.succProbability (asmuthBloomPredictGame params U A κ)
      ≤ Game.succProbability (idealJoint.bind test) +
          Game.advantage (asmuthBloomPredictGame params U A κ) (idealJoint.bind test) :=
        NNReal.le_add_nndist _ _
    _ ≤ ((params κ).secretMod : ℝ≥0)⁻¹ + err := by
      rw [hideal]
      exact add_le_add (le_refl _) hadv

end AsmuthBloom

section Mignotte

variable {Resource : Type*} {n : ℕ → ℕ}

/-- Single-party view game for deterministic Mignotte sharing of `s κ` at party `i κ`. -/
@[expose] noncomputable def mignotteSingleShareGame (mp : (κ : ℕ) → MignotteParams (n κ))
    (i : (κ : ℕ) → Fin (n κ)) (s : ℕ → ℕ)
    (D : (κ : ℕ) → ZMod ((mp κ).modulus (i κ)) → ProbComp Bool) (κ : ℕ) : Game :=
  (D κ (mignotteShare (mp κ) (s κ) (i κ))).eval

/-- Single-party residue distinguisher for deterministic Mignotte sharing. -/
@[expose] def mignotteSingleShareTest (mp : (κ : ℕ) → MignotteParams (n κ))
    (i : (κ : ℕ) → Fin (n κ)) (target : ℕ → ℕ) (κ : ℕ)
    (v : ZMod ((mp κ).modulus (i κ))) : ProbComp Bool :=
  pure (decide (v = mignotteShare (mp κ) (target κ) (i κ)))

/-- **Mignotte single-share leakage.** Whenever two secrets have distinct residues modulo a single
party `i κ`'s modulus, `mignotteSingleShareTest` achieves advantage `1` from that single share. -/
theorem advantage_mignotteSingleShareGame_eq_one (mp : (κ : ℕ) → MignotteParams (n κ))
    (i : (κ : ℕ) → Fin (n κ)) (s₀ s₁ : ℕ → ℕ) (κ : ℕ)
    (hne : mignotteShare (mp κ) (s₁ κ) (i κ) ≠ mignotteShare (mp κ) (s₀ κ) (i κ)) :
    Game.advantage (mignotteSingleShareGame mp i s₀ (mignotteSingleShareTest mp i s₀) κ)
      (mignotteSingleShareGame mp i s₁ (mignotteSingleShareTest mp i s₀) κ) = 1 := by
  have h₀ : mignotteSingleShareGame mp i s₀ (mignotteSingleShareTest mp i s₀) κ =
      PMF.pure true := by
    simp [mignotteSingleShareGame, mignotteSingleShareTest]
  have h₁ : mignotteSingleShareGame mp i s₁ (mignotteSingleShareTest mp i s₀) κ =
      PMF.pure false := by
    simp [mignotteSingleShareGame, mignotteSingleShareTest, hne]
  rw [h₀, h₁]
  simp [Game.advantage, Game.succProbability]

/-- **Single-share privacy refutation for Mignotte sharing.** Any resource class `Within`
admitting `mignotteSingleShareTest` fails `Game.IndistinguishableWithin` below `1` even for a
single party's share whenever two secrets differ modulo that party's modulus. -/
theorem not_indistinguishableWithin_mignotteSingleShare (mp : (κ : ℕ) → MignotteParams (n κ))
    (i : (κ : ℕ) → Fin (n κ)) (s₀ s₁ : ℕ → ℕ)
    (Within : ℕ → Resource → ((κ : ℕ) → ZMod ((mp κ).modulus (i κ)) → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (κ : ℕ) (r : Resource)
    (hne : mignotteShare (mp κ) (s₁ κ) (i κ) ≠ mignotteShare (mp κ) (s₀ κ) (i κ))
    (hA : Within κ r (mignotteSingleShareTest mp i s₀)) (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin (mignotteSingleShareGame mp i s₀)
      (mignotteSingleShareGame mp i s₁) Within ε := by
  intro h
  have hle := h κ r (mignotteSingleShareTest mp i s₀) hA
  rw [advantage_mignotteSingleShareGame_eq_one mp i s₀ s₁ κ hne] at hle
  exact not_le_of_gt hε hle

end Mignotte

end Cslib.Crypto.Protocols.SecretSharing
