/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.OneWay.Amplification
public import CslibFrontier.Crypto.Computational.OneWay.WeakNotStrong
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.BitString.List.Rows
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.BitString.List.All
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Finite-Control Bounds and Separations for One-Way Function Amplification

Resource-indexed concrete counterparts of
`CslibFrontier/Crypto/Computational/OneWay/Amplification.lean` and
`CslibFrontier/Crypto/Computational/OneWay/WeakNotStrong.lean` in the uniform finite-control
model (`Cslib.Probability.ControlTime.ControlProfile` / `WithinControlProfile`) and concrete
game framework (`Cslib.Crypto.Game.SuccWithin`, `#4088`, `#5285`):

1. **Finite-control admissibility (`WithinInverterControl`) and asymptotic recovery:**
   `WithinInverterControl` specializes `ControlTime.WithinControlProfile` to `Cslib.Crypto.Inverter`
   over `encProd encUnary encBits` (`encBits` output), recovering `OneWay`, `WeakOneWayAt`,
   `WeakOneWay`, and `familyInversionGame` negligibility whenever concrete error bounds are
   sufficient on every polynomially bounded step profile (`oneWay_of_inversion_controlWithin`,
   `weakOneWayAt_of_inversion_controlWithin`, `weakOneWay_of_inversion_controlWithin`,
   `familyInversion_negligible_of_controlWithin`).
2. **Concrete `easyHalf` finite-control lift (`OneWayEasyHalf`):**
   `tailControlProfile` and `exists_withinControlProfile_tailInverter` certify fixed finite-control
   overheads across `OneWayEasyHalf.tailInverter`, lifting finite-control security of `f` to
   concrete `easyHalf f` inversion bounds (`easyHalf_succWithin_of_controlWithin`,
   `easyHalf_weakOneWay_of_controlWithin`).
3. **Finite-control direct-product amplification (`OneWayAmplification`):**
   Given any `IsPPT encBits` inverter `A` against `parallelCore` (or `OneWayReindex.reindex`),
   `exists_controlProfile_amplificationInverter` and
   `exists_controlProfile_familyInversion_parallelCore_le` (and reindexed
   `exists_controlProfile_inversionGame_reindex_parallelCore_le`) construct the planted-slot
   multi-trial reduction inverter `amplificationTrialInverter`, certify a
   polynomially bounded `ControlProfile` `B`, and establish the concrete non-asymptotic bound
   `(1 / 2) ^ (n + 1) + 1 / (2 * p n)` (and `1 / p n` once `(1 / 2) ^ n ≤ 1 / p n`), recovering
   `OneWay` (`oneWay_reindex_parallelCore_of_controlWithin`,
   `exists_oneWay_of_weakOneWay_controlWithin`) purely from finite-control weak one-wayness.
4. **Quantitative boundary collapses and separations:**
   - Zero block count (`k n = 0`) and zero block width (`w n = 0`): exact `= 1` break via
     `constNilInverter` (`succProbability_familyInversion_parallelCore_k_zero_eq_one`,
     `succProbability_familyInversion_parallelCore_w_zero_eq_one`).
   - Constant block width (`w n = w₀`) with arbitrary growing `k n`: exact `= 1` break via the
     uniform strict-PPT enumerative solver `smallWidthBlockSolver`
     (`succProbability_familyInversion_parallelCore_constWidth_eq_one`).
   - Constant block count (`k n = K`) on `OneWayEasyHalf.easyHalf`: uniform strict-PPT
     `idInverter` succeeds with probability at least `2⁻¹` at `K = 1` and at least `(2 : ℝ≥0)⁻¹ ^ K`
     at every `K` for every `f`
     (`inv_two_pow_le_succProbability_familyInversion_parallelCore_constBlocks_easyHalf`), refuting
     strong `Game.SuccWithin` and `Negligible`.
   - Unbounded preimage search: `unboundedBlockPreimageInverter` achieves exact `= 1` success
     against any `Within` predicate admitting it (`not_familyInversion_succWithin_of_unbounded`),
     separating finite-control `WithinInverterControl` from unbounded adversary classes.

## Main definitions

* `Cslib.Crypto.WithinInverterControl`: finite-control `ControlProfile` admissibility predicate for
  `Cslib.Crypto.Inverter`.
* `Cslib.Crypto.OneWayEasyHalf.tailControlSteps`,
  `Cslib.Crypto.OneWayEasyHalf.tailControlProfile`: step schedule and lifted `ControlProfile` for
  `OneWayEasyHalf.tailInverter`.
* `Cslib.Crypto.OneWayAmplification.constNilInverter`,
  `Cslib.Crypto.OneWayAmplification.idInverter`,
  `Cslib.Crypto.OneWayAmplification.smallWidthBlockSolver`,
  `Cslib.Crypto.OneWayAmplification.unboundedBlockPreimageInverter`: certified strict-PPT and
  unbounded separation attackers.

## Main results

* `Cslib.Crypto.oneWay_of_inversion_controlWithin`,
  `Cslib.Crypto.weakOneWayAt_of_inversion_controlWithin`,
  `Cslib.Crypto.weakOneWay_of_inversion_controlWithin`,
  `Cslib.Crypto.OneWayAmplification.familyInversion_negligible_of_controlWithin`: finite-control
  asymptotic recovery bridges.
* `Cslib.Crypto.OneWayEasyHalf.exists_withinControlProfile_tailInverter`,
  `Cslib.Crypto.OneWayEasyHalf.easyHalf_succWithin_of_controlWithin`,
  `Cslib.Crypto.OneWayEasyHalf.easyHalf_weakOneWay_of_controlWithin`: concrete finite-control lift
  for `easyHalf`.
* `Cslib.Crypto.OneWayAmplification.exists_controlProfile_amplificationInverter`,
  `Cslib.Crypto.OneWayAmplification.exists_controlProfile_familyInversion_parallelCore_le`,
  `Cslib.Crypto.OneWayAmplification.exists_controlProfile_familyInversion_parallelCore_inv_le`,
  `Cslib.Crypto.OneWayAmplification.exists_controlProfile_inversionGame_reindex_parallelCore_le`,
  `Cslib.Crypto.OneWayAmplification.oneWay_reindex_parallelCore_of_controlWithin`,
  `Cslib.Crypto.exists_oneWay_of_weakOneWay_controlWithin`: finite-control concrete amplification
  bounds and strong-OWF recovery.
* `Cslib.Crypto.OneWayAmplification.not_familyInversion_parallelCore_k_zero_succWithin`,
  `Cslib.Crypto.OneWayAmplification.not_familyInversion_parallelCore_w_zero_succWithin`,
  `Cslib.Crypto.OneWayAmplification.not_familyInversion_parallelCore_constWidth_succWithin`,
  `not_familyInversion_parallelCore_constBlocks_easyHalf_succWithin`,
  `Cslib.Crypto.OneWayAmplification.not_familyInversion_succWithin_of_unbounded`: quantitative
  boundary and resource separations (all in `Cslib.Crypto.OneWayAmplification`).

## References

* [A. C. Yao, *Theory and Application of Trapdoor Functions*][Yao1982].
* [O. Goldreich, *Foundations of Cryptography, Volume 1*][Goldreich2001], Section 2.3,
  Theorem 2.3.2.
* [Y. Liu and R. Pass, *On One-Way Functions and Kolmogorov Complexity*][LiuPass2020],
  Section 2.1, Theorem 2.3 (`arXiv:2009.11514v1`).
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*][Goldreich2007DraftR4],
  Exercise 7.3.
-/

public section

namespace Cslib.Crypto

open Filter Probability Probability.ControlTime BitString Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Finite-control admissibility and asymptotic recovery -/

/-- An `Inverter` runs within the finite-control profile `B` (`B.tapes`, `B.states`, `B.profile`)
on `encProd encUnary encBits (n, image)`. -/
abbrev WithinInverterControl (_n : ℕ) (B : ControlProfile) (adversary : Inverter) : Prop :=
  WithinControlProfile (encProd encUnary encBits) encBits _n B fun x => adversary x.1 x.2

/-- Recover asymptotic `OneWay f` from finite-control `WithinInverterControl` bounds whose error
surface is negligible on every polynomially bounded step profile. -/
theorem oneWay_of_inversion_controlWithin {f : List Bool → List Bool}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hf : ComputableInPolyTime f encBits encBits)
    (hsec : Game.SuccWithin (fun adversary n => ProbComp.eval (inversionGame f adversary n))
      WithinInverterControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    OneWay f := by
  refine OneWay.of_inversion_negligible hf fun adversary hadv => ?_
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hadv
  exact negligible_of_le (hneg B hB) fun n => hsec n B adversary (hw n)

/-- Recover asymptotic `WeakOneWayAt f α` from finite-control `WithinInverterControl` bounds
staying strictly below `1 - α n` eventually on every polynomially bounded step profile. -/
theorem weakOneWayAt_of_inversion_controlWithin {f : List Bool → List Bool} {α : ℕ → ℝ}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hf : ComputableInPolyTime f encBits encBits)
    (hsec : Game.SuccWithin (fun adversary n => ProbComp.eval (inversionGame f adversary n))
      WithinInverterControl ε)
    (hlt : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      ∀ᶠ n in atTop, (ε n B : ℝ) < 1 - α n) :
    WeakOneWayAt f α := by
  refine ⟨hf, fun adversary hadv => ?_⟩
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hadv
  filter_upwards [hlt B hB] with n hn
  exact (NNReal.coe_le_coe.mpr (hsec n B adversary (hw n))).trans_lt hn

/-- Recover asymptotic `WeakOneWay f` from non-strict finite-control `WithinInverterControl` bounds
at most `1 - 1 / q(n)` eventually on every polynomially bounded step profile. -/
theorem weakOneWay_of_inversion_controlWithin {f : List Bool → List Bool}
    {q : Polynomial ℕ} {ε : ℕ → ControlProfile → ℝ≥0}
    (hf : ComputableInPolyTime f encBits encBits) (hq : ∀ n, 0 < q.eval n)
    (hsec : Game.SuccWithin (fun adversary n => ProbComp.eval (inversionGame f adversary n))
      WithinInverterControl ε)
    (hle : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      ∀ᶠ n in atTop, (ε n B : ℝ) ≤ 1 - 1 / ((q.eval n : ℕ) : ℝ)) :
    WeakOneWay f := by
  refine WeakOneWay.of_le hf hq fun adversary hadv => ?_
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hadv
  filter_upwards [hle B hB] with n hn
  exact (NNReal.coe_le_coe.mpr (hsec n B adversary (hw n))).trans hn

/-! ### 2. Concrete `OneWayEasyHalf` finite-control lift -/

namespace OneWayEasyHalf

/-- Step schedule obtained by preparing `(n + 1, false :: y)`, running an inverter with step
profile `t`, and post-processing with `List.tail`. -/
@[expose] def tailControlSteps (c₁ d₁ c₂ d₂ : ℕ) (t : ℕ → ℕ) (m : ℕ) : ℕ :=
  2 * prepareSteps c₁ d₁ t m + gluePoly c₂ d₂ (prepareSteps c₁ d₁ t m) + 4

/-- Finite-control profile lifted across `OneWayEasyHalf.tailInverter`. -/
@[expose] noncomputable def tailControlProfile (k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ)
    (B : ControlProfile) : ControlProfile where
  tapes := k₂ + (B.tapes + k₁) + 2
  states := (B.states + s₁) + s₂ + compOverheadStates
  profile := tailControlSteps c₁ d₁ c₂ d₂ B.profile

/-- Polynomial closure of `tailControlSteps`. -/
theorem polynomiallyBounded_tailControlSteps {c₁ d₁ c₂ d₂ : ℕ} {t : ℕ → ℕ}
    (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (tailControlSteps c₁ d₁ c₂ d₂ t) := by
  have hprep := polynomiallyBounded_prepareSteps (c := c₁) (d := d₁) ht
  exact (((PolynomiallyBounded.const 2).mul hprep).add
    ((polynomiallyBounded_gluePoly c₂ d₂).comp hprep)).add (.const 4)

/-- Uniform finite-control reduction certificate for `OneWayEasyHalf.tailInverter`: fixed reduction
overheads `(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂)` independent of `B`, `adversary`, and `n` lift any
`WithinInverterControl (n + 1) B adversary` certificate to
`WithinInverterControl n (tailControlProfile ...) (tailInverter adversary)`. -/
theorem exists_withinControlProfile_tailInverter :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Inverter),
        WithinInverterControl (n + 1) B adversary →
        WithinInverterControl n (tailControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B)
          (tailInverter adversary) := by
  let prep : ℕ × List Bool → ℕ × List Bool := fun p => (p.1 + 1, false :: p.2)
  have hprep : ComputableInPolyTime prep (encProd encUnary encBits) (encProd encUnary encBits) := by
    unfold prep
    polytime
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hmapPrep⟩ := exists_withinControlProfile_prepare
    (output := encBits) hprep
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, htail⟩ := exists_pure_controlTime (α := List Bool)
    (β := List Bool) (input := encBits) (output := encBits) (ComputableInPolyTime.bitsTail)
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun n B adversary hadv => ?_⟩
  have hfirst : ComputesInControlTimeOn (encProd encUnary encBits) encBits (B.tapes + k₁)
      (B.states + s₁)
      (fun a => prepareSteps c₁ d₁ B.profile (encProd encUnary encBits a).length)
      (fun a => adversary (a.1 + 1) (false :: a.2)) :=
    hmapPrep n B (fun x => adversary x.1 x.2) hadv
  have hbound : ∀ (a : ℕ × List Bool) (res : List Bool),
      res ∈ (ProbComp.eval (adversary (a.1 + 1) (false :: a.2))).support →
      gluePoly c₂ d₂ (encBits res).length ≤
        gluePoly c₂ d₂ (prepareSteps c₁ d₁ B.profile (encProd encUnary encBits a).length) :=
    fun a res hres => gluePoly_mono_right c₂ d₂ (hfirst.length_le a hres)
  exact (hfirst.bind htail hbound).congr fun a => by
    simp [tailInverter, ProbComp.eval_map, PMF.map]

/-- Concrete finite-control bound for `easyHalf f`: any finite-control concrete inversion bound
`(WithinInverterControl, ε)` on `f` lifts to a `1 / 2 + 1 / 2 * ε n (tailControlProfile ... B)`
bound on `inversionGame (easyHalf f)` at length `n + 1`. -/
theorem easyHalf_succWithin_of_controlWithin {f : List Bool → List Bool}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hsec : Game.SuccWithin (fun adv n => ProbComp.eval (inversionGame f adv n))
      WithinInverterControl ε) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Inverter),
        WithinInverterControl (n + 1) B adversary →
        (Game.succProbability (ProbComp.eval (inversionGame (easyHalf f) adversary (n + 1))) : ℝ) ≤
          1 / 2 + 1 / 2 * ε n (tailControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B) := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hmap⟩ :=
    exists_withinControlProfile_tailInverter
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun n B adversary hadv => ?_⟩
  have htail : (Game.succProbability (ProbComp.eval
      (inversionGame f (tailInverter adversary) n)) : ℝ) ≤
      ε n (tailControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B) :=
    NNReal.coe_le_coe.mpr (hsec n (tailControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B)
      (tailInverter adversary) (hmap n B adversary hadv))
  linarith [succProbability_inversionGame_succ_le f adversary n]

/-- Asymptotic `WeakOneWay (easyHalf f)` recovered from finite-control security of `f` below `1 / 2`
along every polynomially bounded step profile. -/
theorem easyHalf_weakOneWay_of_controlWithin {f : List Bool → List Bool}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hf : ComputableInPolyTime f encBits encBits)
    (hsec : Game.SuccWithin (fun adv n => ProbComp.eval (inversionGame f adv n))
      WithinInverterControl ε)
    (hlt : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      ∀ᶠ n in atTop, (ε n B : ℝ) < 1 / 2) :
    WeakOneWay (easyHalf f) := by
  refine ⟨Polynomial.C 4, fun _ => by simp, ⟨computableInPolyTime_easyHalf hf,
    fun adversary hadv => ?_⟩⟩
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, _, _, _, _, hlift⟩ :=
    easyHalf_succWithin_of_controlWithin hsec
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hadv
  obtain ⟨m, hm⟩ := eventually_atTop.1
    (hlt (tailControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B)
      (polynomiallyBounded_tailControlSteps hB))
  filter_upwards [eventually_ge_atTop (m + 1)] with N hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  simp only [Polynomial.eval_C, Nat.cast_ofNat]
  linarith [hm n (by omega), hlift n B adversary (hw (n + 1))]

end OneWayEasyHalf

/-! ### 3. Finite-control direct-product amplification and asymptotic recovery -/

namespace OneWayAmplification

/-- Recover `Negligible` inversion probability in `OneWayReindex.familyInversionGame` for all
uniform strict-PPT inverters from finite-control `WithinInverterControl` bounds. -/
theorem familyInversion_negligible_of_controlWithin {m : ℕ → ℕ}
    {core : ℕ → List Bool → List Bool} {ε : ℕ → ControlProfile → ℝ≥0}
    (hsec : Game.SuccWithin
      (fun adversary n => ProbComp.eval (OneWayReindex.familyInversionGame m core adversary n))
      WithinInverterControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    ∀ adversary : Inverter, IsPPT encBits adversary →
      Negligible (fun n => Game.succProbability
        (ProbComp.eval (OneWayReindex.familyInversionGame m core adversary n))) := by
  intro adversary hadv
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hadv
  exact negligible_of_le (hneg B hB) fun n => hsec n B adversary (hw n)

/-- Constructive finite-control amplification certificate: for any fixed-output-length `f` and
any uniform strict-PPT adversary `A` attacking `parallelCore`, constructs an explicit strict-PPT
multi-trial inverter `inv` (`amplificationTrialInverter`) and certifies a polynomially bounded
`ControlProfile` `B` admitting `inv` (`WithinInverterControl`), forcing `A`'s inversion probability
at `n` to be at most `(1 / 2) ^ (n + 1) + 1 / (2 * p n)` whenever `inv` succeeds with probability
strictly below `1 - 1 / q (n + 1)`. -/
theorem exists_controlProfile_amplificationInverter {f : List Bool → List Bool}
    {outLen q p : ℕ → ℕ} (hf : ComputableInPolyTime f encBits encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hlen : ∀ x, (f x).length = outLen x.length)
    (hq_pt : ComputableInPolyTime q encUnary encUnary) (hq_pos : ∀ N, 0 < q N)
    (hp_pt : ComputableInPolyTime p encUnary encUnary) (hp_pos : ∀ n, 0 < p n)
    (A : Inverter) (hA : IsPPT encBits A) :
    ∃ (inv : Inverter) (B : ControlProfile),
      PolynomiallyBounded B.profile ∧
      (∀ N, WithinInverterControl N B inv) ∧
      ∀ n : ℕ,
        (Game.succProbability (ProbComp.eval (inversionGame f inv (n + 1))) : ℝ) <
          1 - 1 / ((q (n + 1) : ℕ) : ℝ) →
        (Game.succProbability (ProbComp.eval
          (OneWayReindex.familyInversionGame
            (fun n => (2 * q (n + 1) * (n + 1)) * (n + 1))
            (parallelCore (fun n => 2 * q (n + 1) * (n + 1)) (fun n => n + 1) f) A n)) : ℝ) ≤
          (1 / 2 : ℝ) ^ (n + 1) + 1 / (2 * (p n : ℝ)) := by
  obtain ⟨cA, dA, evalA, hevalA, _, hlawA⟩ := hA.on.exists_total_seeded_evaluator
  let inv := amplificationTrialInverter q p outLen f cA dA evalA
  have hinv_ppt : IsPPT encBits inv :=
    isPPT_amplificationTrialInverter hf houtLen hq_pt hp_pt hevalA
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hinv_ppt.on
  refine ⟨inv, B, hB, hw, fun n hn => ?_⟩
  exact familyInversion_parallelCore_le_of_seeded hlen n (hq_pos (n + 1)) (hp_pos n)
    (fun a coinsLen hb => hlawA a coinsLen hb) hn

/-- **Concrete finite-control direct-product amplification bound** (`[LiuPass2020]`, Theorem 2.3;
`[Goldreich2001]`, Theorem 2.3.2): given concrete finite-control weak one-wayness `hweak` of `f`
against `WithinInverterControl` (`εWeak`), every uniform strict-PPT inverter `A` against
`parallelCore` yields a certified polynomially bounded `ControlProfile` `B` such that whenever
`εWeak (n + 1) B < 1 - 1 / q (n + 1)`, `A`'s inversion success on `parallelCore` at parameter `n`
is at most `(1 / 2) ^ (n + 1) + 1 / (2 * p n)`. -/
theorem exists_controlProfile_familyInversion_parallelCore_le {f : List Bool → List Bool}
    {outLen q p : ℕ → ℕ} {εWeak : ℕ → ControlProfile → ℝ≥0}
    (hf : ComputableInPolyTime f encBits encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hlen : ∀ x, (f x).length = outLen x.length)
    (hq_pt : ComputableInPolyTime q encUnary encUnary) (hq_pos : ∀ N, 0 < q N)
    (hp_pt : ComputableInPolyTime p encUnary encUnary) (hp_pos : ∀ n, 0 < p n)
    (hweak : Game.SuccWithin (fun inv N => ProbComp.eval (inversionGame f inv N))
      WithinInverterControl εWeak)
    (A : Inverter) (hA : IsPPT encBits A) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, (εWeak (n + 1) B : ℝ) < 1 - 1 / ((q (n + 1) : ℕ) : ℝ) →
        (Game.succProbability (ProbComp.eval
          (OneWayReindex.familyInversionGame
            (fun n => (2 * q (n + 1) * (n + 1)) * (n + 1))
            (parallelCore (fun n => 2 * q (n + 1) * (n + 1)) (fun n => n + 1) f) A n)) : ℝ) ≤
          (1 / 2 : ℝ) ^ (n + 1) + 1 / (2 * (p n : ℝ)) := by
  obtain ⟨inv, B, hB, hw, hbound⟩ := exists_controlProfile_amplificationInverter
    hf houtLen hlen hq_pt hq_pos hp_pt hp_pos A hA
  refine ⟨B, hB, fun n hn => hbound n ?_⟩
  exact (NNReal.coe_le_coe.mpr (hweak (n + 1) B inv (hw (n + 1)))).trans_lt hn

/-- Threshold specialization of `exists_controlProfile_familyInversion_parallelCore_le`: when
`εWeak (n + 1) B < 1 - 1 / q (n + 1)` and `(1 / 2 : ℝ≥0) ^ n ≤ 1 / p n`, `A` succeeds on
`parallelCore` at `n` with probability at most `1 / p n`. -/
theorem exists_controlProfile_familyInversion_parallelCore_inv_le {f : List Bool → List Bool}
    {outLen q p : ℕ → ℕ} {εWeak : ℕ → ControlProfile → ℝ≥0}
    (hf : ComputableInPolyTime f encBits encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hlen : ∀ x, (f x).length = outLen x.length)
    (hq_pt : ComputableInPolyTime q encUnary encUnary) (hq_pos : ∀ N, 0 < q N)
    (hp_pt : ComputableInPolyTime p encUnary encUnary) (hp_pos : ∀ n, 0 < p n)
    (hweak : Game.SuccWithin (fun inv N => ProbComp.eval (inversionGame f inv N))
      WithinInverterControl εWeak)
    (A : Inverter) (hA : IsPPT encBits A) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, (εWeak (n + 1) B : ℝ) < 1 - 1 / ((q (n + 1) : ℕ) : ℝ) →
        ((1 / 2 : ℝ≥0) ^ n : ℝ) ≤ 1 / (p n : ℝ) →
        (Game.succProbability (ProbComp.eval
          (OneWayReindex.familyInversionGame
            (fun n => (2 * q (n + 1) * (n + 1)) * (n + 1))
            (parallelCore (fun n => 2 * q (n + 1) * (n + 1)) (fun n => n + 1) f) A n)) : ℝ) ≤
          1 / (p n : ℝ) := by
  obtain ⟨B, hB, hbound⟩ := exists_controlProfile_familyInversion_parallelCore_le
    hf houtLen hlen hq_pt hq_pos hp_pt hp_pos hweak A hA
  refine ⟨B, hB, fun n hn hgeom => ?_⟩
  have hgeom_w : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / (2 * (p n : ℝ)) := by
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left hgeom (by norm_num)).trans_eq (by ring)
  calc
    (Game.succProbability (ProbComp.eval
        (OneWayReindex.familyInversionGame
          (fun n => (2 * q (n + 1) * (n + 1)) * (n + 1))
          (parallelCore (fun n => 2 * q (n + 1) * (n + 1)) (fun n => n + 1) f) A n)) : ℝ)
      ≤ (1 / 2 : ℝ) ^ (n + 1) + 1 / (2 * (p n : ℝ)) := hbound n hn
    _ ≤ 1 / (2 * (p n : ℝ)) + 1 / (2 * (p n : ℝ)) := add_le_add hgeom_w le_rfl
    _ = 1 / (p n : ℝ) := by ring

/-- End-to-end concrete finite-control bound for the single reindexed function
`OneWayReindex.reindex m (parallelCore k w f)` in `inversionGame`: for any uniform strict-PPT
inverter `A` against `inversionGame`, certifies a polynomially bounded `ControlProfile` `B`
bounding `A` at every input length `M ≥ m 0` whenever `εWeak (param + 1) B < 1 - 1 / q (param + 1)`.
-/
theorem exists_controlProfile_inversionGame_reindex_parallelCore_le
    {f : List Bool → List Bool} {outLen q p : ℕ → ℕ} {εWeak : ℕ → ControlProfile → ℝ≥0}
    (hf : ComputableInPolyTime f encBits encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hlen : ∀ x, (f x).length = outLen x.length)
    (hq_pt : ComputableInPolyTime q encUnary encUnary) (hq_pos : ∀ N, 0 < q N)
    (hp_pt : ComputableInPolyTime p encUnary encUnary) (hp_pos : ∀ n, 0 < p n)
    (hweak : Game.SuccWithin (fun inv N => ProbComp.eval (inversionGame f inv N))
      WithinInverterControl εWeak)
    (A : Inverter) (hA : IsPPT encBits A) :
    let m : ℕ → ℕ := fun n => (2 * q (n + 1) * (n + 1)) * (n + 1)
    let core := parallelCore (fun n => 2 * q (n + 1) * (n + 1)) (fun n => n + 1) f
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {M : ℕ}, m 0 ≤ M →
        let n := GeneratorReindex.parameter m M
        (εWeak (n + 1) B : ℝ) < 1 - 1 / ((q (n + 1) : ℕ) : ℝ) →
        (Game.succProbability (ProbComp.eval
          (inversionGame (OneWayReindex.reindex m core) A M)) : ℝ) ≤
          (1 / 2 : ℝ) ^ (n + 1) + 1 / (2 * (p n : ℝ)) := by
  let k : ℕ → ℕ := fun n => 2 * q (n + 1) * (n + 1)
  let w : ℕ → ℕ := fun n => n + 1
  let m : ℕ → ℕ := fun n => k n * w n
  let core := parallelCore k w f
  have hm_pt : ComputableInPolyTime m encUnary encUnary := by
    dsimp [m, k, w]
    fun_prop
  have hm_ge : ∀ n, n + 1 ≤ m n := fun n =>
    Nat.le_mul_of_pos_left (w n)
      (Nat.mul_pos (Nat.mul_pos (by decide) (hq_pos (n + 1))) (Nat.succ_pos n))
  have hcore_pt : ComputableInPolyTime (fun z : ℕ × List Bool => core z.1 z.2)
      (encProd encUnary encBits) encBits := by
    dsimp [core, k, w]
    realize_ppt [parallelCore]
  obtain ⟨familyAdv, hfamilyPPT, hred⟩ :=
    OneWayReindex.exists_familyInverter_inversion_le hm_pt hm_ge hcore_pt A hA
  obtain ⟨B, hB, hbound⟩ := exists_controlProfile_familyInversion_parallelCore_le
    hf houtLen hlen hq_pt hq_pos hp_pt hp_pos hweak familyAdv hfamilyPPT
  refine ⟨B, hB, fun {M} hM0 hn => ?_⟩
  exact (NNReal.coe_le_coe.mpr (hred hM0)).trans (hbound _ hn)

/-- Recover asymptotic `OneWay` on `OneWayReindex.reindex m (parallelCore k w f)` purely from
finite-control weak one-wayness of `f` against `WithinInverterControl`. -/
theorem oneWay_reindex_parallelCore_of_controlWithin {f : List Bool → List Bool}
    {outLen : ℕ → ℕ} {q : Polynomial ℕ} {εWeak : ℕ → ControlProfile → ℝ≥0}
    (hf : ComputableInPolyTime f encBits encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hlen : ∀ x, (f x).length = outLen x.length)
    (hq_pos : ∀ N, 0 < q.eval N)
    (hweak : Game.SuccWithin (fun inv N => ProbComp.eval (inversionGame f inv N))
      WithinInverterControl εWeak)
    (hlt : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      ∀ᶠ N in atTop, (εWeak N B : ℝ) < 1 - 1 / ((q.eval N : ℕ) : ℝ)) :
    OneWay (OneWayReindex.reindex
      (fun n => (2 * q.eval (n + 1) * (n + 1)) * (n + 1))
      (parallelCore (fun n => 2 * q.eval (n + 1) * (n + 1)) (fun n => n + 1) f)) := by
  let m : ℕ → ℕ := fun n => (2 * q.eval (n + 1) * (n + 1)) * (n + 1)
  let k : ℕ → ℕ := fun n => 2 * q.eval (n + 1) * (n + 1)
  let w : ℕ → ℕ := fun n => n + 1
  have hm_pt : ComputableInPolyTime m encUnary encUnary := by
    dsimp [m]
    fun_prop
  have hm_ge : ∀ n, n + 1 ≤ m n := fun n =>
    Nat.le_mul_of_pos_left (w n)
      (Nat.mul_pos (Nat.mul_pos (by decide) (hq_pos (n + 1))) (Nat.succ_pos n))
  have hcore_pt : ComputableInPolyTime (fun z : ℕ × List Bool => parallelCore k w f z.1 z.2)
      (encProd encUnary encBits) encBits := by
    dsimp [k, w]
    realize_ppt [parallelCore]
  have hweakAt : WeakOneWayAt f (fun N => 1 / ((q.eval N : ℕ) : ℝ)) :=
    weakOneWayAt_of_inversion_controlWithin hf hweak hlt
  exact OneWayReindex.oneWay hm_pt hm_ge hcore_pt fun A hA =>
    familyInversionGame_parallelCore_negligible houtLen hlen hq_pos hweakAt A hA

end OneWayAmplification

/-- **Full concrete-to-asymptotic amplification theorem** (`[LiuPass2020]`, Theorem 2.3;
`[Goldreich2001]`, Theorem 2.3.2): if `f` satisfies finite-control weak one-wayness against
`WithinInverterControl` (`≤ 1 - 1 / q(n)` along every polynomially bounded step profile), then
there exists a strong one-way function `F`. -/
theorem exists_oneWay_of_weakOneWay_controlWithin {f : List Bool → List Bool}
    {q : Polynomial ℕ} {εWeak : ℕ → ControlProfile → ℝ≥0}
    (hf : ComputableInPolyTime f encBits encBits) (hq : ∀ n, 0 < q.eval n)
    (hweak : Game.SuccWithin (fun inv N => ProbComp.eval (inversionGame f inv N))
      WithinInverterControl εWeak)
    (hle : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      ∀ᶠ N in atTop, (εWeak N B : ℝ) ≤ 1 - 1 / ((q.eval N : ℕ) : ℝ)) :
    ∃ F : List Bool → List Bool, OneWay F :=
  (weakOneWay_of_inversion_controlWithin hf hq hweak hle).exists_oneWay

/-! ### 4. Quantitative boundary collapses and separations -/

namespace OneWayAmplification

/-- Trivial constant empty-string inverter returning `[]`. -/
@[expose] def constNilInverter : Inverter := fun _ _ => pure []

/-- `constNilInverter` is uniformly strict PPT. -/
theorem isPPT_constNilInverter : IsPPT encBits constNilInverter := by
  unfold constNilInverter
  ppt

/-- Identity inverter returning the challenge `y` verbatim. -/
@[expose] def idInverter : Inverter := fun _ y => pure y

/-- `idInverter` is uniformly strict PPT. -/
theorem isPPT_idInverter : IsPPT encBits idInverter := by
  unfold idInverter
  ppt

/-- Deterministic polynomial-time exhaustive block-preimage inverter for fixed block width `w₀`:
splits the `k n` output blocks of width `outW₀` via `BitString.listRows`, searches the static
`2 ^ w₀`-entry enumeration `BitString.enumList w₀` for a `f`-preimage of each block, and flattens
the resulting `w₀`-bit candidates. -/
@[expose] def smallWidthBlockSolver (f : List Bool → List Bool) (outW₀ w₀ : ℕ) (k : ℕ → ℕ) :
    Inverter :=
  fun n y => pure (((BitString.listRows (k n) outW₀ y).map fun row =>
    pickPreimage f row (BitString.enumList w₀)).flatten)

/-- For every fixed `w₀`, `smallWidthBlockSolver` is uniformly strict PPT whenever `f` and `k`
are polynomial-time computable. -/
theorem isPPT_smallWidthBlockSolver {f : List Bool → List Bool} (outW₀ w₀ : ℕ) {k : ℕ → ℕ}
    (hf : ComputableInPolyTime f encBits encBits)
    (hk : ComputableInPolyTime k encUnary encUnary) :
    IsPPT encBits (smallWidthBlockSolver f outW₀ w₀ k) := by
  have henum : ComputableInPolyTime
      (fun _ : (ℕ × List Bool) × List Bool => BitString.enumList w₀)
      (encProd (encProd encUnary encBits) encBits) (encList encBits) :=
    ComputableInPolyTime.const _
  unfold smallWidthBlockSolver
  realize_ppt [pickPreimage]

/-- Unbounded preimage-search inverter (`Classical.choose` over `BitString.uniformList (m n)`
support), used to separate arbitrary resource classes from finite-control `WithinInverterControl`.
-/
noncomputable def unboundedBlockPreimageInverter (m : ℕ → ℕ)
    (core : ℕ → List Bool → List Bool) : Inverter :=
  fun n y =>
    open Classical in
    if h : ∃ x : List Bool, x.length = m n ∧ core n x = y then pure h.choose else pure []

/-- **Zero-block collapse (`k n = 0`)**: when `k n = 0`, `parallelCore` ignores its input and maps
every string to `[]`, so `constNilInverter` succeeds with exact probability `1`. -/
theorem succProbability_familyInversion_parallelCore_k_zero_eq_one
    {k w m : ℕ → ℕ} (f : List Bool → List Bool) {n : ℕ} (hk : k n = 0) :
    Game.succProbability (ProbComp.eval
      (OneWayReindex.familyInversionGame m (parallelCore k w f) constNilInverter n)) = 1 := by
  refine le_antisymm (Game.succProbability_le_one _)
    (Game.le_succProbability_iff_le_apply_true.mpr ?_)
  simp only [OneWayReindex.familyInversionGame, constNilInverter, parallelCore, hk, List.range_zero,
    List.flatMap_nil, beq_self_eq_true, ProbComp.eval_bind, BitString.eval_sampleList,
    ProbComp.eval_pure, PMF.pure_bind]
  simp

/-- Concrete refutation for `k n = 0`: no `Game.SuccWithin` class admitting `constNilInverter`
can hold below `1`. -/
theorem not_familyInversion_parallelCore_k_zero_succWithin {Resource : Type*}
    {k w m : ℕ → ℕ} (f : List Bool → List Bool)
    (Within : ℕ → Resource → Inverter → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r : Resource} (hk : k n = 0)
    (hadmit : Within n r constNilInverter) (hε : ε n r < 1) :
    ¬ Game.SuccWithin
        (fun adv idx => ProbComp.eval
          (OneWayReindex.familyInversionGame m (parallelCore k w f) adv idx))
        Within ε := by
  intro hsucc
  have hle := hsucc n r constNilInverter hadmit
  rw [succProbability_familyInversion_parallelCore_k_zero_eq_one f hk] at hle
  exact (not_le_of_gt hε) hle

/-- **Zero-width collapse (`w n = 0`)**: when `w n = 0`, `BitString.uniformList (k n * 0)` is
concentrated on `[]` and every `[]`-take of `[]` matches, so `constNilInverter` wins with exact
probability `1`. -/
theorem succProbability_familyInversion_parallelCore_w_zero_eq_one
    {k w : ℕ → ℕ} (f : List Bool → List Bool) {n : ℕ} (hw : w n = 0) :
    Game.succProbability (ProbComp.eval
      (OneWayReindex.familyInversionGame (fun idx => k idx * w idx)
        (parallelCore k w f) constNilInverter n)) = 1 := by
  refine le_antisymm (Game.succProbability_le_one _)
    (Game.le_succProbability_iff_le_apply_true.mpr ?_)
  simp [OneWayReindex.familyInversionGame, constNilInverter, hw]

/-- Concrete refutation for `w n = 0`: no `Game.SuccWithin` class admitting `constNilInverter`
can hold below `1`. -/
theorem not_familyInversion_parallelCore_w_zero_succWithin {Resource : Type*}
    {k w : ℕ → ℕ} (f : List Bool → List Bool)
    (Within : ℕ → Resource → Inverter → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r : Resource} (hw : w n = 0)
    (hadmit : Within n r constNilInverter) (hε : ε n r < 1) :
    ¬ Game.SuccWithin
        (fun adv idx => ProbComp.eval
          (OneWayReindex.familyInversionGame (fun idx => k idx * w idx)
            (parallelCore k w f) adv idx))
        Within ε := by
  intro hsucc
  have hle := hsucc n r constNilInverter hadmit
  rw [succProbability_familyInversion_parallelCore_w_zero_eq_one f hw] at hle
  exact (not_le_of_gt hε) hle

private theorem eval_smallWidthBlockSolver_parallelCore {f : List Bool → List Bool}
    {outLen k : ℕ → ℕ} (w₀ n : ℕ) (hlen : ∀ x, (f x).length = outLen x.length)
    (X : List Bool) :
    let cand := (((BitString.listRows (k n) (outLen w₀)
      (parallelCore k (fun _ => w₀) f n X)).map fun row =>
        pickPreimage f row (BitString.enumList w₀)).flatten)
    parallelCore k (fun _ => w₀) f n (cand.take (k n * w₀)) =
      parallelCore k (fun _ => w₀) f n X := by
  intro cand
  let blk := fun row : List Bool => pickPreimage f row (BitString.enumList w₀)
  let rows := BitString.listRows (k n) (outLen w₀) (parallelCore k (fun _ => w₀) f n X)
  have hblk : ∀ j (hj : j < k n),
      f (blk (BitString.listRow (outLen w₀) j (parallelCore k (fun _ => w₀) f n X))) =
        f (BitString.listRow w₀ j X) ∧
      (blk (BitString.listRow (outLen w₀) j (parallelCore k (fun _ => w₀) f n X))).length = w₀ := by
    intro j hj
    let xj := BitString.listRow w₀ j X
    have hxj_mem : xj ∈ BitString.enumList w₀ :=
      BitString.mem_enumList.mpr (BitString.length_listRow w₀ j X)
    have hrow : BitString.listRow (outLen w₀) j (parallelCore k (fun _ => w₀) f n X) = f xj :=
      listRow_parallelCore (w := fun _ => w₀) hlen n X hj
    rw [hrow]
    exact ⟨eval_pickPreimage hxj_mem rfl,
      BitString.mem_enumList.mp (mem_pickPreimage_of_exists hxj_mem rfl)⟩
  have hlen_map : ∀ z ∈ rows.map blk, z.length = w₀ := by
    intro z hz
    obtain ⟨row, hrow_mem, rfl⟩ := List.mem_map.mp hz
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hrow_mem
    exact (hblk j (List.mem_range.mp hj)).2
  have hcand_len : cand.length = k n * w₀ := by
    dsimp [cand]
    have hl : (rows.map blk).length = k n := by
      dsimp [rows]
      rw [List.length_map, BitString.length_listRows]
    have hmap_len : (rows.map blk).map List.length = List.replicate (k n) w₀ :=
      List.eq_replicate_iff.mpr ⟨by simpa using hl, fun len hmem => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hmem
        exact hlen_map z hz⟩
    rw [List.length_flatten, hmap_len, List.sum_replicate, smul_eq_mul]
  rw [List.take_of_length_le hcand_len.le]
  unfold parallelCore
  refine List.flatMap_congr fun j hj => ?_
  have hj_lt : j < k n := List.mem_range.mp hj
  have hj_map : j < (rows.map blk).length := by
    dsimp [rows]
    rw [List.length_map, BitString.length_listRows]
    exact hj_lt
  have hrow_eq : BitString.listRow w₀ j cand =
      blk (BitString.listRow (outLen w₀) j (parallelCore k (fun _ => w₀) f n X)) := by
    have hflat := BitString.listRow_flatten (width := w₀) (words := rows.map blk)
      hlen_map hj_map
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_map, Option.getD_some,
      List.getElem_map] at hflat
    simpa [cand, rows, BitString.listRows] using hflat
  rw [hrow_eq]
  exact (hblk j hj_lt).1

/-- **Constant-width brute-force break**: for any fixed block width `w₀ : ℕ` (even with arbitrarily
growing `k n`) and any fixed-output-length `f`, `smallWidthBlockSolver f (outLen w₀) w₀ k`
recovers a preimage of every `k n`-block challenge with exact probability `1`. -/
theorem succProbability_familyInversion_parallelCore_constWidth_eq_one
    {f : List Bool → List Bool} {outLen k : ℕ → ℕ} (w₀ n : ℕ)
    (hlen : ∀ x, (f x).length = outLen x.length) :
    Game.succProbability (ProbComp.eval
      (OneWayReindex.familyInversionGame (fun idx => k idx * w₀)
        (parallelCore k (fun _ => w₀) f) (smallWidthBlockSolver f (outLen w₀) w₀ k) n)) = 1 := by
  refine le_antisymm (Game.succProbability_le_one _)
    (Game.le_succProbability_iff_le_apply_true.mpr ?_)
  unfold OneWayReindex.familyInversionGame smallWidthBlockSolver
  simp only [ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure, PMF.pure_bind]
  refine PMF.le_bind_apply_on_support _ fun X _ => ?_
  simp [eval_smallWidthBlockSolver_parallelCore w₀ n hlen X]

/-- Concrete refutation for constant block width `w n = w₀`: no `Game.SuccWithin` class admitting
`smallWidthBlockSolver` can hold below `1`. -/
theorem not_familyInversion_parallelCore_constWidth_succWithin {Resource : Type*}
    {f : List Bool → List Bool} {outLen k : ℕ → ℕ} (w₀ : ℕ)
    (hlen : ∀ x, (f x).length = outLen x.length)
    (Within : ℕ → Resource → Inverter → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r : Resource}
    (hadmit : Within n r (smallWidthBlockSolver f (outLen w₀) w₀ k)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin
        (fun adv idx => ProbComp.eval
          (OneWayReindex.familyInversionGame (fun idx => k idx * w₀)
            (parallelCore k (fun _ => w₀) f) adv idx))
        Within ε := by
  intro hsucc
  have hle := hsucc n r (smallWidthBlockSolver f (outLen w₀) w₀ k) hadmit
  rw [succProbability_familyInversion_parallelCore_constWidth_eq_one w₀ n hlen] at hle
  exact (not_le_of_gt hε) hle

/-- Asymptotic refutation for constant block width `w n = w₀`: when `f` and `k` are polynomial-time
computable, `parallelCore k (fun _ => w₀) f` never satisfies `Negligible` inversion probability
against `IsPPT` adversaries. -/
theorem not_negligible_familyInversion_parallelCore_constWidth {f : List Bool → List Bool}
    {outLen k : ℕ → ℕ} (w₀ : ℕ) (hf : ComputableInPolyTime f encBits encBits)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hlen : ∀ x, (f x).length = outLen x.length) :
    ¬ (∀ adv : Inverter, IsPPT encBits adv →
      Negligible (fun n => Game.succProbability (ProbComp.eval
        (OneWayReindex.familyInversionGame (fun idx => k idx * w₀)
          (parallelCore k (fun _ => w₀) f) adv n)))) := by
  intro hneg
  have h1 := fun n => succProbability_familyInversion_parallelCore_constWidth_eq_one (k := k)
    w₀ n hlen
  have hconst : Negligible (fun _ : ℕ => (1 : ℝ≥0)) := by
    have := hneg (smallWidthBlockSolver f (outLen w₀) w₀ k)
      (isPPT_smallWidthBlockSolver (outLen w₀) w₀ hf hk)
    simpa [h1] using this
  exact not_negligible_const one_ne_zero hconst

/-- **Single-block `easyHalf` barrier (`k n = 1`)**: unconditionally for every `f : List Bool →
List Bool` and every `n`, returning the challenge via `idInverter` wins `familyInversionGame` on
single-block `parallelCore (fun _ => 1) (fun n => n + 1) (OneWayEasyHalf.easyHalf f)` with
probability at least `2⁻¹`. -/
theorem inv_two_le_succProbability_familyInversion_parallelCore_one_easyHalf
    (f : List Bool → List Bool) (n : ℕ) :
    (2 : ℝ≥0)⁻¹ ≤ Game.succProbability (ProbComp.eval
      (OneWayReindex.familyInversionGame (fun idx => 1 * (idx + 1))
        (parallelCore (fun _ => 1) (fun idx => idx + 1) (OneWayEasyHalf.easyHalf f))
        idInverter n)) := by
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  have hhead : ((BitString.uniformList (n + 1)).map (fun x => x.headD false)) true =
      ((2 : ℝ≥0)⁻¹ : ENNReal) := by
    simp [BitString.uniformList_succ, pmf_norm]
  have hle : ((2 : ℝ≥0)⁻¹ : ENNReal) ≤
      (ProbComp.eval (OneWayReindex.familyInversionGame (fun idx => 1 * (idx + 1))
        (parallelCore (fun _ => 1) (fun idx => idx + 1) (OneWayEasyHalf.easyHalf f))
        idInverter n)) true := by
    rw [← hhead]
    simp only [OneWayReindex.familyInversionGame, idInverter, parallelCore, List.range_one,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, ProbComp.eval_bind,
      BitString.eval_sampleList, ProbComp.eval_pure, PMF.pure_bind]
    change ((BitString.uniformList (n + 1)).map fun x => x.headD false) true ≤
      ((BitString.uniformList (1 * (n + 1))).map fun X =>
        OneWayEasyHalf.easyHalf f (BitString.listRow (n + 1) 0
          ((OneWayEasyHalf.easyHalf f (BitString.listRow (n + 1) 0 X)).take (1 * (n + 1)))) ==
          OneWayEasyHalf.easyHalf f (BitString.listRow (n + 1) 0 X)) true
    have hrow : ((BitString.uniformList (n + 1)).map fun x => x.headD false) true =
        ((BitString.uniformList (1 * (n + 1))).map
          fun X => (BitString.listRow (n + 1) 0 X).headD false) true := by
      have hu := congrArg (fun p => (p.map (fun x : List Bool => x.headD false)) true)
        (BitString.uniformList_map_listRow (count := 1) (width := n + 1) (row := 0) one_pos)
      simpa only [PMF.map_comp, Function.comp_def] using hu.symm
    rw [hrow]
    refine Cslib.Probability.PMF.map_true_mono _ fun X hX hhd => ?_
    have hlen_X : X.length = 1 * (n + 1) := BitString.length_of_mem_support_uniformList hX
    have hrow0 : BitString.listRow (n + 1) 0 X = X := by
      rw [BitString.listRow_zero]
      exact BitString.ofFn_ofList (by omega)
    rw [hrow0] at hhd ⊢
    have hX_ne : X ≠ [] := fun hnil => by simp [hnil] at hlen_X
    obtain ⟨hd, tl, rfl⟩ := List.exists_cons_of_ne_nil hX_ne
    simp only [List.headD_cons] at hhd
    subst hhd
    rw [OneWayEasyHalf.easyHalf_true_cons, List.take_of_length_le hlen_X.le, hrow0,
      OneWayEasyHalf.easyHalf_true_cons, beq_self_eq_true]
  simpa using hle

/-- Concrete refutation for single-block `easyHalf f`: no `Game.SuccWithin` class admitting
`idInverter` can hold below `2⁻¹`. -/
theorem not_familyInversion_parallelCore_one_easyHalf_succWithin {Resource : Type*}
    (f : List Bool → List Bool)
    (Within : ℕ → Resource → Inverter → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r : Resource} (hadmit : Within n r idInverter) (hε : ε n r < (2 : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin
        (fun adv idx => ProbComp.eval
          (OneWayReindex.familyInversionGame (fun idx => 1 * (idx + 1))
            (parallelCore (fun _ => 1) (fun idx => idx + 1) (OneWayEasyHalf.easyHalf f))
            adv idx))
        Within ε := by
  intro hsucc
  have hle := hsucc n r idInverter hadmit
  exact (not_le_of_gt hε)
    ((inv_two_le_succProbability_familyInversion_parallelCore_one_easyHalf f n).trans hle)

/-- **Constant block-count `easyHalf` direct-product separation**: for any constant block count `K`
and any `f : List Bool → List Bool`, `idInverter` wins `familyInversionGame` on `K`-block
`parallelCore (fun _ => K) (fun n => n + 1) (OneWayEasyHalf.easyHalf f)` with probability at
least `(2 : ℝ≥0)⁻¹ ^ K` for every `n`. -/
theorem inv_two_pow_le_succProbability_familyInversion_parallelCore_constBlocks_easyHalf
    (K : ℕ) (f : List Bool → List Bool) (n : ℕ) :
    ((2 : ℝ≥0)⁻¹) ^ K ≤ Game.succProbability (ProbComp.eval
      (OneWayReindex.familyInversionGame (fun idx => K * (idx + 1))
        (parallelCore (fun _ => K) (fun idx => idx + 1) (OneWayEasyHalf.easyHalf f))
        idInverter n)) := by
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  have hhead : ((BitString.uniformList (n + 1)).map (fun x => x.headD false)) true =
      ((2 : ℝ≥0)⁻¹ : ENNReal) := by
    simp [BitString.uniformList_succ, pmf_norm]
  have hall : (((BitString.uniformList (K * (n + 1))).map fun X =>
      (List.range K).all fun j => (BitString.listRow (n + 1) j X).headD false) true) =
      (((2 : ℝ≥0)⁻¹ : ENNReal) ^ K) := by
    rw [BitString.uniformList_all_listRow_true K (n + 1) (fun x => x.headD false), hhead]
  have hle : (((BitString.uniformList (K * (n + 1))).map fun X =>
      (List.range K).all fun j => (BitString.listRow (n + 1) j X).headD false) true) ≤
      (ProbComp.eval (OneWayReindex.familyInversionGame (fun idx => K * (idx + 1))
        (parallelCore (fun _ => K) (fun idx => idx + 1) (OneWayEasyHalf.easyHalf f))
        idInverter n)) true := by
    simp only [OneWayReindex.familyInversionGame, idInverter, ProbComp.eval_bind,
      BitString.eval_sampleList, ProbComp.eval_pure, PMF.pure_bind]
    change ((BitString.uniformList (K * (n + 1))).map _ ) true ≤
      ((BitString.uniformList (K * (n + 1))).map _) true
    refine Cslib.Probability.PMF.map_true_mono _ fun X hX htrue => ?_
    have hX_len : X.length = K * (n + 1) := BitString.length_of_mem_support_uniformList hX
    have hblocks : ∀ j ∈ List.range K,
        OneWayEasyHalf.easyHalf f (BitString.listRow (n + 1) j X) =
          BitString.listRow (n + 1) j X := by
      intro j hj
      have hhd : (BitString.listRow (n + 1) j X).headD false = true :=
        List.all_eq_true.mp htrue j hj
      have hlen_j : (BitString.listRow (n + 1) j X).length = n + 1 :=
        BitString.length_listRow (n + 1) j X
      have hne : BitString.listRow (n + 1) j X ≠ [] := fun hnil => by simp [hnil] at hlen_j
      obtain ⟨hd, tl, hcons⟩ := List.exists_cons_of_ne_nil hne
      rw [hcons] at hhd ⊢
      simp only [List.headD_cons] at hhd
      subst hhd
      exact OneWayEasyHalf.easyHalf_true_cons f tl
    have hpar_eq : parallelCore (fun _ => K) (fun idx => idx + 1)
        (OneWayEasyHalf.easyHalf f) n X = X := by
      have hflat : (List.range K).flatMap (fun j => BitString.listRow (n + 1) j X) = X := by
        simpa [BitString.listRows, List.flatten_eq_flatMap, List.flatMap_map] using
          BitString.flatten_listRows_of_length hX_len
      calc
        parallelCore (fun _ => K) (fun idx => idx + 1) (OneWayEasyHalf.easyHalf f) n X
          = (List.range K).flatMap (fun j =>
              OneWayEasyHalf.easyHalf f (BitString.listRow (n + 1) j X)) := rfl
        _ = (List.range K).flatMap (fun j => BitString.listRow (n + 1) j X) :=
              List.flatMap_congr hblocks
        _ = X := hflat
    rw [hpar_eq, List.take_of_length_le hX_len.le, hpar_eq, beq_self_eq_true]
  rw [hall] at hle
  rw [ENNReal.coe_pow, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
  exact hle

/-- Concrete refutation for constant block count `k n = K` on `easyHalf f`: no `Game.SuccWithin`
class admitting `idInverter` can hold below `(2 : ℝ≥0)⁻¹ ^ K`. -/
theorem not_familyInversion_parallelCore_constBlocks_easyHalf_succWithin {Resource : Type*}
    (K : ℕ) (f : List Bool → List Bool)
    (Within : ℕ → Resource → Inverter → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r : Resource} (hadmit : Within n r idInverter) (hε : ε n r < ((2 : ℝ≥0)⁻¹) ^ K) :
    ¬ Game.SuccWithin
        (fun adv idx => ProbComp.eval
          (OneWayReindex.familyInversionGame (fun idx => K * (idx + 1))
            (parallelCore (fun _ => K) (fun idx => idx + 1) (OneWayEasyHalf.easyHalf f))
            adv idx))
        Within ε := by
  intro hsucc
  have hle := hsucc n r idInverter hadmit
  exact (not_le_of_gt hε)
    ((inv_two_pow_le_succProbability_familyInversion_parallelCore_constBlocks_easyHalf
      K f n).trans hle)

/-- Asymptotic refutation for constant block count `k n = K` on `easyHalf f`: for any fixed `K`
and `f : List Bool → List Bool`, `parallelCore (fun _ => K) (fun n => n + 1) (easyHalf f)` does
not have `Negligible` inversion probability against `IsPPT` adversaries. -/
theorem not_negligible_familyInversion_parallelCore_constBlocks_easyHalf
    (K : ℕ) (f : List Bool → List Bool) :
    ¬ (∀ adv : Inverter, IsPPT encBits adv →
      Negligible (fun n => Game.succProbability (ProbComp.eval
        (OneWayReindex.familyInversionGame (fun idx => K * (idx + 1))
          (parallelCore (fun _ => K) (fun idx => idx + 1) (OneWayEasyHalf.easyHalf f))
          adv n)))) := by
  intro hneg
  have hge := fun n =>
    inv_two_pow_le_succProbability_familyInversion_parallelCore_constBlocks_easyHalf K f n
  have hnegl := hneg idInverter isPPT_idInverter
  have hconst : Negligible (fun _ : ℕ => ((2 : ℝ≥0)⁻¹) ^ K) :=
    negligible_of_le hnegl hge
  exact not_negligible_const (pow_ne_zero K (by norm_num)) hconst

/-- **Unbounded-inverter break**: `unboundedBlockPreimageInverter m core` succeeds with exact
probability `1` in `OneWayReindex.familyInversionGame m core` at every parameter `n`. -/
theorem succProbability_familyInversion_unbounded_eq_one
    (m : ℕ → ℕ) (core : ℕ → List Bool → List Bool) (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (OneWayReindex.familyInversionGame m core
        (unboundedBlockPreimageInverter m core) n)) = 1 := by
  classical
  refine le_antisymm (Game.succProbability_le_one _)
    (Game.le_succProbability_iff_le_apply_true.mpr ?_)
  unfold OneWayReindex.familyInversionGame unboundedBlockPreimageInverter
  simp only [ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
  refine PMF.le_bind_apply_on_support _ fun X hX => ?_
  have hX_len : X.length = m n := BitString.length_of_mem_support_uniformList hX
  have hex : ∃ x : List Bool, x.length = m n ∧ core n x = core n X := ⟨X, hX_len, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hspec := hex.choose_spec
  simp [List.take_of_length_le hspec.1.le, hspec.2]

/-- Resource separation: no `Game.SuccWithin` class admitting `unboundedBlockPreimageInverter` can
bound `familyInversionGame m core` below `1`, showing why computational bounds must enforce
polynomial runtime control profiles such as `WithinInverterControl`. -/
theorem not_familyInversion_succWithin_of_unbounded {Resource : Type*}
    (m : ℕ → ℕ) (core : ℕ → List Bool → List Bool)
    (Within : ℕ → Resource → Inverter → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r : Resource} (hadmit : Within n r (unboundedBlockPreimageInverter m core))
    (hε : ε n r < 1) :
    ¬ Game.SuccWithin
        (fun adv idx => ProbComp.eval (OneWayReindex.familyInversionGame m core adv idx))
        Within ε := by
  intro hsucc
  have hle := hsucc n r (unboundedBlockPreimageInverter m core) hadmit
  rw [succProbability_familyInversion_unbounded_eq_one m core n] at hle
  exact (not_le_of_gt hε) hle

end OneWayAmplification

end Cslib.Crypto
