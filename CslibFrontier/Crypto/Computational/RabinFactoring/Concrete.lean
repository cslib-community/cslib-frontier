/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Computational.Factoring.Concrete
public import CslibFrontier.Crypto.Computational.QuadraticResiduosity.Concrete
public import CslibFrontier.Crypto.Computational.RabinFactoring
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite-Control Concrete Bounds and Separations for Rabin Factoring

Provides finite-control `ControlTime.ControlProfile` admissibility predicates
(`WithinFactoringControl` and `WithinRabinInversionControl`), reduction-overhead lifting across
`factorToRabin`, `rabinToFactor`, and `factorToQR`, concrete success/equivalence transfers,
asymptotic recovery of `FactoringHard` and `RabinOneWay`, an intrinsic `N⁻¹` Rabin squaring
guessing floor (`rabinTrivialOneInverter`), weak-modulus attacks lifted to `BlumGen` and
`rabinInversionGame`, and a concrete non-Blum sharpness counterexample on `N = 5 * 13 = 65`
(`CslibFrontier/Crypto/Computational/RabinFactoring.lean`,
`CslibFrontier/Crypto/Computational/Factoring/Concrete.lean`,
`CslibFrontier/Crypto/Computational/QuadraticResiduosity/Concrete.lean`).

## Main definitions

* `Cslib.Crypto.WithinFactoringControl`: finite-control `ControlProfile` admissibility predicate
  for factoring algorithms on `encProd encUnary encNat`.
* `Cslib.Crypto.WithinRabinInversionControl`: finite-control `ControlProfile` admissibility
  predicate for Rabin inverters on `encModulusChallengeInput`.
* `Cslib.Crypto.keepPrepPostControlProfile`, `Cslib.Crypto.sampleKeepPrepPostControlProfile`:
  monotone polynomial-preserving `ControlProfile` lifts for keep-prepare-postprocess and
  sample-keep-prepare-postprocess reductions.
* `Cslib.Crypto.rabinTrivialOneInverter`: constant `1`-returning uniform strict-PPT Rabin
  inverter.

## Main results

* `Cslib.Crypto.factoringHard_of_controlWithin`, `Cslib.Crypto.rabinOneWay_of_controlWithin`,
  `Cslib.Crypto.factoringHard_of_modulusFactoringControlWithin`: asymptotic recovery from
  polynomially bounded finite-control bounds.
* `Cslib.Crypto.exists_withinRabinInversionControl_factorToRabin`,
  `Cslib.Crypto.exists_withinQRControl_factorToQR`,
  `Cslib.Crypto.exists_withinFactoringControl_rabinToFactor`: adversary-independent finite-control
  lifting of `factorToRabin`, `factorToQR`, and `rabinToFactor`.
* `Cslib.Crypto.factoring_succWithin_of_rabinControlWithin`,
  `Cslib.Crypto.rabinInversion_succWithin_of_factoringControlWithin`,
  `Cslib.Crypto.factoring_succWithin_of_qrControlWithin`,
  `Cslib.Crypto.rabinInversion_succWithin_of_qrControlWithin`: concrete `Game.SuccWithin` transfers
  with explicit `1`-to-`1` and factor-`3` reduction bounds.
* `Cslib.Crypto.succProbability_rabinInversionGame_trivialOne_ge`,
  `Cslib.Crypto.not_rabinInversion_succWithin_of_modulus_le`,
  `Cslib.Crypto.not_rabinOneWay_of_nonnegl_modulus_inv`: intrinsic `(M : ℝ≥0)⁻¹` guessing floor
  and small-modulus refutations of `rabinInversionGame` and `RabinOneWay`.
* `Cslib.Crypto.not_rabinControlWithin_of_sharedFactor`,
  `Cslib.Crypto.not_rabinControlWithin_of_closeFactors`,
  `Cslib.Crypto.not_rabinControlWithin_of_linearCloseFactors`,
  `Cslib.Crypto.succProbability_rabinInversionGame_rho_ge`: shared-factor, Fermat close-factor,
  linear-relation, and Pollard's rho lower bounds and refutations lifted through `factorToRabin`.
* `Cslib.Crypto.succProbability_rabinInversionGame_factorToRabin_eq_one`,
  `Cslib.Crypto.crtSqrt_nonBlum_65_ne`: exact `= 1` tightness for `factorToRabin` on supported
  Blum factorizations and failure of `crtSqrt` outside `BlumDesc` (`N = 5 * 13 = 65`).

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020],
  Section 9.2.3 (Definition 9.45) and Section 15.5.2 (context only; locator not inspected).
* [S. Goldwasser, M. Bellare, *Lecture Notes on Cryptography*][GoldwasserBellare2008],
  Sections 2.3.4–2.3.5, pp. 29–33, and Appendix B.2, p. 252.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Sections 16.4.2 and 16.4.2.1, pp. 698–699, and Exercise 16.9(a), p. 709.
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Finite-control predicates, shared lifting, and asymptotic recovery -/

/-- A factoring algorithm runs within the finite-control profile `B` (`B.tapes`, `B.states`,
`B.profile`) on `encProd encUnary encNat`. -/
abbrev WithinFactoringControl (n : ℕ) (B : ControlProfile)
    (F : ℕ → ℕ → ProbComp (ℕ × ℕ)) : Prop :=
  WithinControlProfile (encProd encUnary encNat) (encProd encNat encNat) n B
    fun input => F input.1 input.2

/-- A Rabin inverter runs within the finite-control profile `B` (`B.tapes`, `B.states`,
`B.profile`) on `encModulusChallengeInput ⟨n, (N, y)⟩`. -/
abbrev WithinRabinInversionControl (n : ℕ) (B : ControlProfile)
    (A : ℕ → ℕ × ℕ → ProbComp ℕ) : Prop :=
  WithinControlProfile encModulusChallengeInput encNat n B fun input => A input.1 input.2

-- Checked input-reading non-vacuity witnesses for `WithinFactoringControl` and
-- `WithinRabinInversionControl`.
private example :
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, WithinFactoringControl n B fun _ N => pure (rabinFactorPair N N)) ∧
    (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, WithinRabinInversionControl n B fun _ Ny => pure (rabinEval Ny.1 Ny.2)) := by
  have hfac : ComputableInPolyTime (fun x : ℕ × ℕ => rabinFactorPair x.2 x.2)
      (encProd encUnary encNat) (encProd encNat encNat) := by
    realize_ppt [rabinFactorPair]
  have hrab : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => rabinEval x.2.1 x.2.2)
      encModulusChallengeInput encNat := by
    unfold rabinEval
    have hm := @ComputableInPolyTime.binary_mod'
    simp only [pow_two]
    fun_prop
  exact ⟨exists_withinControlProfile_of_isPPTOn hfac.isPPTOn,
    exists_withinControlProfile_of_isPPTOn hrab.isPPTOn⟩

/-- Recover asymptotic `FactoringHard gen` from finite-control `WithinFactoringControl` bounds
negligible along every polynomially bounded step profile. -/
theorem factoringHard_of_controlWithin {gen : BlumGen} {ε : ℕ → ControlProfile → ℝ≥0}
    (hFac : Game.SuccWithin (factoringGame gen) WithinFactoringControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    FactoringHard gen := by
  intro F hF
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hF
  exact negligible_of_le (hneg B hB) fun n => hFac n B F (hw n)

/-- Recover asymptotic `RabinOneWay gen` from finite-control `WithinRabinInversionControl` bounds
negligible along every polynomially bounded step profile. -/
theorem rabinOneWay_of_controlWithin {gen : BlumGen} {ε : ℕ → ControlProfile → ℝ≥0}
    (hRab : Game.SuccWithin (rabinInversionGame gen) WithinRabinInversionControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    RabinOneWay gen := by
  intro A hA
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg B hB) fun n => hRab n B A (hw n)

/-- Recover `FactoringHard gen` from `modulusFactoringGame` bounds over the pushed-forward
modulus distribution `(gen n).map BlumDesc.modulus` using `WithinFactoringControl`. -/
theorem factoringHard_of_modulusFactoringControlWithin {gen : BlumGen}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hMod : Game.SuccWithin (modulusFactoringGame fun k => (gen k).map BlumDesc.modulus)
      WithinFactoringControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    FactoringHard gen :=
  factoringHard_of_controlWithin
    (fun n B F hw => (factoringGame_eq_modulusFactoringGame gen F n ▸ hMod n B F hw))
    hneg

/-- Finite-control profile lifted across deterministic keep-prepare `(c, d)` ahead of a subroutine
followed by deterministic polynomial-time postprocessing. -/
@[expose] def keepPrepPostControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := seqTime (Encryption.twoStageStep1 c d B.profile) (gluePoly c d)

/-- Polynomial closure of `keepPrepPostControlProfile`. -/
theorem polynomiallyBounded_keepPrepPostControlProfile {kGlue sGlue c d : ℕ}
    {B : ControlProfile} (hB : PolynomiallyBounded B.profile) :
    PolynomiallyBounded (keepPrepPostControlProfile kGlue sGlue c d B).profile :=
  polynomiallyBounded_seqTime (Encryption.polynomiallyBounded_twoStageStep1 hB)
    (polynomiallyBounded_gluePoly c d)

/-- Finite-control profile lifted across a strict-PPT sampling stage, deterministic keep-prepare, a
subroutine, and deterministic polynomial-time postprocessing. -/
@[expose] def sampleKeepPrepPostControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := seqTime (seqTime (fun m => 2 * gluePoly c d m)
    (Encryption.twoStageStep1 c d B.profile)) (gluePoly c d)

/-- Polynomial closure of `sampleKeepPrepPostControlProfile`. -/
theorem polynomiallyBounded_sampleKeepPrepPostControlProfile {kGlue sGlue c d : ℕ}
    {B : ControlProfile} (hB : PolynomiallyBounded B.profile) :
    PolynomiallyBounded (sampleKeepPrepPostControlProfile kGlue sGlue c d B).profile :=
  polynomiallyBounded_seqTime
    (polynomiallyBounded_seqTime ((PolynomiallyBounded.const 2).mul
      (polynomiallyBounded_gluePoly c d)) (Encryption.polynomiallyBounded_twoStageStep1 hB))
    (polynomiallyBounded_gluePoly c d)

private theorem exists_withinControlProfile_keepPrepPost {α β γ δ : Type}
    {input : α ↪ List Bool} {target : β ↪ List Bool}
    {mid : γ ↪ List Bool} {output : δ ↪ List Bool}
    {prep : α → β} {post : α × γ → δ}
    (hprep : ComputableInPolyTime prep input target)
    (hpost : ComputableInPolyTime post (encProd input mid) output) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (prog : β → ProbComp γ),
        WithinControlProfile target mid n B prog →
        WithinControlProfile input output n (keepPrepPostControlProfile kGlue sGlue c d B)
          (fun a => (fun x => post (a, x)) <$> prog (prep a)) := by
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := Encryption.exists_keep_prep_controlTime hprep
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := exists_pure_controlTime hpost
  let c := c₁ + c₂
  let d := d₁ + d₂
  refine ⟨t₂ + t₁ + 2, s₁ + s₂ + compOverheadStates, c, d, by omega, by omega,
    fun n B prog hP => ?_⟩
  have hs1 := (h1 hP).mono le_rfl le_rfl fun a =>
    Encryption.twoStageStep1_le (c' := c) (d' := d) (by omega) (by omega) (fun _ => le_rfl) _
  have hs2 := h2.mono le_rfl le_rfl fun z =>
    gluePoly_mono (c' := c) (d' := d) (by omega) (by omega) le_rfl
  refine ((ComputesInControlTimeOn.bind_seqTime (gluePoly_mono_right c d) hs1 hs2).mono
    ?_ ?_ fun _ => le_rfl).congr fun a => ?_
  · dsimp only [keepPrepPostControlProfile]; omega
  · dsimp only [keepPrepPostControlProfile]; omega
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map,
    Function.comp_def]
  rfl

/-- Adversary-independent finite-control overhead `(kGlue, sGlue, c, d)` lifting every
`WithinFactoringControl` solver `F` to `WithinRabinInversionControl` on `factorToRabin F`. -/
theorem exists_withinRabinInversionControl_factorToRabin :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (F : ℕ → ℕ → ProbComp (ℕ × ℕ)),
        WithinFactoringControl n B F →
        WithinRabinInversionControl n (keepPrepPostControlProfile kGlue sGlue c d B)
          (factorToRabin F) := by
  have hprep : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => (x.1, x.2.1))
      encModulusChallengeInput (encProd encUnary encNat) := by fun_prop
  have hpost : ComputableInPolyTime
      (fun z : (ℕ × ℕ × ℕ) × ℕ × ℕ =>
        if 1 < z.2.1 ∧ 1 < z.2.2 ∧ z.2.1 * z.2.2 = z.1.2.1 then
          crtSqrt z.1.2.2 z.2.1 z.2.2
        else 0)
      (encProd encModulusChallengeInput (encProd encNat encNat)) encNat := by
    have hcrt : ComputableInPolyTime
        (fun z : (ℕ × ℕ × ℕ) × ℕ × ℕ => crtSqrt z.1.2.2 z.2.1 z.2.2)
        (encProd encModulusChallengeInput (encProd encNat encNat)) encNat := by
      unfold crtSqrt
      dsimp only
      have _ : ComputableInPolyTime
          (fun x : (ℕ × ℕ × ℕ) × ℕ × ℕ =>
            x.1.2.2 ^ ((x.2.1 + 1) / 4) % (if x.2.1 = 0 then 1 else x.2.1))
          (encProd encModulusChallengeInput (encProd encNat encNat)) encNat :=
        ComputableInPolyTime.binary_powMod (by realize_ppt) (by realize_ppt) (by realize_ppt)
          fun x => by split_ifs <;> omega
      have _ : ComputableInPolyTime
          (fun x : (ℕ × ℕ × ℕ) × ℕ × ℕ =>
            x.1.2.2 ^ ((x.2.2 + 1) / 4) % (if x.2.2 = 0 then 1 else x.2.2))
          (encProd encModulusChallengeInput (encProd encNat encNat)) encNat :=
        ComputableInPolyTime.binary_powMod (by realize_ppt) (by realize_ppt) (by realize_ppt)
          fun x => by split_ifs <;> omega
      have _ : ComputableInPolyTime
          (fun x : (ℕ × ℕ × ℕ) × ℕ × ℕ =>
            x.2.2 ^ (x.2.1 - 2) % (if x.2.1 = 0 then 1 else x.2.1))
          (encProd encModulusChallengeInput (encProd encNat encNat)) encNat :=
        ComputableInPolyTime.binary_powMod (by realize_ppt) (by realize_ppt) (by realize_ppt)
          fun x => by split_ifs <;> omega
      realize_ppt
    realize_ppt
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := exists_withinControlProfile_keepPrepPost hprep hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B F hF => ?_⟩
  refine (hwrap n B (fun p => F p.1 p.2) hF).congr fun x => ?_
  simp only [factorToRabin, ProbComp.eval_bind, ProbComp.eval_map, ← PMF.bind_pure_comp]
  refine congrArg (PMF.bind (ProbComp.eval (F x.1 x.2.1))) (funext fun a => ?_)
  dsimp only [Function.comp_def]
  split_ifs <;> simp only [ProbComp.eval_pure]

/-- Adversary-independent finite-control overhead `(kGlue, sGlue, c, d)` lifting every
`WithinFactoringControl` solver `F` to `WithinQRControl` on `factorToQR F`. -/
theorem exists_withinQRControl_factorToQR :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (F : ℕ → ℕ → ProbComp (ℕ × ℕ)),
        WithinFactoringControl n B F →
        WithinQRControl n (keepPrepPostControlProfile kGlue sGlue c d B) (factorToQR F) := by
  have hprep : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => (x.1, x.2.1))
      encQRInput (encProd encUnary encNat) := by fun_prop
  have hpost : ComputableInPolyTime
      (fun z : (ℕ × ℕ × ℕ) × ℕ × ℕ => qrEulerTest z.1.2.1 z.1.2.2 z.2.1 z.2.2)
      (encProd encQRInput (encProd encNat encNat)) encBool := by
    have _ : ComputableInPolyTime
        (fun x : (ℕ × ℕ × ℕ) × ℕ × ℕ =>
          x.1.2.2 ^ (x.2.1 / 2) % (if x.2.1 = 0 then 1 else x.2.1))
        (encProd encQRInput (encProd encNat encNat)) encNat :=
      ComputableInPolyTime.binary_powMod (by realize_ppt) (by realize_ppt) (by realize_ppt)
        fun x => by split_ifs <;> omega
    unfold qrEulerTest
    realize_ppt
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := exists_withinControlProfile_keepPrepPost hprep hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B F hF => ?_⟩
  refine (hwrap n B (fun p => F p.1 p.2) hF).congr fun x => ?_
  simp only [factorToQR, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
  rfl

/-- Adversary-independent finite-control overhead `(kGlue, sGlue, c, d)` lifting every
`WithinRabinInversionControl` inverter `A` to `WithinFactoringControl` on `rabinToFactor A`. -/
theorem exists_withinFactoringControl_rabinToFactor :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (A : ℕ → ℕ × ℕ → ProbComp ℕ),
        WithinRabinInversionControl n B A →
        WithinFactoringControl n (sampleKeepPrepPostControlProfile kGlue sGlue c d B)
          (rabinToFactor A) := by
  have hlen : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.2.bits.length)
      (encProd encUnary encNat) encUnary := by fun_prop
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_keep_ppt_controlTime hlen.sampleList
  have hprep : ComputableInPolyTime
      (fun z : (ℕ × ℕ) × List Bool =>
        (z.1.1, (z.1.2, rabinEval z.1.2 (ofBits z.2))))
      (encProd (encProd encUnary encNat) encBits) encModulusChallengeInput := by
    unfold rabinEval
    have hm := @ComputableInPolyTime.binary_mod'
    simp only [pow_two]
    fun_prop
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := Encryption.exists_keep_prep_controlTime hprep
  have hpost : ComputableInPolyTime
      (fun w : ((ℕ × ℕ) × List Bool) × ℕ =>
        let x := ofBits w.1.2
        let N := w.1.1.2
        let g0 := Nat.gcd x N
        if 1 < g0 ∧ g0 < N then rabinFactorPair x N else rabinFactorPair (x + w.2) N)
      (encProd (encProd (encProd encUnary encNat) encBits) encNat) (encProd encNat encNat) := by
    realize_ppt [rabinFactorPair]
  obtain ⟨t₃, s₃, c₃, d₃, hc₃, hd₃, h3⟩ := exists_pure_controlTime hpost
  let c := c₁ + c₂ + c₃
  let d := d₁ + d₂ + d₃
  refine ⟨t₃ + (t₂ + t₁ + 2) + 2, s₁ + s₂ + compOverheadStates + s₃ + compOverheadStates,
    c, d, by omega, by omega, fun n B A hA => ?_⟩
  have hs1 := h1.mono le_rfl le_rfl fun p =>
    Nat.mul_le_mul_left 2 (gluePoly_mono (c' := c) (d' := d) (by omega) (by omega) le_rfl)
  have hs2 := (h2 hA).mono le_rfl le_rfl fun z =>
    Encryption.twoStageStep1_le (c' := c) (d' := d) (by omega) (by omega) (fun _ => le_rfl) _
  have hs12 := ComputesInControlTimeOn.bind_seqTime
    (t₁ := fun m => 2 * gluePoly c d m) (Encryption.twoStageStep1_mono c d B.profile) hs1 hs2
  have hs3 := h3.mono le_rfl le_rfl fun w =>
    gluePoly_mono (c' := c) (d' := d) (by omega) (by omega) le_rfl
  refine ((ComputesInControlTimeOn.bind_seqTime (gluePoly_mono_right c d) hs12 hs3).mono
    ?_ ?_ fun _ => le_rfl).congr fun p => ?_
  · dsimp only [sampleKeepPrepPostControlProfile]; omega
  · dsimp only [sampleKeepPrepPostControlProfile]; omega
  simp only [rabinToFactor, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
  rw [PMF.bind_map, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
  dsimp only [Function.comp_def]
  by_cases hg : 1 < Nat.gcd (ofBits r) p.2 ∧ Nat.gcd (ofBits r) p.2 < p.2
  · rw [ite_eq_left hg, ProbComp.eval_pure, PMF.bind_map]
    simp only [Function.comp_def, hg, true_and, ↓reduceIte]
    exact PMF.bind_const _ _
  · rw [ite_eq_right hg, PMF.bind_map, ProbComp.eval_bind]
    simp only [Function.comp_def, hg, ↓reduceIte, ProbComp.eval_pure]

/-- Concrete factoring security from concrete `WithinRabinInversionControl` security bounds
(zero multiplicative overhead). -/
theorem factoring_succWithin_of_rabinControlWithin {gen : BlumGen}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hRab : Game.SuccWithin (rabinInversionGame gen) WithinRabinInversionControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin (factoringGame gen) WithinFactoringControl fun n B =>
        ε n (keepPrepPostControlProfile kGlue sGlue c d B) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := exists_withinRabinInversionControl_factorToRabin
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n B F hF =>
    (succProbability_factoringGame_le gen F n).trans (hRab n _ (factorToRabin F) (hwrap n B F hF))⟩

/-- Concrete Rabin inversion security from concrete `WithinFactoringControl` security bounds
(explicit factor-`3` tight loss). -/
theorem rabinInversion_succWithin_of_factoringControlWithin {gen : BlumGen}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hFac : Game.SuccWithin (factoringGame gen) WithinFactoringControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin (rabinInversionGame gen) WithinRabinInversionControl fun n B =>
        3 * ε n (sampleKeepPrepPostControlProfile kGlue sGlue c d B) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := exists_withinFactoringControl_rabinToFactor
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA =>
    (succProbability_rabinInversionGame_le gen A n).trans
      (mul_le_mul_of_nonneg_left (hFac n _ (rabinToFactor A) (hwrap n B A hA)) (by positivity))⟩

/-- Concrete factoring security for `BlumGen` from concrete `WithinQRControl` bounds on a
matching `ModulusDesc` setup. -/
theorem factoring_succWithin_of_qrControlWithin {setup : ℕ → PMF ModulusDesc} {gen : BlumGen}
    (hmod : ∀ n, (setup n).map ModulusDesc.modulus = (gen n).map BlumDesc.modulus)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hQR : Game.IndistinguishableWithin (qrRealGame setup) (qrIdealGame setup) WithinQRControl ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin (factoringGame gen) WithinFactoringControl fun n B =>
        ε n (keepPrepPostControlProfile kGlue sGlue c d B) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := exists_withinQRControl_factorToQR
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B F hF => ?_⟩
  have hgen : (fun k => (setup k).map ModulusDesc.modulus) =
      fun k => (gen k).map BlumDesc.modulus := funext hmod
  rw [factoringGame_eq_modulusFactoringGame, ← hgen, ← advantage_qrGame_factorToQR setup F n]
  exact hQR n _ (factorToQR F) (hwrap n B F hF)

/-- Concrete Rabin inversion security from concrete `WithinQRControl` bounds on a matching
`ModulusDesc` setup (`3 * ε` composition). -/
theorem rabinInversion_succWithin_of_qrControlWithin {setup : ℕ → PMF ModulusDesc} {gen : BlumGen}
    (hmod : ∀ n, (setup n).map ModulusDesc.modulus = (gen n).map BlumDesc.modulus)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hQR : Game.IndistinguishableWithin (qrRealGame setup) (qrIdealGame setup) WithinQRControl ε) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      Game.SuccWithin (rabinInversionGame gen) WithinRabinInversionControl fun n B =>
        3 * ε n (keepPrepPostControlProfile k₁ s₁ c₁ d₁
          (sampleKeepPrepPostControlProfile k₂ s₂ c₂ d₂ B)) := by
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hFac⟩ := factoring_succWithin_of_qrControlWithin hmod hQR
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, hRab⟩ := exists_withinFactoringControl_rabinToFactor
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun n B A hA => ?_⟩
  exact (succProbability_rabinInversionGame_le gen A n).trans
    (mul_le_mul_of_nonneg_left (hFac n _ (rabinToFactor A) (hRab n B A hA)) (by positivity))

/-! ### 2. Intrinsic guessing floor, weak-modulus breaks, and non-Blum sharpness -/

/-- Constant `1`-returning uniform strict-PPT Rabin inverter: succeeds whenever the challenge
equals `1 mod N` (in particular on both `1` and `N - 1 mod N` preimages). -/
@[expose] def rabinTrivialOneInverter : ℕ → ℕ × ℕ → ProbComp ℕ :=
  fun _ _ => pure 1

/-- `rabinTrivialOneInverter` is uniformly strict PPT. -/
theorem isPPTOn_rabinTrivialOneInverter :
    IsPPTOn encModulusChallengeInput encNat fun input =>
      rabinTrivialOneInverter input.1 input.2 := by
  realize_ppt [rabinTrivialOneInverter]

/-- Whenever every Blum modulus in `(gen n).support` satisfies `desc.modulus ≤ M`,
`rabinTrivialOneInverter` inverts `rabinInversionGame gen` at `n` with probability at least
`(M : ℝ≥0)⁻¹`. -/
theorem succProbability_rabinInversionGame_trivialOne_ge (gen : BlumGen) (n M : ℕ)
    (hle : ∀ desc ∈ (gen n).support, desc.modulus ≤ M) :
    (M : ℝ≥0)⁻¹ ≤ Game.succProbability (rabinInversionGame gen rabinTrivialOneInverter n) := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  simp only [rabinInversionGame, rabinTrivialOneInverter, Bind.bind,
    ProbComp.eval_pure, BitString.eval_sampleList, PMF.bind_apply, PMF.monad_pure_eq_pure,
    PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq, ite_mul, one_mul, zero_mul,
    tsum_ite_eq, BitString.uniformList, PMF.bind_map, Function.comp_def,
    PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    tsum_fintype, ← Finset.mul_sum, ENNReal.coe_inv (Nat.cast_ne_zero.mpr hM),
    ENNReal.coe_natCast]
  refine Probability.PMF.le_tsum_mul_of_support (gen n) fun desc hdesc => ?_
  set N := desc.modulus
  set L := 2 * N.bits.length
  have hN21 : 21 ≤ N := desc.twentyOne_le_modulus
  have hNleM : N ≤ M := hle desc hdesc
  have hbits : N < 2 ^ N.bits.length := Nat.size_eq_bits_len N ▸ Nat.lt_size_self N
  have hsq : N * N ≤ 2 ^ L := by
    simpa [L, two_mul, pow_add] using Nat.mul_le_mul hbits.le hbits.le
  have hqpos : 1 ≤ 2 ^ L / N :=
    Nat.div_pos (le_trans (Nat.le_mul_of_pos_right N (by omega)) hsq) (by omega)
  have hmul : 2 ^ L ≤ (2 * (2 ^ L / N)) * N := by
    have hlt := Nat.lt_div_mul_add (a := 2 ^ L) (by omega : 0 < N)
    calc 2 ^ L ≤ (2 ^ L / N) * N + N := by omega
      _ ≤ (2 ^ L / N) * N + (2 ^ L / N) * N :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_left N hqpos) _
      _ = (2 * (2 ^ L / N)) * N := by ring
  let φ : Bool × Fin (2 ^ L / N) → Fin (2 ^ L) := fun p =>
    ⟨p.2.val * N + (if p.1 then 1 else N - 1), by
      have h1 : (p.2.val + 1) * N ≤ 2 ^ L / N * N := Nat.mul_le_mul_right N p.2.isLt
      rw [Nat.add_mul, one_mul] at h1
      have h2 : 2 ^ L / N * N ≤ 2 ^ L := Nat.div_mul_le_self _ _
      have h3 : (if p.1 then 1 else N - 1) < N := by split_ifs <;> omega
      omega⟩
  have hφ_inj : Set.InjOn φ Set.univ := by
    rintro ⟨b₁, m₁⟩ _ ⟨b₂, m₂⟩ _ heq
    have hv : (φ (b₁, m₁)).val = (φ (b₂, m₂)).val := congrArg Fin.val heq
    have hmod : (φ (b₁, m₁)).val % N = (φ (b₂, m₂)).val % N := congrArg (· % N) hv
    simp only [φ, Nat.mul_add_mod_self_right] at hmod
    have hb : b₁ = b₂ := by
      rcases b₁ with _ | _ <;> rcases b₂ with _ | _
      · rfl
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt (by omega : N - 1 < N),
          Nat.mod_eq_of_lt (by omega : 1 < N)] at hmod
        omega
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt (by omega : 1 < N),
          Nat.mod_eq_of_lt (by omega : N - 1 < N)] at hmod
        omega
      · rfl
    subst hb
    simp only [φ, Nat.add_right_cancel_iff] at hv
    exact Prod.ext rfl (Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) hv))
  have hsum_eq : (∑ f : Fin L → Bool,
      if 1 ^ 2 % N = rabinEval N (ofBits (List.ofFn f)) then (1 : ℝ≥0∞) else 0) =
      ((Finset.univ.filter fun x : Fin (2 ^ L) =>
        1 ^ 2 % N = rabinEval N x.val).card : ℝ≥0∞) := by
    have heq := Fintype.sum_equiv (BitString.equivFin L)
      (fun f => if 1 ^ 2 % N = rabinEval N (ofBits (List.ofFn f)) then (1 : ℝ≥0∞) else 0)
      (fun x => if 1 ^ 2 % N = rabinEval N x.val then (1 : ℝ≥0∞) else 0)
      fun f => by rw [ofBits_ofFn]
    rw [heq, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hcard : 2 * (2 ^ L / N) ≤
      (Finset.univ.filter fun x : Fin (2 ^ L) => 1 ^ 2 % N = rabinEval N x.val).card := by
    have him := Finset.card_le_card_of_injOn φ (s := Finset.univ)
      (t := Finset.univ.filter fun x : Fin (2 ^ L) => 1 ^ 2 % N = rabinEval N x.val)
      (fun p _ => by
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [rabinEval]
        rw [eq_comm]
        change (φ p).val ^ 2 ≡ 1 ^ 2 [MOD N]
        have : Fact (1 < N) := ⟨by omega⟩
        rw [← ZMod.natCast_eq_natCast_iff]
        rcases p with ⟨_ | _, m⟩
        · have hm1 : ((N - 1 : ℕ) : ZMod N) = -1 := by
            rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
          simp [φ, hm1]
        · simp [φ])
      (fun a _ b _ h => hφ_inj (Set.mem_univ a) (Set.mem_univ b) h)
    simpa [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using him
  rw [hsum_eq, ← ENNReal.div_eq_inv_mul]
  calc (M : ℝ≥0∞)⁻¹ ≤ (N : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr hNleM)
    _ ≤ ((2 * (2 ^ L / N) : ℕ) : ℝ≥0∞) / ((2 ^ L : ℕ) : ℝ≥0∞) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (ENNReal.natCast_ne_top _)),
          ENNReal.inv_mul_le_iff (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _),
          ← Nat.cast_mul]
        exact Nat.cast_le.mpr (hmul.trans_eq (mul_comm _ _))
    _ ≤ ((Finset.univ.filter fun x : Fin (2 ^ L) =>
          1 ^ 2 % N = rabinEval N x.val).card : ℝ≥0∞) / ((2 ^ L : ℕ) : ℝ≥0∞) := by
        gcongr

/-- **Concrete `WithinRabinInversionControl` refutation:** there exists a polynomially bounded
`ControlProfile` `B` admitting `rabinTrivialOneInverter` at every security parameter that refutes
any `Game.SuccWithin` bound strictly below `(M : ℝ≥0)⁻¹` whenever all supported moduli at `n` are
bounded by `M`. -/
theorem not_rabinInversion_succWithin_of_modulus_le :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ m, WithinRabinInversionControl m B rabinTrivialOneInverter) ∧
      ∀ (gen : BlumGen) {ε : ℕ → ControlProfile → ℝ≥0} (n M : ℕ),
        (∀ desc ∈ (gen n).support, desc.modulus ≤ M) →
        ε n B < (M : ℝ≥0)⁻¹ →
        ¬ Game.SuccWithin (rabinInversionGame gen) WithinRabinInversionControl ε := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn isPPTOn_rabinTrivialOneInverter
  refine ⟨B, hB, hw, fun gen ε n M hle hε => Game.SuccWithin.not_of_lt n B _ (hw n) ?_⟩
  exact lt_of_lt_of_le hε (succProbability_rabinInversionGame_trivialOne_ge gen n M hle)

/-- **Asymptotic small-modulus refutation of `RabinOneWay`:** if every modulus in `(gen n).support`
is at most `M n` and `n ↦ (M n : ℝ≥0)⁻¹` is non-negligible, then `rabinTrivialOneInverter` breaks
`RabinOneWay gen`. -/
theorem not_rabinOneWay_of_nonnegl_modulus_inv {gen : BlumGen} {M : ℕ → ℕ}
    (hle : ∀ n, ∀ desc ∈ (gen n).support, desc.modulus ≤ M n)
    (hnonneg : ¬ Negligible fun n => (M n : ℝ≥0)⁻¹) :
    ¬ RabinOneWay gen := fun h =>
  hnonneg (negligible_of_le (h _ isPPTOn_rabinTrivialOneInverter)
    fun n => succProbability_rabinInversionGame_trivialOne_ge gen n (M n) (hle n))

private theorem exists_rabinControlRefutation_of_factoring (F : ℕ → ℕ → ProbComp (ℕ × ℕ))
    (hF : IsPPTOn (encProd encUnary encNat) (encProd encNat encNat) fun p => F p.1 p.2) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ m, WithinRabinInversionControl m B (factorToRabin F)) ∧
      ∀ (gen : BlumGen) {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ) {c : ℝ≥0},
        c ≤ Game.succProbability (factoringGame gen F n) →
        ε n B < c →
        ¬ Game.SuccWithin (rabinInversionGame gen) WithinRabinInversionControl ε := by
  obtain ⟨B₀, hB₀, hw₀⟩ := exists_withinControlProfile_of_isPPTOn hF
  obtain ⟨kGlue, sGlue, cGlue, dGlue, _, _, hwrap⟩ :=
    exists_withinRabinInversionControl_factorToRabin
  refine ⟨keepPrepPostControlProfile kGlue sGlue cGlue dGlue B₀,
    polynomiallyBounded_keepPrepPostControlProfile hB₀,
    fun m => hwrap m B₀ F (hw₀ m), fun gen ε n c hc hε => ?_⟩
  refine Game.SuccWithin.not_of_lt n _ (factorToRabin F) (hwrap n B₀ F (hw₀ n)) ?_
  exact lt_of_lt_of_le hε (hc.trans (succProbability_factoringGame_le gen F n))

/-- **Shared-factor refutation of concrete `WithinRabinInversionControl` security:** lifts
`knownCompanionGcdAdversary M₀` through `factorToRabin` when `M₀` is polytime computable. -/
theorem not_rabinControlWithin_of_sharedFactor {M₀ : ℕ → ℕ}
    (hM : ComputableInPolyTime M₀ encUnary encNat) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ m, WithinRabinInversionControl m B (factorToRabin (knownCompanionGcdAdversary M₀))) ∧
      ∀ (gen : BlumGen) {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ) (S : Set ℕ),
        (∀ N ∈ S, SharesFactorWith (M₀ n) N) →
        ε n B < (((gen n).map BlumDesc.modulus).toOuterMeasure S).toNNReal →
        ¬ Game.SuccWithin (rabinInversionGame gen) WithinRabinInversionControl ε := by
  obtain ⟨B, hB, hw, href⟩ := exists_rabinControlRefutation_of_factoring
    (knownCompanionGcdAdversary M₀) (isPPTOn_knownCompanionGcdAdversary hM)
  refine ⟨B, hB, hw, fun gen ε n S hS hε => href gen n ?_ hε⟩
  rw [factoringGame_eq_modulusFactoringGame]
  exact succProbability_modulusFactoringGame_knownCompanionGcd_ge_toOuterMeasure
    (fun k => (gen k).map BlumDesc.modulus) M₀ n S hS

/-- **Fermat close-factor refutation of concrete `WithinRabinInversionControl` security:** lifts
`fermatFactorAdversary` through `factorToRabin`. -/
theorem not_rabinControlWithin_of_closeFactors :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ m, WithinRabinInversionControl m B (factorToRabin fermatFactorAdversary)) ∧
      ∀ (gen : BlumGen) {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ) (S : Set ℕ),
        (∀ N ∈ S, HasCloseFactors N) →
        ε n B < (((gen n).map BlumDesc.modulus).toOuterMeasure S).toNNReal →
        ¬ Game.SuccWithin (rabinInversionGame gen) WithinRabinInversionControl ε := by
  obtain ⟨B, hB, hw, href⟩ := exists_rabinControlRefutation_of_factoring
    fermatFactorAdversary isPPTOn_fermatFactorAdversary
  refine ⟨B, hB, hw, fun gen ε n S hS hε => href gen n ?_ hε⟩
  rw [factoringGame_eq_modulusFactoringGame]
  exact succProbability_modulusFactoringGame_fermatFactor_ge_toOuterMeasure
    (fun k => (gen k).map BlumDesc.modulus) n S hS

/-- **Linear-relation Fermat refutation of concrete `WithinRabinInversionControl` security:** lifts
`fermatFactorLinearAdversary a b` through `factorToRabin`. -/
theorem not_rabinControlWithin_of_linearCloseFactors (a b : ℕ) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ m, WithinRabinInversionControl m B
        (factorToRabin (fermatFactorLinearAdversary a b))) ∧
      ∀ (gen : BlumGen) {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ) (S : Set ℕ),
        (∀ N ∈ S, HasLinearCloseFactors a b N) →
        ε n B < (((gen n).map BlumDesc.modulus).toOuterMeasure S).toNNReal →
        ¬ Game.SuccWithin (rabinInversionGame gen) WithinRabinInversionControl ε := by
  obtain ⟨B, hB, hw, href⟩ := exists_rabinControlRefutation_of_factoring
    (fermatFactorLinearAdversary a b) (isPPTOn_fermatFactorLinearAdversary a b)
  refine ⟨B, hB, hw, fun gen ε n S hS hε => href gen n ?_ hε⟩
  rw [factoringGame_eq_modulusFactoringGame]
  exact succProbability_modulusFactoringGame_fermatFactorLinear_ge_toOuterMeasure
    (fun k => (gen k).map BlumDesc.modulus) a b n S hS

/-- **Pollard's rho Rabin-inversion lower bound:** lifts `rhoFactorAdversary step start B` through
`factorToRabin` on any weak set `S` satisfying `HasFloydCycleWitness step start (B n)`. -/
theorem succProbability_rabinInversionGame_rho_ge (gen : BlumGen)
    (step : ∀ N : ℕ, ZMod N → ZMod N) (start : ∀ N : ℕ, ZMod N) (B : ℕ → ℕ)
    (n : ℕ) (S : Set ℕ) (hS : ∀ N ∈ S, HasFloydCycleWitness step start (B n) N) :
    (((gen n).map BlumDesc.modulus).toOuterMeasure S).toNNReal ≤
      Game.succProbability
        (rabinInversionGame gen (factorToRabin (rhoFactorAdversary step start B)) n) := by
  refine (succProbability_modulusFactoringGame_rho_ge_toOuterMeasure
    (fun k => (gen k).map BlumDesc.modulus) step start B n S hS).trans ?_
  rw [← factoringGame_eq_modulusFactoringGame]
  exact succProbability_factoringGame_le gen _ n

/-- Exact `= 1` tightness for `factorToRabin` whenever a deterministic factoring `solver` succeeds
on every modulus in the support of `(gen n).map BlumDesc.modulus`. -/
theorem succProbability_rabinInversionGame_factorToRabin_eq_one
    (gen : BlumGen) (solver : ℕ → ℕ → ℕ × ℕ) (n : ℕ)
    (hS : ∀ N ∈ ((gen n).map BlumDesc.modulus).support,
      1 < (solver n N).1 ∧ 1 < (solver n N).2 ∧ (solver n N).1 * (solver n N).2 = N) :
    Game.succProbability
      (rabinInversionGame gen (factorToRabin fun k N => pure (solver k N)) n) = 1 := by
  refine le_antisymm (Game.succProbability_le_one _) ?_
  calc (1 : ℝ≥0)
      = Game.succProbability (modulusFactoringGame (fun k => (gen k).map BlumDesc.modulus)
          (fun k N => pure (solver k N)) n) :=
          (succProbability_modulusFactoringGame_pure_eq_one _ solver n hS).symm
    _ = Game.succProbability (factoringGame gen (fun k N => pure (solver k N)) n) := by
          rw [factoringGame_eq_modulusFactoringGame]
    _ ≤ Game.succProbability
          (rabinInversionGame gen (factorToRabin fun k N => pure (solver k N)) n) :=
          succProbability_factoringGame_le gen _ n

/-- Concrete sharpness counterexample outside `BlumDesc`: for `N = 5 * 13 = 65` (where
`5 ≡ 13 ≡ 1 [MOD 4]`), `crtSqrt` fails to invert `rabinEval 65 2 = 4`. -/
theorem crtSqrt_nonBlum_65_ne :
    (crtSqrt (rabinEval (5 * 13) 2) 5 13) ^ 2 % (5 * 13) ≠ rabinEval (5 * 13) 2 := by
  decide

end Cslib.Crypto
