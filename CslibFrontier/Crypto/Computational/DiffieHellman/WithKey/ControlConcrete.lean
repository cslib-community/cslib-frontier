/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Negligible.Basic

/-!
# Finite-control concrete DDH bounds and key-attachment lift

Provides `WithinDDHControl` for `PrimeOrderGroupFamily.DDHDistinguisher` over fixed finite
work-tape, control-state, and encoded-input-length step schedules (`ControlProfile`), together with
its asymptotic recovery (`ddh_of_controlWithin`) and finite-control lift across `withKey`
(`ddhWithKey_controlWithin`) via `PrimeOrderGroupFamily.ddhSampleKey`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.WithinDDHControl`: finite-control concrete predicate on
  DDH distinguishers.
* `Cslib.Crypto.PrimeOrderGroupFamily.ddhSampleKeySteps`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ddhSampleKeyControlProfile`: finite-control profile mapped
  by `PrimeOrderGroupFamily.ddhSampleKey`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.exists_withinControlProfile_ddhSampleKey`: explicit
  finite-control and step-count bound for `PrimeOrderGroupFamily.ddhSampleKey`.
* `Cslib.Crypto.PrimeOrderGroupFamily.ddhWithKey_controlWithin`: concrete finite-control DDH
  transfer from `F` to `F.withKey`.
* `Cslib.Crypto.PrimeOrderGroupFamily.ddh_of_controlWithin`: asymptotic recovery of
  `PrimeOrderGroupFamily.DDH` when the concrete error surface is negligible on polynomial
  step profiles.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal Cslib.Probability.PMF

/-- A DDH distinguisher over `F` runs within finite-control profile `B` on `F.encDDHInput`. -/
abbrev WithinDDHControl (F : PrimeOrderGroupFamily) (n : ℕ) (B : ControlProfile)
    (distinguisher : F.DDHDistinguisher) : Prop :=
  WithinControlProfile F.encDDHInput encBool n B fun x =>
    distinguisher x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared

/-- Step schedule achieved by `ddhSampleKey` with reduction constants `(c, d)` and target DDH
profile `t`. -/
@[expose] def ddhSampleKeySteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  seqTime (fun m => 2 * gluePoly c d m)
    fun m => 2 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4

/-- Finite-control profile mapped by `ddhSampleKey` with reduction overheads
`(kGlue, sGlue, c, d)`. -/
@[expose] def ddhSampleKeyControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := ddhSampleKeySteps c d B.profile

private theorem ddhSampleKeyStep2_mono (c d : ℕ) (t : ℕ → ℕ) :
    Monotone (fun m => 2 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4) :=
  fun _ _ h => by
    have h₁ := gluePoly_mono_right c d h
    have h₂ := stepEnvelope_mono t h₁
    dsimp only
    omega

/-- Polynomial closure of `ddhSampleKeySteps`. -/
theorem polynomiallyBounded_ddhSampleKeySteps {c d : ℕ} {t : ℕ → ℕ} (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (ddhSampleKeySteps c d t) := by
  have hg := polynomiallyBounded_gluePoly c d
  have hs2 : PolynomiallyBounded
      (fun m => 2 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4) :=
    (((PolynomiallyBounded.const 2).mul hg).add
      ((polynomiallyBounded_stepEnvelope ht).comp hg)).add (.const 4)
  exact polynomiallyBounded_seqTime ((PolynomiallyBounded.const 2).mul hg) hs2

/-- Explicit finite-control bound for `F.ddhSampleKey keyLen`: fixed reduction overheads
`(kGlue, sGlue, c, d)` independent of the distinguisher and `n` lift any
`WithinDDHControl F.withKey` distinguisher to `WithinDDHControl F`. -/
theorem exists_withinControlProfile_ddhSampleKey {F : PrimeOrderGroupFamily}
    {keyLen : ℕ → ℕ} (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (distinguisher : F.withKey.DDHDistinguisher),
        WithinDDHControl F.withKey n B distinguisher →
        WithinDDHControl F n (ddhSampleKeyControlProfile kGlue sGlue c d B)
          (F.ddhSampleKey keyLen distinguisher) := by
  have hsampPPT :
      IsPPTOn F.encDDHInput encBits
        fun x : F.DDHInput => BitString.sampleList (keyLen x.secParam) :=
    (hkeyLen.comp (by fun_prop)).sampleList
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, hfirst₀⟩ := exists_keep_ppt_controlTime hsampPPT
  have hprep : ComputableInPolyTime
      (fun z : F.DDHInput × List Bool =>
        ({ secParam := z.1.secParam,
           groupParameters := (z.1.groupParameters, z.2),
           leftPublic := z.1.leftPublic,
           rightPublic := z.1.rightPublic,
           candidateShared := z.1.candidateShared } : F.withKey.DDHInput))
      (encProd F.encDDHInput encBits) F.withKey.encDDHInput :=
    F.withKey.encDDHInput_mk_polyTime (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h₂⟩ := exists_prepare_controlTime hprep
  let c := c₁ + c₂
  let d := d₁ + d₂
  refine ⟨t₂ + t₁ + 4, s₁ + s₂ + compOverheadStates + compOverheadStates,
    c, d, by omega, by omega, fun n B distinguisher hD => ?_⟩
  have hfirst : ComputesInControlTimeOn F.encDDHInput (encProd F.encDDHInput encBits) t₁ s₁
      (fun x => 2 * gluePoly c d (F.encDDHInput x).length)
      (fun a => (fun b => (a, b)) <$> BitString.sampleList (keyLen a.secParam)) :=
    hfirst₀.mono le_rfl le_rfl fun x =>
      Nat.mul_le_mul_left 2 (gluePoly_mono (Nat.le_add_right c₁ c₂) (Nat.le_add_right d₁ d₂)
        le_rfl)
  have hsecond : ComputesInControlTimeOn (encProd F.encDDHInput encBits) encBool
      (B.tapes + t₂ + 2) (s₂ + B.states + compOverheadStates)
      (fun z => 2 * gluePoly c d (encProd F.encDDHInput encBits z).length +
        stepEnvelope B.profile (gluePoly c d (encProd F.encDDHInput encBits z).length) + 4)
      (fun z => distinguisher z.1.secParam (z.1.groupParameters, z.2)
        z.1.leftPublic z.1.rightPublic z.1.candidateShared) :=
    (h₂ hD).mono le_rfl le_rfl fun z => by
      have ha := gluePoly_mono (Nat.le_add_left c₂ c₁) (Nat.le_add_left d₂ d₁)
        (le_refl (encProd F.encDDHInput encBits z).length)
      have hb := stepEnvelope_mono B.profile ha
      dsimp only [c, d]
      omega
  have hcomb := hfirst.bind_seqTime (t₁ := fun m => 2 * gluePoly c d m)
    (ddhSampleKeyStep2_mono c d B.profile) hsecond
  refine (hcomb.mono ?_ ?_ fun _ => le_rfl).congr fun x => ?_
  · dsimp only [ddhSampleKeyControlProfile]; omega
  · dsimp only [ddhSampleKeyControlProfile]; omega
  simp only [ddhSampleKey, ProbComp.eval_map, ProbComp.eval_bind, PMF.bind_map, Function.comp_def]

/-- Concrete finite-control DDH transfer across `withKey` when `keyLen` is polynomial-time
computable. -/
theorem ddhWithKey_controlWithin {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {keyLen : ℕ → ℕ} {ε : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (WithinDDHControl F) ε)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧ Game.IndistinguishableWithin
      (F.withKey.ddhRealGame (F.withKeySetup setup keyLen))
      (F.withKey.ddhRandomGame (F.withKeySetup setup keyLen))
      (WithinDDHControl F.withKey)
      fun n B => ε n (ddhSampleKeyControlProfile kGlue sGlue c dGlue B) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hmap⟩ :=
    exists_withinControlProfile_ddhSampleKey (F := F) hkeyLen
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun n B D hD => ?_⟩
  rw [← F.ddhRealGame_ddhSampleKey, ← F.ddhRandomGame_ddhSampleKey]
  exact hDDH n _ (F.ddhSampleKey keyLen D) (hmap n B D hD)

/-- Recover asymptotic `PrimeOrderGroupFamily.DDH` from finite-control concrete `WithinDDHControl`
bounds that are negligible for every polynomially bounded step profile (`#11120`). -/
theorem ddh_of_controlWithin {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (WithinDDHControl F) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    F.DDH setup := by
  intro D hD
  obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hD
  exact negligible_of_le (hneg b hb) fun n => hDDH n b D (hw n)

end Cslib.Crypto.PrimeOrderGroupFamily
