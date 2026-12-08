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
import CslibFrontier.Tactic.PMFSwap

/-!
# Finite-control concrete DDH bounds and key-attachment lift

Provides `WithinDDHControl` for `PrimeOrderGroupFamily.DDHDistinguisher` over fixed finite
work-tape, control-state, and encoded-input-length step schedules (`ControlProfile`), together with
its asymptotic recovery (`ddh_of_controlWithin`) and finite-control lift across `withKey`
(`ddhWithKey_controlWithin`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.WithinDDHControl`: finite-control concrete predicate on
  DDH distinguishers.
* `Cslib.Crypto.PrimeOrderGroupFamily.ddhSampleKeyReduction`: explicit key-sampling reduction from
  `F.withKey.DDHDistinguisher` to `F.DDHDistinguisher`.
* `Cslib.Crypto.PrimeOrderGroupFamily.ddhSampleKeySteps`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ddhSampleKeyControlProfile`: finite-control profile mapped
  by `ddhSampleKeyReduction`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.exists_withinControlProfile_ddhSampleKeyReduction`: explicit
  finite-control and step-count bound for `ddhSampleKeyReduction`.
* `Cslib.Crypto.PrimeOrderGroupFamily.ddhWithKey_controlWithin`: concrete finite-control DDH
  transfer from `F` to `F.withKey`.
* `Cslib.Crypto.PrimeOrderGroupFamily.ddh_of_controlWithin`: asymptotic recovery of
  `PrimeOrderGroupFamily.DDH` when the concrete error surface is negligible on polynomial
  step profiles.
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal Cslib.Probability.PMF

/-- A DDH distinguisher over `F` runs within finite-control profile `B` on `F.encDDHInput`. -/
abbrev WithinDDHControl (F : PrimeOrderGroupFamily) (n : ℕ) (B : ControlProfile)
    (distinguisher : F.DDHDistinguisher) : Prop :=
  WithinControlProfile F.encDDHInput encBool n B fun x =>
    distinguisher x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared

/-- Explicit key-sampling DDH reduction from `F.withKey.DDHDistinguisher` to
`F.DDHDistinguisher`. -/
noncomputable def ddhSampleKeyReduction (F : PrimeOrderGroupFamily) (keyLen : ℕ → ℕ)
    (distinguisher : F.withKey.DDHDistinguisher) : F.DDHDistinguisher :=
  fun n d u v w => do
    let hk ← BitString.sampleList (keyLen n)
    distinguisher n (d, hk) u v w

/-- Step schedule achieved by `ddhSampleKeyReduction` with reduction constants `(c, d)` and target
DDH profile `t`. -/
def ddhSampleKeySteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  seqTime (fun m => 2 * gluePoly c d m)
    fun m => 2 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4

/-- Finite-control profile mapped by `ddhSampleKeyReduction` with reduction overheads
`(kGlue, sGlue, c, d)`. -/
def ddhSampleKeyControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) : ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := ddhSampleKeySteps c d B.profile

private theorem gluePoly_mono_arg (c d : ℕ) : Monotone (gluePoly c d) := fun _ _ h =>
  gluePoly_mono le_rfl le_rfl h

private theorem ddhSampleKeyStep2_mono (c d : ℕ) (t : ℕ → ℕ) :
    Monotone (fun m => 2 * gluePoly c d m + stepEnvelope t (gluePoly c d m) + 4) :=
  fun _ _ h => by
    have h₁ := gluePoly_mono_arg c d h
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

/-- Explicit finite-control bound for `ddhSampleKeyReduction F keyLen`: fixed reduction overheads
`(kGlue, sGlue, c, d)` independent of the distinguisher and `n` lift any
`WithinDDHControl F.withKey` distinguisher to `WithinDDHControl F`. -/
theorem exists_withinControlProfile_ddhSampleKeyReduction {F : PrimeOrderGroupFamily}
    {keyLen : ℕ → ℕ} (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (distinguisher : F.withKey.DDHDistinguisher),
        WithinDDHControl F.withKey n B distinguisher →
        WithinDDHControl F n (ddhSampleKeyControlProfile kGlue sGlue c d B)
          (ddhSampleKeyReduction F keyLen distinguisher) := by
  have hsampPPT :
      IsPPTOn F.encDDHInput encBits
        fun x : F.DDHInput => BitString.sampleList (keyLen x.secParam) :=
    (hkeyLen.comp (by fun_prop)).sampleList
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h₁⟩ := exists_computesInControlTimeOn_of_isPPTOn hsampPPT
  obtain ⟨tk, sk, ck, dk, hck, hdk, hk⟩ :=
    exists_keep_controlTime (ComputableInPolyTime.of_eq (f := id) (encIn := F.encDDHInput)
      fun _ => rfl)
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
  let c := c₁ + ck + c₂
  let d := d₁ + dk + d₂
  refine ⟨t₂ + (tk + t₁) + 4, sk + s₁ + s₂ + compOverheadStates + compOverheadStates,
    c, d, by omega, by omega, fun n B distinguisher hD => ?_⟩
  have hfirst : ComputesInControlTimeOn F.encDDHInput (encProd F.encDDHInput encBits) (tk + t₁)
      (sk + s₁) (fun x => 2 * gluePoly c d (F.encDDHInput x).length)
      (fun a => (fun b => (a, b)) <$> BitString.sampleList (keyLen a.secParam)) :=
    (hk h₁).mono le_rfl le_rfl fun x => by
      have ha := gluePoly_mono (c := c₁) (d := d₁) (c' := c) (d' := d) (by omega) (by omega)
        (le_refl (F.encDDHInput x).length)
      have hb := gluePoly_mono (c := ck) (d := dk) (c' := c) (d' := d) (by omega) (by omega)
        (le_refl (F.encDDHInput x).length)
      omega
  have hsecond : ComputesInControlTimeOn (encProd F.encDDHInput encBits) encBool
      (B.tapes + t₂ + 2) (s₂ + B.states + compOverheadStates)
      (fun z => 2 * gluePoly c d (encProd F.encDDHInput encBits z).length +
        stepEnvelope B.profile (gluePoly c d (encProd F.encDDHInput encBits z).length) + 4)
      (fun z => distinguisher z.1.secParam (z.1.groupParameters, z.2)
        z.1.leftPublic z.1.rightPublic z.1.candidateShared) :=
    (h₂ hD).mono le_rfl le_rfl fun z => by
      have ha := gluePoly_mono (c := c₂) (d := d₂) (c' := c) (d' := d) (by omega) (by omega)
        (le_refl (encProd F.encDDHInput encBits z).length)
      have hb := stepEnvelope_mono B.profile ha
      omega
  have hcomb := hfirst.bind_seqTime (t₁ := fun m => 2 * gluePoly c d m)
    (ddhSampleKeyStep2_mono c d B.profile) hsecond
  refine (hcomb.mono ?_ ?_ fun _ => le_rfl).congr fun x => ?_
  · dsimp only [ddhSampleKeyControlProfile]; omega
  · dsimp only [ddhSampleKeyControlProfile]; omega
  simp only [ddhSampleKeyReduction, ProbComp.eval_map, ProbComp.eval_bind, PMF.bind_map,
    Function.comp_def]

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
    exists_withinControlProfile_ddhSampleKeyReduction (F := F) hkeyLen
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun n B D hD => ?_⟩
  have hreal :
      F.withKey.ddhRealGame (F.withKeySetup setup keyLen) D n =
        F.ddhRealGame setup (ddhSampleKeyReduction F keyLen D) n := by
    simp only [ddhRealGame, withKeySetup, Game.withSetup, ddhRealExperiment,
      ddhSampleKeyReduction, pmf_norm]
    pmf_swap
  have hrand :
      F.withKey.ddhRandomGame (F.withKeySetup setup keyLen) D n =
        F.ddhRandomGame setup (ddhSampleKeyReduction F keyLen D) n := by
    simp only [ddhRandomGame, withKeySetup, Game.withSetup, ddhRandomExperiment,
      ddhSampleKeyReduction, pmf_norm]
    pmf_swap
  rw [hreal, hrand]
  exact hDDH n _ (ddhSampleKeyReduction F keyLen D) (hmap n B D hD)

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
