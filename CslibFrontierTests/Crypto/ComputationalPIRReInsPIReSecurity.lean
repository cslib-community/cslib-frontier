/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe

/-!
# Concrete Non-Vacuity Witnesses for ReInsPIRe (`t = 1`, `2D`) and vReinsPIRe Security

External `module` witnesses (without `import all`) for
`CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe.Security` and
`ReInsPIRe.VerifiableSecurity`:

1. **Concrete `ReInsPIReFamily` witness (`witness_reinspireFamily_isPolyTime_and_validMargin`)**:
   instantiates `ReInsPIReFamily` with `m = 2, q = 65537, p = 2, bDec = 6, ℓ = 3, qA = 4096,
   qB = 1024, ηS = some 1, ηKsk = 1, ηE = 1` and proves both `IsPolyTime` and `ValidMargin 3 2`
   (concrete noise budget `36558 < 65537`).
2. **External defining-equation & headline non-vacuity check**: exercises
   `reinspirePartitionedCPIR_proto`, `reinspireSingleServerCPIR_answer_encode`,
   `reinspireSingleServerCPIR_reconstruct_encode`, and specializes the
   `_of_automorphCircularSecure` headlines at `witnessFamily` without `import all`.
3. **Non-degenerate `vReinsPIReCheatGame` witness (`witness_vReinsPIRe_cheatGame_p2_tight`)**:
   evaluates `vReinsPIReVerify` inside `vReinsPIReCheatGame` (`p = 2, κ = 1`, `yBad2 ≠ D2 0`)
   across all `(M, γ)` and attains exact cheating probability `1 / 2 < 1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ComputationalPIRReInsPIReSecurity

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols.PIR.Computational
open Cslib.Probability Turing.MultiTapeTM Encoding
open scoped NNReal

/-- Concrete constant-parameter `ReInsPIReFamily` (`d=4, q=65537, p=2, B_s=B_ksk=B_e=1`). -/
private def witnessFamily : ReInsPIReFamily where
  m := fun _ => 2
  q := fun _ => 65537
  p := 2
  bDec := fun _ => 6
  ℓ := fun _ => 3
  qA := fun _ => 4096
  qB := fun _ => 1024
  ηS := some (fun _ => 1)
  ηKsk := fun _ => 1
  ηE := fun _ => 1

/-- Non-vacuity witness that `witnessFamily.IsPolyTime` and `witnessFamily.ValidMargin 3 2` hold
jointly for all `κ : ℕ`. -/
theorem witness_reinspireFamily_isPolyTime_and_validMargin :
    witnessFamily.IsPolyTime ∧ witnessFamily.ValidMargin 3 2 := by
  have hms : asymModSwitchNoiseBound 65537 4096 1024 4 1 = 64 := by decide
  have hpk : InspiRING.packNoiseBound 2 6 3 1 = 9072 := by decide
  refine ⟨⟨?_, .const 65537, .const 6, .const 3, .const 1, .const 1, ?_⟩, fun _ => ?_⟩
  · change ComputableInPolyTime (fun _ : ℕ => 4) encUnary encUnary
    exact .const 4
  · rintro η hη
    injection hη with hη_eq
    subst hη_eq
    exact .const 1
  · refine ⟨⟨by dsimp [witnessFamily]; norm_num, ⟨32768, rfl⟩,
      by dsimp [witnessFamily]; norm_num, by dsimp [witnessFamily]; norm_num,
      by dsimp [witnessFamily]; norm_num, by dsimp [witnessFamily]; norm_num,
      by dsimp [witnessFamily]; norm_num⟩, ?_⟩
    dsimp only [witnessFamily, ReInsPIReFamily.secretBound, ReInsPIReFamily.d]
    norm_num [hms, hpk]

/-- External defining-equation check for `reinspirePartitionedCPIR` and
`reinspireSingleServerCPIR` without `import all`. -/
example {P : ℕ} (N : Fin P → ℕ) (W κ : ℕ) (c : Fin P)
    [NeZero (witnessFamily.q κ)]
    (D : Fin (N c) → Fin W → ZMod witnessFamily.p) (idx : Fin (N c))
    (s : Negacyclic (ZMod (witnessFamily.q κ)) (witnessFamily.d κ))
    (kb : InspiRING.KeyBundle (witnessFamily.d κ) (witnessFamily.q κ) (witnessFamily.ℓ κ))
    (qs : InspiRING.LWEQueries (N c) (witnessFamily.d κ) (witnessFamily.q κ))
    (aWord : List Bool) :
    (reinspirePartitionedCPIR witnessFamily N W).proto c =
        reinspireSingleServerCPIR witnessFamily (N c) W ∧
      (reinspireSingleServerCPIR witnessFamily (N c) W).answer κ D
          (InspiRING.encodeClientView (kb, qs)) =
        encodeReInsPIReDownload (witnessFamily.singleParams (N c) W κ)
          (reinspireAnswer (witnessFamily.singleParams (N c) W κ) (fun _ => D)
            (fun _ => qs.masks) ⟨kb, fun _ => qs.bodies⟩) ∧
      (reinspireSingleServerCPIR witnessFamily (N c) W).reconstruct κ idx
          (encList encNat (polyResidues s.coeffs)) aWord =
        reinspireDecode (witnessFamily.singleParams (N c) W κ) s
          (decodeReInsPIReDownload (witnessFamily.singleParams (N c) W κ) aWord)
          ⟨0, Nat.zero_lt_one⟩ := by
  exact ⟨reinspirePartitionedCPIR_proto witnessFamily N W c,
    reinspireSingleServerCPIR_answer_encode witnessFamily (N c) W κ D kb qs,
    reinspireSingleServerCPIR_reconstruct_encode witnessFamily (N c) W κ idx s aWord⟩

/-- External specialization & headline non-vacuity check for the three security theorems at
`witnessFamily` without `import all`. -/
example {P₁ P₂ : ℕ} (nextIdx : (Fin P₁ → Fin 2 → ZMod 2) → Fin P₂ → Fin 3) :
    let _ := fun (N : Fin P₁ → ℕ) (hN : ∀ c, N c = 3) =>
      letI : ∀ κ, NeZero (witnessFamily.q κ) := fun _ => ⟨by simp [witnessFamily]⟩
      reinspire_isPartitionedCPIR_of_automorphCircularSecure witnessFamily N 2
        witness_reinspireFamily_isPolyTime_and_validMargin.1
        (fun c => hN c ▸ witness_reinspireFamily_isPolyTime_and_validMargin.2)
    let _ :=
      letI : ∀ κ, NeZero (witnessFamily.q κ) := fun _ => ⟨by simp [witnessFamily]⟩
      reinspire_palette_and_palette2_private_with_of_automorphCircularSecure witnessFamily
        (fun _ : Fin P₁ => 3) (fun _ : Fin P₂ => 3) 2 2 nextIdx
        witness_reinspireFamily_isPolyTime_and_validMargin.1
        (fun _ => witness_reinspireFamily_isPolyTime_and_validMargin.2)
        (fun _ => witness_reinspireFamily_isPolyTime_and_validMargin.2)
    let _ := @reinspire_palette_and_palette2_private_of_automorphCircularSecure
    True := trivial

/-- Non-degenerate `vReinsPIReCheatGame` exact cheating-probability witness (`p = 2, κ = 1,
N = 1, W = 1`): when an adversary returns `yBad2 ≠ D2 0`, `vReinsPIReCheatGame` exercises
`vReinsPIReVerify` across all `(M, γ)` and attains exact probability `1 / 2 < 1`. -/
theorem witness_vReinsPIRe_cheatGame_p2_tight :
    let D2 : Matrix (Fin 1) (Fin 1) (ZMod 2) := !![1]
    let yBad2 : Fin 1 → ZMod 2 := ![0]
    let zZero : Fin 1 → Fin 1 → ZMod 2 := fun _ => ![0]
    yBad2 ≠ D2 0 ∧
      ((Game.succProbability (vReinsPIReCheatGame D2 0 (fun _ _ => PMF.pure ([] : List Bool))
        (fun _ => PMF.pure (yBad2, zZero))) : ℝ≥0) : ℝ) = 1 / 2 ∧
      ((1 / (2 : ℝ)) ^ 1 : ℝ) < 1 := by
  extract_lets D2 yBad2 zZero
  refine ⟨by decide, ?_, by norm_num⟩
  rw [Game.coe_succProbability]
  have hgame :
      vReinsPIReCheatGame D2 0 (fun _ _ => PMF.pure ([] : List Bool))
          (fun _ => PMF.pure (yBad2, zZero)) =
        (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (ZMod 2) × (Fin 1 → ZMod 2))).map
          fun mg => decide (yBad2 ≠ D2 0 ∧
            vReinsPIReVerify (vReinsPIReDigest mg.1 D2) mg.2 yBad2 zZero = true) := by
    simp only [vReinsPIReCheatGame, PMF.map, PMF.pure_bind]
    rfl
  have htot : Fintype.card (Matrix (Fin 1) (Fin 1) (ZMod 2) × (Fin 1 → ZMod 2)) = 4 := by decide
  have hcnt : (Finset.univ.filter fun mg : Matrix (Fin 1) (Fin 1) (ZMod 2) × (Fin 1 → ZMod 2) =>
      yBad2 ≠ D2 0 ∧
        vReinsPIReVerify (vReinsPIReDigest mg.1 D2) mg.2 yBad2 zZero = true).card = 2 := by
    decide
  rw [hgame, PMF.map_apply, tsum_fintype]
  simp_rw [PMF.uniformOfFintype_apply, htot, eq_comm (a := true), decide_eq_true_eq]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcnt]
  simp only [Nat.cast_ofNat, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_inv]
  norm_num

end CslibFrontierTests.Crypto.ComputationalPIRReInsPIReSecurity
