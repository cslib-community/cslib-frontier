/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.MPC.CDM.Concrete
import Mathlib.Algebra.Field.ZMod

/-!
# Concrete Game-Based Tests for CDM Multiplication

Self-contained finite instantiation exercising `CslibFrontier.Crypto.Protocols.MPC.CDM.Concrete`
with zero refutable hypotheses, keeping unauthorized and authorized coalition tests together:

- Multiplicative 2-out-of-3 Shamir MSP `shamir23` over `ZMod 5` with Lagrange product weights
  `shamir23Rho`.
- Unauthorized coalition `{0}` view privacy (`mulProtocol_view_indistinguishableWithin`),
  fresh-sharing secret independence (`mulProtocol_freshSharing_indistinguishableWithin`), `1 / 5`
  unauthorized secret-recovery bound (`mulProtocol_secretRecovery_succWithin`), accepted `{0, 1}`
  multiplication reconstruction correctness (`mulProtocol_reconstruct_succWithin`), and the exact
  privacy dichotomy (`mulFreshSharing_privacy_iff_not_accepts`).
- Accepted `{0, 1}` secret recovery (`not_mulSecretRecovery_succWithin_of_accepts`) and
  fresh-sharing distinguishing (`not_mulFreshSharing_indistinguishableWithin_of_accepts`)
  refutations, plus zero-recombination failure
  (`not_mulProtocol_reconstruct_succWithin_zeroRecomb`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteMpcCdm

open Cslib.Circuits Cslib.Crypto
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.MPC.CDM
open scoped NNReal

/-- Unbounded concrete adversary family over `Unit` resource parameters used in finite test
instantiations. -/
private abbrev trueWithin (Adv : Type*) : ℕ → Unit → Adv → Prop :=
  fun _ _ _ => True

private theorem half_lt_one_nnreal : (1 / 2 : ℝ≥0) < 1 := by
  rw [div_lt_one zero_lt_two]
  exact one_lt_two

section CdmTests

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Three-party 2-out-of-3 Shamir monotone span program over `ZMod 5`: row `i` is
`[1, i.val + 1]`. -/
private def shamir23 : MonotoneSpanProgram (ZMod 5) (Fin 3) where
  tailDim := 1
  rowDim _ := 1
  matrix
    | 0 => ![![1, 1]]
    | 1 => ![![1, 2]]
    | 2 => ![![1, 3]]

/-- Lagrange degree-2 product recombination weights `(3, 2, 1)` for `shamir23` over `ZMod 5`. -/
private def shamir23Rho : ProductRecombination shamir23
  | 0, _, _ => 3
  | 1, _, _ => 2
  | 2, _, _ => 1

private theorem shamir23_isMultiplicative : IsMultiplicative shamir23 shamir23Rho :=
  (isMultiplicative_iff_sum_transpose_mul shamir23 shamir23Rho).mpr (by decide)

private theorem shamir23_not_accepts_zero : ¬ shamir23.Accepts ({0} : Finset (Fin 3)) := by
  refine MonotoneSpanProgram.not_accepts_of_exists_nullVector shamir23 ![1, 4] rfl fun i hi => ?_
  have hi0 : i = 0 := Finset.mem_singleton.mp hi
  subst hi0
  decide

private theorem shamir23_accepts_01 : shamir23.Accepts ({0, 1} : Finset (Fin 3)) := by
  rw [MonotoneSpanProgram.accepts_iff_exists_vecMul]
  refine ⟨fun i _ => if i.val = 0 then 2 else 4, ?_⟩
  decide

private theorem cdm_shamir23_view_privacy (uv : (i : Fin 3) → MulInput shamir23 i) :
    Game.IndistinguishableWithin
      (mulRealViewGame shamir23 shamir23Rho ({0} : Finset (Fin 3)) uv)
      (mulSimViewGame shamir23 shamir23Rho ({0} : Finset (Fin 3)) uv)
      (trueWithin _) (fun _ _ => 0) :=
  mulProtocol_view_indistinguishableWithin shamir23 shamir23Rho shamir23_not_accepts_zero _ uv

private theorem cdm_shamir23_freshSharing_privacy :
    Game.IndistinguishableWithin
      (mulFreshSharingViewGame shamir23 shamir23Rho ({0} : Finset (Fin 3)) 2 3)
      (mulFreshSharingViewGame shamir23 shamir23Rho ({0} : Finset (Fin 3)) 4 1)
      (trueWithin _) (fun _ _ => 0) :=
  mulProtocol_freshSharing_indistinguishableWithin shamir23 shamir23Rho
    shamir23_not_accepts_zero _ 2 3 4 1

private theorem cdm_shamir23_reconstruct_correct (k₁ k₂ : LinearKey shamir23) :
    Game.SuccWithin
      (mulReconstructErrorGame shamir23 shamir23Rho k₁ k₂ 2 3 ({0, 1} : Finset (Fin 3)))
      (trueWithin _) (fun _ _ => 0) :=
  mulProtocol_reconstruct_succWithin shamir23 shamir23Rho shamir23_isMultiplicative
    k₁ k₂ 2 3 shamir23_accepts_01 _

private theorem cdm_shamir23_privacy_dichotomy_unauthorized :
    (∀ a b a' b' : ZMod 5, Game.IndistinguishableWithin
      (mulFreshSharingViewGame shamir23 shamir23Rho ({0} : Finset (Fin 3)) a b)
      (mulFreshSharingViewGame shamir23 shamir23Rho ({0} : Finset (Fin 3)) a' b')
      (trueWithin _) (fun _ _ => 0)) ↔
      ¬ shamir23.Accepts ({0} : Finset (Fin 3)) :=
  mulFreshSharing_privacy_iff_not_accepts shamir23 shamir23Rho (trueWithin _) ⟨0, (), trivial⟩

private theorem cdm_shamir23_unauthorized_recovery_bound :
    Game.SuccWithin
      (mulSecretRecoveryGame shamir23 shamir23Rho ({0} : Finset (Fin 3)) 3)
      (trueWithin _) (fun _ _ => (5 : ℝ≥0)⁻¹) :=
  (mulProtocol_secretRecovery_succWithin shamir23 shamir23Rho
    shamir23_not_accepts_zero 3 _).mono fun _ _ => by simp [ZMod.card]

private theorem cdm_shamir23_authorized_recovers :
    ¬ Game.SuccWithin
        (mulSecretRecoveryGame shamir23 shamir23Rho ({0, 1} : Finset (Fin 3)) 3)
        (trueWithin _) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_mulSecretRecovery_succWithin_of_accepts shamir23 shamir23Rho shamir23_accepts_01 3
    (κ := 0) (r := ()) trivial half_lt_one_nnreal

private theorem cdm_shamir23_authorized_distinguishes :
    ¬ Game.IndistinguishableWithin
        (mulFreshSharingViewGame shamir23 shamir23Rho ({0, 1} : Finset (Fin 3)) 2 3)
        (mulFreshSharingViewGame shamir23 shamir23Rho ({0, 1} : Finset (Fin 3)) 4 3)
        (trueWithin _) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_mulFreshSharing_indistinguishableWithin_of_accepts shamir23 shamir23Rho
    shamir23_accepts_01 (a₀ := (2 : ZMod 5)) (a₁ := (4 : ZMod 5)) (by decide) (3 : ZMod 5)
    (κ := 0) (r := ()) trivial half_lt_one_nnreal

private theorem cdm_shamir23_zeroRecomb_fails (k₁ k₂ : LinearKey shamir23) :
    ¬ Game.SuccWithin
        (mulReconstructErrorGame shamir23 (0 : ProductRecombination shamir23) k₁ k₂ 2 3
          ({0, 1} : Finset (Fin 3)))
        (trueWithin _) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_mulProtocol_reconstruct_succWithin_zeroRecomb shamir23 k₁ k₂
    (a := (2 : ZMod 5)) (b := (3 : ZMod 5)) (by decide)
    shamir23_accepts_01 (κ := 0) (r := ()) trivial half_lt_one_nnreal

end CdmTests

end CslibFrontierTests.Crypto.ConcreteMpcCdm
