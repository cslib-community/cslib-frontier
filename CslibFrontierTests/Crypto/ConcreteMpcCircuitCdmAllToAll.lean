/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Crypto.Protocols.MPC.AllToAll.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.CDM.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.CircuitEval.Concrete
public import Mathlib.Algebra.Field.ZMod

/-!
# Concrete Game-Based Tests for GMW CircuitEval, CDM Multiplication, and AllToAll Channels

Self-contained finite instantiations exercising all three concrete companion modules with zero
refutable hypotheses:

1. **GMW Boolean Circuit Evaluation (`CircuitEval.Concrete`):**
   - Concrete 2-party Boolean AND circuit `andCircuit2` (`m = 2, n = 1, k = 1`).
   - Positive `0`-error simulation (`gmwCircuit_indistinguishableWithin_proper`), output-agreeing
     view hiding between `![ ![false], ![false] ]` and `![ ![true], ![false] ]` for coalition
     `{1}` (`gmwCircuitView_indistinguishableWithin_proper`), and output correctness
     (`gmwCircuit_correctness_succWithin`).
   - Sharp refutations below `1 / 2`: full coalition distinguishing of party `0`'s secret input
     (`not_gmwCircuitView_univ_indistinguishableWithin_of_ne`) and `wrongCircuitProtocol` failure
     (`not_wrongCircuit_correctness_succWithin`).
2. **CDM Multiplication (`CDM.Concrete`):**
   - Multiplicative 2-out-of-3 Shamir MSP `shamir23` over `ZMod 5` with Lagrange product weights
     `shamir23Rho`.
   - Unauthorized coalition `{0}` view privacy, fresh-sharing secret independence, accepted `{0, 1}`
     multiplication reconstruction correctness, and the exact privacy dichotomy
     (`mulFreshSharing_privacy_iff_not_accepts`).
   - Accepted `{0, 1}` secret recovery & distinguishing refutations, plus zero-recombination
     failure.
3. **All-to-All & Broadcast Channels (`AllToAll.Concrete`):**
   - Concrete 2-party `ZMod 5` protocol verifying delivery integrity, output integrity, broadcast
     output integrity, and coalition non-interference (`I = {0}`), alongside channel tampering
     refutations for both transcript indistinguishability and output correctness.
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.ConcreteMpcCircuitCdmAllToAll

open Cslib Cslib.Circuits Cslib.Probability Cslib.ProbComp Cslib.Crypto
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.CDM
open scoped ENNReal NNReal

/-- Unbounded concrete adversary family over `Unit` resource parameters used in finite test
instantiations. -/
abbrev trueWithin (Adv : Type*) : ℕ → Unit → Adv → Prop :=
  fun _ _ _ => True

private theorem half_lt_one_nnreal : (1 / 2 : ℝ≥0) < 1 := by
  rw [div_lt_one zero_lt_two]
  exact one_lt_two

/-! ### 1. GMW Boolean circuit evaluation tests (`m = 2, n = 1, k = 1`) -/

section CircuitEvalTests

/-- Two-party 1-bit Boolean AND circuit outputting `(x 0) && (x 1)` to both parties. -/
def andCircuit2 : Circuit Boolean.signature (2 * 1) (2 * 1) where
  size := 1
  program := Program.empty.gate ⟨Boolean.Op.and, ![Wire.input 0, Wire.input 1]⟩
  outputs := ![Wire.gate 0, Wire.gate 0]

/-- Concrete 2-party input `(false, false)`. -/
def x00 : (i : Fin 2) → BitString 1 :=
  ![ ![false], ![false] ]

/-- Concrete 2-party input `(true, false)`. -/
def x10 : (i : Fin 2) → BitString 1 :=
  ![ ![true], ![false] ]

private theorem restriction1_eq_x00_x10 :
    ({1} : Finset (Fin 2)).restrict x00 = ({1} : Finset (Fin 2)).restrict x10 := by
  ext ⟨i, hi⟩ j
  have hi1 : i = 1 := Finset.mem_singleton.mp hi
  subst hi1
  rfl

private theorem andCircuit2_eval_eq :
    circuitFunctionality 2 1 1 andCircuit2 x00 = circuitFunctionality 2 1 1 andCircuit2 x10 := by
  decide

theorem gmwCircuit_and2_sim_privacy :
    Game.IndistinguishableWithin
      (gmwCircuitRealGame 2 1 1 andCircuit2 ({1} : Finset (Fin 2)) x00)
      (gmwCircuitIdealGame 2 1 1 andCircuit2 ({1} : Finset (Fin 2)) x00)
      (trueWithin (GMWCircuitJoint 2 1 1 andCircuit2 ({1} : Finset (Fin 2)) → ProbComp Bool))
      (fun _ _ => 0) :=
  gmwCircuit_indistinguishableWithin_proper 2 1 1 andCircuit2 (trueWithin _) (by decide) x00

theorem gmwCircuit_and2_view_hiding_x00_x10 :
    Game.IndistinguishableWithin
      (gmwCircuitRealViewGame 2 1 1 andCircuit2 ({1} : Finset (Fin 2)) x00)
      (gmwCircuitRealViewGame 2 1 1 andCircuit2 ({1} : Finset (Fin 2)) x10)
      (trueWithin _) (fun _ _ => 0) :=
  gmwCircuitView_indistinguishableWithin_proper 2 1 1 andCircuit2 (by decide) _
    restriction1_eq_x00_x10 (congrArg _ andCircuit2_eval_eq)

theorem gmwCircuit_and2_correctness :
    Game.SuccWithin
      (gmwCircuitCorrectErrorGame 2 1 1 andCircuit2 x00 (gmwCircuitProtocol 2 1 1 andCircuit2))
      (trueWithin _) (fun _ _ => 0) :=
  gmwCircuit_correctness_succWithin 2 1 1 andCircuit2 x00 _

theorem gmwCircuit_and2_univ_distinguishable :
    ¬ Game.IndistinguishableWithin
        (gmwCircuitRealViewGame 2 1 1 andCircuit2 Finset.univ x00)
        (gmwCircuitRealViewGame 2 1 1 andCircuit2 Finset.univ x10)
        (trueWithin _) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_gmwCircuitView_univ_indistinguishableWithin_of_ne 2 1 1 andCircuit2 (0 : Fin 2)
    (by decide) (κ := 0) (r := ()) trivial half_lt_one_nnreal

theorem gmwCircuit_and2_wrong_fails :
    ¬ Game.SuccWithin
        (gmwCircuitCorrectErrorGame 2 1 1 andCircuit2 x00 (wrongCircuitProtocol 2 1 1 andCircuit2))
        (trueWithin _) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_wrongCircuit_correctness_succWithin 2 1 1 andCircuit2 Nat.zero_lt_one x00
    (κ := 0) (r := ()) trivial half_lt_one_nnreal

end CircuitEvalTests

/-! ### 2. CDM multiplication tests (`shamir23` over `ZMod 5`) -/

section CdmTests

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Three-party 2-out-of-3 Shamir monotone span program over `ZMod 5`: row `i` is
`[1, i.val + 1]`. -/
def shamir23 : MonotoneSpanProgram (ZMod 5) (Fin 3) where
  tailDim := 1
  rowDim _ := 1
  matrix
    | 0 => ![![1, 1]]
    | 1 => ![![1, 2]]
    | 2 => ![![1, 3]]

/-- Lagrange degree-2 product recombination weights `(3, 2, 1)` for `shamir23` over `ZMod 5`. -/
def shamir23Rho : ProductRecombination shamir23
  | 0, _, _ => 3
  | 1, _, _ => 2
  | 2, _, _ => 1

private theorem shamir23_isMultiplicative : IsMultiplicative shamir23 shamir23Rho := by
  intro k₁ k₂
  have hpoly : ∀ a₁ a₂ u₁ u₂ : ZMod 5,
      (3 : ZMod 5) * (a₁ + u₁) * (a₂ + u₂) + 2 * (a₁ + 2 * u₁) * (a₂ + 2 * u₂) +
        (a₁ + 3 * u₁) * (a₂ + 3 * u₂) = a₁ * a₂ := by
    decide
  have hsum1 : ∀ (i : Fin 3) (f : Fin (shamir23.rowDim i) → ZMod 5),
      ∑ α, f α = f ⟨0, Nat.zero_lt_one⟩ := fun _ f => Fin.sum_univ_one f
  have hsum2 : ∀ (f : Fin (shamir23.tailDim + 1) → ZMod 5), ∑ x, f x = f 0 + f 1 :=
    fun f => Fin.sum_univ_two f
  have hmul0 : localProduct shamir23 shamir23Rho 0 ((shamir23.matrix 0).mulVec k₁)
      ((shamir23.matrix 0).mulVec k₂) = 3 * (k₁ 0 + k₁ 1) * (k₂ 0 + k₂ 1) := by
    dsimp only [localProduct, shamir23Rho, Matrix.mulVec, dotProduct]
    rw [hsum1 0, hsum1 0, hsum2, hsum2,
      show shamir23.matrix 0 ⟨0, Nat.zero_lt_one⟩ 0 = 1 from rfl,
      show shamir23.matrix 0 ⟨0, Nat.zero_lt_one⟩ 1 = 1 from rfl,
      mul_left_comm, ← mul_assoc]
    simp only [one_mul]
  have hmul1 : localProduct shamir23 shamir23Rho 1 ((shamir23.matrix 1).mulVec k₁)
      ((shamir23.matrix 1).mulVec k₂) = 2 * (k₁ 0 + 2 * k₁ 1) * (k₂ 0 + 2 * k₂ 1) := by
    dsimp only [localProduct, shamir23Rho, Matrix.mulVec, dotProduct]
    rw [hsum1 1, hsum1 1, hsum2, hsum2,
      show shamir23.matrix 1 ⟨0, Nat.zero_lt_one⟩ 0 = 1 from rfl,
      show shamir23.matrix 1 ⟨0, Nat.zero_lt_one⟩ 1 = 2 from rfl,
      mul_left_comm, ← mul_assoc]
    simp only [one_mul]
  have hmul2 : localProduct shamir23 shamir23Rho 2 ((shamir23.matrix 2).mulVec k₁)
      ((shamir23.matrix 2).mulVec k₂) = (k₁ 0 + 3 * k₁ 1) * (k₂ 0 + 3 * k₂ 1) := by
    dsimp only [localProduct, shamir23Rho, Matrix.mulVec, dotProduct]
    rw [hsum1 2, hsum1 2, hsum2, hsum2,
      show shamir23.matrix 2 ⟨0, Nat.zero_lt_one⟩ 0 = 1 from rfl,
      show shamir23.matrix 2 ⟨0, Nat.zero_lt_one⟩ 1 = 3 from rfl]
    simp only [one_mul]
  rw [Fin.sum_univ_three, hmul0, hmul1, hmul2]
  exact hpoly (k₁ 0) (k₂ 0) (k₁ 1) (k₂ 1)

private theorem shamir23_not_accepts_zero : ¬ shamir23.Accepts ({0} : Finset (Fin 3)) := by
  refine MonotoneSpanProgram.not_accepts_of_exists_nullVector shamir23 ![1, 4] rfl fun i hi => ?_
  have hi0 : i = 0 := Finset.mem_singleton.mp hi
  subst hi0
  decide

private theorem shamir23_accepts_01 : shamir23.Accepts ({0, 1} : Finset (Fin 3)) := by
  rw [MonotoneSpanProgram.accepts_iff_exists_vecMul]
  refine ⟨fun i _ => if i.val = 0 then 2 else 4, ?_⟩
  decide

theorem cdm_shamir23_view_privacy (uv : (i : Fin 3) → MulInput shamir23 i) :
    Game.IndistinguishableWithin
      (mulRealViewGame shamir23 shamir23Rho ({0} : Finset (Fin 3)) uv)
      (mulSimViewGame shamir23 shamir23Rho ({0} : Finset (Fin 3)) uv)
      (trueWithin _) (fun _ _ => 0) :=
  mulProtocol_view_indistinguishableWithin shamir23 shamir23Rho shamir23_not_accepts_zero _ uv

theorem cdm_shamir23_freshSharing_privacy :
    Game.IndistinguishableWithin
      (mulFreshSharingViewGame shamir23 shamir23Rho ({0} : Finset (Fin 3)) 2 3)
      (mulFreshSharingViewGame shamir23 shamir23Rho ({0} : Finset (Fin 3)) 4 1)
      (trueWithin _) (fun _ _ => 0) :=
  mulProtocol_freshSharing_indistinguishableWithin shamir23 shamir23Rho
    shamir23_not_accepts_zero _ 2 3 4 1

theorem cdm_shamir23_reconstruct_correct (k₁ k₂ : LinearKey shamir23) :
    Game.SuccWithin
      (mulReconstructErrorGame shamir23 shamir23Rho k₁ k₂ 2 3 ({0, 1} : Finset (Fin 3)))
      (trueWithin _) (fun _ _ => 0) :=
  mulProtocol_reconstruct_succWithin shamir23 shamir23Rho (hρ := shamir23_isMultiplicative)
    k₁ k₂ 2 3 shamir23_accepts_01 _

theorem cdm_shamir23_privacy_dichotomy_unauthorized :
    (∀ a b a' b' : ZMod 5, Game.IndistinguishableWithin
      (mulFreshSharingViewGame shamir23 shamir23Rho ({0} : Finset (Fin 3)) a b)
      (mulFreshSharingViewGame shamir23 shamir23Rho ({0} : Finset (Fin 3)) a' b')
      (trueWithin _) (fun _ _ => 0)) ↔
      ¬ shamir23.Accepts ({0} : Finset (Fin 3)) :=
  mulFreshSharing_privacy_iff_not_accepts shamir23 shamir23Rho (trueWithin _) ⟨0, (), trivial⟩

theorem cdm_shamir23_authorized_recovers :
    ¬ Game.SuccWithin
        (mulSecretRecoveryGame shamir23 shamir23Rho ({0, 1} : Finset (Fin 3)) 2 3)
        (trueWithin _) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_mulSecretRecovery_succWithin_of_accepts shamir23 shamir23Rho shamir23_accepts_01 2 3
    (κ := 0) (r := ()) trivial half_lt_one_nnreal

theorem cdm_shamir23_authorized_distinguishes :
    ¬ Game.IndistinguishableWithin
        (mulFreshSharingViewGame shamir23 shamir23Rho ({0, 1} : Finset (Fin 3)) 2 3)
        (mulFreshSharingViewGame shamir23 shamir23Rho ({0, 1} : Finset (Fin 3)) 4 3)
        (trueWithin _) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_mulFreshSharing_indistinguishableWithin_of_accepts shamir23 shamir23Rho
    shamir23_accepts_01 (a₀ := (2 : ZMod 5)) (a₁ := (4 : ZMod 5)) (by decide) (3 : ZMod 5)
    (κ := 0) (r := ()) trivial half_lt_one_nnreal

theorem cdm_shamir23_zeroRecomb_fails (k₁ k₂ : LinearKey shamir23) :
    ¬ Game.SuccWithin
        (mulReconstructErrorGame shamir23 (0 : ProductRecombination shamir23) k₁ k₂ 2 3
          ({0, 1} : Finset (Fin 3)))
        (trueWithin _) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_mulProtocol_reconstruct_succWithin_zeroRecomb shamir23 k₁ k₂
    (a := (2 : ZMod 5)) (b := (3 : ZMod 5)) (by decide)
    shamir23_accepts_01 (κ := 0) (r := ()) trivial half_lt_one_nnreal

end CdmTests

/-! ### 3. All-to-all and broadcast channel tests (`m = 2`, `ZMod 5`) -/

section AllToAllTests

/-- Pairwise 2-party sending schedule over `ZMod 5`. -/
def send2 : (i : Fin 2) → ZMod 5 → Fin 2 → ZMod 5 :=
  fun s x r => (r.val + 1 : ZMod 5) * x + (s.val : ZMod 5)

/-- Variant of `send2` matching `send2` on messages to receiver `0` and zeroing receiver `1`. -/
def send2Other : (i : Fin 2) → ZMod 5 → Fin 2 → ZMod 5 :=
  fun s x r => if r = 0 then (r.val + 1 : ZMod 5) * x + (s.val : ZMod 5) else 0

/-- Party output combines party index, local state, and the sum of its received inbox. -/
def finish2 : (i : Fin 2) → ZMod 5 → (Fin 2 → ZMod 5) → ZMod 5 :=
  fun i x inbox => (i.val : ZMod 5) + x + ∑ s : Fin 2, inbox s

/-- Concrete initial state vector `![2, 4] : Fin 2 → ZMod 5`. -/
def st2 : (i : Fin 2) → ZMod 5 :=
  ![2, 4]

theorem allToAll2_delivery_correct :
    Game.SuccWithin (allToAllDeliveryErrorGame 2 send2 finish2 noOracleWorld st2)
      (trueWithin _) (fun _ _ => 0) :=
  allToAll_delivery_succWithin 2 send2 finish2 noOracleWorld st2 _

theorem allToAll2_output_correct :
    Game.SuccWithin (allToAllOutputErrorGame 2 send2 finish2 noOracleWorld st2)
      (trueWithin _) (fun _ _ => 0) :=
  allToAll_output_succWithin 2 send2 finish2 noOracleWorld st2 _

theorem broadcast2_output_correct :
    Game.SuccWithin (broadcastOutputErrorGame 2 (fun i st => send2 i st i) finish2 noOracleWorld
      st2) (trueWithin _) (fun _ _ => 0) :=
  broadcast_output_succWithin 2 (fun i st => send2 i st i) finish2 noOracleWorld st2 _

theorem allToAll2_coalition0_nonInterference :
    Game.IndistinguishableWithin
      (allToAllViewGame 2 send2 finish2 noOracleWorld st2 ({0} : Finset (Fin 2)))
      (allToAllViewGame 2 send2Other finish2 noOracleWorld st2 ({0} : Finset (Fin 2)))
      (trueWithin _) (fun _ _ => 0) := by
  refine allToAll_view_indistinguishableWithin_of_eq_on 2 send2 send2Other finish2 noOracleWorld st2
    ({0} : Finset (Fin 2)) (fun i hi s => ?_) _
  have hi0 : i = 0 := Finset.mem_singleton.mp hi
  subst hi0
  rfl

theorem allToAll2_tamper_view_distinguishable :
    ¬ Game.IndistinguishableWithin
        (allToAllViewGame 2 send2 finish2 noOracleWorld st2 ({0} : Finset (Fin 2)))
        (allToAllViewGame 2 (tamperedChannelSend 2 send2 1 0 1) finish2 noOracleWorld st2
          ({0} : Finset (Fin 2)))
        (trueWithin _) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_allToAll_view_indistinguishableWithin_of_tamper 2 send2 finish2 noOracleWorld st2
    1 0 (Finset.mem_singleton_self 0) (evilMsg := (1 : ZMod 5)) (by decide)
    (κ := 0) (r := ()) trivial half_lt_one_nnreal

theorem allToAll2_tamper_output_fails :
    ¬ Game.SuccWithin
        (corruptedChannelAllToAllErrorGame 2 send2 (tamperedChannelSend 2 send2 1 0 1) finish2
          noOracleWorld st2)
        (trueWithin _) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_allToAll_output_succWithin_of_tamper 2 send2 finish2 noOracleWorld st2 1 0 (1 : ZMod 5)
    (fun heq => by
      simp only [finish2, st2, send2, tamperedChannelSend, Fin.sum_univ_two, Fin.val_zero,
        Nat.cast_zero, zero_add] at heq
      revert heq
      decide)
    (κ := 0) (r := ()) trivial half_lt_one_nnreal

end AllToAllTests

end CslibFrontierTests.Crypto.ConcreteMpcCircuitCdmAllToAll
