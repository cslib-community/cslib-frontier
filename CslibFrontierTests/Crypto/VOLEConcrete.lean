/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.VOLE.CircuitConcrete
import CslibFrontier.Crypto.Protocols.VOLE.Concrete
import CslibFrontier.Crypto.Protocols.VOLE.RingConcrete
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete-Security Tests for Field, Circuit, and Ring VOLE-ZK

Exercises numerical parameter instantiations, mixture and union bounds, zero-knowledge view
simulation, Damgård–Jurik and power-of-two composite rings, and tight non-vacuity refutations
across:

1. `VOLE.Concrete` (`2 ^ 127 - 1` prime field, `8`-check union bound, `ZMod 7` mixture bound
   `19 / 49`, adaptive masked check `0`-error privacy over `ZMod 17`, and exact `2 / 7` non-vacuity
   refutation of `< 1 / 7`),
2. `VOLE.CircuitConcrete` (`ZMod 17` mixture bound `49 / 289`, `ZMod 17` / `ZMod 4` circuit privacy,
   and `ZMod 7` cheating-prover refutation of `< 1 / 7`), and
3. `VOLE.RingConcrete` (`ZMod (2 ^ 64)` `1 / 2` opening soundness with `< 1 / 4` composite
   non-vacuity refutation, Damgård–Jurik `(7 * 11) ^ 2` `1 / 7` & `2 / 7` bounds with `ringMacGap`
   refutations, and `ZMod (2 ^ 32)` `0`-error simulation).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.VOLEConcrete

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Interactive Cslib.Interactive.Spec
open Cslib.Probability Cslib.Crypto.Protocols.VOLE
open scoped NNReal

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-! ### 1. Field VOLE multiplication checks, union bounds, and tight `2 / |F|` refutation -/

example {F : Type} [Field F] [Fintype F] [DecidableEq F] (hF : 2 ^ 127 - 1 ≤ Fintype.card F)
    {Adversary Resource S : Type}
    (strategy : Adversary → ∀ (_ : ℕ), VOLEMulAdv F S)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin (fun A κ => voleMulCheckGame (strategy A κ)) Within
      (fun _ _ => (2 : ℝ≥0) / (2 ^ 127 - 1)) := by
  intro κ r A hw
  have h := voleMulCheck_succWithin (F := fun _ => F) strategy Within κ r A hw
  have hpos : (0 : ℝ≥0) < 2 ^ 127 - 1 := by norm_num
  exact h.trans (div_le_div_of_nonneg_left (by norm_num) hpos (by exact_mod_cast hF))

example {F : Type} [Field F] [Fintype F] [DecidableEq F] (hF : 2 ^ 127 - 1 ≤ Fintype.card F)
    {Adversary Resource S : Type}
    (strats : Adversary → ∀ (_ : ℕ), Fin 8 → VOLEMulAdv F S)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin (fun A κ => voleMultiCheckGame 8 (strats A κ)) Within
      (fun _ _ => (16 : ℝ≥0) / (2 ^ 127 - 1)) := by
  intro κ r A hw
  have h := voleMultiCheck_succWithin (F := fun _ => F) (fun _ => 8) strats Within κ r A hw
  have hmul : ((8 : ℕ) : ℝ≥0) * (2 / (Fintype.card F : ℝ≥0)) ≤ 16 / (2 ^ 127 - 1) := by
    rw [Nat.cast_ofNat, mul_div_assoc', show (8 : ℝ≥0) * 2 = 16 by norm_num]
    have hpos : (0 : ℝ≥0) < 2 ^ 127 - 1 := by norm_num
    exact div_le_div_of_nonneg_left (by norm_num) hpos (by exact_mod_cast hF)
  exact h.trans hmul

example {Adversary Resource ι S : Type} [Fintype ι] [DecidableEq ι]
    (strategy : Adversary → ∀ (_ : ℕ), VOLEBatchMulAdv (ZMod 7) ι S)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin (fun A κ => voleBatchMulCheckGame (strategy A κ)) Within
      (fun _ _ => (19 : ℝ≥0) / 49) := by
  intro κ r A hw
  have h := voleBatchMulCheck_succWithin_mixture (F := fun _ => ZMod 7) strategy Within κ r A hw
  dsimp only at h
  rw [ZMod.card, Nat.cast_ofNat] at h
  have hle : (7 : ℝ≥0)⁻¹ ≤ 1 := by rw [← NNReal.coe_le_coe]; simp; norm_num
  refine h.trans_eq (NNReal.coe_injective ?_)
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_inv,
    NNReal.coe_sub hle, NNReal.coe_ofNat]
  norm_num

example : Game.succProbability (voleMulCheckGame (voleTwoRootAdv (ZMod 7))) = 2 / 7 := by
  rw [succProbability_voleMulCheckGame_twoRoot_eq, ZMod.card]
  norm_num

example :
    ¬ Game.SuccWithin
      (fun (_ : Unit) (_ : ℕ) => voleMulCheckGame (voleTwoRootAdv (ZMod 7)))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 7) :=
  not_voleMulCheck_succWithin_lt (ZMod 7) (by rw [ZMod.card]; norm_num)

example {Resource Aux View : Type} {n m : ℕ}
    (left right output : Fin m → Fin n)
    (V : Aux → ProbOracleComp (voleReceiverSpec (ZMod 17) (n + 1))
      (VerifierStrategy (ProbOracleComp (voleReceiverSpec (ZMod 17) (n + 1)))
        (maskedMulCheckSpec (ZMod 17) (Fin m) n) View))
    (w : Fin n → ZMod 17) (z : Aux)
    (hw : ∀ i, w (left i) * w (right i) = w (output i))
    (Within : ℕ → Resource → (∀ _ : ℕ, (ZMod 17 × (Fin (n + 1) → ZMod 17)) ×
      Transcript (maskedMulCheckSpec (ZMod 17) (Fin m) n) × View → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => (maskedMulCheckReceiverView left right output V w z).bind
        fun v => ProbComp.eval (D κ v))
      (fun D κ => ProbComp.eval (maskedMulCheckReceiverSimulate left right output V z >>= D κ))
      Within (fun _ _ => 0) :=
  maskedMulCheck_indistinguishableWithin (F := fun _ => ZMod 17) (ι := fun _ => Fin m)
    (fun _ => left) (fun _ => right) (fun _ => output) (fun _ => V) (fun _ => w) z
    (fun _ => hw) Within

/-! ### 2. Arithmetic-circuit VOLE soundness, privacy, and non-vacuity over `ZMod 17` / `ZMod 7` -/

example {Adversary Resource α : Type} {p k m : ℕ}
    (C : Circuit (arithSignature (ZMod 17)) (p + k) m)
    (strategy : Adversary → ∀ (_ : ℕ), VOLECircuitAdv (ZMod 17) C α)
    (hfalse : ∀ A κ, ¬ ∃ w, C.eval (arithInterpretation (ZMod 17))
      (Fin.append (strategy A κ).statement.1 w) = (strategy A κ).statement.2)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin (fun A κ => voleCircuitCheckGame C (strategy A κ)) Within
      (fun _ _ => (49 : ℝ≥0) / 289) := by
  intro κ r A hw
  have h := voleCircuit_succWithin_mixture (F := fun _ => ZMod 17) (fun _ => C)
    strategy hfalse Within κ r A hw
  dsimp only at h
  rw [ZMod.card, Nat.cast_ofNat] at h
  have hle : (17 : ℝ≥0)⁻¹ ≤ 1 := by rw [← NNReal.coe_le_coe]; simp; norm_num
  refine h.trans_eq (NNReal.coe_injective ?_)
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_inv,
    NNReal.coe_sub hle, NNReal.coe_ofNat]
  norm_num

example {Resource Aux View : Type}
    (V : Aux → ProbOracleComp
      (voleReceiverSpec (ZMod 17) (((1 + 0) + (voleCircuitSquare (ZMod 17)).size) + 1))
      (VerifierStrategy (ProbOracleComp
        (voleReceiverSpec (ZMod 17) (((1 + 0) + (voleCircuitSquare (ZMod 17)).size) + 1)))
        (circuitCheckSpec (voleCircuitSquare (ZMod 17))) View))
    (z : Aux)
    (Within : ℕ → Resource →
      (∀ _ : ℕ, (ZMod 17 ×
        (Fin (((1 + 0) + (voleCircuitSquare (ZMod 17)).size) + 1) → ZMod 17)) ×
        Transcript (circuitCheckSpec (voleCircuitSquare (ZMod 17))) × View →
        ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => (circuitReceiverView (voleCircuitSquare (ZMod 17))
        (fun _ => 4, fun _ => 16) V Fin.elim0 z).bind fun v => ProbComp.eval (D κ v))
      (fun D κ => ProbComp.eval (circuitReceiverSimulate (voleCircuitSquare (ZMod 17))
        (fun _ => 4, fun _ => 16) V z >>= D κ))
      Within (fun _ _ => 0) :=
  circuitReceiver_indistinguishableWithin (F := fun _ => ZMod 17)
    (fun _ => voleCircuitSquare (ZMod 17)) (fun _ => (fun _ => 4, fun _ => 16))
    (fun _ => V) (fun _ => Fin.elim0) z
    (fun _ => funext fun i => by fin_cases i; decide) Within

example :
    ¬ Game.SuccWithin
      (fun (_ : Unit) (_ : ℕ) =>
        voleCircuitCheckGame (voleCircuitSquare (ZMod 7)) (voleCircuitCheatAdv (ZMod 7)))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 7) :=
  not_voleCircuit_succWithin_lt (ZMod 7) (by rw [ZMod.card]; norm_num)

/-! ### 3. Composite rings `ZMod (2 ^ 64)` and Damgård–Jurik `(7 * 11) ^ 2` -/

private lemma minFac_two_pow_64 : Nat.minFac (2 ^ 64) = 2 := by
  have hdvd : 2 ∣ 2 ^ 64 := dvd_pow_self 2 (by norm_num)
  exact le_antisymm (Nat.minFac_le_of_dvd (le_refl 2) hdvd)
    (Nat.minFac_prime (by norm_num)).two_le

example {Adversary Resource : Type} {k : ℕ}
    (forger : Adversary → ∀ (_ : ℕ), RingOpeningForger (2 ^ 64) k)
    (hne : ∀ A κ, (forger A κ).x' ≠ (forger A κ).x)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin (fun A κ => ringVerifyOpeningGame (2 ^ 64) k (forger A κ)) Within
      (fun _ _ => (1 : ℝ≥0) / 2) := by
  intro κ r A hw
  have h := ringVerifyOpening_succWithin (n := fun _ => 2 ^ 64) (k := fun _ => k)
    forger hne Within κ r A hw
  dsimp only at h
  rwa [minFac_two_pow_64] at h

example :
    ¬ Game.SuccWithin
      (fun (_ : Unit) (_ : ℕ) =>
        ringVerifyOpeningGame (2 ^ 64) 1 (ringOpeningGapForger (2 ^ 64) 1 0 0))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 4) :=
  not_ringVerifyOpening_succWithin_lt (n := 2 ^ 64) (by norm_num) (by
    rw [minFac_two_pow_64]
    norm_num)

example {Adversary Resource : Type} {k : ℕ}
    (forger : Adversary → ∀ (_ : ℕ), RingOpeningForger ((7 * 11) ^ 2) k)
    (hne : ∀ A κ, (forger A κ).x' ≠ (forger A κ).x)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin (fun A κ => ringVerifyOpeningGame ((7 * 11) ^ 2) k (forger A κ)) Within
      (fun _ _ => (1 : ℝ≥0) / 7) :=
  ringVerifyOpening_inv_prime_succWithin (p := fun _ => 7) (q := fun _ => 11) (ζ := fun _ => 2)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    forger hne Within

example {Adversary Resource S : Type}
    (strategy : Adversary → ∀ (_ : ℕ), RingMulAdv ((7 * 11) ^ 2) S)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin (fun A κ => ringMulCheckGame (strategy A κ)) Within
      (fun _ _ => (2 : ℝ≥0) / 7) :=
  ringMulCheck_inv_prime_succWithin (p := fun _ => 7) (q := fun _ => 11) (ζ := fun _ => 2)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    strategy Within

example :
    ¬ Game.SuccWithin
      (fun (_ : Unit) (_ : ℕ) => ringMulCheckGame (ringMulGapAdv ((7 * 11) ^ 2)))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 7) :=
  not_ringMulCheck_succWithin_lt (n := (7 * 11) ^ 2) (by norm_num) (by
    rw [Nat.minFac_mul_pow (p := 7) (q := 11) (ζ := 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    norm_num)

example {Resource : Type} (m_x m_y m_z delta : ZMod (2 ^ 32))
    (Within : ℕ → Resource →
      (∀ _ : ℕ, ZMod (2 ^ 32) × ZMod (2 ^ 32) × ZMod (2 ^ 32) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => ((PMF.uniformOfFintype (ZMod (2 ^ 32) × ZMod (2 ^ 32))).map
        (ringMulCheckView 6 m_x 7 m_y m_z delta)).bind fun v => ProbComp.eval (D κ v))
      (fun D κ => ((PMF.uniformOfFintype (ZMod (2 ^ 32) × ZMod (2 ^ 32))).map
        (ringMulCheckSimulate (6 * delta + m_x) (7 * delta + m_y) (42 * delta + m_z) delta)).bind
          fun v => ProbComp.eval (D κ v))
      Within (fun _ _ => 0) :=
  ringMulCheckView_indistinguishableWithin (R := fun _ => ZMod (2 ^ 32))
    (fun _ => 6) (fun _ => 7) (fun _ => 42) (fun _ => m_x) (fun _ => m_y) (fun _ => m_z)
    (fun _ => delta) (fun _ => by norm_num) Within

end CslibFrontierTests.Crypto.VOLEConcrete
