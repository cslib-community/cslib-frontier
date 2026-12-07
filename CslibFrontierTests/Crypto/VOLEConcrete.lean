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
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete-Security Tests for Field, Circuit, and Ring VOLE-ZK

Exercises numerical parameter instantiations, mixture and union bounds, zero-knowledge view
simulation, Damgård–Jurik and power-of-two composite rings, and tight non-vacuity refutations
across:

1. `VOLE.Concrete` (`2 ^ 127 - 1` prime field, `ZMod 7` mixture bound `19 / 49`, adaptive masked
   check `0`-error view simulation on `4 * 4 = 16` in `ZMod 17`, and exact `2 / 7` refutation of
   `< 1 / 7` over nontrivial `Within`),
2. `VOLE.CircuitConcrete` (`ZMod 17` mixture bound `49 / 289`, `ZMod 17` circuit view simulation,
   and `ZMod 7` cheating-prover refutation of `< 1 / 7` restricted to false-statement `Within`),
   and
3. `VOLE.RingConcrete` (`ZMod (2 ^ 64)` `1 / 2` opening soundness with `< 1 / 4` composite
   non-vacuity refutation, `n = 1` non-forgery honesty witness, Damgård–Jurik `(7 * 11) ^ 2`
   `1 / 7` & `2 / 7` bounds with `ringMacGap` refutations, and `ZMod (2 ^ 32)` `0`-error view
   simulation).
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

example :
    ¬ Game.SuccWithin
      (fun (A : VOLEMulAdv (ZMod 7) Unit) (_ : ℕ) => voleMulCheckGame A)
      (fun _ (r : ℕ) _ => r ≤ 1) (fun κ _ => (1 : ℝ≥0) / (κ + 7)) :=
  not_voleMulCheck_succWithin_lt (F := fun _ => ZMod 7) (fun A _ => A)
    (fun _ (r : ℕ) _ => r ≤ 1) (fun κ _ => (1 : ℝ≥0) / (κ + 7)) (κ₀ := 0) (r₀ := 1)
    (voleTwoRootAdv (ZMod 7)) (by omega) rfl (by
      rw [ZMod.card]; norm_num)

example {Resource Aux View : Type}
    (V : Aux → ProbOracleComp (voleReceiverSpec (ZMod 17) 4)
      (VerifierStrategy (ProbOracleComp (voleReceiverSpec (ZMod 17) 4))
        (maskedMulCheckSpec (ZMod 17) (Fin 1) 3) View))
    (z : Aux)
    (Within : ℕ → Resource → (∀ _ : ℕ, (ZMod 17 × (Fin 4 → ZMod 17)) ×
      Transcript (maskedMulCheckSpec (ZMod 17) (Fin 1) 3) × View → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => (maskedMulCheckReceiverView (fun _ : Fin 1 => (0 : Fin 3)) (fun _ => 1)
        (fun _ => 2) V ![4, 4, 16] z).bind fun v => ProbComp.eval (D κ v))
      (fun D κ => ProbComp.eval (maskedMulCheckReceiverSimulate
        (fun _ : Fin 1 => (0 : Fin 3)) (fun _ => 1) (fun _ => 2) V z >>= D κ))
      Within (fun _ _ => 0) :=
  maskedMulCheck_indistinguishableWithin (F := fun _ => ZMod 17) (ι := fun _ => Fin 1)
    (fun _ _ => (0 : Fin 3)) (fun _ _ => 1) (fun _ _ => 2) (fun _ => V)
    (fun _ => ![4, 4, 16]) z (fun _ i => by fin_cases i; decide) Within

/-! ### 2. Arithmetic-circuit VOLE soundness, privacy, and non-vacuity over `ZMod 17` / `ZMod 7` -/

example {Adversary Resource α : Type} {p k m : ℕ}
    (C : Circuit (arithSignature (ZMod 17)) (p + k) m)
    (strategy : Adversary → ∀ (_ : ℕ), VOLECircuitAdv (ZMod 17) C α)
    (Within : ℕ → Resource → Adversary → Prop)
    (hfalse : ∀ κ r A, Within κ r A → ¬ ∃ w, C.eval (arithInterpretation (ZMod 17))
      (Fin.append (strategy A κ).statement.1 w) = (strategy A κ).statement.2) :
    Game.SuccWithin (fun A κ => voleCircuitCheckGame C (strategy A κ)) Within
      (fun _ _ => (49 : ℝ≥0) / 289) := by
  intro κ r A hw
  have h := voleCircuit_succWithin_mixture (F := fun _ => ZMod 17) (fun _ => C)
    strategy Within hfalse κ r A hw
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
      (fun (A : VOLECircuitAdv (ZMod 7) (voleCircuitSquare (ZMod 7)) Unit) (_ : ℕ) =>
        voleCircuitCheckGame (voleCircuitSquare (ZMod 7)) A)
      (fun _ (_ : Unit) A => ¬ ∃ w, (voleCircuitSquare (ZMod 7)).eval
        (arithInterpretation (ZMod 7)) (Fin.append A.statement.1 w) = A.statement.2)
      (fun _ _ => (1 : ℝ≥0) / 7) :=
  not_voleCircuit_succWithin_lt (F := fun _ => ZMod 7) (fun A _ => A)
    (fun _ (_ : Unit) A => ¬ ∃ w, (voleCircuitSquare (ZMod 7)).eval
      (arithInterpretation (ZMod 7)) (Fin.append A.statement.1 w) = A.statement.2)
    (fun _ _ => (1 : ℝ≥0) / 7) (κ₀ := 0) (r₀ := ())
    (voleCircuitCheatAdv (ZMod 7))
    (by simpa only [voleCircuitCheatAdv_statement] using voleCircuitSquare_false (ZMod 7))
    rfl (by rw [ZMod.card]; norm_num)

/-! ### 3. Composite rings `ZMod (2 ^ 64)` and Damgård–Jurik `(7 * 11) ^ 2` -/

private lemma minFac_two_pow_64 : Nat.minFac (2 ^ 64) = 2 := by
  have hdvd : 2 ∣ 2 ^ 64 := dvd_pow_self 2 (by norm_num)
  exact le_antisymm (Nat.minFac_le_of_dvd (le_refl 2) hdvd)
    (Nat.minFac_prime (by norm_num)).two_le

example {Adversary Resource : Type} {k : ℕ}
    (forger : Adversary → ∀ (_ : ℕ), RingOpeningForger (2 ^ 64) k)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin (fun A κ => ringVerifyOpeningGame (2 ^ 64) k (forger A κ)) Within
      (fun _ _ => (1 : ℝ≥0) / 2) := by
  intro κ r A hw
  have h := ringVerifyOpening_succWithin (n := fun _ => 2 ^ 64) (k := fun _ => k)
    forger Within κ r A hw
  dsimp only at h
  rwa [minFac_two_pow_64] at h

example :
    Game.succProbability (ringVerifyOpeningGame 1 1 (ringOpeningGapForger 1 1 0 0)) = 0 := by
  have hne : ¬ (ringOpeningGapForger 1 1 0 0).x' ≠ (ringOpeningGapForger 1 1 0 0).x := by
    push Not
    funext i
    exact Subsingleton.elim _ _
  rw [ringVerifyOpeningGame]
  simp only [hne, false_and, decide_false]
  rw [show (fun _ : ZMod 1 => false) = Function.const _ false from rfl, PMF.map_const,
    Game.succProbability, PMF.pure_apply]
  simp

example :
    ¬ Game.SuccWithin
      (fun A (_ : ℕ) => ringVerifyOpeningGame (2 ^ 64) 1 A)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 4) :=
  not_ringVerifyOpening_succWithin_lt (n := fun _ => 2 ^ 64) (k := fun _ => 1) (fun A _ => A)
    (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 4) (κ₀ := 0) (r₀ := ()) 0 0
    (by norm_num) (ringOpeningGapForger (2 ^ 64) 1 0 0) trivial rfl (by
      rw [minFac_two_pow_64]
      norm_num)

example {Adversary Resource : Type} {k : ℕ}
    (forger : Adversary → ∀ (_ : ℕ), RingOpeningForger ((7 * 11) ^ 2) k)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.SuccWithin (fun A κ => ringVerifyOpeningGame ((7 * 11) ^ 2) k (forger A κ)) Within
      (fun _ _ => (1 : ℝ≥0) / 7) :=
  ringVerifyOpening_inv_prime_succWithin (p := fun _ => 7) (q := fun _ => 11) (ζ := fun _ => 2)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    forger Within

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
      (fun (A : RingMulAdv ((7 * 11) ^ 2) Unit) (_ : ℕ) => ringMulCheckGame A)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 7) :=
  not_ringMulCheck_succWithin_lt (n := fun _ => (7 * 11) ^ 2) (fun A _ => A)
    (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 7) (κ₀ := 0) (r₀ := ())
    (by norm_num) (ringMulGapAdv ((7 * 11) ^ 2)) trivial rfl (by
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
