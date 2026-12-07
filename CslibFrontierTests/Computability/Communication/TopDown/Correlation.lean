/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Contributors to cslib-frontier
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.TopDown.Correlation
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Computability.Communication.TopDown.Correlation`

Concrete instances exercising `RoundProtocol` combinators and purely top-down near-agreement,
hard-core, and correlation bounds.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CslibFrontierTests.Computability.Communication.TopDown.Correlation

open Cslib Cslib.BitString Cslib.Circuits.Frontier Cslib.Communication

/-- `mapOutput` and `embedAlphabet` preserve protocol semantics on concrete 0-round protocols. -/
example (x y : BitString 4) :
    ((RoundProtocol.output (⟨2, by decide⟩ : Fin 4) : KWRoundProtocol (Fin 4) Unit 0).mapOutput
      (fun i : Fin 4 => (i.val : ℕ))).run x y = 2 := by
  simp

example (x y : BitString 4) :
    ((RoundProtocol.output (⟨1, by decide⟩ : Fin 4) : KWRoundProtocol (Fin 4) Unit 0).embedAlphabet
      (fun _ : Unit => (0 : Fin 2)) (fun _ => ())).run x y = ⟨1, by decide⟩ := by
  rw [RoundProtocol.run_embedAlphabet _ _ (fun _ => rfl)]
  rfl

/-- `restrictBlock` and `restrictSuffix` preserve `SolvesKW` on concrete dictator protocols. -/
example :
    ((RoundProtocol.output (1 : Fin (2 * 3)) :
        KWRoundProtocol (Fin (2 * 3)) Unit 0).restrictBlock
      (0 : Fin 2) (fun _ _ => false) false).SolvesKW
      (fun y => BitString.blocksEquiv.symm
        (Function.update (fun (_ : Fin 2) (_ : Fin 3) => false) 0 y) 1 ^^ false) := by
  have hP : (RoundProtocol.output (1 : Fin (2 * 3)) :
      KWRoundProtocol (Fin (2 * 3)) Unit 0).SolvesKW (fun x => x 1) :=
    fun x y hx hy => by simp [DiffersAt, hx, hy]
  exact RoundProtocol.restrictBlock_solvesKW hP _ _ _

example :
    ((RoundProtocol.output (0 : Fin (3 + 2)) :
        KWRoundProtocol (Fin (3 + 2)) Unit 0).restrictSuffix (by decide)
      (fun _ => false) false).SolvesKW
      (fun y => Fin.append y (fun _ : Fin 2 => false) 0 ^^ false) := by
  have hP : (RoundProtocol.output (0 : Fin (3 + 2)) :
      KWRoundProtocol (Fin (3 + 2)) Unit 0).SolvesKW (fun x => x 0) :=
    fun x y hx hy => by simp [DiffersAt, hx, hy]
  exact RoundProtocol.restrictSuffix_solvesKW (by decide) hP _ _

/-- `strictMajorityProtocol` solves the KW game of the 3-bit majority of dictator protocols. -/
example :
    (RoundProtocol.strictMajorityProtocol (m := 3) (T := 3) (d := 0) (M := Unit) (by decide)
      (fun l x => x l) (fun l => .output l)).SolvesKW
      (fun x => strictMajority 3 fun l => x l) :=
  RoundProtocol.strictMajorityProtocol_solvesKW (by decide) fun l x y hx hy => by
    simp [DiffersAt, hx, hy]

/-- Concrete 1-round (`d = 0`) instantiation of `agreement_parity_lt_of_triangular` and
`abs_agreement_parity_sub_half_lt_of_triangular` at `n = 128`. -/
example :
    agreement {x | parity 128 x = true} {x | x 0 = true} < 127 / 128 ∧
    |agreement {x | parity 128 x = true} {x | x 0 = true} - 1 / 2| < 63 / 128 := by
  have hP : (RoundProtocol.output (0 : Fin 128) : KWRoundProtocol (Fin 128) Unit 1).SolvesKW
      (fun x => x 0) := fun x y hx hy => by simp [DiffersAt, hx, hy]
  exact ⟨RoundProtocol.agreement_parity_lt_of_triangular
      (d := 0) (m := 0) (.output 0) hP (by norm_num) (by norm_num) (by norm_num),
    RoundProtocol.abs_agreement_parity_sub_half_lt_of_triangular
      (d := 0) (m := 0) (.output 0) hP (by norm_num) (by norm_num) (by norm_num)⟩

/-- Concrete 1-round (`d = 0`) instantiations of strict-majority and majority agreement bounds. -/
example :
    agreement {x | strictMajority 72 x = true} {x | x 0 = true} <
      1 - 1 / (80 * ((72 : ℝ) + 1)) ∧
    agreement {x | majority 72 x = true} {x | x 0 = true} <
      1 - 1 / (80 * ((72 : ℝ) + 1)) := by
  have hP : (RoundProtocol.output (0 : Fin 72) : KWRoundProtocol (Fin 72) Unit 1).SolvesKW
      (fun x => x 0) := fun x y hx hy => by simp [DiffersAt, hx, hy]
  exact ⟨RoundProtocol.agreement_strictMajority_lt_of_triangular
      (d := 0) (m := 0) (.output 0) hP (by norm_num) (by norm_num) (by norm_num),
    RoundProtocol.agreement_majority_lt_of_triangular
      (d := 0) (m := 0) (.output 0) hP (by norm_num) (by norm_num) (by norm_num)⟩

/-- Concrete non-vacuous instantiation of `abs_agreement_parity_sub_half_le` at `d = 0, r = 2`,
where `ε₀ = 1/4, T = 87382` satisfies `1 ≤ 3 * (1/4)^2 * (1/128)^2 * T` and the boosted alphabet
fits in `mBits = T + 1` bits on `n = 2 * (128 * 32768 * (T + 4))`. -/
example :
    let T : ℕ := 87382
    let n : ℕ := 2 * (128 * 32768 * (T + 4))
    |agreement {x | parity n x = true} {x | x ⟨0, by decide⟩ = true} - 1 / 2| ≤
      (1 / 4 : ℝ) + (1 / 2 - 1 / 4) * (127 / 128 : ℝ) ^ 2 := by
  intro T n
  have hP : (RoundProtocol.output (⟨0, by decide⟩ : Fin n) :
      KWRoundProtocol (Fin n) Unit 0).SolvesKW (fun x => x ⟨0, by decide⟩) := fun x y hx hy => by
    intro h
    exact Bool.noConfusion (hx.symm.trans (h.trans hy))
  have hM_gen : ∀ t : ℕ, ((2 : ℝ) ^ t + t + 1) ≤ (2 : ℝ) ^ ((t + 1 : ℕ) : ℝ) := fun t => by
    rw [Real.rpow_natCast, pow_succ]
    have htle : (t : ℝ) + 1 ≤ (2 : ℝ) ^ t := by exact_mod_cast Nat.lt_two_pow_self (n := t)
    linarith
  have hM : ((2 : ℝ) ^ T + T + Fintype.card Unit) ≤ (2 : ℝ) ^ ((T + 1 : ℕ) : ℝ) := by
    simpa only [Fintype.card_unit, Nat.cast_one] using hM_gen T
  exact RoundProtocol.abs_agreement_parity_sub_half_le (n := n) (d := 0) (r := 2) (T := T)
    (by decide) (RoundProtocol.output ⟨0, by decide⟩) hP (mBits := ((T + 1 : ℕ) : ℝ))
    (ε₀ := 1 / 4) (by norm_num) (by norm_num) (by norm_num [T]) hM (by norm_num [n, T])

end CslibFrontierTests.Computability.Communication.TopDown.Correlation
