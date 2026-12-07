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

Concrete instances exercising agreement bridges, protocol combinators, and purely top-down
near-agreement and correlation bounds.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CslibFrontierTests.Computability.Communication.TopDown.Correlation

open Cslib Cslib.BitString Cslib.Circuits.Frontier Cslib.Communication

/-- Constant functions agree with `parity 3` on half of inputs and have zero correlation. -/
example : agreement {x | parity 3 x = true} {_x | true = true} = 1 / 2 :=
  agreement_parity_const (by decide) true

example : correlation {x | parity 3 x = true} {_x | false = true} = 0 :=
  correlation_parity_const (by decide) false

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

/-- Concrete 1-round (`d = 0`) instantiation of `agreement_parity_lt_of_triangular` at `n = 128`. -/
example :
    agreement {x | parity 128 x = true} {x | x 0 = true} < 127 / 128 := by
  have hP : (RoundProtocol.output (0 : Fin 128) : KWRoundProtocol (Fin 128) Unit 1).SolvesKW
      (fun x => x 0) := fun x y hx hy => by simp [DiffersAt, hx, hy]
  exact RoundProtocol.agreement_parity_lt_of_triangular
    (d := 0) (m := 0) (.output 0) hP (by norm_num) (by norm_num) (by norm_num)

/-- Concrete 1-round (`d = 0`) instantiations of strict-majority and majority agreement bounds. -/
example :
    agreement {x | strictMajority 72 x = true} {x | x 0 = true} <
      1 - 1 / (80 * ((72 : ℝ) + 1)) := by
  have hP : (RoundProtocol.output (0 : Fin 72) : KWRoundProtocol (Fin 72) Unit 1).SolvesKW
      (fun x => x 0) := fun x y hx hy => by simp [DiffersAt, hx, hy]
  exact RoundProtocol.agreement_strictMajority_lt_of_triangular
    (d := 0) (m := 0) (.output 0) hP (by norm_num) (by norm_num) (by norm_num)

example :
    agreement {x | majority 72 x = true} {x | x 0 = true} <
      1 - 1 / (80 * ((72 : ℝ) + 1)) := by
  have hP : (RoundProtocol.output (0 : Fin 72) : KWRoundProtocol (Fin 72) Unit 1).SolvesKW
      (fun x => x 0) := fun x y hx hy => by simp [DiffersAt, hx, hy]
  exact RoundProtocol.agreement_majority_lt_of_triangular
    (d := 0) (m := 0) (.output 0) hP (by norm_num) (by norm_num) (by norm_num)

/-- `parity_mul_eq_xorPower` on a concrete block shape. -/
example (x : BitString (2 * 3)) :
    parity (2 * 3) x = Cslib.Circuits.Boolean.xorPower (parity 3) 2 x :=
  congrFun (parity_mul_eq_xorPower 2 3) x

end CslibFrontierTests.Computability.Communication.TopDown.Correlation
