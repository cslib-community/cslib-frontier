/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.Homomorphic.GSW.Concrete

/-!
# Concrete statistical hiding tests for GSW homomorphic encryption

Positive concrete instantiations and numeric `hidingError` bounds for:

* `gswUniformPublicGame_indistinguishableWithin`: concrete two-stage `UniformHidingAdv` with
  named `choose` and `guess` stages at `n = 1, m = 2 * k + 2, w = 1`.
* `gswUniformEnsemble_indistinguishableWithin`: concrete `hidingError 0 8 2 = 1 / 4` advantage
  bound for a stateful serialized `Encryption.Adversary` at `n = 0, m = 8, w = 2`.
* `gswUniformEnsemble_indistinguishable`: unconditional asymptotic convergence at
  `n k = 1, m k = 2 * k + 2, w k = 1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteHomomorphic

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Homomorphic.GSW
open scoped NNReal

private theorem hidingError_zero_eight_two : hidingError 0 8 2 = 1 / 4 := by
  have hsqrt : NNReal.sqrt ((2 : ℝ≥0) ^ ((0 + 1) * 2) / 2 ^ 8) = 1 / 8 := by
    apply NNReal.coe_injective
    rw [Real.coe_sqrt]
    push_cast
    rw [show ((2 : ℝ) ^ ((0 + 1) * 2) / 2 ^ 8) = (1 / 8) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  simp only [hidingError, hsqrt]
  norm_num

private def savedWordAdv : Encryption.Adversary where
  choose _ pk := pure ((false, true), pk)
  guess _ state ciphertext := pure (state.headD false ^^ ciphertext.headD false)

example :
    Game.IndistinguishableWithin
      (fun (adv : UniformHidingAdv (fun _ => 1) (fun k => 2 * k + 2)
        (fun _ => 1) (fun _ => Unit)) k =>
          uniformPublicGame (adv.choose k) (adv.guess k) false)
      (fun adv k => uniformPublicGame (adv.choose k) (adv.guess k) true)
      (fun (_ : ℕ) (_ : Unit)
        (_ : UniformHidingAdv (fun _ => 1) (fun k => 2 * k + 2)
          (fun _ => 1) (fun _ => Unit)) => True)
      (fun k _ => hidingError 1 (2 * k + 2) 1) :=
  gswUniformPublicGame_indistinguishableWithin (fun _ => 1) (fun k => 2 * k + 2)
    (fun _ => 1) (fun _ => Unit) (fun _ _ _ => True)

example :
    Game.advantage
      (Encryption.publicKeyGame
        (LWE.uniformEnsemble (fun _ => 0) (fun _ => 8) (fun _ => 2) 0)
        (fun _ => encryptSerialized 0 8 2) savedWordAdv false 0)
      (Encryption.publicKeyGame
        (LWE.uniformEnsemble (fun _ => 0) (fun _ => 8) (fun _ => 2) 0)
        (fun _ => encryptSerialized 0 8 2) savedWordAdv true 0) ≤ 1 / 4 := by
  have h := gswUniformEnsemble_indistinguishableWithin (fun _ => 0) (fun _ => 8) (fun _ => 2)
    (fun (_ : ℕ) (_ : Unit) (_ : Encryption.Adversary) => True) 0 () savedWordAdv trivial
  simpa only [hidingError_zero_eight_two] using h

example :
    Game.Indistinguishable
      (fun adv k => Encryption.publicKeyGame
        (LWE.uniformEnsemble (fun _ => 1) (fun k => 2 * k + 2) (fun _ => 1) k)
        (fun j => encryptSerialized 1 (2 * j + 2) 1) adv false k)
      (fun adv k => Encryption.publicKeyGame
        (LWE.uniformEnsemble (fun _ => 1) (fun k => 2 * k + 2) (fun _ => 1) k)
        (fun j => encryptSerialized 1 (2 * j + 2) 1) adv true k)
      (fun _ => True) :=
  gswUniformEnsemble_indistinguishable (fun _ => 1) (fun k => 2 * k + 2) (fun _ => 1)
    (.const 1) (.const 1) (Filter.Eventually.of_forall fun k => by omega) (fun _ => True)

end CslibFrontierTests.Crypto.ConcreteHomomorphic
