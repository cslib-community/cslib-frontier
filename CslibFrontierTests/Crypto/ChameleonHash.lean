/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.ChameleonHash
import CslibFrontierTests.Crypto.PrimeFieldGroups
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Discrete-Log Chameleon Hash Functions

Finite witnesses over `PrimeFieldGroups.primeFields` (`q = 11`) exercising
`Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonHash`: the key pair `(3 • 1, 3)` is valid, the
trapdoor forge `dlChameleonForge 11 3 4 5 2` evaluates to `2` and produces a collision, that
randomness is the only collision for the message `2`, and with `pk = 0` two randomnesses collide on
one message while two distinct messages never collide.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ChameleonHash

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open CslibFrontierTests.Crypto.PrimeFieldGroups

private instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

private def d11 : PrimeDesc := ⟨11, Fact.out⟩

/-- The public key `3 • 1` over `primeFields` at `q = 11`. -/
private def pk11 : ZMod 11 := (3 : ZMod 11) • (1 : ZMod 11)

/-- Over `primeFields` (`q = 11`), trapdoor `sk = 3` is valid for `pk11`, maps `(m = 4, r = 5)` to
`(m' = 2, r' = 2)`, and `r' = 2` is the unique colliding randomness; with `pk = 0`, `(4, 5)`
collides with `(4, 9)` while `4 ≠ 2` never collide. -/
theorem dlChameleon_primeField_zmod11_witness :
    (primeFields.dlChameleonHash d11).ValidKey pk11 3 ∧
      dlChameleonForge 11 3 4 5 2 = 2 ∧
      (primeFields.dlChameleonHash d11).hash pk11 2 2 =
        (primeFields.dlChameleonHash d11).hash pk11 4 5 ∧
      (∀ r' : ZMod 11, (primeFields.dlChameleonHash d11).hash pk11 2 r' =
        (primeFields.dlChameleonHash d11).hash pk11 4 5 → r' = 2) ∧
      (primeFields.dlChameleonHash d11).hash 0 4 5 =
        (primeFields.dlChameleonHash d11).hash 0 4 9 ∧
      (primeFields.dlChameleonHash d11).hash 0 4 5 ≠
        (primeFields.dlChameleonHash d11).hash 0 2 9 := by
  have hvalid : (primeFields.dlChameleonHash d11).ValidKey pk11 3 := ⟨by decide, rfl⟩
  have hinv : (3 : ZMod 11)⁻¹ = 4 :=
    inv_eq_of_mul_eq_one_right (show (3 : ZMod 11) * 4 = 1 by decide)
  have hforge : dlChameleonForge 11 3 4 5 2 = 2 := by
    rw [dlChameleonForge, hinv]
    decide
  refine ⟨hvalid, hforge, ?_, ?_, ?_, ?_⟩
  · simpa only [show (primeFields.dlChameleonHash d11).forge 3 4 5 2 = 2 from hforge] using
      (primeFields.dlChameleonHash d11).hash_forge hvalid 4 5 2
  · intro r' hr'
    exact (primeFields.dlChameleonForge_unique d11 hvalid hr').trans hforge
  · exact (primeFields.dlChameleonHash_zeroKey_collapse d11 (m := 4) (m' := 2)).left 5 9
  · exact (primeFields.dlChameleonHash_zeroKey_collapse d11 (m := 4) (m' := 2)).right
      (by decide) 5 9

end CslibFrontierTests.Crypto.ChameleonHash
