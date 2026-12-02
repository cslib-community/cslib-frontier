/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.ChameleonHash
import CslibFrontierTests.Crypto.PrimeFieldGroups

/-!
# Tests for Discrete-Log Chameleon Hash Functions

Finite witnesses over `PrimeFieldGroups.primeFields` (`q = 11`) exercising
`Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonHash`: the key pair `(3 • 1, 3)` is valid while
`(0, 0)` is rejected, `dlChameleonForge 11 3 4 5 2` evaluates to `2`, and with `pk = 0` two
randomnesses collide on one message while two distinct messages evaluate to distinct digests.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ChameleonHash

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open CslibFrontierTests.Crypto.PrimeFieldGroups

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def d11 : PrimeDesc := ⟨11, Fact.out⟩

/-- The public key `3 • 1` over `primeFields` at `q = 11`. -/
private def pk11 : ZMod 11 := (3 : ZMod 11) • (1 : ZMod 11)

/-- Over `primeFields` (`q = 11`), trapdoor `sk = 3` is valid for `pk11`, `(0, 0)` is invalid,
`dlChameleonForge 11 3 4 5 2 = 2`, and at `pk = 0` `(4, 5)` collides with `(4, 9)` while `4 ≠ 2`
produce distinct digests. -/
theorem dlChameleon_primeField_zmod11_witness :
    (primeFields.dlChameleonHash d11).ValidKey pk11 3 ∧
      ¬ (primeFields.dlChameleonHash d11).ValidKey 0 0 ∧
      dlChameleonForge 11 3 4 5 2 = 2 ∧
      (primeFields.dlChameleonHash d11).hash 0 4 5 =
        (primeFields.dlChameleonHash d11).hash 0 4 9 ∧
      (primeFields.dlChameleonHash d11).hash 0 4 5 ≠
        (primeFields.dlChameleonHash d11).hash 0 2 9 := by
  have hvalid : (primeFields.dlChameleonHash d11).ValidKey pk11 3 := ⟨by decide, rfl⟩
  have hzero : ¬ (primeFields.dlChameleonHash d11).ValidKey 0 0 := by
    simp [dlChameleonHash]
  have hinv : (3 : ZMod 11)⁻¹ = 4 :=
    inv_eq_of_mul_eq_one_right (show (3 : ZMod 11) * 4 = 1 by decide)
  have hforge : dlChameleonForge 11 3 4 5 2 = 2 := by
    rw [dlChameleonForge, hinv]
    decide
  refine ⟨hvalid, hzero, hforge, ?_, ?_⟩
  · simp [dlChameleonHash, primeFields, pedersenCommit]
  · simp only [dlChameleonHash, primeFields, pedersenCommit, smul_zero, add_zero]
    decide

end CslibFrontierTests.Crypto.ChameleonHash
