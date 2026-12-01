/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Primitives.ChameleonHash
import CslibFrontierTests.Crypto.PrimeFieldGroups
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Discrete-Log Chameleon Hash Functions

Non-redundant finite witnesses exercising `Cslib.Crypto.ChameleonHash` and
`Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonHash`:

1. **`PrimeFieldGroups.primeFields` (`q = 11`):**
   Verifies trapdoor forging `r' = dlChameleonForge 11 3 4 5 2 = 2`, uniqueness of `r'`,
   `mem_support_dlChameleonKeyGen`, exact trapdoor recovery `(4 - 2) * (2 - 5)⁻¹ = 3`, and the
   `sk = 0` (`pk = 0`) zero-trapdoor failure witness.
2. **`schnorrGroups` order-`11` subgroup of `(ZMod 23)ˣ` (`g = 2`, `pk = 8`):**
   Exercises multiplicative group collision `2 ^ 4 * 8 ^ 5 = 3 = 2 ^ 2 * 8 ^ 2 (mod 23)`,
   exact `PMF` joint trapdoor indistinguishability (`ChameleonHash.eval_forge_pair_eq`),
   collision-to-discrete-log extraction (`extractTrapdoor_of_dlChameleon_collision`), and generic
   chameleon hash-and-sign indistinguishability (`ChameleonHash.eval_hashAndSign_forge_eq`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ChameleonHash

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open CslibFrontierTests.Crypto.PrimeFieldGroups

private instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

private def d11 : PrimeDesc := ⟨11, Fact.out⟩

private def d23 : schnorrGroups.Desc :=
  ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-! ### 1. Additive prime-field witness (`q = 11`) -/

/-- Over `primeFields` (`q = 11`), trapdoor `sk = 3` maps `(m = 4, r = 5)` to `(m' = 2, r' = 2)`,
`mem_support_dlChameleonKeyGen` certifies generated keys, collision extraction recovers `sk = 3`,
and `pk = 0` collides `(4, 5)` with `(4, 9)` while failing cross-message collision on `4 ≠ 2`. -/
theorem dlChameleon_primeField_zmod11_witness :
    let ch := primeFields.dlChameleonHash d11
    let pk : ZMod 11 := (3 : ZMod 11) • (1 : ZMod 11)
    ch.ValidKey pk 3 ∧
      dlChameleonForge 11 3 4 5 2 = 2 ∧
      ch.hash pk 2 2 = ch.hash pk 4 5 ∧
      (∀ r' : ZMod 11, ch.hash pk 2 r' = ch.hash pk 4 5 → r' = 2) ∧
      ((4 : ZMod 11) - 2) * (2 - 5)⁻¹ = 3 ∧
      (∀ kp ∈ (ProbComp.eval (primeFields.dlChameleonKeyGen d11)).support,
        ch.ValidKey kp.fst kp.snd) ∧
      ch.hash 0 4 5 = ch.hash 0 4 9 ∧
      ch.hash 0 4 5 ≠ ch.hash 0 2 9 := by
  let ch := primeFields.dlChameleonHash d11
  let pk : ZMod 11 := (3 : ZMod 11) • (1 : ZMod 11)
  have hvalid : ch.ValidKey pk 3 := ⟨by decide, rfl⟩
  have hinv : (3 : ZMod 11)⁻¹ = 4 :=
    inv_eq_of_mul_eq_one_right (show (3 : ZMod 11) * 4 = 1 by decide)
  have hforge : dlChameleonForge 11 3 4 5 2 = 2 := by
    rw [dlChameleonForge, hinv]
    decide
  refine ⟨hvalid, hforge, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [show ch.forge 3 4 5 2 = 2 from hforge] using ch.hash_forge hvalid 4 5 2
  · intro r' hr'
    exact (primeFields.dlChameleonForge_unique d11 hvalid hr').trans hforge
  · exact primeFields.extractTrapdoor_eq_of_dlChameleon_collision d11 (by decide) (by decide)
  · exact fun _ hkp => primeFields.mem_support_dlChameleonKeyGen d11 hkp
  · exact (primeFields.dlChameleonHash_zeroKey_collapse d11 (m := 4) (m' := 2)).left 5 9
  · exact (primeFields.dlChameleonHash_zeroKey_collapse d11 (m := 4) (m' := 2)).right
      (by decide) 5 9

/-! ### 2. Schnorr subgroup of `(ZMod 23)ˣ` (`q = 11`, `g = 2`, `pk = 8`) -/

private def schnorrSignTag : schnorrGroups.Carrier d23 → ProbComp (List Bool) :=
  fun digest => pure (schnorrGroups.encode d23 digest)

/-- Over `schnorrGroups` (`(23, 11, 2)`), `sk = 3` (`pk = 2 ^ 3 mod 23 = 8`) collides `(4, 5)` and
`(2, 2)` at residue `3`, guarantees exact `PMF` trapdoor indistinguishability, preserves randomized
chameleon hash-and-sign transcript laws, and extracts `α • g = pk` from the collision. -/
theorem dlChameleon_schnorr23_witness :
    let ch := schnorrGroups.dlChameleonHash d23
    let q := schnorrGroups.order d23
    let pk : schnorrGroups.Carrier d23 := (3 : ZMod q) • schnorrGroups.generator d23
    ch.hash pk 2 2 = ch.hash pk 4 5 ∧
      schnorrGroups.encode d23 (ch.hash pk 4 5) = Nat.bits 3 ∧
      (PMF.uniformOfFintype (ZMod q)).map (fun r => (ch.hash pk 4 r, ch.forge 3 4 r 2)) =
        (PMF.uniformOfFintype (ZMod q)).map (fun r' => (ch.hash pk 2 r', r')) ∧
      (((4 : ZMod q) - 2) * (2 - 5)⁻¹) • schnorrGroups.generator d23 = pk ∧
      (ProbComp.eval do
        let r ← ProbComp.uniform (ZMod q)
        let digest := ch.hash pk 4 r
        let σ ← schnorrSignTag digest
        return (digest, σ, ch.forge 3 4 r 2)) =
      (ProbComp.eval do
        let r' ← ProbComp.uniform (ZMod q)
        let digest := ch.hash pk 2 r'
        let σ ← schnorrSignTag digest
        return (digest, σ, r')) := by
  let ch := schnorrGroups.dlChameleonHash d23
  let q := schnorrGroups.order d23
  let pk : schnorrGroups.Carrier d23 := (3 : ZMod q) • schnorrGroups.generator d23
  have hvalid : ch.ValidKey pk 3 := ⟨by decide, rfl⟩
  have hinv : (3 : ZMod q)⁻¹ = 4 :=
    inv_eq_of_mul_eq_one_right (show (3 : ZMod q) * 4 = 1 by decide)
  have hforge : ch.forge 3 4 5 2 = 2 := by
    change dlChameleonForge q 3 4 5 2 = 2
    rw [dlChameleonForge, hinv]
    decide
  have hcol : ch.hash pk 2 2 = ch.hash pk 4 5 := by
    simpa only [hforge] using ch.hash_forge hvalid 4 5 2
  refine ⟨hcol, by decide, ch.eval_forge_pair_eq hvalid 4 2, ?_, ?_⟩
  · exact (schnorrGroups.extractTrapdoor_of_dlChameleon_collision d23 (by decide) hcol.symm).right
  · exact ch.eval_hashAndSign_forge_eq hvalid schnorrSignTag 4 2

end CslibFrontierTests.Crypto.ChameleonHash
