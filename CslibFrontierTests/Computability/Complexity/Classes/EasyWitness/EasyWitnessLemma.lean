/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Complexity.Classes.EasyWitness.EasyWitnessLemma
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Test for the easy-witness lemma

The lemma applies to a verifier whose witnesses are longer than any `NE` verifier allows,
`2 ^ ((|x| + 1) ^ 2)` bits, and which accepts them all. Under `NEXP ⊆ P/poly`, every instance then
has an accepted witness given by a polynomial-size circuit.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Complexity.Classes.EasyWitness.EasyWitnessLemma

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Complexity.EasyWitness
  Turing Turing.MultiTapeTM

/-- The witness length is computable in polynomial time, in binary. -/
private theorem polyTime_witnessLen :
    ComputableInPolyTime (fun x : List Bool => 2 ^ ((x.length + 1) ^ 2)) encBits encNat := by
  have h : ComputableInPolyTime (fun x : List Bool => (x.length + 1) ^ 2) encBits encUnary := by
    polytime
  exact ComputableInPolyTime.binary_two_pow.comp h

/-- A verifier with `2 ^ ((|x| + 1) ^ 2)`-bit witnesses that accepts every one of them. -/
def longVerifier : ExactLengthVerifier where
  witnessLen x := 2 ^ ((x.length + 1) ^ 2)
  verify _ := true
  time p := (encProd encBits encBits p).length
  space _ := 0
  witnessLen_polyTime := polyTime_witnessLen
  verify_computableInO := ComputableInO.constZero true

/-- Its witness length and running time are below `2 ^ poly(|x|)`. -/
private theorem longVerifier_bound (x y : List Bool)
    (hy : y.length = longVerifier.witnessLen x) :
    longVerifier.witnessLen x + longVerifier.time (x, y) < 2 ^ (3 * (x.length + 1) ^ 2) := by
  change y.length = 2 ^ ((x.length + 1) ^ 2) at hy
  change 2 ^ ((x.length + 1) ^ 2) + (encProd encBits encBits (x, y)).length <
    2 ^ (3 * (x.length + 1) ^ 2)
  rw [length_encProd]
  simp only [encBits_apply, hy]
  set m := (x.length + 1) ^ 2 with hm
  have hxm : x.length + 1 ≤ m := Nat.le_self_pow (by norm_num) _
  have h1 : m < 2 ^ m := Nat.lt_two_pow_self
  have h2 : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
  have h3 : 2 ^ (3 * m) = 2 ^ m * 2 ^ m * 2 ^ m := by
    rw [show 3 * m = m + m + m by omega, pow_add, pow_add]
  have h4 : 4 * 2 ^ m ≤ 2 ^ m * 2 ^ m * 2 ^ m :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul h2 h2)
  omega

/-- The easy-witness lemma applies to it. -/
example (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly) :
    ∃ c : ℕ, ∀ x : List Bool, ∃ f : BooleanFunction (Nat.clog 2 (2 ^ ((x.length + 1) ^ 2))),
      complexity interpretation (single f) ≤ c * (x.length + 1) ^ c := by
  obtain ⟨c, hc⟩ := easyWitness_of_NEXP_subset_PPoly hN longVerifier ⟨3, 2, longVerifier_bound⟩
  refine ⟨c, fun x => ?_⟩
  obtain ⟨f, hf, -⟩ := hc x (List.replicate (2 ^ ((x.length + 1) ^ 2)) false)
    List.length_replicate rfl
  exact ⟨f, hf⟩

end CslibFrontierTests.Computability.Complexity.Classes.EasyWitness.EasyWitnessLemma
