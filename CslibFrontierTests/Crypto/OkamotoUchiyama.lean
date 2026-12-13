/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.OkamotoUchiyama
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for Okamoto–Uchiyama Encryption

Executable and negative boundary witnesses for `Cslib.Crypto.OkamotoUchiyama`:

1. **Executable `p = 3, q = 5` (`n = 45`) and `p = 5, q = 7` (`n = 175`) checks:**
   - `ValidKey` verification and exhaustive `dec (enc ... m.val r) = m` checks over `m : Fin 3`
     and `m : Fin 5`.
   - Additive and scalar homomorphisms with modular wraparound (`3 + 4 = 2`, `3 * 4 = 2` in
     `ZMod 5`).
   - 1-query CCA factoring recovery `ccaFactor 3 5 2 3 = 3` and `ccaFactor 5 7 2 5 = 5`.
2. **Negative boundary witnesses:**
   - Message wraparound at `m = p` (`dec 3 5 2 (enc ... 3 1) = 0` and
     `dec 5 7 2 (enc ... 5 2) = 0`).
   - Bad generator `g = 8` in `ZMod 45` (`8 ^ 2 ≡ 1 (mod 9)`): `¬ ValidKey 3 5 8`,
     `reducePSq 3 5 ... ^ 2` collides between plaintexts `1` and `0` (`L(8 ^ 2) = 0`), and total
     `dec` evaluates to `0` via `inv_zero` (`0 * 0⁻¹ = 0`).
   - Divisible generator `g = 3` in `ZMod 45` (`3 ^ 2 ≡ 0 (mod 9)`): `¬ ValidKey 3 5 3`,
     `reducePSq 3 5 3 ^ 2` exits the `1 mod 3` domain (collapsing `(p - 1)`-th powers for `m = 1`
     and `m = 2`), and total `dec` evaluates to `0` via `Nat` truncation `0 - 1 = 0` and
     `inv_zero` (`0 * 0⁻¹ = 0`).
3. **Idealized subgroup rerandomization invariance and support decryption:**
   - Explicit `Subgroup.zpowers` rerandomization invariance, unit-order divisibility, and
     support-decryption correctness on `(3, 5, 2)`.
-/

public section

namespace CslibFrontierTests.Crypto.OkamotoUchiyama

open Cslib Cslib.Crypto Cslib.Crypto.OkamotoUchiyama Cslib.Probability

/-- Primality witness for `3`. -/
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Primality witness for `5`. -/
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Primality witness for `7`. -/
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Executable `(p = 3, q = 5, n = 45, g = 2)` key validity, exhaustive correctness across
`Fin 3`, additive/scalar homomorphisms, and 1-query CCA factoring recovery. -/
theorem n45_correct_homomorphic_and_cca_exec :
    ValidKey 3 5 2 ∧
    (∀ m : Fin 3, ∀ r : Fin 4,
      dec 3 5 2 (enc 3 5 2 (publicH 3 5 2) m.val r.val) = (m.val : ZMod 3)) ∧
    dec 3 5 2
      (enc 3 5 2 (publicH 3 5 2) 1 2 * enc 3 5 2 (publicH 3 5 2) 2 3) = 0 ∧
    dec 3 5 2 (enc 3 5 2 (publicH 3 5 2) 2 1 ^ 2) = 1 ∧
    ccaFactor 3 5 2 3 = 3 ∧
    ccaFactor 3 5 2 7 = 3 := by
  decide +kernel

/-- Executable `(p = 5, q = 7, n = 175, g = 2)` key validity, exhaustive correctness across
`Fin 5`, additive/scalar homomorphisms with modular wraparound, and 1-query CCA recovery. -/
theorem n175_correct_homomorphic_and_cca_exec :
    ValidKey 5 7 2 ∧
    (∀ m : Fin 5,
      dec 5 7 2 (enc 5 7 2 (publicH 5 7 2) m.val 7) = (m.val : ZMod 5)) ∧
    dec 5 7 2
      (enc 5 7 2 (publicH 5 7 2) 3 2 * enc 5 7 2 (publicH 5 7 2) 4 5) = 2 ∧
    dec 5 7 2 (enc 5 7 2 (publicH 5 7 2) 3 4 ^ 4) = 2 ∧
    ccaFactor 5 7 2 5 = 5 := by
  decide +kernel

/-- Negative boundary witnesses: (1) plaintexts `m = p` wrap around to `0` modulo `p`; (2) a bad
generator `g = 8` modulo `45` satisfies `8 ^ 2 ≡ 1 (mod 9)`, violating `ValidKey`, collapsing
`reducePSq 3 5 (enc ...) ^ 2` between plaintexts `1` and `0` (`L(8 ^ 2) = 0`), and evaluating total
`dec` to `0` via `inv_zero` (`0 * 0⁻¹ = 0`); (3) `g = 3` (divisible by `p = 3`) violates
`ValidKey`, exits the `1 mod 3` subgroup domain modulo `9` (collapsing `(p - 1)`-th powers for
`m = 1` and `m = 2`), and evaluates total `dec` to `0` via `0 - 1 = 0` and `inv_zero`. -/
theorem negative_boundary_witnesses :
    dec 3 5 2 (enc 3 5 2 (publicH 3 5 2) 3 1) = 0 ∧
    dec 5 7 2 (enc 5 7 2 (publicH 5 7 2) 5 2) = 0 ∧
    ¬ ValidKey 3 5 8 ∧
    Paillier.logOneAdd 3 (reducePSq 3 5 8 ^ 2) = 0 ∧
    reducePSq 3 5 (enc 3 5 8 (publicH 3 5 8) 1 0) ^ 2 =
      reducePSq 3 5 (enc 3 5 8 (publicH 3 5 8) 0 0) ^ 2 ∧
    dec 3 5 8 (enc 3 5 8 (publicH 3 5 8) 1 0) = 0 ∧
    ¬ ValidKey 3 5 3 ∧
    (reducePSq 3 5 3 ^ 2).val % 3 ≠ 1 ∧
    reducePSq 3 5 (enc 3 5 3 (publicH 3 5 3) 1 0) ^ 2 =
      reducePSq 3 5 (enc 3 5 3 (publicH 3 5 3) 2 0) ^ 2 ∧
    Paillier.logOneAdd 3 (reducePSq 3 5 3 ^ 2) = 0 ∧
    dec 3 5 3 (enc 3 5 3 (publicH 3 5 3) 1 0) = 0 := by
  decide +kernel

/-- Idealized `Subgroup.zpowers` rerandomization invariance, unit-order divisibility, and
support-decryption correctness for `(p = 3, q = 5, g = 2)`. -/
theorem rerandomization_invariance_n45 (m : ZMod 3) :
    let gUnit : (ZMod (modulus 3 5))ˣ := ZMod.unitOfCoprime 2 (by decide)
    let hUnit := publicHUnit 3 5 gUnit
    orderOf hUnit ∣ (3 - 1) * (5 - 1) ∧
    ProbComp.eval (do
        let c ← encSubgroup (gUnit : ZMod (modulus 3 5)) hUnit m
        rerandSubgroup hUnit c) =
      ProbComp.eval (encSubgroup (gUnit : ZMod (modulus 3 5)) hUnit m) ∧
    (∀ c ∈ (ProbComp.eval
        (encSubgroup (gUnit : ZMod (modulus 3 5)) hUnit m)).support,
      dec 3 5 (gUnit : ZMod (modulus 3 5)) c = m) := by
  intro gUnit hUnit
  refine ⟨orderOf_publicHUnit_dvd (by decide : (3 : ℕ) ≠ 5) gUnit,
    eval_rerandSubgroup_encSubgroup (gUnit : ZMod (modulus 3 5)) hUnit m,
    fun c hc => dec_of_mem_support_encSubgroup (by decide) hc⟩

end CslibFrontierTests.Crypto.OkamotoUchiyama
