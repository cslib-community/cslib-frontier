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
   - Subgroup closure and `Paillier.logOneAdd` homomorphism `L(a * b) = L(a) + L(b)`.
   - `ValidKey` verification and exhaustive `dec (enc ... m.val r) = m` checks over `m : Fin 3`
     and `m : Fin 5`.
   - Additive and scalar homomorphisms with modular wraparound (`3 + 4 = 2`, `3 * 4 = 2` in
     `ZMod 5`).
   - 1-query CCA factoring recovery `ccaFactor 3 5 2 3 = 3` and `ccaFactor 5 7 2 5 = 5`.
2. **Negative boundary witnesses:**
   - Message wraparound at `m = p` (`dec 3 5 2 (enc ... 3 1) = 0` and
     `dec 5 7 2 (enc ... 5 2) = 0`).
   - Bad generator `g = 8` in `ZMod 45` (`8 ^ 2 ≡ 1 (mod 9)` so `L(8 ^ 2) = 0`): `¬ ValidKey 3 5 8`
     and decryption collapses plaintext `1` to `0`.
   - Divisible generator `g = 3` in `ZMod 45`: `¬ ValidKey 3 5 3` and decryption collapses `1` to
     `0`.
3. **Exact rerandomization invariance witness:**
   - Explicit `ZMod ((3 - 1) * (5 - 1))` and `Subgroup.zpowers` rerandomization invariance on
     `(3, 5, 2)`.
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

/-- Executable `L`-function homomorphism and subgroup closure checks in `ZMod 9` and `ZMod 25`. -/
theorem subgroup_and_logOneAdd_exec :
    Paillier.logOneAdd 3 ((1 + (3 : ZMod 9)) ^ 2) = 2 ∧
    Paillier.logOneAdd 3 (4 * 7 : ZMod 9) =
      Paillier.logOneAdd 3 (4 : ZMod 9) + Paillier.logOneAdd 3 (7 : ZMod 9) ∧
    Paillier.logOneAdd 5 (6 * 16 : ZMod 25) =
      Paillier.logOneAdd 5 (6 : ZMod 25) + Paillier.logOneAdd 5 (16 : ZMod 25) ∧
    (4 * 7 : ZMod 9).val % 3 = 1 := by
  decide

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
generator `g = 8` modulo `45` satisfies `8 ^ 2 ≡ 1 (mod 9)`, violating `ValidKey` and collapsing
`m = 1` to `0`; (3) `g = 3` (divisible by `p = 3`) also violates `ValidKey` and fails decryption. -/
theorem negative_boundary_witnesses :
    dec 3 5 2 (enc 3 5 2 (publicH 3 5 2) 3 1) = 0 ∧
    dec 5 7 2 (enc 5 7 2 (publicH 5 7 2) 5 2) = 0 ∧
    ¬ ValidKey 3 5 8 ∧
    Paillier.logOneAdd 3 (reducePSq 3 5 8 ^ 2) = 0 ∧
    dec 3 5 8 (enc 3 5 8 (publicH 3 5 8) 1 0) = 0 ∧
    ¬ ValidKey 3 5 3 ∧
    dec 3 5 3 (enc 3 5 3 (publicH 3 5 3) 1 0) = 0 := by
  decide +kernel

/-- Exact rerandomization invariance witnesses over `ZMod ((3 - 1) * (5 - 1)) = ZMod 8` and over
`Subgroup.zpowers` for `(p = 3, q = 5, g = 2)`. -/
theorem rerandomization_invariance_n45 (m : ZMod 3) :
    let gUnit : (ZMod (modulus 3 5))ˣ := ZMod.unitOfCoprime 2 (by decide)
    let hUnit := publicHUnit 3 5 gUnit
    orderOf hUnit ∣ (3 - 1) * (5 - 1) ∧
    ProbComp.eval (do
        let c ← encMod 3 5 ((3 - 1) * (5 - 1)) (gUnit : ZMod (modulus 3 5))
          (hUnit : ZMod (modulus 3 5)) m
        rerandMod 3 5 ((3 - 1) * (5 - 1)) (hUnit : ZMod (modulus 3 5)) c) =
      ProbComp.eval (encMod 3 5 ((3 - 1) * (5 - 1)) (gUnit : ZMod (modulus 3 5))
        (hUnit : ZMod (modulus 3 5)) m) ∧
    ProbComp.eval (do
        let c ← encSubgroup (gUnit : ZMod (modulus 3 5)) hUnit m
        rerandSubgroup hUnit c) =
      ProbComp.eval (encSubgroup (gUnit : ZMod (modulus 3 5)) hUnit m) := by
  intro gUnit hUnit
  have hord : orderOf hUnit ∣ (3 - 1) * (5 - 1) :=
    orderOf_publicHUnit_dvd (by decide : (3 : ℕ) ≠ 5) gUnit
  refine ⟨hord, ?_, ?_⟩
  · exact eval_rerandMod_encMod (gUnit : ZMod (modulus 3 5)) hUnit hord m
  · exact eval_rerandSubgroup_encSubgroup (gUnit : ZMod (modulus 3 5)) hUnit m

end CslibFrontierTests.Crypto.OkamotoUchiyama
